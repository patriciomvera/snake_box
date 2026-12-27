import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2712254 : Store4 := (node (node (node (node (node (lf 155655) (lf 139100906021045) (lf 2023651) (lf 155655)) (node (lf 14295408773) (lf 5436383241) (lf 3326247) (lf 14295408773)) (node (lf 125906229469349) (lf 136354476007636) (lf 116558702215196) (lf 125906229469349)) (node (lf 16040452239) (lf 61029808136231) (lf 125357211287616) (lf 16040452239))) (node (node (lf 11074117765) (lf 69823350956079) (lf 17114816731) (lf 11074117765)) (node (lf 51129505521677) (lf 1679437) (lf 3195211) (lf 51129505521677)) (node (lf 95668787273890) (lf 51132995575837) (lf 15033720928) (lf 95668787273890)) (node (lf 106114751766673) (lf 66527500738601) (lf 2064451) (lf 106114751766673))) (node (node (lf 11342585993) (lf 869299194305052832) (lf 2089185) (lf 11342585993)) (node (lf 1297071879269613584) (lf 7449731143) (lf 3178861) (lf 1297071879269613584)) (node (lf 483375) (lf 69825498701903) (lf 11275165736) (lf 483375)) (node (lf 32988906012692) (lf 15906676909) (lf 1925206) (lf 32988906012692))) (node (node (lf 3422724115) (lf 55531042021381) (lf 3293443) (lf 3422724115)) (node (lf 1368227) (lf 14698586323) (lf 98965710602256) (lf 1368227)) (node (lf 12684992677) (lf 6913040483) (lf 1597494) (lf 12684992677)) (node (lf 8254906427) (lf 16040960177) (lf 139653278580836) (lf 8254906427)))) (node (node (node (lf 13020446852) (lf 139101174472885) (lf 2056371) (lf 13020446852)) (node (lf 117110136283269) (lf 57179973910536) (lf 3260715) (lf 117110136283269)) (node (lf 125906229436549) (lf 8255152219) (lf 126454307012636) (lf 125906229436549)) (node (lf 35737416605713) (lf 9076870068535266394310) (lf 136352327729216) (lf 35737416605713))) (node (node (lf 13221798021) (lf 11732696719070832541742) (lf 1139548160517701820) (lf 13221798021)) (node (lf 103914386186381) (lf 6241755205) (lf 3342667) (lf 103914386186381)) (node (lf 26940786663433) (lf 121510733455517) (lf 16644333688) (lf 26940786663433)) (node (lf 12953460905) (lf 128108608659625) (lf 14227783764) (lf 12953460905))) (node (node (lf 95118293049477) (lf 811075) (lf 2072801) (lf 95118293049477)) (node (lf 1319057) (lf 1712209) (lf 3244399) (lf 1319057)) (node (lf 1532077) (lf 17114603743) (lf 12080037940) (lf 1532077)) (node (lf 103366241173652) (lf 1957999) (lf 125359358771296) (lf 103366241173652))) (node (node (lf 46731190509587) (lf 125908377182341) (lf 3178773) (lf 46731190509587)) (node (lf 29140078370853) (lf 50583239802900) (lf 123154966773776) (lf 29140078370853)) (node (lf 1433647) (lf 55531981545509) (lf 15301640246) (lf 1433647)) (node (lf 35738222026781) (lf 1941713) (lf 139653412798566) (lf 35738222026781)))) (node (node (node (lf 2483200005) (lf 139100905971869) (lf 17114783975) (lf 2483200005)) (node (lf 12550643867) (lf 12175328519692063703106) (lf 3326257) (lf 12550643867)) (node (lf 30239724216359) (lf 9224371956933029675162) (lf 11275624488) (lf 30239724216359)) (node (lf 97318524493969) (lf 9076870068535266164902) (lf 704579) (lf 97318524493969))) (node (node (lf 4765048839) (lf 17114325167) (lf 69827176546366) (lf 4765048839)) (node (lf 1269903) (lf 14832738501) (lf 3293533) (lf 1269903)) (node (lf 468400752277356552) (lf 121510330736797) (lf 17046986878) (lf 468400752277356552)) (node (lf 3959857203) (lf 909419) (lf 15772319828) (lf 3959857203))) (node (node (lf 13892722831) (lf 1859779) (lf 2040001) (lf 13892722831)) (node (lf 10805813393) (lf 14027448465) (lf 3252619) (lf 10805813393)) (node (lf 3288703013) (lf 53332690051153) (lf 123157382692916) (lf 3288703013)) (node (lf 34638307680295) (lf 17114718439) (lf 136354475212896) (lf 34638307680295))) (node (node (lf 46732801187861) (lf 5839118407) (lf 3178785) (lf 46732801187861)) (node (lf 55528088969221) (lf 990909030104334484) (lf 16912613392) (lf 55528088969221)) (node (lf 4228243495) (lf 486445941139210276) (lf 16643981366) (lf 4228243495)) (node (lf 35738221912093) (lf 1007715) (lf 2064619) (lf 35738221912093)))) (node (node (node (lf 9463472261) (lf 35738356244535) (lf 8523833403) (lf 9463472261)) (node (lf 33537319477275) (lf 1695939) (lf 3326271) (lf 33537319477275)) (node (lf 56628540137479) (lf 51133398294557) (lf 12886237248) (lf 56628540137479)) (node (lf 11879702673) (lf 7047274597) (lf 15301640259) (lf 11879702673))) (node (node (lf 2751602697) (lf 35738289143840) (lf 2089213) (lf 2751602697)) (node (lf 35736342732817) (lf 5436465223) (lf 3342687) (lf 35736342732817)) (node (lf 1044931881915957384) (lf 53332690034775) (lf 116559507521576) (lf 1044931881915957384)) (node (lf 12550840499) (lf 2056427) (lf 15033172054) (lf 12550840499))) (node (node (lf 7674566190327676371080) (lf 6778691653) (lf 3195139) (lf 7674566190327676371080)) (node (lf 319523) (lf 6107603027) (lf 3309947) (lf 319523)) (node (lf 7315365933) (lf 53332622934048) (lf 136351522422836) (lf 7315365933)) (node (lf 4161200166) (lf 131407143362735) (lf 15301697636) (lf 4161200166))) (node (node (lf 10537312389) (lf 56630687883271) (lf 3309861) (lf 10537312389)) (node (lf 88255274414894044026257412) (lf 5839142982) (lf 98966515908636) (lf 88255274414894044026257412)) (node (lf 11879702671) (lf 1062975421309026468) (lf 13087801408) (lf 11879702671)) (node (lf 11658630518499585654812) (lf 811059) (lf 139654620758136) (lf 11658630518499585654812))))) (node (node (node (node (lf 9518817198302440767492) (lf 139100906021021) (lf 2023603) (lf 9518817198302440767492)) (node (lf 14295670933) (lf 57179973926980) (lf 3162411) (lf 14295670933)) (node (lf 125905424130181) (lf 1794139) (lf 10469687324) (lf 125905424130181)) (node (lf 1450033) (lf 495453140528414790) (lf 126456722931776) (lf 1450033))) (node (node (lf 13221601413) (lf 69823216705591) (lf 17114816699) (lf 13221601413)) (node (lf 51131384602653) (lf 5436448837) (lf 3244363) (lf 51131384602653)) (node (lf 126455515504802) (lf 12839366271999406604316) (lf 15302156388) (lf 126455515504802)) (node (lf 12953460909) (lf 7047258153) (lf 2064579) (lf 12953460909))) (node (node (lf 86321394720901) (lf 565315) (lf 2089153) (lf 86321394720901)) (node (lf 1319069) (lf 7449862223) (lf 3260781) (lf 1319069)) (node (lf 876591) (lf 69825364451415) (lf 136350717116456) (lf 876591)) (node (lf 29140413874196) (lf 16980484301) (lf 16643981398) (lf 29140413874196))) (node (node (lf 369322658980069395) (lf 97926681115943859833552900) (lf 3326211) (lf 369322658980069395)) (node (lf 1466531) (lf 1744981) (lf 9664118800) (lf 1466531)) (node (lf 11611185293) (lf 106993846205060452603936802) (lf 14227767350) (lf 11611185293)) (node (lf 9224227824150620029082) (lf 1958121) (lf 15435915366) (lf 9224227824150620029082)))) (node (node (node (lf 1089541) (lf 139101174472861) (lf 1859795) (lf 1089541)) (node (lf 1777801) (lf 647245) (lf 3309867) (lf 1777801)) (node (lf 6641602578041397330052) (lf 6376087635) (lf 136349911810076) (lf 6641602578041397330052)) (node (lf 35737416572945) (lf 9076870068535266394278) (lf 16913006656) (lf 35737416572945))) (node (node (lf 7231862348606289805445) (lf 12953575611) (lf 2089087) (lf 7231862348606289805445)) (node (lf 8117288054694580748428) (lf 7315628109) (lf 3178845) (lf 8117288054694580748428)) (node (lf 468400752277372964) (lf 139103053766813) (lf 2064419) (lf 468400752277372964)) (node (lf 11879653521) (lf 15638257833) (lf 123159530176596) (lf 11879653521))) (node (node (lf 918828891648401540) (lf 1614019) (lf 2072769) (lf 918828891648401540)) (node (lf 1581217) (lf 6510223439) (lf 3285391) (lf 1581217)) (node (lf 1532079) (lf 17114587355) (lf 105565196386356) (lf 1532079)) (node (lf 99517749035156) (lf 69826438291535) (lf 126458870415456) (lf 99517749035156))) (node (node (lf 46732801122323) (lf 954875284410613892) (lf 3227925) (lf 46732801122323)) (node (lf 55528357437477) (lf 46734747664404) (lf 125353990062096) (lf 55528357437477)) (node (lf 3288719399) (lf 486445941139456068) (lf 15435874358) (lf 3288719399)) (node (lf 33539064504349) (lf 1941681) (lf 16643981419) (lf 33539064504349)))) (node (node (node (lf 4630683653) (lf 139100905906333) (lf 2039929) (lf 4630683653)) (node (lf 14698127515) (lf 1695949) (lf 3277117) (lf 14698127515)) (node (lf 30239321546759) (lf 1810525) (lf 442403) (lf 30239321546759)) (node (lf 11879702697) (lf 9076870067985174806694) (lf 1597526) (lf 11879702697))) (node (node (lf 1122313) (lf 1581121) (lf 69827176415294) (lf 1122313)) (node (lf 1826959) (lf 15906480325) (lf 3342685) (lf 1826959)) (node (lf 792726454291169416) (lf 139103053717661) (lf 11274731560) (lf 792726454291169416)) (node (lf 3557187603) (lf 876643) (lf 136353669906516) (lf 3557187603))) (node (node (lf 13892968591) (lf 1613893) (lf 1843393) (lf 13892968591)) (node (lf 12953329821) (lf 14027432081) (lf 3187075) (lf 12953329821)) (node (lf 4094042157) (lf 53332690051105) (lf 125356405981236) (lf 4094042157)) (node (lf 34088551858214) (lf 16040911055) (lf 16913268832) (lf 34088551858214))) (node (node (lf 46732801122309) (lf 6912925767) (lf 3178789) (lf 46732801122309)) (node (lf 55528894341157) (lf 990910679573102740) (lf 139647641436176) (lf 55528894341157)) (node (lf 7449468967) (lf 1062977070778040516) (lf 2064438) (lf 7449468967)) (node (lf 33538661785629) (lf 1007699) (lf 17046683755) (lf 33538661785629)))) (node (node (node (lf 10000343173) (lf 69823350956091) (lf 13946306040904549089338) (lf 10000343173)) (node (lf 51131384569883) (lf 1794255) (lf 3350935) (lf 51131384569883)) (node (lf 88859811084653856798556166) (lf 53332555767885) (lf 1597603) (lf 88859811084653856798556166)) (node (lf 106114751766697) (lf 57731273498665) (lf 15302418532) (lf 106114751766697))) (node (node (lf 9740061023700435124228) (lf 35738289045536) (lf 17114833121) (lf 9740061023700435124228)) (node (lf 53328528777233) (lf 6376005711) (lf 3228003) (lf 53328528777233)) (node (lf 1044931881915941000) (lf 69825498701915) (lf 11274993704) (lf 1044931881915941000)) (node (lf 1482805) (lf 1941613) (lf 15301640278) (lf 1482805))) (node (node (lf 7674638256168252850316) (lf 5704818693) (lf 3227907) (lf 7674638256168252850316)) (node (lf 417827) (lf 5704933395) (lf 3342715) (lf 417827)) (node (lf 3984766962290204639244) (lf 53332622835744) (lf 16912908340) (lf 3984766962290204639244)) (node (lf 4228358203) (lf 140203773255855) (lf 15772450916) (lf 4228358203))) (node (node (lf 12147990677) (lf 13826056386) (lf 3211559) (lf 12147990677)) (node (lf 99517413531813) (lf 6308945990) (lf 10469425180) (lf 99517413531813)) (node (lf 16040468655) (lf 1062977070777794724) (lf 116561118134336) (lf 16040468655)) (node (lf 11658617006051033448476) (lf 679987) (lf 17047715966) (lf 11658617006051033448476))))) (node (node (node (node (lf 1335429) (lf 106115557138605) (lf 2056419) (lf 1335429)) (node (lf 99516339626117) (lf 57179302821896) (lf 3195179) (lf 99516339626117)) (node (lf 99517413499013) (lf 6376104027) (lf 123155772080156) (lf 99517413499013)) (node (lf 35737416622121) (lf 468430992672604198) (lf 12885778496) (lf 35737416622121))) (node (node (lf 11074183301) (lf 69823216672815) (lf 16980484285) (lf 11074183301)) (node (lf 51131384569877) (lf 6241787981) (lf 3260747) (lf 51131384569877)) (node (lf 1384489) (lf 12839352759550854397980) (lf 15436374118) (lf 1384489)) (node (lf 11879686289) (lf 8121032745) (lf 17046683715) (lf 11879686289))) (node (node (lf 95118293082253) (lf 581699) (lf 17114603713) (lf 95118293082253)) (node (lf 10805813393) (lf 14966972615) (lf 3309933) (lf 10805813393)) (node (lf 10994736881380318609442) (lf 69825364418639) (lf 16912810024) (lf 10994736881380318609442)) (node (lf 32988905898004) (lf 16980484269) (lf 2064470) (lf 32988905898004))) (node (node (lf 1220629) (lf 125908377247941) (lf 3350935) (lf 1220629)) (node (lf 1859747) (lf 51132995510293) (lf 105562780467216) (lf 1859747)) (node (lf 15906218149) (lf 15504023779) (lf 704566) (lf 15906218149)) (node (lf 1548349) (lf 1958097) (lf 136354877866086) (lf 1548349)))) (node (node (node (lf 1409359877) (lf 103915996946589) (lf 1859763) (lf 1409359877)) (node (lf 118757994430600) (lf 745549) (lf 3326251) (lf 118757994430600)) (node (lf 8412490009117514285188) (lf 8255168603) (lf 16912711708) (lf 8412490009117514285188)) (node (lf 11215841098488869093392) (lf 8781695141208057757862) (lf 139650862661696) (lf 11215841098488869093392))) (node (node (lf 2617319431) (lf 12953575599) (lf 69827243532351) (lf 2617319431)) (node (lf 8117414157133615939732) (lf 6241755149) (lf 3244381) (lf 8117414157133615939732)) (node (lf 468396903785332744) (lf 139103322218709) (lf 2064547) (lf 468396903785332744)) (node (lf 1466419) (lf 15638241449) (lf 126458065109076) (lf 1466419))) (node (node (lf 918828892453707908) (lf 1630403) (lf 16980385985) (lf 918828892453707908)) (node (lf 1843361) (lf 6510223437) (lf 3309935) (lf 1843361)) (node (lf 1532067) (lf 17114587343) (lf 116560312827956) (lf 1532067)) (node (lf 846776247694688404) (lf 13503516619794991923246) (lf 15033262176) (lf 846776247694688404))) (node (node (lf 29139004465157) (lf 1026932878448541828) (lf 3326229) (lf 29139004465157)) (node (lf 29139809902597) (lf 50583239688212) (lf 126453501706256) (lf 29139809902597)) (node (lf 4228259887) (lf 486445941139456036) (lf 876598) (lf 4228259887)) (node (lf 35738221977645) (lf 1908945) (lf 16644923512) (lf 35738221977645)))) (node (node (node (lf 4630814725) (lf 9298023808194401632412) (lf 2056315) (lf 4630814725)) (node (lf 1286173) (lf 1679555) (lf 3309885) (lf 1286173)) (node (lf 56628540153895) (lf 53332555817045) (lf 1335350) (lf 56628540153895)) (node (lf 106114751783057) (lf 1908841) (lf 15033172035) (lf 106114751783057))) (node (node (lf 2751537159) (lf 35738356162593) (lf 69826371108926) (lf 2751537159)) (node (lf 999903581619568782) (lf 13758931085) (lf 3211615) (lf 999903581619568782)) (node (lf 1044931881915957412) (lf 9298167940976811278492) (lf 105564391079976) (lf 1044931881915957412)) (node (lf 3959873587) (lf 1007723) (lf 16913170516) (lf 3959873587))) (node (node (lf 113261375783055) (lf 5704884293) (lf 3162371) (lf 113261375783055)) (node (lf 15101075617) (lf 1728595) (lf 3219847) (lf 15101075617)) (node (lf 7315267629) (lf 53332689952801) (lf 126455917625396) (lf 7315267629)) (node (lf 4161200178) (lf 16040911023) (lf 139653010145376) (lf 4161200178))) (node (node (lf 10182836931262867980292) (lf 5839052807) (lf 3195173) (lf 10182836931262867980292)) (node (lf 55528894275589) (lf 51682885648454) (lf 10940022812) (lf 55528894275589)) (node (lf 7449600047) (lf 1062977070778040484) (lf 17046683702) (lf 7449600047)) (node (lf 11658630518499585720364) (lf 1007667) (lf 17047576702) (lf 11658630518499585720364)))) (node (node (node (lf 11074084997) (lf 35738356211759) (lf 16980599003) (lf 11074084997)) (node (lf 33537319477269) (lf 1794243) (lf 3227973) (lf 33537319477269)) (node (lf 88859811120685952352403462) (lf 53332555767837) (lf 14228414548) (lf 88859811120685952352403462)) (node (lf 97318390276241) (lf 8121032807) (lf 16643981379) (lf 97318390276241))) (node (node (lf 9731907717) (lf 35738154827808) (lf 17114833089) (lf 9731907717)) (node (lf 53330676293661) (lf 7449747535) (lf 3309923) (lf 53330676293661)) (node (lf 385069) (lf 53332690001999) (lf 123156577386536) (lf 385069)) (node (lf 33538661720085) (lf 1639370194860736556) (lf 15435874390) (lf 33538661720085))) (node (node (lf 7674638256168252850312) (lf 6778560517) (lf 3252619) (lf 7674638256168252850312)) (node (lf 811043) (lf 6107619411) (lf 85771570872336) (lf 811043)) (node (lf 11879686309) (lf 53332488618016) (lf 139650057355316) (lf 11879686309)) (node (lf 8254890043) (lf 9372022478413690945710) (lf 136354743648356) (lf 8254890043))) (node (node (lf 14295474325) (lf 7047094343) (lf 3227943) (lf 14295474325)) (node (lf 125905692598437) (lf 15101272277) (lf 105563585773596) (lf 125905692598437)) (node (lf 11745419407) (lf 1892455) (lf 12885606464) (lf 11745419407)) (node (lf 106115557187765) (lf 67076786634802) (lf 106115557187765) (lf 106115557187765))))) (node (node (node (node (lf 1597573) (lf 106115557138589) (lf 2056403) (lf 1597573)) (node (lf 117110136348821) (lf 57179973926920) (lf 3244331) (lf 117110136348821)) (node (lf 125906229502117) (lf 6241869907) (lf 125354795368476) (lf 125906229502117)) (node (lf 35737416605737) (lf 495453140528185382) (lf 15772155968) (lf 35737416605737))) (node (node (lf 13221666949) (lf 11732417495893935570990) (lf 16980353213) (lf 13221666949)) (node (lf 51131384569869) (lf 7315529805) (lf 3293515) (lf 51131384569869)) (node (lf 22542605918217) (lf 139103053766869) (lf 1925283) (lf 22542605918217)) (node (lf 106114751733905) (lf 15638257893) (lf 17047249022) (lf 106114751733905))) (node (node (lf 112710479126669) (lf 680003) (lf 2072825) (lf 112710479126669)) (node (lf 15100813469) (lf 16040714439) (lf 3211631) (lf 15100813469)) (node (lf 1433773) (lf 12913288357932669026382) (lf 139649252048936) (lf 1433773)) (node (lf 103366241173668) (lf 139104127590573) (lf 17046683734) (lf 103366241173668))) (node (node (lf 29139004465171) (lf 117111747289221) (lf 3211529) (lf 29139004465171)) (node (lf 1351717) (lf 50583239802948) (lf 9664380944) (lf 1351717)) (node (lf 12684992653) (lf 1876069) (lf 15033172022) (lf 12684992653)) (node (lf 35738222026805) (lf 1941737) (lf 16913317990) (lf 35738222026805)))) (node (node (node (lf 4630585349) (lf 139100905971885) (lf 1728691) (lf 4630585349)) (node (lf 1270064576834273307) (lf 745551) (lf 3244337) (lf 1270064576834273307)) (node (lf 1368103) (lf 4501428942933745877018) (lf 139648446742556) (lf 1368103)) (node (lf 106114751783081) (lf 9076843046387410583718) (lf 14228676692) (lf 106114751783081))) (node (node (lf 4764803079) (lf 17114325179) (lf 69827176546398) (lf 4764803079)) (node (lf 8117414157133615890572) (lf 14027432133) (lf 3277149) (lf 8117414157133615890572)) (node (lf 468400752277372936) (lf 139103053717709) (lf 17046683683) (lf 468400752277372936)) (node (lf 3691421747) (lf 893035) (lf 14227955796) (lf 3691421747))) (node (node (lf 11745239183) (lf 1728707) (lf 2040033) (lf 11745239183)) (node (lf 15101075617) (lf 6510223377) (lf 3342703) (lf 15101075617)) (node (lf 1053944579064430754) (lf 1843297) (lf 12080300084) (lf 1053944579064430754)) (node (lf 103366241058964) (lf 13503584176538449985582) (lf 15772418144) (lf 103366241058964))) (node (node (lf 46731190509573) (lf 1630279) (lf 3326235) (lf 46731190509573)) (node (lf 55528894308389) (lf 972894631594852500) (lf 136349106503696) (lf 55528894308389)) (node (lf 7449485359) (lf 468429893160960036) (lf 1925174) (lf 7449485359)) (node (lf 35738221977629) (lf 1071986469257216176) (lf 2064491) (lf 35738221977629)))) (node (node (node (lf 2508919334607006007301) (lf 1564735) (lf 8523833435) (lf 2508919334607006007301)) (node (lf 18143888236565) (lf 1794253) (lf 3326269) (lf 18143888236565)) (node (lf 56628540203047) (lf 53332555816989) (lf 12885426211) (lf 56628540203047)) (node (lf 12953460911) (lf 66527500755045) (lf 15033983072) (lf 12953460911))) (node (node (lf 2751537157) (lf 35738289143856) (lf 9408965512754617893054) (lf 2751537157)) (node (lf 1318945) (lf 1695823) (lf 3318163) (lf 1318945)) (node (lf 1044928033423917192) (lf 1826911) (lf 13087604776) (lf 1044928033423917192)) (node (lf 3691405331) (lf 1958123) (lf 139652204838996) (lf 3691405331))) (node (node (lf 6493974569610265067656) (lf 6778626117) (lf 3187075) (lf 6493974569610265067656)) (node (lf 303139) (lf 5839167571) (lf 3277179) (lf 303139)) (node (lf 4094009381) (lf 53332622934096) (lf 12080472116) (lf 4094009381)) (node (lf 3691397158) (lf 140203773452463) (lf 126459138850916) (lf 3691397158))) (node (node (lf 10182981046450943836164) (lf 56630687948871) (lf 3227941) (lf 10182981046450943836164)) (node (lf 88255274378863047984037892) (lf 6308946002) (lf 92369446043676) (lf 88255274378863047984037892)) (node (lf 11879702695) (lf 1044961022799544484) (lf 12885450816) (lf 11879702695)) (node (lf 11658630518499585720348) (lf 811091) (lf 16913465464) (lf 11658630518499585720348)))) (node (node (node (lf 13221568645) (lf 69823350956087) (lf 16980598971) (lf 13221568645)) (node (lf 51129505521685) (lf 1053962173398220994) (lf 3162443) (lf 51129505521685)) (node (lf 127005338443943) (lf 53332555702301) (lf 1335382) (lf 127005338443943)) (node (lf 11879686313) (lf 8121032805) (lf 16644595832) (lf 11879686313))) (node (node (lf 11342520453) (lf 12953559217) (lf 2089209) (lf 11342520453)) (node (lf 53330676293649) (lf 6375989319) (lf 3342691) (lf 53330676293649)) (node (lf 876589) (lf 69825498701911) (lf 126455112319016) (lf 876589)) (node (lf 32988906012708) (lf 16980484325) (lf 876630) (lf 32988906012708))) (node (node (lf 7674638256168252833928) (lf 55531042086981) (lf 3260675) (lf 7674638256168252833928)) (node (lf 1351843) (lf 5839151123) (lf 92368640737296) (lf 1351843)) (node (lf 12685025453) (lf 1859683) (lf 12885426230) (lf 12685025453)) (node (lf 4228341787) (lf 1958125) (lf 16913301604) (lf 4228341787))) (node (node (lf 12147925125) (lf 5436399625) (lf 3309863) (lf 12147925125)) (node (lf 99517145063557) (lf 16711885013) (lf 13087506460) (lf 99517145063557)) (node (lf 16040452263) (lf 56631493189671) (lf 123158187999296) (lf 16040452263)) (node (lf 103916399665309) (lf 2056439) (lf 103916399665309) (lf 103916399665309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd220dc3b50835 0xcf417a45fd84e6 0x3fc0e7427784ee 0xb5c17b45ff810a) (w 0x180e1f984328c03 0xbea302c2070391 0x4440e9460784e6 0x121c07b8145044a)) (q (w 0x116c22b845d08e6 0x752304c00308aa 0xfec17b460b87ea 0x183e0d781d48c1b) (w 0x162a308c2d705d1 0x53a067c5d3019e 0xbd2115c22b045a 0x1354250422d85ae))) (q (q (w 0x130e26584c28c27 0x10ca30ac3f3085d 0xe5c2e44617843e 0x13e404185008c33) (w 0x66e0cd814e8c37 0x8a230ec1af0385 0x8a61fa81b1085e 0x187e2ac80830b65)) (q (w 0x18862ae80830b6d 0xa4424584b7094d 0x11942464623828a 0x180c17a448d828a) (w 0x189e1fc836e8c4b 0x186c03d807d0a99 0x14a42cf80088c37 0x18a619f835a8b3f)))) (q (q (q (w 0x18ae06f80e1026d 0x10ca316c2d705d5 0x122c0a2462f882e 0x18c630182f68917) (w 0x164e28f85930011 0x6bc319c1ef0381 0x18de0d781c08c6b 0xbd231cc21f03a5)) (q (w 0x184c263463b867e 0x18f61e686138522 0x18e431fc3f50c2d 0x7bc11e4641867e) (w 0x191605f835a8c87 0x121c323c4d108b5 0x83c0a746498006 0x103c21382f08c97))) (q (q (w 0x192a213c1cb039e 0x191c25142018402 0x6fa323c2910006 0x964173464b835e) (w 0x193e0d781d28c9b 0x80e1018213029d 0x118a109c0ef06dd 0xfdc1b5446388ca)) (q (w 0x3bc095446585ce 0x194e10f864e8ca3 0x195618e807105d1 0x160232bc3f503a5) (w 0x108c0a7465984b2 0x117422d80028cb7 0x117624684ce88b7 0x53a32ec2590ad1))))) (q (q (q (q (w 0x19240a2465f823e 0x1986167835c8c93 0x198e073825306ed 0xa42243c4870289) (w 0x7f40a744a38946 0x8340ff814e8ccb 0x83622385fa83ff 0x24c1884667887e)) (q (w 0xd2e210834b0623 0x2ba210c3bf06e9 0x6b40e646698086 0xf1e1e383748cd7) (w 0xa1fac3f50865 0x184222ac45708aa 0xee432d4457863a 0x196e16b82f88773))) (q (q (w 0x5d41e6821b08b9 0x75a22ec42f0866 0x9a41bb466d835e 0x19c60d2805a8cdf) (w 0x1912339c2cf06b5 0x9a41794645859e 0x14ec19f85468ceb 0x19e611784368cef)) (q (w 0x16222bc07108ad 0x10402e4059807a 0x19f60c5823c8cf7 0x19e233fc04300b1) (w 0x5f402a44238846 0x1996102866480ab 0xdb233cc1ab0cf5 0x2d21fcc1c307f2)))) (q (q (q (w 0x13c02e467b80a6 0xf5e1eb814e8d03 0x1a0e10485f10cc9 0x5240dc810d038d) (w 0x1a161fb83848293 0x1fc046801d0395 0x1a2613783928d0f 0xbe2345c4090391)) (q (w 0x2440f1468d8d0a 0xdbe129836e83c7 0x6e00d801d039d 0xbe200ec0910159) (w 0x10340e3468f84e6 0x1a4e20681ca8d23 0xa22231c4630005 0x52c10a46958072))) (q (q (w 0x1a6601080ae8d2f 0xe1613983610709 0x177a177c01f05dd 0x58c086469b84b2) (w 0xf7234ec0df0042 0x93413d43dd876e 0x9ae125826a849b 0x482136c24b04d9)) (q (w 0x384091412181c2 0x43606f810c8247 0x1812085c0df0215 0xebc1de427b80f6) (w 0x181620181c8877b 0x46a08ec0d90239 0x90c131411b81b2 0xf3e1d883ce84c7)))))) (q (q (q (q (q (w 0xd8a1e6c3b10799 0x35c07b43638766 0x3e606b80f881ef 0xe1233fc0d10cfd) (w 0x5340a443858732 0x5360d782288293 0xa06bc0d70c11 0x1164001422988c2)) (q (w 0xe22f800288b3 0x51222fc4830289 0x12240a24461890a 0x120e24f8290828b) (w 0xa42242c4a10521 0x129c1484489894a 0xa462548290893f 0xd8a250c4bb06c5))) (q (q (w 0x12f41b144a5897e 0x129e26b841a86c7 0x106a254c4db0835 0x134c22f441b89b2) (w 0x120e269848288bf 0x116223ac4d508e9 0x1354230445989aa 0x121626a848488c3)) (q (w 0x11da235c4d108d5 0x134423e447789a2 0x1276268849c88fb 0xa250c4d10941) (w 0x132c0a240038996 0x12262658488828b 0x8a2258c4b70961 0x12dc24f4229896e)))) (q (q (q (w 0x126624d8498893f 0x1202237c49b08dd 0x126c23644818936 0x125e24d849688db) (w 0x22248c49b0921 0x93c00442998532 0x92e1258008849f 0x22128c2510011)) (q (w 0xa740044295852a 0x126e29b8008853b 0x2225bc59b0011 0x15e400444bb8b1e) (w 0x12fe2d18008897b 0x22265c5a70011 0x165c00444d18ac2 0x2627f800889a7))) (q (q (w 0xa7a26ac51b053d 0x149c26a4007800e 0x9460728250853f 0xd8a252c0dd0949) (w 0x374250436381ba 0x126e288849a81bb 0x12ea250c523096d 0x146425e44b78a3a)) (q (w 0x12f629684be8977 0x134225fc5310995 0x148426944cb8a2a 0x2627a800889a3) (w 0xdc21fcc0ef07f1 0x189c0df44d381de 0x7bc28644d581de 0x6cc0d8864889af))))) (q (q (q (q (w 0x17b4003859e8363 0x6e41e0821489b3 0x1a4c0e781cb06ea 0x155210ac3ad0202) (w 0x9d422d44db84e6 0x13fe17b82fb05be 0x72a28dc2590bc1 0xe7c2f0451d81fe)) (q (w 0x14de1cf85688a4f 0x154a179c24b05e5 0xe7c2ef4553873e 0x15e612982f08ac3) (w 0x5240dc8025038d 0x73c34e80ae804b 0xb6c16c86468293 0x6e401281c885b3))) (q (q (w 0x6840ca814e804b 0x68610b8240832b 0x78a16dc33b0c5d 0xc5414841e38372) (w 0x165e0db81d48b1f 0xd622cdc33b06b1 0xfec0ea459f8626 0x7ec0a284928b47)) (q (w 0x166e18b859a8b4f 0x12ea2f6c2b50099 0x44c0eb4609800e 0x17d400384be8c5f) (w 0x1926011826c8c8f 0x21c05782f1056a 0x1a860da83fc8d3f 0x1a8e0b6816f0861)))) (q (q (q (w 0x1a96123824305cd 0x1a9e1da83b10861 0x1aa624184c10779 0x1aae1d78155054e) (w 0x1a8a354c3af0d51 0x195e0b6816b0cae 0xdc2351c3cd085d 0x5541de46ad8026)) (q (w 0x19ae073866a82ab 0x10c2357c3b306d9 0x74a358c419079a 0xd841b646b382da) (w 0xbb412f82d88d6b 0x1432176c6a505d2 0x1ab235bc209040e 0x8040e646ad81e2))) (q (q (w 0x1aee16584a28d73 0x15cc35ec44b0abd 0xaa415583708d7f 0x168422585768d83) (w 0xed41d8842e8aef 0x1b1620c84328d87 0x10f42f946c78436 0x1632364c5ef0b0a)) (q (w 0x17ea365c4390896 0x1b3e2c586cd8886 0xaac1b546cb8d96 0x1b4e0f282388da3) (w 0xd041ad82bd085d 0x1abe1d786ae8dab 0x4b236bc0290495 0x1c25046d98022))))))) (q (q (q (q (q (q (w 0x1b761e884368db7 0x1a0e104852d0d05 0x182236bc0df0dad 0xa9c23246098b0e) (w 0x13241e644658546 0xebc1d9836a8993 0x1b8620c84308dbf 0x1b8e02882d100b5)) (q (w 0x1b9626e833309e1 0x122a373c4cf0799 0x8ea374c185030e 0x1c2c946eb8442) (w 0x87411d46ed8b82 0x1bc620284368ddf 0x752379c41f0851 0x1c136463f8c7e))) (q (q (w 0xd0419d849e8deb 0x1bbe0c286ee8677 0xd7237bc2cb06b5 0xb1c21b46f98626) (w 0x68c0cb814e8df7 0x38c06f81c6832f 0x1bf620481ca8347 0x13d627a82070345)) (q (w 0x48231fc21f0c7d 0x5fe1c7838902fe 0x36606c80db0c71 0x16a06dc047015d) (w 0x73237fc199009e 0x74a380c69d081e 0xe0a381c21d022e 0xf3a382c2bd0572)))) (q (q (q (w 0x6402d4707898e 0x64026470980ba 0xdaa026c05b00ba 0xe7429f405b8776) (w 0x1c3622585348e17 0xbc2387c69306ed 0x1a142fe471185c2 0xf0408383748d0b)) (q (w 0x1c4e1b28374820f 0x484027817700ad 0xc1418582e88e2b 0x1c5e08a81d68617) (w 0x1c6617886d7039d 0x73a36ec4110db9 0x774350471b8202 0x1c760cc80568d43))) (q (q (w 0xbe238fc1af07f9 0x18ca390c247048a 0xbe42c8472380e2 0x10a2392c247048a) (w 0xeb433747278666 0x1ca610f82368cdf 0xfba395c21f0471 0x62c11d472d87aa)) (q (w 0x190608a86408e5f 0x72a115c22b0481 0x64c09147318202 0xdda399c13b026e) (w 0x87c0ea473586ca 0xb4c023805e8e6f 0x1ce605e8238808f 0x1cee069807b0159))))) (q (q (q (q (w 0x72a39ec3c106f5 0x1c25b473f8106 0x8bc0f145b18b62 0x4040dc81c683c7) (w 0x63e0c7819a8e83 0x66e08f81930271 0xa421c4c4110711 0x188a3a1c2ab060a)) (q (w 0x42a3a2c223044a 0x84427e410b8052 0x53c10186f28e8f 0x1ac03984628de7) (w 0x8400c81328e93 0x6c60d881c08033 0x8a423b862f01ed 0xbe23a5c48b090e))) (q (q (w 0x18c23a6c1d70062 0x1802318c21f067e 0x22428e474f867e 0x147630a82f68113) (w 0x10a206cc0d90a25 0xc4c1ab451383ca 0x10e406c852e8ea3 0x9aa06cc44b0a2e)) (q (w 0x36429542b38566 0x8ae065822a81b3 0xf3a28bc1fd0e81 0x644340452b8c26) (w 0xff2309c0410a5f 0xa941924681882e 0xae41f9863a8ea7 0xa413546d58daa)))) (q (q (q (w 0xd8e12483628eab 0x129206ec24901b9 0xeac0cd42498492 0x1296103873a8337) (w 0x1ad21d7c3af0e85 0x20c1794397872e 0xe34200839085e7 0xe461528464871b)) (q (w 0xb9a232c0ef0c39 0xd416c87490b1e 0xa0c14282cd0596 0xa4216cc0d900e6) (w 0x84a18ac3150636 0xe94385421386c2 0x1ad608a866c8b1f 0x70a385c24907f9))) (q (q (w 0xb5c326473b81ea 0x31e06380ae8e87 0xe123abc0cd0119 0xac43aa4759822a) (w 0xe0e13983828eab 0xb542bc475b86c2 0x1b6a2bcc2f50506 0x12d41a345db8bb6)) (q (w 0x16942f984b5890a 0x1d760db81d68db7 0x36422a846900e9 0x3e60a880f88ebf) (w 0x47c2e583850b71 0x19940c78133021e 0xfc00285cf0b92 0x20c07f81cf0372)))))) (q (q (q (q (q (w 0x354046418f8112 0xcfc30340d585fa 0x1b2c2e285e70ccb 0x8cc11f813b0756) (w 0x3fc0e7820901fe 0x3fc349866f031e 0xbc20c7c083007e 0xa5414e824b066a)) (q (w 0x72c071840f047f 0x8fa337c2070412 0x19bc06f82070412 0x37c1278083031e) (w 0x63e0c780830cde 0x8ac11fc44b0be1 0x73c07d81a90457 0x63e041818f0346))) (q (q (w 0x10441c983b707ad 0xf5e118867a876f 0x19be20b8343085d 0x188a218c60b0861) (w 0x182e06c8343068a 0xd62205c40b05e1 0x117233dc35b054a 0x36422a445d81b2)) (q (w 0xe06c800288ab 0x118a22cc0d908b1 0x36422d446381b2 0x8a606c822888b7) (w 0x1232245c0d90915 0x364243448d81b2 0x117e06c845e890f 0x512230c0d908c1)))) (q (q (q (w 0x36427f414581b2 0xbb606c82ec89ff 0x1ba2311c0d90c45 0x3642d346e981b2) (w 0x1d1606c87448b4f 0x1d220d8c0d90361 0x3643a5474981b2 0x8a423f811a81b3)) (q (w 0x1d8624484ae8e97 0xb3c27847538ea6 0x5940ae83ee8ec7 0x3dc114847882bb) (w 0x11e619f843482cb 0x1ba23b2c4630521 0x1d9e11c823d0432 0x1da616582710505))) (q (q (w 0x197a3b5c0ef0385 0x197e1c680e181c2 0x6fc0e0801102c9 0xbac0de837082cb) (w 0xbd20dec259073e 0x9223b6c34504e2 0x1dbe13982750e92 0x128a3b8c0f3037d)) (q (w 0xf323b9c33d0672 0x9543b2416f82de 0x1dde1d3838a8eeb 0xe4a3bcc25905d5) (w 0x4540e9477b849a 0x20406a477d835e 0x1e06137838c8eff 0x42e1ba810b06e5))))) (q (q (q (q (w 0xe323c1c4490be1 0x10e42f841218242 0x1e161fa81d28be3 0xbc20e3c1ad038d) (w 0x6b40ea436f86de 0x1e2616e82f48f0f 0x1e2e0ab815906d9 0x1e360f381ed0919)) (q (w 0x4da3c7c6030bf9 0x173a3c8c03f01fe 0x9cc34245cf8f06 0x9e613c868c8d0b) (w 0x7620e3c0e7038d 0x10d2346c115043e 0x3bc0df4783843e 0x17f41fb83828f27))) (q (q (w 0xa24154835c8f2b 0x1b441ae4797859a 0x23a368c2cd04ae 0x86c245408f83be) (w 0x96c23141df8442 0x8860a881be8437 0x17d419f863f0add 0x8fc2c3456f8b9e)) (q (w 0x188a11fc5f10ade 0x48a2b7c33d0672 0x48e09d81330756 0x1cba08cc11904f1) (w 0xfec32a4587817e 0x8fc2e045cf8e46 0x8f40f881de847f 0x3407881308b83)))) (q (q (q (w 0x17d618483fc8be3 0x122624484af0645 0x17ea32ac28f0645 0x5bc37047238882) (w 0xd72397c1df068a 0x97c17343918722 0x118c18a829104bf 0x1d1e10487468f33)) (q (w 0x16323cdc4390b19 0x5ac08e479d8876 0x4b20b5c12d0262 0x1054217479f8062) (w 0x11242ea47a18852 0xa44240816a8f47 0x1e96151835c82d7 0xa423d3c41b07f9))) (q (q (w 0x10c41d887a984aa 0xafc3908343043e 0x4ba390c2d705f2 0x4c207cc12d01f2) (w 0x170411d47ab82ae 0x51424945c18dd2 0xef20a2c15303f2 0x7120fcc1c502b2)) (q (w 0x1a6a249c1ed01e6 0x81c0a447ad889a 0x9c43b2414980f6 0x10f42ea47af84b6) (w 0x10e42ba47b18ba6 0x1ed63cd858a8f67 0x5223dbc1dd07f9 0x10f4287414981a6)))))))) (q (q (q (q (q (q (q (w 0x157c3dcc1490a1a 0xc6419087648f77 0x11242bf431980de 0x1b6600686d88f7b) (w 0x1efe00680110261 0x15fa3dec7bd0b15 0x10e43d147c18876 0x1f1622085d28f87)) (q (w 0x1f1e1da83b307f9 0x1f0c3e4c7c50bf5 0x3a40f681c48f97 0x1f3e20b82908f9b) (w 0x9543d7876f0d01 0x1f4603582d704b2 0x7e607781f907f1 0x3bc0d780e901ad))) (q (q (w 0x10640ed843281af 0xf441b2838883b7 0x9c42414389874e 0x1f4e15483230956) (w 0x9c4139849f06c5 0x1f5424f87a68fab 0xa2c32a47d784e2 0xa44240811c8cab)) (q (w 0x17d208ec27104e6 0x3bc15487af06c6 0x1f1c30e82e905d6 0x1f6613982d7035e) (w 0xc240eec1dd0951 0x1cc076861c8fb7 0x1f7e3d482e68fbb 0x6cc3eb87b70381)))) (q (q (q (w 0x1ede16b87d50f5e 0x1f562ae84390ab5 0x152c28c86b90b15 0x10e43e246b9847e) (w 0x1ede13a87b68f8b 0x1c9417c84390bde 0xbac17482a90616 0x1edc17c47e185ae)) (q (w 0xaa43f085f30f6f 0xb5c17482eb0616 0x9d43d747e18e4a 0x9d416c47af84aa) (w 0xb6617383150e92 0xbe23f1c4390ae5 0x17cc3f2c2d70f5e 0xcf416c87250672))) (q (q (w 0x17cc2fd84490baa 0xb5c3f0806b0fc6 0x195216cc6010e4a 0x7bc262833d0962) (w 0x71436083bd0d52 0xba41fc830b0f9a 0x1e7a1dec0ef05ae 0xd9c34d402f805e)) (q (w 0x1b040f686a887f3 0xfe417384d309aa 0x11042e9833d0672 0x180407782d70872) (w 0xbc17c43f98e4a 0xcf419c8799005f 0xfe42fd84490baa 0x1abc1de807300d6))))) (q (q (q (q (w 0x1c9416b82d901de 0x11242b342d98c02 0xb64300833f077b 0x112c2bf42d98ae6) (w 0x174a357c44907f3 0xcfc357858b08a6 0xb6630082d90d96 0x1f023ccc44d0ba9)) (q (w 0x1e642c6479f887a 0x144c0e047998f3e 0x1e7e3e982f88a27 0xff4161838706c5) (w 0x129c3ec82910222 0x8a423180d701b2 0x7ac04d80630006 0xc2c3a687c70fba))) (q (q (w 0xbac15481af0382 0x187407482d705d2 0x1e7c19f87b68007 0xbac18582a90006) (w 0xb5c0d787c705d2 0xe1c0ba83ce8007 0x1dbc1b181150efa 0x6bc147830d07fa)) (q (w 0x12a2253c4cf05ae 0xe1c12483fd03c2 0xff20f0c1af0c9e 0x49c12481bf03ba) (w 0xb0c14381e1022a 0x6bc1a382bf0576 0x1d2425381dd8972 0x78616b806b0452)))) (q (q (q (w 0x7841a183450f51 0x1d2416b81af0f8e 0xb5c0ee41e18e4a 0x10b438541dd8e92) (w 0x129e0eb81d5022a 0x784173830503ba 0x1f7430080030e92 0xb6416b81af0e9a)) (q (w 0x95417341dd8e4a 0x77419e8773062a 0xc035874908b6 0x1f1c3ee86010e4a) (w 0xb6416b81af0e9a 0x1b0418283228007 0x1c407782d70c9a 0x77639287490966))) (q (q (w 0xcf43b9831504bd 0x1ac3a4845b03ba 0x1d3400180ef0c3a 0xb640d787dd0f8e) (w 0xe300872505ae 0x1dda0eec2bf05f1 0x786208836507a2 0x97e13a80350509)) (q (w 0x154216cc115070d 0x9d417c43238892 0x1c2e3578572870f 0x1dbe19f87b30ae5) (w 0xc623bbc40506e5 0xef42b9431980d2 0x1e7e21c855c8efb 0x152a3dbc33f0f65)))))) (q (q (q (q (q (w 0x1df23e0c55d087a 0xff23e3c6010ede 0xe9c1b947cd885a 0x17a41b283bf0fa7) (w 0xb0c16c84390bc2 0x10ec2e642c3857e 0x1b6e16186db096a 0x4c40c3872f0dd1)) (q (w 0x13342318015001e 0xd141c3849f0522 0x87c34685970d4e 0x12d2353c2530db6) (w 0xb0e39286c90586 0x1b260db87cd0b2d 0x86e16b83630436 0x118c00a800f0259))) (q (q (w 0x45410d412d8eba 0x86e24f8291025a 0xd1439282d7070e 0x173422685848db7) (w 0x1a9c16186db0e5f 0xbac15482530616 0xb0e39282d705d2 0xe1c3e483450435)) (q (w 0xc2c15482c30bde 0x1c9416b82e905d6 0x3600682888437 0x43c08a81e10bcd) (w 0x76408984628587 0xc2e10f85970e42 0x1182353c7250026 0x1d7c26387bf030e)))) (q (q (q (w 0x4441d88319079a 0x76421881b50226 0x1b6e10f872503aa 0x1c86052809f0471) (w 0x1a3435386db05cd 0xb5c1a2821f0b2e 0xc3e387cb0436 0xd943e946a78c02)) (q (w 0x53e11f814e8f97 0x7fa101c23f0405 0x8fc10041ff847e 0x1e11f80068403) (w 0x1bd20cac23f0329 0x8fc0cb46f5847e 0x1bce11f86f2832f 0x38232fc23f0cbd))) (q (q (w 0x95424f40e1847e 0x1cbc3d786c906c6 0xd141a1872505ae 0x1a9c3cc423f8f32) (w 0x36152800c8f33 0x1d7a3e6c2a50505 0x97c18c8489001a 0xd141a1800d8e4a)) (q (w 0x1cbc16b82e70f32 0xc3e3821b0d4e 0x49c0ad47d38c02 0x12340fb82890252) (w 0xab415582a5092e 0x122425381110446 0x1a4030875d0b2e 0x1a9c392872f0fa6))))) (q (q (q (q (w 0xd141a180030436 0xb5c3e382e70f32 0x1cbc3d441298c02 0x4a411f82f882b7) (w 0x180435387c705ae 0xd0c353815a8253 0x9e40968799068a 0x180409481150e4a)) (q (w 0x1cbc18c415b8f8e 0x56c17386d90ebe 0x4a408a875d04f2 0x86c3538799068a) (w 0x1c94001860105ae 0x1c943f241298f8e 0x56e30081290672 0xb620fbc43d0ab9))) (q (q (w 0x1d211fc3b104e6 0x1b2a156c75d0db2 0x180409482d9867e 0x2f43d28290887b) (w 0x4c392875f08c6 0x86412a87d68e5f 0x1e66030859705f2 0x1f1c39282d702b6)) (q (w 0x18040948339067e 0x10e42f9415b887a 0x8ec0e883fc8f4b 0x74635086e90836) (w 0x11b41b18767055a 0xd4c18d8315093e 0xb5c0ad82e7063a 0xce419e87250006)))) (q (q (q (w 0x4a419f843d0f4a 0x4b20adc6010f8e 0xe1c1b1876703a2 0xd4c18d8315093e) (w 0x1e940ad82e905d6 0xcf43e3872505ae 0x10f43008339067e 0xa0407c415b8252)) (q (w 0x2f423982e706ba 0x1b643af8455063a 0x8fc14840f98e4a 0xba4175831b025a) (w 0x4543ae827901f2 0xcf419c843d02b6 0x180416b87c70252 0x1b3a07cc7250006))) (q (q (w 0x4a607c8601067e 0x128c23180dd0d91 0xd0c1a283870522 0x162c2e984450bf6) (w 0x180439282d70bde 0x4c3e3812901f2 0x1a400640dd84aa 0xc1439280030912)) (q (w 0x3630082d705ce 0x58c02581950455 0x2bc0e780910042 0x156c35b84f5094a) (w 0x3415083210a1a 0x3e4001858b019e 0xb9c189812900ca 0xa0a006c2d701ba))))))) (q (q (q (q (q (q (w 0x3415f82bb01ba 0x1a3c07c85ef0c02 0x1c943d7400d85ae 0xcfc10d87c68097) (w 0x36300800d0d96 0x165c0ec81130e5d 0x37610e848a819f 0xb9c03483870e5d)) (q (w 0xc16b831d05d2 0x180419c833d0bde 0x4a607c800d0d4e 0xcfc02580610fad) (w 0x1c94067821905f2 0xb5c17482e70bde 0x1a9c3008339067a 0x343e3800301f2))) (q (q (w 0x12e16b82e704aa 0x33e2fd82c30bbd 0xab417583870259 0x12c18a846d019e) (w 0x1a9c19e833f0252 0x3e400687c70bde 0x1c94001860105ae 0x12e16b864d001b)) (q (w 0x15442bf81490a09 0x3e612c800c819f 0x156a094c2590dbd 0x894305412d8f82) (w 0xbc0da81d901d6 0x1f020adc74d0226 0xcfc18e85730f76 0x1ec42bf41638626)))) (q (q (q (w 0x746226855a836b 0x58c385421b8aa2 0xd9c09286010006 0x1ed20b1c04b001a) (w 0xcfc18e812d0f72 0x12c18983670006 0x4b600681250c02 0x4b40da844d0f91)) (q (w 0x8ac3ce858a8457 0xc620dac12d036a 0xc843d682eb02b6 0xb5c2e981490a1a) (w 0x12c18983670e4a 0x6d41a2800d02c6 0x526092812d0c02 0x56e3a681c7005d))) (q (q (w 0x33c0ad83190ef1 0xd9c392800305ae 0x340b1804b0626 0x18040da8345025a) (w 0x11340a48209024a 0x4b4001821b0292 0x1802067c12d0f7a 0x554356412d8ede)) (q (w 0x5640fd41498be2 0x165c093821906e2 0xab40a480750512 0x13143b380f905d6) (w 0xc5424f846d092e 0xc741a883530636 0xcf419c812d0096 0x1c94001860105ae))))) (q (q (q (q (w 0x1752025c0cf001a 0x12c1de40f98872 0x12c3e441278ae6 0x4b402587c2825b) (w 0x1c94130830a8097 0x33c0258601001a 0x1b6c175412d824e 0x1a342cb812d05ce)) (q (w 0x49c0258345043e 0xc30082d7019e 0x1d32001c00d0252 0x12e3a4800d835e) (w 0x33e08083ad0e1d 0x38e07180df0395 0x49e1d680fd0e79 0x4a6145828d068d))) (q (q (w 0x4b60e780ff097d 0x12a0a4c231029d 0x33c34d404b85ae 0xc12980650a8a) (w 0x55616b82e70c22 0x1d7410e868f0235 0x11f403a80010b2e 0x2f4009877308d6)) (q (w 0x15cc025855a82b7 0xa8c14886110d4a 0xb9c3528339067a 0xc04046416385ae) (w 0x19417184e30082 0x6d4025815a836b 0xcf41a784130522 0xb5c17386a50672)))) (q (q (q (w 0x151412a80bf016e 0x58c1ae82d705ce 0x1b2c308800302aa 0x58e1d4873482b7) (w 0x8da0dac0070979 0x5960df816502a2 0x4a416b81dd0969 0xdfc08d41298972)) (q (w 0x7540eb821d038f 0x79c0f6848a83bb 0xff40ee82f883cf 0x8a423f8129061a) (w 0x1ac025800d035e 0x56c00185730ab6 0xba417380130e4a 0x4a616b86cb02aa))) (q (q (w 0x5561d683bf06f5 0xbe40ee82190f4d 0x1d400080610b2e 0x1d621c812880c3) (w 0x15a20adc0030a8e 0x1e620eec253019e 0xb5c30882e70e4a 0xb9c39282f90f5e)) (q (w 0x1d0c0ad81dd05ae 0xce4308806505ce 0x146a0adc6cb05ae 0xb9c1b381290872) (w 0x10ec29e41dd85ae 0xde20fdc0030a8e 0x40438d8693084a 0x82421d85c88413)))))) (q (q (q (q (q (w 0x86c10485e08437 0xb9c129806503f6 0xb5c0ad81dd05d2 0x12c030415b8252) (w 0x127c148846b08fa 0xce419e82d70ee6 0x33428241dd84aa 0x1c940ee41fb8186)) (q (w 0x15d400182e70026 0x56c174855d00e2 0x1e8c03a82d70d96 0x137203ac12900ea) (w 0x162a094c0c30192 0x2c2ff820700c2 0x15142868573097a 0x56e06184f680c3))) (q (q (w 0xc16b843900c1 0xc6c182849f063a 0x1c9418a846d0902 0x62030c33d00ea) (w 0xf5c05a817900aa 0x7fc05480430462 0xfc07f85ff0056 0x1ec06184bd000a)) (q (w 0x94c21c85450a1a 0xc7419b82d705d6 0x66030800300ea 0x1f12015c4390ba5) (w 0x4040b140198032 0x186129865900ab 0x2c4101819100ad 0x2a602180ab015e)))) (q (q (q (w 0x15a00cc0190fa9 0x67c0a740b1809e 0x23c03141638326 0xbac00a845b0b2e) (w 0x340d7804b0386 0x53a047c46f05ae 0x2bc05680450122 0x23c3f141798406)) (q (w 0xcf418a831b0946 0x1d4182831d0e4a 0xbaa015c02b0032 0xd1c15484b90e92) (w 0x12b20eec305096a 0x77432a84b3011e 0x77616b800d060a 0x826015843b0ae5))) (q (q (w 0x1d20e3c1c707f9 0x1c94015834f03ba 0x3da015c0190412 0x12a423983fd06d2) (w 0x7cc031846308aa 0xbac00a81eb0136 0xac038861d0382 0x82400681af0e4a)) (q (w 0xc1400182d70032 0x662ba801580ea 0x1574108807b0259 0xc542878773011e) (w 0xc1419e831d0636 0x1694001854700ea 0x1e8c00c80150bf6 0x55200ac0150bf6))))) (q (q (q (q (w 0x1c00440198202 0x5600a86008013 0xae12980cf0cb9 0x53a031c1ed0ee1) (w 0x46a00ec203003a 0x1d742cb807582e2 0x14f42268544811f 0x5400185350e9e)) (q (w 0x10b411281c68137 0x1f7a067c1d503ae 0x174a096c31908c6 0x114c00a833f0d5e) (w 0x73c07f84ba838f 0x1bc034812c83bb 0x184347858280d3 0xb5c1c3806905d6))) (q (q (w 0xd0c0ee87470e4a 0x1862c58015068a 0x71c030807f0975 0x7442a540618136) (w 0x5419f80610aa2 0x11242a240618c02 0xc00a833f0a7a 0x46c24086e680d3)) (q (w 0x7641c081730062 0xd1416b82f90862 0x1be0018015043e 0x180204dc25b0ee9) (w 0x11242b9406980d2 0xa24019808d0602 0x1224152841305c6 0xc62096c72503f6)))) (q (q (q (w 0xb5c172812d070e 0x541a28343067e 0xac034412d8e4a 0xae16b812d05ce) (w 0xddc1d4868f0ad5 0xb5c32e81010d26 0xb5c01582eb04a6 0x642b9402b80d2)) (q (w 0x19417582530cba 0x1bc034802b05ae 0x5d41e6401980c2 0x6600c86008057) (w 0x156a030c2490d01 0x6400a833f0646 0xcfc3be40198c02 0x49c0a74069802a))) (q (q (w 0x1a6034860080df 0xff412481bd0ee1 0x10b41118461075e 0x75423d848102e2) (w 0xb5c13980cf03ae 0xbe41a28725035e 0x1a416b800d0006 0x182067c0150032)) (q (w 0x96c12c809b08c6 0x33e067860080c3 0x541a183450135 0x1ac392800d05ce) (w 0x1a416b80cf05d2 0x1f44116409b8032 0x33c17382e90136 0x1c9416b800d035e))))))))) (q (q (q (q (q (q (q (q (w 0x560348019002a 0x178c12c80550bb1 0x15041d983b10706 0x661298003002a) (w 0xbac2ec80650e61 0xff40d680190dbe 0xc2a083b3076a 0xe00a855705ae)) (q (w 0xed41fe81af0ad9 0x5400183b305ae 0x5626d82f48007 0xe2a00cc0fd078d) (w 0xee40f1406987aa 0x2fc330409b829e 0x49e21c85f8819f 0x4ea096c44b0b11))) (q (q (w 0xeb41ba41bd875a 0xf1c0a741c7877e 0x5dc10087410d22 0x12f209bc1370276) (w 0xacc1ba4177807e 0x404315813683a3 0xdd401382b2826f 0x100c0e581dd86ee)) (q (w 0x3ec0a741e38802 0x8260e481cf0372 0x82c2a5421b83fe 0xf6c21b420b89f2) (w 0x71c01f82508457 0x4de08083ad026e 0x1cda116c365038d 0xf241c6423f835e)))) (q (q (q (w 0x9663a785fa84a3 0xcfc333425b8ba6 0x9e608781d684c3 0x13ba128c26f04a1) (w 0x7b407b42818c8a 0x53a0f6c1c10386 0x119a0cec19d0322 0x86406e428d88ea)) (q (w 0x132c03c80a881bb 0x71a054c0410a2a 0x3b406b42a581be 0xab6167869481af) (w 0x14441d084210a45 0x37e1ca80df01ca 0xa116c1010459 0x112c2c482b3873e))) (q (q (w 0xf641c542bf888e 0x107c304814f01c2 0xb9628c83ff083a 0x1624185c3a50005) (w 0xfba186c44b088e 0x1bcc1ea83198326 0x40c13582b1055e 0xd9400c81c706e6)) (q (w 0xe7422b858309fa 0x1abc1df830d0a6a 0xc1ca851905c6 0x16042a584470b12) (w 0x160a0e3c44b057e 0xe7c1ce8581045a 0x71c22385890006 0x71e225830d0a6a))))) (q (q (q (q (w 0xabe1e883d30c8d 0xac620e832b0851 0x52215fc10f04a1 0x43c1c64149845e) (w 0xc36027871c845f 0x79a18ec3a70e25 0x35c0df43218452 0xd1e03c86688657)) (q (w 0x14e02981810ef5 0x84a0c0c0230bd9 0x39415242138736 0xa96392875e81cb) (w 0x86a04dc1ff0135 0x68c10440e381c6 0x8261d0812a8347 0x23a029c17d00a5))) (q (q (w 0x88c370408f8002 0x86e20282e482fb 0x2a208ec2750239 0x1b0c22e40a9818a) (w 0x186121806085cb 0xccc0e4840f0e31 0x1d6a121c211010e 0x91408e43638732)) (q (w 0x94c3bb8428823b 0x1d3c2e843698626 0x10e422484470bf2 0xd34118822a86ef) (w 0x68e10081a28457 0xba2118c74b0ca5 0xe5416b862d06d2 0x10d2174c3770006)))) (q (q (q (w 0xcfc31d8785057e 0xc1d28546857f 0x198c0e2436986ee 0xe5403881ef0c5a) (w 0x87c15f43798006 0xda621c836886ff 0x14ca1ccc3a50a79 0xe540e3837f074a)) (q (w 0xe6416b83770006 0x163c1b483770006 0x42a1b4c3770006 0x5861b2831d02c2) (w 0xa1b4c44906d1 0xe661bb84390a4e 0x175a1cdc2b306ed 0xe6e1cd83af873a))) (q (q (w 0x15421d9c6190b95 0x15a21dac54906fe 0xb5c15985c906fe 0x71c1cc8003072a) (w 0xe6c22482b386ee 0x1c7a1cdc3770006 0xb9c0df82490fb6 0x18b42ba81af0096)) (q (w 0x9261be82d70b4a 0x8c21dec33f05ed 0x159c379800d02d2 0xb9c18983bd0a0a) (w 0xde4392806b00e6 0x71c16b82490c5a 0x641be8367024a 0xdcc129831d01ce)))))) (q (q (q (q (q (w 0xd940728439077e 0xddc001839506d2 0x8c41da855c8463 0xe6c0e382d70872) (w 0x11241bb8003072a 0x9dc02583148463 0x10e42f985e90aea 0x8c416b862d05ce)) (q (w 0x1cc19042498e4a 0x3438181bf00d6 0x17a42ba81af0c3a 0x10e439282d70be6) (w 0x924129815501ce 0x71c118839b06d2 0x552124c7d501f2 0x79412981c501ce))) (q (q (w 0xda416b82e905d6 0xc840b24155877e 0x194c0d7800d022e 0x172c2e68567043e) (w 0x55403580730e9e 0xda409282d70e4a 0x924118839b06ce 0xe742aa4155838e)) (q (w 0x5541bb80030462 0x6bc006816482ab 0xe742b5400d843e 0x556224815482cb) (w 0x17220e3c07b01c5 0x1d3c1d94231873e 0xddc00183990566 0x5560aa8369026e)))) (q (q (q (w 0x552124c39f075d 0x3d40d841558892 0x16020d8c493038a 0x614375427783de) (w 0xc9c19780088567 0x6c60f381b08013 0x79e0f481f10915 0xd0c16e8417061d)) (q (w 0x7ac0f9848a85d3 0x1cec12e862683d7 0xeac1bf42eb81ea 0xc3e10f833f0c06) (w 0xafe19f8603057d 0xc60eb803105f5 0x93218ac03708b5 0x3841c7838b058e))) (q (q (w 0xea41b283ff083e 0xc860c58130858f 0x9a4132829f0495 0x1bd412782f08497) (w 0xbd2127c29f000e 0x1322122c245048e 0xbec28e84ff0582 0xbdc0ba8602848f)) (q (w 0xc42134c2470a3a 0xa7e199841d05c2 0x6bc07780e901b1 0xb7417b40e98e4a) (w 0x1c941a182688583 0x115423480768623 0xb7c17b43698e4a 0xde6062817886ef))))) (q (q (q (q (w 0x19ec1ad859b0d75 0xe661bb836886ff 0x10d408782510c75 0x87c19f86390c06) (w 0x894088864e84a3 0xfd420a85128737 0x8a40f543a98866 0x129c0b8848c875f)) (q (w 0xb7c3ae859706ee 0x55c0d7846501ae 0x6bc317861d0c6e 0x1db4017876482af) (w 0x6cc00982570622 0x1e4c26a81c507f6 0x4e1d2872501de 0x8a20b8c23f0acd))) (q (q (w 0xc720d9c06700da 0x5c435741c5877e 0xc8c0b8c4490baa 0x6ce0d981ea8623) (w 0x582191c1af0f25 0xbd20b0c3bf074e 0xb3c27643b387ee 0xb541fb836e876b)) (q (w 0xe3e13c838e86df 0xe6c30e862f0365 0x192405543c7835e 0x1e2c35443d785e2) (w 0x84c3c9839704ae 0x84e1b0839f01de 0xd5c16682cb0521 0xdfc04b809f05d2)))) (q (q (q (w 0x6fc008846308b6 0xc41bb87250c6e 0x5143df4097835e 0x76c1bb814586d2) (w 0x1c9419f839b078e 0x84a1bfc1af0c5e 0xd8c1fd82dd0796 0xdc00b42138bfa)) (q (w 0x116c00bc0f104ba 0xc5c13882750946 0x15e418f80a1013e 0x66402640a186ae) (w 0x164086425d828e 0x53c0dc86b90d3a 0x19dc31f40598a32 0x79c3b342758a8e))) (q (q (w 0xb3418f835c878f 0xf1e37783c68797 0x1b542cd849f0b81 0xe419043d986b6) (w 0xf6e31f85668643 0x44431c866b0411 0x1ba439481e503ce 0xa24355813087eb)) (q (w 0x8a4078803706e2 0x3c624f825704be 0x13341fa81410d61 0x87c2cb808301e2) (w 0xd142e685950eb2 0x1efc1cc40f18686 0xddc111832a8283 0x35a114c1af0c5e))))))) (q (q (q (q (q (q (w 0x8a40df862f0d8a 0x8a636181af06ee 0x1e4a195c199029d 0x16042a583458c1a) (w 0x82e3a3820a87eb 0x76c0ab80d706fd 0x8a40d7803106ee 0x20c17840d7867e)) (q (w 0x8a621c854682af 0x8a4299842b04e9 0x185c29942298e1a 0x151c394853286ff) (w 0xd1e1a3849a87fb 0x4e19f82130025 0x1bfc34e8181084d 0x324041820f0402))) (q (q (w 0x13c1268120841f 0xf0c1e2804d00a2 0x1361ef83e707d6 0x10541e682250865) (w 0x83c02684290f42 0x3242af87590b06 0xb3c27280130a96 0xc4c04a85190452)) (q (w 0x127c26682c906b2 0x19ec2bb835b0daa 0x1b2c2c0859b067e 0x1a8a009c44b0b0a) (w 0x5643c5839707e2 0x7e40fa813d01d6 0x133400981db014a 0x1b5424f8495098a)))) (q (q (q (w 0x166c33d835906b6 0x1b2c19f85850aee 0x112c2c082290742 0x2863a880a08027) (w 0x20c107868b0851 0x69438484ba8243 0x1824028825d00b2 0x1340908327065e)) (q (w 0x1d642c180a10592 0x161428c85810aee 0xddc04180b7012a 0x112c05d84e50abe) (w 0xd14026c6cb067e 0xe84365833f07ea 0x112c00985810452 0x7e4026854a80b3))) (q (q (w 0xb34165849f098a 0x112c2c285810aee 0x27404c835705d2 0xcfc00980590146) (w 0x160411483a10d96 0x1c0405740138896 0x82c2a5804d8d3e 0x1d4c16e83bc80b3)) (q (w 0x19ec1ac835b0daa 0xcfc2c2857702aa 0x26622580130d96 0x13f403e833300b1) (w 0x2863b0832480b3 0xf341138499099d 0x48616d866f02ea 0x5aa09ec6c10141))))) (q (q (q (q (w 0x4f41ab82cd04fe 0x18ec2fe876d0242 0xd141b7802f03b6 0x2dc02c80ef01ae) (w 0x13f4199807d0132 0x16142bb81550026 0x8a41d086cb067e 0xc2009c44b0b02)) (q (w 0xddc12284630c1a 0x16636a835a805f 0xbc05280a7002d 0x15d405e83590ece) (w 0x19ec24f82910be6 0x1c9405e8359062e 0x2f41ad82cb0be6 0x26636383d8802f))) (q (q (w 0x29605e867b0d86 0x1c940528439002d 0x12fa00bc2290026 0x2960bc86ff0086) (w 0x14c4279833300fa 0xb40a040a78a1e 0x3bc0fc86510262 0x844199804c805b)) (q (w 0x186c2a484fb01af 0x1b1c31f86e9005a 0x2dc05f82c9014e 0x127c1ac83570982) (w 0x4c0aa80a10906 0x5c39282290742 0xb4412741218872 0x4f627980a705a6)))) (q (q (q (w 0xccc1ad80b7017e 0x4820a0c50f00fa 0x1b0c2f941218582 0x134c108855c82b3) (w 0xd5c0a082ab0562 0x29c166825707d2 0x2fc05b84390a1e 0xd84172416b8cf6)) (q (w 0xdac075c0eb07e2 0x76e15586c10552 0xa8c1b580eb06e1 0x5ac0ed8357054e) (w 0x8a41d080130242 0x3ae21c8159002e 0xa5c170809307ad 0xccc1ad8141016e))) (q (q (w 0xb2c090c50f00fa 0x15e4016861a8283 0x1ba414583a104e2 0xc9425784b10986) (w 0x8a40aa83570626 0x1b1c147828b02b2 0x3ac00b84390282 0x185431d402d8026)) (q (w 0x50401682b9057a 0x5c009843901d6 0xb61e38574802f 0x1c9418f80eb893e) (w 0x3aa0a0c5f3017a 0xb3439285f3017a 0xcfc21c814106ba 0x2f400b8339067a)))))) (q (q (q (q (q (w 0x4f20a0c0130452 0x4f6287807d0666 0xe43cb80a10cc1 0x30c14f813d017e) (w 0x55421c850f0be6 0xcf419f83370e4a 0x4c00b81410672 0x1cb200bc2290742)) (q (w 0xcfc04c41418332 0x4c1148099817a 0x10e42f085990bb2 0x185c2b4416b802e) (w 0xd640edc0a10612 0x1764009815500b2 0x10e42f0833f0b32 0xd5a0fac01702d6))) (q (q (w 0xcfc2cc85d903b6 0x13c33f84a083b7 0x15e413881da83f3 0x13ac0bc81f90592) (w 0x5540fa80b7017e 0x178419f85230026 0x141c03e83330872 0x8a41d2801702d6)) (q (w 0x76e19f805882d7 0x7c60f881870479 0x7d619f80bd0cf5 0xbc4055804304d9) (w 0xb442ed82e10126 0x13ac03e817903f2 0xccc29180b7017e 0xa840fa85070cf6)))) (q (q (q (w 0x10e42f0833f02d6 0x1b2a009c0170026 0xf3428e40178cca 0x1afc19f82bf044a) (w 0x131c00b8583074e 0x15dc009859b090a 0xcfc02c844b0b0a 0x66437940438d96)) (q (w 0xe9c18e83ef02ba 0xb3c2fe84e50b06 0x1d4c16e866f0792 0xefc0aa804309fa) (w 0x161428c85770026 0xd6418980590896 0x1b2c19f835b0592 0xae015842e8087))) (q (q (w 0x19ea055c3f30c06 0x2aa021c04305b2 0x9c40b5c49f099a 0x152c04180170af2) (w 0x28c04f831f0382 0x161439283570626 0x7d616e83fb0d96 0x127c26680170155)) (q (w 0xb740fa82cd0596 0xbdc36585850e4a 0xdc1398246802f 0x10bc0ba82890af2) (w 0xbc4129860307e6 0x11c406040ab85aa 0xab405582cd0906 0xb7417882530ed2))))) (q (q (q (q (w 0x1f417b872505aa 0x1b2c00b84fd0666 0x112c2c2870d0086 0xe9429a401785b2) (w 0xc7200bc0170896 0x9d4299404381ce 0x30404c802c8183 0xb2c21c8159093e)) (q (w 0x5c1ac835b062e 0x3aa016c3cb0e4a 0xce421c86770be6 0x5c016833f067a) (w 0xd62016c3cb0e4a 0x151a04cc339062e 0xe9c0a040c186fe 0x13cc2f4807d06f2))) (q (q (w 0x3ae1df850f0a62 0xb940c387ab0479 0x17f413f80c101d6 0x1d4c16e830905ea) (w 0x4c0aa82cf0596 0x56433d802d0e4a 0xb2400b83590626 0x13ca060c43906b6)) (q (w 0x14c416482cf014a 0xb4407540a58186 0xe414184f304e6 0xa843cb82a90c8e) (w 0x1f4052835d0142 0x143c2f9829f0666 0xcfc19e83390cee 0x55421c80c1066e)))) (q (q (q (w 0xb601687250026 0x58411a878f0a7d 0xd1c0f2821107fa 0x2dc00984390a8e) (w 0x137c05e84f70666 0xe600b802d017e 0x3c16f803508a9 0x1da425582f5050e)) (q (w 0xd6050832504e2 0x9cc39282690a1d 0x43c0eb85748183 0x17a41f283ed071a) (w 0x10e41fd80ab01d6 0xbdc03e827304de 0xa0c14480370182 0x5541ab80350552))) (q (q (w 0xb439280bf017a 0x5640098039002e 0x10c09840358872 0xbec139827f0a12) (w 0x56428786c70dd2 0xf343c1811c806f 0x14941da837902d2 0x4bc09880e7063a)) (q (w 0x9fc07586c70dd2 0xb240ac83bf04e6 0x1f426682cd0596 0x97c18a82848087) (w 0xb5416f82f104a6 0xdc03e804305ea 0xb2c166849f0946 0x1c9405f80bd006a)))))))) (q (q (q (q (q (q (q (w 0xefc01c8017005a 0xd621c81590026 0x13cc16982d10c8d 0xb0401a404381d6) (w 0xb0424f8036806b 0x241ab82b7059a 0x2f401a83130666 0xe400b802d0e4a)) (q (w 0x10e40ac8013077e 0x102c1f68372806b 0xa0c019825300ba 0x9cc0278199050e) (w 0xccc03e804306f2 0x143c29884f3053e 0xcfc19b8439077e 0x2fc05e80b70026))) (q (q (w 0xb401a8355002e 0x7943958532805b 0x9740ae814e8067 0x92c02882d107a6) (w 0xcc214841f083a 0xdcc132831d0192 0xb3c26f83bf06ca 0x163c1ac835b0626)) (q (w 0x4c01680df072a 0x13dc05e84390a8e 0xce01683a5002e 0x19ec3a9827d0f11) (w 0x5540ed835906b6 0xd62a385410e4a 0x51c0858211068d 0xd405f84df06f2)))) (q (q (q (w 0x10e406f801702b6 0x1f42c78365012a 0xe541df80330666 0xb41d28013005a) (w 0x10e41d286768027 0x14aa009c02d0026 0xfdc16e83830762 0x5e34285fd022e)) (q (w 0xb6051809f0c6d 0x190a019c06d05d5 0x4fc0a18585031a 0xbc22d8291091e) (w 0xb3c165867b06ee 0xc5c0d7803106b6 0x9dc31b403586b2 0xd601a806d0066))) (q (q (w 0xd42ae86210345 0x104064852f014e 0x4940aa82cf09e6 0xb2422587250026) (w 0xd621c853106b6 0x29a01bc0510cf1 0x2f405f81210592 0x112c21c80b70b1a)) (q (w 0x184c0bc4035806a 0x146427e84e500fa 0x4a405084170c2e 0xe6189872502aa) (w 0x1e1421a817303cd 0x2c25d821f0472 0x166c148849f005e 0x1c9400982cf0072))))) (q (q (q (q (w 0xd6402c86c30896 0xd41ad82c90cf6 0xcc1d78096809f 0x6bc01886c306ee) (w 0x2bc02484ba8067 0x146408f8203003a 0x1e042bc40498666 0x1e8204fc2c907ca)) (q (w 0xf241ef83d50406 0x29e16e816a8147 0x15e417a82cd0596 0x124051838d04de) (w 0xcc27e833300fa 0x160c1d582bf044a 0x181c11f85190b02 0x1b0c22587250026))) (q (q (w 0xce02780b7006a 0x3841d587910975 0x181c0a3814b0b06 0x14642a580830346) (w 0x112c019863f0026 0xd63d98033806a 0x1c94265800b04d1 0xce01980350c0e)) (q (w 0x1b41d4822503d5 0x112c365854b012e 0x56424f8291005e 0x1c941df81370872) (w 0xc4c1ad82cb0cf6 0x4c01ac359062e 0x1b431b404f8066 0x1441ee40ab83de)))) (q (q (q (w 0x32402086790a5e 0x15740d5830f07de 0xa4401780ab09c2 0xefc09b843902b2) (w 0xc5c0278725075a 0x19ec16482cb059e 0xcc009835b06b2 0x19bc0f98744805f)) (q (w 0x1b2c1e48097086a 0xb2416682cb07de 0x152c0d5802d06ae 0x4dc225858509ca) (w 0x1c9400983ad077e 0xbc05d80bd0066 0xc0c00b8042805b 0x10e40ac87530072))) (q (q (w 0x1c9400981550896 0xb24019867b005a 0xc4c1ad82cf0596 0xc6400e401786b2) (w 0x12400c80a3013e 0x1b2c303858306ca 0x2dc27e833300fa 0x4c07283bf075a)) (q (w 0xcc01680170896 0xf9432f85e8803b 0xb242bc826f04e6 0xde40a3814b0a5e) (w 0x143c279807d0082 0xbe07283ad0872 0xbc19984390a1d 0xafc3018014805f)))))) (q (q (q (q (q (w 0x2fc017821f047e 0x4c1d68137003a 0x5c05b802d0066 0x6340a68220802b) (w 0x190c11c816d02de 0x181c35f854903de 0x121424c8491098e 0xc5c21c81590522)) (q (w 0xd6433d82cb059e 0x4dc392812506b6 0x5c05e86bc802f 0x5e00a80330026) (w 0x10e40ac82c10141 0xd6c1ac867b0596 0x1af200ec72502aa 0x27c297402d802a))) (q (q (w 0x15ac0208379023e 0x181c03e833309c6 0x2fc07283ad09f6 0x4c00e80b7005a) (w 0x5600b80150066 0x160200bc3330151 0xcfc3cd401d831e 0x7da016c44b002a)) (q (w 0x37411c402f831e 0xce1e581ef093e 0xeac157822f03ad 0xd8414185e904de) (w 0x28415086d104ae 0x17cc19c833d06ba 0x1f414f80a5067e 0x178403180330a1e)))) (q (q (q (w 0x4c0aa84390be6 0xce419e833f066e 0x1c9400a802d035e 0xec41b185e28093) (w 0x240948036809f 0x188a004c3330dca 0x87410c81510f4a 0x190c0f78239037e)) (q (w 0xb2416682cf0012 0x4c024831306ba 0xce419e833f0e4a 0x260d7802d002a) (w 0xe1424281730e0d 0x13ca01bc04f06c6 0x17a40c4819b0082 0x8f411c836301ba))) (q (q (w 0x127c26381e7079e 0x143c0b483cb090a 0x178429882430346 0x10e42f9855d0c42) (w 0xcfc392801302aa 0xb400a8339067a 0x88401940098012 0xce0d7864303de)) (q (w 0x17a408782af0719 0xa0c137827303ae 0xd7405082a10552 0xcfc2f98339067a) (w 0x12419980a48093 0xcc287807d053e 0xeb416c84390be6 0xcdc392801302aa))))) (q (q (q (q (w 0x5419c833d067e 0x98a019c1af0012 0x1261438283001e 0x1e7a027c21908c1) (w 0x4c0048033026e 0x52004c015067e 0x2600480338f6e 0x126024849d0ee5)) (q (w 0xda404bc2df05f1 0x116204fc2730232 0x25e01d8467012e 0x7b2051c26f071d) (w 0x3c04f803b051a 0x9cc08c8283050e 0x3c04b403b835e 0x9cc08c8283050e))) (q (q (w 0xa7c09e400f8e4a 0xb405e80bf0a1e 0x10e400480b7066e 0x10a04bc015067e) (w 0x143c01d8333053e 0xd9c01680bd017e 0x4c0928155012e 0x10e40048355066e)) (q (w 0x143a016c015067e 0x15742c68243017a 0xd3c21c802d005e 0x2400a833f0026) (w 0x561ce80098066 0xe2016c39f0b01 0xe7c1678581006a 0x1642c280090026)))) (q (q (q (w 0xd6c164867b06b2 0x157c21c858d067e 0x944293402f8896 0x14dc0048395035e) (w 0xbc21c80090492 0xd6c13e86248067 0x15ac2f4833f043e 0x143c1638726806b)) (q (w 0x9440df81e503de 0xe541b28019035e 0xbd201cc0130012 0xd6c33d827d014e) (w 0x15b42ba833f03b6 0xd418e80e70072 0x1c940048033077e 0xce00a8439005e))) (q (q (w 0x155401dc21f057d 0xe5401985490aba 0x5421c802f0012 0xe7c09b801c8067) (w 0xe5401d8526803b 0x10e401a822d0012 0x5401980090026 0x4dc29b402f805e)) (q (w 0xcc0048013005e 0x542258582805f 0x24225802c802b 0x761a7801c805b) (w 0x79404e872709f9 0x86c0d7861d037e 0x39c132844b0a96 0xd9418e801906e6))))))) (q (q (q (q (q (q (w 0x741ca802d077e 0x540098009005e 0x8fc2f440158d7a 0x241ce85550872) (w 0x9240b28137002a 0x149a00cc0090026 0x154c0d782510872 0x157200ec009072a)) (q (w 0xc7407380390076 0xe5400e8439077e 0x5c271401d8012 0x2f4009801d09f6) (w 0x640178015017e 0x90c1cf8506802f 0x2f400c8017045a 0xbc0048013002a))) (q (q (w 0x4e1ce85e88013 0xd2a00ac0090d5d 0x168c347401785c2 0x159c00487c3043e) (w 0x5622480150012 0x5400484490b95 0x100c206817e802b 0x7600483f88033)) (q (w 0xc42016c00901f1 0xf6a017c42b0012 0xbc29e85c901e2 0xce004801d005a) (w 0x20c28281fb01ad 0xb4004802f0066 0xb42158310805f 0xbc2b340338012)))) (q (q (q (w 0x1e1c0e4402f8012 0xd610f823903ca 0x64409980ff09a1 0xd405c84e90082) (w 0x5404181a3023e 0xb42b380090a42 0xcc004802f003a 0x741218504803b)) (q (w 0x2411880090066 0x424268401d8892 0xd941d383bf06ea 0xcc0048015003a) (w 0x111c09640098892 0x1dac0d98792802b 0xb610f878e803b 0xbe16780bb06b5))) (q (q (w 0xce004823f0ae1 0x84402680c50501 0xcfc0048333010e 0xacc0f38238806b) (w 0xb342cd849f03be 0x7c405e86290596 0x167401a850b017a 0x242fc85430bd6)) (q (w 0x542fc80330ab2 0x111c00485d10872 0x88c21940158892 0x2fc33e40338832) (w 0x174a01cc1e5006b 0xaec1d9403b889e 0x242be40438e0a 0x5542a7404d8af6))))) (q (q (q (q (w 0x55425b40598a9a 0x5542d840878012 0xca400b40978dda 0x15940aa8562802f) (w 0x55400485aa813b 0x153c0048058813f 0x14a4223852c80b3 0x29e15487cc814b)) (q (w 0x1428f80870a59 0x1fc2c94005814a 0x29604181c8810f 0x127a054c03f0b25) (w 0xf8c1c940ab867a 0x9040dc81968183 0x17ea06bc20704f6 0x6a409a40df8012))) (q (q (w 0xee1a7803a81cb 0x3ae149829b0669 0x156a078c4470ab5 0x9341c4405980b2) (w 0x42e0ca805681f3 0xbba015c02b0865 0x54c11d41178102 0x48610f8586823b)) (q (w 0x8e01182b504d5 0xda021c2b90085 0xb1437d403786fa 0x1d540e24129849a) (w 0x7fa096c3bf0f96 0x1c6c10a838b023e 0xd9408081dd03c6 0x1d40eb412f8756)))) (q (q (q (w 0x91427f407583aa 0x1594394857c8263 0xe742f341358b8e 0x145c07080e4826f) (w 0x3861b281070202 0x3962ef83a10a89 0x742063c065018d 0x41e1b280550202)) (q (w 0x12c04780610c59 0x1db439281af0902 0xe942a2404b85ae 0xc0aa856080c3) (w 0xa441a1802a811f 0xf8409d402b899e 0x41c0978375003e 0x3841b280550202))) (q (q (w 0xae3e7802a803f 0x2b4011809100dd 0x46c0f28169018e 0xd9c2c58653001a) (w 0xb9c1898065019a 0x116423d80710a1a 0x954316806b00e6 0xe1c1d2804b0056)) (q (w 0xb5c3b685ef0ae6 0x7c2ad837d0bf6 0x1104047852d00c2 0x16841718003072a) (w 0x4da006c45302aa 0x36006800302aa 0x4aa00fc1470d2d 0x242d6402b8d66)))))) (q (w 0x2429c404b82aa 0x342e240558a8a 0x1c42035c2fd0b6a 0xb4c2e981b50df2) (w 0x17c371806b0592 0x62c27880c9011a 0x5f8306 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,163),(3,119860593524869),(4,139102516093015),(6,123703179010133),(7,31435871731116694447652880),(9,1144040757646008425),(10,1139536064345866327),(11,140202431127709),(12,1044962120431984808),(13,103366240837765),(14,2150185501824244315472405742198790),(15,1135012671898640540),(17,14228693133),(18,1026924081684324520),(21,31434100677034289236590628),(22,4685936917166730780727),(23,53332622417937),(24,423386197420032007),(25,69825297080375),(26,436884902009708561),(27,311992023466418580665611681858),(28,851233660249382929),(29,16913473761),(33,468430991934496847),(35,7563957791726800871560),(36,144297005566904261862805316873531551170626),(37,1139537157682937943),(38,1139516266961862720),(39,118780872779649556926545964),(41,1108012517094187151),(42,756671263690883112),(44,12080586804),(45,1067410293070250052),(47,343040020527412499440975289680596155310112),(48,138549740380265),(49,454899300049502253),(52,9076843046387410395302),(53,138553566371961),(58,10847144912743133675526),(67,12147925078),(68,959366238378991749),(75,1139530566720929996),(76,436899197472735261),(77,9408654724793481052317),(78,16980279350),(79,1139533859148005463),(80,262471399174598936929398964252),(81,74357498236005658978082866),(82,117110606307506),(83,57180846399558),(84,11342520406),(85,1002763471934474052089535889474),(88,6494042131851214160008),(96,9076847549987037954214),(103,53332488495121),(106,1013427027099943048),(107,7121298995897762578589),(108,144296340263207871467024384530026814652420),(109,66498484090639526938181777),(110,14905446628856175190060),(111,1144031411797172311),(113,815247201408360596),(114,1135032461698211945),(116,2150079035656319750811386629996548),(117,1135030266232430748),(120,16711581748),(123,10773348923201055662084),(124,140203236565198),(133,477901076192234601914083410056),(134,1026915284316102788),(139,972894631594369157),(140,468430991934283783),(142,292768064733552672),(144,4685909879623900274705),(145,792729203271565448),(147,139104864944248),(148,1148555360443359422),(150,1139537714687484116),(152,218259367059460),(154,1144019864240226352),(155,138553901129833),(162,1182081066944954317904660119170084953718407174),(164,140200551743650),(167,102266259734690),(170,16979255381),(171,990909030104334517),(177,102266461036706),(184,139654956056629),(187,16912818313),(190,69826370822199),(192,108313439338637),(199,1008923427472842921),(202,869296994543485073),(206,837766848812695697),(208,869298093987987519),(216,8194355953691415560143200380420102),(217,262463237855265752723526688774),(218,138553096519884),(222,1031421083033829512),(226,139103724937380),(227,99517480640669),(240,140203236565158),(243,14905446628856040898589),(248,292758717542432797),(256,1139514621721690274),(260,4464566955791106752548),(262,17047691390),(277,1148555360443424943),(287,69823350890549),(289,139102516584605),(294,1687751),(300,1144052850327478357),(301,1144052858850304085),(304,136895707996247),(316,11207630898),(317,106115020243101),(328,15053020595190753755202),(330,13758644356),(332,13892862084),(334,14698168452),(338,1918587496001439842308),(342,468427692124217361),(345,571992889958408224),(351,70126220505421030774784055),(352,6308978775),(353,9408974510595741392935),(365,69825498669118),(374,262473817100029646078455365636),(377,8117540287061851127940),(389,66526292647977),(390,788217905451991176),(398,129757876101284),(400,468410098126192657),(401,454896551404675113),(405,837766849014022289),(413,122408425186410819356295234),(443,6308945939),(452,140203236565190),(456,31435797989182994966487072),(460,28412966872730374338822148),(461,571987392802971689),(475,631419243840446821342454792354),(476,1148555905367113890),(483,122105418783585388170838045),(485,53331481591837),(528,1139538264443338916),(529,1148553160883421371),(559,1751958533056086060),(571,3252517),(572,572017632325853246),(579,1783483730447679532),(591,14942340130748496445506),(606,2064516),(619,1134992872366907445),(620,1117012568181407864),(661,311994441502525245713119985710),(688,138553766912105),(695,2150175607069896720337866884235308),(713,1081430),(717,572010485097168925),(719,121502545199136),(723,32038784983802034472189980),(743,436895897461628957),(762,441403896880578610),(766,56631157776466),(769,69825297276990),(770,135802303979668),(775,4161200181),(779,572024229194113079),(782,30240126828564),(783,1116974629257904180),(785,262470492037476332793191841836),(791,30239925542919),(792,572010484829003831),(793,292763116192899092),(794,292764215905853460),(795,32989040254996),(797,572010484829143110),(798,274854729019115366590001463342),(799,69825297129527),(800,38387195238940657437827113),(802,53332622712849),(805,32989040255012),(811,69822679752751),(813,5839167558),(818,69825901371479),(822,3691421734),(824,7674624745369370738828),(825,53332622442513),(826,8449599696438547349637),(833,106115557138606),(835,972877037261029509),(836,9076870067985174544455),(838,572013781887410217),(841,124806717800596),(844,66497856797758229383905413),(847,564567156693471044646867304605),(858,56628540252201),(865,8523702366),(869,1032256),(870,16913014910),(872,3837377684776531107872),(873,103908211408928),(875,1613989),(878,1148555359436914878),(888,9408947493957323702462),(891,53332622827552),(894,138000857333908),(897,463906499438460975),(906,6198858197874842370184),(907,56628540227625),(908,8117526774614171492500),(912,418870503634346005),(913,16913277054),(914,67),(915,9335178530960543547549),(921,1044961568729890952),(923,69823350890546),(924,436884902144081949),(927,117110136520868),(939,123709554851976),(945,138548129570897),(953,119687567288493311217205314),(959,1013427027099844741),(962,572008833883758630),(966,15089914069593136472110),(967,572013783833829438),(970,495453140528382039),(997,129757876101316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x10242068129076d 0x29430280250bf6 0x8ec0f28631042e 0x174c08a823d0bce) (w 0x1c54046806b0412 0x414073852d0192 0xc2da805f0bbe 0x8408480e50b8a)) (q (w 0x9603f85450052 0x13c2014c06b0ead 0x39c2a280250642 0x962ad810901ca) (w 0x18c42fd830d0135 0x2fc28684f10b8a 0x23403585d3017a 0x4140108025016e))) (q (q (w 0x962ad807f0a5a 0x2cc0af816700ad 0x179c09486dd076e 0x75438b810f042e) (w 0x6b420481b903ae 0x16d42fd873f0806 0x3242e280030c62 0x73c0f2803509e2)) (q (w 0x151429680250d26 0x13c2012c07f0376 0x9401e801b0072 0x342fb401b8a8a) (w 0xd612d80258076 0xe62fb85610005 0xfc08183890e65 0xe432d826f097a)))) (q (q (q (w 0x17dc01a8003072a 0xd62fb800300c2 0x942e9843f04b1 0x5dc06a4025806a) (w 0x58c0914035831e 0x2240e781b9003e 0xd425e803f01fe 0x7e01285b50a5a)) (q (w 0x2ec1ad833f0d99 0x17da01ac4f10ec6 0x103c343403988a2 0x23402bc4bd022e) (w 0x32c01285b500bf 0x75c08780c080df 0x100c075824d0032 0x6b438b85e7081a))) (q (q (w 0x13c200cc5730a8a 0x60402982ad0216 0xbc4341820504a6 0x1c5c2f380190e32) (w 0x103420781b90ae6 0x16d42968403035a 0x174c0308545004a 0x14b40ca80b08033)) (q (w 0x1a0c0fe8021006a 0x143400c81c90396 0x174c045801f0196 0xe425e806f00d6) (w 0x192c0d9861c8033 0xd601e84bc8043 0x20c06680570051 0x174c01d85f705fa))))) (q (q (q (q (w 0xe6041805e8053 0xa43b1826106b5 0xe42e280c9016e 0x17dc030801a8077) (w 0x17142b9801f0076 0x30c0148083097a 0xe601c80cb0b16 0xd6c182831f0155)) (q (w 0x264311403b86ba 0x7a401d81850596 0x7c41e383cb0476 0x188a01ec0bd0e72) (w 0x7c41ac82cb062e 0xee05e83c70076 0x6e030801b0979 0xe417f85f70052))) (q (q (w 0x99c207815680a7 0xcc402984bd0112 0xec0f8856e80af 0x151401e821d0432) (w 0x15c286801f017a 0x20c2d085ef0542 0x6a01dc0290b8a 0xa42e28083003e)) (q (w 0x6e01c82ff0bee 0x102400b822b0369 0x18c404485fb0806 0xec2e28029097a) (w 0x6c041805301c6 0x6c221858a8037 0x18ec34485e6803f 0x180c3c7810f0792)))) (q (q (q (w 0xcfc10b81d308f2 0x103400f85fb01ae 0x9ec0698403035a 0x14b400d858b0032) (w 0x15cc2e280290106 0x6e09884868033 0x171200fc1830379 0x64014c5b5004a)) (q (w 0xe60d2832a8033 0x19c201dc33d0ded 0x87422f403d808a 0x3c402c8558808b) (w 0xae088802a80a7 0x2d202bc0310731 0x9202cc149069a 0x342db402582aa))) (q (q (w 0x12c2de405f8b8e 0x1ae04f85b880c3 0x1be28081550a05 0x162a038c4470ae5) (w 0xb02039c451088e 0x18bc00e40898672 0x3bc0d787250056 0x10fc11f820c803b)) (q (w 0x64029807100e6 0xd6c18280a080e3 0x1c6223807080e7 0x22e2bd81550af9) (w 0x14a022c2190089 0x242d7407b80f6 0xe0431d408f8bde 0x14a048c4790c06)))))) (q (q (q (q (q (w 0x72c029409981f6 0x20e04180528137 0x14a04fc1cd00a5 0x21402940ad839e) (w 0x1fe03f8052810b 0x14a058c0ff00a5 0x40402940b38372 0x2de0848052816b)) (q (w 0x14a05dc21100a5 0x1a4c02940c18402 0x3361798052818f 0x14a069c69f00a5) (w 0x29402940d58486 0x35e0ab8052814b 0x14a00cc01900a5 0x21c02940e18dfa))) (q (q (w 0x14e0e38052810f 0x1712071c44b0051 0x20433a40e58896 0x3ae201809a8103) (w 0x3c62e284470b85 0x14ec0d687170ac9 0x2de05b859281f7 0x3fe04381e5015a)) (q (w 0x7e05a80a9003d 0x4060ce82790265 0x14c1a4817b086d 0x43c28185b90266) (w 0x75c05c80bf042e 0x8cc11e8237026a 0x147c08084e70aca 0x3ac07080a901fe)))) (q (q (q (w 0x26c05981ad0aca 0x7e00f80b5010e 0x87c08781e10b8d 0x3ec0ea81d70b7a) (w 0x1594043809b035a 0x171200fc0b7003e 0x3942be40538892 0x1bc200fc01f010f)) (q (w 0x9402a409b8802 0xcc406d40558a76 0x15422385428153 0x47411c40558a8a) (w 0x8ec32b81e6816f 0xfc402d84288173 0x874027405b882a 0x403a860f08f6))) (q (q (w 0x10400a4001835e 0x16dc0aa85c6802b 0x158c0068564809f 0x4ec02a400d8ace) (w 0x36e0d4805480eb 0x6205ac0b500a9 0x4c00140e18896 0x2404e40138bf2)) (q (w 0x111c26c409d8aca 0xa7414c85930012 0x3ae25e8005052a 0x18f2047c025011d) (w 0x3b407440fb8762 0x3b60cf805481d3 0x15204cc09900a9 0xeb402a40ff834e))))) (q (q (q (q (w 0x40e1d580548203 0x152082c1ab00a9 0x10402a41078326 0xfe01f80548083) (w 0x152058c0b100a9 0x3f402a4109823e 0x15609c805481fb 0x25a085c1250219)) (q (w 0xa540758299053a 0x1aa04bc4bd000a 0x3b403a40eb8892 0x1e003809681db) (w 0x3da086c03f0efd 0x111c2e940f78022 0x1fc05880ac821f 0x174403585d280ff))) (q (q (w 0x874307406b821e 0x40c0848068815b 0x40405a837a80d3 0x3f41e0831c8163) (w 0xfe01f809681fb 0xe2b180030ac9 0x17d2087c4390051 0x1c840d84111860e)) (q (w 0x188c24f80a10432 0x2860d780630222 0x3b2088c051000d 0xfc04640998132) (w 0x41c0848054807f 0x11423440558206 0x11600880770c1e 0x1de0428699013d)))) (q (q (q (w 0xae0d7802b0041 0xd72042c3a50005 0x1a41dc407380e6 0x141e886dd0136) (w 0x236068804680d3 0x314046811100b9 0x174168800680bb 0x172023c105008e)) (q (w 0x11a01ac093006a 0x19cc2774047818a 0x162422585f680bb 0x24e002814e811b) (w 0x52204dc0050181 0x1401c40c1800a 0x16600280588073 0x17da002c0050199))) (q (q (w 0x18d428640c58872 0x3cc07a801a819b 0x17e411f808c8037 0x942d9408d8ae2) (w 0x236062808c81a3 0x70a023c041008d 0xfa062c1bf0366 0x1c4046403f8186)) (q (w 0x1261a88048811b 0xde19c833d006d 0x140a030c0610bcd 0x17a076c50d0012) (w 0x2742b9405f81be 0x136026858a81bf 0x166c19d86f7093d 0x18da079c0bd0796))))))) (q (q (q (q (q (q (w 0x16fa07ac64b01ee 0x43c027408f811e 0x14e029806a81ef 0x23402980090ae5) (w 0x162a006c08d001a 0x34035823f08a6 0x3604680530012 0x3421581710051)) (q (w 0x34220805e801b 0x36046805300d6 0x17e032807d0199 0x1a2032c0df0119) (w 0x3e407e82c50182 0x242fd84110712 0xf2c0554069811a 0x114044801b017a))) (q (q (w 0x183c00080dd0432 0x1c9405681bf0382 0x600681af00c6 0x1b44053835f0145) (w 0x2fc067803b00e6 0x40c02384f10ec6 0x40f784d7002e 0x17ec2b085df0822)) (q (w 0x1c9400485ef00d2 0x234171837d001a 0x171a000c065035e 0xee2e2801b8872) (w 0x8fc03240018002 0x40c15f40018002 0x10407f8074808b 0x11e00086ca8083)))) (q (q (q (w 0x7040df801100ad 0x242c54011835e 0x68415f4057811a 0x440f2810301b6) (w 0x3417180cb067e 0x46000804700ae 0xafc07382250041 0x6bc01887250082)) (q (w 0x40c006833f0d86 0x3419f802f09e2 0x11c00080570022 0x242b9808d0012) (w 0x42be400d811a 0x600680e5001a 0xa4045823f009d 0x164a006c001021e))) (q (q (w 0x32008c03f00f2 0x23406f800101c6 0x8f40a880f48003 0xa4423b878d0c96) (w 0xd5416680370ee6 0xcf40d787030e4a 0xd84050400d8672 0xa0c06782a90092)) (q (w 0x1c9419e800d001e 0x9cc0d787030232 0x10c166852a801b 0x1e5432282dd001e) (w 0x162c381800d0bfa 0x1c942f7813700c2 0x240d782e30002 0x24391400d811a))))) (q (q (q (q (w 0x36006806b011a 0x34007c2330d95 0x86229806a801b 0x23406f800d0075) (w 0x37c11f858a801b 0xbe0468009001a 0x1994035810d0979 0x34000802f00c2)) (q (w 0x15f2017c08d0012 0x112c017800d047e 0x23406f802f0b8a 0x4e00985b6801b) (w 0xa4030866501d5 0x43c2098013011a 0x60468001001a 0x42009c0910f09))) (q (q (w 0xd3c2e7806f0602 0xa400085a90826 0x4029808d001a 0x46225808a8003) (w 0x600680010052 0x3600086b50bcd 0x19b2017c04d0119 0x23406f80010586)) (q (w 0xe401a80588063 0xb440288423007a 0x13c40548007069a 0x3bc191832103ca) (w 0x30c00b80310bbe 0x341e8841100be 0x417180df005e 0x1b406c4007811a)))) (q (q (q (w 0xac056821900ce 0x2f439c863303e2 0x1c07684d7003a 0x23c39285fb0c5e) (w 0xb8c017823f035e 0x1e046800101be 0x8fc00380090035 0x23406f82e3005e)) (q (w 0x8fc2248722800f 0xb8c017800700d6 0x512003c08d01be 0x3a4325861d018a) (w 0x18bc19f803306ee 0x6bc046808f0e4a 0x8cc07280010736 0x37c003800f05c6))) (q (q (w 0x1e0038021011a 0x13c001823f0021 0x1c014808d021e 0x6000808d074a) (w 0x2d408080c70841 0x2400f40038002 0x1c9a003c0010032 0xa006c0010176)) (q (w 0x167a001c0010106 0x1b5c3e5400f817a 0x19041df85e5038a 0xe22385710006) (w 0x3c40018447024d 0xcb404080048007 0x4001806b05fa 0xc22385888007)))))) (q (q (q (q (q (w 0x40708019000e 0x1600080e08007 0x2c40638027012d 0x40405a83bf0842) (w 0x1e00080190002 0x4605e80f3078d 0x2ba00bc0010031 0x4b405d87cb0046)) (q (w 0x140c03d8017077e 0x32434680110b7a 0x43c2e3812109ce 0x1c9400185650b7e) (w 0x460438001000e 0x87c34682bf0095 0xa4320804b074e 0x7600180850006))) (q (q (w 0x1c00e830b0b6d 0x1e0088003021e 0x1c008800301a1 0x384012857a800f) (w 0x1c00880010006 0x112400c400380e2 0x405940078002 0x6600080ba8023)) (q (w 0x26a00ec0010c3d 0x4069401f8002 0x8e00085a68043 0x292013c0010549) (w 0x406b402b8002 0xc600080d4805f 0x262019c00100fd 0x404f40358002)))) (q (q (q (w 0x60008076806f 0xe003800300d5 0x1ce2003c0f70051 0x87c05e80f30172) (w 0x140c01885c48073 0x15942d485bf0072 0x8201dc57d0e4a 0x8600180190666)) (q (w 0x5f201dc03b0b71 0xc6c1c8403d81f6 0x640198592807f 0x140a019c2e30052) (w 0x164401980398072 0x15f2019c5b90b7e 0x1a3401e40418c7e 0xacc05b803f0046))) (q (q (w 0xb6c2df85910472 0xc2dd83a1043e 0x44c01382ec8047 0x1cdc0ec800b036e) (w 0x8c1a9821f012e 0xcc2dd80410682 0x170c01d85b90afa 0xe400180950b7e)) (q (w 0x16e42be85bf0b22 0x2e03880050aca 0xcfc004802d0b11 0x87c00940238016) (w 0x8c005833f0116 0x440154013802e 0x15401a801f0126 0x5402e40118206))))) (q (q (q (w 0x16242f280bd0022 0xcfc01880090a16 0x46001800b0026 0x22c2d6821f0089) (w 0x5c00980110016 0x15c2008c00b004a 0x46038801101be 0xdc00083c50215)) (q (w 0x84203840f001a 0x600180190666 0xdb420780e7006d 0x10a412983bb005e) (w 0x3620a83f100b6 0x32000c0c30001 0x2f41d1821f0da6 0x4285800f0c2e))) (q (q (w 0x9400e85dd067e 0x15c4001800b0012 0x4400b80090b12 0x18fc04e40018016) (w 0x42bd85b30052 0x1c4005833f004a 0x5c224806b000a 0x49a001c01b0003)) (q (w 0x5c00180090002 0x388001000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  intro h15 h28 h36 h44 h58 h59 h62 h64 h75 h76 h79 h92 h100 h120 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1533,(R u121 Z2936 121),(R u1 Z9 1)⟩,⟨(R u76 Z500 76),(R u36 Z1831 36),Z3506,(R u76 Z500 76)⟩,⟨Z924,(R (R Z2270 u100 100) u107 107),Z3950,Z924⟩,⟨(R u85 Z1171 85),Z2613,Z4071,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1562,(R u121 Z3143 121),(R u65 Z67 65)⟩,⟨Z686,Z1905,Z3663,Z686⟩,⟨(R (R Z983 u67 67) u91 91),Z2347,Z4000,(R (R Z983 u67 67) u91 91)⟩,⟨Z1222,Z2662,(R Z4099 u62 62),Z1222⟩⟩,⟨⟨(R u76 Z184 76),(R Z1653 u92 92),(R u128 (R u120 Z3298 120) 128),(R u76 Z184 76)⟩,⟨(R (R Z798 u12 12) u15 15),(R u37 Z1970 37),Z3810,(R (R Z798 u12 12) u15 15)⟩,⟨(R u21 Z1050 21),Z2390,Z4028,(R u21 Z1050 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2792 120),(R Z4128 u107 107),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z414 1),Z1732,Z3325,(R u1 Z414 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2096 121),Z3901,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1107 85),(R u57 Z2490 57),(R Z4052 u91 91),(R u85 Z1107 85)⟩,⟨(R u21 Z1462 21),(R u120 Z2889 120),Z4147,(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1539,(R u121 Z2941 121),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨Z505,(R (R (R u36 Z1844 36) u44 44) u164 164),Z3522,Z505⟩,⟨Z929,(R u37 Z2284 37),Z3954,Z929⟩,⟨Z1196,Z2641,Z4076,Z1196⟩⟩,⟨⟨(R u65 Z71 65),(R Z1579 u15 15),(R Z3209 u122 122),(R u65 Z71 65)⟩,⟨Z705,(R u37 Z1910 37),Z3670,Z705⟩,⟨Z995,Z2362,Z4012,Z995⟩,⟨(R u120 Z1226 120),Z2677,(R Z4114 u107 107),(R u120 Z1226 120)⟩⟩,⟨⟨Z290,(R u37 (R u1 Z1678 1) 37),(R u128 (R u120 Z3304 120) 128),Z290⟩,⟨(R u79 (R u76 Z808 76) 79),Z2011,Z3821,(R u79 (R u76 Z808 76) 79)⟩,⟨(R u85 Z1062 85),(R u79 Z2418 79),(R Z4034 u91 91),(R u85 Z1062 85)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2806,Z4133,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z466,Z1758,Z3412,Z466⟩,⟨Z894,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3909,Z894⟩,⟨Z1129,Z2551,(R Z4057 u91 91),Z1129⟩,⟨Z1503,(R u128 (R u120 Z2899 120) 128),Z4153,Z1503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1545,(R u121 Z3036 121),(R u1 Z43 1)⟩,⟨(R u79 Z647 79),(R u37 (R Z1888 u5 5) 37),Z3551,(R u79 Z647 79)⟩,⟨Z941,Z2325,Z3982,Z941⟩,⟨Z1214,Z2645,(R Z4083 u107 107),Z1214⟩⟩,⟨⟨(R u1 Z104 1),(R u79 Z1599 79),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u1 Z104 1)⟩,⟨(R u79 (R u75 Z761 75) 79),(R u101 Z1936 101),Z3747,(R u79 (R u75 Z761 75) 79)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2373,Z4016,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u57 Z1242 57),(R u37 (R u21 Z2716 21) 37),Z4119,(R u57 Z1242 57)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 (R u65 Z1704 65) 101),(R u128 (R u120 Z3308 120) 128),(R u79 Z335 79)⟩,⟨(R u76 Z814 76),(R u120 Z2047 120),Z3854,(R u76 Z814 76)⟩,⟨(R u21 Z1077 21),Z2437,Z4041,(R u21 Z1077 21)⟩,⟨Z1352,(R u120 Z2837 120),Z4138,Z1352⟩⟩,⟨⟨Z478,(R u36 Z1770 36),Z3469,Z478⟩,⟨Z899,(R Z2168 u122 122),(R Z3916 u62 62),Z899⟩,⟨(R u21 Z1140 21),(R (R Z2567 u58 58) u178 178),(R Z4062 u91 91),(R u21 Z1140 21)⟩,⟨Z1514,(R u57 Z2923 57),(R Z4159 u62 62),Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1554,(R u57 Z3118 57),(R u65 Z62 65)⟩,⟨Z674,(R u101 Z1894 101),Z3612,Z674⟩,⟨Z956,Z2336,Z3988,Z956⟩,⟨(R u120 Z1218 120),(R u36 Z2650 36),Z4087,(R u120 Z1218 120)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u128 (R u120 Z3292 120) 128),(R u36 Z160 36)⟩,⟨Z791,(R u37 Z1959 37),Z3757,Z791⟩,⟨(R Z1040 u92 92),Z2383,Z4023,(R Z1040 u92 92)⟩,⟨(R u121 Z1268 121),(R u101 (R u85 Z2746 85) 101),(R Z4124 u107 107),(R u121 Z1268 121)⟩⟩,⟨⟨Z401,(R u36 Z1726 36),Z3319,Z401⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2070 57),Z3871,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1085 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4047,(R u21 Z1085 21)⟩,⟨(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),Z2851,Z4142,(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u76 Z496 76),Z1785,Z3495,(R u76 Z496 76)⟩,⟨Z908,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3944,Z908⟩,⟨(R u85 Z1158 85),(R Z2592 u122 122),Z4066,(R u85 Z1158 85)⟩,⟨(R Z1524 u62 62),(R u57 Z2927 57),Z4166,(R Z1524 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1536,(R u121 Z2938 121),(R (R u1 Z18 1) u5 5)⟩,⟨(R u76 Z501 76),(R (R (R u36 Z1839 36) u44 44) u164 164),Z3517,(R u76 Z501 76)⟩,⟨Z925,Z2276,(R Z3951 u107 107),Z925⟩,⟨Z1182,(R (R Z2615 u59 59) u179 179),Z4072,Z1182⟩⟩,⟨⟨(R u65 Z68 65),Z1566,(R u121 Z3144 121),(R u65 Z68 65)⟩,⟨Z687,(R u37 Z1906 37),Z3665,Z687⟩,⟨(R (R Z988 u67 67) u91 91),(R Z2353 u62 62),Z4002,(R (R Z988 u67 67) u91 91)⟩,⟨(R u120 Z1223 120),(R u36 Z2663 36),(R Z4100 u62 62),(R u120 Z1223 120)⟩⟩,⟨⟨Z284,(R u37 (R u1 Z1666 1) 37),(R u128 (R u120 Z3299 120) 128),Z284⟩,⟨(R u79 (R u76 Z804 76) 79),(R u37 Z1972 37),Z3814,(R u79 (R u76 Z804 76) 79)⟩,⟨(R u21 Z1052 21),Z2394,Z4031,(R u21 Z1052 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2793 120),(R Z4130 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z1737,Z3327,(R (R Z429 u11 11) u137 137)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2117,(R Z3902 u91 91),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1108 85),Z2511,(R Z4054 u91 91),(R u85 Z1108 85)⟩,⟨Z1496,(R u128 (R u120 Z2890 120) 128),Z4148,Z1496⟩⟩⟩,⟨⟨⟨Z35,Z1542,(R u121 Z2942 121),Z35⟩,⟨(R u76 (R u75 Z600 75) 76),(R u37 Z1873 37),Z3524,(R u76 (R u75 Z600 75) 76)⟩,⟨Z930,(R u37 Z2287 37),Z3958,Z930⟩,⟨Z1199,Z2642,(R Z4077 u62 62),Z1199⟩⟩,⟨⟨Z87,(R u79 Z1582 79),Z3211,Z87⟩,⟨Z719,(R u37 Z1913 37),Z3742,Z719⟩,⟨(R (R Z1011 u28 28) u148 148),Z2365,(R Z4013 u62 62),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1227 120),(R u120 Z2680 120),Z4115,(R u120 Z1227 120)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 (R u65 Z1692 65) 101),(R u128 (R u120 Z3305 120) 128),(R Z296 u69 69)⟩,⟨(R u79 (R u76 Z809 76) 79),(R u36 Z2016 36),Z3823,(R u79 (R u76 Z809 76) 79)⟩,⟨(R u85 Z1066 85),(R u79 Z2424 79),Z4035,(R u85 Z1066 85)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2823,Z4134,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z469,(R Z1760 u100 100),Z3415,Z469⟩,⟨Z896,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3910,Z896⟩,⟨(R u21 Z1130 21),(R (R Z2562 u58 58) u178 178),(R Z4058 u91 91),(R u21 Z1130 21)⟩,⟨Z1506,(R u128 (R u120 Z2900 120) 128),Z4156,Z1506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1546,Z3052,(R u1 Z44 1)⟩,⟨(R u79 Z648 79),(R u101 Z1889 101),Z3602,(R u79 Z648 79)⟩,⟨Z944,Z2329,(R Z3985 u91 91),Z944⟩,⟨(R u120 Z1215 120),Z2646,(R Z4084 u107 107),(R u120 Z1215 120)⟩⟩,⟨⟨Z141,Z1606,(R (R (R Z3234 u59 59) u64 64) u191 191),Z141⟩,⟨(R u79 (R u75 Z768 75) 79),(R u101 Z1937 101),Z3749,(R u79 (R u75 Z768 75) 79)⟩,⟨(R Z1036 u92 92),Z2374,(R Z4018 u91 91),(R Z1036 u92 92)⟩,⟨(R u57 Z1245 57),(R u37 (R u21 Z2719 21) 37),Z4121,(R u57 Z1245 57)⟩⟩,⟨⟨(R u79 Z346 79),Z1712,(R u128 (R u120 Z3310 120) 128),(R u79 Z346 79)⟩,⟨(R u76 Z815 76),(R u120 Z2053 120),Z3866,(R u76 Z815 76)⟩,⟨(R u21 Z1078 21),Z2439,Z4042,(R u21 Z1078 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u120 Z2838 120),(R Z4139 u62 62),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z479,(R u36 Z1773 36),Z3488,Z479⟩,⟨Z901,(R Z2169 u122 122),Z3917,Z901⟩,⟨(R u21 Z1142 21),(R Z2588 u122 122),(R (R Z4063 u62 62) u91 91),(R u21 Z1142 21)⟩,⟨Z1517,(R u57 Z2924 57),Z4160,Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1557,(R Z3129 u62 62),(R u65 Z63 65)⟩,⟨Z681,(R u101 Z1895 101),Z3613,Z681⟩,⟨Z959,Z2340,Z3992,Z959⟩,⟨Z1219,Z2651,Z4088,Z1219⟩⟩,⟨⟨(R Z162 u12 12),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u128 Z3293 128),(R Z162 u12 12)⟩,⟨Z792,(R u37 Z1960 37),Z3769,Z792⟩,⟨(R Z1041 u92 92),Z2385,(R Z4024 u107 107),(R Z1041 u92 92)⟩,⟨Z1288,Z2753,(R Z4125 u107 107),Z1288⟩⟩,⟨⟨Z403,(R u36 Z1727 36),Z3321,Z403⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2074 57),Z3872,(R u21 (R u1 Z847 1) 21)⟩,⟨(R Z1102 u150 150),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4048 u62 62),(R Z1102 u150 150)⟩,⟨(R u21 Z1449 21),Z2852,Z4143,(R u21 Z1449 21)⟩⟩,⟨⟨(R u76 Z497 76),(R (R (R Z1813 u67 67) u100 100) u107 107),Z3500,(R u76 Z497 76)⟩,⟨Z920,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R Z3945 u91 91),Z920⟩,⟨(R u85 Z1159 85),(R Z2593 u122 122),Z4068,(R u85 Z1159 85)⟩,⟨(R Z1525 u62 62),(R u57 Z2928 57),(R Z4167 u62 62),(R Z1525 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1537,(R u121 Z2939 121),(R u65 Z22 65)⟩,⟨Z502,(R (R (R u36 Z1842 36) u44 44) u164 164),Z3519,Z502⟩,⟨Z926,(R u37 Z2278 37),Z3952,Z926⟩,⟨Z1187,(R (R Z2618 u59 59) u179 179),Z4073,Z1187⟩⟩,⟨⟨(R u65 Z69 65),Z1571,(R u128 Z3199 128),(R u65 Z69 65)⟩,⟨Z690,(R u37 Z1907 37),Z3666,Z690⟩,⟨Z989,(R Z2354 u62 62),Z4004,Z989⟩,⟨(R u120 Z1224 120),(R u36 Z2667 36),Z4101,(R u120 Z1224 120)⟩⟩,⟨⟨Z287,(R u37 (R u1 Z1672 1) 37),(R u128 Z3300 128),Z287⟩,⟨(R u79 Z805 79),(R u101 Z1995 101),Z3816,(R u79 Z805 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2399,(R Z4032 u62 62),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2794 120),(R (R Z4131 u62 62) u107 107),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z459,Z1755,Z3328,Z459⟩,⟨(R u85 (R u65 Z875 65) 85),Z2135,Z3903,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1109 85),(R u121 Z2516 121),(R (R Z4055 u91 91) u107 107),(R u85 Z1109 85)⟩,⟨Z1500,(R u128 (R u120 Z2893 120) 128),Z4151,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1543,(R u121 Z2943 121),(R u1 Z37 1)⟩,⟨(R (R u76 Z617 76) u92 92),(R u37 Z1875 37),Z3525,(R (R u76 Z617 76) u92 92)⟩,⟨Z932,(R u37 Z2290 37),(R Z3959 u62 62),Z932⟩,⟨(R Z1205 u56 56),Z2643,Z4078,(R Z1205 u56 56)⟩⟩,⟨⟨(R u1 Z91 1),(R u79 Z1587 79),Z3227,(R u1 Z91 1)⟩,⟨Z720,(R u37 Z1914 37),Z3745,Z720⟩,⟨(R (R Z1013 u28 28) u148 148),Z2367,(R Z4014 u62 62),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1235,(R u120 Z2686 120),Z4117,Z1235⟩⟩,⟨⟨(R Z298 u69 69),(R u101 (R u65 Z1698 65) 101),(R u128 Z3306 128),(R Z298 u69 69)⟩,⟨(R u79 (R u76 Z810 76) 79),(R u36 Z2022 36),Z3824,(R u79 (R u76 Z810 76) 79)⟩,⟨(R u85 Z1069 85),(R u79 Z2428 79),Z4039,(R u85 Z1069 85)⟩,⟨(R Z1339 u122 122),(R Z2829 u56 56),Z4135,(R Z1339 u122 122)⟩⟩,⟨⟨Z476,(R Z1761 u100 100),Z3420,Z476⟩,⟨Z897,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3911,Z897⟩,⟨(R u21 Z1131 21),(R (R Z2563 u58 58) u178 178),(R Z4059 u91 91),(R u21 Z1131 21)⟩,⟨Z1511,(R u128 (R u120 Z2902 120) 128),Z4157,Z1511⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1550,Z3105,(R u1 Z45 1)⟩,⟨Z671,(R u101 Z1890 101),Z3603,Z671⟩,⟨Z945,Z2330,(R Z3986 u91 91),Z945⟩,⟨Z1216,Z2647,Z4085,Z1216⟩⟩,⟨⟨(R u36 Z151 36),Z1614,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u36 Z151 36)⟩,⟨(R u79 Z774 79),(R u101 Z1938 101),Z3752,(R u79 Z774 79)⟩,⟨(R Z1037 u92 92),Z2379,Z4019,(R Z1037 u92 92)⟩,⟨(R u57 Z1248 57),(R u37 (R u21 Z2720 21) 37),(R Z4122 u62 62),(R u57 Z1248 57)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u36 Z1723 36),Z3317,(R (R Z349 u67 67) u69 69)⟩,⟨(R u76 Z822 76),Z2064,Z3868,(R u76 Z822 76)⟩,⟨(R u21 Z1080 21),Z2444,Z4043,(R u21 Z1080 21)⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u120 Z2839 120),Z4140,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z480 u12 12),(R u36 Z1774 36),Z3489,(R Z480 u12 12)⟩,⟨Z903,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3942,Z903⟩,⟨(R u21 Z1144 21),(R Z2589 u122 122),(R Z4064 u91 91),(R u21 Z1144 21)⟩,⟨(R Z1522 u62 62),(R u57 Z2925 57),Z4161,(R Z1522 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1558,(R u121 Z3137 121),(R u65 Z64 65)⟩,⟨Z683,(R u101 Z1898 101),Z3635,Z683⟩,⟨Z962,Z2342,Z3996,Z962⟩,⟨Z1220,(R u36 Z2655 36),Z4097,Z1220⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u128 Z3294 128),(R u76 Z178 76)⟩,⟨Z793,(R u37 Z1961 37),Z3773,Z793⟩,⟨(R u21 Z1044 21),Z2387,Z4025,(R u21 Z1044 21)⟩,⟨Z1305,(R (R Z2777 u56 56) u62 62),(R Z4126 u107 107),Z1305⟩⟩,⟨⟨Z404,(R u36 Z1728 36),Z3322,Z404⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2076 57),Z3896,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1103 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4049,(R u85 Z1103 85)⟩,⟨(R u21 Z1456 21),Z2858,Z4145,(R u21 Z1456 21)⟩⟩,⟨⟨(R u76 Z498 76),(R u36 Z1824 36),Z3501,(R u76 Z498 76)⟩,⟨Z922,(R u76 Z2262 76),Z3946,Z922⟩,⟨(R u85 Z1167 85),Z2594,(R Z4069 u107 107),(R u85 Z1167 85)⟩,⟨Z1527,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1527,Z1527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1538,(R u121 Z2940 121),(R u65 Z23 65)⟩,⟨Z504,(R (R (R u36 Z1843 36) u44 44) u164 164),Z3521,Z504⟩,⟨Z927,(R u37 Z2281 37),Z3953,Z927⟩,⟨Z1193,(R (R Z2619 u59 59) u179 179),Z4074,Z1193⟩⟩,⟨⟨(R u65 Z70 65),(R Z1574 u15 15),(R u128 Z3200 128),(R u65 Z70 65)⟩,⟨Z691,(R u37 Z1908 37),Z3668,Z691⟩,⟨Z992,Z2361,Z4008,Z992⟩,⟨Z1225,(R u120 Z2674 120),Z4102,Z1225⟩⟩,⟨⟨Z288,(R u37 (R u1 Z1677 1) 37),(R u128 (R u120 Z3301 120) 128),Z288⟩,⟨(R u79 Z807 79),(R u101 Z1996 101),Z3820,(R u79 Z807 79)⟩,⟨(R u85 Z1060 85),(R Z2406 u15 15),Z4033,(R u85 Z1060 85)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2797,(R Z4132 u107 107),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z465,Z1756,Z3352,Z465⟩,⟨Z883,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3908 u107 107),Z883⟩,⟨(R u85 Z1110 85),Z2541,(R Z4056 u91 91),(R u85 Z1110 85)⟩,⟨Z1501,(R u128 (R u120 Z2896 120) 128),(R Z4152 u62 62),Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1544,(R u121 Z2944 121),(R u1 Z39 1)⟩,⟨(R (R Z642 u5 5) u15 15),(R u37 Z1879 37),Z3547,(R (R Z642 u5 5) u15 15)⟩,⟨Z936,(R Z2299 u173 173),Z3960,Z936⟩,⟨Z1213,Z2644,Z4082,Z1213⟩⟩,⟨⟨(R u1 Z92 1),(R u79 Z1595 79),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z92 1)⟩,⟨Z723,(R u101 Z1932 101),Z3746,Z723⟩,⟨(R (R Z1014 u28 28) u148 148),Z2372,Z4015,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u57 Z1239 57),(R u37 (R u21 Z2710 21) 37),Z4118,(R u57 Z1239 57)⟩⟩,⟨⟨(R u79 Z334 79),(R u101 (R u65 Z1703 65) 101),(R u128 (R u120 Z3307 120) 128),(R u79 Z334 79)⟩,⟨(R u79 Z813 79),(R u36 Z2029 36),Z3825,(R u79 Z813 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2435,(R Z4040 u107 107),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z2830 u56 56),Z4136,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z477,Z1765,Z3449,Z477⟩,⟨Z898,(R Z2167 u122 122),Z3915,Z898⟩,⟨(R u21 Z1133 21),(R (R Z2565 u58 58) u178 178),(R Z4060 u91 91),(R u21 Z1133 21)⟩,⟨Z1512,(R u120 Z2908 120),(R Z4158 u62 62),Z1512⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1553,(R u57 Z3117 57),(R Z61 u130 130)⟩,⟨Z672,(R u101 Z1891 101),Z3604,Z672⟩,⟨Z954,Z2333,Z3987,Z954⟩,⟨(R u120 Z1217 120),Z2649,Z4086,(R u120 Z1217 120)⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3263,(R u36 Z157 36)⟩,⟨Z777,Z1958,Z3756,Z777⟩,⟨(R Z1039 u92 92),Z2382,Z4021,(R Z1039 u92 92)⟩,⟨(R u57 Z1251 57),(R u101 (R u85 Z2742 85) 101),Z4123,(R u57 Z1251 57)⟩⟩,⟨⟨Z400,(R u36 Z1724 36),Z3318,Z400⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2067 57),Z3870,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1081 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4044,(R u21 Z1081 21)⟩,⟨(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),Z2850,Z4141,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z481 u12 12),Z1782,Z3491,(R Z481 u12 12)⟩,⟨Z906,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3943,Z906⟩,⟨(R u85 Z1156 85),(R Z2591 u122 122),Z4065,(R u85 Z1156 85)⟩,⟨(R Z1523 u62 62),(R u57 Z2926 57),(R Z4165 u62 62),(R Z1523 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1560,(R u121 Z3138 121),(R u65 Z65 65)⟩,⟨Z684,(R u101 (R Z1904 u69 69) 101),Z3661,Z684⟩,⟨Z969,Z2344,(R Z3998 u107 107),Z969⟩,⟨(R u120 Z1221 120),(R u36 Z2661 36),Z4098,(R u120 Z1221 120)⟩⟩,⟨⟨(R u76 Z181 76),(R u128 Z1647 128),(R u128 (R u120 Z3295 120) 128),(R u76 Z181 76)⟩,⟨Z797,(R u37 Z1969 37),Z3774,Z797⟩,⟨(R u21 Z1048 21),Z2388,Z4027,(R u21 Z1048 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2790 120),(R Z4127 u107 107),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z405,Z1729,Z3323,Z405⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2080 57),Z3900,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1104 85),Z2488,(R Z4050 u91 91),(R u85 Z1104 85)⟩,⟨(R u21 Z1461 21),(R u128 (R u120 Z2887 120) 128),(R Z4146 u62 62),(R u21 Z1461 21)⟩⟩,⟨⟨(R u76 Z499 76),(R u36 Z1825 36),Z3505,(R u76 Z499 76)⟩,⟨Z923,(R u76 Z2265 76),Z3948,Z923⟩,⟨(R u85 Z1168 85),Z2610,Z4070,(R u85 Z1168 85)⟩,⟨Z1532,(R u121 Z2935 121),Z1532,Z1532⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
