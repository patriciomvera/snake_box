import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2743596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436677192) (lf 57349) (lf 57349)) (lf 468400752277372936) (lf 7449747535) (lf 3178761)) (node (lf 9731907717) (lf 35737416605713) (lf 52232641372183) (lf 3342663)) (node (lf 99516339626117) (lf 1423172670715232300) (lf 9003074085041039229124) (lf 9664708624)) (node (lf 158333969637392) (lf 118211393167559) (lf 1908945) (lf 11275321384))) (node (node (node (lf 1597587) (lf 14362173526) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 8781650092566125265038) (lf 3293463)) (node (lf 1216014783430647814) (lf 3959873587) (lf 119311374647496) (lf 3211615)) (node (lf 12282159239) (lf 12819292335) (lf 66527500738633) (lf 1925276)) (node (lf 1351717) (lf 57729796874311) (lf 2056439) (lf 12214362166))) (node (node (node (lf 13221798021) (lf 1925350) (lf 13221798021) (lf 13221798021)) (lf 11879686285) (lf 14027432081) (lf 3162407)) (node (lf 6493974569610265067656) (lf 1499191) (lf 69825498701915) (lf 3342701)) (node (lf 155037179535378) (lf 1630403) (lf 1925227) (lf 13423108168)) (node (lf 125906229502117) (lf 647245) (lf 16443416757) (lf 14362001472))) (node (node (lf 13355901063) (lf 7449600047) (lf 51132995624981) (lf 3244349)) (node (lf 7748434236364146507923) (lf 4094124083) (lf 53332622934096) (lf 10939924496)) (node (lf 846764701413228684) (lf 125908377215173) (lf 15906676909) (lf 1032227)) (node (lf 127005338443943) (lf 5436448837) (lf 69827176546398) (lf 15301640259)))) (node (node (node (node (lf 286727) (lf 13422805064) (lf 286727) (lf 286727)) (lf 11342749833) (lf 7449862223) (lf 3178765)) (node (lf 11342585993) (lf 97318524493969) (lf 51682885550102) (lf 3260747)) (node (lf 1237015) (lf 12685058205) (lf 9003074083391570215076) (lf 12080873524)) (node (lf 10805813393) (lf 127007083520135) (lf 1007715) (lf 13087703092))) (node (node (node (lf 2483101701) (lf 15301640288) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 53331750412305) (lf 3277083)) (node (lf 13892722831) (lf 12282388627) (lf 8255152219) (lf 3162467)) (node (lf 14429642899) (lf 35738356162593) (lf 1621361843598295080) (lf 11275624488)) (node (lf 55528894308389) (lf 468414498119122952) (lf 2056419) (lf 117659958689846))) (node (node (node (lf 2617319431) (lf 1925240) (lf 2617319431) (lf 2617319431)) (lf 12684992653) (lf 6107603027) (lf 3326247)) (node (lf 7674638256168252850312) (lf 34088551858214) (lf 69825364451415) (lf 3285391)) (node (lf 14698127515) (lf 46734412161093) (lf 1007723) (lf 14362632278)) (node (lf 8412490009117514285188) (lf 876623) (lf 2056315) (lf 876608))) (node (node (lf 22541129293831) (lf 12819226791) (lf 50583239802900) (lf 3326271)) (node (lf 1243022085866012676) (lf 4501284810151336230938) (lf 1859683) (lf 9664200720)) (node (lf 10403111055) (lf 117111747289221) (lf 1648378493627121710) (lf 11274813480)) (node (lf 127005875364007) (lf 7315497029) (lf 572024230268092478) (lf 876611)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436775508) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 14966989007) (lf 3244303)) (node (lf 1207006484530044932) (lf 11879686313) (lf 9076798002144061571222) (lf 3211601)) (node (lf 1252047976952643590) (lf 69823350956091) (lf 131407143526599) (lf 1597596)) (node (lf 303139) (lf 127008023044231) (lf 811059) (lf 12080382004))) (node (node (node (lf 4630814725) (lf 983136) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 12396644407632502292552) (lf 3211553)) (node (lf 927837190414786694) (lf 29140480991253) (lf 14967070875) (lf 3342691)) (node (lf 118209782145159) (lf 35738289045536) (lf 128108608659625) (lf 12215148598)) (node (lf 55528894275589) (lf 128106595147973) (lf 1859763) (lf 12214689846))) (node (node (lf 4764917767) (lf 1433647) (lf 14430150867) (lf 3260715)) (node (lf 3422724115) (lf 12282388647) (lf 12913288357382577635406) (lf 3187075)) (node (lf 14698111123) (lf 55530236715013) (lf 2056427) (lf 15302156388)) (node (lf 30239724216359) (lf 1794253) (lf 13946306040904549089338) (lf 13422362691))) (node (node (lf 9740061023700435124228) (lf 16040583343) (lf 1098997070630109380) (lf 3260741)) (node (lf 99516339626131) (lf 16845889723) (lf 59930162520101) (lf 116557896908816)) (node (lf 855771900466610318) (lf 8412634141899923931268) (lf 1076488969238724782) (lf 116559507521576)) (node (lf 8486322024707295297670) (lf 14027432133) (lf 3219847) (lf 983107)))) (node (node (node (node (lf 1204359) (lf 14228111444) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 16040714439) (lf 3162391)) (node (lf 95118293049477) (lf 1466419) (lf 119311441764553) (lf 3244381)) (node (lf 14429642899) (lf 69823216705591) (lf 9076843046387410583718) (lf 1278048)) (node (lf 1351843) (lf 1646665) (lf 2056437) (lf 15772057652))) (node (node (node (lf 11074117765) (lf 15772450916) (lf 11074117765) (lf 11074117765)) (lf 4094009357) (lf 114912858284177) (lf 3195173)) (node (lf 2951695242168969052172) (lf 29140413874196) (lf 1567305453124927564) (lf 3195245)) (node (lf 1777813) (lf 581699) (lf 15638241481) (lf 1597475)) (node (lf 95119098552453) (lf 8560226109437932765320) (lf 2007253) (lf 548928))) (node (node (lf 13355786375) (lf 4228243495) (lf 14430134419) (lf 3244337)) (node (lf 3025491222364862709779) (lf 1499305) (lf 53332690051153) (lf 3309947)) (node (lf 103914386137229) (lf 97926681079912863791333380) (lf 15906676941) (lf 1335403)) (node (lf 10846892702916925472774) (lf 1794243) (lf 2056381) (lf 14362001475))) (node (node (lf 92918464454791) (lf 26941189333009) (lf 1098995421161226388) (lf 3211591)) (node (lf 12147990677) (lf 35738221977645) (lf 486445941139456036) (lf 15436218384)) (node (lf 999903581619536014) (lf 43435608825863) (lf 1958065) (lf 15436415016)) (node (lf 26940786663433) (lf 1062963875027648652) (lf 3293443) (lf 116561655005256))))) (node (node (node (node (node (lf 155653) (lf 13422649416) (lf 155653) (lf 155653)) (lf 468400752277356552) (lf 6375989319) (lf 3211529)) (node (lf 110510650499205) (lf 35737416572945) (lf 51682885648454) (lf 3162443)) (node (lf 117108525670533) (lf 12685107381) (lf 9003074085041039229092) (lf 1277987)) (node (lf 158336117121040) (lf 127007486189767) (lf 1908913) (lf 100067638165556))) (node (node (node (lf 873787397950718084) (lf 15772336214) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 1712209) (lf 3326231)) (node (lf 9731956871) (lf 3691405331) (lf 1794139) (lf 3277151)) (node (lf 14429642887) (lf 105015844192430) (lf 66527500738601) (lf 1278072)) (node (lf 29140078370853) (lf 44535120453641) (lf 2023651) (lf 13087719478))) (node (node (node (lf 7231862348606289805445) (lf 1884280) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992677) (lf 14027399313) (lf 3211559)) (node (lf 7674566190327676371080) (lf 34638307680295) (lf 53332690001999) (lf 3211631)) (node (lf 155037179789339) (lf 1728707) (lf 893035) (lf 14227767331)) (node (lf 125906229436549) (lf 745549) (lf 16577781975) (lf 786496))) (node (node (lf 13356032135) (lf 4058562945784431820814) (lf 46734814781461) (lf 3277117)) (node (lf 1220629) (lf 8254890043) (lf 53332622934048) (lf 92368640737296)) (node (lf 846763051944411276) (lf 117111478853765) (lf 1957999) (lf 1335422)) (node (lf 127005875314855) (lf 6241787981) (lf 69827176546366) (lf 15302418532)))) (node (node (node (node (lf 548871) (lf 117661971955796) (lf 548871) (lf 548871)) (lf 8560081976655523119240) (lf 6375989263) (lf 3244301)) (node (lf 13490069641) (lf 11879702697) (lf 122610110881991) (lf 3293515)) (node (lf 47832446984211) (lf 12684992669) (lf 9003074085041038983332) (lf 12215091254)) (node (lf 1319057) (lf 127008023109831) (lf 1007699) (lf 109963242962996))) (node (node (node (lf 4630585349) (lf 1884256) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 53331750395977) (lf 3293467)) (node (lf 11745222791) (lf 12550824083) (lf 6376087635) (lf 3195235)) (node (lf 118209782145171) (lf 35738221944865) (lf 1621361843598065704) (lf 12080021539)) (node (lf 55528088969221) (lf 468418346611163144) (lf 2056403) (lf 12214599734))) (node (node (node (lf 4764803079) (lf 1032299) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 5704933395) (lf 3162411)) (node (lf 7674638256168252833928) (lf 34088551858198) (lf 69825364418639) (lf 3309935)) (node (lf 120407060603027) (lf 55530505183301) (lf 1941739) (lf 786467)) (node (lf 8412526037914533249156) (lf 12175328519692063703106) (lf 8523833435) (lf 1925184))) (node (node (lf 40134925950983) (lf 11745419407) (lf 46734747664404) (lf 3350935)) (node (lf 1243039678052057092) (lf 12819341499) (lf 13060772240729089523746) (lf 9664225296)) (node (lf 14966546583) (lf 125907840311429) (lf 16040911055) (lf 11274838056)) (node (lf 127005338427527) (lf 5167947789) (lf 3162371) (lf 1925187)))) (node (node (node (node (lf 1106053) (lf 14227955796) (lf 1106053) (lf 1106053)) (lf 483375) (lf 16040730831) (lf 3178773)) (node (lf 86321394720901) (lf 11879686289) (lf 9076770979996205891734) (lf 3260753)) (node (lf 1252047979033059334) (lf 35738356211759) (lf 9076870068535266394310) (lf 13423050824)) (node (lf 319523) (lf 7896134315035445444742) (lf 679987) (lf 125356405981236))) (node (node (node (lf 9463472261) (lf 1032288) (lf 9463472261) (lf 9463472261)) (lf 4094009381) (lf 12396576851988690042896) (lf 3244321)) (node (lf 26940249612297) (lf 33538661720085) (lf 1126021967331868826) (lf 3211625)) (node (lf 10134659209) (lf 35738154827808) (lf 15638257865) (lf 524323)) (node (lf 88253503491431971867082756) (lf 110514274869385) (lf 1728691) (lf 15772074038))) (node (node (lf 4765048839) (lf 3288719399) (lf 14698586323) (lf 3309867)) (node (lf 1812127763) (lf 12819292327) (lf 14967070935) (lf 3195259)) (node (lf 981886983818403986) (lf 55531042086981) (lf 1941613) (lf 1884195)) (node (lf 25841275035655) (lf 1925325) (lf 2056411) (lf 13423370312))) (node (node (lf 9740205138888510980100) (lf 8781505959783715618958) (lf 972894631594852500) (lf 3293509)) (node (lf 117108525670547) (lf 9224227824150620029082) (lf 55531981545509) (lf 117657408552976)) (node (lf 999887088542466190) (lf 8412670172895966150788) (lf 1958125) (lf 117659019165736)) (node (lf 1384489) (lf 15906513101) (lf 3227907) (lf 1597560)))) (node (node (node (node (lf 1335431) (lf 14362083414) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 13893165199) (lf 3211543)) (node (lf 112710479093893) (lf 3691421747) (lf 14564384981) (lf 3277149)) (node (lf 1237127) (lf 69823216672815) (lf 9076870068535266164902) (lf 15302099044)) (node (lf 1368227) (lf 44535120453701) (lf 2007267) (lf 12080578612))) (node (node (node (lf 13221601413) (lf 15301804132) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 14027448465) (lf 3227941)) (node (lf 2951695242168969052168) (lf 32988905898004) (lf 1567303803656110156) (lf 3244397)) (node (lf 1777825) (lf 680003) (lf 15638241449) (lf 1335363)) (node (lf 125905692598437) (lf 8560262138234951729288) (lf 2007221) (lf 1597504))) (node (node (lf 11208351879) (lf 3154436111) (lf 14698569875) (lf 3326257)) (node (lf 10134659219) (lf 1482921) (lf 53332690051105) (lf 3342715)) (node (lf 6936696433977169445004) (lf 117111747322053) (lf 1941709) (lf 1925283)) (node (lf 10846928735012479320070) (lf 1925339) (lf 1941693) (lf 14362894422))) (node (node (lf 110510650499207) (lf 35737416622097) (lf 1098997070629994644) (lf 3227975)) (node (lf 14295474325) (lf 1423172670715281460) (lf 468429893160960036) (lf 9664552976)) (node (lf 999903581216882830) (lf 47833655336967) (lf 1941737) (lf 11275165736)) (node (lf 216195324652584968) (lf 1695823) (lf 3318163) (lf 117661166649416))))) (node (node (node (node (node (lf 286725) (lf 15772221512) (lf 286725) (lf 286725)) (lf 11342766245) (lf 7449731143) (lf 3293449)) (node (lf 11342520453) (lf 11215841098488869093392) (lf 51682885648406) (lf 3195211)) (node (lf 117110136348821) (lf 12685107357) (lf 8707908163813707907236) (lf 1335452)) (node (lf 158336117375009) (lf 127008023060679) (lf 1712305) (lf 12080119860))) (node (node (node (lf 1089541) (lf 14362280022) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 53331750412361) (lf 3162395)) (node (lf 96216999387271) (lf 12148170899) (lf 6376104027) (lf 3318163)) (node (lf 14429905047) (lf 35738356260913) (lf 57731139051561) (lf 1278078)) (node (lf 55528357437477) (lf 44535120437257) (lf 2023635) (lf 109963377180726))) (node (node (node (lf 1105927) (lf 1884286) (lf 1105927) (lf 1105927)) (lf 11611185293) (lf 1728595) (lf 3227943)) (node (lf 7674638247921714299016) (lf 30239992635415) (lf 69825498701911) (lf 3244399)) (node (lf 10537361555) (lf 1859779) (lf 909419) (lf 14228414548)) (node (lf 6641602578041397330052) (lf 647235) (lf 16577781943) (lf 15301640256))) (node (node (lf 7305658333200028598407) (lf 11879702695) (lf 51132995510293) (lf 3309885)) (node (lf 46732801122323) (lf 4228341787) (lf 53332622835744) (lf 98965710602256)) (node (lf 846764701413179532) (lf 125907571875973) (lf 69826438094895) (lf 98967321215016)) (node (lf 127004935774343) (lf 7315529805) (lf 69827176415294) (lf 1884227)))) (node (node (node (node (lf 286739) (lf 14227865684) (lf 286739) (lf 286739)) (lf 385069) (lf 7449731087) (lf 3326221)) (node (lf 110512261177481) (lf 11879702673) (lf 9076798002144061571270) (lf 3342667)) (node (lf 47832446984199) (lf 1564735) (lf 135805726957799) (lf 1278016)) (node (lf 10805813393) (lf 118211393151111) (lf 1007667) (lf 116560312827956))) (node (node (node (lf 2483200005) (lf 876640) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 53331750395921) (lf 3326235)) (node (lf 13892706439) (lf 1482805) (lf 8255168603) (lf 3228003)) (node (lf 14429642887) (lf 35738289143856) (lf 15638257893) (lf 12080930868)) (node (lf 29140078338053) (lf 468418346611146760) (lf 2056371) (lf 125356540198966))) (node (node (node (lf 4764852231) (lf 1925246) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 6107619411) (lf 3195179)) (node (lf 1204243) (lf 30239925518358) (lf 12913153249393756520526) (lf 3342703)) (node (lf 120409073885339) (lf 55531042054213) (lf 1958123) (lf 1335392)) (node (lf 8412526040113556504708) (lf 1695949) (lf 8523833403) (lf 983104))) (node (node (lf 40134925950981) (lf 16040452263) (lf 50583239688212) (lf 3178821)) (node (lf 10537312403) (lf 12685107379) (lf 15504023779) (lf 13087408144)) (node (lf 12819062927) (lf 125908377182341) (lf 16040911023) (lf 13087604776)) (node (lf 127005875298439) (lf 7315628109) (lf 3187075) (lf 1597547)))) (node (node (node (node (lf 1335429) (lf 15772319828) (lf 1335429) (lf 1335429)) (lf 876591) (lf 14027448463) (lf 3227925)) (node (lf 95118293082253) (lf 11879653521) (lf 9076798002144061472918) (lf 3342673)) (node (lf 1237139) (lf 69823350956087) (lf 9076870068535266394278) (lf 14228357204)) (node (lf 417827) (lf 8486430125394151096454) (lf 67076786634802) (lf 15436513332))) (node (node (node (lf 11074084997) (lf 15436906596) (lf 11074084997) (lf 11074084997)) (lf 3020201997) (lf 12396644407632502292496) (lf 3277089)) (node (lf 2951623176328392572936) (lf 32988906012708) (lf 53332555817045) (lf 3342697)) (node (lf 1220745) (lf 1597507) (lf 15638257833) (lf 1335360)) (node (lf 88255274378863047984037892) (lf 8560262142083443769540) (lf 9224480056518695862450) (lf 12214796342))) (node (node (lf 10134560903) (lf 4228259887) (lf 14295916691) (lf 3326251)) (node (lf 3422740499) (lf 9076653868811560468630) (lf 14967038159) (lf 3219847)) (node (lf 86322065875085) (lf 55531042021381) (lf 1639370194860736556) (lf 1884323)) (node (lf 30239321546759) (lf 1695939) (lf 2056379) (lf 14227767363))) (node (node (lf 9740205152082650513412) (lf 1450033) (lf 1098997070630109332) (lf 3342661)) (node (lf 117110136283283) (lf 1548349) (lf 57731139018789) (lf 9664462864)) (node (lf 999903581619568790) (lf 1630279) (lf 1958121) (lf 11275075624)) (node (lf 26940786663461) (lf 15906480325) (lf 3252619) (lf 1032259)))) (node (node (node (node (lf 1597575) (lf 125358687682646) (lf 1597575) (lf 1597575)) (lf 1925293) (lf 16040845519) (lf 3227927)) (node (lf 112711552966797) (lf 3959857203) (lf 14564384969) (lf 3293533)) (node (lf 1499287) (lf 11732417495893935570990) (lf 9076870067985174806694) (lf 1884316)) (node (lf 1466531) (lf 57729259987013) (lf 2007251) (lf 12080627764))) (node (node (node (lf 11074183301) (lf 15301853284) (lf 11074183301) (lf 11074183301)) (lf 3984766962290204639244) (lf 14027432137) (lf 3309861)) (node (lf 97316510998665) (lf 12685058213) (lf 1826911) (lf 3260781)) (node (lf 1777801) (lf 811075) (lf 128108474212521) (lf 1597603)) (node (lf 125906229469349) (lf 8560262142083443769480) (lf 16443547861) (lf 13422362688))) (node (node (lf 13355835527) (lf 7449468967) (lf 1744981) (lf 3178813)) (node (lf 10403094675) (lf 12215287976) (lf 53332689952801) (lf 10470162448)) (node (lf 720662262378037388) (lf 125907840344261) (lf 1941677) (lf 983075)) (node (lf 100617059377319) (lf 1053962173398220994) (lf 137455329968316) (lf 786499))) (node (node (lf 11342520455) (lf 35737416605737) (lf 1761367) (lf 3260743)) (node (lf 14295408773) (lf 1423172670715281452) (lf 486444291670442020) (lf 15771762704)) (node (lf 1318945) (lf 12027628456416746422278) (lf 1941713) (lf 15771959336)) (node (lf 468400752277372964) (lf 5436465223) (lf 3326211) (lf 13422559304))))) (node (node (node (node (node (lf 155655) (lf 13422755912) (lf 155655) (lf 155655)) (lf 11879653543) (lf 5302181903) (lf 3326217)) (node (lf 13490004101) (lf 11215908654132681342992) (lf 47834259308566) (lf 3244363)) (node (lf 7822230220957683957892) (lf 12685058221) (lf 9003056068993060733092) (lf 11275567144)) (node (lf 1319069) (lf 118210990497927) (lf 1071986469257216176) (lf 12080144436))) (node (node (node (lf 1409359877) (lf 14362329174) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 44535523123217) (lf 3244315)) (node (lf 11745239183) (lf 12550856883) (lf 6241869907) (lf 3342687)) (node (lf 12282159251) (lf 35738356260897) (lf 66527500509225) (lf 11274616867)) (node (lf 29139809902597) (lf 468418346611163204) (lf 2023603) (lf 116560447045686))) (node (node (node (lf 1543577607) (lf 983147) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 5839167571) (lf 3309863)) (node (lf 7674638256168252850316) (lf 34638307581975) (lf 69825498701903) (lf 3260783)) (node (lf 12550643867) (lf 1613893) (lf 876643) (lf 14362001443)) (node (lf 8412526040113757855906) (lf 745551) (lf 16577650871) (lf 1884224))) (node (node (lf 1122313) (lf 12819243183) (lf 50583239802948) (lf 3326269)) (node (lf 46732801122309) (lf 8254906427) (lf 53332488618016) (lf 100065222246416)) (node (lf 14966841505) (lf 125908377247941) (lf 1648386740300103758) (lf 100066832859176)) (node (lf 100617059360903) (lf 6241755205) (lf 69826371108926) (lf 1884355)))) (node (node (node (node (lf 548883) (lf 125358553464916) (lf 548883) (lf 548883)) (lf 368675) (lf 14027448519) (lf 3211535)) (node (lf 13490266249) (lf 97318390276241) (lf 8191327264458147414166) (lf 3178833)) (node (lf 1252030384766599174) (lf 35738356244535) (lf 131407277777095) (lf 1278019)) (node (lf 1335331) (lf 127007486173319) (lf 811091) (lf 117659824472116))) (node (node (node (lf 4630683653) (lf 1925216) (lf 4630683653) (lf 4630683653)) (lf 4094042157) (lf 53331750363153) (lf 3178785)) (node (lf 13892968591) (lf 33538661834789) (lf 16846151899) (lf 3309923)) (node (lf 14429905047) (lf 35738289143840) (lf 128108608659657) (lf 12214255651)) (node (lf 55528894341157) (lf 114912455614661) (lf 1859795) (lf 15436529718))) (node (node (node (lf 2617434119) (lf 1032312) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488437388) (lf 5839151123) (lf 3244331)) (node (lf 1543675923) (lf 34088551759894) (lf 12913288357932669026382) (lf 3252619)) (node (lf 12550627475) (lf 46734143692805) (lf 1925347) (lf 15301640227)) (node (lf 1368103) (lf 1679555) (lf 8255135803) (lf 1032256))) (node (node (lf 40134926016521) (lf 12819226767) (lf 119311307415701) (lf 3227973)) (node (lf 14295408787) (lf 12819325083) (lf 1876069) (lf 109960827043856)) (node (lf 14966841499) (lf 7822338331541218279556) (lf 131407143362735) (lf 109962437656616)) (node (lf 6715398561535624495238) (lf 6241755149) (lf 3195139) (lf 1925315)))) (node (node (node (node (lf 1597573) (lf 14228062292) (lf 1597573) (lf 1597573)) (lf 483363) (lf 14966972615) (lf 3326229)) (node (lf 112710479126669) (lf 797232803100295312) (lf 9076798001593970114710) (lf 3178845)) (node (lf 12282159251) (lf 69823350956079) (lf 8781695141208057757862) (lf 14362574934)) (node (lf 811043) (lf 8486466157489704943750) (lf 2023669) (lf 12080472116))) (node (node (node (lf 13221568645) (lf 15301697636) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 14027448521) (lf 3178789)) (node (lf 2951695233922430500872) (lf 32988906012692) (lf 53332555767885) (lf 3178861)) (node (lf 14563844233) (lf 565315) (lf 128108608430249) (lf 548899)) (node (lf 88255274414894044026257412) (lf 7969930299079227113608) (lf 2007269) (lf 12214845494))) (node (node (lf 11208302727) (lf 7449485359) (lf 14698602707) (lf 3178801)) (node (lf 5570224147) (lf 1499317) (lf 122610177982670) (lf 3277179)) (node (lf 103914386186381) (lf 97926090784102505085681668) (lf 1941733) (lf 1925155)) (node (lf 30239724199943) (lf 1925327) (lf 16846119099) (lf 14228676692))) (node (node (lf 9731907719) (lf 35737416622121) (lf 9002984002601856041108) (lf 3162439)) (node (lf 10537312389) (lf 35738222026805) (lf 486445941139456068) (lf 125353990062096)) (node (lf 999903581619568782) (lf 47834058006599) (lf 1958097) (lf 125355600674856)) (node (lf 22542605918217) (lf 13758931085) (lf 3260675) (lf 1597566)))) (node (node (node (node (lf 1335443) (lf 15436791894) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 16040714383) (lf 3277079)) (node (lf 918828891648401540) (lf 3557187603) (lf 14564368585) (lf 3342685)) (node (lf 1761431) (lf 12819325111) (lf 1908841) (lf 1278059)) (node (lf 1859747) (lf 40136939708425) (lf 2007219) (lf 12214337590))) (node (node (node (lf 13221666949) (lf 1884267) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 114912724066449) (lf 3326245)) (node (lf 114908697043081) (lf 9002857884217955877012) (lf 53332690034775) (lf 3309933)) (node (lf 972865490509791368) (lf 1614019) (lf 15638012073) (lf 13422362659)) (node (lf 125905424130181) (lf 8560262142083443753096) (lf 16443547829) (lf 14227767360))) (node (node (lf 11208417415) (lf 4228243471) (lf 51132995625029) (lf 3195197)) (node (lf 12013707411) (lf 4228358203) (lf 53332555735073) (lf 9663963152)) (node (lf 846764701413228692) (lf 112713432342661) (lf 15906676941) (lf 1335416)) (node (lf 96218610196615) (lf 1679437) (lf 69827243532351) (lf 1597536))) (node (node (lf 13490004103) (lf 26941055115281) (lf 47834326425623) (lf 3293511)) (node (lf 14295670933) (lf 1423171021246464044) (lf 486445941139210276) (lf 9664659472)) (node (lf 53330676293649) (lf 12027664488512300269574) (lf 1941681) (lf 11275272232)) (node (lf 468396903785332744) (lf 6376005711) (lf 3350935) (lf 125357748158536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12122e8c5490ba1 0x9140ad4851888e 0x162c2f248538486 0x14142cd850a90ab) (w 0xc6c0e882c88a0b 0x18dc32781b50432 0x17ac2f985ed0bea 0x16c428a450b8022)) (q (w 0x163416548578b4e 0x216e2c9848490b3 0x11ce23d859d08e5 0xb2a23dc5ab08e9) (w 0x111c234485d8536 0x45408d802290bf 0x123c2d2849490c3 0x12562ab8792891f))) (q (q (w 0x1da2431c557101d 0x127c40b486585b6 0x3fc23a4867900e 0x21ae223848290d3) (w 0x1af2436c6d50d09 0xb6c3bf46bd8d92 0x1ff424f880c90df 0x1ff424e881a90e3)) (q (w 0x21d61c3806490e7 0x140243bc58f09f5 0x127c3df48798aae 0x14f4280487b8f7a) (w 0x21fe16c879e90fb 0xe1424948818ed2 0x22162c585e09107 0xd6c23848878906)))) (q (q (q (w 0x222e437879a9113 0x123a434c5c110d1 0xc542f2488d870e 0x22460f28064911f) (w 0x5c2449c61b021d 0x3fc38a4895830e 0x186c08848978e12 0x97c12d82c89133)) (q (w 0x226e0c3817284b7 0x205a44ec29b0571 0x188244fc79b01fe 0x16e440b45fb8bf6) (w 0x228643287848c43 0x228e2dd85b90f19 0xf2c32986a50d15 0x103444348a58432))) (q (q (w 0xe1c011440d880e 0x8642ff8654910f 0x229e22884748cab 0x13ea454c8550905) (w 0xb6c3c748ab8b22 0x61c09f48ad8ee6 0x1876367861c915f 0x225c07c80fb0f19)) (q (w 0x22c62dc8474912f 0x22ce3b282d90f05 0xb6c45ac2d70ecd 0xb6438548b39166) (w 0xef245cc707116f 0x188a45dc3bb07e2 0x22f608786238bfe 0x1fce3af87f30045))))) (q (q (q (q (w 0x22fe3bd82d90f61 0x2092460c2d90f69 0x124a461c807093a 0xd0444348c5870e) (w 0x231e223846a910f 0x11aa464c5cb0bc9 0x194c10c48cb8b26 0x116c0a584b28ca7)) (q (w 0x233e42a8484919b 0x47c3a487db10c1 0xe2c1c187fa90c3 0x234e14d82b691a3) (w 0xb2246ac08b027d 0x12c426b48d7862a 0x5e40b8841711b3 0x23761b0850691b7))) (q (q (w 0x120a46fc43d077d 0x21b436148e1898a 0x23962b488e38796 0x235c473c58d111d) (w 0x5fc27248e9898a 0x23b636785f291d7 0x8a2477c0110c9e 0x1a1a181c303060e)) (q (w 0xc1e1e5801111da 0x224a476c3e709c1 0x17c600885ef0be2 0x1a1a478c29b0569) (w 0xd3423348f38d9e 0x23de22388e091eb 0x140247cc1490965 0x157c28148fb8abe)))) (q (q (q (w 0x23fe14d82c891fb 0x2406182830b0451 0x5e40b982ef0645 0x17f62ff85fc85df) (w 0x17fe233858f09ed 0x23fa481c1a903f9 0xdd44704905862a 0x24262c682c8920f)) (q (w 0x13ea485c2750665 0x1ef2486c1a90a4a 0x7ba487c7c5069a 0x1242103c265040e) (w 0x14940ff491189a6 0x17d42f980109227 0x17d61a6846c8be7 0xea248ac14702e9))) (q (q (w 0xd343c94917869a 0x195436649198f16 0x1eb41a687a49237 0x247e0f08228923b) (w 0x862490c30d0bc5 0x10bc27348ef91de 0x24962c682b69247 0x13da327c64f0431)) (q (w 0x1a1c1e549278b12 0x24a62ab85028d0f 0x592495c8cb0571 0x1584281492d8126) (w 0x24c61a3846a925f 0x119a499c58d0bc9 0x17ac0084935896e 0x42424445eb8bda)))))) (q (q (q (q (q (w 0x24de15382f28bdb 0x121a103c19b040d 0xc4448d4939888e 0x17842f282610ad2) (w 0x24ee14d82cc9237 0x1222489c1a91225 0xdb4283493d898a 0x25060a2815e927f)) (q (w 0x31a312c6d10c49 0x10bc47549438526 0x1dcc262878091d7 0x251e0a280e0928b) (w 0x1154154894981e6 0x253604080c29297 0x5c24a7c14902bd 0x11442484951828a))) (q (q (w 0x2556141833292a7 0x13441e5886d0d41 0x21b6049894c89a3 0x13e24a6c34708e5) (w 0x3224abc2b90b22 0x11642494959814e 0x11c24adc5c70256 0xd1c284495d86ce)) (q (w 0x2586122816492bf 0x11d24b1c4ed0a29 0x29c139496581fa 0xbce0a382f292cf) (w 0x144a4b4c34709f5 0x51c0af496b8ac6 0x25be293880092db 0x14724b8c0590a31)))) (q (q (q (w 0x17f400849738b86 0x14b42e185188bfb 0x1bc1d6497589da 0x25e6053817892ef) (w 0xef24bdc0a30191 0x155c284497d8712 0x260601c816492ff 0x3024c1c5c90bb9)) (q (w 0x25aa4c2c05700b6 0x10a4b5c5e106ea 0x13b42894987868e 0xf2c479866e9313) (w 0x16a428448f386b2 0xe412281c89317 0x15342b8498d8332 0xe5e1a083968ae3))) (q (q (w 0xe4a1cac3410729 0xcfc1b943938682 0xdbe19f836e86e7 0x7ba1b8c33f06e1) (w 0x66c0f841ef8336 0x7260cc81c883e3 0x72a0e2c1990389 0x6640e641cb8332)) (q (w 0x71e0cc81c6839b 0x76a2aac5430aa9 0x64c0ec41db8326 0xd6619b835883b3) (w 0xdf21bfc33906fd 0x6440d9437d8672 0xd5e19b83568367 0x15a22b3c5450acd))))) (q (q (q (q (w 0x151c27545698a8a 0x6d60c881b489d7 0x23f20dbc191036d 0x16f446e48fd8b6e) (w 0x24be2db892e91bb 0x24fa436c18d10d9 0x132c206493f8b7a 0x142e0c8850a881b)) (q (w 0x422fcc5f90021 0x17dc00845ef8bde 0x17de32582188023 0x862325c64d0431) (w 0x1a0c1e542198ca2 0x194634283ca8c9b 0xf2a341c6890795 0x1a341e546858d16))) (q (q (w 0x1a2635684ea8797 0x13aa345c6b109d5 0x1abc275468d8d56 0x13ae35484ea8d57) (w 0x1742354c6d70ba1 0x1b4c2e846ad8db6 0x174636c85d08d5f 0x190230cc6d10c31)) (q (w 0x1b4433b46418da2 0x17de36885f68cef 0x13aa326c6d10c99 0x1b5431c44eb8da2) (w 0x197e36a865e8c73 0x17ba358c6d50d71 0x1b5432545ef8daa 0x194636a86508c97)))) (q (q (q (w 0x1aba346c6d50d19 0x1b3c30a46af8daa 0x18ee367863a8c2b 0x19ba322c6cf0c89) (w 0x1b3c33d466f8d9e 0x1a2636786888cf7 0x19c235cc6c90d8d 0x1b2433e46718d92)) (q (w 0x1a4e36486928cfb 0x862008c6c90021 0x1b2434142198d92 0x181635286048d07) (w 0x19ca315c6a50c55 0x1a9433f46738d4a 0x1a76352869c8cff 0x1a122fcc6a50bf1))) (q (q (w 0x19ac33446858d4a 0x18fe335863e8cd3 0x1922316c66b0c59 0x19ac30346498cd6) (w 0x185e33586168c0f 0x1832333c66b0ccd 0x19ac32d460d8cd6 0x19ae3f780228cb7)) (q (w 0x8a1eac3d50045 0xcfc01143438686 0x1a9639c8022867f 0x8a363c7ed0045) (w 0xd040114335866a 0xd161a280228683 0x8a1e7c3cf0045 0x1db401143d987b2))))))) (q (q (q (q (q (q (w 0x1b3e3f180228d93 0x8a368c7d30045 0x1eec01146d38fae 0x1b5e3fb80228dab) (w 0x8a36cc7db0045 0x1f9c01146db8f46 0x1db63ef80228e73 0x8a3c4c7890045)) (q (w 0x1c4401146ed8dda 0x8601083dc8047 0xf72388c73d07b9 0x741ee4017802e) (w 0xf763ad8710803b 0x1a92335c75b0cd5 0x1d64363418f831e 0xcd639d83348d4b))) (q (q (w 0x1a2a1a2c19f0689 0x65c355468b832e 0x13ae0cb84ea8d57 0x1a22346c1970d19) (w 0x1ca43644689832e 0x1b263a886ce8d8f 0x1b4a367c7410da1 0x1cd436a46d18e8a)) (q (w 0x1b563b186d68da7 0x1b6a36bc7490db1 0x1d5439c46d98e62 0x1c463a6876c8db7) (w 0x1bb239cc72d0f11 0x1c1401146e18dc2 0x1bb62c882b88047 0x13fa382c1a912ad)))) (q (q (q (w 0x22ac15a473d8352 0x1ffa3c4c1a90edb 0x23ba3d1c5270a46 0x69c3ddc29f053a) (w 0xefa3e9c2bb056e 0x1fca3ebc53906c2 0x212400b801d0042 0x48408b833e8fb7)) (q (w 0x78c2e285188fbf 0x113c1bd85f28fc7 0x20223f3c4850912 0x20f23f6c83d069a) (w 0x1e923f7c8090a42 0x1fe23fbc7ad0a42 0x1e4a477c80f0a42 0x1b1a4abc78b0a42))) (q (q (w 0x14524c7c121022e 0xd1c23c499183c6 0x14742b185e29327 0xcca4cac5a90b92) (w 0x9bc060499785ea 0x1124183499984ce 0x232c15b43078896 0x6840e781fc9337)) (q (w 0x232626088c8933b 0x124a069c0d30281 0x6440fe499f8b56 0x115c47c49a18326) (w 0x3824d1c5d309a6 0xa944d2c4590252 0xf2a152c0f1028a 0xe1428e49a7896a))))) (q (q (q (q (w 0x26ae15182ca9353 0x119a4d6c0e308d5 0x130427149af896a 0x86433149b1896a) (w 0x41423a49b385fe 0x8436949b58b76 0xb324dbc017003a 0x7436a49b983aa)) (q (w 0x32a4ddc84d002e 0x25ea4dec0930106 0x254060497b80f6 0x13e43a749bf8146) (w 0x22324e0c191032e 0x38c23a488d825a 0x271601d83709387 0x4140b2847907ee))) (q (q (w 0x4b446249c78b82 0x27261508594918b 0x1fca4e5c4d5091d 0x178a4bdc9bd12f6) (w 0x119a4e6c25504ae 0x179a4e7c33b066e 0xa1c4e8c25504ae 0x15242a285e293a7)) (q (w 0x171c097849293ab 0x193435b855493af 0x276e34286be93b3 0x8c44ecc54313b1) (w 0x94c48489cc93bb 0xbc27f490984aa 0x10cc326868e93bf 0x170c1c2848c8d1f)))) (q (q (q (w 0x278e118855493c3 0xbc1ab85fd0ce9 0x12642484357866e 0xc844b349e588a2) (w 0x279e2a384f892cf 0x27a60c9819103fd 0x11a42368353060d 0xbc27d49eb939e)) (q (w 0x277e0d589de93db 0xf0e1e383c30865 0x27be1f383ed09fd 0x171c4f8c12f05a9) (w 0x278c32a86c093e7 0x15142f049f58a86 0x17342f249f78a92 0x13da4fdc31113f3))) (q (q (w 0xe1428949fd87da 0x139420085e093ff 0x150c4f34a01898e 0x280e21283aa93cf) (w 0x7fa502c041067d 0x743644a07805a 0x220a504c0170042 0xee2505c4510932)) (q (w 0x2812506c4430a66 0x1f2c4db4a058332 0xf841f285fe936f 0x28463628568941f) (w 0x284e2a1854709ed 0x248250ac5cd0bc5 0xe2c21049218ac6 0x1354054843b0ad6)))))) (q (q (q (q (q (w 0x28660e782d4942f 0x15a250dc0210681 0x15741274a1d8d9a 0x194a50fc095049f) (w 0xcc2510c27704fa 0x7a428a4a23862e 0x7436b4a258ada 0x289e4118021002e)) (q (w 0x139a4bdc18912f5 0x4c42494a298856 0x2292515c5c7070e 0x17542ee4a2d93f6) (w 0x239e47382ca945f 0x13e2518c6cb0ad1 0x11444f04a338462 0xc3442a4a358932))) (q (q (w 0x14cc1c283bc946f 0x10dc21e87da9473 0x3d607a84749477 0x1a1251ec01706e1) (w 0x1a1a51fc4c70982 0x179a520c4c70982 0x11244d74a438ac6 0x28a625b8a28935f)) (q (w 0x26ee42680211375 0x291625b842d09cd 0x291e24b85af0a31 0x286e1c083871435) (w 0xeea524c385091d 0x239a525c8bb06e6 0x9b40f748e7862a 0x235a526c5190a26)))) (q (q (q (w 0xed2527c193032a 0xed2528c3bd006e 0x10fc1db43b586e6 0x123a041c08306be) (w 0x592529c3870262 0x29c0634a55812e 0x16cc15f4a57851a 0x100c2724a59931a)) (q (w 0xdc252dc425074e 0x6841054a5d87ea 0x28c04986d294bf 0x1f42530c0c90196) (w 0x298e19c8337074e 0x31e0648033018d 0xe52532c2810665 0x762287c50f0832))) (q (q (w 0x12f42f24a67821a 0x29ae02c839494d3 0x14124b8c05712e1 0x154c27b4a6d8ab2) (w 0x29be03b86c68aa7 0xe52538c07f0685 0x2232539c491082e 0x19b41ac4a75897a)) (q (w 0x10141be4a778bd6 0x3b407b86c694f3 0x29f6276850294f7 0x177253fc4510925) (w 0x11442384a818aae 0x2a161a684fa9507 0x11a2543c13114fd 0x1fd2255c4a50956))))) (q (q (q (q (w 0xd8c2394a8991c2 0x2a3604586ea9517 0x5e2547c3830a25 0x148c27d4a91815e) (w 0xcec19c88e09527 0x44430e864e952b 0x1fa439b885d05ee 0x26ca54bc00f0016)) (q (w 0x242454b87e90e6e 0x1cde1978331045e 0xcec3f4c2e31391 0x1cde1978737067a) (w 0x27fa4e4c29b0b29 0xce42434a978b86 0x5c19a4a998676 0x149c1d44a9b8042))) (q (q (w 0x124a54ec3370672 0x6a45494a9f8b86 0x712549c33d066e 0x170c4414aa1848e) (w 0x2a8e1b084769107 0xed2552c5b90bb9 0x17242ca43b594a2 0x2aa618a832c954f)) (q (w 0x105e24884170925 0xcba555c18b11a9 0x15b42c34aad862a 0x2ac61418330955f) (w 0x2ace096838d091d 0x1fd255ac3610a01 0x16f45514a95952a 0x22262dc88889547)))) (q (q (q (w 0x1cda55bc4510932 0x3ec23a4737862a 0x126c3878ab98b72 0x126c55c4abb88a2) (w 0x9742b44abd88a2 0x163430f82c90d72 0x239c2f285e70222 0x2af43ea89cf09b6)) (q (w 0xf1418a87370e1e 0x1fd43ec800f0016 0x3e4d6813e8017 0x1ee21e2c3370676) (w 0x2e3d08a950016 0x1f7235cc3871175 0xd84239400b8016 0xefa3d0c0ff0e6f))) (q (q (w 0x7454d49ad811e 0x115455149cf8fd6 0x2a6e033813e952b 0xef2551c5570a09) (w 0xc541654abf811e 0x2b0e22c88829583 0x2b1622080970195 0x1402563c6150cc1)) (q (w 0x1e82564c36109da 0x7bc28a47a1893e 0x3fc24d88a69597 0x2a0e1b08a82914f) (w 0xb52488c4571221 0x6343754acd861a 0xce41d3842f0e1e 0x1402567c3c5066e)))))))) (q (q (q (q (q (q (q (w 0x16bc550c5071542 0x3bc54a4ad18b3a 0x2a740338ace952b 0x16dc43c4a9d8fa2) (w 0x2b4e29684ed159f 0x1f9256ac5c705a9 0x2a4c3b54ad395a6 0xb5c16c87870fe2)) (q (w 0x2b4c3f08a938016 0x254e2e3895295a7 0x1fd44708abb0fb1 0x2aee3ee833b0672) (w 0x5f40bf8a8d027d 0xcdc23580e30f72 0x49416c876b153a 0x1fc43fa88e10fb2))) (q (q (w 0x1f74005833b0672 0x2a6a546cabb0faa 0xccc1598203030e 0xb643b587b9151a) (w 0x1c3c19b846b01c6 0xb5c3c38abb0faa 0x1fd447087d9024a 0x2c3ee833b0672)) (q (w 0x2b5e12281c4951b 0xbd428181650082 0x1f9419984ed0a5a 0x127453184df0aae) (w 0x1ee45698a8d0276 0x119c23580e305b2 0x16dc16b870f066e 0x23843ec8abb0faa)))) (q (q (q (w 0xce454987e10fea 0x2a3600587dd0676 0x25401d81c50a05 0x1f9406584ed0a5a) (w 0x4f424e8a630846 0x23843ec85b715a6 0x155c13a83390fea 0x2a3414186eb031a)) (q (w 0x1c3c16c876b0f72 0xb5c3ee8a930fc2 0x2a72531c33b0016 0x1bac0c68a6311aa) (w 0x1f640928a8d0506 0x38c38787f511c2 0xcec19c87dd08d6 0x1dac3f887b9066e))) (q (q (w 0x2aec3ea800b05b2 0x116c0a580e08dd7 0xecc289856b139e 0x7b419a80ed027e) (w 0x17141ae851f05a2 0xd943ef87e509da 0x148c3f085270fa2 0x1fc416c876b0dd6)) (q (w 0x52e569873b0016 0x1f5428c83b30789 0x13b42e2851f1576 0x1f441b287df0fca) (w 0x1bac29187e10a4e 0x2c3f882d90ed6 0x61c0a58ad30e76 0x2a243ec414b8e1e))))) (q (q (q (q (w 0x1f440a5849d0fba 0x1fc43b586eb0a4e 0x2c19d833905b2 0x5c01086d08297) (w 0x22421d9c815003a 0x1b421e2c3910146 0xe4a375c0ed01ee 0x1c3e28a85170b86)) (q (w 0x1f561f684a50795 0x22923eec5c31415 0x7123efc3190636 0xc2438647e58082) (w 0x273e27687e29123 0x282e1148901145d 0x298e07280e70bf9 0xada544c2eb0451))) (q (q (w 0x16f454147bb8f76 0x2a3608d88ae9507 0xa6c14f80310be1 0x17c623282b70576) (w 0x6d24e7c531139d 0x17e431d810d1372 0x121a549c6530c9e 0x2a7608682cd00a6)) (q (w 0x233a55dc3fd06f9 0x2142569c315098a 0x127439f4ad9898a 0x65c0c88a8495b7) (w 0x1554358860295bb 0x13ec56e83e900e6 0x24002874f1382 0xfa610781970322)))) (q (q (q (w 0x25d2358c1e912c5 0x22142424963870a 0xb5c527872e9383 0x2b7e2e18a4c949f) (w 0x5c00e8021031d 0x7060e0892e95c3 0x1b7a571c60700e5 0x108c22184e502fe)) (q (w 0x2b9e17a85dc95cb 0x27fa1e2c0790789 0x293c3b049ff89da 0x47c4414a4f8e66) (w 0x2bae20e801c95d3 0x2b72576c39b09c1 0x19e41be4add8a42 0x131420184bf0d5e))) (q (q (w 0x85c004848710a2 0x22f43564aef888e 0x3400484c5097e 0x16dc54048bd842e) (w 0xec1fb83731503 0xfa2578c45d02ca 0x14e44f489a10506 0x2b941ba83b90a3e)) (q (w 0xe6457788bd0906 0x117423e813f0942 0x1b7a1f4c74b088e 0x149c141873f0116) (w 0xfa403381ff03f6 0xb04399811d15e2 0x65c2ca85c90326 0x1c0c0c882b505ea)))))) (q (q (q (q (q (w 0x1d742238a4f0e56 0x293c39382dd032a 0x1ccc482876083f7 0x7ec16c872f07d3) (w 0x7ee527872b0326 0x1cac0c881950571 0x7ec07188bd949e 0x198a0fdc703030e)) (q (w 0x268617e83590ce2 0x2532572c5ab08f1 0xa244ac494d81c6 0x4fa579c08915df) (w 0x64c1f44af5811e 0x3aa1f4ca4f0e56 0x3400282fd158e 0x83e0fd8217041e))) (q (q (w 0x113410bc5cb0b29 0x233a563c197032a 0x139457bc327021e 0x2be6262800d0012) (w 0x138a57dc3e30975 0x2b1c57c8afb15ee 0x186434f8761098a 0x83c07586130c2e)) (q (w 0xfa43a588bd056a 0x340048005032a 0x293c39581fb0322 0xff42c588e0800b) (w 0x171435840099402 0x7ee15382f2801b 0x2b82107c42309c9 0x21c1dd43e98eae)))) (q (q (q (w 0x464561461986ca 0x22ec22b8aea8d63 0x48c4b88883091e 0x144c30c86b1031e) (w 0x1d5c2e184ed070a 0x1cba0c7c0050e8e 0x64c0848125059a 0x18660028747032a)) (q (w 0x149c3a7818f0e7d 0xdba0c7c75d0a46 0x1274441473f8082 0x2b0e03383ac8eaf) (w 0x6542308aa70bb9 0x25c1f44197832e 0x32406589a30152 0xcac36f84e70846))) (q (q (w 0x27a40fe806f04ea 0x4ec16c813d0e4e 0x235c39787030e96 0xad417a81970326) (w 0x155c2db81950322 0x1ccc45e8add0e9e 0x1d743b08a4f0e56 0x143a3849b0e86)) (q (w 0x149c16c87268277 0x1ccc46b872f0276 0x1d740ca81930ec2 0x16002874715b6) (w 0x64c46b82d90e5d 0x4ee3b08733032a 0x1428f818f0ea5 0x1b7a0c7c13b0e4e))))) (q (q (q (q (w 0x1ccc1418703031a 0x7f40028619027e 0x38c4f480670326 0x65409d87270572) (w 0x63c0c88a4f0e56 0x4ee19e86aa800b 0x1a2a0c7c33d0d11 0xcf42754191867a)) (q (w 0x65619e868c8327 0x2a520cbc4991505 0x1704453433d893e 0x118624e86b087d3) (w 0xf12275c5c7150d 0x150c3ea43c5825a 0x3d62e080f48a87 0x298230cc5a11329))) (q (q (w 0x168c28d46898312 0x115407a45178a2e 0x146e1f18a0e81eb 0x1a2e1dd803f1495) (w 0x2272346c5231069 0x269c23346ab8352 0x1094035830714c6 0x39c1d383a90856)) (q (w 0x12dc1e546b1800a 0x25bc3bc46df896a 0x1c9e0c885948e07 0x29da395c1b10571) (w 0x298c36f472f800a 0x1cce00288f508d6 0xb8616f82e10591 0x120c1d384451325)))) (q (q (q (w 0x1d1e41c8a088e87 0x1e023a5c5330775 0x1a84267474f8a46 0x61c0a946a18ca2) (w 0xb323a9c17902f6 0x3a23aec10b0546 0x1d8600285eb0c26 0x15523eac22d036d)) (q (w 0x163c27d84f7046e 0x42c0868760914f 0x9bc1248a88917b 0x5d444d815d02be) (w 0xb2402781108493 0x18c247426f8596 0x164247499380be 0x13242f0499580aa))) (q (q (w 0x21642f149a78b96 0x2826340837c93d3 0x138a507c521074d 0x246a527c4e507c6) (w 0x143e9491b800a 0x17ae00285ea8fa7 0x17ba008c0050021 0x1418345ef800a)) (q (w 0x17f600285fc860f 0x17e22f9c0050be5 0x1432945f9800a 0x195600286548ca7) (w 0x17da327c0050c9d 0x1432545f7800a 0x86600282188c97 0x27aa3f3c0050fcd))))))) (q (q (q (q (q (q (w 0x1451649eb800a 0x229600288a4945b 0x26ca510c0051441 0x141ab49b3800a) (w 0x27d600289f486af 0x17c23efc0050fbd 0x143dd45f1800a 0x29860028a628f77)) (q (w 0x2092002c0051525 0x4242424a638936 0x17e432381d894ef 0x2a1e341869a9507) (w 0x14bc4ff4a8995f6 0x2a4e29c88dc93ff 0xa0634782811149 0x9142c3841f0189))) (q (q (w 0x8fc2c340c58aba 0x17ac3004a95848e 0x6d42fc863c954f 0x2b6e26585e6958f) (w 0x1aa456ec4c50bcd 0x7438846a98b2a 0x2b864178021002e 0x2882575c5fd0795)) (q (w 0x2bde1978333061e 0x2be62128377074d 0x11642e3812b0921 0x2bf60d482b895f7) (w 0x92e126824b02c9 0x145c126c19b123d 0x48c4ca813e923f 0x264c4ca887495ff)))) (q (q (q (w 0x4944a948758246 0xadc0168ac692a7 0xacc27f4993856a 0x26561a6852108d6) (w 0x2b1e26583770905 0x2c061bd8a610321 0xad2449c5ef1125 0xe4428c4b03835e)) (q (w 0x2352582c5c303ca 0x33c3b048d5893a 0x130c25f8686960f 0x95e12b85689613) (w 0x11ca585c34915d5 0xd8c07e8b0d893e 0xae42c8890c961f 0x16f42978ab49623))) (q (q (w 0x20e2589c54f0a96 0x17144c84b158a0a 0x145403185129323 0x2c662a7854d162f) (w 0x2c6e343867b06f9 0x140258ec10d15d5 0x153c2a583610b7a 0xeb40d0895e963f)) (q (w 0x257e2a7854b0406 0x2c7a590c0ef0cd5 0xdd428b4b1f8a7a 0x28262fe8a089647) (w 0x17b2592c6551439 0xdba2f6c2d506ea 0x1f942804b27807e 0x152c10e8b298a06))))) (q (q (q (q (w 0x39440a4b2b8a9e 0x2cbe0c78594965b 0x1d4a598c10b0909 0x2cce00c806100ba) (w 0x6402f805b0ea5 0x2cde1a68838966b 0x2ce6030805d05dd 0x152c1a3834d1629)) (q (w 0x39416b8798962b 0xf2c18385fd08d6 0xe9c21589af084a 0x68424d8815162a) (w 0x8040fe806b00da 0x15041c288050a4e 0x205259dc3750fd6 0x208c1c988f7093e))) (q (q (w 0x2cec47bc37507ae 0x20bc3be8275109a 0x2c640f781cf1092 0x15342a785150446) (w 0x135c59988f69677 0x17142e1884d0646 0xf6c1eb82271676 0x54a47bc82f0446)) (q (w 0x5e40a9c17b0312 0x135c00c805f00b6 0x17142e1832303de 0x89c2a685130a2e) (w 0xa5c2a783db07ae 0x2ce20bdc223043a 0x64030805d02a6 0x88c113832307b6)))) (q (q (q (w 0xfc06e834082a7 0x4240ba8aab01bb 0x62c04583bf127a 0x73c0a9870f0886) (w 0x153423e88e909ae 0x153c1ed83d70eb6 0x1f2c10e8297105e 0x21340bd88f706ea)) (q (w 0x88c11383230f66 0x170c1c88aca82a7 0x88c2a681531046 0x2c9a0a9c17b0a9e) (w 0x20e459585050b7a 0x4fc16b87990352 0x19c0d081250316 0x2014293820103fa))) (q (q (w 0x9d42a583d3070a 0x87414b88490efa 0x73c0bd88f70446 0x153c0a985c50a2a) (w 0xb4c0ba48e98a9a 0x62c1df8aab01ba 0x110c3ad808b023a 0xe4c111821d052e)) (q (w 0x145458c88e909ae 0xf5c2a681530b8a 0x5ec47b854f07b6 0x3dc076834081bb) (w 0x1c820a9c18d027e 0x3720bdc7990612 0xbd455240dd8b06 0x153c2a68990852f)))))) (q (q (q (q (q (w 0x23de49982c891d3 0x3e4390493d839e 0x2b2e16d80dc9323 0x73c28a85970bb9) (w 0x154419688ff05ea 0x9d42a7854b0a9a 0xc544264b198f96 0x2b2c58c8798964f)) (q (w 0x37429a87cb164e 0x1ecc29a88e89597 0x192a06ec0dd1596 0x2c82474c6430466) (w 0xb643d94acb81fa 0x25a64b484789633 0x2c862a58551052d 0x177206ec0dd1081))) (q (q (w 0x152c2a882f50b6e 0x2cee01681b29673 0x13e259ec44d0905 0x195259fc2330476) (w 0xef25a0c2f705f2 0x22625a1c49d0116 0x69c10148998bde 0x2a9e5538072968b)) (q (w 0x23825a3c0ed0cd5 0x47c2474b4990aa 0x124c535813e9697 0x2d36072889294d7) (w 0xe525a7c6550d99 0xc542f34b5180c6 0x2d560d482b496a7 0x13ea5abc3e91029)))) (q (q (q (w 0x11aa5acc1ab06a2 0x6842844b5b869a 0x2d7e2fb86b696bb 0x2d860d2827d0405) (w 0x115415481271291 0x6ac1aa84fa9293 0xeb41f384e696c7 0xc4450a4b658856)) (q (w 0x2c4e589883896cf 0x2da632781d50be5 0x14225b5c4c51099 0x2db62a7854b0b6e) (w 0x190a172c2e50285 0x170c4204b6f8c96 0x2dbe5b781d896e3 0x2dce18b83110ca5))) (q (q (w 0x95a589cb131009 0xa42f948e391c6 0x1d740fe8201021a 0x15a412b825d059e) (w 0x150434386510d86 0x2cdc1d440298fd6 0x3dc3904b378a5a 0x80c0d18b7296eb)) (q (w 0x2dde141806f065a 0x2a325bcc4050795 0x8b415a4b7b80ee 0x13940bf86fc96fb) (w 0x2dfe41784230886 0x2e06272842f0df9 0x9405181450cd5 0xbbc0ba87210dfa))))) (q (q (q (q (w 0x1b0c0be817f0bde 0x10140148569149e 0x179c46481d111c2 0x43408588f710aa) (w 0xc8c47383150212 0x89c11182d70f66 0xf6c1eb84d70fd6 0x20bc42684c508fa)) (q (w 0xa616d87cb0efa 0x2dfc2c385331081 0x131406e854b0a9a 0x261c3c44b83905e) (w 0x16e45958839038e 0x4fc06584a10b02 0x19ac5ba80810126 0x1c8437e81450146))) (q (q (w 0x37410e817f064e 0x71e3be8799105e 0xbe440a89b11149 0x20bc3f585411642) (w 0x22942e5891a930f 0x10944c3833304fa 0x5d40e384e5149e 0x1504186831702f2)) (q (w 0xf6c1eb84d70fd6 0x20bc26289fb08fa 0x1e643be8b83100a 0x13ea0e3c84d0052) (w 0x20e448981a9073e 0x144c28e852d039e 0x16241ba88410b8a 0x153442a85e511c2)))) (q (q (q (w 0x135e41784c50a9e 0x135a4c3c34d0f11 0x21345c18805038e 0x4743be80290f32) (w 0x135e0c38720838f 0xa426b81c705b9 0xbe40d682b4838f 0x764321864b0bde)) (q (w 0x42c08685e704ba 0xa6c4738905062a 0x13144fd87eb0a82 0x7cc58c81ad905e) (w 0xa43cc884d038e 0x16dc59540298f96 0x2c6615682dc838f 0x2862595c1f511fd))) (q (q (w 0x286615a81fd0532 0x4fc2f9849b1659 0x38c3f5806700d6 0x71c2968840965b) (w 0x1e645bac1a91072 0x246a5c1c77d05ae 0x1634194827d1402 0x21345c182b51432)) (q (w 0x208c2e381250a82 0x1e64417830d0052 0xb643be87cb05ae 0x24cc5ba82b49707) (w 0xb5c3cc8b83109a 0x95a5bac2d90efa 0x147436683751406 0x179c0e781f90caa))))))))) (q (q (q (q (q (q (q (q (w 0x170c42688f713f6 0x2c9c2a785410a9a 0x9f441780291046 0x2354402884104ee) (w 0x264437e832d023e 0x20bc197817d02fe 0x1ecc0148823164e 0xad2501c7cb16ea)) (q (w 0xcb45c1c8ff03ea 0x2c9c50187990536 0x280e3e58b750f66 0x2e1613780110c3d) (w 0xad402780cf005a 0xa6c469885d11fe 0x2c9c3f582db0f32 0x280c3be8b878052))) (q (q (w 0x280e3e58b750f66 0x147428a8375166d 0x15340e788410b86 0x2cde01488230a9e) (w 0x73c42085c31351 0x26ca4d4c54f0a9a 0x1504198822f04ee 0x235437e4b758efa)) (q (w 0x2356417817d02fe 0x2c9c4d482e116ea 0x1e644c882d70f66 0x2e26496866a9353) (w 0xe440be8721054a 0x170c28e83310dfa 0x2cdc42081f900de 0xbd42a7854d039e)))) (q (q (q (w 0x1ecc593877d1406 0x2644014882305ae 0x1ac03688989323 0xa8c5ba832b0402) (w 0x264416782c905c2 0x2c9c3be8a030fd6 0xa43cc82d70f66 0x208c4d4880516ae)) (q (w 0x47c3cc8a030052 0x1e6416d80291046 0x15442ce85dc9133 0x1d5c42049918a96) (w 0x6a41a68b109353 0x17742ce89a89623 0xa4411854b0aa2 0x27d24d4ca0305ea))) (q (q (w 0x14740e781fd04ee 0x119c35884b706ea 0x13fc420858f0dda 0x15340d4834d121a) (w 0x20bc3f5854f0a82 0x208c59c883916e2 0x205417b82f90052 0x1df444c8a031642)) (q (w 0x1bb44d488048ddb 0x1f2c0148823023e 0x68429f820a8ddb 0x2c9c47f889d039e) (w 0x37424e8a2b0f66 0x1552486c07d0f96 0x112c27b85f30d76 0x1cac23584b70b1e))))) (q (q (q (q (w 0x2db441c834d0bea 0x1ecc14d889d0342 0x2434402836f05b2 0x3b44c8866b008a) (w 0x1fac1e980e301ee 0xbe417a80291046 0x20bc59088150e42 0x23c457490d8f96)) (q (w 0xaa44a348af893a 0x2e024c8c4590553 0x26a6417817d031a 0x28c032848b05dd) (w 0x20bc111817f0dfa 0x94c452448b8f96 0x293c19884b5084a 0x1fac2a084e309ca))) (q (q (w 0x122c5c44b37905e 0x250437e8089027e 0x23fc0e78b3702fe 0x26a416c87b3164e) (w 0x208c48688af100a 0xbdc17c82f50052 0x280c59088150e42 0x1bb43e58899105e)) (q (w 0x1ecc593885c8ddb 0x22643768109024a 0x1bb601488230f96 0x21de47a834d10ed) (w 0x152c2a885bb0bb9 0x2aaa0bdc17b0f32 0x223433580b101ee 0x208c1eb8223093a)))) (q (q (q (w 0x154637684bd0052 0x16dc4af8b2d1335 0x10c41c864f068e 0x28640d081a90346) (w 0x3dc496488d8652 0x88c33580b11133 0x5e40ba814507ae 0x1bb425e830d09ae)) (q (w 0x2b542d9849692bf 0xf6c1138b351666 0xa441185c7097a 0x9f445249a98dda) (w 0x150426d84b70666 0x1fae41786ed0fd6 0x108c3f5888d09cd 0x3dc04982f50196))) (q (q (w 0x2c44af80250102 0x154440289a90cd6 0x135c0ba8179028a 0x13042638311062e) (w 0xf5c111830d109a 0x1bb425e80dd0a82 0x208c2e3882f0f96 0x2ac437e44d78052)) (q (w 0x21c07b815311aa 0x2bec529848f0cd6 0xa4411875b093a 0x2d1a0a9c6ed097a) (w 0x61c496455181ee 0x208c2a889910cd6 0x5fc558475b8052 0xe9c2c08b148fd7)))))) (q (q (q (q (q (w 0x108c169806506ea 0x28c4d481c50192 0x8743ad80770026 0x54c40282ad01ba) (w 0x135c3f586fd030e 0x20bc3be87cb02f6 0x2042c080ca8eb7 0x15444c8866b0126)) (q (w 0x61c014882301ba 0x7141b78b6c911b 0x20e40e3888d0026 0x1bf43ad82f5130e) (w 0x135c0a988050fd6 0x11743be83d3043a 0x5ec156882f0f96 0x5ec156872105ba))) (q (q (w 0x126c5b8849082a7 0x12f40a9881508a2 0x54e37680291046 0xb640a9417b85b6) (w 0xf4e24e8af4838f 0x17d42c782b309f5 0xbd449644d791ea 0x1bf405882ee8dfb)) (q (w 0x12f41eb82230cd6 0x61c17a89410dda 0x71c3d98b87121a 0x5ec3cc81530f96) (w 0x22741a681b48163 0xc06b80e508d6 0x17dc30d863704de 0x122c19882530c96)))) (q (q (q (w 0x2014058807d151a 0x23fc0e7818707a6 0xbe417b890d10ba 0x1ecc5c38b270536) (w 0x15040bd8799038e 0x54c0f980291046 0x82a058c7210f96 0xd8c1d882db039a)) (q (w 0x7c423b808f163e 0x88c10e8acb072a 0x126c22880dd07ae 0x35c1918b3281af) (w 0x123c24885970b86 0x2054228849b12a6 0x89c11181530162 0x12f4014882307b6))) (q (q (w 0xa4411811f0dda 0x208c5b58b7e8053 0x21044028587152e 0x152c2a6877d0a4e) (w 0xa428f80dd0a9e 0xb64058c82f1092 0x1e640d6884c81af 0x208c05881f305b6)) (q (w 0x297a0a9c0d70f66 0x38c2a8889d00fa 0x376014851f01ba 0x22ba0bdc0e70be5) (w 0x2c9c47f81cf01ba 0x1c840a982db0f32 0x37605880d70f66 0x3744208b050e1d))))) (q (q (q (q (w 0xb6c3cc88ff039e 0x35c3d98153164e 0x153c1eb854d0162 0x2c63e580290a3e) (w 0x2c40848b6b0909 0x208a06bc82f088e 0x2c605880d7023e 0x210429185271625)) (q (w 0xa442480b1102a 0x3760a987ca81af 0x20e42de82050a05 0x2a5c38788050a42) (w 0x35c3be80dd160a 0x147c05888151082 0x152c2a788490052 0x802014c54d07ae))) (q (q (w 0x2c61be804b00a6 0x21442418051160d 0x80a06bc14b088e 0x80a06ec0270356) (w 0x1cbc23341538062 0x19cc5b98ada835b 0x71e19b835911e6 0x7c61a989fd08cd)) (q (w 0x12e2102c4a90b29 0xe5a10ec6830d36 0xee4064841b0146 0x89e1e384b88447) (w 0x28521cbcabb0905 0x2dcc26583b184ae 0x1b141d8864e87af 0xff425a86868763)))) (q (q (q (w 0x13942418a4f09c6 0x146c27343db888e 0x122e1a9846688ef 0x15062fe86df0796) (w 0x7fc101825303b5 0x153602981fe8a97 0x153e2ee85c90bc1 0x6dc100820d03b5)) (q (w 0x14620dbc54b0faa 0x19242a545518b42 0xc542f145978796 0x1b162e885948cd7) (w 0x17e4321863d036d 0xd2450446ed8bde 0xb3c2a281d50796 0x2a64264831513d2))) (q (q (w 0x1bf622384870806 0x1c3e0ff87d50401 0x1cba390c2330405 0x198a3adc02b073e) (w 0x8bc331c2fd0432 0x1e6611d85548efb 0x6bc15d47b38576 0x12a45bc47cb85f2)) (q (w 0x1f565b985e50bce 0x19fc51848058bf2 0x269c18b881586fa 0xf1c24180510bca) (w 0x214422384a90f86 0xb5c3cf4823869a 0x7f241cc10b105f 0xc6c32981a51466))))))) (q (q (q (q (q (q (w 0x2b6c2c485cd058e 0xf2c202882f0bc2 0x52c41c85f90bfa 0xd54223848300a2) (w 0x21260a5821c9083 0x76c426c1a503f9 0x27ec32387d51442 0x223616b87aa8fab)) (q (w 0x21242028adb062a 0x111c24183e71082 0x11a4411879110a2 0x2c6a411c44708d6) (w 0xb5c3db48418296 0x22be16b870a9093 0x1e92411c8231065 0x35450448d585ae))) (q (q (w 0x15241e485470b2a 0x52c1aa834d1046 0x111c241805108d6 0xf1c1be43c990a2) (w 0x19bc33b86990972 0x1441f383590cda 0x19140db46778906 0x208e32686870c6e)) (q (w 0x19242fe810b036d 0xe7c486c3cb0c7e 0x20e4397492d86ee 0x1654162870e9073) (w 0x17e40c8863d12bf 0xb5c3cf810b0bfa 0x24343c284470952 0x1e1441c8377073e)))) (q (q (q (w 0x6da41cc05107ce 0x64c0c886370c92 0x3541cf8595121b 0x52c44788930cee) (w 0x19da4d4c48300a2 0x52c4d484a9125a 0x20e4241805107ce 0x111c24188510296)) (q (w 0x20e652185168cef 0x1e7c16387c70a5e 0x1e143e287bd05ae 0x73c223848306ea) (w 0x192c32181da925b 0xc5453c85e69353 0x9f4510867f1352 0x7fc129892d13f6))) (q (q (w 0xd3c01580310406 0x111c24180510cee 0x22343c8467790a2 0x16542548822925b) (w 0x1bb637680d5121a 0x64431e84a912bd 0x24362fd810e9047 0x20ca4afc54b0c8e)) (q (w 0x20bc3c246778cee 0xd3c1bb8aea93fb 0x11a433b846a9407 0x6da1e4c3c9088e) (w 0x19b433a86410c7e 0x17e441141b786b2 0x111c1a78a030bfa 0xf9c028810b0eb6))))) (q (q (q (q (w 0xf2641683c88cef 0x2b6a402c5fd1009 0xff420284e50652 0x208e4fd8277114a) (w 0x101456d83171351 0x2d8441182011636 0x7fa50cc82f13f6 0xc641638653034a)) (q (w 0x1b7c2028adb0636 0x286408585fd0bf2 0x2144223848300a2 0x9f44114a19896a) (w 0x181c30287d49047 0x2b6c0bf831700e6 0x2c6c1fe840509ca 0x111c2418051105e))) (q (q (w 0x52c50c84b510a2 0xb1c426864e80e7 0x2b6c059831b0632 0x1b7c1fe840509ca) (w 0x42c55385fd0be6 0x1440a58a1900e6 0x1ce42884470906 0x146418685b105a9)) (q (w 0x10142e2853315b6 0x42c58d87950f06 0x2d841008805039e 0x1441ba83e70212) (w 0x283437240b38906 0x1e541fe84e502fe 0x208c05980671636 0x52c03987851232)))) (q (q (q (w 0x1441ba83e7068e 0x12d442884470906 0x1ce1a6835509de 0xb242c481f509f1) (w 0xca419582a105d2 0xb8c2ca40b39442 0x13cc329832d09f3 0x80c0e882c7058a)) (q (w 0x2d842aa80b30402 0x1f3c1ed817f154e 0x17e4360862701a6 0x212408585fd0be6) (w 0x120c02883e70296 0xd5425a8851088e 0x1cc3ce8073069a 0x188c001810e80e7))) (q (q (w 0x1bb2059c6df11e6 0xd3c1bb839f0cee 0x181602883e7088e 0x10140ff82c715b5) (w 0x1d6c3978b1b0062 0x2ca303c0510216 0x2ce25a83e70296 0xd640db8ae30ce9)) (q (w 0x6dc0158152836f 0x2cc1fe84e502fe 0x181430380511046 0x111c24183e7096a) (w 0x181c4fe814b10a2 0x120c30284b507ce 0x54e0a58851088e 0x22c221852f0771)))))) (q (q (q (q (q (w 0x20f44048701108a 0xc41018283036f 0x2124085875b0e5e 0xdd41f383470296) (w 0x1254280460780a2 0x16dc3ca84ed0a5e 0x1f3c303878b0f26 0x52c039860502a6)) (q (w 0x21442238483068e 0x54e2028b1a80e7 0x6844f3875b03fd 0x3543d882bf058a) (w 0xb5c07c83090532 0x1e5c38f85950b76 0xf2403985490a8e 0x11ac24183e700a2))) (q (q (w 0x52c223885108d2 0x3562fe86de80e7 0x281a1e4c1ed0a31 0xb41014605804e) (w 0x2d3c12b4607804e 0x97406b860704fa 0xc542f388f7080a 0x27ec4fb84470906)) (q (w 0x95e03987c3111a 0x181c313c90d1441 0x19de4498051019e 0x1bb62a485470b29) (w 0xab412bc2571065 0x208e02888928fab 0x15a42f4484d8906 0x2132486c3c70b96)))) (q (q (q (w 0x21360a58851088e 0xaea13cc2790c9d 0x24ca4fec1a305f2 0xae415d8203064a) (w 0x2d32503c02b0062 0x28660a58a0d81ce 0x27f41f38a071009 0x52c33b480588d6)) (q (w 0x19de4fd80cf00a2 0x19dc503c2c105b9 0x1f5403987970f0a 0x19de42884470906) (w 0x28c60d1822f0575 0x179420285cb0795 0x52c4494a338bce 0x28ca529c0511487))) (q (q (w 0xc9613b83250caa 0x179c2e584050439 0x76c1004a798bca 0x19cc3228359073e) (w 0x29e418b8b730c9e 0xc644864325864a 0x1cbc2858a030426 0x17f40d481a30d9a)) (q (w 0x14414d810b113a 0x11ac1f388510906 0xc92486c44708d2 0xa7c15c82b70352) (w 0x1f0c4fd89fd100a 0x120c028814b121a 0x11ac1f389f710a2 0x1f0a192c44708d2))))) (q (q (q (q (w 0x11a41928003100a 0x111c24180510296 0x85a192c9f710a2 0xd341a48a031602) (w 0x281a402c0e5088e 0x19dc1928a190faa 0x2144223848300a2 0x19de2028568864b)) (q (w 0x84c18c85cd0bd2 0x1f561e08a088bd3 0x1c12546c14b160d 0x24323d9c1a90f66) (w 0x2a9a486c89d034e 0x8e454cc2030172 0x142a558c14b045e 0x2132565c29b0346))) (q (q (w 0x6a41aa82b9053e 0x2b2a571c44708d6 0x19142a54acb8352 0x94c5188af58c9e) (w 0xae40ff8203053a 0x120c02881a70056 0x2bee223846b10a2 0x257a583c0a300c9)) (q (w 0x14406b8027005a 0x214406784470906 0x179c20288e292bf 0x119c4d782c7096e) (w 0xbc016860703fe 0x1cc4af80d7004e 0x111c24188510296 0x1792471c32513ee)))) (q (q (q (w 0x179a16fc5cd05be 0xbf41008b7304ba 0x2294333839f13a2 0x27dc36f8b1b0d0a) (w 0x257e16f84b7096a 0x10141bb81c71341 0xa7c15b82df12be 0x52c0d381a3109a)) (q (w 0x11ac428848300a2 0x11a457184b7096a 0x21320e3c9f7088e 0x71c15c829f15f6) (w 0x1440a58a0d13ee 0x71e42884470906 0xb1c17e822f03f9 0x74433b484d862a))) (q (q (w 0xad442688ff0bce 0x1b3433085e91596 0x24340738a610be6 0x238c0e3829b0216) (w 0x120c02889f70296 0x71e1928851088e 0x1440a581a71125 0xac3138202864b)) (q (w 0xc9415c829d14a6 0x11ac3e7832580a2 0x17a642884470906 0xd1c41485b712fd) (w 0x111c254859509d2 0xd62313c1a90342 0x1a6c326867106ee 0x19de1f384b90d2e)))))))) (q (q (q (q (q (q (q (w 0x189e0d4814b0c4e 0xddc426c6850275 0x238c34286c491c7 0x189c15c46c586ee) (w 0x11ac2f48003053e 0x20b4223848308d2 0x9e22f4c1c700e6 0x14e4282427984fe)) (q (w 0x2a9c0ff427f8aae 0x17cc327827904a6 0x95c3c842798296 0x89e1e0822684af) (w 0x10c4143c0b5050d 0x39c1138a088c4f 0x17a2486ca610d3e 0x111c24180511432))) (q (q (w 0x33c52145e990a2 0x25fe241805112bf 0x17a40e388490f21 0xf2c32481da8bd3) (w 0x4ec10249a186ee 0x11ac0d483e71406 0xa6c376889d08d2 0x7dc1d64205888e)) (q (w 0xc3c1f18a0d91fe 0x165425486ad0972 0xa6c22381a91602 0x193a571c4650d3e) (w 0x98a57dc1fd03a2 0x288418981d104b6 0xd2450185cf000a 0x2b8c58084670b2a)))) (q (q (q (w 0x1bb41bb8567040a 0x17f436685f9088e 0x98e0d181a90536 0x11a423583e70e5d) (w 0xf0411381ac8acf 0x2b8e17186ac835b 0x69c44e4b138952 0x8142b34b1581ce)) (q (w 0x2c542fc84470d56 0x43458a8262840b 0x288457d42638216 0xa6c15a82f905ee) (w 0xa6c376826315f7 0x2c542fc85f3088e 0x23fa131c10b021a 0xb9c5064b1f83ee))) (q (q (w 0x12a425c86ad07c6 0x802506c69f08ca 0x140e888ff04aa 0xe7c1a483cb0b9e) (w 0x111c0d18a0d08ce 0x80a002c3770536 0xbf4233822f073e 0x1415a82e31626)) (q (w 0x2c042ca829b088e 0x1984223829b0dda 0x1cf44f78798800b 0x6a41a688f5130e) (w 0x1b042238263000a 0x81458a85f30bfa 0x6b2002c10b021a 0x189a0d6c5fd0d3e))))) (q (q (q (q (w 0x97c05042638122 0x8bc17082788b9f 0x52c0d68a0884f3 0x52c54c4627888e) (w 0x1e640fc82868f33 0xbf410982e1050f 0xd4c2038ab10122 0x119c5048abb030a)) (q (w 0x6a448682b515f6 0x111c14d86ed0c4e 0x182c2fe86810bf2 0x17cc33086590c66) (w 0x2c5410280050296 0x16086810b0296 0x189e0a587d50e5d 0x2144241800504ad))) (q (q (w 0x1622385e9038e 0xabc17b86ed0d89 0x80c27084b50be2 0x52c1cf839b0692) (w 0x95e223848300a2 0x11ac530884b0dbd 0x95c2f4c467055f 0xddc42880510296)) (q (w 0x1b1212bc4470906 0x280c4d0829f0426 0x52c3e48349088e 0x42c3768a028cb3) (w 0x52c22386590536 0x138232cc34900a2 0xe6c1008659096a 0x111c4288483073e)))) (q (q (q (w 0x1440a585e904ae 0x111c241837710a2 0x139419585f084af 0xabc028814b0736) (w 0xddc028814b088e 0x17a65768466855f 0xada157c447055e 0x280c14f86c509f2)) (q (w 0x11ac27cc44711c6 0x12d425b86df14c2 0x17a432cc377088e 0x52c12b82af0f92) (w 0x111c428848300a2 0xc9c0c986a884af 0x1394336867105ee 0xff42028359056e))) (q (q (w 0xc940598003053e 0x2144223848300a2 0x64e23284b7096a 0x816028810b0409) (w 0x52c102884b0325 0x95c223848310a2 0x1d6c5a2419388ca 0x4ec2ca42058e5e)) (q (w 0x199c17e82e3055f 0xae433a86730346 0xc14f8359056e 0x94c4258af4864b) (w 0x28c415c81ff053a 0x1d6c10281a7162a 0x11940c983250e5e 0x111c24180510296)))))) (q (q (q (q (q (w 0x64e25b825710a2 0x80415982c70659 0x5fc4498aa715f6 0x39c2fc85f307b6) (w 0x120c028814b019e 0x224a192c851088e 0x52c19286ed0536 0x33c223848300a2)) (q (w 0x224a192c0e710a2 0xbdc19482b51656 0x17cc51083db053a 0x52c06780e70bf2) (w 0x212c223848300a2 0x11ac12b8851064a 0x1392192c4470326 0x2440fb80b70302))) (q (q (w 0xb9c10882b511fe 0xa6c2ca86ad1626 0xff4203813b12be 0x17cc319860b0bf2) (w 0x52c2418051019e 0x2c4c1738b828423 0x257c14d85950d5a 0x212c36f82110276)) (q (w 0x39c53085f9064a 0x12dc0c9846b019e 0x120c028814b096a 0x13820c9c851088e) (w 0x33c073872f07c2 0x52c0c9846908ce 0x2144223848300a2 0x64e0e3800504ae)))) (q (q (q (w 0x137c2ca82e315ed 0xeb436288e30d0a 0x2bc2108c6ed06ee 0xc2429784ed0aa2) (w 0x20f44048845036e 0xff4272817d0e4a 0xb1437682111636 0x73c1ba879d1092)) (q (w 0x80c0ff84830506 0x35c0008027005a 0x71c0a5844710a2 0x1425b84b501c6) (w 0x1f3c0c9807308ca 0xbc06b41b7838e 0x189a0e3c44708ce 0x120c017805115da))) (q (q (w 0x111c42880cf08ce 0x6dc0c98073000a 0x17f436087b28327 0xae425b8355053e) (w 0x6a40a5846908d6 0xab45038a52836f 0x1440db80e701ca 0x111c002848310a2)) (q (w 0xcac27241b78326 0xb1c06982e90602 0x1894320866703b6 0x27d41fe86b70d82) (w 0x94c02889dd13c6 0x7fc2c885890462 0xb406e8b6313be 0x12d425b80d7004e))))) (q (q (q (q (w 0x1cc0c980050296 0x111c2418851036e 0x35e55d84e081a7 0x52c02885fd0d02) (w 0x34c47a846706aa 0x6dc03980cf0906 0x214422380050326 0x1ce14e8a20800b)) (q (w 0x2a6a069c37b09f1 0x1cc15c41938942 0xc00081a7040a 0x2d72039c0d311e6) (w 0xa7c2ee82b90b52 0x52c2f8810f05ea 0xd620dbc5b7068e 0x6dc00080470756))) (q (q (w 0x121a0dbc3e70902 0x187433781b700e6 0x130c26c8b090d0a 0x212c41e85571066) (w 0x11a423584ab07ce 0x280a039c14b088e 0x1ac20dbc34906f6 0x14b4422420586f6)) (q (w 0x11c0ff81a10a0a 0x2c2424385f3009e 0x212c2238349036e 0x2112108c347097e) (w 0x14e4118c50109da 0x52c1a382111012 0xd941184211907a 0x81436a88090a72)))) (q (q (q (w 0x9245308145008a 0x61c10884670dbe 0x155c41984c3023a 0x1edc41e87250b6e) (w 0x39c072884b0ec6 0x52c223807301c6 0x1ce0148005097a 0x1afc261869d044d)) (q (w 0x27f44f7855513b2 0x111c23487050956 0x12c2a642058352 0x13c02381fe8423) (w 0x1504108c211090e 0x39441984c3097e 0x6a44f3820501ce 0x140a5844700e6))) (q (q (w 0xf9c416821c80e7 0x10d2118c46908d6 0x8441d582b316ee 0x298434881b700d6) (w 0xf2c342865111e6 0x95e07280e7088e 0xcb419782830305 0xc060d182b316e6)) (q (w 0x240457083211521 0x1d3412485dd0292 0xc960148187023a 0x155c29c85010b52) (w 0x20a438c87fd0b6e 0xf7c1a4832b8f56 0x38c0a58257068e 0xe640c983ac84af))))))) (q (q (q (q (q (q (w 0x101e18589608327 0x14e41b28503038a 0x16a40c9832b0ffa 0x16dc2ab8187064a) (w 0x1eac4148719023a 0x1425e847d08ba 0x8741ef83e3055a 0x12f4416825708ce)) (q (w 0x1324265823101c6 0x52c0398005098a 0x27bc2454193888e 0x39c07285fd0796) (w 0x6a410289e70422 0x1cc26484cb0326 0x1ce002814b088e 0x1cc3e784c50f85))) (q (q (w 0xe456b4073800a 0x81657382b68327 0x1a5c243810b0bd5 0x8c61f384b90cee) (w 0x121a12bc10b01b1 0x23cc2f980d30216 0x8c426184c51612 0x11a423584ab07ce)) (q (w 0xa6c54e86ed162a 0x2c7c1d540d3888e 0x100c1ff81ad061e 0x12b435384cf0d5a) (w 0x2bec0c885950602 0x17cc2fc8a610dda 0x34c07285eb0c5e 0x52c223829b153a)))) (q (q (q (w 0x12b41574231962a 0x1ab2157c4470536 0x23fc0c8859505ce 0x2b8c2ca42e78536) (w 0xb9c0fb8191056a 0x100c1ff81ad0756 0x6b6353829b099e 0x6b2180c5b70a0d)) (q (w 0x3942fc8a61055e 0x173417442af888e 0x68c159850b0632 0x28455842e98536) (w 0x165417182fd041a 0xba415a820d8322 0x5041e5834907c2 0x61415784c90996))) (q (q (w 0x2984223829b0dda 0x18a42f5865d0c5e 0x3942f7860f0022 0x111c0d642af8296) (w 0x1c9a0d6c0e514c2 0x832171c2cb0bbe 0xad41718481074e 0x6b40c2814105d2)) (q (w 0x129425c822707c6 0x1bb411882af08ce 0x19743178a610d3e 0x183c00886290bd6) (w 0x1406980e50bde 0x111c14d8a9d162a 0xcb20a0c14b00e6 0x121c17382c703ea))))) (q (q (q (q (w 0x17e457d82b306fa 0xd2425f84c50d02 0x298426186df08ce 0x3942f986ed1612) (w 0xa6c54e8b1501a6 0x50426287cf088e 0x34e03980050296 0x2443cc81f904c5)) (q (w 0x195c30484311562 0x744050814b0bd6 0xd4c2f7860f0352 0x17ac3178185069a) (w 0x9e448140a18296 0x1a5405041418352 0xa6c376834d0282 0x24414340a1888e))) (q (q (w 0x2841ff840b1562 0xd4c0c2814103a2 0x111c14d86ed069a 0x18bc3048a610352) (w 0x52c07285eb0cae 0x27bc25284b88143 0x50405084668283 0x298434f81a9088e)) (q (w 0x1b7c24540a18296 0x2bec05084c31612 0x39453085f90be6 0x34c0d4889d056a) (w 0xa6c58a86ed153a 0x140a5844700e6 0xdec03583a880e7 0x34e09087108143)))) (q (q (q (w 0x18f2090c3e70439 0xeac38783590ce6 0xffc2438047009e 0x121a0a0c0010806) (w 0xdec035870f009e 0x50434288f30c7a 0x21243ce41418002 0x14020fac4c5035b)) (q (w 0x1cc496420d8b52 0x1cc00281f50463 0x98e296850083eb 0x20f442284ed0aae) (w 0x42c4d542798b76 0x9f41eb8a20850f 0x17f4018802b0406 0x50434283cb0d96))) (q (q (w 0xc5414389d50996 0x7fa13cc34704f2 0x1d742fe80310056 0x1e4413c87c2855f) (w 0x11a423583e70956 0x1c3a13cc14b088e 0x4340ea84870096 0x17f2173c6390bde)) (q (w 0xa1c37e82cf03aa 0x9f432542e9862a 0x15a43b086c30c0e 0xa840ea81d10a8a) (w 0x52c16582cf13d2 0x60c1974325862a 0x173410c89b30c6a 0x1bb41d8818f0b2a)))))) (q (w 0x9dc13e8283058a 0x9c016860703fe 0xc541438325117a 0x9e40a584470996) (w 0x31f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6198574434810541547561),(4,4685909891720273322016),(5,1491011),(6,8781695141208258961583),(7,65287897892908279091839044),(8,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,85771705958532),(20,235),(57,6198574430962116370473),(65,7969916788280344584325),(80,3837314620635906121735),(88,98531291572679967443910697),(89,144296340892049234050952926176816436273158),(98,574467050008781183439279890568),(99,7674638256168252850309),(105,824241754735673440),(106,2150175606465360032561454028734468),(107,98531033390331524731691014),(110,3837377657284981858309),(122,118761551470739),(144,32040076413534073967386690),(157,27112800355),(160,9683608122196288601960393816705640708415636709383),(165,67),(169,274854728576330455127318609926),(189,119989023840511190087385094),(199,172880724388260616913650217632602163413033),(200,27381235811),(201,98967322140813),(202,26374602851),(203,125908511531209),(214,8456159284),(217,10773132750418941878276),(218,10773348923201055662084),(219,2150158273491421285300415744196626),(224,1044961022799421613),(226,810742502202318980),(227,3468402264857574277141),(228,1026915284316102788),(229,1026919682362613892),(230,1026919682631049348),(236,1324083581899038726),(237,1324087980348203014),(247,819750800968704134),(248,3837377684775725842509),(250,6198574430962116378665),(253,9224227824150620070045),(258,9224471044909783466004),(259,100067437764742),(262,9261364533069216522436),(263,114905475432480),(264,3837314625581896466439),(267,572011034853392434),(270,32040076413534073967444034),(273,38552277361872608571644550915801882760),(275,191321466445903),(280,50778721778975155612467241),(292,579423039746012322716259106964),(293,1067448230181314708),(294,8634116660276118233255),(295,846773498580074636),(299,26297162090371741957390355),(301,30239925592079),(305,9003074084491283415236),(311,10256777048639016419346),(319,125907571867812),(320,144294679032498808326202026140991415001134),(323,47832917008403),(331,137454792908861),(338,118209647976595),(340,7748456756011550802067),(343,8295763045718387087059775989792774),(367,69825297096763),(368,33539064520742),(369,1010197459141419770584160944150),(370,155037179830299),(371,534941162792116855188189850981278150705156),(372,172879228743066791496164526148620818497540),(375,8191174119527472611470),(377,9224227824150620029085),(384,1044961022799544484),(385,1053946228801650850),(387,262468981064678267941168398340),(402,21103603996822612458536146034575450130),(410,80273342496835),(414,125908377215123),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(427,25390246441303524251942918),(439,954875284611965060),(440,1026932878649892996),(441,1026937276964839556),(446,1468216364308684806),(447,1468220762757849094),(457,963883583378350214),(458,1035941177416278150),(459,98530922678336388128636934),(473,981901280825409620),(474,574473094970082798742581878982),(481,1513259508011958288),(482,1040449722765156487),(484,74357498236005667501957255),(485,15053020595190753755202),(487,923326993851793540),(489,7933005268139679858836),(490,932334193106534532),(492,986377388634980484),(493,980480551227332701892322541600),(494,119860593524899),(500,14430150837),(515,779213455983091860),(518,69824827482127),(523,9076770979996205965462),(560,127008023060627),(569,118761551593620),(571,31435797989182994966487072),(573,1130537661385842836),(583,999917878962077846),(586,130304208306228),(597,52232909922324),(616,311992929939422362203222278210),(619,257522056942888122233301475381),(629,7969961830873688367239),(642,1062977070777794724),(647,1076488417469587590),(651,1071984270166769830),(653,468429892288651341),(673,15053034108739421585474),(677,88859884907659498210000902),(679,9003074060844937363550),(681,1067410293070250052),(682,200118431744044),(691,2028451434957481487536541967368196),(692,201218077605934),(696,131407076245678),(715,144297005364033118361623226633596507848710),(743,1216014784571498502),(744,1819523526945357882),(757,1751936540138848260),(758,609126650398519927660924878935),(759,1769950938648330244),(760,230282539526695494737429979142),(761,1787965337157812228),(762,454914145604149268),(763,1751958533056086060),(764,1823994134176776196),(765,3318039),(766,1842008532686258180),(767,3984965149814021595204),(770,468396903785209861),(771,468400752277233669),(774,3350797),(778,3252501),(779,3350805),(780,9261305965378909757502),(782,3252503),(784,16442654804),(785,3350807),(786,3186971),(789,3318043),(790,3350811),(797,3252517),(799,3350821),(802,3252519),(804,3350823),(805,1769972931565568044),(806,14352044320389790793794),(807,1783483730447679532),(808,14499618272979467206722),(809,1819512527466643500),(810,1842030525603495980),(812,1405091243848321307151405925271752637778665478),(813,3350833),(815,3219773),(817,3910998007541573992492),(819,3350845),(820,3350847),(821,572024230267854903),(827,17614299422823098871922676655381299204),(829,3252551),(830,3285319),(831,3318087),(833,14794766178158820032578),(834,14942340130748496445506),(835,14610298737421724516418),(836,62870636581020078424784960),(837,574473094970082794893888102536),(838,1035953266741813289),(839,262470492148165809933201719312),(841,3285329),(846,3318109),(848,311992929976338370547801489474),(850,80273342496875),(853,454893802491289620),(855,1769983931044282426),(860,70125667499474967975755911),(862,3285357),(866,1405091243848179315427388402838310094989901874),(867,756685010740740136),(868,1026900988382969956),(871,900800198816596040),(872,954843394345042004),(873,80273342496832),(874,80273342496894),(875,963850593599782998),(876,819735405523927094),(877,126453636186244),(879,123314344747336099095494722),(880,657604719426961424),(885,954849442665644116),(886,7181320242),(897,1035937876733272169),(904,80273342496864),(912,3837197513300155637768),(917,454892702778163205),(921,144296507045528899218114112860379381407750),(923,1031443076219478164),(924,810728206269186100),(926,3984965149812410720297),(927,954875284611965093),(929,4949435350481835827335046489514054),(931,1026940575633997924),(933,8523368650087532626056),(935,756674014751826021),(937,67103426624814250410000526),(939,1040449725517078678),(942,47832447107091),(944,2435204416456364179460),(950,3837377668281373466660),(958,3910998007541574017070),(964,3837377668281373466665),(976,125908377215157),(977,1026930674324283433),(985,110016086962603933848379412),(989,2150098844208105591415719610859524),(997,454899300049461268),(1001,2150098844208105591415721020260358),(1003,8449581680390435315848),(1005,119860593524856),(1006,1040449725718405270),(1007,2576128490155799620174094440783916),(1009,8560329705973257527465),(1010,887308094182588581),(1011,119989355976491107170304004),(1012,441397847553171511),(1013,436884902143926289),(1014,1026930674659663941),(1015,1026930674659958889),(1017,80273342496888),(1019,8412616117600708796470),(1026,1416241614287347687134003805873288013120970758),(1034,4095528504721639063558),(1041,2619734925730520383492),(1047,12147228726),(1052,70126220825214540153864254),(1056,32039854985043498058178566),(1062,32040224014508261408079938),(1064,51682885672982),(1065,6383316631413488566420),(1066,69825297276990),(1067,1071984270166614182),(1068,67624126308374),(1069,51682885394454),(1070,34088551882774),(1071,50583374045204),(1072,10134519894),(1073,130306355789908),(1074,12147228712),(1075,119305065365576),(1076,118761551708341),(1077,51682885673030),(1078,936835043887792261),(1079,12147687464),(1080,119303454752840),(1081,119303454769224),(1082,8191327264457542975623),(1083,3837377681477190885412),(1084,1099005867797004484),(1085,119302649348160),(1086,73753182891143743537709225),(1087,11341922358),(1088,4295409704),(1089,8523368657784919367830),(1090,69826371108947),(1091,7933005284632488460420),(1092,972894631594926281),(1093,8053489704),(1094,12147490870),(1095,572024229194113079),(1096,12685058112),(1097,2435213424755130548228),(1098,855770251199168654),(1099,9999908916),(1100,846764701413154949),(1101,999885439275024526),(1102,30240126828564),(1103,81921670021172),(1104,4295393320),(1105,16442359860),(1106,262470492037476332793191841836),(1107,13429698115552707969092),(1108,572008835561603134),(1109,468429891147554852),(1110,117653515960360),(1111,12147982390),(1112,118761551708308),(1113,3624304680),(1114,99517077045288),(1115,11342676022),(1116,10469425192),(1117,8560262140434176327816),(1118,26296571794562482562048004),(1119,7181090856),(1120,11342381110),(1121,119305065381960),(1122,9076770979996205916295),(1123,47834460618772),(1124,69825498669118),(1125,46733808001044),(1126,1126021967331434643),(1127,572008835561537558),(1128,1040445326731427912),(1129,32989040254996),(1130,109963310071862),(1131,571992890495352870),(1132,122609909481627),(1133,7896102784337878106254),(1134,8560320698775009566884),(1135,8560262140434176311432),(1136,572010484829143110),(1138,33551602609416438540681262),(1139,572008834085085206),(1140,10884056418588134064165),(1141,436900845800923153),(1142,436900846270783557),(1143,8412670170691841892436),(1144,32989040255012),(1146,454914145604223049),(1147,572008833883758630),(1148,1126021967331868829),(1149,9003056068993060806852),(1150,1044961022799618212),(1151,34088551882790),(1152,1053946228331790493),(1153,3837377660034230853670),(1154,571992890495377446),(1155,896286151345365074),(1156,69822679752751),(1157,97311141625888),(1159,1026930671908069440),(1160,1108005919353659542),(1161,3726571094801937383432),(1162,8191210155471317213334),(1163,3837377677628094857224),(1164,8412616116498780954676),(1165,38387896255751704210317356),(1166,8412616117598292582454),(1167,589330189420618157237992784041),(1168,131404458352762),(1169,436899746289025041),(1170,67623992074260),(1171,554002134774620228),(1172,1099005867797004452),(1173,382843355278901268),(1175,1044961022799356068),(1176,108307600261140),(1177,69825297104947),(1178,436895898602676292),(1179,9224227824150620070042),(1180,47834460635158),(1181,30240126844950),(1182,752170963067977783),(1183,8560320698775009263749),(1184,846764701413179539),(1185,7674624745369370738828),(1186,963862685744357416),(1187,7748434238013413949587),(1188,117110270566547),(1189,959367336481177747),(1190,118761550553109),(1191,986391683225854100),(1192,7010483410271739207822),(1193,999917878962200759),(1194,292766963879641105),(1195,8412616116501197168692),(1196,7674638264415596716168),(1197,972895730301067411),(1198,9003042551046480740557),(1199,243207025671061508),(1201,1040457422434017446),(1202,1098997070630109317),(1203,8781474434586324025489),(1204,604179122219459154038571679780),(1205,609136625549358389139277070407),(1206,846779545021554836),(1207,1035937873579024425),(1208,9076843046387410083975),(1209,8781690634858913120422),(1210,1040457422433992870),(1211,3837283095438514528273),(1212,8191210148874247389329),(1213,62871559003798204203540600),(1214,70126220906302428157116551),(1215,28412966863737468869582852),(1216,6936718953624775065733),(1217,134156257820795),(1218,6494006103054195196039),(1220,9076870068535266418886),(1221,9261364533069014925476),(1222,125355601207437),(1223,824251100920053800),(1224,7932924196748646318227),(1225,2028404386586195586886435954900998),(1226,299614134230816775455837233205),(1227,103908211294240),(1228,7047444454062500708488),(1229,382843355748802580),(1230,752191854459879465),(1231,9261373529272213880982),(1232,144294679154188313281223648958407906746374),(1233,14698602653),(1234,968371786755506323),(1235,69826371084375),(1236,32038674285319895036256262),(1238,8560262142083443753129),(1239,53332421550148),(1240,572010485097603104),(1241,3910984495093021786156),(1242,972894631594729629),(1243,119860593524800),(1244,247725470047715335),(1245,119860593524862),(1246,62871559003799854209179781),(1247,53199119357155448965890183),(1248,572017632124526614),(1249,1098997070630109205),(1250,1026932878649893005),(1251,564565040962561218607280554141),(1252,549493036112338997),(1253,972895730905170070),(1254,69827176046639),(1255,1040457421293019305),(1256,69825296998447),(1257,91883048187080092137390096),(1259,972895731106496695),(1260,4021795574921199894572),(1261,13466600604851732316226),(1263,3984965149810598518789),(1264,8523395679932775022793),(1265,200118431744049),(1266,9076798001594171465878),(1268,572017629976780822),(1269,262473817100029646078455365636),(1270,3837377684772437008389),(1271,468429892825489444),(1272,9076766462650871070886),(1273,968378385771675814),(1275,8523702366),(1276,69825297104955),(1277,69825297129531),(1278,292763115857453076),(1279,9076870067985376272585),(1280,572024229395554336),(1282,108312969494662),(1285,73753182913633152425803933),(1287,4464566973385440542788),(1288,217710752022574),(1289,58830852235332),(1290,69826370846779),(1291,127008023109777),(1292,3136189716049103593478),(1293,579421832775745762476176982148),(1294,224307821789230),(1295,6936768500367971557521),(1296,14905446628855839596585),(1297,571992890025566240),(1298,9076843046387410460847),(1299,981902380337037398),(1300,436895898267099168),(1301,7969961829224622252167),(1302,21103644601263457654040081686669410348),(1303,134156257820859),(1305,1010197459362776192571587182654),(1306,1040453574143418569),(1307,105011884048467),(1308,8523368657784785150088),(1309,119860794826872),(1310,70730573144651400432124101),(1311,122408425186410819356295234),(1312,119688342092277903713206338),(1313,243207025469734916),(1314,436895898266763281),(1315,609136625549340423124380074134),(1316,8523395679932774949014),(1317,574473094970082794893887996036),(1318,609136625549358428175966994566),(1319,53332622811168),(1320,8560262142083443769477),(1321,319785261900906500),(1322,7564011834922329342097),(1323,936844940499099788),(1324,604183655728356383366185123981),(1325,3837359659931050475552),(1326,1067478469435760772),(1327,8560081976655522889765),(1328,15089819494550180372486),(1329,119311306784854),(1330,292766964148076561),(1331,88859257722867340760375319),(1332,122604070322238),(1333,40878426359450087458638502489129926804),(1334,1044961021390258340),(1335,6198763614035793444904),(1336,7785431311700773118084),(1337,4990042280206309504225034221305990),(1338,972895730502000735),(1339,83019436843090),(1340,2576128491969778721973088668893246),(1341,756691059061342248),(1342,9003074085041173471396),(1343,9076770979996407218326),(1344,16779092156),(1345,19948973304261589440970756),(1346,3837377684775725768740),(1347,12876304794493026664514),(1348,262471399174598938578800705602),(1349,972894630990479493),(1350,234199826416320516),(1351,74357719601440902302261449),(1352,8191286718315256610966),(1353,1031448573777617060),(1354,1071984268623061157),(1355,8781695141208057897161),(1358,391858251249369095),(1359,8523368657784919343254),(1360,604184865318429929681886445700),(1361,127558718357668),(1362,137454792908988),(1364,571992890830938160),(1365,972888030498160785),(1366,571992890830938144),(1367,8707908164912011411631),(1369,999917878962151559),(1370,73753182904656193365123273),(1371,118211795853513),(1372,118761551708317),(1373,1468218013576126470),(1374,14430150813),(1375,8560262142083443769513),(1376,571992890495352854),(1377,617050328923709508),(1378,7563957791726800871560),(1379,572004986935435337),(1380,73753182904657293078077641),(1381,172881056005563541084963187352185109266436),(1382,9076622340864584368191),(1383,127558718603460),(1384,70126147096801536703266948),(1385,4685909891719199383574),(1386,7932955736241568268438),(1388,572010484829167638),(1389,572017631654699070),(1390,572017632325853246),(1391,574474002033395896488501248134),(1392,119860593524832),(1394,1130537661184376980),(1395,137455329968189),(1396,1040450275608510665),(1397,262470492037476332790507159556),(1399,7674633757517434462344),(1400,75565132589844066395652181),(1401,936844941103202449),(1403,122105418783588137889505312),(1404,3837359664329499680836),(1406,454892702778335252),(1407,8191327264454791561351),(1409,454896551270432813),(1410,8560329705974398263431),(1411,7305658333200229924999),(1412,119687567288493311217205314),(1413,17614096571487847391846150224063021060),(1414,117111478845588),(1415,14295834757),(1416,3726625148993387438100),(1417,1837537925454864445),(1419,9076870068535266394247),(1420,12215189557),(1421,262470492037476336092599304198),(1422,17614096576439607659654618920056406020),(1425,1071984270166507591),(1426,4095654608808867905580),(1428,604186074354943536044875022504),(1431,1787996128986939442),(1432,423386199232012307),(1437,10773132750418941878293),(1438,51683154124870),(1439,468429893160902701),(1440,15089914069593136472110),(1441,8560257638483816398993),(1444,4685909895568966598718),(1445,122060287959238),(1448,1035941177416278183),(1449,572017632124346423),(1450,454896551270432809),(1452,3837377684774920200197),(1453,454910297112125460),(1455,1643872141999194156),(1456,3837377666631099293704),(1457,3837377684775725506565),(1458,3837359658831538552840),(1459,69826370871355),(1460,17613609726801645310645872814238875652),(1463,32038674249289998237229062),(1465,14905541226988472623148),(1469,972863841108107399),(1470,270245118056210477),(1474,212945636320753039272520499204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743596,get4 s2743596 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743596 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ca10cc52d0a0d 0x1403981f5031e 0x98e2768262831f 0x1e4c3ca84950b6e) (w 0x8a6014822884f3 0xc0a162c0291201 0xa400b43038052 0x76014801c802f)) (q (w 0x28f2010c0290041 0xa450d432b8052 0xec60148a0a86b3 0x247a124c0290491) (w 0xa412643d78052 0x7cc0c787c28053 0x1d7430280e8831f 0x102e26287ce849b))) (q (q (w 0x10c60f98005031e 0xbc21ac14b0ec1 0x139c19480b08917 0x121c16783e10692) (w 0x122c08681d50282 0x1cc22382e70cf2 0x12fc26181f50296 0x63c21881f3000a)) (q (w 0x1652173c02f08ca 0x1b120cac1950d5e 0x65433c837d0692 0x3441438487061e) (w 0x111c17380070216 0x131426181f50296 0x7cc002818f097e 0xb0c2ca41958862)))) (q (q (q (w 0x1fa451085d10662 0x4ec57b824d0587 0x12dc36f86850c2e 0x111c0ca846709b6) (w 0x12fc261814b00e6 0x63c26284311096 0x6560f9800503ea 0x4ec57b82c3055d)) (q (w 0x12dc36f86850282 0x654234846b09b6 0x52c03984471096 0x12fc26284c303ea) (w 0x63c21881f3000a 0x34e08b80d28277 0x1ce208bc37d090d 0x2cbc3274141802e))) (q (q (w 0x6561898652831f 0x45e003810b022d 0x69405882550ca5 0x84424382a1059e) (w 0x17cc0868a9d03aa 0x2c24342867b022e 0x12058c4c3097e 0x45e3e181f30816)) (q (w 0x1426280730359 0xd4c05841ad83e6 0x111c47a846706aa 0x7cc09d814b000a) (w 0xd3405841f5835a 0x52c002844706aa 0x12dc0d6813b03e6 0x278c4ef42a183ea))))) (q (q (q (q (w 0x8ec17f40dd81ba 0xa1c0fb830f09fe 0x37405880e9075a 0x2bdc150846b049a) (w 0x1a1430b86670d7e 0x136426d84b70dbe 0x130c25f81ad03ea 0x52c0398005088e)) (q (w 0x2c60f981170276 0x37600b80210db1 0x6b60f980b10461 0x7a4146856d12cd) (w 0x8400e86da83eb 0x2c44194231802e 0xd4c58e82e8849b 0x132409d814b06aa))) (q (q (w 0xc5414380050996 0x6b40f98117049a 0x22f401689ee8543 0x119c2358325043a) (w 0x132c18a82870542 0x2c40d6824d0992 0x1cc0028447022e 0x1609d81f30296)) (q (w 0x19ac3d840b19096 0x15142a487c905ae 0x1cc00287970162 0xa6c54e400583e6) (w 0x100c1ff83a680e7 0x45e0398a608163 0x4ee010801d0281 0x50600b80210d8d)))) (q (q (q (w 0x10a08bc447022d 0x8b419640438126 0x7620d6c2b51326 0x120416582cd0626) (w 0xbdc17c8652849b 0xabe29d8aa28543 0x1c068824d090d 0x3460a580e9117a)) (q (w 0x93600f80150db1 0x51411480990db1 0x9340b2815f028e 0x342126c24d058a) (w 0xf2c30a8645022e 0x12fc26184471612 0xb0e0c3871881a3 0x88c2c385110a01))) (q (q (w 0x110c14a85570772 0x5fc047853d0e02 0x20f427388090b6e 0x3441a983e10692) (w 0xbc1a3800b08fa 0x61c002878108ce 0x1f3c23487250f6e 0x1b72068c833088e)) (q (w 0x1e02173c1870316 0x34600280d105b2 0x22ca174c1870e0d 0xa240604313800a) (w 0x5940b482c5064b 0x3020b4c09302ba 0x3dc38843b9814e 0xa4411443ff81da)))))) (q (q (q (q (q (w 0xb9412b44318516 0x11ac01885f3050e 0x1cc14d81170572 0x8a212bc62d088e) (w 0x57c04a82e5828e 0x11aa245c2c502ca 0x133c1f386a714c2 0x1a6224ac4a50d42)) (q (w 0x1254113869f04ae 0x89e2238073094a 0x8d611a822d016d 0xc7e190831f0451) (w 0x1eda24ac9cf1089 0x143c084b985b2 0x1416d8780899f 0x142e16d879c89f3))) (q (q (w 0x12dc36f8b0904ae 0x1e0406884a50986 0x144626787f5000a 0x144427c82270f39) (w 0x34606887f5099e 0x1962113c53f0775 0x71c2344511869a 0x2c4c2ca41c7888e)) (q (w 0x1cca279c5fd09e6 0x111c32c83770a22 0xadc39584f28a23 0x10ca279c46b0572) (w 0xf841fe839b0d2a 0x119c0e3817f14c2 0x52c271885f09c2 0x2144223848300a2)))) (q (q (q (w 0x1d9c16b8764838f 0x77c05580648867 0x77e12585dc8157 0x150624180511431) (w 0xa24162454d888e 0x10fc04b80cb02ca 0x26f41b982228aa3 0x51412442238aa2)) (q (w 0xdce00288a08493 0x159a2e8c1450e71 0x11a415c84f30062 0xbe458144f388d6) (w 0x264c17b86528bd3 0x90612081648c0b 0x502304c0b70305 0x7406e4141803a))) (q (q (w 0x182e16c87a481bb 0xdd41cc84950fd9 0x7841448a5e892b 0x57c17a82c5056a) (w 0x14dc2a889bb0292 0xfec0bf88450e02 0x20cc0e386df07b6 0x1d8c0028781011e)) (q (w 0x39c2f98a6101c6 0x394223848300a2 0x21440c3829b0fea 0x1e7439280d10f9e) (w 0x14440e343db89f2 0x111c24180510fea 0x1f3c27c879d10a2 0x25b411441c781a2))))) (q (q (q (q (w 0x20ca2a8c2c50a23 0x15341ed8809038e 0x34427c879d10a2 0xa6c08584f2838f) (w 0x120c02887f5099e 0x13e43ce8851088e 0xc021edc1c701a2 0x14c4276889d0342)) (q (w 0x12543f688450f6e 0x11ac1a383db0732 0x13e43ce8483038e 0x1422380d10f02) (w 0x71e0ee822881a3 0xb2c166831b03b1 0x92608a824883bb 0x2872180c25d03b1))) (q (q (w 0xea21edc1d90c92 0x12561a7846b004e 0x1dd2267c34f1615 0x13ce00280d1098a) (w 0x23dc202825d07b5 0x14400283150bce 0x34442884470906 0x1427988b309f3)) (q (w 0x8b419944f386e6 0x92600f82488a9b 0x15a2279c2db09e5 0x64410b460f84c2) (w 0x32c12281cc842f 0x1e4230ac20b137a 0x13cc18984f9098a 0x932189c0d106e6)))) (q (q (q (w 0x1eaa126c1e103ca 0x1dd406882d9098a 0xdce06884c5000a 0x13ce18f89150451) (w 0xc8418f82c503bd 0x16a42cd85b105aa 0x1324262812083bf 0x48619b80d10996)) (q (w 0x120c07280e71045 0x111c0a5885108d6 0x63a2cdc3730626 0x17c444982f9053e) (w 0x29e433b83170b96 0x1441f38337088e 0x3441a6834f13f6 0xdcc42884470906))) (q (q (w 0x6d415c418f8626 0x224c31f82f9053e 0x140c786df0be2 0x14423283370626) (w 0x2b1c1a6834f10a2 0xdcc223848301a2 0x179c19385f0831f 0x2c6c1fe840509ca)) (q (w 0x140c788808be3 0xcdc2f8418f8b36 0x220402884b507ce 0x1eac42884830be3) (w 0x3440028447031e 0xb642cd83730626 0xdcc2a08850831f 0xc4c0c7844708d2))))))) (q (q (q (q (q (q (w 0x150650c8468831f 0xae415b82330369 0x6dc36f829f0c7e 0x111c563834f069a) (w 0x166c2f88465096a 0x2144241876b01a2 0xc4c223877506e6 0xc4c2a08005031e)) (q (w 0x2144223848300a2 0x2654581418f86e6 0x192c2a185950322 0x192412c85df0632) (w 0x77416682cb0c86 0x2c14d84470902 0xe9a0dbc4cb0582 0x133c1e5837387c6))) (q (q (w 0x121c24a810b0bfa 0x111c0398005036e 0xc4c0c782c10016 0x6de06884cb0992) (w 0x774323867f06f9 0xcc20eec4cb0902 0xc54484825b0c12 0x6b417c860484b7)) (q (w 0x1d412d81d8835b 0xfbc31986010c86 0x17cc2f585ef07c6 0x2c23580e7043a) (w 0x48414d89050582 0x121c08584cb0992 0xa6c03981b703ba 0x111c189800501a2)))) (q (q (q (w 0xc6c2b44121831e 0x2c10e8a33134e 0x179a0dbc6cd0582 0x2df20eec8ff0602) (w 0x173c32780b9045e 0x1c40ee831b0632 0x6dc1f183ef075a 0x18cc3008643030a)) (q (w 0x17cc2f585ef0c22 0x1423580e7022e 0x34456384f90536 0x42c223807310d6) (w 0xb04005831310a2 0x17f410b4071831e 0x1c41a7834d099e 0x1cc14d80d1158e))) (q (q (w 0x42c160800b088e 0x1c60c7831310a2 0x17cc327831b1465 0xb7c01882330bfa) (w 0x131409087c28173 0x95c343412181a2 0x1c436f84b7096a 0xb040058447158e)) (q (w 0x1c60c7831301a2 0xae415b83e70171 0xb04005829b08d6 0x8e411780b68173) (w 0x2dc11a82b4816f 0xc64272864f0302 0x28cc1fe840d0636 0x2c14d84b70dbe))))) (q (q (q (q (w 0x2de319886b0582 0x17ac30080750f86 0x2e407381170be6 0x13e4428810b00e2) (w 0x1cc002812110d6 0x344160800b088e 0x6b2038c18f0626 0x2c14d831504b6)) (q (w 0xfac1f087c30582 0x133c1e5807506a6 0x1426284c90996 0x17e408b846701a2) (w 0x17ac30085f30c66 0xb04005807301ce 0x111c038846901ca 0x1f0a05cc313031e))) (q (q (w 0x21ac27c880501ae 0x11a408b86810172 0x1cc14d807108ce 0x344160800b088e) (w 0x1e5a038c18f0626 0x1c4002877b05b6 0xa6c00288be8173 0x151c22385490b2a)) (q (w 0x24ba002c0710172 0x15b428a40718376 0x3460bf89228173 0x140a03cc079137d) (w 0x5e206bc5570a76 0x45436c412184ce 0x63e08a86c8830b 0x6b62f185630a29)))) (q (q (q (w 0x1e20dbc2510451 0x144454079851e 0xd74282421783e6 0xa405c42358ab2) (w 0xa6c56042398452 0x96e2b1851684af 0x13820c2c11b0309 0xc8416a4301872e)) (q (w 0x96e1ba825a8627 0x11aa1bec0051061 0xe5e15c85670062 0x12d40a186250c6d) (w 0x36417c82f7036a 0xae423480030216 0x111c14d8397056e 0x22447586fe8007))) (q (q (w 0x61c1a6800f072f 0x131400284470e46 0x3a1f1cad90212 0x35c2808209068e) (w 0x155c29d884309da 0x4241f1883b0b6e 0x1174250880715b2 0xdf4391847d030e)) (q (w 0x3e00284470f9a 0xadc15c82f90369 0x14007884e836b 0xdf4262884e801f) (w 0x7cc0ee4209800a 0x4340ee43e3842e 0x190c0f9884f10a2 0x39c428810d0bde)))))) (q (q (q (q (q (w 0x213a0eec0e50fe2 0x1f3410b81dd062a 0x77610480051182 0x17bc321831507c5) (w 0x1fc408688c706aa 0xc56c810b000a 0x1fc44278ad9021a 0x85c1be800f0732)) (q (w 0x140f987cd1182 0xcc2001c1dd0412 0xc3c0ca400f84f6 0x77617a8164832b) (w 0x16c415380b90451 0x8262e2831f05aa 0x5a210bc2330cc5 0x224398818501ee))) (q (q (w 0xa9e0a2816082d3 0x762187c19901ad 0x12dc234437d91d2 0x69e0d38aca87c7) (w 0x25da1f5c05d0725 0xcdc267440d885e 0x121e2b58516866f 0x822179c2f30451)) (q (w 0x234577449583d2 0x133e12181c48997 0x3b434583890fe5 0x13e609a80f70272) (w 0xd9407b89810a0d 0x16dc55045058b6e 0x151e03f87f28a83 0x1a0202fc05f0a31)))) (q (q (q (w 0x111c234830114c2 0x1dd429188288acf 0x173e2db89288b37 0x67c39485230ea2) (w 0x7322f8c51f0332 0x1d3c41e41cd8aae 0x1e4c29187648c03 0x51c2ea89368c0b)) (q (w 0xb540f482f28c13 0x10e44bd42f38b8a 0x5240a280970fb6 0x20ea308c15f02ca) (w 0x7436746178b6e 0x231a312c021002e 0x1427ac89d09ea 0xc0403a80b68c4f))) (q (q (w 0x17cc34084c50c06 0x39408b87c30bde 0x1d6223807301ce 0x23ea05bc383090d) (w 0x15bc28a430186ba 0x17544db82290052 0x121e39a85a10ba6 0x148429180750c4d)) (q (w 0x1f243dc8881000a 0x1f3400285230f0a 0x54c2a740758f9e 0x238442884b700a2) (w 0xd1c1858467135e 0x13b438685011652 0x111c0f985270f8e 0x1428f87c90f72))))) (q (q (q (q (w 0x1f142ab85b70f9a 0x1f3c3e184c500ea 0x161c1d783d682a7 0xb14182856d0516) (w 0xd7424385dd0e1a 0x1cd427680710a02 0x16dc3e680050a3e 0x1ef43b487c50aae)) (q (w 0xc1603a81530f8e 0x15b42b7c28b0b0d 0x6fc1b783f10762 0x13b403880d70a02) (w 0xc141cc87c70e1a 0x11742ab81530ed2 0x1f34002851f0e6a 0x1d603a87c50b6e))) (q (q (w 0x23842d085c912d5 0x2244071818715e2 0x131422388c70e1a 0x14041a387cf0f86) (w 0x1f143e384ed0aae 0x1f34002851f0a46 0x1d20a9c0750b76 0x26ea03ac15310ca)) (q (w 0x14cc40341538ad6 0xc2c08e8494860b 0x12563af8723058a 0x1ed2301c28d12b1) (w 0xbca24ac49511e2 0x7a416882290baa 0x1d7c08e831f0412 0x2743ed42d18e46)))) (q (q (q (w 0xbce0af81650292 0x10dc2b582410b0d 0x1c8c2ae818705e6 0xb4427c8305100e) (w 0xc14391880708ba 0xb4604385468483 0x1252120c24105b9 0x20ec0d4824105ea)) (q (w 0x2a3a120c3050f36 0x7ec11443058ad6 0x906120884283f7 0x8fe594823f0a05) (w 0x140224ac5d30bb9 0x17742d484f99262 0x151e29c85570b6e 0x22542c381491475))) (q (q (w 0x9b6132826b04da 0x16c418f811d05aa 0xc2c1628b290b46 0x155c2db84470a8e) (w 0x151e39185390ebe 0xcfc169807f00c9 0x107c20e814502f2 0xbcc54a88530832)) (q (w 0x2ca428085030a0a 0x61c08e85390ebe 0x16dc2ab84951476 0xbce2d485dc85a7) (w 0x38c2ab85b705a6 0x77a169c5470e46 0x2ca418f85a304da 0x61c169830b058a)))))))) (q (q (q (q (q (q (q (w 0x16dc2a380e3023a 0x1c8c29c875f0aae 0xb4e0e7825a84db 0x904403826d05b9) (w 0x73c28b42418efe 0x141618f817884db 0x111c57c80a10e65 0x1fc4423834d0a4a)) (q (w 0x158c2a745479062 0xdbc1f886298b0e 0x140c11f830b0082 0x14b42768b290a02) (w 0x155c2db839908ba 0x213c3918843098a 0x1dfc2a3883b1062 0x29f2120c2410f36))) (q (q (w 0xd1c4cd45478a5a 0x10e621c80c28c6b 0x7ea31cc42909c9 0x7ee2ee8561063e) (w 0x2292320c1a70569 0x7a41894643853a 0x15061b785408627 0xd7421f809707f1)) (q (w 0x171418946598abe 0x198603582008627 0x1baa331c0770fe5 0x170c4ff466d81f6) (w 0x19c624d89528cdf 0x8d20c2c11d0309 0x14cc05b42358a72 0x19ce24e8874816f)))) (q (q (q (w 0xc3a06bc5b701ad 0x1714512430f833e 0xc1629983048ceb 0x291a183c33b060d) (w 0xa4c062433b8b86 0x19de18c8a14818b 0x2682243c5a9090d 0xce4519469186f6)) (q (w 0x9360f1824c8d2b 0x18420b4c18902d1 0x16dc0fd46118312 0x1a664fb891a83f7) (w 0xc3a0efc5a303bd 0x62403c430f8b6e 0x926076824880f3 0x1a42062c43b0189))) (q (q (w 0x27dc34a43398672 0x5a608e81688b47 0x77a0fdc2c503f5 0x1dc36741df833e) (w 0x16b416a46918102 0xb6412046958b42 0x1ed427a879a8d3f 0x13d612080030d3e)) (q (w 0x6842ab82f301ad 0xa6c15b82b905ea 0x1e6c27a883b0b6e 0x35e34f87b50482) (w 0x8361a3820d0bb9 0x35a179c53910f1 0xef227ac7b505ae 0x25e4279469f80fe))))) (q (q (q (q (w 0x9406a46a1863e 0x18443ed809f07f6 0x17742bf855d0ab6 0x26340a482bf0b5a) (w 0x1fc4423816502be 0x217c04fc3090b76 0x43439180f9030e 0x213c06b8ad90216)) (q (w 0xb6c41884f509de 0x13b427c40d581ae 0x14e442184f5888e 0x35441d85570b76) (w 0x14b427a40d581ae 0x210c5ad883b0aae 0x201c06b85bb088e 0x5240ba40d581aa))) (q (q (w 0x13d611083b081af 0x2a3404f835508cd 0xab40718447030e 0x43406a80cf0482) (w 0x1c8c41d84c510a2 0x27e12082d70f6a 0x16c44b8857b0bb9 0xafc3f985a70b5a)) (q (w 0x5940af898d028a 0xc240c38025027e 0x12844218723151a 0x38c22e847d013e) (w 0x4242dd82ad01aa 0x1ed42628851021a 0x20c4427824105ae 0xc142d08af0813f)))) (q (q (q (w 0x13b418085010fb6 0x125429c80d501c6 0xc240c388430aae 0xfdc0b244f98b76) (w 0x14b4276850106de 0x11742ab84f91086 0x61c18485bb01c6 0xab454680250e46)) (q (w 0x1ed442880d5021a 0x90404f82d7098a 0x4fa04fc831109e 0x2a421c42418102) (w 0x48609082ee8873 0x88a265c4430995 0x2362218189011a 0x213c2f7810d15b1))) (q (q (w 0x1fc40f9852b0d66 0x230407380e50006 0x1e6c41880d5013e 0x27c0f9886e8007) (w 0xe5c09f40038006 0x213c2628ad90212 0x27c03a80e3030e 0xc1cc84a11062)) (q (w 0x354391845d08fa 0x27e54189048007 0x1de206ac7a30edd 0x83446342238d1a) (w 0x83600180050a3e 0x1e8c06a85210eed 0x13e61938924872f 0x13942f085e71432)))))) (q (q (q (q (q (w 0x238402883fd080a 0x14ae22384c5090a 0x159c25b84b51081 0x159e223848500a2) (w 0x15fe29085270eed 0x1314470852b0acd 0x20dc2cd8567888e 0x14302857f0296)) (q (w 0x1dd22d3c00300ea 0x169c291877b0ace 0xb0416b86050c02 0x142bf814b00ea) (w 0xb4c2f3457f8006 0xb4e26288e111ee 0x111c3d683150b36 0x1d400282230a3e))) (q (q (w 0xb4c3ba45a78006 0x169c29188b3062a 0x15fc16e82ad0c02 0x1428f84470446) (w 0x26ea2bfc00300ea 0x20241828301092a 0x2ca412187810a4e 0x13b400180050a3e)) (q (w 0x169e2db85570a8e 0x23842a784050d31 0x172403a8447098a 0xb0c0b246018bba) (w 0x231c07186010e32 0x8ac12182450b4e 0x151c16b85c51652 0x16dc2768501068e)))) (q (q (q (w 0x1428f857f0aae 0xfc41b745a78006 0x81c2c383af875e 0x15b405c851303d6) (w 0x2a042d085d50452 0x169c16e81c1057a 0x13b42a385010082 0x142f8851f08ba)) (q (w 0x15fc2ab85b70006 0x20fc2b3882a840f 0x1c0c1cc814b0f2a 0x21140018075000a) (w 0x169e10382c105ae 0x223c18485c91501 0x1d426287af0e3a 0x169c16e88451056))) (q (q (w 0x159a103c57f040e 0xb4a2bfc4c513ee 0x90c59445a7862a 0x15fa300c4ed0a8e) (w 0x1428f84470b4e 0xe241a0457f8296 0x1a9e16c82068c23 0x1c0414a84430c29)) (q (w 0x2a0c129833102fe 0x23c0ca88ff039e 0x39c2f485f9030e 0x1cc14d872501ca) (w 0x1fbc3ce87b70c4e 0x147c223883d1096 0x20cc00581f3000a 0x1a9c103800300ea))))) (q (q (q (q (w 0x4241ba89388c2b 0x147c0f182090fc6 0xa5404646a7800a 0x94c198817f0df2) (w 0x17e40ca88ff1506 0x1c7407280e70bd2 0x189c039829b01c6 0x20fc3d788011056)) (q (w 0x117423e85210eaa 0x81c0f9851f088e 0x1d400287950296 0xc342f3408d8006) (w 0x145c2d8856305aa 0x12141ba81090a32 0x65626285c511c2 0xd4c233854309f9))) (q (q (w 0x178c15983cb0b12 0x2aa44d385e715b6 0x2984541890904ba 0x189c039828701ce) (w 0x20b43d58315120a 0x148400584470afe 0x169c3c84353800a 0x169c3d644fd8f06)) (q (w 0x111c27e83531052 0x7cc16c80050a3e 0xc03a8615040e 0x20ac160856686a7) (w 0x52c290808d107e 0x185400283530f2a 0xd4c41a800300ea 0x64458989c8811b)))) (q (q (q (w 0xa6c08b8467056a 0x1fd446386a70f6e 0x294c2424117888e 0x64626285a711c2) (w 0xec40398251013d 0x39c0c887190f56 0x231c0a586a701ca 0x7cc03a8447022e)) (q (w 0x151c0d0807109de 0x16dc2ab8501068e 0x147c10384ed061e 0x13f2039c003000a) (w 0x111c039879d0d4e 0x13b4038830f00ea 0x1428f808d040e 0x27e42280738006))) (q (q (w 0x11a4235839d0165 0x27dc24280511432 0x111c26288e10a56 0xc03a84ef000a) (w 0xaec0d082ae8007 0x83423582f5068e 0x155c2db8207088e 0x179c12e8a828167)) (q (w 0x239c0288315120a 0x111c26288e10006 0x1d40a5820703e6 0x2cc07280e71056) (w 0x1e5404f8073011a 0xe10382db00e6 0x1ce41a85211001 0x251a03acb610d31))))))) (q (q (q (q (q (q (w 0x7b436380f308aa 0x2364c785c505aa 0x1f2c15d81b10f75 0x2aec2538482813f) (w 0x76a059c67f0d0a 0x115445841178092 0xf4239420781e6 0x8361088a42807b)) (q (w 0x5e2157c2771445 0x14bc46e43538152 0x1044064439d89da 0x7ea223c0a902f2) (w 0x7a413944a784a2 0x51c04c81b683d3 0x17e40af81650542 0x14520dbc0250206))) (q (q (w 0x16a42e486951242 0x1714104855d0bba 0x13b40df893e8413 0x145c42b85ec837f) (w 0x21542f0830d0ac6 0x171426281950b16 0xc5c193809e832b 0x13f614f80d8813f)) (q (w 0x78e0f185350329 0x250214ec29d056d 0x153415d40f381e6 0x2154169452b85f2) (w 0x14c24442d3898a 0x24122a1c10d059a 0x17ca2a6c25714ce 0x17240d6456780da)))) (q (q (q (w 0xe4a0d6c5a10b52 0x146428a8419003a 0x174c23c802906ce 0x16e42d085ab0baa) (w 0x80a014c53109da 0x8419f43938506 0xdb41b383dd003a 0x841a184788833)) (q (w 0xf7400e80170656 0x1f9c2028a108657 0xc4a2bfc4891382 0x98442a43138b66) (w 0x16c62bf89c1090a 0x17b62e9845311f1 0x2363838a8b0119 0xccc19783111441))) (q (q (w 0xec01b80c28bf3 0x68c327461586e2 0x19142a64627856a 0x25fc2d8454d8c9e) (w 0x13260a584c9089a 0x52c2f5861301d5 0x3ac01682b481d7 0x1a9e2278b308cff)) (q (w 0x1212354c1890915 0x1ab6075895f089e 0x179c0e7825b11c1 0xc5426288d710aa) (w 0xc6c0e888fe84b7 0x30e05180c28d5f 0x179449985c90409 0xfc4209801c840b))))) (q (q (q (q (w 0x1ac607d87188827 0x1a9c17182590ca9 0x113c085875d050e 0x8cc14d86ab034e) (w 0x26e2085c89d11a6 0xa6c0858259821a 0xb8e22a84788217 0x26423c83130451)) (q (w 0xfdc23c43138076 0x2a941c785ab15c2 0x77c2bd85750a3a 0xc4c38881ed0412) (w 0x5940af81470292 0xbd438c80fb1296 0x77e2e2874d0b72 0x1324563821115d5))) (q (q (w 0x164c14f802f0696 0x6a45aa87890576 0x1c62104c5270296 0x2ca4122860102ca) (w 0x13b42ab85470a5a 0x77c09c82091052 0x21c4160882d0b72 0x47416c87750006)) (q (w 0x1e244a682ba8413 0x1dd4414859b0352 0xaec2d589c28627 0x151c30081a10bba) (w 0x77c18985570a5a 0x47416c82090b72 0x9140e641df8586 0x1f40d6820b154a)))) (q (q (q (w 0x1c4416e85350862 0x3cc0b281b7028e 0x52c17a871902be 0xa1c358874d105a) (w 0x73c12b810d062a 0x20c40ef87ab120a 0xa6c33f88d2836f 0x73416181b6839b)) (q (w 0xc5412b8287021a 0x20c40ef87ab0006 0x6de3c888330f86 0x20320efc5b70a8d) (w 0x11d20dbc003036e 0xa7c1ab420981de 0x114c23842878576 0x14b430043138b72))) (q (q (w 0x10bc40043578aae 0x163c4b4438f8df2 0x23640bc4431888a 0x111e053844702e2) (w 0x13260d485250405 0x57228ec4370779 0x22222bac479138a 0xf741a1459b893e)) (q (w 0x3ac3be86068c03 0x131435782df0d4e 0x1a6233fc29b04b2 0x1dc39c46ab8b96) (w 0x192c0368b608d5f 0x9742b486c30bde 0x21542f388f7158e 0x239c18a86a7021a)))))) (q (q (q (q (q (w 0x1bc1c946b193f6 0x4fc22a8a708727 0x1ace24f8b0f08ea 0x11cc08d8115067d) (w 0x1b16587849f0d66 0x127c34f46eb830e 0x97420288148d3f 0x179c49982c911c2)) (q (w 0x2b4c18a810d10aa 0x3ec36246fd898a 0x181e30386ac8e0b 0x1c6a387c8af0e11) (w 0x1d442dc817d0e0a 0x61c07d86b28e4f 0x1cce1ab87788e5f 0x96435383190c81))) (q (q (w 0x27e40d346418536 0x1a9c32082b504b2 0x5e20d3c9f70536 0x61620a8411030a) (w 0xb5212cc28d0451 0xc3418a87ab01a6 0x105608b81fc81a7 0xa7c42d802f0419)) (q (w 0x6a45aa82bb0b26 0x1e12106c1a70f12 0x111453b429f9122 0xd8424f84708577) (w 0xb7c33f810a8c83 0x1a12085c4c5034e 0x293c5b980090d56 0xccc13e832f09ca)))) (q (q (q (w 0x22ac2f441a7898a 0x19fe1cd8699035e 0x424219872f0ede 0x172c4708485111e) (w 0x13940048a89089a 0x16e40018a4f09c6 0x1c1c3bd87290ed6 0x1aae23e89450f02)) (q (w 0x252c223808114dd 0xcb43b3830d023a 0x322397c7811552 0x25c03b801d0876) (w 0x59407981490d8e 0x1d3e07d815f1132 0x33c0d8805101d5 0x215410282b511c2))) (q (q (w 0x1d941948933119e 0xbd42ed83090e5e 0x1aa4053828d0e9e 0xc0be817f0dc6) (w 0x25143c087290b72 0x81638380fb08fa 0x1d9c55c85b30119 0x23242d3849f061a)) (q (w 0x88c29080d5089a 0x1aac0048a890a3e 0x81452784e309ca 0x1dec3b5800301f6) (w 0x1e0438387690eee 0x592046c47d128a 0x1e1406ac9c714b2 0x1ba43c4818d053e))))) (q (q (q (q (w 0x16e41cc842f0736 0x81638680fb0f8a 0x8143de81870d65 0x1c3407d87350b72) (w 0x6bc085854a840b 0x197c325864905f6 0xe8c2b486c30d9a 0x121447080510a46)) (q (w 0x2a92111c4c505be 0x1b4c2d5869f0af6 0x21ec58782071572 0x81417a82230f7a) (w 0x121413083750212 0x113446489a711c2 0x139421180091512 0x1ee40018a4f09c6))) (q (q (w 0x148c3e784c50f92 0x81638687c5011a 0xafc36285b3138d 0x1e14111c165131a) (w 0x3ec39a85b9053e 0x2a1c25d429f8e1a 0xc7433486cc85f7 0x23244d382610ad2)) (q (w 0x152e4f782fa863b 0x138421583a30b2d 0x1ef4563831d0a96 0x238424281090d66) (w 0x834218821105be 0x5f414f81a90216 0xc38680fb040a 0x1f2439a87b90b72)))) (q (q (q (w 0x23429187cf098a 0xaec359410b8f8a 0x1e22102c49f08ea 0x8360d48b55050e) (w 0x1b52004c00909c9 0x185403b847908aa 0x29c04b80930192 0x3ec245828d14ae)) (q (w 0x16e439287630e02 0x80c0248606850f 0xa7e0d487b31206 0x252c22380930d5d) (w 0x474190828d14ae 0x1b9439687830916 0xc2406a42bb8e12 0xa7c44b82bb115e))) (q (q (w 0xa1c4fd86b11442 0x5fc211868f0732 0x138c27086b702fa 0x11f417d864d0d0a) (w 0x148c08585b90006 0xcaa16fc14b011a 0x1c0414384410876 0x5f40bf86c5063b)) (q (w 0x3ec3b185b909ca 0x634143432b8e4a 0x1c941cc842f0e02 0x128c19584318846) (w 0x15ec14b833288ab 0x16ac380869f0506 0x2ae40be818d0686 0x127c1028b0f040e))))))))) (q (q (q (q (q (q (q (q (w 0xcac21184551012 0x16e4392876301f6 0x113424183750946 0x7f43248116840f) (w 0x15a40d28b610d9a 0xc5c194888f0d32 0x1d61d18074822f 0xc5c0d380b30541)) (q (w 0x1e2a22ac4e509c6 0x152e384872d0dd6 0x61c06ac20501a9 0x1c3c18482d70e62) (w 0x1d422a88970a96 0x269c447811709ca 0x14410385cb1192 0xb7c2268483090a))) (q (q (w 0x148c08585b90006 0x212a03ac14b011a 0xc243ce411793ee 0xcac1f684950e7a) (w 0x10ac1a5857d09c2 0x3ec3628809050e 0x5f42dc87250ec6 0x1a62103ca4f02fe)) (q (w 0x11560d282df8b12 0xfb44f783e709ee 0x13dc22a84fe8b2f 0x165c27083e507c2) (w 0x148c0858075040e 0x15d203ac117011a 0xf4422981490d8a 0x16e4272832b02fa)))) (q (q (q (w 0x81e39280fb0ec6 0x2024380818d0409 0x3ec10384250852 0x8162dc87250ec6) (w 0x1ac43a1829f112d 0xf040a5852306ee 0xb5c39880d48657 0x225c387854b0612)) (q (w 0x288419586fd053e 0x12ec34d869d0d7a 0x148c2dc800309c2 0xf1c1e08117011a) (w 0x814004817d13f6 0x238206ac10b00ea 0x3541fe8401110a 0x1d60858075040a))) (q (q (w 0x1c9407d85b90639 0x2d9417d892281ab 0x202406a817f00de 0x61c07d85ed0d8a) (w 0xc392884b0ec6 0x131425e814b0b72 0x42c03a84bf0986 0x2aba03ac08d0a46)) (q (w 0xbe434c4205851a 0x1eb416b8793034e 0x138c17d84a9111e 0x42c04680030012) (w 0x20f426287e1106e 0x7a43d641a780ea 0x223c41a830d0ac6 0xbec25488c9134e))))) (q (q (q (q (w 0x13143f0883709c2 0xdc417186c883d3 0x21b4064809700ee 0x29c14680fb14ae) (w 0x1d0c1bb81e8853f 0xa34053829f0846 0x1c9c37b87ff0916 0xc0d3817d02fe)) (q (w 0x13143a8810b0b72 0x1d438d80fb107a 0x1e8c39381a683d3 0x23603a808d03d2) (w 0xdc20d3c4c50011 0x52423c815d0126 0xa7c21d874708a6 0x1c9c37b80fb0916))) (q (q (w 0x1d442dc817d02fe 0x2341ef871b149e 0x1d4085883d098a 0xd5c11f862880eb) (w 0x2362ab852d09da 0x42e3de887b0e6d 0x161c54a828d0761 0x1ba43e3852d0a8e)) (q (w 0x269c2b1810b085e 0xc3868a8901f6 0x1ee403a85570b72 0x138c00487c90e6a) (w 0x1f3c26284e50846 0x7a630785e08217 0x11ca11fc58b10aa 0x102c527429f81f6)))) (q (q (q (w 0x2b243e3410b8216 0x149c2dc85570f7a 0x1a14365823e85c7 0x1b423f857e863b) (w 0x178413083ad0e86 0x11e41a388550b16 0x18bc0c0432b888a 0x1034195842b0c9a)) (q (w 0x113423c834715f2 0x18ca1e8c14b088a 0x52c35381810be6 0x2342bb85128303) (w 0x1f3c3cf882f0b8a 0x7fa1f2c4ed0a5a 0xb4c163818100da 0x6841a3840d07ca))) (q (q (w 0x14b427685470a02 0x12141ba837b0f8e 0x1c3407d83d10906 0x1d42dc87cf0aae) (w 0x102c3e487690216 0x1cdc07d870c8217 0x1d400187bd10f6 0x127c14f410b8216)) (q (w 0x606404872506c2 0x42c28f82e30ed1 0x6842a3410b80ea 0x1e8429c8ad0853f) (w 0xb1e1b08b0f0c82 0x1de444788b50119 0x14b410242e38f02 0x1c0442280fb0d52)))))) (q (q (q (q (q (w 0x8162ab87250ec6 0x1a6413e87210665 0x120c1d182e3040a 0x1094544844d0952) (w 0x1d42dc8003085e 0x138c08b8a4f0296 0xb8e27284230216 0x1e9416b808d1001)) (q (w 0x108c17181810dfa 0x42c03a85b909ca 0x32403b86d4811b 0x1aa414680a7018e) (w 0x1d8c211842f0e02 0x10ec10240c7830e 0x2d944dd806f0e02 0x31c27382fb07be))) (q (q (w 0x61c2f680fb0492 0x251440487251096 0x12f426284c3097e 0x1d4001847d011a) (w 0x1d42dc82c70296 0x1d3c1848732811b 0x16e40be8075051a 0x1ca407d86a9014e)) (q (w 0x2340bf86e30e0e 0x1ac2f542e38216 0x120c1d5802b089e 0x12ec1bb8af90d2e) (w 0x7b4011402b85f6 0x1c2c1b680cd032a 0x11fc2d385010322 0x1c742d8852d09da)))) (q (q (q (w 0x1eda0c8c14b0e4a 0x145c00681cf059a 0x21142bb85810d52 0x11fc10287630e02) (w 0xdd42dc85930656 0x9a428b400d81f6 0x15dc2c086a9088e 0x1d8c38088450b0a)) (q (w 0x111a0cac0fb040a 0x7ec18f832b851a 0xd5c16e87550df2 0x16e4552830b0612) (w 0xafc15d437b8aae 0x8f40c289fd0342 0xc3419483270d5a 0x223c34c841906da))) (q (q (w 0x174c2ec84790bca 0xdec2d585ad0b92 0x342428109032a 0x19c036819101f6) (w 0x2841d383ad06ea 0xf041f683ef07ce 0xc23e84e10056 0x52c0bf817d0b72)) (q (w 0x155c171810b011a 0x80a006c11700ea 0xae1d1871d053e 0x2884015823f0905) (w 0x1b2c08b872513f6 0x15a45a983388057 0x1d541c786a904a2 0x80410181a10a8e))))) (q (q (q (q (w 0xe8c10289fb1442 0x108c08b85570b72 0x3ec365842b084a 0x2842b383a880db) (w 0x11142278479068e 0xac07d806d0906 0x109421586850d0e 0x52c0bf85b9001a)) (q (w 0x155c171810b011a 0x26ea006c11700ea 0x81438084410876 0x1ebc16b87948057) (w 0x76c0fe81a10a8e 0x15a44fe86cd0c92 0x1a6418b83290c0e 0xc2f285e1111e))) (q (q (w 0x1441e385570b72 0x172c2268483090a 0x1d400684a30056 0xb8c085808d02fe) (w 0xc7c3488446801b 0x86c146811d1296 0x1bf407d86a90f4a 0x202438987410dde)) (q (w 0x5fc0be847d001a 0x72006c10b011a 0x1b742cd807f018a 0x3ec2d78345038a) (w 0xc4c28080ff01fa 0xcf429c827f0e6e 0x155c0068361093e 0x2340bf80750b72)))) (q (q (q (w 0xd84586400d8216 0x1c942f6802a80db 0x1d426284bd0143 0x234006810b02fe) (w 0x23646a878a801b 0x1c4c03a85b9058d 0x31600687070a4e 0x293c54483a11679)) (q (w 0xc0d384e309ca 0x1e043bd814b030b 0x2ca4184874e8323 0x1aa410d80a7051a) (w 0xba40c8817f0dc6 0x13b42f8810b0ede 0x31407d806d0e06 0x3428f85b90aae))) (q (q (w 0x172434c419180ea 0xd5c5948aa50456 0x69c37e87a505ae 0x155c28f810b0b72) (w 0x3ec036870309da 0x340c885270302 0x18920cac075018a 0x161c184843b092a)) (q (w 0x86c146856d1652 0x6540bf86ef0d52 0x14041b381910a4e 0x3ec036870309da) (w 0x1d42dc8557018a 0x342f8851f0216 0x13b455a880880db 0x155c4a288450a4e))))))) (q (q (q (q (q (q (w 0x1b4262851f0b72 0x3623e8075001a 0x1b63d681e31069 0x17aa03ac43109c9) (w 0x13ec35b879d0362 0x11142c788a710d2 0xdd42448483021a 0x14fc1df83bd068e)) (q (w 0x1d4404849f011e 0x13945278423107a 0x1d6353814b001a 0x5fc1038423050d) (w 0x1d41cc817d0f9e 0x3ec265848a818b 0x20240bf87250e02 0x42e0be87cf0ec6))) (q (q (w 0x1d60068075018a 0x1ba407d8af30915 0x172c44787350e1a 0x52c00182e705f6) (w 0x6460f988a0818b 0x656006842f0189 0x293c271800913ee 0x229a0d8c4e50846)) (q (w 0xdd4241844d13b6 0x14fc1df83bd068e 0x1f143de887b011e 0x293c21181b10dfa) (w 0x34001800909ca 0x6c603a89f70296 0xbe42f3825d0a99 0x27ec0e68905062a)))) (q (q (q (w 0x26436941cd93ee 0xb142a8816501e6 0x76e39a81e503c2 0x108c2bb8b230e85) (w 0x15b4162854e83c7 0xc72102c5630ae6 0x120c2158425089a 0x81428b83750e86)) (q (w 0x14d438680fb03b6 0x150c0e687350f8e 0x7cc2dc80030536 0x27dc353814b001a) (w 0x81e0d8817d00ea 0xf6a0c8c1910019 0x2154086825d158e 0xc5447388f70bce))) (q (q (w 0x340f982070322 0x16e4382419180ea 0x1cd43de870d040f 0x5f40c886fd047b) (w 0x3203ac0750362 0x6c603a81918972 0x120a13fc1f31165 0x11342e5806d0cfe)) (q (w 0x13942718a4f1512 0x257a143c9f70012 0x1f2c0d7859113da 0x120c34c80510bd2) (w 0xa7e22685cb090a 0x1f2c2f289d9124d 0xe6c08780cf013e 0x8fc242848300a2))))) (q (q (q (q (w 0x194430f84e10d86 0x52c14f868305f6 0x11c521409f93ee 0x12241d58351089e) (w 0x10941bb8af9158e 0x52c143806d013e 0x13dc0d782de808f 0xfb41f3806d13de)) (q (w 0x11c1e0842b09c2 0xc0d8827f10fe 0xf0a023c075001a 0x192c34982a114ca) (w 0x1b630d861f0bf6 0x43c067852b0d31 0x120c18b805100da 0x11342e588c9090a))) (q (q (w 0x52c43f89fb05f6 0x138c272800913ee 0x7cc00188b3149e 0x6c40238075001a) (w 0x1c2c10387a480db 0x27e0be82d90e62 0x3403a804700da 0x314251802a808f)) (q (w 0x3400181171512 0x108c0238a4f0296 0x138c272842f084a 0x78c2b785508057) (w 0x13b40ed8071040a 0x1c3407d87cf0f8e 0x155c29d817d0b72 0x11c015800d061e)))) (q (q (q (w 0x150c35381cc80db 0x2112062c29b00eb 0x1d0c1ba857707ae 0x86c1108aef0846) (w 0x1c0407d80890d52 0xc3c29d85b90e4a 0x3141698794821f 0x1b40bf810f062a)) (q (w 0x7cc001853b05b6 0xac0be8047001a 0xbe448585868057 0x12e44d386990ac6) (w 0x45c17d84a910fe 0x293c211842504fe 0x52c00184e509c6 0x21fa036c5570a76))) (q (q (w 0x2bba062c00d0056 0x22435481e103c6 0x3ec2dc86e70f5e 0xc3c29d88b705b2) (w 0x1b40be80c502fe 0xae0158047001a 0x145c1448271088d 0x93404486a902d2)) (q (w 0x1cc43d786e70a62 0xd844d6406d81f6 0x31629d87bd10f6 0x127c047853d077d) (w 0x1bf4404410f86c2 0x340878003018a 0x602062c4e50846 0x3140be823d0dfa)))))) (q (q (q (q (q (w 0x182a062c0470056 0x342728423021e 0x27c062802b008e 0xae006802b018a) (w 0x9b416640478816 0xdd4240853502a6 0xf7c1a583a7108a 0x12fc26184e705f6)) (q (w 0x17b406384c51096 0x1c9407d81870492 0x12f40068003107a 0x52c015829b098a) (w 0x1314285800c813f 0x145a04fc09f0056 0xb3442281cf02a6 0xf9c1d383750902))) (q (q (w 0x130c27382fb07be 0x316262884b097e 0x17b40628249018d 0x14ec39280fb030e) (w 0x12f40a5800d0006 0xa6c04f802b098a 0xac262800d0a16 0x1c2c07d848a813f)) (q (w 0x31639886e70316 0x27c01584c50321 0x1c942f680d4813f 0xe6425e804702fe) (w 0xac262809f02fa 0x11c0bf80a0818f 0x131404f84bd018e 0x61c10340478056)))) (q (q (q (w 0x1d8c050c725013f 0x11c01584c51012 0xd8430883ba8057 0x6fc24f808f067a) (w 0x243e48194808f 0x13942118a4f09c6 0x8fc48340c7898a 0x2cc04786cb077a)) (q (w 0x108c063887b0f7a 0x150c27284e3149e 0xa6c3e784c50012 0xc3e487850f3e) (w 0x2c015851f001a 0xfcc1f885008013 0xe740cc80468167 0x1cc1cc86fc808f))) (q (q (w 0x1fba039c7af108a 0xa6c12d87630142 0x822050c02b0a3e 0xe0c06e86d908a6) (w 0xef4587835b0712 0x23c2728423077e 0x1edc3fb84c5093e 0x342dc80730142)) (q (w 0x1ce004802b0a3e 0xc5427283a11151 0x1ebc42284c50dfa 0xbd40148aa48143) (w 0xa6c44e82b501c6 0x147c276807108fa 0x612014c00d0056 0x1ec43db87a5098a))))) (q (q (q (q (w 0x11c2a381a10052 0x16e403985570142 0x2c015851f001a 0xc5416940738012) (w 0x1e0c3ce87950143 0x24015851f00e6 0x2416d800c8013 0x1f1429087bc8013)) (q (w 0x8f2063c02b00e7 0x240be80c70732 0xa6c14b82b4818f 0x6841b38785090e) (w 0x13b42a380710a02 0x147c2dc80c70aae 0x1f1c006802b05b6 0x131403a40c78f3e))) (q (q (w 0xc3ca829b108a 0xb6c063800d03e6 0x1fba03ac00d0f5e 0x147c4ab829b04b6) (w 0x1bf408540d58056 0x35600680d50732 0x68401480a10f39 0x3542ab80470a8e)) (q (w 0xac28f800d0b72 0xc341ba8b488053 0x12e4223806d098a 0x22414a80c50fee) (w 0x1c2c373809f02d2 0x3423e80290e62 0x31c0bf817d0056 0x1c6a004c0750012)))) (q (q (q (w 0xb6c00440298a42 0xb640064009801a 0x3f456840098012 0x10dc21e8016801b) (w 0x11e004882a8057 0x26ca036c0090f85 0x6dc0234075967e 0xc2411140a18012)) (q (w 0x1d342dc87190586 0xb6c00480a101fe 0xc5c19640c58142 0x1d442908740818f) (w 0x3ae06780ea81ab 0x6b407981eb0e21 0x2a9416185510386 0x155c18a81c10a06))) (q (q (w 0x13b42dc88330a5a 0x11c062888d0e9a 0x1b400487190612 0x2605080ff0142) (w 0x11e0e1836d0a11 0x1b614285f70cad 0x3ec050c1f50d51 0x1b72062c75f0e46)) (q (w 0xc642f2410b82fe 0x4943ab410f8b9a 0x26407b816482a7 0x16c16284f30d4a) (w 0x61c092875904d6 0x6060bf895482d3 0x2840b286fb05ea 0x1a941ca80170136)))))))) (q (q (q (q (q (w 0x127409c805d0836 0x2b542d98491092e 0x5d40bc814502d2 0x20b438f89a3030e) (w 0x27dc2f184bd061a 0x15243ac88bf0f92 0x1ec409285c70a8a 0x5a62b5898880bb)) (q (w 0x616410805d1095 0xf3421e85711529 0x7445b441918436 0x11cc0068470832b) (w 0x144c03181ee801b 0x243e041b18a2a 0x9c419141b78f7e 0x6740cf85b4839b))) (q (q (w 0x18e03182d483b7 0x78e3c680030f1d 0x7ae00480030da1 0x5400d81ef8e92) (w 0xc1d941f5803e 0x741ca4205944e 0x16844cf4207881e 0x110c14980ca8413)) (q (w 0x1b94045878a8437 0x11f446881688447 0x1064238423d8b86 0x17245348490849b) (w 0x11d212dc5a10b56 0x1a3a135c59f0b66 0x178c36a426d84f6 0xc3d3427f8ac6)))) (q (q (q (w 0x143e042858f52 0xc004880c850f 0x66c0cf8518852f 0xa7e3a485c3070a) (w 0x78e3c7800903c5 0x12f454286710da1 0x1d8c13f85e70b12 0xc341a285150ac6)) (q (w 0x6740cd85c513e2 0x67c0cd89728577 0x77e2ab81de858f 0x33c0ca858916b1) (w 0x22742f4827f142a 0xa6c18a890504ae 0x7c0d482bb0db2 0x1d6439d801b002a))) (q (q (w 0x67c2e185150ac6 0x7dc48b41958336 0x114446b8745150a 0x9fc0ed858d0b12) (w 0x5400f8315035a 0x14641ba85150036 0x7de0cf819b0b86 0x16ec0fb82d70db1)) (q (w 0x1b1c2f881950e5a 0x1b5c0ef86c90ec6 0x5400f819903d6 0x16e40ed41958036) (w 0x136410e41db88a2 0x23d40f88a0f0162 0x162c0ed8745069a 0x6b413f84ad0b12))))) (q (q (q (q (w 0xb6436c83150bce 0x77c364819501aa 0x1d6439d81990ec6 0x158c28c83750d9e) (w 0x7ac36b85c30a2a 0x67c00d801f002a 0x543aa86d30336 0xdca058c01f0036)) (q (w 0x2af401140d587ce 0x7c00a86d1032b 0xc5436a41f78036 0x67418689f10db2) (w 0x1d542e186d30336 0x7c00d801503ea 0x7c00d86d484ff 0x8bc51642bb802a))) (q (q (w 0x13641978331055e 0x1b1c45388f509be 0x146c34285350d7e 0x1b241a683a7084a) (w 0x5400f88c90a5a 0x147c3ac873b0036 0xaec1ba874d059b 0x1d5416381f70da6)) (q (w 0x5436780b103ea 0x7d613f801f0036 0xc3418a89f10db1 0x9fe18a89e883ef) (w 0xf7433c83df0ca1 0x1d4c028841f06fe 0x87c36c832310b2 0x7c3ac873b044a)))) (q (q (q (w 0xf8a028c01b002a 0x19e4340865114c2 0x87e3ac873b06fe 0x14c48989750ea1) (w 0x1b1c39c821f0096 0x115c02882d905ae 0x1d1443082cd092e 0x23240ed858b098e)) (q (w 0x66c30c85e30bce 0x14343b1874d08fa 0x2c428786cf0eaa 0x7c36981f50ac6) (w 0x7da028c01b002a 0x6c00a819d003e 0x12f4028419b8336 0x158c3b1819b0bce))) (q (w 0x2c43aa850d0da6 0x7c00d801503ea 0x6c00a801f03de 0x2c6299829e80a3) (w 0x6c00a801f03d6 0xac0510eaa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,66527433515093),(4,14295179351),(5,1491011),(6,604184865318384903032535417000),(7,292768063793922065),(8,1805979735667294212),(10,1335417),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,85771705958532),(20,1026906485068472393),(21,119860794826885),(30,972894630655074437),(33,59243416400319521383055493),(35,73753182891143744342892677),(46,118206023688246),(47,74357498236005667501695111),(49,74356280566225577106915463),(54,32038674262801896899411984),(56,1044961022799356073),(57,1026930674324283456),(58,262474724126494287828965818414),(60,779215654804922503),(65,7969916788280344584325),(70,109955995058228),(79,117111478567069),(80,8523220009856600801425),(85,7305698876042572267655),(88,127007083225174),(89,9003056068993060839629),(91,127007486189734),(92,9076843046387410395302),(97,7674566190327542120583),(98,1040448624193052792),(99,571992890830880815),(104,436899746289295377),(105,609120302652293523696458932287),(106,468425493705203782),(107,8191340761509778399382),(110,981897982156128310),(117,378315014492176388),(121,959370085461631123),(122,118761551470739),(133,702640713217089569),(135,69825297080375),(139,876638),(144,8191174121176740053134),(157,981897982156111924),(160,981897982156013608),(165,67),(169,1040449725517078711),(180,9076843046387611984070),(189,119989023840511190087385094),(192,436884902009708561),(194,7181353014),(199,1026903737162039396),(200,8560325190828959309989),(201,98967322140813),(202,968391027672006788),(203,125908511531209),(211,572010484829118496),(214,9261310487120478986302),(216,609138438975003871658447847592),(217,10773132750418941878276),(218,722987208486467894123423760388),(219,117655865032768),(223,8560329707623531487365),(224,1044961022799421613),(226,810742502202318980),(227,6863013048721104756898),(228,1026915284316102788),(229,1026919682362613892),(230,131404458836150),(236,1324083581899038726),(238,720662261975318589),(239,15504023716),(241,117659824758836),(244,13503588686184586002495),(245,657599221734514775),(248,3837377684775725842509),(253,9224403461786435862685),(258,981902380739707084),(259,8486484173537817460935),(260,1130522268155822230),(262,2109620688057955812204622354128902),(263,114905475432480),(264,3837314625581896466439),(267,3910998007541573992485),(268,9003051565393433362596),(269,7416370328337436999816),(270,32040076413534073967444034),(273,810723254305456144),(275,7969898772232433639560),(276,102266259734690),(280,126458468614348),(282,125907840344228),(284,609136625549358421578226147490),(286,8560329707623666016328),(287,1648387288914878542),(288,7969714098256210960517),(292,122056529387667),(293,1067448230181314708),(294,73752924587181618950193358),(295,846773498580074636),(299,571992890495377430),(300,837766849014022289),(301,9261238420729274294334),(305,1099008066954502340),(309,118761551454356),(310,17614096561584327188257083269163917359),(311,10256777048639016419346),(316,107764219936820),(319,572017630178107414),(320,144294679032498808326202026140991415001134),(322,117661972742198),(323,963836847690784832),(331,8120959063),(334,32989308690452),(336,14905446628856040955950),(338,118209647976595),(339,846764701413171340),(340,7748456756011550802067),(343,571992889958408224),(353,1319008),(354,103915527094429),(360,110510717608056),(361,70126220505421030774784055),(368,33539064520742),(370,783720904035377307),(371,1318928),(372,11275608104),(375,8191174119527472611470),(377,1099004218328031428),(381,32039965719555534293139522),(384,9003056068993060806857),(385,103915996954786),(386,1108012517094449353),(387,32039670540121858879045636),(399,105015642783906),(402,52896740328292604724740232),(405,64684541900348576263970952),(410,80273342496835),(411,262470492295739760873408970758),(413,70126220933327874010955926),(414,125908377215123),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(425,8191286718314249896081),(428,65894390187793823386845316),(439,954875284611965060),(440,1026932878649892996),(446,262461726587279241499545739270),(447,1468220762757849094),(457,3837251565841264443409),(459,1026930677478531177),(471,954878033323925636),(472,9003074053151376294045),(473,981901280825409620),(474,574473094970082798742581878982),(476,6494042131851214160008),(482,1040449722765156487),(484,74357498236005667501957255),(485,15053020595190753755202),(487,923326993851793540),(489,7933005268139679858836),(490,932334193106534532),(492,986377388634980484),(500,14430150837),(501,963883583378350223),(511,86321663098976),(515,779213455983091860),(518,3837359656632179826705),(521,1076480171736342663),(522,727940177163578140033491959817),(523,9076770979996205965462),(524,1031444175731146949),(537,92362601037864),(538,234198726703366148),(540,7637857358011517993096),(547,529895767284616584394173456520),(560,127008023060627),(569,118761551593620),(571,31435797989182994966487072),(573,1130537661385842836),(583,999917878962077846),(586,134156258074812),(595,9224403461785630515247),(597,52232909922324),(612,3726571094802407170056),(615,851279296895164548),(616,311992929939422362203222278210),(619,257522056942888122233301475381),(629,7969961830873688367239),(634,9003074060298201874589),(636,4538191810746502094868),(638,3025504733163744821267),(642,67102135271651103980306574),(648,56825933763533429223432340),(651,1071984270166769830),(653,468429892288651341),(654,8560262141533687955592),(661,292763115857379348),(672,4706086072897311389079754545365124),(675,1099008066954502308),(680,6420241645858012242068),(681,1067410293070250052),(682,200118431744044),(692,201218077605934),(721,15053115172981817532478),(743,127558718603428),(744,6641535016898080571444),(757,1751936540138848260),(759,1769950938648330244),(761,1787965337157812228),(762,454914145604149268),(764,122106193731489567527477280),(765,3318039),(766,1842008532686258180),(767,3984965149814021595204),(768,65894242622850078675615876),(769,936844940499099784),(770,8412526037911579992116),(772,855787295844262045),(774,3350797),(779,16442654820),(782,3252503),(784,16442654804),(785,3350807),(786,981897982156275784),(787,980480549862111492157183737897),(789,3318043),(790,3350811),(794,887255859863134228),(796,436900846203306001),(797,3252517),(799,3350821),(800,1099004217455689929),(801,2150158270771006118239079124811820),(802,3252519),(804,3350823),(805,1769972931565568044),(806,14352044320389790793794),(807,1783483730447679532),(808,14499618272979467206722),(809,1819512527466643500),(810,1842030525603495980),(812,1031437028099858577),(813,3350833),(816,3837251556495415623687),(817,657605269384102008),(819,3350845),(821,572024230267854903),(822,86321663098964),(823,1071983720276877513),(824,122060220833975),(825,999917328266281095),(826,1044962122311065775),(827,69826370822199),(829,3252551),(830,3285319),(834,14942340130748496445506),(835,14610298737421724516418),(836,62870636581020078424784960),(837,574473094970082794893888102536),(838,1035953266741813289),(842,1130507972356915350),(844,4686022485559046840364),(848,549700692145365843807141281937),(850,80273342496875),(852,783715406141620369),(860,70125667499474967975755911),(867,756685010740740136),(868,1026900988382969956),(871,900800198816596040),(872,954843394345042004),(873,80273342496832),(874,80273342496894),(875,963850593599782998),(876,819735405523927094),(877,126453636186244),(879,123314344747336099095494722),(880,657604719426961424),(886,7181320242),(904,80273342496864),(917,454892702778163205),(924,810728206269186100),(927,954875284611965093),(931,1026940575633997924),(933,8523368650087532626056),(937,67103426624814250410000526),(939,1040449725517078678),(950,3837377668281373466660),(964,3837377668281373466665),(976,125908377215157),(977,1026930674324283433),(1001,2150098844208105591415721020260358),(1003,8449581680390435315848),(1005,119860593524856),(1006,1040449725718405270),(1007,2576128490155799620174094440783916),(1010,887308094182588581),(1013,436884902143926289),(1014,1026930674659663941),(1015,1026930674659958889),(1017,80273342496888),(1019,8412616117600708796470),(1052,70126220825214540153864254),(1062,32040224014508261408079938),(1066,69825297276990),(1070,34088551882774),(1072,10134519894),(1073,130306355789908),(1075,119305065365576),(1076,118761551708341),(1081,119303454769224),(1083,3837377681477190885412),(1086,73753182891143743537709225),(1088,4295409704),(1089,8523368657784919367830),(1091,7933005284632488460420),(1095,572024229194113079),(1098,855770251199168654),(1099,9999908916),(1100,846764701413154949),(1101,999885439275024526),(1102,30240126828564),(1103,81921670021172),(1104,4295393320),(1105,16442359860),(1106,262470492037476332793191841836),(1107,13429698115552707969092),(1110,117653515960360),(1112,118761551708308),(1113,3624304680),(1116,10469425192),(1117,8560262140434176327816),(1121,119305065381960),(1122,9076770979996205916295),(1124,69825498669118),(1125,46733808001044),(1126,1126021967331434643),(1129,32989040254996),(1131,571992890495352870),(1133,7896102784337878106254),(1135,8560262140434176311432),(1138,33551602609416438540681262),(1139,572008834085085206),(1141,436900845800923153),(1142,436900846270783557),(1143,8412670170691841892436),(1144,32989040255012),(1146,454914145604223049),(1147,572008833883758630),(1150,1044961022799618212),(1151,34088551882790),(1153,3837377660034230853670),(1154,571992890495377446),(1156,69822679752751),(1159,1026930671908069440),(1160,1108005919353659542),(1163,3837377677628094857224),(1164,8412616116498780954676),(1166,8412616117598292582454),(1173,382843355278901268),(1177,69825297104947),(1178,436895898602676292),(1181,30240126844950),(1182,752170963067977783),(1185,7674624745369370738828),(1188,117110270566547),(1191,986391683225854100),(1192,7010483410271739207822),(1195,8412616116501197168692),(1197,972895730301067411),(1198,9003042551046480740557),(1201,1040457422434017446),(1202,1098997070630109317),(1207,1035937873579024425),(1208,9076843046387410083975),(1210,1040457422433992870),(1214,70126220906302428157116551),(1216,6936718953624775065733),(1217,134156257820795),(1218,6494006103054195196039),(1221,9261364533069014925476),(1224,7932924196748646318227),(1227,103908211294240),(1228,7047444454062500708488),(1229,382843355748802580),(1230,752191854459879465),(1233,14698602653),(1234,968371786755506323),(1235,69826371084375),(1236,32038674285319895036256262),(1239,53332421550148),(1240,572010485097603104),(1241,3910984495093021786156),(1242,972894631594729629),(1251,564565040962561218607280554141),(1253,972895730905170070),(1254,69827176046639),(1256,69825296998447),(1257,91883048187080092137390096),(1259,972895731106496695),(1260,4021795574921199894572),(1264,8523395679932775022793),(1266,9076798001594171465878),(1269,262473817100029646078455365636),(1271,468429892825489444),(1273,968378385771675814),(1277,69825297129531),(1278,292763115857453076),(1280,572024229395554336),(1282,108312969494662),(1287,4464566973385440542788),(1289,58830852235332),(1291,127008023109777),(1295,6936768500367971557521),(1296,14905446628855839596585),(1299,981902380337037398),(1300,436895898267099168),(1301,7969961829224622252167),(1302,21103644601263457654040081686669410348),(1303,134156257820859),(1306,1040453574143418569),(1307,105011884048467),(1308,8523368657784785150088),(1309,119860794826872),(1311,122408425186410819356295234),(1312,119688342092277903713206338),(1314,436895898266763281),(1316,8523395679932774949014),(1317,574473094970082794893887996036),(1318,609136625549358428175966994566),(1319,53332622811168),(1320,8560262142083443769477),(1322,7564011834922329342097),(1323,936844940499099788),(1325,3837359659931050475552),(1326,1067478469435760772),(1328,15089819494550180372486),(1329,119311306784854),(1333,40878426359450087458638502489129926804),(1334,1044961021390258340),(1336,7785431311700773118084),(1337,4990042280206309504225034221305990),(1338,972895730502000735),(1341,756691059061342248),(1343,9076770979996407218326),(1345,19948973304261589440970756),(1346,3837377684775725768740),(1350,234199826416320516),(1352,8191286718315256610966),(1353,1031448573777617060),(1355,8781695141208057897161),(1359,8523368657784919343254),(1362,137454792908988),(1364,571992890830938160),(1365,972888030498160785),(1366,571992890830938144),(1369,999917878962151559),(1371,118211795853513),(1374,14430150813),(1375,8560262142083443769513),(1376,571992890495352854),(1377,617050328923709508),(1378,7563957791726800871560),(1382,9076622340864584368191),(1383,127558718603460),(1386,7932955736241568268438),(1388,572010484829167638),(1390,572017632325853246),(1391,574474002033395896488501248134),(1392,119860593524832),(1394,1130537661184376980),(1395,137455329968189),(1396,1040450275608510665),(1399,7674633757517434462344),(1406,454892702778335252),(1407,8191327264454791561351),(1410,8560329705974398263431),(1411,7305658333200229924999),(1416,3726625148993387438100),(1419,9076870068535266394247),(1420,12215189557),(1426,4095654608808867905580),(1437,10773132750418941878293),(1439,468429893160902701),(1440,15089914069593136472110),(1441,8560257638483816398993),(1445,122060287959238),(1448,1035941177416278183),(1453,454910297112125460),(1455,1643872141999194156),(1456,3837377666631099293704),(1457,3837377684775725506565),(1458,3837359658831538552840),(1459,69826370871355),(1463,32038674249289998237229062),(1465,14905541226988472623148),(1469,972863841108107399),(1474,212945636320753039272520499204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743596 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c07280e71709 0x7e1e982dc8037 0x1d7a028c0e502f5 0x112c2344015802a) (w 0x664549417b81ca 0x1354126419b833e 0x4bc350419d89a6 0xd044308496833f)) (q (w 0x14220edc47d0686 0x1b5a0f7c24b080e 0x30a0fac08100ee 0xe2c0b4407b80f6) (w 0xf6020803c82d3 0x29320fbc5ad01c1 0x61c124405f80be 0x8960048826843f))) (q (q (w 0x2c1a124c02b14a1 0x28c46d844704ca 0xd641c080168497 0xa7e07b813e849b) (w 0x46609181190e71 0x2794269824d0925 0xaee0978451156e 0xcc2163c44114ad)) (q (w 0x13aa166c5e709b6 0x12bc2da42d58722 0x11d406d80df0922 0x13b42e185bd08a2) (w 0x37e2e1816881b7 0x10640b4c55904c5 0x1ce406d80df0276 0x13b43b28b05037e)))) (q (q (q (w 0x147c3c587950a4e 0x28e206dc1970b7a 0x134c09d42df811e 0x28d416f843d0822) (w 0x36c4ab87950c0a 0x5440fb84b281b7 0x1144237841909a6 0x4a406f852104f2)) (q (w 0x147c58281bf0e72 0x13b43c585270eca 0x36c24c89570f2a 0xe4408c849281b7) (w 0x125a094c5c30e72 0x2d2a0a8c12f0b8e 0x12f45a541bf893a 0x15542b28b5e83ef))) (q (q (w 0x13dc27d823713b2 0x6fe26981be85bf 0x9e402081190ead 0x13bc2db85570a8e) (w 0x4663cd81e308ae 0xef452581bf0055 0x36c28f849d011e 0x1e540f183850c0a)) (q (w 0x4643ca40db8f36 0x8f43ca411981b6 0x36c1cc81190276 0x46628f879b03c6) (w 0x13bc08c835d04f1 0x135409d40db81b6 0x65c0f1411989a6 0x265c2ee413b8f36))))) (q (q (q (q (w 0x6fe2ab85b7032f 0x175434a8071038d 0x16dc39685dd0b52 0x1e0c18685390aae) (w 0x1a544ce8502838f 0x71c3b281bf0b52 0xc3418a8783025e 0xccc19882f50f3a)) (q (w 0x14e42ab85b703c6 0x9320dfc79b01b6 0x110c5a186591346 0x1cb40bf86e50e12) (w 0x1e4429c879b03c6 0x78c1c28794838f 0x10a4111423d8f36 0x27442118281077a))) (q (q (w 0x7dc4fd8a4f09ca 0x1e5c3c3849d047a 0x26c40df839903c6 0x1e440e385390f3a) (w 0x1e143cd813b0f1a 0x6fe0438a708277 0x71e08f8119091d 0x26e1af809b07f1)) (q (w 0x17742ce849d0925 0x6020fbc5c7058a 0x7dc14686e500ea 0x17242c48783025e) (w 0x179c2f08317062a 0x8f43c9872d0f2e 0x1c244fd87650ab6 0x1e4409d80db03c6)))) (q (q (q (w 0x232432641f78f36 0xbfc18b85650cba 0x1b92111cb3f1366 0x10f411e81811686) (w 0x1e6c3b2879103c6 0x13a454b8794851b 0x15e40fb828d0446 0x1e4c3cb87870b06)) (q (w 0x4ec06d89fb07be 0x7de3cd879103c6 0xc5c2c480750519 0x161c2b185e70bc2) (w 0x156c21e87930f2e 0x1d609d80db13f6 0x7dc03a85330f29 0x8cc20a8b6080eb))) (q (q (w 0x1fac18b831516e6 0x5820fbc6470506 0x25c0c4807b0ba2 0x1e5c17a81f70dca) (w 0xb1415341f78e12 0x62403d8a570e72 0x7dc0c086e5012e 0x1e4c39687090136)) (q (w 0x36c3c8855b087a 0x1d9403a8a3f0276 0x1e441ef87970f0e 0x229c23540758f3a) (w 0x14fc24e8abe8137 0x1e6c0f1843d00ea 0x12740e34075847a 0x1d43cd823d03c6)))))) (q (q (q (q (q (w 0xd2449a40758f0a 0x37e29680de81b7 0x17343c283170ca9 0xe9c20285e70bc2) (w 0x155426384250d82 0x1e2c3cb878713b2 0x1a041bf413b80ea 0xe9c016804b0bfa)) (q (w 0x146c225846d075a 0x4ec1e081f1096e 0x1e1c54284f7046e 0x14844d781e308fa) (w 0x4ee3cd80750f16 0x13640e3c1e90bc9 0x3a4003837f074e 0x1944309867b0d86))) (q (q (w 0xe9a003c64d0d0e 0x131c21285e1080a 0x9c1bf83a881d3 0x1a1c003867b0002) (w 0x36c47a8b5b01d2 0x26bc09d85890b1e 0x11f43cb87871232 0x1e2c3c9852103c6)) (q (w 0x30a000c79b00ea 0x4a43ca400780ee 0x126c23a896501de 0x43c688a308a2) (w 0x1e743c8879b03c6 0xeb4025837e8253 0x6240cf413b874e 0x131c21284e0833f)))) (q (q (q (w 0x7c61c88a9e83d3 0x4642dc895d0251 0x1e5208cc49b08a2 0x114408c84910b86) (w 0x124208cc11f0936 0x4b40f841298b86 0x53e0a789a483e3 0x5ca0fbc23309fd)) (q (w 0x28c03c80ab05ca 0xcc2055c189025a 0xcc2111cb7313a2 0x1104061422f845e) (w 0x8f618a87ea8187 0x1c2146ca6308e9 0xdba038c4ed0a62 0x1ea153c03b07ee))) (q (q (w 0xe441e4407b887e 0x12f40ed42e38b8a 0xb96001877283b7 0x106428042ff8ee2) (w 0xc412430f8b7a 0xd342ff4313902e 0xd0419f874a863b 0x53e155814e8673)) (q (w 0xc02155c18d1131 0x16f432043018b6e 0x11e2df80468697 0x2c921a8c521122d) (w 0x16f400643578a8a 0x85610a826c801b 0xa02136c41714d5 0x52c00d4215842a))))) (q (q (q (q (w 0x145413281b08037 0x21342ca41b18b0e 0x149c21942658dda 0x275c36c408d811a) (w 0x203a140c3410686 0xd7e40e83598006 0x6c203dc09700f5 0x144c0e181bd075e)) (q (w 0x98c2a384ed0b86 0x20420d8c5bf0a5a 0x1eba1b3c0030012 0x243b8436d8b8e) (w 0x35e0c380d686e7 0x292214fc087053d 0x25410d437b893a 0x125c0a8805e8437))) (q (q (w 0x17e22b85c309a6 0x17a0a8c3851685 0x112c19b438389da 0xe2e23684690892) (w 0x11ca1c7c9d909ed 0xa4c12c436986d2 0x56e17a815a84b3 0xa4e34286cb038d)) (q (w 0x22921cac0951285 0x296c11588e516ce 0x9e40ef83470fca 0x1e5c1578a291362) (w 0x1e2c3c681f30f0e 0x1ce21cdc4ef00ea 0x28402082e301da 0x1cb413c81df0a5a)))) (q (q (q (w 0x13b4277879b03c6 0x1c241cd817f0dca 0xb0403a8001011a 0x1e443ce878d03e6) (w 0x78a03ac7850f36 0x1d63cd80750232 0x1d603a82c11165 0x1e52046c0f70481)) (q (w 0x167c2ee407580ea 0x1d603a82dc8483 0x13b403884f50471 0x1c243ca85b70b86) (w 0x1e34000872d00ea 0x2038c1190f22 0x14ec00042398aae 0x1d43c6823900e2))) (q (q (w 0x1e6c0f181190f22 0x14b40e040018f3a 0x22416e407189da 0x241ac4075827e) (w 0x63e08d818e8233 0x1b2422982ed01c1 0x29c05187470452 0x63c3a881710152)) (q (w 0x62404a809302b2 0x1d1a070c09702ae 0x20ea0acc4d509a6 0x7060ac881d0232) (w 0x7040b9c18f02e5 0xc7c1758323014e 0x6243a8815701c2 0x3860498097012a))))))) (q (q (q (q (q (q (w 0x19405fc0bf0841 0x5e41c6826904e2 0x1b240a4812d003a 0x24c0c480f302be) (w 0x25c0ac80a701c2 0x78e049818e8383 0x32205fc059017d 0x99c05f8065081e)) (q (w 0x78c0bc826904e2 0x57c3648149003a 0x24c04b818901e6 0x9ca0f1c0a701c2) (w 0x5ac12580bd00ae 0x7040af80a702de 0x3844a78747083a 0x2f60f180970312))) (q (q (w 0x62405e80f30d91 0x1d4428880e10126 0x3ec0c480e1012a 0x56440e8359017b) (w 0x175c46640e1812e 0x28c3a382290d92 0x2543a880a9014e 0x5660708093012e)) (q (w 0x20744148ad91079 0x51408486c9025a 0x6240ac817702f2 0x38405e880f0126) (w 0x103c0c78064817b 0x9a413380bf0192 0x1d4418f8229039a 0x8840c782ee80cb)))) (q (q (q (w 0x1963a8831f00ca 0x1943a3814902e5 0x38404980970312 0x5ca032c095017a) (w 0x62403286c9028a 0x12ca032c0e10126 0x8a4364845b05e2 0x29c051816d0e8e)) (q (w 0x38405e80650152 0x1d4404a80970126 0x2f60a3825880cb 0xaea05fc2d70001) (w 0xc40c40e18932 0xc408412d904e 0xf41a14159903e 0x3d62e0847501ea))) (q (q (w 0x207a0b5ca4f05f5 0x171c070416d86ce 0x46608c881c81c3 0x5ce15782a10bf1) (w 0x1c5a0bbc36b002d 0x5ca0c7c7150006 0xda400b41c18d0a 0x8e6027801a83c7)) (q (w 0xc5412b89050572 0x8e4164424b8536 0xcea11cc29b0596 0x95c4828109039e) (w 0x9c600187c084cf 0x21da139c11f1395 0xaee29282798352 0x25f2003c18b000d))))) (q (q (q (q (w 0x8f437842d792e2 0x1dbc1a6877085bb 0x139425282fa85d7 0xe244b883ba85db) (w 0xbc600b860085df 0xbc2138c2710f7d 0x15942f342f1803a 0xcee2698ae08647)) (q (w 0x9ca1acc59915c9 0x9ca1b4c381093a 0x136414942738702 0x11040654293884a) (w 0x127c1b0800c86d7 0x4160828000801b 0xada07cc0f90001 0xccc12a852b0c86))) (q (q (w 0x16644c54255865e 0xe2600488128703 0x21cdc1230fb9 0xafc00040ff81fe) (w 0x4060808000857f 0x2083c2ad020d 0x16ec00040f181e2 0xe862e08000873b)) (q (w 0x21d1c5bf0001 0x6f400042db85b6 0x70e0e18000837b 0x72a0e2c2ad0389) (w 0xaf400041cb855a 0xc261848000857b 0x21d7c8690001 0x26d400043038606)))) (q (q (q (w 0xa961528000877b 0x21dfc9c70001 0xfa400043c18f42 0x11e02380008787) (w 0x133a00fc2ad003d 0xab40c943c7855a 0x6c60d880008327 0x203ac2ad00e9)) (q (w 0xab42a040f581ea 0x603880008793 0x1caa006c2ad0019 0x442038c3551196) (w 0x3dc02142ad8c3e 0xd5600a82808087 0x4fa1e6c52510ed 0x48e03f849d0246))) (q (q (w 0xf4607b80ed079d 0x98612e826111fd 0x66c0df849f0fad 0x14e400643d3867a) (w 0xfcc20782f0801b 0x16f429e887d0776 0x114c2d7849f06c2 0xf4c19e819b037e)) (q (w 0x361a583c1001a 0xdca030c06100c5 0x12c2fe40638006 0xbc613085e28337) (w 0x1c1c0318abd0ee5 0xbdc14e40638efe 0x24c0808164853b 0x295c53d86a8867b)))))) (q (q (q (q (q (w 0x1041b780b3000e 0x1b8c1738707054e 0x155c0ef88eb04c6 0x1ca43ba85b70ed2) (w 0x14b4031876f09da 0x8b447840b38ef2 0xbfe03182fe8697 0x170c00c895b1499)) (q (w 0xbbc20982d68033 0x13b400c82490d8e 0xe1433785c30a5e 0x2cc17f8019893a) (w 0xbfc1c2805f0ef2 0x1de427680b30a5e 0xe14297838280bf 0x87c38340198032))) (q (q (w 0x114124ca050167 0x442177c05f097a 0x111413f846b019e 0xe4417184970ece) (w 0x11f417780b30d8e 0x186c1a387690b86 0x47c1b783df0ca2 0x155c28081df0082)) (q (w 0x1dc43bd876b0982 0x16dc276801900c6 0x158c02f84bd098e 0x2fc0d840198f02) (w 0x140412485028167 0x13b458b85b7097a 0x155c2e1801900be 0x19e409d40198eea)))) (q (q (q (w 0x66296801880bf 0x33e1a4842b074d 0x1de20d8c22f065d 0x18c3b882e50032) (w 0x116409584968033 0x75c47f412b8b8e 0x13c42e41d78636 0x1441c5422f91fe)) (q (w 0xa9409186c68493 0x61c24e829f01f2 0x38c31a427f823e 0x177409f83b705ea) (w 0x8242ce8459037e 0x12741c388c5093a 0x264436342ef823e 0x2c642e382ef14f6))) (q (q (w 0x268c0a0843d0ab6 0x9fc08f8273053e 0x18c3b8849d0e52 0x194402f414185d2) (w 0x1c6073807080bf 0x18dc1d6804b0bd5 0x27640d9851b019e 0x8ec0d9c02d0896)) (q (w 0x17fc0f4887711ea 0x2cec27f4273935e 0x12dc36f89d90c7e 0x16242a985dc84ff) (w 0x8ec0fb42e98b92 0x9fc35b809a83ef 0x12dc17480e90c9a 0xe740fb82f5135e))))) (q (q (q (q (w 0x26c139846c8137 0x8ee2c480e88137 0x9ce27f84fb13b2 0x162c2c780e9071d) (w 0x12dc13982b308d6 0x26bc0fb809b09ae 0x1624149813a8137 0x276432884f70cf2)) (q (w 0x14435d4273896e 0xe9c27b83790aaa 0x9cc07484250b12 0x1a0409d427f896e) (w 0x33c1d6804b14c2 0x17fc0f489d90a36 0x266c3b681af04fe 0x26bc23e876b0ef6))) (q (q (w 0x18c3b880190eee 0x11b40d988f4835f 0x6ce4d785ff03d2 0x6cc13982e901d1) (w 0x17a0d9c39d135e 0x12dc02fc0e90526 0x26bc27b831d0b12 0x6ce11b81b284e7)) (q (w 0x21dc4f7858900bd 0xc2413981b309f6 0xe5c4d7809b035e 0xbac23e876b0ef6) (w 0x1dc43b780190eee 0x1dfc0a0878100c6 0x17e22489d88033 0x12a44ec414188d6)))) (q (q (q (w 0xac402f84670b2a 0x1dd202fc2370282 0x18c3b882e50032 0x149c33040198e0e) (w 0x506213830680c7 0x126024805306a1 0x2b520d7c31b05e1 0x4c609881e70642)) (q (w 0xeb41d380270335 0x9c02584348337 0x29b2013c3ad074e 0x1bca0bbc01702ee) (w 0xc920d9c6f10006 0x2fc3d441e7814e 0xac616c80188527 0xeda172c18b06a5))) (q (q (w 0x62175c3f507e6 0x25d44b741bd837a 0x2c419c42ef8f46 0xbc64cc82288163) (w 0x138a014c0290e25 0x6217fca2909a2 0x1184058407d80fa 0x89a058c49d08fa)) (q (w 0x1ff2113c33f0682 0x62183c8290a42 0x135419d43259622 0xc4413e86548673) (w 0xabc5a0832f0666 0xb601680ea8677 0x3ae0a280f102bd 0xa12078c1cf15a9)))))))) (q (q (q (q (q (q (q (w 0x2c1a1a9c7a90012 0x1d4c06e8269071a 0x884053809700ee 0xcf435481650db2) (w 0x87c58c830901f2 0x47c4d1818d0e62 0xd861c085dc867b 0x1dc04b818d0185)) (q (w 0x268c26a80dd06e7 0xc240f38b188703 0xe0e0c682ab0102 0x5741c181450db1) (w 0x1cc41c083d10d52 0x135406e8097031a 0x554178415d9346 0x226c0bc8079028e))) (q (q (w 0x3ec142815d067a 0x1dc08d818d0e62 0x25c10340798146 0xf1405581e715de) (w 0x268c0ae8673067a 0x1aa40518077031a 0x1ed203cc73100f2 0x1e603c80ab86a6)) (q (w 0x3dc04981e70d51 0x87c19e86d90112 0x1cc403c80ab02ba 0xc5412d4079831a) (w 0x155c2ee86d50da6 0x1b5c58886c90b6e 0x4dc33686cf0006 0x38c07c80ed0266)))) (q (q (q (w 0x204045807702ca 0xe2a055c0890032 0x32a099c239045e 0x28c33640bd817a) (w 0x12542db81ca8147 0x294114855d143e 0x2960a682590182 0x1dc05280c30039)) (q (w 0x59407c81610556 0x16041e440a5802a 0x110c3678b110d92 0x6407d80f901c6) (w 0x3b415583450cda 0x2ac09b83548183 0x2f40b280ed0556 0xf441ec82050182))) (q (q (w 0x3b40b082ab014a 0x2960b2801501f6 0x89a055c53b159d 0x2b7a05ec08f093a) (w 0x7dc13f40c18a66 0xd3443b8789135e 0xa0424e86cf064a 0xcd436b81a90496)) (q (w 0x30e00c85230d4a 0xd0416080c10461 0xf3c1ec83d5068a 0x4de2db82f28183) (w 0x2b320a6c015067d 0x243ed415d8b8e 0xf641ea81950dae 0xa020b0c015079e))))) (q (q (q (q (w 0x81424e80bd0182 0xf541e783d902c2 0x14fc00c40bd802a 0xf6405e86248183) (w 0x65600a83d5079e 0x148400c80ab0d91 0x72e0a683450a4e 0x8c17380a50dc1)) (q (w 0xf1c0c986d30726 0x155c28480190342 0x5341a280ab0b6e 0x541ea81950396) (w 0x1b4c06186d48047 0x540b086d10006 0x6a052c0230d92 0xeb402586d9062a))) (q (q (w 0x17c28d80cf05b2 0x13c411b827f03d2 0xc139876d1336 0xd34352809b135e) (w 0x2940f980230d92 0x72c0b086d1066a 0x8e36a86d3032a 0x1c4202fc5c30db5)) (q (w 0xf3c1ec87db0046 0xe22011c01507aa 0x1354559409b8006 0x2360c6808c814b) (w 0xaa203dc18900f5 0x40c0f140ab824e 0x10e04080428187 0xc72067c19901e9)))) (q (q (q (w 0x151447240f58a42 0x49e14780188207 0x620c9c2910031 0x14ec00c41958372) (w 0x6e629880188333 0x620f1c5350031 0xa5400c41e78a6e 0x87e1458018840f)) (q (w 0x62113c2890031 0x23c00c40898112 0x2160428018811f 0x620f0c1e10031) (w 0x6ec00c41e583ca 0x8de16d80188377 0x72200cc20b0031 0x7cc0e241c983e6))) (q (q (w 0x7ce0f98b18838b 0x2fa105ca1305bd 0x36c105425b8046 0x21544fd85e70b12) (w 0x36e18a834d111e 0x1b6406d805f03b5 0x2b8436a89af04b6 0x1b4c367834d0396)) (q (w 0xf641028335017a 0x1b2400a83cf07aa 0x17e3f981610da2 0x5342ab82630db5) (w 0x8e02f8023073a 0x141c28082470389 0x127404783ba80bf 0x23c06083ba817b)))))) (q (q (q (q (q (w 0x8342c9821081b7 0x2734036414d856a 0x5861d082be80db 0x1b7a0e5c20706d5) (w 0x76e27384e5098e 0x64e0c9821f0451 0x14941a681dd0f11 0x7400b802283bb)) (q (w 0x9140e240178042 0x8601c81c4803b 0xec201cc0090ff1 0x16dc2af88fd0376) (w 0x83606088ba8417 0x45608d81150045 0x29fa08dc4590155 0x6440e2421194e6))) (q (q (w 0xd7429c88de8323 0x2b84126851c843f 0x92c0de42458e9a 0x114410841bd8342) (w 0x15402c8a7e8423 0x91e14b883080ab 0xbe018802f1139 0x2e2018c4ed026d)) (q (w 0x2ca09bc1e303c2 0xb1438640b38aae 0x6ec28141e18bba 0x8a0ddc5b70ac2) (w 0x1efa03ec07d010a 0x91c40d4085850e 0x394232819a849b 0x1e603c86e684e7)))) (q (q (q (w 0x2a400b42818e16 0x2f41b280b0850f 0x7941c281e7011e 0x49c06541e592c6) (w 0x295204ac189012a 0x38c58840cb831a 0x14bc180412783ba 0x260415f41dd89da)) (q (w 0x1dc01141018202 0xa2e03583368513 0x542147c2c103e5 0x5320a8c5330886) (w 0xbb4273414d8352 0x72e04b81ca8523 0x2b1207ec0fd0045 0x3dc36a4295831a))) (q (q (w 0x5a4422429781da 0x5c1a387ed0b6e 0x13444d183fb14b6 0x212c23e84e7094a) (w 0x128c00b42a99452 0xa5406482ff0152 0x1c04044818d040e 0x108c217842509b2)) (q (w 0xaa6425847d0552 0x32405489a3002d 0x2240c68207052a 0x1394211842f0e02) (w 0xaa60a588190552 0x9ec0da858d00d9 0xa841a7834d0662 0x95409d8b7305ee))))) (q (q (q (q (w 0x26c41e582730a56 0x762036c4e71452 0x1f7c10982e1045e 0x2274469823305fa) (w 0x28fc33288810296 0x131c0a58a410c8a 0x18ec33d827300da 0x11f45208a3f0796)) (q (w 0x131c51489b10296 0x19ac3e441b589ce 0x15242a2805d0427 0x4ca0dac1b500bb) (w 0xac41404255862a 0x10bc13dc47d04aa 0xaae0da84d9098e 0x180c11480ed029d))) (q (q (w 0x22410380950d12 0x25600a82e70dd2 0x6d421784230556 0x28b202ec2a900ba) (w 0x71a0a7c6850446 0xccc11682b50b1a 0x1a14365814f05f2 0x28a44d884e5084a)) (q (w 0x227410b88d2836b 0x13942118094842f 0x45c272842f036a 0x176154814b00ba) (w 0xcbc48482f716dd 0x241418a83310362 0x2d9402582b10f4e 0x204c0a582fb01aa)))) (q (q (q (w 0x322025c4c1098e 0x81c06ac295050e 0x34421186f10112 0x61c4d1804b09ce) (w 0x180c354404b8f7e 0x2240c680c90146 0x10bc3788015040e 0x17402584e50846)) (q (w 0x62406a404b8552 0xcbc48482a080bb 0xac43d283150662 0x139c25b8a3f0f7a) (w 0x28e40488030fa2 0x34622c80ed0155 0x1e9414d831504dd 0x11f4520861d0562))) (q (q (w 0x35640488030fa2 0x88e044820700b9 0x268c06a842d0dde 0x28c26c817b0846) (w 0xbe419940a38f7a 0x1394527814f042a 0x81c14a40d593f6 0x10a400b86ef0112)) (q (w 0x1ef44d180d507f6 0x200c3e880a309ca 0x12c3fc88091362 0x18f4036870c8097) (w 0x19ec26084c70d0a 0x1b6514814b1482 0x131c23e82551171 0x11f403684d90e1a))))))) (q (q (q (q (q (q (w 0x612036c04b0e4a 0x1b42a485450426 0x1b6025872508fa 0x1b408b81b50e19) (w 0x1c54025814b0e4a 0x12e02587130096 0x174036c43b002d 0x268c051c207158a)) (q (w 0x5fc380814f8112 0x234a109c7cf02fa 0x179c11c826106fa 0x92c4828315009e) (w 0x8564fd829b1582 0x45c10a82b100f1 0x8b60bf847d09b6 0x61212ac17f04f5))) (q (q (w 0x9ee2a485450cd6 0x9ec11681e904a9 0x8b6025821308fa 0x234c44e823305f9) (w 0x179a12ac66704e6 0x2202130c31b04c2 0xab449d4287845a 0xe9c1bc8a830022)) (q (w 0x85c07280e708ca 0x43c12a86df04c2 0x137c26d8117050e 0x12c109814b08fa) (w 0x118c1324011845a 0xa6c0cd8349069a 0x2640ca824e81cb 0x2bc01182c50452)))) (q (q (q (w 0xf2c1ef8017015a 0x540c9821701ca 0x5d40bc8147028a 0xc6c18c811f01ae) (w 0x1304099830d0bbe 0x5f423e84bd09ba 0x2660f4817b0296 0x1384211842f0129)) (q (w 0x1f2444082130132 0x46116804b0022 0x5f40bf814f0ddd 0x11b401785ee812b) (w 0x8bc13782390c36 0xbe0bd829b0296 0x12c00880950f79 0x5fc0a786f08023))) (q (q (w 0x4402587bf02fa 0x178427c85e68023 0x26600888b8812b 0xc5410a84db005d) (w 0x12c23e87250e3e 0x4438680990022 0x5a008c0110e2a 0x13b44d181370416)) (q (w 0x1ebc025c5c301be 0xac400a851f0fee 0x6ec1d840998022 0x35e2db8557015f) (w 0x1fba04cc0991171 0x4428f88450096 0x136c04a404b802a 0x2dbc484825d0662))))) (q (q (q (q (w 0x92c469823305ee 0x2414117802f0472 0x11f4025827b062a 0x5406b404b8132) (w 0x1f1c27685c3026e 0x44025851f00e6 0x77a039c7250097 0x1c34014871d037a)) (q (w 0x264025847d00e6 0x16dc05740298022 0x4dc00a84ed10c6 0x1c5440885c309da) (w 0xa43fc88ef0a42 0x24aa008c0110a3e 0x23f406581a101c6 0x16dc02f834706de))) (q (q (w 0xa640ae89328053 0x100c12f88a48097 0xbdc17c83ab0956 0x23ac51480bb0566) (w 0x1fac1c9806f085e 0x17e0bf82830302 0x13540ab82c7002d 0xc84053819f02e2)) (q (w 0x62409782c50616 0x1412039c0151346 0x10ec054839509aa 0x26600a8189025e) (w 0x11040658007052d 0x268c0398017012e 0x61402f87010132 0x52c3e787b708fa)))) (q (q (q (w 0x17c03c40bb8022 0x52c3cf847d030a 0xcec36f40798022 0x70206bc4c709b6) (w 0x396260842b09ba 0xa9c0f7802106c1 0x16dc2ee81650b52 0xe9c14583aa8043)) (q (w 0x32c00383d081cf 0x268c00b80970882 0x1be4003c09900e6 0x17242534097802a) (w 0x27f40e386f7114a 0x1a1413986cb1622 0x5425b84b50dbe 0xb141e88164821f))) (q (q (w 0x98c33a82e3054e 0x156c2db84ed0a5a 0x8ec5424117802a 0x45c37b81a9069a) (w 0x137c08783fb002e 0xb9c06b81b513f6 0x17c4d18079012e 0x440a5847d030a)) (q (w 0x45c00b410f8176 0x9e437b412f81be 0xb9c4d1810f025e 0x6140a5805f012e) (w 0x17e03c801108fa 0x16dc08b873f04c5 0xf42087c1df0aae 0x268c050801706e6)))))) (q (q (q (q (q (w 0x36208bc0150132 0x163403183370226 0x8fc09d88a504ba 0x50c4fe8095038e) (w 0x9cc3658a210cf2 0x1a14328862d0c46 0x27ec25b84b50dbe 0x61406b81b509be)) (q (w 0x44c0a184fc81b3 0x1ac2fd862b0be6 0x194c327834f08be 0x10142b283a70756) (w 0x2560c289fd012a 0xc5c19380510c4d 0x3a42d183790b1a 0x2542328273074e))) (q (q (w 0x6d44fd84df01b2 0x61425a84b701ae 0x7fc0d08042812b 0xe7c02280530686) (w 0x11142338347066e 0x39c1ba84970256 0x171c25e84c101ca 0x28b2021c015024a)) (q (w 0x1ac0e982030346 0x1a1c510824900c6 0x80a022c9fb0d0a 0x1a6419483a50346) (w 0x1142e588c9135e 0x10c0da84e10856 0x17c04a817b03d2 0x11f40c280110296)))) (q (q (q (w 0xbf2021c0790176 0x68c04840458346 0x14c02681ff016a 0x13603783ab06fe) (w 0x1343748117012d 0x136426d813b069e 0x194433c86df0c1a 0x11f40c284b5096e)) (q (w 0xadc02282b8809b 0x8040d189d2808b 0xea4029840d03fe 0x1142328a6100d6) (w 0x1340e3858d0b9a 0x1a14333865b0d96 0x12d423e81850dbe 0x43c3e34045896e))) (q (q (w 0x9fc0fb8788809b 0x14e25a834d1622 0x14c026c04d0f89 0x131c21284e502fa) (w 0x614008814b008a 0x10c03c80bb08fa 0x1e40c3804c808b 0x4402282790086)) (q (w 0x1e00a80068087 0x5fc272842901a9 0x11400386ee808b 0x52c25a87bd01ae) (w 0x10b41e540459012 0x131c0bf833b09ce 0x1bbc0bf84e30982 0x114404814b000e))))) (q (q (q (q (w 0x61402187a50f7a 0x1c32021c01108fa 0x440a58725012a 0x66a022c04308fa) (w 0xf7c34c83cb01ca 0x7141b7858b0456 0x1044d7846d08ce 0x1c7413181df068e)) (q (w 0x52c38d85570b6e 0x9e40bd847d030a 0x114021872503d2 0x1c4c021870d0022) (w 0x10e008828f0086 0xd1c20680070de1 0x203c43185b706c2 0xae457e82f50342))) (q (q (w 0x10c00887f9056e 0x28045b28290808b 0x1bc40bf806f085e 0x1364098819000e) (w 0x10c3fc80450b1a 0x1bc2022c0110296 0x13400385df11d6 0x440a587f91032)) (q (w 0x295400b404d8086 0x1bc40c4809900e6 0x444d1804d0fd6 0x1efc02280e30086) (w 0x28a022c0430f4e 0x131c191404d8312 0x10940ed4053862a 0xbe414e8b41114a)))) (q (q (q (w 0x3c37f405f91a6 0x444066807d0146 0x13b4057400f830e 0x1be00a81e30aae) (w 0x11f40eb89a3001d 0xc5414d82cb062a 0x17c02986df0c46 0x12d425b87f1108e)) (q (w 0x2ab4159824a801f 0x1bfa007c47d001e 0x14e0be817f029e 0x115c0b184b10919) (w 0x292c3458a3b0076 0xe140f28a3901b6 0x210c04780c10b86 0x230c4038aad05ea))) (q (q (w 0x117423e8053001e 0x902007c7b5109e 0xac4007405f8b5a 0x10bc11186fe801f) (w 0x2af440b40738846 0x7c4011400f801e 0x1c8a03cc45101de 0x3ec38d400f801e)) (q (w 0x259403c884280fb 0x205c2288a63051a 0x7ca048c47d0c42 0x149420686ff000e) (w 0x10418581c4812b 0x77c2ab82630042 0x61c04a883b0c2e 0x106071845d100e))))))))) (q (q (q (q (q (q (q (q (w 0x256091829f0045 0x118424e8187023e 0x3c07184650082 0x24aa020c0910e46) (w 0x155c13181a1068e 0x2c4441d861703be 0x104048800f100e 0x220c0df8a38801f)) (q (w 0x12744d1811f1476 0x210c391800f08c2 0x2240e5400f802a 0x3e00788308083) (w 0x1f32048c2270771 0x244400b400f801e 0x26600a8228812f 0xc0a051c0150589))) (q (q (w 0x541d840af802a 0x2ee00a831e816b 0x1542060c01503f5 0x5435440cd802a) (w 0x27e00a809e81ab 0x6fa050c0150141 0x5412c40d7802a 0x36e00a80e081b3)) (q (w 0x221a070c01507a1 0x540f040e5802a 0x11d44b28078802b 0x21c0c8407988a2) (w 0x39e29c821f046a 0x220c51d80d71471 0x170c24e811f1222 0x139a074c84308c2)))) (q (q (q (w 0x3c02989a300e6 0x20c440387cd0e46 0x684125884e80a7 0x20ec08781df0f6a) (w 0x1f340c3884308fa 0x1ce3918abd102e 0x201c029800f0575 0x1c8c55e881700e6)) (q (w 0x166423d400f81d2 0x236c20d83ea80a7 0x3a622380d480e7 0x192435a8529074d) (w 0x145c1ba890503b2 0xdc427781991086 0x108c2298479068e 0x1340e682690126))) (q (q (w 0x88412880910c06 0x354020808901d2 0x131447586ff040e 0x42400186210582) (w 0xc4c07d8257021a 0x20944038723030e 0x7cc42787cd001e 0x27c39140418582)) (q (w 0x10600783130082 0x2c1a044c0ef01f9 0x28dc241409183da 0x198a039c37500e6) (w 0x31437f40818102 0x201c47580410f6a 0x209442787cd098a 0xc40b40c5801e))))) (q (q (q (q (w 0x314007831281d3 0x3be190832a818b 0x4fa062c0c51085 0x219c4a480fb05a2) (w 0x61c08e8399102e 0x3c41287230006 0x3e06280410f6a 0x20c2020c0a712a1)) (q (w 0x5ac271400f801e 0x3f61178b6e818b 0x43600780430e29 0x44600780431031) (w 0xdb2089c0090e2d 0x162c5ad41178b86 0x2034008880a8257 0x10c413412f801e))) (q (q (w 0x10e00788191066 0x4ce17c834b1551 0x3f618a80fd1209 0xa844528a3f0c71) (w 0x73c25e88388287 0x51e18a890504ce 0x1fe20a7c0bb13e5 0x20820abc7fb0006)) (q (w 0xe43fd409b8136 0x115c19c89e08073 0x9341c288bb048a 0xe64439808f0a3e) (w 0x576415800f060e 0x6842ea8ae711e1 0x155c0dd81df0132 0x170c3d581370b6e)))) (q (q (q (w 0xac428f84ed049a 0x1bd209bc82b02ba 0x268c026846b0282 0x146c117882d0472) (w 0xea4507807100ce 0x2af43fe812f069a 0x51c38c8375070a 0x4dc41981e3062a)) (q (w 0x3c41582b10f56 0x13612688290f86 0x1ba038c2b10f51 0x1c640e785b70172) (w 0x20cc27681b9120a 0x20ac2e182b10f56 0x1363e1804d049a 0x11f41a9406f848e))) (q (q (w 0x4de004800e8173 0xe6c05e83630161 0x1c40f3808f070a 0x1b9c0c580748163) (w 0x47c24884bd11d6 0x7c404482b10f4a 0x1c42e1849b08a2 0x3c05c806f0162)) (q (w 0x2af441340718562 0xada03ac1370e4a 0x352016c2b5005a 0x3c08986f301f6) (w 0x126c22881288163 0x179c0bf84bd0162 0x944129825d0662 0x9ec01682f701fa)))))) (q (q (q (q (q (w 0x42409988d7045e 0xa6c22e806f10ba 0xb603a8071062a 0xc5401681e305a5) (w 0xb6038806f00ea 0x1f042dc849b00f1 0x2072016c137005a 0x3f40ef81af0256)) (q (w 0x6c125829d0342 0x4cc169822f025e 0x26c138812d062a 0xb403781e302ae) (w 0x974166401b801e 0xa7400c80fd04ea 0x92c11c802f0342 0x235c16981cf1016))) (q (q (w 0x9c409683150266 0x6c04781e70136 0x3c14d802d00de 0xac22b8ae88033) (w 0x23c52588bb076a 0x79c1c281e5093a 0x1bc01680190022 0xac41424019801e)) (q (w 0x25a00dc02d0032 0xae24e811f06d2 0x79c1c2802f9176 0x45c008849d011e) (w 0x1bc01680190036 0x3c0b68019801e 0x6455e871c8037 0x29d4130402d8036)))) (q (q (q (w 0x7c11880fd01c2 0x61c1b489a3053a 0x424408871d0472 0x127418a813304ae) (w 0x6413d802d0022 0x1be007801b08fa 0x37407680e50419 0xda44d1801f053e)) (q (w 0x1bc385811f030e 0x6c008808f093a 0x832037c00f005a 0x7c00b8297070e) (w 0x47c0c383691346 0x23c24e806f0e4a 0x3c016801b0022 0x4400c87c68023))) (q (q (w 0xac400d847d009a 0x1e9c16e87be8023 0x6e0f980108033 0x9b4135816700c1) (w 0x11441088a7f0ce2 0x67200fc5c7024a 0x38c57e807d0b7a 0x445a8804b003e)) (q (w 0x494228841714fe 0x36c33884bd0b8e 0x25240618354803f 0x224458402d8582) (w 0x6c228801f05aa 0x12e17c8142803f 0xa7c091811b06a9 0x13609282c1030e))))) (q (q (q (q (w 0x139434284290db9 0x5cc51f87151362 0x52c555804d0216 0x11f41608185024a) (w 0x171c01583df0022 0x4c405185dc80c3 0x824175859d0b66 0x39403f806f9456)) (q (w 0x49407680f701c2 0x1c74038c5c70056 0x1d600f801b00c2 0x20c1db810b041d) (w 0x1840388107007e 0xdec06b84bd0056 0x1d4230838502a6 0x7c00d81250b8e))) (q (q (w 0x186026870c807f 0x16742d981310029 0x1fc515820905d6 0x3b407b80e101ca) (w 0x1c342e3802b024a 0x5600d803f00c2 0x5401fc0450219 0x3c00d82c1003e)) (q (w 0x7e0268718802b 0xffc09a80e500dd 0xac09280ed01ee 0x6c00f87190b8e) (w 0x105c016401f802a 0x171c488845100aa 0x5bc0ad832c805b 0x53c56a80d3013a)))) (q (q (q (w 0x1bd424982830b66 0x2bfc02c8057002e 0x4400980a516f6 0x61c09f85c71222) (w 0x14b40bb4013824a 0xd541a880351052 0x105c24980ab06ea 0x171c48882c1001e)) (q (w 0x4940c3813f00ce 0x49c10c8828808b 0xd5401b8033006a 0x1142ce85af08b2) (w 0xb440680131056 0x4941608187027e 0x1ff43e180110036 0x31a009c015003e))) (q (q (w 0x1c62019c01104ee 0x20aa009c0150026 0x4c4060403583e2 0x20a401a85ab0b66) (w 0x3ec1ff880d1622 0x4c38c801101c6 0x6c00a801f0ffa 0x4fc01680428027)) (q (w 0x11f40928187009a 0x4c392801b0026 0xa0c0bf8196802b 0xbac03d859d0e02) (w 0x5c09a8a2b0412 0x3dc052811101ca 0x4414b80fb01da 0x1c942e381251222))))))) (q (q (q (q (q (q (w 0x4c3e78833002a 0xb0401f40138036 0x4c24d849d0036 0x2a440664015801e) (w 0x158419c80170176 0x49400880210abe 0x2c4441482f51346 0x1bd200fc011101a)) (q (w 0xb61418007800e 0x4400f80358666 0xfe087882a806f 0xcb4031830d01e1) (w 0xa6431881830506 0xcc15b87d30c96 0xa744fe8037003e 0xb040c281250296))) (q (q (w 0x3c008847d0086 0xe4c003401f830e 0x1f0c008801b0566 0x4c00a847d10e6) (w 0xd601a8010800f 0xa0c264803f1051 0x144318806b0306 0x440a5864f0c96)) (q (w 0x203423e82c1030a 0xb41964037830e 0x4401980370622 0xb623e8043006a) (w 0x7f414c81cf029d 0x8ac0d1827d056a 0x6c00f8007005a 0x1f0c008849d0936)))) (q (q (q (w 0x4c23e801510e6 0x4c00a87190272 0x1fc02b82ee800f 0x4e008800f00b2) (w 0x5604384610045 0x4e28f80130d71 0x4400780e70d19 0x541c288ba803f)) (q (w 0x147c0158013003e 0x34438940138b8e 0x16dc0ef8169140a 0x147c3d184ed05c6) (w 0x3c008852712de 0x37c4888017002b 0x1c009896f0f46 0x4942e3800f0022))) (q (q (w 0x268c38940138036 0x1e8c06f8015002e 0x6c009849d12de 0x3c00880070a4e) (w 0x1c0db800e800f 0x1bcc07981f48027 0x56003800f0012 0x16042c186f30192)) (q (w 0x173c12d840d015a 0x16a401d83470832 0x2a9424a816506c2 0x1fec2ab80110b72) (w 0x252400380fb001a 0x3ba00fc1870036 0x28c0c086f303ea 0x1c126801105ea))))) (q (q (q (q (w 0x72015c187023a 0x59400f83590076 0x25240c3802b154a 0x4400d80fb0026) (w 0x1c126880b0aae 0x3ba009c0070e2e 0xe4c37980b1002a 0x61c04f802b0ff6)) (q (w 0x4400d811d1292 0x1f0400780070226 0x4c08c81a9000e 0x1c405800f0022) (w 0x3600681188027 0xabc17b8a450095 0x52c0bf81811362 0x56003824d0022))) (q (q (w 0x22c077821b0169 0x4742ab85b7000e 0x160402e401d830e 0x16a42ea802901b2) (w 0x125401085dd026a 0x155c2db845d0022 0x2ec020401f830e 0x47418580a30056)) (q (w 0x23400f8029830e 0x540d9801d0942 0x11740968821023a 0x2ec304401f800e) (w 0x22c077821b0132 0x562015c11d000e 0x55c58880e30142 0xb9c08c80290056)))) (q (q (q (w 0x21400a801f0366 0x4409688210036 0x4c22e818f001e 0x5609b8013800e) (w 0x3143668569134d 0x5fc15781a70676 0x6c0c7801d0366 0x20641268011098a)) (q (w 0x54003814b1026 0x760078013000a 0x261418681551129 0x179406c8b0700b6) (w 0x17242ea866d026a 0x206400885dd0042 0x3c0098005002a 0x16dc0c3801b023a))) (q (q (w 0x5140f540218aae 0x29c077889500ee 0x1c18580a30176 0x6c08e800f0026) (w 0x6cc0468021030e 0x55c250807311d6 0x6c08e84c5003a 0x2064126818f030e)) (q (w 0x4c0028015000e 0x1a44d4401d801e 0x5fc1018903055e 0xbe401581b30506) (w 0x27ec00d82c105ea 0x9340c78187098a 0x6a400a88131032 0x1400380390022)))))) (q (q (q (q (q (w 0x23b2010c00f0026 0x843c4814d07c2 0x1c12684c50022 0x3c00280151032) (w 0x1dc04840218026 0x1c0ac80a10cda 0x3c0098005002a 0x1cc0d9801b023a)) (q (w 0x203c010839911d6 0x4740c78187003a 0x6c003824d098a 0x4c00280151032) (w 0x1c0424013801e 0x4e00780150026 0x149c003800d0071 0x4400780130a46))) (q (q (w 0x149c0ab400d88ba 0x3c00680110026 0x7c38b4015800e 0x3400d82711016) (w 0x90c24a401d800e 0xc141b281c5040a 0xc431803103be 0x340ee85b70a46)) (q (w 0x5400d84ed0b8a 0x3c008800702da 0x341af801d0026 0x4400380130a46) (w 0x3611b8007801e 0xb92007c0070785 0xc3c04c84bd04d2 0x174c2ea81ad111e)))) (q (q (q (w 0xaf443085dd0b92 0x13b400081df008e 0x8f4379816d0a5a 0x9341a983a3062a) (w 0x11740db80bf0aae 0x1c0078009046e 0x460078009104e 0x4e00383091549)) (q (w 0x16842b68b171409 0xc2405a818701d6 0x98c39180070026 0x14b4276800103be) (w 0x1c1d185571086 0x6e00380be802b 0x582008c0110029 0x41418483bd0b66))) (q (q (w 0x14c0094015800e 0xa4a00ec007020a 0xa9404a401f800e 0x47c24e80f9030e) (w 0x260c3354021800e 0x2cc0ef8563057a 0xc2402f82be8053 0xe8c003871d01f2)) (q (w 0x180a015c0070aae 0x62c06a80cb00da 0xb6003830901f2 0xac0e1802300ee) (w 0x1c741848495054a 0x8f42ab83a30df2 0x155c1d18029000e 0x262011c0070022))))) (q (q (q (q (w 0x42b682bd145e 0x441d180b303be 0x2112000c0070aae 0x43d780010046) (w 0x24f405b4023801a 0x2184090816d097a 0x17421c80a90126 0xe8c32c8495144e)) (q (w 0x2bc2ab88270f52 0x62c04584430c06 0x1bcc18a818f000e 0x3441387a9047a) (w 0xa601188250022 0xc2413182a702c9 0x207c38b80f90aae 0x8f4379818b0052))) (q (q (w 0xe8c01187a9104e 0x8e003800d0022 0x1f1a014c0071141 0x601187c10002) (w 0x8e18a82d306cd 0x11f41a983670a5a 0x4008847d025a 0x400880e88057)) (q (w 0xc3df402b8056 0x601580010022 0xe72015c0070209 0x1c1d14031800e) (w 0xd600383088067 0xeba01bc007112d 0x1c44f4039800e 0xfe00388ac8077)))) (q (q (q (w 0xa92020c007015d 0x1c1df4043800e 0x11e00389b2808b 0x2a32025c0070869) (w 0x1c067404d800e 0x14e00380f880a3 0x9a02ac00701fd 0x1c0594027800e)) (q (w 0x166003816080af 0xa22003c0070201 0x16e029813f011a 0x260a02ec11f0086) (w 0x158c2b685e30082 0x44019855700ae 0x9343e18833062a 0x1792008c0011056))) (q (q (w 0x1eaa019c5cb094a 0x600d80110002 0x15f452e82d7103d 0x16942d784510af6) (w 0x74239803d00a2 0x401580151162 0x5618280168023 0xd44d180cb0765)) (q (w 0x6450b8715006e 0x5e007800d1022 0x253c00cc13d0059 0x62c38b80350022) (w 0x15401f823d0de6 0x4600b87a91016 0x443df800f0f81 0x401a80448023)))))))) (q (q (q (q (q (w 0x2034007881a802f 0x19da008c01b0022 0x179200ec0470206 0xae01884db05d2) (w 0x112c42a84dd004d 0x7201ec8f50bea 0x6c45148a5b1212 0xc544648331065e)) (q (w 0x14c04a403f869a 0x10624e811f0086 0x10436e81510e39 0x1940b2404585ce) (w 0x1c6c37b8053006a 0x16a023c00105ce 0xb9c08f86ef0032 0x664d18043008a))) (q (q (w 0x2764225851b004d 0x23d42fa81e9034a 0xfc01583cd01ea 0x232401a8019069a) (w 0x6611e8047062a 0xeb417a81f91551 0x136c26f802b11ee 0xd3401f803d062a)) (q (w 0x11402380190e26 0x9ec005823d062a 0xa0200cc00d0022 0x10448e87a5081a) (w 0x64000870b030e 0x1bda00cc011001a 0x1e8c346823d02a2 0x400c800d0a46)))) (q (q (q (w 0x1274047802e804f 0x1fdc29185c3070a 0x147c01387ad0f5e 0x10200cc0010032) (w 0x4ea013c7190586 0x874351851b0cfa 0x223c3358409099a 0xd3418a803305d2)) (q (w 0x124026402b8062 0x164c0d58ac10592 0xac233846d079a 0xd342918719006a) (w 0x4414882d062a 0x1eac00680270ffa 0x2e008800b0032 0xb200cc4b708ed))) (q (q (w 0x10c04080279346 0x1c8c3da823d0dfe 0x2e0058831001a 0x16c013c13d004d) (w 0x1ef4487840d0dd2 0x61c08f80210086 0x1f0c3e280290a46 0x400580110f9a)) (q (w 0x2e00d800b0e1a 0x57c06581490409 0x207c5ad87fb016e 0x13c0e78b63009a) (w 0x215447388f70b12 0x207429183150bca 0x3411e86f30316 0x4440d87c108ba))))) (q (q (q (q (w 0xd40058053104a 0x6400e40298002 0x1f6419782af0362 0x148c18a88c91042) (w 0x35200cc001103a 0x27aa00ec4430c06 0x9415181d50096 0x42408a8ac1059e)) (q (w 0x22c00e4025862a 0x2b0a00ec0530316 0x12843fd813f069a 0x136c26e8025003a) (w 0x148c01484c70032 0x8f4379818b103a 0x206c3e0845d001a 0x14c41088250022))) (q (q (w 0x2c38b80010016 0x11d2005c00b003e 0x15740e440118b4a 0x114c1ad80148033) (w 0x4401c84730b5e 0x62008c49f1086 0x16cc0098059000e 0x401a80170b56)) (q (w 0xc40088723030e 0x2c00480030076 0x19c5b04007801a 0x55c1bb813f06ae) (w 0x42429984830942 0x5b456e885503a2 0xc5401188f711ce 0x148c00d818706a6)))) (q (q (q (w 0x3423e835f13f6 0xc00387bf102e 0xdc000800b098a 0x11f40038003031e) (w 0x91c00540038016 0x8439240038006 0x260018818800f 0x213c001800f0449)) (q (w 0x1a004c0090006 0x63402e40078006 0x103401387008017 0x202441e85230fda) (w 0x340048003000e 0x1034380800b0002 0x1c40487ed0a46 0x240008003107a))) (q (w 0x20cc0018725001a 0x20f42918005104e 0x340018009109e 0x2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h15 h28 h44 h51 h58 h59 h62 h64 h76 h79 h92 h110 h120 h126 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4107 u51 51),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1961 37),Z3351⟩,⟨(R u76 Z178 76),Z1196,Z2188,Z3651⟩,⟨Z502,(R (R Z1526 u14 14) u62 62),Z2588,(R Z3917 u127 127)⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z1796,(R u128 (R u120 Z2902 120) 128),(R Z4033 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4127,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),Z2009,Z3428⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1248 57),(R (R Z2270 u112 112) u124 124),Z3752⟩,⟨(R u76 Z546 76),(R u79 Z1596 79),Z2661,(R Z3956 u14 14)⟩,⟨Z883,Z1824,(R u121 Z2935 121),Z4051⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4149 u51 51),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1105 85),(R u120 Z2053 120),Z3498⟩,⟨Z400,Z1341,Z2385,Z3817⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 (R u65 Z1698 65) 101),Z2700,Z3994⟩,⟨Z927,(R u37 Z1873 37),(R u121 Z2982 121),(R Z4069 u96 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1144 21),Z2124,Z3601⟩,⟨Z455,(R u21 Z1452 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3899⟩,⟨(R Z721 u110 110),Z1752,(R u126 Z2797 126),(R Z4015 u127 127)⟩,⟨Z969,(R u37 Z1906 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4113 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u92 Z1029 92),(R u37 Z1972 37),Z3372⟩,⟨(R u76 Z184 76),Z1214,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3666⟩,⟨Z512,(R u126 Z1545 126),Z2592,(R Z3944 u14 14)⟩,⟨(R u79 Z805 79),Z1801,(R u57 Z2923 57),Z4037⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4133 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2020,Z3446⟩,⟨(R u79 Z335 79),(R u121 Z1277 121),(R u37 Z2284 37),Z3765⟩,⟨(R u79 Z551 79),Z1614,(R (R Z2669 u51 51) u56 56),Z3982⟩,⟨Z898,(R (R Z1842 u44 44) u164 164),(R u121 Z2939 121),Z4055⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4157 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1110 85),(R u57 Z2070 57),Z3506⟩,⟨Z404,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2394,Z3823⟩,⟨(R u79 Z648 79),Z1723,(R u37 (R u21 Z2720 21) 37),Z3998⟩,⟨Z932,(R u37 Z1880 37),Z3105,(R Z4073 u96 96)⟩⟩,⟨⟨Z147,(R u85 Z1166 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3612⟩,⟨(R (R Z480 u12 12) u14 14),(R Z1470 u157 157),Z2488,(R Z3903 u96 96)⟩,⟨(R u79 Z761 79),Z1756,(R (R Z2829 u51 51) u56 56),(R Z4019 u96 96)⟩,⟨Z980,(R u37 Z1911 37),(R (R Z3237 u59 59) u191 191),Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4117 u51 51),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u101 Z1986 101),Z3385⟩,⟨(R (R Z272 u5 5) u14 14),(R u120 Z1221 120),Z2219,Z3690⟩,⟨(R (R Z534 u12 12) u15 15),Z1557,Z2632,(R Z3948 u14 14)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,(R u57 Z2927 57),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4138 u112 112) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),(R Z2032 u56 56),Z3470⟩,⟨(R Z349 u69 69),Z1296,(R u101 Z2317 101),Z3774⟩,⟨Z558,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2677,Z3986⟩,⟨Z903,Z1847,(R u121 Z2943 121),Z4059⟩⟩,⟨⟨(R u1 Z103 1),Z1129,(R u121 Z2093 121),Z3522⟩,⟨(R u1 Z414 1),(R u92 Z1369 92),(R Z2408 u15 15),Z3866⟩,⟨(R u79 Z657 79),Z1728,(R u101 (R u85 Z2746 85) 101),Z4002⟩,⟨Z941,(R u101 Z1891 101),(R Z3129 u62 62),Z4079⟩⟩,⟨⟨(R Z162 u12 12),(R u85 Z1170 85),(R Z2164 u110 110),Z3637⟩,⟨Z491,(R u85 Z1488 85),Z2548,Z3907⟩,⟨(R u79 Z771 79),Z1761,(R Z2858 u127 127),Z4023⟩,⟨Z988,(R u101 Z1932 101),Z3320,(R Z4097 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4123 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),Z3422⟩,⟨Z290,Z1235,Z2251,Z3745⟩,⟨(R u76 Z542 76),Z1566,Z2644,(R (R Z3952 u14 14) u112 112)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1818,(R u121 Z2931 121),Z4045⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4143,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1084 21),Z2044,Z3489⟩,⟨(R Z377 u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2353 u14 14) u62 62),Z3811⟩,⟨(R u92 (R u76 Z607 76) 92),(R u37 (R u1 Z1672 1) 37),(R u120 Z2685 120),Z3990⟩,⟨Z921,Z1867,(R u126 (R u121 Z2978 121) 126),(R Z4065 u96 96)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1140 21),(R u121 Z2106 121),Z3547⟩,⟨(R Z429 u137 137),(R u92 (R u76 Z1428 76) 92),Z2437,Z3871⟩,⟨Z714,Z1735,(R u120 Z2791 120),Z4007⟩,⟨(R Z959 u51 51),(R u101 Z1898 101),(R u128 (R u126 Z3188 126) 128),Z4083⟩⟩,⟨⟨Z173,Z1188,(R Z2168 u110 110),Z3644⟩,⟨(R u76 Z497 76),Z1511,(R (R Z2563 u58 58) u178 178),(R Z3911 u51 51)⟩,⟨(R u79 Z775 79),Z1772,(R u128 (R u120 Z2894 120) 128),(R Z4027 u51 51)⟩,⟨Z995,(R Z1957 u110 110),Z3325,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4108,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1969 37),Z3352⟩,⟨Z180,Z1199,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3661⟩,⟨Z503,(R u126 Z1533 126),Z2589,(R Z3941 u14 14)⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1797,(R u128 (R u120 Z2903 120) 128),Z4034⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4128,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),Z2011,Z3430⟩,⟨(R u79 Z331 79),(R u57 Z1251 57),Z2276,Z3754⟩,⟨(R u76 Z547 76),(R (R Z1601 u96 96) u127 127),Z2662,(R (R Z3958 u14 14) u124 124)⟩,⟨Z894,Z1825,(R u121 Z2936 121),Z4052⟩⟩,⟨⟨⟨Z87,(R (R Z4151 u51 51) u124 124),Z87,Z87⟩,(R u85 Z1107 85),(R u120 Z2056 120),Z3500⟩,⟨Z401,Z1352,Z2387,Z3820⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3995⟩,⟨Z929,(R u37 Z1875 37),(R u121 Z3039 121),(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1154 u151 151),Z2126,Z3602⟩,⟨Z459,(R u21 Z1456 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3900⟩,⟨(R Z722 u110 110),Z1753,Z2806,(R Z4016 u127 127)⟩,⟨Z971,(R u37 Z1907 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4114,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1038,(R u37 Z1973 37),Z3375⟩,⟨(R u76 Z185 76),(R u120 Z1215 120),Z2201,Z3668⟩,⟨Z528,(R u126 Z1546 126),Z2593,(R Z3945 u14 14)⟩,⟨(R u79 (R u76 Z808 76) 79),Z1808,(R u57 Z2924 57),Z4038⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4134 u51 51) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,Z2022,Z3447⟩,⟨(R u79 Z343 79),(R u121 Z1280 121),(R u37 Z2287 37),Z3767⟩,⟨Z554,Z1620,(R (R Z2672 u51 51) u56 56),Z3983⟩,⟨Z899,(R (R Z1843 u44 44) u164 164),(R u121 Z2940 121),(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4160 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),(R u57 Z2074 57),Z3517⟩,⟨Z405,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2399,Z3824⟩,⟨Z651,Z1724,(R u101 (R u85 Z2736 85) 101),(R Z3999 u112 112)⟩,⟨Z933,(R u37 (R Z1888 u5 5) 37),(R u57 Z3117 57),(R Z4074 u96 96)⟩⟩,⟨⟨Z151,(R u85 Z1167 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3613⟩,⟨(R (R Z481 u12 12) u14 14),(R u85 Z1475 85),(R Z2511 u51 51),Z3904⟩,⟨(R u79 Z763 79),Z1757,(R u120 Z2838 120),Z4020⟩,⟨Z981,(R u37 Z1912 37),Z3317,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4118,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),(R u101 Z1987 101),Z3412⟩,⟨Z284,(R u120 Z1224 120),Z2220,Z3692⟩,⟨(R (R Z537 u12 12) u15 15),Z1558,Z2641,(R Z3949 u14 14)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1813,(R u57 Z2928 57),Z4042⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4140 u112 112) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1081 21),(R Z2034 u56 56),Z3471⟩,⟨Z370,Z1305,(R Z2325 u110 110),Z3794⟩,⟨(R u76 Z593 76),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2679 120),(R Z3987 u96 96)⟩,⟨Z904,Z1848,(R u121 Z2944 121),Z4060⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1130 21),(R u121 Z2096 121),Z3524⟩,⟨(R u1 Z417 1),(R u92 Z1372 92),(R u79 Z2421 79),Z3867⟩,⟨(R Z669 u69 69),Z1729,Z2753,(R Z4003 u51 51)⟩,⟨Z942,(R u101 Z1892 101),(R u126 (R u121 Z3137 121) 126),Z4080⟩⟩,⟨⟨(R Z163 u12 12),Z1180,(R Z2165 u110 110),Z3639⟩,⟨Z492,Z1496,Z2551,Z3908⟩,⟨(R u79 Z772 79),Z1763,(R u128 (R u120 Z2887 120) 128),Z4024⟩,⟨Z989,(R u101 Z1934 101),Z3321,(R Z4098 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4124 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),(R u101 Z1997 101),Z3424⟩,⟨Z291,(R u57 Z1239 57),(R u76 Z2253 76),Z3746⟩,⟨(R u79 (R u76 Z543 76) 79),Z1571,Z2645,(R Z3953 u14 14)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1819,(R u121 Z2932 121),(R Z4047 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4145 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),(R u120 Z2047 120),Z3491⟩,⟨(R Z378 u136 136),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2354 u14 14) u62 62),Z3813⟩,⟨(R u92 (R u76 Z610 76) 92),(R u37 (R u1 Z1677 1) 37),(R u120 Z2686 120),Z3991⟩,⟨Z922,Z1868,(R u126 (R u121 Z2979 121) 126),(R Z4066 u96 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1141 21),(R u121 Z2109 121),Z3551⟩,⟨(R u65 Z434 65),(R u92 (R u76 Z1434 76) 92),Z2439,Z3872⟩,⟨Z718,Z1749,(R u126 (R u120 Z2793 120) 126),Z4008⟩,⟨(R Z962 u51 51),(R u101 Z1901 101),(R u128 (R u126 Z3199 126) 128),Z4084⟩⟩,⟨⟨Z174,Z1190,(R Z2169 u110 110),Z3645⟩,⟨(R u76 Z498 76),(R (R Z1523 u14 14) u62 62),(R (R Z2565 u58 58) u178 178),Z3912⟩,⟨(R u79 Z776 79),Z1774,(R u128 (R u120 Z2896 120) 128),Z4028⟩,⟨(R (R Z1010 u28 28) u148 148),Z1958,Z3326,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4109,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u92 Z1017 92),(R u37 Z1970 37),Z3357⟩,⟨(R u76 Z181 76),(R Z1205 u56 56),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3663⟩,⟨Z504,(R u126 Z1536 126),Z2590,(R Z3942 u14 14)⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),Z1799,(R u128 (R u120 Z2905 120) 128),(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z35,(R Z4130 u124 124),Z35,Z35⟩,(R u85 Z1069 85),Z2016,Z3441⟩,⟨Z332,(R u121 Z1271 121),(R u37 Z2278 37),Z3756⟩,⟨(R u76 Z548 76),Z1608,Z2663,(R (R Z3960 u14 14) u127 127)⟩,⟨Z896,Z1831,(R u121 Z2937 121),Z4053⟩⟩,⟨⟨⟨Z88,(R (R Z4153 u51 51) u127 127),Z88,Z88⟩,(R u85 Z1108 85),Z2064,Z3501⟩,⟨Z402,Z1355,Z2388,Z3821⟩,⟨(R u79 Z645 79),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3996⟩,⟨Z930,(R u37 Z1878 37),(R u121 Z3040 121),(R Z4071 u96 96)⟩⟩,⟨⟨Z139,(R u85 Z1156 85),Z2135,Z3603⟩,⟨Z469,(R u21 Z1461 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3901⟩,⟨(R Z723 u110 110),Z1754,Z2826,Z4017⟩,⟨Z972,(R u37 Z1908 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4089 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4115 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1044 21),(R u37 Z1974 37),Z3380⟩,⟨Z186,(R u120 Z1218 120),Z2217,Z3670⟩,⟨Z532,Z1553,Z2625,(R (R Z3946 u14 14) u96 96)⟩,⟨(R u76 Z814 76),Z1809,(R u57 Z2925 57),Z4039⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4135 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),Z2026,Z3449⟩,⟨(R u79 Z344 79),Z1288,(R u37 Z2290 37),Z3769⟩,⟨(R u79 Z556 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2674 120),Z3984⟩,⟨Z900,(R (R Z1844 u44 44) u164 164),(R u121 Z2941 121),Z4057⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4161 u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1112 85),(R u57 Z2076 57),Z3519⟩,⟨Z406,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2404 u15 15),Z3825⟩,⟨Z654,Z1726,(R u101 (R u85 Z2742 85) 101),(R Z4000 u112 112)⟩,⟨Z934,(R u101 Z1889 101),(R u57 Z3118 57),(R (R Z4076 u96 96) u124 124)⟩⟩,⟨⟨Z157,(R u85 Z1168 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3632⟩,⟨(R u76 Z486 76),(R u85 Z1478 85),(R u121 Z2516 121),Z3905⟩,⟨(R u79 Z764 79),Z1758,(R u120 Z2839 120),Z4021⟩,⟨Z982,(R u37 Z1913 37),Z3318,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4119,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1052 21),(R u101 Z1988 101),Z3415⟩,⟨Z287,(R u120 Z1227 120),Z2221,Z3696⟩,⟨(R u79 (R u76 Z539 76) 79),Z1560,Z2642,(R Z3950 u14 14)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1814,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4043 u51 51)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4141 u51 51),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1082 21),(R Z2035 u56 56),Z3472⟩,⟨(R Z375 u136 136),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3800⟩,⟨(R u92 (R u76 Z605 76) 92),Z1659,(R u120 Z2680 120),(R Z3988 u96 96)⟩,⟨Z906,Z1865,(R u121 Z2945 121),(R Z4062 u124 124)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1131 21),(R u121 Z2100 121),Z3525⟩,⟨(R u1 Z420 1),Z1393,(R u79 Z2426 79),Z3868⟩,⟨Z702,Z1732,(R (R Z2777 u56 56) u62 62),(R Z4004 u51 51)⟩,⟨Z944,(R u101 Z1894 101),(R u126 (R u121 Z3138 121) 126),Z4081⟩⟩,⟨⟨(R Z165 u12 12),Z1182,(R Z2166 u110 110),Z3641⟩,⟨Z495,Z1500,Z2557,(R Z3909 u112 112)⟩,⟨(R u79 Z773 79),Z1765,(R u128 (R u120 Z2890 120) 128),(R Z4025 u112 112)⟩,⟨Z990,(R u101 Z1937 101),Z3322,(R Z4101 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4125,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1064 85),(R u101 Z1998 101),Z3425⟩,⟨Z293,(R u57 Z1242 57),(R u76 Z2258 76),Z3747⟩,⟨(R u79 (R u76 Z544 76) 79),(R Z1574 u15 15),Z2646,(R (R Z3954 u14 14) u51 51)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1821,(R u121 Z2933 121),(R Z4049 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4147 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1102 u150 150),(R u120 Z2049 120),Z3495⟩,⟨Z391,(R u92 Z1325 92),Z2382,Z3814⟩,⟨(R u92 (R u76 Z611 76) 92),(R u37 (R u1 Z1678 1) 37),Z2689,Z3992⟩,⟨Z924,Z1869,(R u121 Z2980 121),(R Z4067 u96 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1142 21),Z2117,Z3598⟩,⟨(R u65 Z437 65),(R (R (R u92 Z1442 92) u96 96) u124 124),Z2444,(R Z3896 u14 14)⟩,⟨(R Z719 u110 110),Z1750,(R u126 (R u120 Z2794 120) 126),(R Z4011 u124 124)⟩,⟨Z967,(R u101 (R Z1904 u69 69) 101),(R u126 (R Z3209 u110 110) 126),(R Z4085 u112 112)⟩⟩,⟨⟨(R u76 Z175 76),Z1193,Z2170,Z3647⟩,⟨(R u76 Z500 76),(R (R Z1524 u14 14) u62 62),(R (R Z2566 u58 58) u178 178),Z3913⟩,⟨Z777,(R Z1788 u51 51),(R u128 (R u120 Z2899 120) 128),Z4029⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1959 37),Z3327,(R Z4105 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4111 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 Z1020 92),(R u37 Z1971 37),Z3359⟩,⟨(R u76 Z182 76),(R Z1206 u56 56),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3665⟩,⟨Z510,(R u126 Z1544 126),Z2591,(R Z3943 u14 14)⟩,⟨(R u79 (R u76 Z804 76) 79),Z1800,(R u120 Z2908 120),Z4036⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4132 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),Z2018,Z3445⟩,⟨(R u79 Z334 79),(R u121 Z1274 121),(R u37 Z2281 37),Z3757⟩,⟨(R u79 Z550 79),Z1609,Z2667,Z3981⟩,⟨Z897,(R (R Z1839 u44 44) u164 164),(R u121 Z2938 121),Z4054⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4156 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),(R u57 Z2067 57),Z3505⟩,⟨Z403,Z1358,Z2390,Z3822⟩,⟨(R u79 Z647 79),Z1712,(R u37 (R u21 Z2719 21) 37),Z3997⟩,⟨Z931,(R u37 Z1879 37),(R u121 Z3041 121),(R (R Z4072 u51 51) u96 96)⟩⟩,⟨⟨Z141,(R u85 Z1157 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3604⟩,⟨Z479,(R u21 Z1462 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3902⟩,⟨(R u79 Z760 79),Z1755,(R (R Z2827 u51 51) u56 56),Z4018⟩,⟨Z979,(R u37 Z1910 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4090 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4116,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1045 21),(R u101 Z1985 101),Z3384⟩,⟨(R u76 Z187 76),Z1220,Z2218,Z3689⟩,⟨(R (R Z533 u12 12) u15 15),Z1554,Z2626,(R Z3947 u14 14)⟩,⟨Z830,Z1810,(R u57 Z2926 57),Z4040⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4136 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1078 21),Z2029,Z3469⟩,⟨(R u79 Z346 79),Z1293,(R u101 Z2316 101),Z3773⟩,⟨(R u79 Z557 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2676,Z3985⟩,⟨Z901,Z1845,(R u121 Z2942 121),(R Z4058 u51 51)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4166 u124 124) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1128,(R u57 Z2080 57),Z3521⟩,⟨(R u1 Z408 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2406 u15 15),Z3854⟩,⟨(R u79 Z656 79),Z1727,(R u101 (R u85 Z2745 85) 101),Z4001⟩,⟨Z936,(R u101 Z1890 101),(R u57 Z3124 57),(R (R Z4078 u96 96) u127 127)⟩⟩,⟨⟨Z160,(R u85 Z1169 85),Z2158,Z3635⟩,⟨(R u76 Z489 76),(R u85 Z1487 85),Z2541,Z3906⟩,⟨(R u79 Z766 79),Z1760,Z2851,Z4022⟩,⟨Z983,(R u37 Z1914 37),Z3319,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4121 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1053 21),(R u101 Z1995 101),Z3420⟩,⟨Z288,(R Z1229 u96 96),Z2222,Z3742⟩,⟨(R u76 Z541 76),Z1562,Z2643,(R Z3951 u14 14)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1817,(R u121 Z2930 121),Z4044⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u120 Z2043 120),Z3488⟩,⟨(R Z376 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2340,Z3810⟩,⟨(R u76 Z606 76),(R u37 (R u1 Z1666 1) 37),Z2683,Z3989⟩,⟨Z908,Z1866,(R u126 (R u121 Z2977 121) 126),(R Z4064 u127 127)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1133 21),(R u121 Z2102 121),Z3545⟩,⟨(R u1 Z421 1),(R u92 (R u76 Z1423 76) 92),(R (R Z2429 u112 112) u127 127),Z3870⟩,⟨Z705,Z1734,(R u126 (R u120 Z2790 120) 126),Z4006⟩,⟨Z953,(R u101 Z1896 101),(R u121 Z3150 121),Z4082⟩⟩,⟨⟨(R u76 Z172 76),Z1187,Z2167,Z3642⟩,⟨(R u76 Z496 76),Z1501,(R (R Z2562 u58 58) u178 178),Z3910⟩,⟨(R u79 Z774 79),Z1770,(R u128 (R u120 Z2893 120) 128),Z4026⟩,⟨Z992,(R u101 Z1938 101),Z3323,(R Z4102 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4126 u51 51),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),(R u101 Z2000 101),Z3427⟩,⟨(R Z296 u69 69),(R u57 Z1245 57),(R u76 Z2264 76),Z3749⟩,⟨(R u79 (R u76 Z545 76) 79),(R u79 Z1591 79),Z2647,(R Z3955 u14 14)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1822,(R u121 Z2934 121),(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4148 u51 51),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),Z2050,Z3496⟩,⟨Z392,Z1339,Z2383,Z3816⟩,⟨(R u76 Z613 76),(R u101 (R u65 Z1692 65) 101),(R u120 Z2692 120),Z3993⟩,⟨Z925,Z1870,(R u121 Z2981 121),(R Z4068 u96 96)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1143 21),Z2122,Z3599⟩,⟨(R u65 Z440 65),(R u21 Z1449 21),Z2450,Z3898⟩,⟨(R Z720 u110 110),Z1751,(R u126 Z2796 126),(R Z4012 u124 124)⟩,⟨Z968,Z1905,Z3227,(R Z4086 u112 112)⟩⟩,⟨⟨(R u76 Z176 76),Z1194,Z2185,Z3649⟩,⟨(R u76 Z501 76),(R (R Z1525 u14 14) u62 62),(R (R Z2567 u58 58) u178 178),(R Z3915 u124 124)⟩,⟨Z797,(R Z1791 u51 51),(R u128 (R u120 Z2900 120) 128),(R Z4031 u124 124)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1960 37),Z3328,Z4106⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
