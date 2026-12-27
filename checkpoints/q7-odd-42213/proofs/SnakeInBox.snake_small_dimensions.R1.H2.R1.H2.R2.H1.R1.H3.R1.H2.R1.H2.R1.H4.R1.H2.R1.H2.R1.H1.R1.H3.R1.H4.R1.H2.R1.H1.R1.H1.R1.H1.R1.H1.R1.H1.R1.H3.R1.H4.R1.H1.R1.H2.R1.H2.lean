import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2696164 : Store4 := (node (node (node (node (node (lf 548869) (lf 4228243495) (lf 68725987057749) (lf 3424613)) (node (lf 96216999387271) (lf 12953526425) (lf 1612349146650951718) (lf 13087473688)) (node (lf 118208171532423) (lf 1614019) (lf 14020088513050138345532) (lf 13087703092)) (node (lf 319523) (lf 8781650092566125265038) (lf 3522861) (lf 876646))) (node (node (lf 2483101701) (lf 62126769446957) (lf 139103322218701) (lf 3457393)) (node (lf 10403094675) (lf 68723570810925) (lf 68726792429613) (lf 1597598)) (node (lf 828750302635278472) (lf 56630687883271) (lf 141304224555201) (lf 12885737536)) (node (lf 88255274378863047984037892) (lf 6107603027) (lf 3440961) (lf 88255274378863047984037892))) (node (node (lf 4764803079) (lf 1532083) (lf 1008928926708908190) (lf 3473789)) (node (lf 117108257235091) (lf 9298023808194401697964) (lf 1657386792662171696) (lf 1335363)) (node (lf 990895282853200012) (lf 12175328519692063703106) (lf 3383707) (lf 1597547)) (node (lf 385069) (lf 1531274456545656852) (lf 3260747) (lf 385069))) (node (node (lf 22541666230281) (lf 846777897163456660) (lf 9445746397716005126304) (lf 116557896908816)) (node (lf 47830433718279) (lf 1441187619047702576) (lf 2056315) (lf 16912769148)) (node (lf 10805829777) (lf 14027432133) (lf 3277089) (lf 14362132566)) (node (lf 4094009381) (lf 118211594469526) (lf 3539287) (lf 4094009381)))) (node (node (node (lf 1106053) (lf 12819226791) (lf 12839492374438441861196) (lf 3359079)) (node (lf 97316511015053) (lf 12685107379) (lf 876643) (lf 10201366552)) (node (lf 1253401) (lf 1613893) (lf 1153060609606910172) (lf 12080414772)) (node (lf 1368227) (lf 62128917192721) (lf 3391797) (lf 917611))) (node (node (lf 4630814725) (lf 62126769446929) (lf 14832804045) (lf 3359091)) (node (lf 1220629) (lf 12953559227) (lf 130307833036972) (lf 1294436)) (node (lf 12550660251) (lf 13893165191) (lf 3187075) (lf 138551351017536)) (node (lf 56628003282983) (lf 14430150867) (lf 3547567) (lf 56628003282983))) (node (node (lf 10134560903) (lf 33538661834789) (lf 53332555735073) (lf 3408255)) (node (lf 10268876933) (lf 1432179870104240174) (lf 1007699) (lf 14362632278)) (node (lf 7010483411371519295630) (lf 1695939) (lf 3178765) (lf 16912449603)) (node (lf 1433773) (lf 990909030104334484) (lf 3342673) (lf 1433773))) (node (node (lf 9731907719) (lf 104465954128022) (lf 128658095751330) (lf 9664512016)) (node (lf 10268893331) (lf 141300197744829) (lf 1007707) (lf 1597480)) (node (lf 106113677910169) (lf 15906480325) (lf 3309863) (lf 138552827412566)) (node (lf 12685025453) (lf 12765696388745191374874) (lf 3293533) (lf 12685025453)))) (node (node (node (lf 1204359) (lf 8781505959783715618958) (lf 139103322218715) (lf 3506535)) (node (lf 7674566190327676371080) (lf 9224227824150620029082) (lf 2056427) (lf 10201464856)) (node (lf 18143619751945) (lf 11953940561512599404548) (lf 1153060608667254972) (lf 12080513076)) (node (lf 29140078370853) (lf 14027448465) (lf 3522869) (lf 16912449648))) (node (node (lf 11074117765) (lf 1466419) (lf 123710025195679) (lf 3252619)) (node (lf 29138736029701) (lf 12953559221) (lf 7584211023) (lf 1294448)) (node (lf 12684845197) (lf 1712327) (lf 3260675) (lf 14362894422)) (node (lf 95668720124038) (lf 14430134419) (lf 3342661) (lf 95668720124038))) (node (node (lf 11208417415) (lf 1387141674136125460) (lf 193520556703776) (lf 3539327)) (node (lf 117108257235077) (lf 12953575583) (lf 679987) (lf 1335396)) (node (lf 8191210140627843072142) (lf 1925339) (lf 3211543) (lf 14227898452)) (node (lf 1433763) (lf 188022327492630) (lf 3473749) (lf 1433763))) (node (node (lf 10268778629) (lf 12953526453) (lf 1603340847750594596) (lf 138548129792016)) (node (lf 118208171548823) (lf 9445602264933595545760) (lf 16846119099) (lf 819240)) (node (lf 123708011454623) (lf 5436465223) (lf 3457321) (lf 15772418144)) (node (lf 15906218149) (lf 16846151899) (lf 3408225) (lf 15906218149)))) (node (node (node (lf 1597587) (lf 62125695688745) (lf 16980353243) (lf 3285391)) (node (lf 7674638256168252833928) (lf 68723570860085) (lf 62129722662957) (lf 1294376)) (node (lf 1261025489527668744) (lf 954875284410613892) (lf 25636487230) (lf 116561118134336)) (node (lf 55528088969221) (lf 123709085556881) (lf 3309887) (lf 55528088969221))) (node (node (lf 13221798021) (lf 11289668610479358230546) (lf 122610245099679) (lf 3375485)) (node (lf 10182981044251920580612) (lf 12685058221) (lf 62129856946257) (lf 12080021539)) (node (lf 14832607373) (lf 114362498449544) (lf 3416479) (lf 1597540)) (node (lf 1333091880732508196) (lf 51132995510293) (lf 3342663) (lf 1333091880732508196))) (node (node (lf 1122313) (lf 846777897163571364) (lf 141302345490593) (lf 9664004112)) (node (lf 14295670933) (lf 1581121) (lf 1728691) (lf 1925283)) (node (lf 53330676293657) (lf 7315529805) (lf 3473689) (lf 14227996756)) (node (lf 1053944579064430754) (lf 122609976631447) (lf 3408215) (lf 1053944579064430754))) (node (node (lf 11611021453) (lf 1581241) (lf 1612349146651181126) (lf 10200875032)) (node (lf 10671546515) (lf 565315) (lf 68726792364093) (lf 917544)) (node (lf 12953329809) (lf 14966989007) (lf 3195179) (lf 876644)) (node (lf 1433647) (lf 53332555817045) (lf 3514795) (lf 1433647))))) (node (node (node (node (lf 548871) (lf 7449600047) (lf 68725987057741) (lf 3457381)) (node (lf 96217938927759) (lf 1531963) (lf 1925227) (lf 116558433779736)) (node (lf 14429708439) (lf 1630403) (lf 1711436585126035516) (lf 116560312827956)) (node (lf 417827) (lf 1712209) (lf 3227955) (lf 1925222))) (node (node (lf 4630585349) (lf 35737416572945) (lf 15101305037) (lf 3482023)) (node (lf 12013707411) (lf 11658900736126696767532) (lf 110016824881924623630434348) (lf 14228373588)) (node (lf 828750302635262088) (lf 12027664488512300269574) (lf 17248821441) (lf 12885778496)) (node (lf 99517413499013) (lf 5704933395) (lf 3473729) (lf 99517413499013))) (node (node (lf 2617434119) (lf 1466515) (lf 1008928926440472734) (lf 3539325)) (node (lf 12147925139) (lf 1564735) (lf 1657386792661942320) (lf 1597603)) (node (lf 990895282853150860) (lf 1695949) (lf 3178761) (lf 1925315)) (node (lf 483375) (lf 120960574963908) (lf 3293515) (lf 483375))) (node (node (lf 9739988966106397196292) (lf 12819308723) (lf 1153045214564843680) (lf 117657408552976)) (node (lf 1252013892092182534) (lf 1441187619047702560) (lf 1024123) (lf 12080021544)) (node (lf 12953329823) (lf 14832771277) (lf 3326245) (lf 14362173526)) (node (lf 7315365933) (lf 122060220711062) (lf 3391835) (lf 7315365933)))) (node (node (node (lf 1204357) (lf 11745419407) (lf 12839492372788973043788) (lf 3408231)) (node (lf 97316510998665) (lf 12685107355) (lf 1007723) (lf 10201382936)) (node (lf 18143619768341) (lf 55531042086981) (lf 1153060609606910140) (lf 12080431156)) (node (lf 1466531) (lf 12396644407632502292496) (lf 3424565) (lf 1925232))) (node (node (lf 10000343173) (lf 106114751783057) (lf 16980353237) (lf 3391859)) (node (lf 29138736029715) (lf 12685107381) (lf 7584211047) (lf 1294438)) (node (lf 14698143899) (lf 14430036103) (lf 3195139) (lf 14227767363)) (node (lf 56627600613383) (lf 14698586323) (lf 3178821) (lf 56627600613383))) (node (node (lf 11208302727) (lf 33538661834773) (lf 193520556802128) (lf 3441023)) (node (lf 12147957909) (lf 12953575611) (lf 1007667) (lf 15033172003)) (node (lf 8191075032088930599054) (lf 1794255) (lf 3178773) (lf 16913031292)) (node (lf 1417379) (lf 120960574849172) (lf 3375445) (lf 1417379))) (node (node (lf 10268778631) (lf 101167016493206) (lf 55531981545509) (lf 9664552976)) (node (lf 118207768879251) (lf 141300197728433) (lf 1007675) (lf 14227767336)) (node (lf 123705863954585) (lf 15906480269) (lf 3375401) (lf 15033204832)) (node (lf 15906250925) (lf 14967087323) (lf 3342685) (lf 15906250925)))) (node (node (node (lf 1335431) (lf 1450033) (lf 15101305051) (lf 3539303)) (node (lf 7674638247921714299016) (lf 1548349) (lf 1941613) (lf 138548666662936)) (node (lf 1261025489527685140) (lf 14295867589) (lf 25636585582) (lf 138550545711156)) (node (lf 55528357437477) (lf 123709085573265) (lf 3178813) (lf 55528357437477))) (node (node (lf 13221601413) (lf 3959857203) (lf 123710025162959) (lf 3449251)) (node (lf 46730922074117) (lf 139101174472885) (lf 7584210991) (lf 16912728188)) (node (lf 14832328845) (lf 14027382921) (lf 3293443) (lf 15033172035)) (node (lf 26940786663461) (lf 14698569875) (lf 3211591) (lf 26940786663461))) (node (node (lf 13355901063) (lf 1387137825643986964) (lf 1585320401323032608) (lf 83572547584016)) (node (lf 117110136316053) (lf 12819325087) (lf 1666398938913718322) (lf 835619)) (node (lf 1318945) (lf 1053962173398220994) (lf 3375385) (lf 14227914836)) (node (lf 1532079) (lf 1540278906820018198) (lf 3490133) (lf 1532079))) (node (node (lf 10268844169) (lf 12416622745) (lf 1603336999258325028) (lf 10604445720)) (node (lf 10268893319) (lf 9445602264933327044768) (lf 1135045110511911098) (lf 835624)) (node (lf 10805780625) (lf 7449747535) (lf 3506473) (lf 15033303136)) (node (lf 12684992653) (lf 14967070875) (lf 3440993) (lf 12684992653)))) (node (node (node (lf 873787397950718084) (lf 62126769446959) (lf 123709890928845) (lf 3375473)) (node (lf 1543675923) (lf 35738221977645) (lf 68727060930637) (lf 12080889908)) (node (lf 720660063086346376) (lf 1630279) (lf 210014909087806) (lf 117660629778496)) (node (lf 29140078338053) (lf 15101206673) (lf 3350935) (lf 29140078338053))) (node (node (lf 1105927) (lf 1482931) (lf 122609976598687) (lf 3391869)) (node (lf 10182981059645083369476) (lf 139100905971885) (lf 62129856946225) (lf 12080930868)) (node (lf 846764701211852940) (lf 647245) (lf 3449251) (lf 835651)) (node (lf 1333088032240467976) (lf 1531274456545771588) (lf 3162443) (lf 1333088032240467976))) (node (node (lf 22541666164743) (lf 846777897163571348) (lf 1153045214564942032) (lf 98965710602256)) (node (lf 117110136283269) (lf 35738356260913) (lf 137454121795762) (lf 917539)) (node (lf 53330676293649) (lf 6241755205) (lf 3490073) (lf 138552693194836)) (node (lf 3288703013) (lf 118211661586583) (lf 3424599) (lf 3288703013))) (node (node (lf 13758505101) (lf 1515673) (lf 1612349146651181094) (lf 98966247473176)) (node (lf 118208171532435) (lf 581699) (lf 1711436586065690716) (lf 16912449576)) (node (lf 15100813457) (lf 14966972615) (lf 3244331) (lf 1925220)) (node (lf 3288719399) (lf 68725987057755) (lf 3539297) (lf 3288719399))))) (node (node (node (node (lf 548883) (lf 11879702695) (lf 68725718556749) (lf 3506533)) (node (lf 113810124972175) (lf 4228341811) (lf 893035) (lf 117657945423896)) (node (lf 14429642887) (lf 1728707) (lf 141304224768189) (lf 117659824472116)) (node (lf 811043) (lf 62128917192783) (lf 3309875) (lf 917606))) (node (node (lf 2483200005) (lf 62126769446953) (lf 16980386013) (lf 3506545)) (node (lf 14161191059) (lf 11658900734477227950124) (lf 110016824868412175078228012) (lf 14362591318)) (node (lf 155035032051730) (lf 12027736546106338197510) (lf 141304157438144) (lf 15772155968)) (node (lf 94569074278532) (lf 6107619411) (lf 3506497) (lf 94569074278532))) (node (node (lf 4764917767) (lf 12550824083) (lf 1004422578034032798) (lf 3359103)) (node (lf 14295408787) (lf 4362592315) (lf 1657386792527724592) (lf 14227767331)) (node (lf 122608365609119) (lf 1679555) (lf 3211529) (lf 917571)) (node (lf 876603) (lf 120960574963860) (lf 3342667) (lf 876603))) (node (node (lf 9740061023700435124228) (lf 12819259559) (lf 1153045214430625952) (lf 123154966773776)) (node (lf 1252047976952643590) (lf 1441187619047604256) (lf 8389615707) (lf 12885426216)) (node (lf 15100813471) (lf 15906513101) (lf 3211559) (lf 15772336214)) (node (lf 90673421238059478307602444) (lf 6241869907) (lf 3178845) (lf 90673421238059478307602444)))) (node (node (node (lf 1335429) (lf 12819226767) (lf 12839492374438441812044) (lf 3424615)) (node (lf 114908697043081) (lf 16845873339) (lf 1941739) (lf 10201423896)) (node (lf 13745439023113) (lf 55531042021381) (lf 1153060609606779068) (lf 12080472116)) (node (lf 1859747) (lf 12396716465226540220432) (lf 3473717) (lf 16912449643))) (node (node (lf 11074084997) (lf 106114751766673) (lf 16980353229) (lf 3424627)) (node (lf 46730922074131) (lf 16980091067) (lf 62129856897103) (lf 1294443)) (node (lf 14698111123) (lf 118211393151111) (lf 3227907) (lf 14228676692)) (node (lf 10846892702916925472774) (lf 14295916691) (lf 3227973) (lf 10846892702916925472774))) (node (node (lf 13355786375) (lf 33538661720085) (lf 193520556802080) (lf 3473791)) (node (lf 14295441557) (lf 106115691405471) (lf 811091) (lf 15033720928)) (node (lf 8191210140627843104918) (lf 1925327) (lf 3277077) (lf 117661971955796)) (node (lf 1532077) (lf 1761367) (lf 3391829) (lf 1532077))) (node (node (lf 84122371432581) (lf 104465954029718) (lf 59930162274341) (lf 15771762704)) (node (lf 87421443301511) (lf 7121298999747529801888) (lf 16980599003) (lf 14362001448)) (node (lf 106113677910161) (lf 8707854109071898083468) (lf 3408169) (lf 15033221216)) (node (lf 12684992677) (lf 16846135515) (lf 3318163) (lf 12684992677)))) (node (node (node (lf 1597575) (lf 35737416622121) (lf 139103053766869) (lf 3178861)) (node (lf 7674638256168252850316) (lf 35738222026805) (lf 68727060930661) (lf 1294371)) (node (lf 1261021641035644936) (lf 13758931077) (lf 210014909087806) (lf 12885450816)) (node (lf 29139809902597) (lf 15101206733) (lf 3244349) (lf 29139809902597))) (node (node (lf 11074183301) (lf 3557187603) (lf 123710025162911) (lf 3187075)) (node (lf 46732801155093) (lf 12953559213) (lf 7449927759) (lf 327715)) (node (lf 12684894357) (lf 1630345) (lf 3326211) (lf 15033983072)) (node (lf 22542605918217) (lf 8043744303020015894674) (lf 3227975) (lf 22542605918217))) (node (node (lf 13356032135) (lf 1387141674136010772) (lf 141302345490653) (lf 10604380176)) (node (lf 12147925125) (lf 12819226783) (lf 2056403) (lf 1335398)) (node (lf 35736342700049) (lf 1679437) (lf 3408153) (lf 14227955796)) (node (lf 1925295) (lf 188022327394326) (lf 3539285) (lf 1925295))) (node (node (lf 1207006482650996740) (lf 1515701) (lf 1603340847750348836) (lf 10200834072)) (node (lf 118207768879239) (lf 9445602263833815416992) (lf 2072701) (lf 876584)) (node (lf 12953329817) (lf 7449731143) (lf 3522857) (lf 138553498501216)) (node (lf 15906349229) (lf 9224371956933029675162) (lf 3473761) (lf 15906349229)))) (node (node (node (lf 1089541) (lf 35737416605737) (lf 139103322218709) (lf 3408241)) (node (lf 5570224147) (lf 68723839311925) (lf 68727060930605) (lf 12886196288)) (node (lf 828750302635278484) (lf 56630687948871) (lf 17249050849) (lf 123158187999296)) (node (lf 55528894341157) (lf 1728595) (lf 3375425) (lf 55528894341157))) (node (node (lf 1543577607) (lf 12550840499) (lf 1008928926708973774) (lf 3416479)) (node (lf 10268876947) (lf 16980091061) (lf 62129722499121) (lf 12885426211)) (node (lf 990879889287708812) (lf 745549) (lf 3514795) (lf 1597542)) (node (lf 1333091880732508168) (lf 1531274456545771540) (lf 3195211) (lf 1333091880732508168))) (node (node (lf 13745036271621) (lf 828761849185206420) (lf 1013431976714698912) (lf 105562780467216)) (node (lf 1237015) (lf 35738356260897) (lf 2105529) (lf 1335408)) (node (lf 1297089473536073744) (lf 7315497029) (lf 3522841) (lf 123159664394326)) (node (lf 4094042157) (lf 122060220809414) (lf 3473751) (lf 4094042157))) (node (node (lf 13758472325) (lf 12953526453) (lf 13208364209366475784230) (lf 105563317338136)) (node (lf 14429642899) (lf 680003) (lf 1711436586065690684) (lf 105565196386356)) (node (lf 15101075617) (lf 16040845519) (lf 3309867) (lf 917604)) (node (lf 4228259887) (lf 68725718605909) (lf 3375461) (lf 4228259887))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819243183) (lf 12839492374438441861204) (lf 3539301)) (node (lf 44533509398537) (lf 12819341499) (lf 909419) (lf 123155503644696)) (node (lf 7895918115861830975622) (lf 1859779) (lf 141304224653501) (lf 123157382692916)) (node (lf 1351843) (lf 62128917192781) (lf 3375413) (lf 16912449638))) (node (node (lf 4630683653) (lf 62125695639569) (lf 139103053717709) (lf 3539313)) (node (lf 7748434236364146507923) (lf 106115557187765) (lf 139104127393965) (lf 15033679968)) (node (lf 10671579283) (lf 14430101703) (lf 3162371) (lf 12885819456)) (node (lf 1368103) (lf 5839151123) (lf 3522881) (lf 1368103))) (node (node (lf 4765048839) (lf 1482805) (lf 1843297) (lf 3383707)) (node (lf 117110136283283) (lf 4362592303) (lf 1007715) (lf 14228414548)) (node (lf 87421577519247) (lf 1794253) (lf 3326217) (lf 1597552)) (node (lf 10994736881380318609442) (lf 117112082825364) (lf 3293521) (lf 10994736881380318609442))) (node (node (lf 84122371432583) (lf 104465954128038) (lf 6913040483) (lf 9664495632)) (node (lf 87421443301523) (lf 1441187618913386528) (lf 8389615675) (lf 548904)) (node (lf 88521357598865) (lf 14832738501) (lf 3227943) (lf 14362214486)) (node (lf 11879686309) (lf 8255152219) (lf 3277149) (lf 11879686309)))) (node (node (node (lf 1597573) (lf 16040583343) (lf 123709890978005) (lf 3457383)) (node (lf 6493974569610265067656) (lf 16845889723) (lf 1925347) (lf 15771828248)) (node (lf 18143619768329) (lf 11953868503918561476612) (lf 1139548160517701820) (lf 15772057652)) (node (lf 1351717) (lf 15101206735) (lf 3506485) (lf 16913358972))) (node (node (lf 13221568645) (lf 105564995961004) (lf 123710025195735) (lf 3506547)) (node (lf 46732801122323) (lf 106115557138605) (lf 62129856897071) (lf 1925278)) (node (lf 10403094669) (lf 1630405) (lf 3252619) (lf 14362001475)) (node (lf 10847144907794593103878) (lf 14698602707) (lf 3293509) (lf 10847144907794593103878))) (node (node (lf 11208351879) (lf 1387141674136125476) (lf 1585320401323032608) (lf 3506559)) (node (lf 99516071190661) (lf 12953575599) (lf 811059) (lf 819235)) (node (lf 8191210140627843104910) (lf 1794243) (lf 3326229) (lf 123159530176596)) (node (lf 1925293) (lf 188022327492678) (lf 3424597) (lf 1925293))) (node (node (lf 9731907717) (lf 104465551376534) (lf 1603340847750594628) (lf 9664593936)) (node (lf 10671562903) (lf 9445602264933595545776) (lf 16980598971) (lf 15033172008)) (node (lf 123705863954577) (lf 1695823) (lf 3424553) (lf 15033262176)) (node (lf 11611185293) (lf 14967070931) (lf 3375457) (lf 11611185293)))) (node (node (node (lf 1335443) (lf 26941189333009) (lf 14832853205) (lf 3342701)) (node (lf 7674638256168252850312) (lf 68723839311931) (lf 62129722662989) (lf 1335454)) (node (lf 1261025489527685128) (lf 14295801989) (lf 25636585534) (lf 13087801408)) (node (lf 55528894308389) (lf 14027432081) (lf 3277119) (lf 55528894308389))) (node (node (lf 13221666949) (lf 3959840787) (lf 123710025097375) (lf 3219847)) (node (lf 46732801122309) (lf 16980123837) (lf 7449927727) (lf 1335336)) (node (lf 12684796045) (lf 1712325) (lf 3350935) (lf 819267)) (node (lf 26940786663433) (lf 1744981) (lf 3293511) (lf 26940786663433))) (node (node (lf 7305658333200028598407) (lf 103916265447573) (lf 123710025113761) (lf 10939924496)) (node (lf 14295408773) (lf 864796144299262110) (lf 2056371) (lf 1335403)) (node (lf 53328528744465) (lf 6241787981) (lf 3424537) (lf 15772319828)) (node (lf 1532067) (lf 122609976631495) (lf 3359063) (lf 1532067))) (node (node (lf 9731940485) (lf 12953526425) (lf 61029808365639) (lf 10939990040)) (node (lf 14429659287) (lf 1597507) (lf 68727732019293) (lf 1925160)) (node (lf 15100813465) (lf 14027448519) (lf 3162411) (lf 835684)) (node (lf 15906218125) (lf 1810525) (lf 3490145) (lf 15906218125)))) (node (node (node (lf 1409359877) (lf 26941055115281) (lf 15101305045) (lf 3441009)) (node (lf 10134659219) (lf 68723839311917) (lf 68726792429645) (lf 1294403)) (node (lf 828746454143238280) (lf 56630151012359) (lf 17249050817) (lf 12885721152)) (node (lf 55528894275589) (lf 5839167571) (lf 3408193) (lf 55528894275589))) (node (node (lf 2617319431) (lf 12148170899) (lf 1008928926708973726) (lf 3441021)) (node (lf 99516071190675) (lf 16980091053) (lf 1657386792662171728) (lf 12886237248)) (node (lf 990895282853200020) (lf 745551) (lf 3547567) (lf 1925187)) (node (lf 1333091880732491784) (lf 1531270608053633044) (lf 3244363) (lf 1333091880732491784))) (node (node (lf 22541666164741) (lf 846776247694688404) (lf 1153045214564941984) (lf 13087408144)) (node (lf 47830433718291) (lf 11806208975238779502624) (lf 2097336) (lf 16912449571)) (node (lf 10805829785) (lf 7315628109) (lf 3293467) (lf 14362116182)) (node (lf 7315267629) (lf 122060220809366) (lf 3490135) (lf 7315267629))) (node (node (lf 87420906365063) (lf 12416622745) (lf 1612345298024710182) (lf 10201096216)) (node (lf 10671546503) (lf 811075) (lf 1711436586065559612) (lf 12080144436)) (node (lf 303139) (lf 14966972559) (lf 3326251) (lf 16912449636)) (node (lf 7449485359) (lf 53332555767885) (lf 3391845) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x143a3c9c31d079d 0x18cc2f947958856 0x44c22685f38aae 0x9823cbc0b50802) (w 0x68e06a81a30572 0x145a3ccc23b04d1 0xe7c1e8479b89c6 0x17fe31e85fe8f3b)) (q (w 0x2d4128479f8c3a 0x1e8e32385d68f43 0x17c43d2c63d0c75 0x100c22684fb0f4f) (w 0x12ac28a449f893e 0x1eae3d185528f53 0x13441e847ad87a2 0x1ec626a83c48f5f))) (q (q (w 0xe7c1de47b38a12 0x1ede32386448f6b 0xc9c1f147b98c72 0xc5c1e347bb8866) (w 0x18723dfc0db0f7b 0x12fc27d87c18f4a 0x150432285188f87 0x1f1e32485188f8b)) (q (w 0x1f2628f851d0e39 0x1f243ba85230e51 0x1f360b581208f97 0x11e23e7c1690241) (w 0x34c1e247d188ce 0xb7c3e2859c8fa7 0x175c32385ca8f8b 0x1f5e31e859e8fab)))) (q (q (q (w 0x17ba3ecc2810dc9 0x1f7632287db8c8e 0x18a426947df88a2 0x191428b46298a82) (w 0x162a3f0c59d0a82 0x188c2ee47e38c66 0x18f42e647e58c1e 0x175a3f4c5f10fcf)) (q (w 0x1fae1e787db8fb6 0x16943f6c5f90bed 0x1fc63eb85888fdf 0x1fce29c858904a5) (w 0x144a3ecc7d90cf1 0x18cc2e747f589c6 0x14f42c782528fef 0x10d41ef47f98ba6))) (q (q (w 0x1ff626485128ff7 0x1b8a3ffc3130785 0x167c173480184fe 0x201619583e29007) (w 0xb92403c6470b39 0x19142a088098b3a 0x203632386389017 0x522071c55101c5)) (q (w 0x1f8c12a480f82be 0x204e16f88118b42 0x52a40ac3130795 0x132c289481782be) (w 0x206e323861a9033 0x17b42e1481d8c12 0x207e0e383410afa 0x15fa11fc23f04b5))))) (q (q (q (q (w 0x11ca2bfc1c70a6e 0x13bc0ec4821899e 0x14f42fb84509047 0x20960af86988bef) (w 0x1c0a413c15f0235 0x1462414c0cb019a 0x10ac1e2482b8956 0x20be0f381d8905b)) (q (w 0x163a418c63d0b11 0xefa419c5d30bf2 0x188c2e848358ff2 0x11cc1df88378c06) (w 0x20ee19583e09073 0xc4c21480c50795 0x8ec15e825a907b 0x201e4038644907f))) (q (q (w 0x12ac420c80b0a31 0x21163f882e69087 0x1a4a423c5f90ba5 0x13641f048498802) (w 0x5dc0af86a69097 0x213e2498510909b 0x1822428c43507c5 0x13a428b48538c8e)) (q (w 0x215e26c826a90ab 0x1a6242cc4cb0a2d 0x13441df485b886a 0x15f62be81c690bb) (w 0x130c40dc81b0c89 0x206c28a485f8a32 0xecc09683f490c3 0x145c2658252825b)))) (q (q (q (w 0x150429c86450b12 0x11e2431c59d0b3e 0x119c25585410c12 0x202e40587a890cb) (w 0x1a8634b86a10035 0x219e0c4818b04d5 0x18fa3f1c7e30c7d 0x1f8c27f48698c66)) (q (w 0x211412a486b84aa 0x136a436c197044a 0x10a440a486f87da 0x21ce039811a90e3) (w 0x48243ac4e309fd 0xfc4279487780e6 0x19ea43cc1d503a6 0x18ea43dc27b04ea))) (q (q (w 0x18f42b647d78fae 0x48a43fc58910fb 0x18cc2d048818192 0xfcc21e48838ade) (w 0x5440a4837b07e7 0x15042eb83ce910b 0x22260c781b8910f 0x192c445c6330bb5)) (q (w 0x14b2447c3cf111b 0x1c2bd88918c62 0x15be319856e9127 0xd0400388910b7d) (w 0x1e9e3d384fe9123 0x11c244ac6310b7d 0x8ec12e4897898e 0x221e44385ca9133)))))) (q (q (q (q (q (w 0xfd244dc41907e9 0x4ac44d489d8256 0xab415f81d89137 0xafe0cb8472855b) (w 0x14d244fc7dd0a2d 0x7b40ec45358a6e 0x1e6412e825b05a6 0x1fb422545378476)) (q (w 0x177a451c64f1143 0x30c11f48a58bf2 0x229e061883e847f 0x20fa454c1970371) (w 0xb743cd48ab81aa 0x18e4325844d09fe 0x176c2a0853b0bde 0x138c1cf83cf0bae))) (q (q (w 0x138c27d45418802 0x22b60cb84748bb7 0x11323f5c7eb0899 0x1f6c22647a78f4e) (w 0xb9c3eb84fc8fb7 0x127427e48af853a 0x157629f855c9163 0x22ce1128495115d)) (q (w 0x18fa45ac38908a1 0x13241de47f78fee 0x14f431f85d309fe 0x14f62c5858f0a76) (w 0x14b6297852d000d 0x134429d85cf0779 0x14f427f82510c7e 0xe7c44383bc8a5f)))) (q (q (q (w 0x162e43e85cc8a77 0x5322e7c4d10779 0xa7429745d38252 0xd7427d487d816a) (w 0x22de11d8258910f 0x6f42bac53f0ae9 0x22e60948140837b 0x71a29fc53f0b21)) (q (w 0x9d444c48939126 0x132c29e82509133 0x21f414e80b50a7b 0x22ee37286e310fb) (w 0xef22bdc57b038d 0x11ba3fbc4fb0fee 0x16fc1a048bd898e 0xa9e15381d88b7f))) (q (q (w 0xaae15c82ab03b1 0x18ec1dd84c909fd 0x188245fc5390b9a 0x23062fa86218c46) (w 0x1552461c453098a 0x22a2462c5890c7a 0xd412d48c7844a 0x232e0f6825a9193)) (q (w 0x22da466c0b504a5 0x9d43cc48cf84ea 0x234e18483be91a3 0x23561df87e70aa9) (w 0x149e2948527000d 0x15c2294c7a30b0d 0x235e2ac85718c46 0x1ca246cc7ab07a5))))) (q (q (q (q (w 0xe7c1e748db84f2 0x237e29f88cc91bb 0x23860bf81831199 0x155a471c1630d49) (w 0x23962d085578c66 0x9e438d48e78226 0x464462825291d3 0x23b6058811891d7)) (q (w 0x13fa477c127027d 0x18ec12888f18996 0x136a29cc5390b12 0x29a2c4c3ad0486) (w 0x140231dc0c5024e 0x42443d450189c6 0x23d60af86b291e7 0x15aa47bc15f0d39))) (q (q (w 0x4ac09f48f98c8e 0x23f60af811c91f7 0x54247fc49509f5 0xea41ef490182be) (w 0x241607786a29207 0x13f2483c3f709f5 0xb02484c49d0542 0x88c173428b8516)) (q (w 0xa9e15782a68583 0xaa615482b503b1 0xabe289881b0981 0xf2a15ac43508b9) (w 0x15d40dc490b8612 0x239e47382e6921b 0xb8a323c6470bf9 0x3bc134490f82a6)))) (q (q (q (w 0x133c238491184f6 0x180448ac2531227 0x18fc2d486330b22 0xee412945918c86) (w 0x13ec2388475099e 0x65c31c85870bfa 0x21842604917892a 0x5c009810690c3)) (q (w 0x135c0f382589233 0x144a48dc1eb0a16 0x191c322491d8956 0x191e319864a8c8b) (w 0xb5a48fc52309bd 0x1802490c1c9039a 0x2324467486990d2 0xf82491c23b1193))) (q (q (w 0x249e07e89258762 0x175a494c4c709f5 0x1f541de45d791f2 0x17e4308492b8f3a) (w 0x18222efc5df0902 0x125423d84fd101a 0x69412c480d88ce 0x182a496c1cd047a)) (q (w 0x154135492f8c7a 0x12dc40f493180a6 0x207423c44b7896a 0x18cc30f481d8982) (w 0x6c230fc60d0982 0x215c13489338412 0x187c23d493589b2 0x48249bc4950c3f))))))) (q (q (q (q (q (q (w 0x24c449949398096 0x3dc1f0826b04d2 0x138c255880c9267 0x119c2558936901b) (w 0x48c016825c926f 0x1e7c260493b819e 0x24fe2558478927b 0xbcc17a82cf0551)) (q (w 0x250e25584c09283 0x177e25585df079d 0x11924a2c4c708f1 0x18024a3c421072a) (w 0x20dc23746018c66 0x191e323860c906f 0x1732307c6230c1d 0x10d423145cd925e))) (q (q (w 0x24cc07b8866925f 0x252621184649267 0x252e217841308bd 0x2202304c8f90c11) (w 0x125427e488180e2 0x180e311860291f3 0x188e090802b0239 0x1432108c0830421)) (q (w 0xb2c0ec494d884a 0xa460948290929f 0x2546015802d04c1 0x254e3ac84ab0ea5) (w 0x25563a9839f0ec1 0x20ba4abc4ab08f5 0x14d4003482f840e 0xa4c16182f08a6b)))) (q (q (q (w 0x256e07786b292b3 0x5424aec39b012d 0x1fc04b495f8106 0x258e14382d692c3) (w 0x8ec3cc820904d5 0x1f1625587c492cb 0x258a4b3c46708f5 0x9723ccc79912ca)) (q (w 0x8943e248cb9196 0x69c161826c8f8b 0x19ba4b4c51912c7 0x169a4b5c2250446) (w 0xb0c13345a78b52 0x25be0f3822e92db 0x96c4b285370f31 0x89c34845378476))) (q (q (w 0x89c3c849718ca6 0x13c04749738ce2 0x138426d49758096 0x25e6028826692ef) (w 0x18324bdc6470a31 0xe7c495460d8c66 0x25f601783c69257 0x25fe32e82270e4d)) (q (w 0xce24c0c0ef0239 0x16b24c1c3d30636 0x22561888341112a 0x6924c2c4950936) (w 0xc60c3803103de 0x11a2279c49109e5 0xc141da4469860e 0xc661808318876b))))) (q (q (q (q (w 0x12a20d8c1890361 0x61c0d244a9891a 0x20be0c3882e834b 0x128a252c4850949) (w 0x6040d644a3890a 0x6be0c081ae835b 0xc4211cc1830471 0xbec191431185f2)) (q (w 0xc9617d83248647 0x682187c2f9061d 0x9d449141a182fe 0x247e13e891e9247) (w 0x24b215dc2bb1235 0x12144c2491b83ae 0x12de24384b6925b 0x1a299c533000d))) (q (q (w 0x14c4003452b8a56 0x14c62bb81c6800f 0x7920e3c579038d 0x160c11c41e58b02) (w 0x8e62c282388aef 0xd022bcc5bb0681 0x17041a045818b7a 0x16162e183408b07)) (q (w 0xfa21a0c5c50681 0x18ac26943e98bc6 0x16f631684d28b77 0xfa2269c62f09a5) (w 0x18f42dd43e98c7a 0x16f631985bc8b77 0x7922adc5f90ab5 0x18d429841e58b52)))) (q (q (q (w 0x15e631a85788a63 0x71a295c6370a55 0x18dc2c041c78c6e 0x159e31885668b03) (w 0x16d22d4c6310b59 0x18c42bb45ad8c62 0x1e30c80068aef 0x157a2c1c6190b05)) (q (w 0x17b42d7455f8bda 0x16d62f685b68b5f 0x17a22dbc5ed0b8d 0x17b429945c18bda) (w 0x16162f685848a67 0x151a2b1c59b0ac5 0x166c2a745478b36 0x166e3a1801a8a9f))) (q (q (w 0x6a1a4c3490035 0xc0400d4305860a 0x170e3a0801a8603 0x6a17bc2f70035) (w 0xc1c00d43038606 0xd161a2801a860f 0x6a1a7c34f0035 0x1ce400d45c58dd2)) (q (w 0x178e396801a8b8f 0x6a2f4c7170035 0x1d1c00d45ed8e96 0x1866398801a8bf3) (w 0x6a315c73d0035 0x1cd400d462d8d02 0x18c6380801a8c5f 0xd4a00dc65f0035)))))) (q (q (q (q (q (w 0x1b0c1a940198032 0x3e00783528c67 0x18ca00ac01506a5 0x1b642cd43538db2) (w 0x11a60c684688b37 0xbda2e1c6d70b85 0x63418342f78d82 0x171635b85c4860f)) (q (w 0x178a2e3c6d10b8d 0x1afc2f445e38d8e 0x17b637085ec8bd3 0x18622fcc6dd0bf1) (w 0x1b5431546198d92 0x18b633b862c8c57 0x18c2317c6cd0c5d 0x195c00d46318d76))) (q (q (w 0x18ce17c892c8037 0x17a231ac1971229 0x93a31bc0f301d2 0x224a31ec1971042) (w 0x65432bc2350466 0x69232fc25504a2 0x1a0612e88cb005a 0x18f641885ff0c79)) (q (w 0x131c2cf85ff08e1 0x65c24a88b305ce 0x3cc07483008d87 0x1804489824e8db3) (w 0x13f4321863f0a7e 0x259a374c197092a 0x1432380c4ab12d2 0x13540fac4a903ea)))) (q (q (q (w 0x1ecc1e283cb06d2 0x12ac3854717883a 0x7d4284472d8e22 0x1f4c1d6830083eb) (w 0xda40fa47318796 0x3a42e247358786 0x180c238473981e6 0x131c3a0c58d0e7b)) (q (w 0x12540cb86e9049e 0x1d1e422824e8e87 0xbc4115822d129d 0xa74361474b85ea) (w 0x132c3a146c3844a 0xa4c17346e98dd2 0x8f401a82588e87 0x16ac18747b39236))) (q (q (w 0x11c423785790332 0x13942008403070a 0x23e428184c5098e 0x168c2ff87a50c42) (w 0x89424a82e70b3e 0x1e9449484708fa7 0xe8444848218bfe 0x7c425448b38746)) (q (w 0x24560ac87d29227 0x1da448a82b10e35 0xa4c3b1872f057a 0x1f9c42e8250922b) (w 0x7ac411485d9062 0x14ba411c5110a1a 0x6ac449452f8a7a 0x69c0dc453d8352))))) (q (q (q (q (w 0x8f43d9825a9127 0x8b411581d8847b 0xe141c38340845b 0x12a426b850e8f67) (w 0xc403c807b04be 0x125c25f491b8286 0x24b626a83e09253 0xa9629885930549)) (q (w 0x13024a7c22505cd 0x6e24b4c485090e 0x226a4c2c18102fe 0x226e2768439075e) (w 0x11324c3c55d0c4d 0xfe442a89898fba 0x262e168826890ab 0x8ec138898d8206))) (q (q (w 0x26461fc844c931f 0x22da4c9c3f7109d 0x1c2a6499584e2 0x153606c83c4800f) (w 0x79c0d249978856 0x15e42f2840a9333 0x26760b0865c9337 0x1ffa4cfc3290671)) (q (w 0x36c1e24427884e 0x2686233893e8fff 0x3c00a80190bd1 0x1dc03780989347) (w 0x25860348960934b 0x114a4d3c27104d1 0x11c436749a9870e 0x1a724d5c17f030a)))) (q (q (q (w 0x40440249ad8206 0x26be24a846e900b 0xbe417f87370e92 0x122c27e878c9363) (w 0x138c47c49b3890a 0x12542008820936b 0x20ee080883a936f 0x176a4dcc43b07c5)) (q (w 0x7fc28a45db892a 0xbe41dd49bb83fa 0x9c441f49bd85fa 0x270608183e0937f) (w 0x12142bc86150945 0x128a4e2c1df1387 0x14d42d849c783be 0x272617c8027061e))) (q (q (w 0x8ec4e5c27104b5 0x84616a8210939b 0x15ea4e7c48908e1 0xe32142c2850aee) (w 0x1c05d45778b6e 0x2ee022847e800f 0x7fe0ff81fb12cd 0x274602f80b30231)) (q (w 0xef41e0830b1165 0xd40d249bd937a 0x2ee02180ba93a7 0x22da4eac46708dd) (w 0xe324ebc2710566 0x102a1c6c33f067a 0x160c29685e7015a 0xd7c4e249d98b7e)))))))) (q (q (q (q (q (q (q (w 0x271c2bf8616938b 0x121c28949c7890a 0xd7c23749db8916 0x11441b9851293bb) (w 0x273e24289ce93bf 0x13f24f0c2c505c5 0x8ec4d349e3917a 0x2b404e83bc934f)) (q (w 0x6400a85c6813b 0x17c0df49e5801e 0x156c08949e78332 0x27ae46b81be93d3) (w 0x131c4ef49ed8232 0x27be161851693bf 0x268a4f8c10304dd 0xac44e649a38e4a))) (q (q (w 0x27d6275851493e7 0xc0a4fbc1a704dd 0xa5c4f049f98032 0x85410e857c93c3) (w 0x3c00a861893f7 0x27324fec7650032 0xbba4e6c2b101b2 0x274a177c27105a2)) (q (w 0x26fc4eb82ef0576 0xace35282b304e2 0xaee195810507c1 0x462177c7e105c5) (w 0xd0c22047e191ca 0x25603b809491cb 0xa36279828d0479 0x99a4c4c9890f35)))) (q (q (q (w 0x6240e881d705ae 0x22dc49181a4937f 0x1f8417249d384ea 0x275e27187a68fc3) (w 0x23443cc892113a5 0x27fe1d483c48f33 0x268a3f7c7ef0899 0x45a500c4390876)) (q (w 0x100422648d791ae 0x62c0c382589407 0xc9c19589f884b3 0x6400a85f893f3) (w 0xea43df4a058f16 0x281e3eb82e68f7f 0x2826193843b07b9 0xf1a234c48f08d1))) (q (q (w 0x15bc44440c7818e 0x11044918348891f 0xf7426d83f10a0a 0x15be493823b0576) (w 0xef2444c8ab0609 0x15ba3f4c44d0fd2 0x149423489271112 0x41411d89bf088e)) (q (w 0x1414491456f8f32 0x3f41ed830309b6 0x26fc3cc81050ade 0x111c292823b08d2) (w 0x141615e88b687b7 0x7c400a842d0a1d 0x14140d281cf03da 0xf8c26a83af0876))))) (q (q (q (q (w 0x6c402a80090576 0xf6c081896504d6 0x9d4223823b0a4a 0xcbc06383028013) (w 0x31e3df83a90656 0x137a0e7c4e31015 0x2600481ed84ea 0x75c1edc3ed09e5)) (q (w 0xea419780c70786 0x13cc0eb8348818f 0x249c1ee83f10882 0x263c15d84db018e) (w 0x31e3df83a90476 0x11c44b381b30981 0x31a282c62107db 0xf8a063c469088e))) (q (q (w 0x248a2b7c32b020a 0x3f435087bf8562 0x202e2b7898f07be 0x62412c82e904cd) (w 0x1efc18248898476 0x137c444880b0762 0x144a3dfc56f04fa 0x12ac3eec44d0fba)) (q (w 0x8f4279480b89c6 0x124443c83f1054e 0x12c18c8338847b 0xde41538923060a) (w 0x2594135834d0686 0xebc1ec83d70882 0x1efc11e84db0762 0x111c11d898f1112)))) (q (q (q (w 0x9f423484df0a3e 0x9f426f851f018e 0x18342d040098012 0xb0c0d382e512ce) (w 0x9d411d88d104d6 0x186448a8922818f 0x1a9406380ff01f2 0x1d9c3b082250956)) (q (w 0x2438d81590ebe 0x10044e6874c818f 0x119c25583ec847b 0x214c30086210ec2) (w 0x13ec31c863f0c82 0x1d7c3b3849509c6 0x8f600480c7047a 0x8f43b4851f0565))) (q (q (w 0xb92004c009018e 0x11c19140c783fe 0xdcc1b8847883ff 0xf0213ec451047b) (w 0x13f2153c30d0166 0xe3c23142b3853a 0x19221e0c43706e7 0x138c15743d78b76)) (q (w 0x147426f43d98956 0x1254271886087db 0x2f403585c48f7f 0x220439c811d0242) (w 0x39c07685c490c3 0x222631084c290f3 0x171248ac0f70239 0x1e8c1e849bf805e)))))) (q (q (q (q (q (w 0x12c08f4a0b8bde 0x282c2264a0d84d6 0x177430789a09417 0x28460368122941f) (w 0x137a509c0830291 0x1b439c4a158a3e 0x3dc42b83e08e73 0x21840b98658942f)) (q (w 0x2866035830490c3 0x230e11483891185 0x59c50dc0ed0241 0x1240914a1d80ce) (w 0x16ac1884049823a 0x232c0d24a1f8a4e 0x13ac40f4a2184ba 0x146428b83750966))) (q (q (w 0x288e3d187b7079e 0x17120d2c1a504c1 0x2442130c0bd0192 0x8140474a2585aa) (w 0x3fc2e24a278106 0xea41f04a2981f2 0x28b606185c49457 0x25e611d897911a1)) (q (w 0x1132517c0510361 0x1f9423c489f913e 0x8b417a47e587aa 0x119c4d74a3182f2) (w 0x28ce1d483c2935f 0x5b60b6822d05d9 0x144251ac2050361 0x20dc1df4a37883a)))) (q (q (q (w 0x28e60828a2a906f 0x4141f184350f31 0x23a3ccc23b1262 0x119c23841e983d2) (w 0x28b606a8a2c9477 0x28f61fd83a51415 0x1ba24f4c9e90b1d 0x148c22f4a3f853a)) (q (w 0xf0c01b83c49483 0x29160bb845e9487 0xf2a523c83304a1 0xbda524c0d7062e) (w 0x18a2525c019001e 0x1c408d4a4d89c6 0xbfc17c82be949f 0x2436486860694a3))) (q (q (w 0x181a529c39308c5 0xdec1f04a558a7e 0x59c4394a5787be 0x18a42c3825090e7) (w 0x296e2b681be94b3 0x29761e28367078d 0x297e14081750239 0x2474530c64708f1)) (q (w 0x138c17f82fb0956 0xf7402983de94c7 0x219643285fc94cb 0x2992533c06b0241) (w 0x1441f04a658752 0x11bc3cf84be94d3 0x1e7e0b2845e88df 0xbe417e80b5077d))))) (q (q (q (q (w 0xbfc17d893e94d7 0xbf417d83ce927f 0x29be45283ce94db 0xea42134a718c22) (w 0x29d60ab88b494e7 0x201253bc0cd1059 0xe5422e4805886a 0x29ee0bb846494f3)) (q (w 0x292a53ec3ad0789 0x1172525c73f002a 0x291c1df4a7f886e 0xf0c26a8508948f) (w 0x11121b0c36106ca 0xa7c458444582d6 0x2a0620983f49163 0x130a060c0c105ed))) (q (q (w 0x32c08e4a83844a 0x30606880c0950b 0x9ba543c0cd13fd 0xebc1ef4a898586) (w 0x2a36064811e9517 0x2832547c0f314cd 0x5dc08e4a0d81e6 0xf3c507873a9523)) (q (w 0x1d1439b82fd05f6 0xbdc19a8a8c941f 0x136412183e100aa 0xcd607b826d04d2) (w 0xce40a283790881 0x1ac547856f0656 0x99449981b1075e 0x9ec19a84470412)))) (q (q (q (w 0x2942132ca0f0e5e 0x1cec373874510ca 0x994135823b0dfe 0x1cdc13d80f705f6) (w 0x1bfa132ca0f0e5e 0xa74077816b150a 0x180c32088f90d3e 0x1d1438a84e31362)) (q (w 0x1d2439b84df0a46 0x9ec132873307da 0x11060548a9084cb 0xf0a060c0550181) (w 0xdc08f4865883a 0x13450b4a85805e 0xcbc4934a178096 0x69c23f873a865f))) (q (q (w 0x2932546c2ff05f6 0x214c546826b0462 0xbfc17e89b10bfa 0x28fc3734a4d89ea) (w 0x9dc13987150dfe 0x29363a28737149a 0x29741bd84151495 0xea41ef83e1078a)) (q (w 0x2a32525ca4d0e92 0xbec1e785dd0c1e 0x3045254a8d85fa 0x2a3439783a907c2) (w 0x30442b8a768183 0x306526874904f6 0x1b0406083170db1 0x239418c40c184ca))))))) (q (q (q (q (q (q (w 0x2a3c2b783af028a 0xcbc19a82f70576 0x99407b8a850182 0x211c22083be828b) (w 0xfb43a289b10c0a 0xbe417e80f7028a 0x1cba060c0c10e56 0x30613d80c1141e)) (q (w 0xb8a0a2c93f0e89 0x1bc19c4265853a 0x3c00c85e280df 0x237217bc757002a) (w 0x138c3ee4319863a 0x56c32a432f8802 0x11060ac8672866b 0x15be05780b70a69))) (q (q (w 0x18b236cc401117d 0x1a3c00780150032 0xe3c1ca8014917f 0xa1e14381d891cb) (w 0x24fe3c5800f1409 0x9424d8c429082e 0x3b441346578cae 0x281615084fe904f)) (q (w 0x283e36f851f0d79 0x23f2525c0ef0d29 0x292c054869504f6 0x16f432585168d2b) (w 0x8942718a0e8b7b 0x15d432689850a26 0x12ac4b386130c1e 0x137c36d86d30d6a)))) (q (q (q (w 0x23f613a86cf0302 0x1f82507c60908f5 0x11c23f0c0610446 0x1ff41e84a4b892a) (w 0x293603081188ffb 0x11ea542c4d904b9 0x138c48e497b92f6 0x6140c08956951b)) (q (w 0x1ed620087b492af 0x1b3c4d584950db5 0x42c1ea49ab8bfe 0x1b6c4ab86d29527) (w 0x137a369c9ab0c16 0xa4c427495784f6 0x7de0fb84a89357 0xffc4d44a9586d6))) (q (q (w 0x2a5e13c8a149353 0x19d254cc6d30dbe 0x15b441888e112ae 0x1ad436d8225130a) (w 0x23f435c8a990d7a 0x94c34a86749533 0x1ae40bf818311c2 0x15c44c248e191fa)) (q (w 0x1b6c11288e10b1a 0x2a6428f86bd0d6a 0xfb2470c6d30dbe 0x13541e44a9984f6) (w 0xa4c054842b0f2a 0x93c12983090926 0x5fc0c1847308e2 0x14fc47e86b9030a))))) (q (q (q (q (w 0xf262f885ff0bf6 0x11cc54dc0a91215 0x15b441885ff04a6 0xf2422683f7118e) (w 0x6140bf81830302 0x15b20c2c8fd0d72 0x8944c283c98fe6 0x1b6c35e86950d6a)) (q (w 0x5fc0c1827b142a 0x1b4c36f88fd0d72 0x1b3c0c286da8d2b 0x1b4c36f88e10d8a) (w 0x61634a867502b2 0x1c5c46380a90791 0x5fc0c181810db6 0x147447e86b90d9e))) (q (q (w 0x1b4c36f81850d96 0x1af20bfc8e10d8a 0x1b7c35a817f152e 0xde4232417f8da6) (w 0x60e1ab840a8303 0x12a20c2c2410521 0x20cc1de41eb83d6 0x102e1408a148793)) (q (w 0x247233ac4010a5d 0xe6c4d246478c8e 0x306060867e8d2b 0x30233fc27512f1) (w 0xd8c1b046b594d6 0xd8e069873086c3 0x1e6235cc1550fc1 0xd2c22146bd923e)))) (q (q (q (w 0x9d435e434b887e 0x110e04f8924887f 0x1af61fc83ff0681 0x94a15fc467057d) (w 0x16c0dd46c5833e 0x5fc50f46cb8356 0xef441982548d9f 0x142428583f70526)) (q (w 0x1b6e1b485108da7 0x11ca36fc39b08c9 0x1e72398c25314aa 0x1eae08987998f56) (w 0x144c29984b30af9 0x94c26582350466 0x1f860bf849908da 0xf42419c77b13c9))) (q (q (w 0xc7444848e181be 0x5fc3ce83cf01be 0xd041fe83ba9123 0x23f60bf85350d9e) (w 0x23e2492c0cf1421 0x60422f4897912e 0x25e62ff86348303 0x1f7c48e49858a7e)) (q (w 0x8340f9828693cb 0x53440b813d027e 0x14402a83e2829b 0xd7424c881e83e7) (w 0x8360bf847308e2 0x144a037c31700dd 0x16e4192428789d2 0x190c2d382e0902f)))))) (q (q (q (q (q (w 0x1e8611987a09423 0x28561cc8393001d 0x287e22883570899 0x197a25bc17f096d) (w 0x5fc29e465f82fe 0x149e0bf85268a7b 0x22ca295c17f0a55 0x5fc29a48b382fe)) (q (w 0x14b60bf852c8a6b 0x15f2299c17f0a65 0x5fc2bf457d82fe 0x15ee0bf857a8aff) (w 0x71a298c17f0a61 0x5fc4de41c782fe 0x207e0bf881e937b 0x27ea142c17f0509))) (q (q (w 0x5fc15249fb82fe 0x27660bf89d8854b 0x2722003c17f000d 0x5fc4e349c982fe) (w 0x288e0bf8a22938f 0x15ba32bc17f0cad 0x12d43c2417f82fe 0x160c2f3456f8962)) (q (w 0x65c37641838306 0x12ac4bd4a6b8ebe 0x149c2a14a9d88ce 0x1b140cb80650a87) (w 0x159c0d6406584a6 0xfe43f441ad8af6 0x3c00a862e8acf 0xd0254fc7710032)))) (q (q (q (w 0x1141b88aa18a6a 0x112c013830b0136 0xef41dd83cf0f3a 0x193c3f3888b0fda) (w 0x2a8e1cf86490c96 0x2a961d880fd07bd 0x94a1b3c3670db5 0x135c28446db832e)) (q (w 0x38e29580e2954f 0x2aa618b80d10795 0xf2c555c02b0671 0x10942884aad862e) (w 0x1234248850a955f 0x2ace0cb81be9563 0x2ad62df85ad0649 0x2ade090809f0245))) (q (q (w 0x1edc55cc4e30f51 0x1efe25587be9577 0x45255ec1030d5d 0x127440f4abf8aba) (w 0x2b0613c84de893b 0x99a312c8a10c49 0x2ac4e448a18362 0x2b1628f8ab09587)) (q (w 0x28be1338a2f04d1 0x11c255ecabd04d9 0x8ec450490d921a 0x12541ec48a18cfe) (w 0xadc5624ac78f16 0x205e29a8816958b 0x1302564c7950f1d 0x3242cd4acb892a))))) (q (q (q (q (w 0x2b361d385ba8b37 0x2406028804f1201 0xc0a028c0511271 0xc0a01bc0370142) (w 0x5cc08d80c9017a 0x24e61d488648143 0x2b2242bc85707bd 0x12342488293053a)) (q (w 0x7840f184709593 0xa5414d857e959f 0x1fc63f882e095a3 0x14f216bc0ef05ad) (w 0x21f2569c233046a 0x150c0314ad58802 0x2b5e0ac82e48a87 0x2b6627283fd09f5))) (q (q (w 0x6e255ec2c31579 0x2bc0714adb8a7a 0x15602a8a6895bb 0x166a534c4af103d) (w 0xb9a2cdc123156e 0x18244b34ab7849a 0x1422570c8a915bf 0x22d40324ae3884a)) (q (w 0x157429f87ed0232 0x1c0426586130c22 0xc344484065923a 0x222c1ff83bf15cb) (w 0x19243258aa30fce 0x159c39f848300ca 0x37c07080dd073e 0x237a032c0b50f56)))) (q (q (q (w 0x11343ee85fb0996 0x1cfe25b87f48907 0x1efa551c3fb096d 0x6cc37b4ae7844a) (w 0x17fc3068a3b08f6 0x11ea574c6490c96 0x17fc3068a3b0366 0x2b1c57487f48367)) (q (w 0x1e2c255849508ce 0x214c3008504958f 0x119c31c863f0c82 0x2ba61618ab88a0b) (w 0x2b143c78ac70f05 0x2b1e3db8ae8958b 0x2ba651d8abb0bf9 0x1ea2562cac50ef5))) (q (q (w 0x193447c84c105b6 0x214c30787a50c36 0x138c25584950c16 0x14640d38abc95d7) (w 0x2bb642987b712ce 0x166a3f7c7ef05cd 0x19b43578073143a 0x1d1a2cdc15302b6)) (q (w 0x65c03287571592 0x28bc45082310e1e 0x7540ac88410586 0x2b1439286f7044a) (w 0x1e0c3c584ab0ef6 0x282c06e870080cb 0x17bc26488530f6e 0x19b6255844d0fba))))))))) (q (q (q (q (q (q (q (q (w 0x3bc13689010361 0xa4c3e282c30d5e 0x166c33683f70a1e 0x149421e80650d1e) (w 0x754248876509be 0x1bdc2468351069a 0x1e2c5628725088e 0x2102032c77b0f06)) (q (w 0x1c3c57081a7157a 0xf343bd81590012 0xd46450870e869b 0x11341fb87430a1d) (w 0x1244576859d0bde 0x137c292877b091a 0xd34347859b088e 0x1e2c11287830956))) (q (q (w 0x2b1439280650dee 0x126424b881e80cb 0x12342488ae2869b 0xfb43b8448d8ee2) (w 0xb0c1a8449180ca 0x12443c787bf0d86 0x1e2c11281d50f06 0x75637b8ac50e4a)) (q (w 0x23e21a8c88f1239 0x12ac3df850505ba 0x1c94112878303aa 0x1dec24a86f7158a) (w 0xfb43c784e30f16 0x93a032c0650ee2 0x2d456141d5832e 0x9d4387886d0c7a)))) (q (q (q (w 0x11ec2608047092e 0x1e0c23384ab1342 0x167c2d188530c42 0x1a3c0ac82e70b3a) (w 0x19426e8ab10526 0x2b1439286f7044a 0x19426e848d0f16 0x9d4387448d8ef6)) (q (w 0x1c943c58065147e 0x1bdc246878f158a 0x2ae440382e0891b 0x9ec246877a8923) (w 0x65c525406580ca 0x69c4b3448d88ce 0x19b6119824e8b37 0x11fa347c4b50a25))) (q (q (w 0x8740df46af8a7a 0x3e431d46c38326 0x11ca31dc3ad0486 0x27d237bc199061a) (w 0xe6c22e4701858a 0x11441fd87b28e1f 0x38429a4725889a 0xa6427e474381be)) (q (w 0x207a3a3c81f09ce 0x1ecc2284757870a 0x9960ac82648ecb 0x179e2c185e70811) (w 0x1dc616382c50af9 0x209a3bdc02f0795 0x69c240478380ce 0x1e2e263847a8903))))) (q (q (q (q (w 0xa8a3c7c4ab123a 0x1af22c9c5310b26 0x80c23d47c5870a 0x8c44fb48278402) (w 0x47e068811e911f 0x14b2450c3830671 0x38408a4901816e 0x14cc3b849f780b6)) (q (w 0x14d419083d2943b 0x27741dd4a4b8e86 0xf9c31443bb8616 0x2ac619f840893bb) (w 0x13f255ec1650d31 0x1840df4ac38942 0x2b263a186bc958b 0x144a571c0470375))) (q (q (w 0x2bbe2878aed89c2 0x1b3a578c4e709f9 0x7840df4af385f2 0x2bde1ad86ce95eb) (w 0x231a57cc1290291 0xacc3914afb8a7a 0x2bfe242848b15fb 0x95211cc5330471)) (q (w 0x2162580c29b033a 0xa7c56142dd85ba 0x2fc03585ec9587 0xc9423b86289607) (w 0x1edc19f83e7050e 0x32c139883e864b 0x2c1e14b8af0960b 0x2c2618e81a9103d)))) (q (q (q (w 0x20aa585c1a90591 0x9a24b1c78f12c6 0x7624f7c4e113de 0x9ac16582cf0312) (w 0x6fa165c06504d2 0x1a4a012c01f004a 0x122431442cf84e6 0xdd425f4b0d8916)) (q (w 0x85c2bd437586e2 0x64414d8254961f 0x30405b8adc9623 0x2c4e06080e295bb) (w 0x18d412a81e30945 0xb4417844a3832e 0x2c5e2598518962b 0x114258cc07f00ad))) (q (q (w 0x9dc08e4b1b86e2 0x10141fe85be963b 0x87e10f8b0e963f 0x2b6a587c4250ed5) (w 0x6ea56dc29b052a 0x15ec10f81fb0a86 0x19b20fdc0c10a5a 0xcec558421f8532)) (q (w 0x14f40fd81b88677 0x2bdc1df41fb8182 0x132c27d466d877a 0x2b8e0208ae29563) (w 0xf4c021803d0375 0xd74262403d95c6 0x18a2021c7b30682 0x6241334ae38492)))))) (q (q (q (q (q (w 0x8cc0fd4af78316 0x76603281d89643 0xaaa156c0650559 0x19415442ab80ca) (w 0x250603289408553 0x14da417c065105d 0x194007453780ca 0x1d2e032874a801f)) (q (w 0x8b2411c0651045 0x19400a422d80ca 0x660328018802b 0x5b24fcc06513f1) (w 0x194518416d80ca 0x239603288e49463 0x53250ac0651429 0x26c071406580ca))) (q (q (w 0x39c2f6409b8182 0x2c8e0078630829b 0x17b2592c2250989 0x23940078b278032) (w 0x18aa594c395071e 0x2cae0078019002a 0x2c8a4cec1631339 0x1302591c019002a)) (q (w 0x642e24b2d8c42 0xd942844b2f801e 0x140e14e85029663 0x93a020c04107a5) (w 0x5459343d38996 0xa6c2be4b27801e 0x2d43834b33852a 0xf4c27f4b358d0e)))) (q (q (q (w 0x62c0c3825c87a7 0x2ce62338472966f 0x2cee34880b50e21 0x1c2459ec0b50d11) (w 0x57c0b98654967f 0x11d624a84749683 0x24660c4891904d5 0x2d0e05e80c90c5d)) (q (w 0x76247bc17511ed 0x50c09f80790252 0xb4c0ec4b45855a 0x1644504b4785aa) (w 0x1972450c11908a2 0x54c0b984510712 0x2d2e58286e29693 0x18b2032c12700c9))) (q (q (w 0xfa25a6c0c301aa 0x5459743e989ca 0x2d3e1868aa0965f 0xd025a8c4af0985) (w 0x264450f874306e2 0xbec08580b308a2 0x2d5641f872896a7 0x18ba032c0e700c9)) (q (w 0x1925abc0f901fe 0x119c1dd4065802e 0x179a5acc5ff0fce 0x2d6e18e891d09d2) (w 0x2d7621884371645 0x174e5a385d303b1 0x13025afc9bb05c1 0x10c445f4b618966))))) (q (q (q (q (w 0xa423586ce96c7 0x11ae1df825306b6 0x1b3e077816b0239 0xf3a460c8c10985) (w 0x22943f6879d16a6 0xb2c29b4b53873e 0x1e3a165c23b1196 0x1774452860f0c9e)) (q (w 0x253628e894c96cb 0x179a3e0c7c111f1 0x12ac4a245e78616 0x22f645e88fe928b) (w 0x2d9e2e380e70d51 0x116a55dcabb0c71 0xd1c1b28465088a 0xd0e0fa85090686))) (q (q (w 0x1782222c9bb16c1 0x76c26049bb957e 0xf5e1eb89f4957f 0x20de185835f106d) (w 0x6224ec49b0939 0x1e7a5b4c4130846 0x1084591479f884a 0xb1c5af4b238822)) (q (w 0x954580819f0cae 0x167c32485d50a7e 0x2d825afc3bf10ba 0x3b40a64b6b8436) (w 0x2b8c2e5414d8d66 0x1f92571c3bf1072 0xb1c0d64b6d863a 0x230e0ad88c2835b)))) (q (q (q (w 0x17b25b7c9310605 0x17a25b8c0f901fe 0x207a5b9c11d017a 0xff440f4b758962) (w 0x12e43fb4b77880a 0x10041cf84e30fea 0x1f9c3db85f10896 0x10041cf83bd0b96)) (q (w 0x55c1c4845296f3 0xb7e16182de88a7 0x2a86190831d1541 0x186c5bdc3890985) (w 0x19b401483be96fb 0x2dfe41887e704a6 0x2e0642987b712c5 0x1f9c1df85e70779))) (q (q (w 0x2d3e1858b4e8bcf 0x133c2658ae316bd 0x2e0e11a8b4f16bf 0xd042bd849716d5) (w 0x14fc36285350a5a 0x291c2ea829b052a 0x452523cb4f077e 0x3842aa85d90082)) (q (w 0xef41868ac88083 0x13125a7c39f077e 0x18745234b6b8436 0x16f22f3cb830bce) (w 0xef4580846b0ee2 0x11ae1df830d0a66 0x161c3d18325079d 0xc343a185b908d6))))))) (q (q (q (q (q (q (w 0x2d41cf83bf077a 0xc9627480e101be 0x2c043628a1d0a2d 0x17542e5853f0f6e) (w 0x38406f80b5064a 0x5541c5432589d2 0x86c259884110be 0x1132235c57d0ee2)) (q (w 0x14fc2f886c51592 0x2d45a785d50fce 0x2dac2be45b982b2 0xefc299829508da) (w 0x2c043628251119a 0x17d429f87e70c42 0xe1422885fb0be2 0x56405a839f0b72))) (q (q (w 0x144a2dcc0e101be 0x2e0c25883850fbe 0xe7c2b385b90996 0x2d40ac87ab01c2) (w 0x16f60ad88b48b73 0x17d61c482291182 0xbc617882071045 0x22b23efc7f90779)) (q (w 0xfdc1dc85110926 0x16ec2748aa08ff3 0x1e743f285d916b2 0x2502411c467073e) (w 0x3744b142f185e2 0x1e8c42987b707a2 0x8d45508350943b 0x13ac5844a478996)))) (q (q (q (w 0x2a5c4ab867c9593 0x147c13d867c9613 0x18dc5b94b599612 0x17bc5a48a8f1102) (w 0x1c9c1cf8721143a 0x2c243e4851f0cfa 0x2bb4286463796b2 0x24ac45283f70c9e)) (q (w 0x12f42254aed8f3a 0x180c2f881bf0c6a 0x17443f385750a7e 0x120c1de810f0baa) (w 0x1922241c197016a 0x124c2898651130a 0xfdc286851109c2 0x2d41cf8aed0906))) (q (q (w 0x20c42ff84a2897b 0x29360ab8a4c930b 0x22d60ab88b50be6 0xffc33687d51121) (w 0xe7c2b387e913a2 0x133c41c47d5816a 0x26ee4dd879c95db 0x18d24f5c9eb0229)) (q (w 0x17542e8853f0c06 0x17fc24986349613 0x17842ec85110a7e 0xe7c49583d107ee) (w 0x128c25984bc9693 0x1d0c29986170afa 0x2b3c57186f70616 0x233412a84cf0466))))) (q (q (q (q (w 0x17542e8853f0c06 0x3840cb84f5073e 0x2b3e05a8b4901be 0x2d3c39384b10979) (w 0x2d2438a84e1159e 0x2c241de44bd816a 0x143424983f7159f 0x2d41cf84bd0da6)) (q (w 0xc7439044bd832e 0x211c1e7879d169e 0x9542c3858f0f46 0xe7c0cb84bd0526) (w 0x18dc05a87150dca 0x12f654b871f152e 0x193c1df87e10c69 0x16c29f87e70bfe))) (q (q (w 0x17842ec88a500be 0x2d41cf83d11376 0xa8c296859495c7 0x18d40f18233061a) (w 0x17fc12a88cd077e 0x1944324853f0fce 0x27ba151c197016a 0x6fa2cac4d709ba)) (q (w 0x2c2408785750976 0xef43f484830baa 0x189a241c197016a 0x144c25f84cb11be) (w 0x2c245a784b1070a 0x12ee5718197016a 0x4ac5a7836f0879 0x163c0a88149108e)))) (q (q (q (w 0xab412a82d50106 0x12ec249850f0526 0xa8c2ca848307ee 0x2b8c06e80e101be) (w 0x1c5427a83cd032e 0x267432e84470d7e 0xe7c3728727116a 0x2a5c31b80b50d3a)) (q (w 0xa8e54b84bd0e3e 0xa4c2f0853f04a9 0x10f60cb8b490f3a 0x8cc29e4483816a) (w 0x214c314849912ce 0x12ee23385cb1612 0x259c28d82331615 0x119c42987b70c52))) (q (q (w 0x9544d58634897b 0x12f42c385fd097f 0xc3425d83bd07ee 0x12ac0cb84671072) (w 0x23342948890897b 0xc2c25e84cb09d2 0x20e418685330b32 0x2d41cf819708ce)) (q (w 0x1c9c24180e101be 0x18dc38a86e50e42 0x1c7c54b82a30f92 0x7b437e42a3952e) (w 0x2762241ca970546 0x26a44c8805b070a 0xe7c08b8a0b08a2 0x17bc2f0855d0166)))))) (q (q (q (q (q (w 0x2d5225ec79d0f46 0x146e27a80a904ea 0x4ac28781f70281 0xe441cb89a309da) (w 0x24401888ce8283 0x30c2f4807f0282 0x24ac1fb891b01aa 0x1c9c45a865d0d3a)) (q (w 0x1b944dd815300b2 0x18dc28d87ab057a 0xa8c37e84830f92 0x2a743904141952e) (w 0x9ac16181a70e3e 0x37413a823b11a2 0xa8c37e87270282 0x2a5c3914141952e))) (q (q (w 0xf2436241418282 0xdd455a41f7816e 0xdd60b48b148547 0x2dc1868aed03ed) (w 0xf262f8844a83ef 0x120e42987b70f1d 0x17fc1de89930c69 0x2bda28dc8310fce)) (q (w 0x231412a452985a2 0x1ad458d8b4e8b2b 0x211c3f683cf13b6 0x161c2c787a30f6e) (w 0x65c05a82550f56 0x1fa22ccc159073e 0x128a31bc0b502b2 0x14fc3018a4b0c2e)))) (q (q (q (w 0x1f7c2ea85d1046a 0x20e4185830d077a 0x2d41cf819708ce 0x124c3018a3a8947) (w 0x65c12a86d30b1a 0x15c401e80e28d8b 0x163418682350f46 0x10f441c8a590b0e)) (q (w 0x3040cb839f04aa 0x204a369c1410b32 0x374087826f0586 0x6fc0dc81a7087a) (w 0x8cc4e7853313f6 0x15c43018041046a 0x20c417c830d14b2 0x20e426b84e10b1a))) (q (q (w 0x65c23386c504aa 0x2d40a08293073e 0xffc2ec8ae48f93 0x146c41c856701c2) (w 0x2d40ac87ab0c6e 0x119c0cb8141073e 0x204e4e18a3a8c6f 0x1f7c2c683f90c06)) (q (w 0xa540fd823504a6 0x20e4185830d0536 0x28ea0fdc467032e 0x1f7c30183f7109e) (w 0x1b4c12a84cb0b1a 0x182c05d879303f6 0x146c21e856d0bb2 0x119c0cb84f5073e))))) (q (q (q (q (w 0x2ea31bc1410c6e 0x26e04d804514e2 0x14cc29e89fb1219 0x2c444668295046a) (w 0x28ec303853f04aa 0x128c1fb85110926 0x119c41c830d09ea 0x15b40cb85d9007a)) (q (w 0x128e1cf81410a36 0x14f429989fb15c1 0xa5407080df096e 0x16643d585670536) (w 0x20e4185830d02b2 0x1b4e233839f032e 0x18d41de83f91385 0x15b441887e70bfe))) (q (q (w 0xf3c3c9804503f6 0x65c41c830b09ea 0x50414d8467073e 0x2ec11a852683f7) (w 0x261430782530c2a 0x17842ec85dd0a7e 0x18a05dc467032e 0x1b0c173806382b6)) (q (w 0x1af44e189c50a8e 0x29643ef8a3b09d2 0x8d42b886030b3e 0x954071858d1062) (w 0xf3c3c981fb008a 0xc2c18684f50176 0x119c1cf81971072 0x270a05dc1410da6)))) (q (q (q (w 0x18d414a84b716da 0x14fc2ff82551622 0x24ac2f085d907f2 0x20e418580bb0f3a) (w 0x65c0a084f5073e 0x106428740bb88ce 0x8cc35740e389da 0xb1425b41fb846a)) (q (w 0x197a30ac5170a26 0x2b3a31ac53f1622 0xb743f446af873e 0xe7c1de85cb0f6e) (w 0x6fc01f854285bb 0x17840ad8575118e 0x65c06083cf0fd6 0x175c1e846c3844a))) (q (q (w 0x205c02380451152 0x11e06082250d86 0x14fc12a82dd0fbd 0xb761cf83bd0baa) (w 0x247424182871591 0x1df43bb84ab070e 0x276c22582dd032e 0x172c3db853b05f6)) (q (w 0x14fc58887e70be2 0x5041cf83bd0baa 0x132c11a84ba8da7 0x65c0fb87df0956) (w 0x1dac399876f0eda 0xe7c1de86d30ee6 0x1b4e07788728977 0x1826454860908fd)))))))) (q (q (q (q (q (q (q (w 0x1a423f5c9570d15 0x175c0df484f92ae 0xc8404d85430f3a 0x89425586c30bea) (w 0xe7c3f58467109e 0x2d406080af016e 0x255c59a409b832e 0x50404dc09b0baf)) (q (w 0x23164ab8b3e90e7 0x12ee1fb84bb10e6 0x15743f389d10cd9 0x1e12336c6510c92) (w 0x18de3c487450c6e 0xf3c4b4891d0545 0x187432486b5007a 0x146c584856d0bb2))) (q (q (w 0xffc1fc8637044a 0xa8e0cb8141073e 0x146c31bc61d0981 0x1dcc3b682250956) (w 0x124c27086af0546 0x5041cf85110a1a 0x130c2b7834c8547 0x112416282c7164a)) (q (w 0x213c112886d05c2 0x1edc1fc859913b6 0x167c2c686210b0e 0x211c1de86b51062) (w 0xe7c0cb82550b1e 0x1db45ad89a08b33 0xc2c2cc87730ede 0x211c35a83bd077e)))) (q (q (q (w 0x161c2c788530f6e 0x65c151829304aa 0xa8e0a084f5073e 0x143424984e1055d) (w 0x14fc32f42af8a22 0x24ac2ea8191008a 0xe7c1de82dd0a76 0xa418c8894808b)) (q (w 0x15d442e87a3037e 0x189c30e861b00b2 0xdac1b284c10122 0x1de428481f50926) (w 0x17d433382250e6e 0xdae3be81410956 0xd4432883210c69 0xfe41b584e10a26))) (q (q (w 0x7e4041804507fe 0x5841578293055a 0x12ac2fa86a90cce 0x1df43b58777044a) (w 0xa8c3bc86d10e6e 0x11625d8141073e 0x5fc2ba87a30079 0x1fe435e86070bfa)) (q (w 0xabc24384b1008e 0x30405780b7073e 0x5041128197016a 0x12c431284c283f3) (w 0x11e1128047070a 0x8940fc84ab055d 0x16f42a141f98282 0x17642f8803d037e))))) (q (q (q (q (w 0x7e4149863d0ada 0x30405780b7073e 0x5041128197016a 0x26c1dc884f0bae) (w 0x1144628141016a 0x59423240458976 0x15a42db838a8137 0xef41ab80610962)) (q (w 0x231c0df84c1035e 0x1045848b61164a 0x146c249856d0c3a 0x504112839f0a22) (w 0x43c21e4041832e 0x9542c68571037e 0x894020829310da 0x128a020c1970282))) (q (q (w 0x1d143c2884f0f92 0x124c31b41f98f12 0x2a82151c5110a36 0x8d44d08287139e) (w 0x296442987b70c06 0x95427085870b1a 0xc2c15182930d8a 0x12ac41c82f9061a)) (q (w 0x8940cb839f08ce 0x13b459542a38282 0x5dc1a189470302 0xa8c02083438d16) (w 0x109422383cd03f2 0x251c21888328083 0x1aa40b2879f0782 0x106022804103f3)))) (q (q (q (w 0x28ea151c4250685 0x8cc1eb4343927a 0x142429e877109c2 0xd0c24284930932) (w 0x12ac57081ab0a66 0x65c427822508ce 0x109415181f90182 0x2dc0a0839f079a)) (q (w 0x11402080b5015e 0x16e44ab86788083 0x50437886e70dea 0x10c459740458df2) (w 0x5943cf89470302 0x1143778699084a 0x19144e740418082 0xbfc41c404593b6))) (q (q (w 0x65c02285b905f2 0x2ec3c241f9873e 0x2ee3be87890e8a 0x24742aa84cb16fd) (w 0x1cdc3bb866d0faa 0xe7c05d81f90ef2 0x5643d580df01c2 0xb1410641f98282)) (q (w 0x1e8c51186030632 0x291c12985870b1a 0xd0c18681a90932 0x119c255883915c2) (w 0xffc0228225073e 0xa8e0cb82dd07f2 0x188c54780bd0c55 0x3bc16ec27b023a)))))) (q (q (q (q (q (w 0xbfe34586ab02be 0x7e405d80c10546 0x3bc09042a38282 0x2d04039831984f6) (w 0x12ac2fa86a90cce 0x2ec15186890eee 0x1f8205dc14103f2 0x172c5af853f0f6e)) (q (w 0x1abc3ef81f70baa 0x7de0cb839f077a 0x7e6030815513d9 0x17242f5833b08d5) (w 0x37c07087430a66 0x279c2c583be8547 0x14fc580436b861a 0xf3c11985e10546))) (q (q (w 0x179c40b833d064a 0x1d0c0fb85eb0676 0x13d457180e101be 0x8941b5876f0e66) (w 0xa8e1cf81410ee6 0xe2c24c877110bd 0x17ac41b83430676 0x12ac0fb85330b92)) (q (w 0x38406f874308ce 0x7e41b58ae30546 0x1dbc39984f5073e 0x1dcc0cb8141044a) (w 0x94c11a8b2083ef 0x126450e856b0b0e 0x2b841a1830d0356 0x1db423384ab1072)))) (q (q (q (w 0x65c0fb868704f6 0x1dcc3b5876f044a 0x14740a0839f0176 0x9ec4c040bb8082) (w 0x1ac4151c15f03ef 0xcee0548b3b064b 0xf4425888890bb9 0x5fc56e86bd0f66)) (q (w 0xfe405a80c1073e 0x15b42ec803c82ff 0x15d4445803c8717 0x2dd201ec6510c96) (w 0x131c01e85130966 0x18f4239829b052a 0xfe40bf838b0bfe 0x8941cf83b907fe))) (q (q (w 0x2d40608197008a 0x208c119857c807b 0x14cc56e81a90932 0x12ac1908ae10686) (w 0x11401e80470d86 0x30405780b7073e 0xf61128197016a 0x2cd4353884d03ed)) (q (w 0x14740a0833b007a 0x1b4c333403d8152 0x1ddc25585f50d52 0xf43be876b167e) (w 0x14740a080bb0152 0x1bd42dc403d8082 0x1bbc37886f90dce 0x17d443040458282))))) (q (q (q (q (w 0x19e413d86f30956 0x50437786f9008a 0xf6020851d007a 0x106070805b1375) (w 0x1160d583210bbd 0x1f12023c57f0ec9 0x274422684510e86 0x16942ab87ed0226)) (q (w 0x16c08b40bb8b42 0xabc25886bc82ff 0x1fa41b583f70e86 0xb9c14987ab073e) (w 0x50411281590176 0x1c4437f870d0e12 0xf5e4ab867a8677 0x2bd43b8433b8676))) (q (q (w 0x43417282e70a66 0x12f42d2857301c2 0x5645a980ad0166 0x10f60a0822509ea) (w 0x1bfc386833b07ae 0x1094157433b8e22 0xf5e0a082250526 0x1dc42d184991659)) (q (w 0x2d72235c84105ce 0x14ca251c45f128e 0x54c473846b01be 0xdac1eb84250946) (w 0x1c3433d87090d36 0x50402282250dfe 0x2a641cf86e30e16 0x2c8c251436b8e0e)))) (q (q (q (w 0x128c34d43d78782 0xabc149846b02a6 0x2cc21287090a66 0x1bfc386867b015a) (w 0x11454c86e3044a 0x1b8c3858141073e 0xcec383872d06d6 0x11601e86e30e22)) (q (w 0x186c02f87a31121 0x78c0f084c113da 0x1fa41ff83f9054a 0xb14163872d0e16) (w 0x10405d82e505ce 0x1c3427a839f02b2 0x1c440a082250dfe 0xc6205dc51d0e0e))) (q (q (w 0x196c0b3c07302ce 0x19ec396869b0bea 0x1c1c38881410176 0x1b4c32d40bb8a3a) (w 0x19ec39685f50d36 0x1c3405d80a9087a 0x1c1c38881410dfe 0xf437180450a3a)) (q (w 0x116119881e807b 0x2ee284836503e9 0x2d1c0ec82411221 0x276c40d896883c3) (w 0xd9610d8b328677 0xdb21b5c4ad14d1 0x93456d443d80f6 0x20c442c8250849b))))))) (q (q (q (q (q (q (w 0xb842ce859f0f6e 0x128e17e88b288d7 0x150a25dc1df138d 0xbec40b44bd8182) (w 0x14ee0c589188a37 0x22522a1c0b515b9 0x121424e456985f2 0xd36242834c893b)) (q (w 0xdaa2b9c2fb1541 0x2cdc29b436b890e 0x159e1d285668a6f 0x10a2c5c4d713dd) (w 0x273c106404385f2 0x96012824c841b 0x192126c4a311f9 0x25a40214065817a))) (q (q (w 0x11441b8851a8087 0x222c3f689d111ba 0x1944325864f0aba 0xe0c049866a8947) (w 0x237450f84510ae6 0x157444587ed13a2 0x1944325864f0946 0x38c1da84db0b16)) (q (w 0x274c01881e703e2 0x13c02583cd08d2 0x56446882c310aa 0xedc00882bd116e) (w 0x8ec13581b10282 0xb0c35c827512ca 0x1eac06e80df11a2 0xc60a081590082)))) (q (q (q (w 0xce2020cb050d15 0x2d3418480691262 0x20fc1df86530706 0x172c30d85f51506) (w 0xe7c3488a1d0956 0x2c140a0823b04ea 0x1db2018c0310082 0x2b7c0dc404187da)) (q (w 0x22dc135818f034e 0x8ec45582bd16ae 0x1a9c3b582250956 0x10413a83ed0ee6) (w 0xf40a082750062 0x1bc454e86f28063 0x9ac46881a70586 0x1bbc0ac87ab01ba))) (q (q (w 0x1be413a823b07da 0x2d2c33c40418282 0xf412380310082 0x1062ba88928063) (w 0x472049c15f0d61 0x21340778a8f1686 0x251c5b140e38d4e 0x10940b2879f0302)) (q (w 0x142c0f582f48283 0x7c62b9847e83d7 0x174a1dac1e30981 0x94a23fcb4712be) (w 0x9d441f44a3832a 0xc601e80310152 0x118201ec06d0235 0x12cc420406d8726))))) (q (q (q (q (w 0x142e3c587a888c3 0x15fa28dc3211625 0x29fa2c5c2210436 0xb0c28c4599871e) (w 0x16f65a6883e8b73 0x23aa156c2ad0a1d 0x17fc25f45c9832e 0x44a25fc1971062)) (q (w 0x1ecc2fb45d38f5a 0x175e4318ad68bab 0x8d406f89e904a5 0x2ccc4228b108bbb) (w 0x175c29982c70ee2 0x17c02d81590bba 0x1dc4230857c8baf 0xe9c06f85d288c3))) (q (q (w 0x118414a846a8ba7 0x175c0c885330ee2 0x174c112805b00be 0xa6c230446b82b2) (w 0x67c32b4461852a 0x11822ebcb0104aa 0x20c44bc446186ca 0x6ba2f3c6370bbf)) (q (w 0x8040e38565007e 0x7d201fc2950536 0xa1c02341af89da 0x20c43db85fb1622) (w 0xb1c2aa85530aba 0x11ac4208119058a 0x1142023c22502b2 0xeb441642019182)))) (q (q (q (w 0xd41e5446b818a 0xb8c1b282e4806b 0x35c0a143658ee2 0x2854048456580ee) (w 0x25a0a3c12b028e 0x17ae042815106f2 0x2a9a2fbc2210ee1 0x135e26b84d90e6a)) (q (w 0x51e03b8165028d 0xb9a2ebcb330bad 0x14ea2fbc2e30bee 0x8c23945298a52) (w 0x17dc0e08b328a77 0x8cc128436586ca 0x18d606288ee8bef 0xa6c12a81db05cd))) (q (q (w 0x195e05487168c6f 0x5fa336c17d05e1 0xeac44e417f81c2 0x19b2357c42b09da) (w 0x6fa290c2b70a42 0x15c42d2866d956e 0x1ad608b85590ab6 0x27ea290c4250a41)) (q (w 0x1ae617382e3058a 0x19b62d385750cd9 0xbe019802f0121 0x2e21d2c3a507a1) (w 0x152e06085270a96 0x14ca361c1611689 0x8a432c46c5846a 0x1fc04846d3844a)))))) (q (q (q (q (q (w 0x18f454d82548123 0x6fc43f82548e6b 0x75444788a88ecb 0x1ea63f881d48f17) (w 0x1eb620a83ab0785 0x20c43d187af04a1 0x1f1608985550aa6 0x5423e4c4cd079d)) (q (w 0x20c2f5814907e6 0xd4c1d584da87e7 0xf3a0c6c18b031a 0x165408c45eb89a2) (w 0x1f5618488ac8b2b 0x9523efc4d50785 0x135443247e194aa 0x1fe61a983048fe3))) (q (q (w 0x11940fa83370fe1 0x296a0fac41d128e 0x12fc0cb822700c2 0x205e10a82e48fe3) (w 0xf1408d83ad1431 0x39c18048239552 0x2aa441183cb01da 0x20de066842b01cf)) (q (w 0x208e0af80cd1045 0x161240bc2c7102d 0x132450e483f850e 0x10ac4114845923a) (w 0x1afe34e80ef0d7e 0x1aea3efc7df0a19 0x25842e2425984b2 0x5b2427c161134a)))) (q (q (q (w 0x17c3a148558482 0x218602f88ec90b3 0x218e256831d0fa1 0x21ce1cb8391165d) (w 0x1b7441bc15f106d 0x9cc29b487f8d62 0xa1e255828684e7 0x222605880ab0a69)) (q (w 0x14ea422c7b71089 0xc120cfc8ed033e 0x131c48e453b801e 0x38419083d4911f) (w 0xe9e1d388e09123 0x1aaa387c17b0e1d 0x2b1236ac6d5106e 0x195c25f4893844e))) (q (q (w 0x244c12f4657883a 0x13ac106425f8a1e 0x1e541b4825e841b 0x265c1e584d509b2) (w 0x97e21580d9057a 0x4721b4c63d1005 0x1244df44eb84f6 0xd9c254463d8246)) (q (w 0x170c038811e86cf 0x170a038c2690486 0x47e00a800f0032 0xfdc2008a870ea9) (w 0x1e5657e870c8953 0x48405e8a170b85 0x1c8c0bb8b1d0c46 0x3dc24584850566))))) (q (q (q (q (w 0x25a411286f49007 0x16e413648958f12 0x227624385188b73 0x234438688a90ef1) (w 0x16e40d3889d0586 0x15d43db86f5044a 0x1e2444a86270c36 0x3dc243840b0e46)) (q (w 0x65c4db440b84f6 0x1d543c4860b0ede 0x1c423e84590ef2 0x170c3c086230dea) (w 0xf7c1f080550636 0x1c3426c824309be 0x122424388d104d2 0x1c60d3827b01ee))) (q (q (w 0x121c244897b0f01 0x1e3403882c3034e 0x12a43b740718816 0x19243d284fb1006) (w 0x9ac11d870d0b72 0x9ec205878d00e2 0x3dc243848b090a 0x102e08186ac80e3)) (q (w 0x1e0222cc7630f76 0x102c1f1447d88f2 0x1224243847c8817 0x11f631c88530636) (w 0x12a6245848509f6 0x1c3226fc17d1481 0x16e61498923053a 0x1c8c2dc847d1365)))) (q (q (q (w 0x1e3425483f709be 0x137e2918ac08953 0x1e52205c4a90815 0x215c13a827908fa) (w 0x170c08281f307c6 0x2a9424584850816 0x47a0f9c7630f1a 0x47a205c4110842)) (q (w 0x47e26a83af1662 0x116c08f833107b9 0x11640f9840b0a3a 0x10d4356411f8ec6) (w 0x1bd208fc763023e 0x7ce3b7868d0012 0x276a1d7c2791315 0xcc44d2440b94c2))) (q (q (w 0x1541f085c3045a 0x9b426c82430482 0x40c13c82d1075e 0x564356866b0e46) (w 0x15636b815302ae 0x1e02210c2251039 0x1224243831b0816 0x1e944838a428817)) (q (w 0x276c3cb86490eaa 0xaec1f085c301ba 0x102c493848b090a 0x10043fb445980aa) (w 0xe741d48755016a 0x1166245848508b2 0x1d5405a88d31141 0x19442ae839d0752)))))))))) (q (q (q (q (w 0x193c3f686490fce 0x121e05a811288fb 0x3c1e383791555 0x1d5453983170f5a) (w 0xf742e180dd090e 0x157423e82bb07c2 0x11643c689db0ca2 0x1c342058055124e)) (q (w 0x1a3408f876f03e6 0x113a02ac76300e2 0x2c7c2a540718f66 0x117208fc0c10a5a) (w 0x8f20f9c431081e 0x2b4c127440b8f92 0x13b405d440f8372 0x195205dc41108b6))) (q (q (w 0xc4382441182aa 0x17fc4ea444f8e06 0x11f63a086da88b3 0xbda1b9c43306e5) (w 0x24e2244c9fd0062 0x5400c83530602 0xbde1cc8a1505ee 0x2ea1a9c43314a5)) (q (w 0x10d43cf44a9885e 0x142649685088a97 0xc022dcc4b10a31 0x44a2e1c10501fa) (w 0x1e2200fc117003e 0x6cc325466b92d2 0x2a3425583d90c92 0x1ab624a81b388ce)))) (q (q (w 0x12923a0c0730cb5 0x24a2252c57f0c2e 0x24141654617870e 0x91c414827b0d8e) (w 0x54c43b86608f2b 0x1e5e42f88410712 0x13040c883870949 0x15ac30d81b91506)) (q (w 0x9b40d3848315c2 0x1e5c16182c5058e 0x1c644a982250eaa 0x1d6c54c8a970e9e) (w 0x1d4c3ca870304f6 0x255a0dcc6eb0eb2 0x1e5e27a82d90a4a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25389877416323669033009156),(4,815204864639705113),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,1261025489527685125),(18,402911936794586907784554544737503779397650),(23,7674732831760427630725),(24,16979255381),(26,990909029164556421),(27,7342691439533838475398),(30,5903647236803349586053),(31,262474118335261281219997130761),(32,1950150451093905444),(33,1010270297401675909507230244912),(34,2150158270771006118239079124811820),(35,153825908883381832729968018217006952292372),(36,828750302635262087),(40,828754151395762311),(42,876630),(49,653661659592031801468912713732),(50,8191345248616664211603),(54,77379554490089513927573649),(55,959381083127947397),(56,8276094662233603991440655548694560),(72,62870046294216368882516103),(73,10805780592),(74,7674638256168252850309),(77,1153045214430625951),(78,12544200348019135275027),(80,60150036960040899428024454),(93,1153060607929073883),(96,548888),(99,886461785994385625646570528800),(113,123157651595360),(115,66498779121451116113633428),(143,2535563671855190409825249164050436),(150,1126021967399051411),(160,9445872500150744842264),(162,24025817155),(163,68007944116079295816859781),(166,1134991228871409788),(179,10671562897),(182,477902286077402023408285507729),(191,10330568516987066195975),(192,1153045214430617760),(193,2515281262251981731508037960171586),(194,1126004373065261215),(198,1126017018657079459),(207,881497936505247464562423439365),(208,10773348923201055662084),(209,101167217877125),(210,6936804533563573829764),(214,262462935697620342260434788358),(215,1153060607593504972),(216,11678310534),(217,4612194984565821710377),(220,954847243709415508),(222,1950085029682266120),(227,1769972931565568044),(231,37783101291024319976439840),(234,11363649245956354228265),(236,102266259734690),(240,783720904035393689),(242,130870204740245898366582796),(244,57128128270896396512624776),(245,633901773896496203337901211808),(246,2097333),(248,59485103001838242485684987619474292740),(249,8302021238599640678559),(250,1153060607929000096),(251,87971601784980),(252,19646815640836177815306257),(253,487301963791058876397327453678848872620036),(255,1468220762757849127),(256,4169459609949052469280),(262,59153140828614983371089976507165425700),(264,8781442908838572581009),(271,1387177408666705956),(278,869296994543485073),(284,19949416080169151068422148),(286,1612345298024800335),(287,103366442524819),(294,462804790350093481308189430282135533568004),(300,103366442377268),(303,16980287669),(304,84122639843368),(306,96718677692073663508422681),(313,864790644526334100),(318,108211847827261846859669536),(322,32038858743756181790359570),(323,210014305050715),(325,9298023808193998979227),(326,1135045109437890741),(328,9224227824150620029087),(337,10671562900),(338,37480611392548597437677612),(339,12544240884268098854917),(340,106115557081250),(341,103915996954786),(342,9335178530961013194914),(343,77380587498732843913035824),(345,14020088513050138124341),(346,8302025743298779676831),(349,14430126215),(351,13134545706772720951337),(352,11806208974137992675345),(357,828761848111349908),(359,1135008823070654488),(363,7084410014099555164311),(366,87971199107174),(367,11806776430441095626784),(375,549474892828344352),(376,633901772789642016570379354272),(379,626465669999504546960073957460),(383,835608),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(391,1459212463857246212),(392,1459221259950268420),(396,87971601784968),(401,1468220762757849094),(402,10268868720),(407,563010433071095840),(410,711647912471830561),(413,7584178224),(416,15053020595190753755202),(417,34156213174254881670037540),(418,923326993851793540),(420,932334193106534532),(421,123160269340830),(422,279807395833728110513388732462),(423,986377388634980484),(424,4501514517373711433798),(425,9445746393866841620625),(432,1153060607123661005),(433,66498779207020608142491780),(434,122113314206249757130006560),(435,9445872506750365040812),(436,250084442072927238925756735520),(437,279808000370424893023302664236),(441,1153045214095073440),(442,9445602263833815277721),(453,15348082927576656674823),(454,1513271053555212304),(466,188022595969046),(467,188022327025683),(471,106114818760854),(474,13577312605485356417069),(477,107606942186589563183054925),(480,1153045213557817503),(484,228704928890960),(489,114859316620739711664037924),(491,77380587521246447157895220),(492,563012083076882480),(493,138555311235258),(500,15385147558010829815834),(502,16980385976),(505,37222724788103240020365959704943403144),(517,108211478892374324280942662),(519,3434717672510510550702773716087641512719187972),(520,711647910324084761),(528,279807698323495988993156718633),(531,139102516822221),(542,8707854109071898083473),(543,123709488013447),(544,711652310518341665),(545,118210788761747),(546,14094969864054763257903),(551,1139528367697461300),(553,12987016787981905371153),(556,1878060425154437188),(560,122105677222655503727239200),(564,227),(565,16980287635),(567,34156213174253781957345348),(570,13134644792563807584292),(574,267425577478387965482737369108),(575,67101729398244386517729425),(576,1612380483202375750),(577,227056735281190),(579,10330559516384881221654),(580,9335034403677772824780),(582,107599010140683813456879657),(583,1896106156053831718),(584,37783101291024319976538160),(590,309519165997544756919495245870),(591,4612235513113774497824),(593,11363433067675876753413),(594,307042076882518952194490089516),(596,1153060607929049303),(603,33551491928950896100589612),(605,37480832969660160073408558),(606,885524789128048197636),(607,1032519373351505834276999733268),(617,1927607717301207090),(619,1153060607593455795),(623,1843393),(629,87971199107220),(633,138555311210682),(640,1711436585126035516),(641,14020088505352482988085),(642,115154353777909426801123369),(644,77380587570808036982833302),(645,115465624150921100168511526),(653,31133049908314295937155076),(656,1139534413736378530),(659,1751936540138848260),(660,963876435478732952),(661,1769950938648330244),(662,1787965337157812228),(663,4612100396326377136148),(664,1751958533056086060),(665,1823994134176776196),(666,1842008532686258180),(667,864792295672823956),(668,15385147558008749203476),(669,65894242622850079749456006),(670,2150190453584585897409895756611588),(671,3547445),(672,4612122915425703477313),(673,382835106928304134),(675,3350793),(677,1153060607929016479),(678,120960574963893),(679,3350805),(683,3449113),(685,3514649),(686,3547417),(687,3318043),(689,3350821),(690,8117526762517664243845),(691,3579078225700204052500),(692,32040223973969267557703684),(695,909391),(696,3481897),(697,262474421489161483201370275844),(698,3547433),(699,14942367147398458343440),(700,14352044320389790793794),(701,1783483730447679532),(702,1819512527466643500),(703,1842030525603495980),(704,14499618272979467206722),(705,14794766178158820032578),(706,14942340130748496445506),(708,137454121820307),(709,15089945617330784911409),(712,14056905428455328612372),(713,37480611406061045989883948),(714,18135842811238431282331656),(716,1013430876330262687),(717,1612380483202375781),(723,3547457),(724,3252549),(726,3252551),(727,3318085),(730,3318087),(731,3318097),(732,210014304854078),(733,1878068121400131634),(734,9334881263144473247768),(735,14610298737421724516418),(736,3318109),(737,968382232652865668),(738,80273342496808),(739,80273342496868),(740,250079908047615781915729231880),(742,2941269),(743,1531274456545517588),(745,391830761445163027),(746,1062275868309898563590482837536),(747,67132261031769992436841700808414363654),(749,1711436585461653596),(750,26296092093637178211598355),(751,15385071001762416369684),(753,954843394345042004),(755,279807698323486957053413761044),(756,864771401797632064),(757,188022327394355),(758,1134987379439861884),(761,2892057),(762,508967237542486033),(763,1387141674538803220),(764,80273342496880),(767,3416421),(768,3449189),(769,3481957),(772,255046177085610725577148669990),(774,3449191),(775,3481959),(778,945823066051963421149261996076),(779,13577312605488041173069),(780,963850593599782998),(783,34156213174254881468710950),(784,3481969),(785,828750302635278469),(786,202866405638224),(788,1860053722890649650),(789,80273342496870),(790,684627416702812184),(791,1008886589873487968),(792,810728206269186100),(793,37783101318059662709923844),(794,8117526762517664358547),(795,96725429056282854917668884),(797,14295490707),(798,59546385738499674921386024),(802,3137893),(803,197370525392999),(811,1032519373351528413851009065001),(815,51177427936563469212387987541813526534),(821,24696938544),(822,1072075721021279122924192833544),(826,4612122914324513988628),(831,12752167047),(832,828761849185075337),(839,210014909030479),(842,1013406683920212101),(848,86871217586308),(854,563012082741321769),(855,1139532766214004895),(858,1318487860390145440384238368235528),(860,122113314174702019414401056),(862,123314344747336099095494722),(863,1139527816599248960),(865,76472675441733133778714769),(866,14942159966420623998980),(869,10920936384940078211079),(871,1013411081899679892),(873,79172421034033),(874,139102516355174),(876,15385147560759206117436),(877,11363649242107862130708),(879,1153045214430232721),(884,4612194980714644938793),(891,13134536697925339521029),(896,210014103412795),(903,123709958094993),(907,1153060607929000084),(914,1010265462141191375150966652960),(918,12080504884),(920,30528992813381748808515604),(922,8458527442285725207711897794977828),(924,689133765847490600),(926,1914089222039158820),(927,945823972746328132121142968364),(928,810732054760554512),(929,15089828501747556081668),(931,517249969098023311461261407400700556984364),(933,77378373745326614956474513),(939,18777495616067495222851165422361100332),(946,18135842865286575351300104),(952,1819512527936544812),(957,990909025943101573),(961,716156463324733575),(965,6247715075857482345512043612078121),(967,1720571877821046822),(969,1540287703248683087),(970,116560380502100),(971,123155570991169),(972,154487222870038),(973,25636610110),(974,188022327517206),(976,11363577188362718978073),(977,3383639),(978,3416445),(979,4612235510914415558688),(980,250083535267882063511752671273),(981,3210116292387652419604),(982,139102919499972),(983,188022327238678),(984,138003474981012),(985,123314603042287727034376258),(986,12544348973408069525524),(987,3383679),(988,3137917),(989,123709488226454),(990,117112082432133),(991,4612194981816908103728),(992,13614260143428863828028),(993,37783433377478385121067088),(994,26296350424615403810635796),(995,27918188606),(997,141295566454848),(998,8301863582922177691784),(999,7121271962204766388360),(1000,1612349146651205702),(1001,20771479608898340437291402634765606944),(1002,13134969048988199067689),(1003,3121473),(1004,101709120864280),(1005,188572754477088),(1006,549499634189041696),(1007,9445872497405590012092),(1008,1607818055877165076),(1009,3121461),(1010,4058747620859629322262),(1011,3416405),(1012,3579082728200118468628),(1013,17180704792),(1014,3514721),(1015,3579082717203525926944),(1016,42540427859474804971991535024592814097),(1017,1878030185027371028),(1018,25636610158),(1019,37783433354950489835978772),(1020,65894242622850078675615876),(1021,1013428127752511638),(1022,1720563081526566934),(1023,990909030104211589),(1024,101715093651496),(1026,123709487833223),(1027,3137857),(1028,1855518784765689888),(1029,4612194981816639914016),(1030,4612194981816908087334),(1031,7010478905023045746830),(1032,1445688469291827220),(1033,484582695801235959953653036336204828999716),(1034,120960574922900),(1035,1441187618040913952),(1036,25636487219),(1037,3137905),(1039,262470492037476332793191841836),(1040,15385147566807594008612),(1041,8117526748223946039446),(1042,10805780520),(1043,1612345298024652847),(1045,210014305050686),(1046,139102516822164),(1047,105015844151461),(1048,3416373),(1049,119860593524836),(1050,25692699239112873404039188),(1051,1139527814586032281),(1052,30528992889958886600376340),(1053,118211594150023),(1054,14295867539),(1055,122417833043907756398575682),(1056,495431697299800096),(1057,4169428067158266871840),(1058,1860087808757915735),(1059,3514709),(1060,9297843613625530097688),(1061,118210789007510),(1062,10805780576),(1063,7674638255618564169768),(1064,1013428126947205270),(1065,3383655),(1066,477902286077393013460251697297),(1067,999917327125627030),(1068,123615875086324775648419849),(1069,123710025162792),(1070,15384967400829514850324),(1072,10330415394599735599109),(1073,13208377720165559361615),(1074,1139534415078768836),(1075,12349366422),(1076,3121509),(1077,37783433282875301464145940),(1078,279804976653788186213557207060),(1079,1017935026519163058),(1080,14295867540),(1081,119860794368040),(1082,208915598639164),(1084,716156463525953576),(1085,12415565848),(1086,4612100396326712680473),(1087,139102516355184),(1088,101165808427141),(1089,2629929),(1090,554661822473859659052858130574),(1091,14020088513049064480837),(1092,15089733919008555704326),(1093,3449175),(1094,3137879),(1095,210014305050723),(1096,1540287703248216071),(1097,10920981420936351916049),(1099,940942028867029695485570416676),(1100,12148048020),(1101,139102919516319),(1103,549492487027671072),(1105,210562987032656),(1106,3514711),(1107,139100570427539),(1108,10920927384338698674214),(1109,139100570427525),(1111,37783433354935644281241632),(1112,14020088513050473668653),(1114,4169401032363879858193),(1115,103366442524836),(1116,8117414171977224282252),(1117,58035080732369272485249049),(1118,940942028867029695485570678852),(1119,981897982155882520),(1121,4169450602750603173905),(1123,89464680070542517336350758),(1124,846777897163571333),(1125,828761849185280148),(1126,11363577184513824161817),(1127,12617949348),(1128,12752167062),(1130,1265558230038773780),(1131,1337586683192983560),(1132,1265559329550417942),(1133,138550881255488),(1137,117660697501782),(1138,123709689569415),(1139,19647258394216945212899348),(1140,117660160016448),(1144,1711436584052031539),(1145,12416393268),(1146,138549270880380),(1147,10805780544),(1148,14020088513050473963580),(1149,8117553784115428581524),(1151,14020088513050473963612),(1152,119989023840511190087385094),(1153,122060220833942),(1154,116558501437524),(1156,14020088513050473570349),(1157,120960574455877),(1158,32644723813277031559643172),(1159,1441240395807178812),(1160,104465551319193),(1162,968375085693083796),(1163,1020100375804530819952653279273),(1166,210014909112423),(1167,15101075637),(1168,105565935476894),(1169,12617949317),(1170,6789217058628868120709),(1171,14430027923),(1173,414379000178327572),(1174,138003139313814),(1175,9445746393866908729503),(1176,109413756452999),(1177,968389380955062425),(1178,950360687317794950),(1179,4612194981816907989030),(1181,6789217068524942598277),(1183,119860593524848),(1184,9445602261634255175840),(1185,1657386792527913008),(1186,1612356294147891270),(1187,1153060607928934560),(1188,1153045213625295008),(1189,1153045214363574432),(1190,139104999973052),(1191,11806425149670160670752),(1192,846777897163235461),(1193,14227988564),(1194,117661972086867),(1195,2097305),(1196,9445602261633180622909),(1197,138548733993084),(1198,8301827554674377605256),(1201,14094924862145833082983),(1202,101167217893526),(1203,1612349146651205670),(1205,79169199677481),(1206,101167016493119),(1207,105564995960997),(1208,684626311486185496),(1209,1134986279256465449),(1210,6494006103054195196039),(1211,124258908258427),(1214,959382179284066437),(1215,864770297587703849),(1216,828750303037956244),(1217,103370832305365757205299222),(1219,3023129),(1220,563003285909782560),(1222,968380035106226335),(1223,118210453479583),(1224,1585320401255964704),(1226,106115490029732),(1228,11879620740),(1229,307041169708493863709275947074),(1231,936862535100989575),(1232,1612350795918647366),(1233,981897982156210240),(1235,106115624247446),(1236,12987016787981436035104),(1238,118210386124864),(1239,13134644792563942072388),(1240,121510330744944),(1242,1711436585461653564),(1243,126035128889805808591347748),(1244,968387732626989206),(1246,6896281739058667973788143892611076),(1248,118211594469535),(1252,3099395315889445421062),(1253,869298094323679380),(1254,14295769269),(1256,10330559509787811454981),(1257,12617949356),(1258,1603340847884836932),(1259,563003285909766176),(1262,15237452008780970213426),(1263,14094897793815267631136),(1264,1441220604597854240),(1265,114861087508179586625601596),(1266,4501514517374382506016),(1267,10920927381589449711621),(1269,14508622630532926236950536),(1270,14508622630536774728974344),(1272,968378385436033183),(1273,12953493652),(1274,210014103388219),(1275,10330568516986596392967),(1276,8043748802220791185540),(1278,981902380337037398),(1279,120960709206164),(1280,8228216242957416915008),(1281,1585335794821406752),(1282,14020088513049064284205),(1283,1715907196182986784),(1284,118211594543263),(1285,3579082729299630096406),(1286,828760198239912071),(1287,1337629569381580838),(1288,1715907196317302832),(1289,57430433512784046031290513),(1293,6789122482486937452679),(1295,193520556679200),(1296,828761849185075332),(1298,97868280225945),(1299,52896666541324006669254792),(1300,87421308928040),(1301,118211795796118),(1302,99515802632232),(1303,104465954128046),(1304,77378373745327715944513681),(1305,120960709206212),(1306,11879637126),(1307,9445872506202488479932),(1308,118211795796103),(1309,1603340847884836900),(1310,4612122917624860639254),(1311,4612194980714980483113),(1313,120960574963845),(1314,1153045214564941977),(1316,14765695109),(1317,8296352310013454361379438493581316),(1318,10330613552982870097937),(1319,720660063086346373),(1320,1603336997177827369),(1323,118211594543254),(1324,36875853429412795251048468),(1326,117112082899092),(1327,106113140965524),(1328,1724939137335443526),(1329,68727060881475),(1330,122060220833927),(1331,828750302635278471),(1333,117653515968549),(1334,22951944259),(1335,235851083300934),(1337,139102651064525),(1338,1585329197751148561),(1339,139102516822169),(1340,1013431976714674336),(1341,1153045214430625945),(1342,120960574455955),(1344,9224385468831423414426),(1345,13577312605486631624745),(1346,950360688592978068),(1347,120960709206169),(1348,97867676172351),(1349,122060489285782),(1350,210015110439015),(1351,101165808427143),(1352,1013411081497002132),(1353,12617964798070036307989),(1354,1941645),(1355,2072769),(1356,16980385945),(1358,508963389520199718),(1359,1008926177124515936),(1361,2535576054278599099717986134999084),(1363,1153060608667254963),(1366,990909029970133125),(1367,1153060608667295932),(1368,1711436585126035507),(1369,10920927384338698674184),(1372,1720443784716410942),(1373,1715940185089040446),(1374,15100813352),(1375,13577312605488510509093),(1376,2097345),(1377,14020088513049668362285),(1378,10920688686960572833809),(1379,1860091657854001255),(1381,13577366650333441073200),(1382,15385134050510213890067),(1384,15089914069593136472110),(1385,2150190453584401461496005454520324),(1386,4612122914324849532953),(1387,11806353092076257017881),(1388,1711436585126027349),(1392,33249260523574189116170278),(1395,37783101291044111387181097),(1396,37783101313563211451580452),(1397,13245325257006199382081),(1398,30528513261094473547677716),(1399,14094452012776959737966),(1400,1711436585125773371),(1401,3689691126247949647876),(1403,12752191651),(1404,7010605009111549657230),(1405,27039040427022260400586103174857123343236390338564),(1407,1711473419906539573),(1408,11363649248705133256724),(1409,76169005046208986663125116),(1411,1711436585125814331),(1412,12581165902558564524052),(1414,227056332455986),(1415,139103052791904),(1416,11363487112520941248532),(1419,210014304714799),(1420,59847953106111429574983815),(1422,869282699281612948),(1425,9335065932723052249140),(1427,1135026966690889852),(1428,1135030815786934396),(1429,119860593524838),(1431,119860593524776),(1433,14905446628856040955950),(1434,8264952076524132671509),(1435,101167217795220),(1436,1603338098971279396),(1437,810731503327289365),(1438,684602124646391829),(1439,810731502521982997),(1440,10805780496),(1443,105014904504479),(1446,815235105438089240),(1448,13577312601638340788271),(1449,129661205300309603727384597),(1451,1008893737839919200),(1458,188573828309030),(1459,689133765109252196),(1460,123709890871443),(1462,4058747620859629395990),(1463,7342632901535245418628),(1464,1134994527406293116),(1467,2535563671855448907461402672087084),(1468,4612194978517433884692),(1469,13577312605487772336145),(1470,15200626083974212878353),(1472,1860087811241025639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696164,get4 s2696164 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696164 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188c136804b0bc5 0x5a416887cf0486 0x5a6351827b075e 0x9b412180510bc5) (w 0x5ac161802b04d2 0x1e5c24886cf0f9a 0x1bac112875304f6 0x1c6414e87590d46)) (q (w 0x1e5438181b902d2 0x5a611284908057 0x41a015c9050055 0x55416041b9813e) (w 0x2bdc16b88668d9f 0x19dc0eb81d104f6 0xb5e20f83c283af 0x11b41e583f70a01))) (q (q (w 0x108c53c446d8612 0x1e5e05789008f2b 0x1a823cfc0ef0d41 0x4c006801705a2) (w 0x1f243cf826c8f93 0x4c006801704ee 0x9de0eb86770312 0x966149829d04b1)) (q (w 0x6240c589f10d2d 0x40c35046778586 0x11ec0ff84788f3f 0x16c62d8830e83ff) (w 0x27b239ec4c70e79 0x14a23e4c159044a 0x5c13c88670f3e 0x14a60848013001a)))) (q (q (q (w 0xa4c14e88cf0d75 0x1f4c35b4187830e 0x17a436b86c1030e 0x3400b85c70dc2) (w 0x14a42f481590026 0x61e009800d002e 0x18aa3cfc2250d6d 0x2b5c2ce87b71056)) (q (w 0x3400b85e90f3e 0x6323e6c5290026 0x20b403d808509aa 0x1640b08099012e) (w 0x2a435a801b0706 0x11c2f185f50402 0x12ac36481070062 0x18c42e2822f0cee))) (q (q (w 0x2bdc137827501ba 0x1e7c31587cd0586 0x14a42f48159030e 0x62c00b81cb0212) (w 0x7440c48013001a 0x11e13b86d70d82 0x12342fe8ac715ed 0x18ac1f686e10b8a)) (q (w 0x5c02386cd04f2 0x1aea04cc013001a 0x11c3668099123e 0x4c00680170b8e) (w 0x138c3e084c08133 0x1e7c0c3c4950956 0x2642f4827504b2 0x4c00680170c56))))) (q (q (q (q (w 0x28fc35b41898dc2 0x3400b80990bd2 0x1b840c486310026 0x1b44009800d002e) (w 0x15b4449801a8313 0x18c432b819702f6 0x17142e3809903ae 0x7d400b8013001a)) (q (w 0x11c36681890a3a 0x28dc1b387de8133 0x95c04c418b883a 0xfb40e587170316) (w 0x11c36681890a3a 0x18642a586968133 0x147404c86c70062 0x4c0c480470d9a))) (q (q (w 0xb9a009c017001a 0x11fa023c22902aa 0x3c442840998206 0x62e1fe84fe8313) (w 0xc1418189c10d41 0x2cc299418d8026 0x16b40ff41cb815a 0xdd435041d18b7e)) (q (w 0x148c2e386e90526 0x17a451f883283eb 0xd241a781f5045f 0x8ba0fac013068a) (w 0xd241a781f50502 0x6a0fac013068a 0xfdc44984650736 0x177c58483bd0ada)))) (q (q (q (w 0xb5c2f1839f016a 0x28fc4d1817d0a46 0x18b42e38495032e 0x27f4182830103ea) (w 0xd3c1a28349031a 0x219424441f58026 0xc1418081f50bda 0xd3c1a28349031a)) (q (w 0x1cf42e841f58026 0x1312117c3bd0fee 0x1cc00d8389044e 0x22fc14081750246) (w 0x187411780a9016a 0x65c51f89b71346 0x17b420085c7092a 0x27f42f18489073e))) (q (q (w 0xd240fa8a9f031a 0x7d6009834f068a 0x23fc55884c708f9 0x171c24a81970b22) (w 0xf0c1fb83c70152 0x7d40098301060a 0x8bc21585ec845f 0xc1418081f50786)) (q (w 0x136a0fac5c50026 0xc1c13a823b051a 0x18c4009834f060a 0xf1a117c4f503ea) (w 0x8bc2f6848901b2 0xd3c0c683050602 0x18c400983450692 0xa3c517418d83ea)))))) (q (q (q (q (q (w 0x209c06341f583a6 0x1a404840c788ce 0x95e3eb894e845f 0x23c40ea42598a02) (w 0xb020eac8310f4a 0x1e941e9427782b6 0x119c13e428d9062 0x2ac0cb85dc851f)) (q (w 0xb5e46b81be8583 0xaa201ac0390069 0x10e454543018456 0x93c26588f8860f) (w 0x181c301853f0c82 0xf1a1a2c4951476 0x105c00743498752 0x119c39843678852))) (q (q (w 0x14c411b852686eb 0x19211bc30f0b56 0xa2c0a1406582be 0x65c1ba413d827a) (w 0xdd62178a8a8517 0x2c621e9c4170789 0x1fc44283f3040a 0x7740ed825487e7)) (q (w 0x3ae07583e08913 0x56c0ac87410cf5 0x27e4193800e87c3 0x8940ac82008a4f) (w 0x61c4ac87be8a53 0xb0c55d84fc8b5b 0x84c17a82f30526 0xbce27184950b5a)))) (q (q (q (w 0xbca17ac0c9149d 0x2f454842f38a46 0x1aec41b869a8b5b 0x16cc14385808ba3) (w 0x7fc23387088b03 0x2a0c1c383850b02 0x168c42987b70c42 0xc438686ff0b3a)) (q (w 0x1c422c0c7130e22 0x212c13745e3911e 0x11ec23c81a70636 0x78c143881e8bd3) (w 0x2a0c2608387070a 0x178c2f488530c36 0xb14161870d0dfe 0x8941738841058e))) (q (q (w 0x178e389844f0e22 0x119c1c381e30949 0x18842f48a830982 0x178c325864d0c1a) (w 0xb14163858105ce 0x1c2c39688410586 0x40c38882250e1a 0x1c4c1db844f0d36)) (q (w 0x26a413e81d083c7 0x78e0f186e283a3 0x5641f083190cf5 0x78e34d81e302a6) (w 0x1c4c0f18a970df9 0x2c8c198845a83c7 0x10d408187bb07c6 0x78c383851d0d36))))) (q (q (q (q (w 0x78e38983b7089e 0x1c4c28e816507ad 0x253c241859c8633 0xabc1378293034e) (w 0x89442082c309ae 0x78c38187130856 0x196a137c1590e22 0x17d418d838300de)) (q (w 0x1c140c687e50a52 0x37408180ff01f2 0xabc26e826e855f 0x1c2423383190e0e) (w 0x1cb433d81e30e06 0x1c2c37187110dfa 0x1744381426f8d36 0x9bc18cc71303c6))) (q (q (w 0x2a5c389426f84f2 0x1dc41c2883e8663 0x125c24c84c30c9a 0x259c30f861b0c1e) (w 0x119c2558483153a 0x3bc157867a87af 0x12ac161826d0d36 0xc6456b867a855f)) (q (w 0xabc41586510b4e 0x1c2423383d7034e 0x1b8c38686ff044a 0x1c1c19886fd0e16) (w 0x1c0c389826f07da 0x27b20f1c71103c6 0x1c22059c1990166 0x66638581e30d5a)))) (q (q (q (w 0x1fa2137c1031205 0xeba157c401073e 0xc241a443198206 0x1b8c0cc87108663) (w 0x2504180874a8333 0xf5e1f884da8603 0x28e04f80a307be 0xf721f0c4290785)) (q (w 0x1e4c40f43ed8752 0x7464c881d087e3 0x1f618a807d06d9 0x9aa04cc1610131) (w 0xf8218ac24301fa 0x3444be43e18626 0x346068877a889f 0xf8222cc4590c39))) (q (q (w 0x27c18143e18752 0xc0e1f68a651206 0xde1e1803707e9 0x8ac11682a91171) (w 0x290c18189fe8457 0x1e944f143038752 0x116426043ed8bfe 0x11663db87f487eb)) (q (w 0xdc420544d78b0e 0x8be1cb822e86e3 0x58411682cd15f1 0xc6c24089f0859b) (w 0x40c1ef83e309b2 0x1206011830e8817 0x14a62cc8431164d 0x16060bd841f0dbd))))))) (q (q (q (q (q (q (w 0xefc1de835b15e5 0x103419e84068ba3 0xece1d9886e867b 0x1b72203c18d0bf1) (w 0x35420340138026 0x178e0818698881b 0x1a12206c0c30819 0x25fa2fcc6830062)) (q (w 0x105c1e1461f92d6 0xff41f4462b8756 0x80c3fa43a18742 0x10d413742038f36) (w 0xfa628e871684df 0xbda075c3b101d5 0x121425242f78726 0x7d612081f48727))) (q (q (w 0x2db2165cb370595 0x58423f44a5896a 0x8ae0bc822a88ff 0x17720fcc22303f1) (w 0xd5c0c144b58156 0x8de17c82368307 0x1c4a059c05f0165 0x11722eec693016a)) (q (w 0x2c341a045298a52 0x38406f87430472 0x121424581c50566 0x101a0e2c7430682) (w 0x13744974239801e 0x1d42242c39502de 0xf42245c75f0062 0x1f74325810b1116)))) (q (q (q (w 0x8ba085c4ab123a 0x104c522422f80f6 0x195e0628a7c8c63 0x1094232894b05ed) (w 0x10d435542f782f6 0x2cac21886aa8cb7 0x1474212818108be 0x2ec1c78b2a8303)) (q (w 0x14741b0818108ae 0x6063b080310ea6 0x60423281650d55 0x196c0c0c4250a3a) (w 0xddc08183e286c3 0x59444d845d1656 0x115e0c084250d56 0x115c219842f1655))) (q (q (w 0x5943ca41818302 0x6060c083610d56 0x2c9a031c15900c5 0xebc35943618846) (w 0x196e20f830288af 0x18c233bc16b0d65 0xd82318cb290862 0x11942318431086e)) (q (w 0xd86359816b0c62 0x9ec54786230bd9 0x4743118b0288c7 0x5dc23146318242) (w 0x9ec135867b8486 0x54c2d684628d37 0x168c13d822505ca 0x1a6c0d388c70ae2))))) (q (q (q (q (w 0x1e443e5877f0df6 0x9a21b0c44706c2 0x9ec1b082c30cf6 0x19dc318436192b6) (w 0x256c1b081e304fe 0x1ca43e58ac084ff 0x118e13a853686c3 0x214c36d86f703f5)) (q (w 0x15b42b588310bfe 0xc6c3c38467037e 0x20d20fdc7490f1a 0x10f429445a395da) (w 0x177c1de849307ee 0x65c2d183090fce 0x260a21ec39b0df6 0x17640df8059021e))) (q (q (w 0x54c359843d0ada 0x8941cf85a30612 0x65c0fc86710736 0x1bec13f86930f22) (w 0x1e342cf8364887b 0x12bc57046318f22 0x20c458085d715a6 0x1e3411a85330c62)) (q (w 0x1e1c1cf85a3061a 0x10f44f6805b0e92 0x1a4c0cb8791044a 0x18c22ebc6fb04fe) (w 0xb0429988cd1062 0x10f44f6805b0bae 0x168c1868749044a 0x65c1cf827f0d26)))) (q (q (q (w 0x115a160c6fb0f22 0xb041b0443d81ba 0x17b2160c769088e 0x292422bc529045e) (w 0x1acc0a9863b083e 0xe6c13f86930226 0x1e8c3d786da8a53 0x14a42aa85531062)) (q (w 0x9fc34981f90ce2 0x1bec2238361032e 0x18ec2b284568a53 0x65c12a8293083e) (w 0x5be0b7839b0df6 0x6fc299810f06c9 0x20c42b8859f13ce 0x384359816f0b1a))) (q (q (w 0x7e4338852901be 0x9fc34987490f1a 0x111c1b08225032e 0x1d6c3b486fb0f22) (w 0x166a0b7c77f0582 0x3742ce826b10a6 0x1a52160c8e705ce 0x99c5b88671146a)) (q (w 0x2d1c4b281550cfe 0xa4c15c82ab0582 0x594112823b0dc2 0xd843c384ab0d66) (w 0x9d43bf8791088e 0x78c37d827f0d26 0x7e433842b982de 0x7bc0f3826b12ea)))))) (q (q (q (q (q (w 0x8fc5b885ed031e 0xae449188b713a6 0x8ec1b086b302ca 0x111c0b781e304ea) (w 0x5be13f86930df6 0x1acc08189350ff5 0x79e3708275087e 0x79c38981970efd)) (q (w 0x18433841ef8df6 0x215c59381fb090a 0x1d6c1ba87bb07c6 0x69c1378103086a) (w 0xd0c57084990d66 0x9fc34984ab0efe 0x1e4411281e70e26 0xd840b781ef0df6))) (q (q (w 0xce20b7c787088e 0x8ec44c86810072 0x107c556403984ea 0x5bc13f85dd0eb6) (w 0xe60b780a90072 0x1a4c37d818f05ad 0x107c52441ef84fe 0x9fc2ee875b03f7)) (q (w 0x5540f742b982de 0x18415c889906c2 0xe41cd867112e6 0x2a413f8693088e) (w 0x288201cc6fb02de 0x1aca0f7c2750476 0xe606e803916e2 0x943c5811105bd)))) (q (q (q (w 0x169c2ba853f037e 0xc240cb82bf0c0e 0xd841e582250efe 0x1774055875b083e) (w 0x111c3a4878d0e26 0x5bc054827f0d26 0x118a088c7910df6 0x2a401c8111123e)) (q (w 0x195c2f6403982de 0x4443ad8053083e 0x5bc13f85dd0572 0x99a029c7870072) (w 0x1f445a386130082 0x79c255877f020e 0x24c40c7800b044a 0x232c0f783610a6e))) (q (q (w 0x247c13a823b1132 0x1e1c01c831b00a6 0x9fc3c8816f0152 0x2e22386e10df6) (w 0x244201cc12b1501 0x2fc2f640418486 0x2dc41d74053819e 0x8ec15886b31246)) (q (w 0x2d943c340bf83c6 0x1e4413c8267034e 0xa4c0b640cf85a2 0x33c118824104a2) (w 0x1b843ce85e10a7e 0x2d445a867104f2 0xb4437d8791017e 0x33e00587750d66))))) (q (q (q (q (w 0x9442c384830f0d 0x9040d3816d0526 0x37421e826d0462 0x1b8435982d1019e) (w 0x2d445a867104f2 0x1e4405f800b0eea 0x297a05fc7290df6 0x188a067c5ed017a)) (q (w 0x9e4547410784f2 0x44408380ce8223 0x2fc349817512b6 0x65429a40bf8e52) (w 0x9413b84bc819f 0x15d41c581bf020f 0x2bc30385ff0b4e 0x168c59c80b5016e))) (q (q (w 0x41a088c197073e 0x159a083c0b5015e 0x14ac021854500c6 0x18c43640438a6a) (w 0x1af42c285471666 0x163c42383bd07f2 0x41c021823504a6 0x22a40df87930352)) (q (w 0x167c2b685d90c3a 0xc341858197073e 0x2b82021c2250222 0x8cc56983f906d6) (w 0x1f9c41886db077a 0x65c2ff8a3b0932 0x96012840e80c7 0x15ac3d185430f39)))) (q (q (q (w 0x126403180af004a 0x10c41885ff1476 0xc341858197073e 0x1822012c2250222) (w 0x119c01281ab0642 0x1d243c6877f0f0e 0x1e44112800b0eea 0x78a012c6fb017e)) (q (w 0x2fc16c852503da 0x24ea012c0250016 0x534021c44f09b2 0xb3c069811d0246) (w 0x299a031c8f50212 0x8ec13540bf81ea 0x9405f876881a7 0x42416780630eb6))) (q (q (w 0x14c1678914820f 0x943b48109020e 0x14e47a80630eb6 0x5643f385f11405) (w 0x44c42c811880c7 0x2b2c22c861a820f 0xb145088af08223 0x6a423d414d852e)) (q (w 0x5944a4416f895e 0xcac03980a083c7 0x8745038ac28143 0x201c10141e7853e) (w 0x32401e41ef902e 0x112c1ac84fa807b 0x10c1b140c98806 0x9fe1ad88868087)))))))) (q (q (q (q (q (q (q (w 0x171a076c0ed16cd 0x4a409381d907e6 0x3b40b086d1101e 0x1b445a342b980f2) (w 0xeac14480a68583 0x1fc41981d90b8e 0x1b440a480850106 0xa2607f85c6814f)) (q (w 0x4dc05382cf8c76 0x4c40b0807900ee 0x10dc41940a780f6 0x3ec2e342d78862) (w 0x10e441940fb8202 0x2d1c05342df8876 0xe02053c0790da2 0x83c02b808d811a))) (q (q (w 0x540a8832d0412 0x4fc2e3812b0202 0x29c03b81610c6a 0xd6603d82df0106) (w 0xd6409980fb0295 0x1dc03d816105be 0xb3c0a540fb8106 0x1dc16741338266)) (q (w 0x136026808c8297 0x13402b8377012d 0x544104820f040e 0x171c09580150296) (w 0x5840998635027e 0x20c053807700f6 0x81c16783f2809b 0x23ea046c07702c2)))) (q (q (q (w 0x12c108412b882e 0x23404b408b8116 0xb5c07d80830116 0x4ac419837906fa) (w 0x13403d8161014e 0x13431d85c6809b 0xb3c0a4404d80ee 0x76409482c10117)) (q (w 0x1dc03c86d1009a 0x29c0958833010a 0x22a026c07b02c2 0x171c03f812f02c2) (w 0x2d1c03b804d018a 0x692026c0790da2 0x2a459f82710562 0x23604482cc8117))) (q (q (w 0xaa2053c27905d9 0x29c0b081311426 0x58449580dd011a 0x100403c86d1168e) (w 0xb5c3b580310efe 0xb7c3af804d0ea2 0x1d44084808b00f6 0x22e03c8077009a)) (q (w 0x66450580dd11a1 0x22c38f815915aa 0xe7c03c86d1168e 0x1d7c018877f0802) (w 0x1ec16b876b05be 0xae2045c04d0ea2 0x20c13685c70096 0x2d1c0f0827b0082))))) (q (q (q (q (w 0xb7c16b80790da2 0x22c34480ed00f6 0x4e4148404180ee 0x171c278812d048a) (w 0x20c03f883303b2 0x1ec03c86d1010a 0xa22045c04100ee 0x22c0a78151024e)) (q (w 0x2d1c020807702c2 0x8ba020c6d100f2 0x12e41e4408b82c2 0x10041de87f70fce) (w 0x29e4a2891c811b 0x662076c06b1435 0x2f420340fb8562 0x5d45478b1d0c46))) (q (q (w 0x220420341278502 0x5d4547812701d2 0xebc35841278502 0x1032095c23b0253) (w 0x10044958767020a 0x37405480d90eb2 0x1e443b9812b13e6 0x4a2095ca97123e)) (q (w 0x943ad412981ba 0x4ac0cc412d8ed2 0x4be4c686b08257 0x26c45218635080d) (w 0x4ce1d48a091076 0x4e620082a71379 0x4e43ac81330d61 0x1e243c2868f0d96)))) (q (q (q (w 0x15c42c387b709c6 0x65c2c788470b1a 0x15f2099c6f90efa 0x80c502844b0aee) (w 0x138c06485870f6e 0x14fc321858f0fda 0x13f4250804c8273 0x207c35882a10456)) (q (w 0x15bc09c83f707f6 0x8b414187b50eb2 0x145c06482c305da 0x4cc3b382030fea) (w 0x138c3a287890026 0x211c2c387b704f2 0x1e4429f86430fda 0x29343378ac10a3e))) (q (q (w 0x1a4426f87730df2 0x163c2ad812b024e 0xf141f7814e809b 0x4dc09886b1127e) (w 0x25c04783970722 0x195c20380690102 0xfdc20087591492 0xaa417582e909fe)) (q (w 0x138c009804d0526 0x147c3c8853f0c86 0x1be4526866f1582 0x49c34884df0ee6) (w 0x2722026c58f0ab6 0x65c15f86cb04fe 0x2d405587850efa 0x31420340818f22)))))) (q (q (q (q (q (w 0x204026408f81ae 0x14fc2b886030c86 0x147c3c884e30b1a 0x49c3488ac10df2) (w 0x195c1a7404d8256 0x7d41ed84f31492 0x35c18b8348812f 0x25c2c484070263)) (q (w 0x11a400983a90576 0x4ce06b87bc812f 0x15f40ab85b70719 0x11340648a05103e) (w 0x1fb432082030896 0x17f430286030f6e 0x26c4184836f057e 0x1e241e283c707ee))) (q (q (w 0xafa09bc4e30e8a 0x17641e185ff0612 0x4a40fa87af07b6 0x2a436d823109b6) (w 0x87c2348785026e 0x1e4437c877d032e 0x25c3b381270d22 0x45402f8236826f)) (q (w 0x20406482030942 0x193c36582bf08e2 0x17fc3d285bb0bde 0x1e8c452855d0aea) (w 0x4a41e885e10bb2 0x1d9c09b84d9073a 0x1df40cb8467012e 0x1be43c884e30f12)))) (q (q (q (w 0x1d643c281270d22 0x2b0413c851f009a 0x20609584df0ee6 0x1df436d8231025d) (w 0x21543374097816a 0x1ac40ab812905a2 0x25c3b382af1256 0x100429782930026)) (q (w 0x9e40268081016a 0x1e443b986910df2 0x49c26f8ac10a3e 0x2d433a404d8256) (w 0x25e2c884fa8103 0x13602681630d61 0xf2a01cc4310071 0x3261fb84f90faa))) (q (q (w 0x24ca08ac41b1029 0x188c20382430762 0x4ae07b8129817e 0x101a097c2351599) (w 0x149a082c10501fa 0x4de07e892706ea 0x1a4a09cc9cd0331 0x100c551405380a6)) (q (w 0x222c2f5824e827f 0x1fd4328864b0a7e 0x52e14a87a08293 0x53e40b8b330d71) (w 0x17c20a8c02b0d05 0x1d620b1c44d051a 0x22ba0bac79115aa 0x5d434841a589c6))))) (q (q (q (q (w 0x78605a87b482eb 0x1dd2101c51d0951 0x1f8c15942078016 0x8463ed83d4841f) (w 0x20842ef80a90191 0x632064c1970bfe 0x1192116ca490cae 0x164447f422f8732)) (q (w 0x8de24a840109c6 0x15d40f289e700e9 0x79c0c9864302aa 0x207c2a4829f1162) (w 0x53425884b30af2 0x125411284e30222 0xc401283fd080a 0x13ac39c812280eb))) (q (q (w 0x15b4559411184f6 0x20c439a414d897e 0xfdc0ea4193832e 0x1e7400341d58326) (w 0x17ec2ae801f0226 0x11342f787a3074e 0x134393400782b2 0x231c01f81be803f)) (q (w 0x167c2b6894f05ca 0x27fa01fc225032e 0x2d411b41e58856 0x1c7c38c8729032e) (w 0x9162de8198846f 0x1a92004c0090331 0xb143d4427182be 0x26d213fc233052a)))) (q (q (q (w 0x23422c42818c82 0xe7c0f080b50b96 0x18f41e5408d89c6 0x17fc3d2889683c3) (w 0x20443674283892a 0x9ec0714289816a 0x1b6a146c68701c7 0x16942c7814f0d8a)) (q (w 0x994403879a8523 0xaa614e89d6854f 0xac601887b50049 0x46c01e80670609) (w 0x4f404281e8807b 0x17fc3d288bc80cf 0x35c0c6413d892a 0x1d1a0f4c1e508d6))) (q (q (w 0x21a42ed42b99212 0xb3e07889b88583 0xb5e0cb8495012d 0xa0a16fc3ab07a5) (w 0x1e9424a83ed08da 0xb9606686ea8507 0x14ea174c0cb0331 0xbae1ca838f11ca)) (q (w 0x2a12007c00f0ff1 0xd63ff80db006a 0x104c06dc0150471 0x36a11cc42316d2) (w 0x5ec11740198032 0x252c1a9801881b7 0x662117c17b01b6 0x5400742ab8556))))))) (q (q (q (q (q (q (w 0x10642168018801f 0xc1656a874c802b 0x114a1a7c3950031 0x26d21a9ca4d0be6) (w 0x1d7a1acca8d0f72 0xdaa1b0c6a9086a 0xd5e26084c506ae 0x13042da81db0ee1)) (q (w 0x18840ff8ab91476 0x190411e87b70c02 0x176c3e186390c7e 0x12542558aeb08ce) (w 0x147405d436389c6 0xdae20f86568177 0xdde3d28b770bb5 0x10041cf810b16f1))) (q (q (w 0x6741a1410b89c6 0x29221bec2210932 0x10bc59743818856 0xdcc232845f072a) (w 0x105401b83c486e7 0x3c434c403789da 0xf0411c845e871b 0x78a11cc52302e2)) (q (w 0x8e42188b2f072a 0x5c629181710782 0x1a620d7c347035d 0x228c546417182e2) (w 0x5b40fa818483c7 0x204149827905a2 0x19640b886ef0d6e 0x42c4c786ec830b)))) (q (q (q (w 0x55c34c81850332 0x1be40b886ef0de6 0x7d60a98880830b 0x47405e80ed0319) (w 0x1be40fa815310f2 0x61433c82d90fb2 0x202c37940ed8d32 0x5c437784010df2)) (q (w 0x23fc37840ed81da 0x12ac3fa86490f4a 0x61627186f90de6 0x3340f0418d87ee) (w 0x1bc20f0c6790fb2 0x1fd432485ff135e 0x1bcc25583cb0612 0x84c42741f58df2))) (q (q (w 0x1bc424a83f5066e 0xc2437c86f30956 0x7840ab86590d32 0x63432b82d902a6) (w 0x3b437581710dde 0x1a443983388473 0x1bb41ce83510636 0x8e4519862b0786)) (q (w 0x19640fa80d70b8a 0xb6432b81e102ae 0x1be40b886ef0de6 0x54c27180ed0dd6) (w 0xfdc3ee418d831a 0x138c37984ab0dde 0x78637c8171031a 0x37408984590aa5))))) (q (q (q (q (w 0x1fc166884e8473 0x27941c183890cb2 0x1bbc37c86f30d6e 0x1bcc255823902e2) (w 0x33433c80a909c6 0x195c0fa80d70b8a 0x1bac37c818d03c2 0x176a076c69901da)) (q (w 0x1bea0b8ca8d0f72 0x6ba076c0ed152e 0x13243ee418d882a 0x7d6066887083c3) (w 0xb3a11cc8c90331 0x102c34c42cf864e 0x4de41e8136864f 0x1a6219bc8050d31))) (q (q (w 0x2afc23843958872 0x18d42e243998932 0x62434c43b18aca 0x36606c81988313) (w 0x1bca1e0c6e5053a 0x6121e1c6f90956 0xf8437d86eb0802 0xf2606c8870830b)) (q (w 0xf4e07680dd08c5 0x17432c8873109d 0x24202ec6e70a5a 0x21c32c807b02c2) (w 0x16434c84510706 0x843c981c4810f 0x94412a83fb09a2 0x1e8c41887a50a72)))) (q (q (q (w 0x71614e859d0b3e 0x94424482330af5 0x21c02e85fb0a7e 0x994173821303fa) (w 0x5641a386f3038a 0xd5407686e5053a 0x37c01d86e70dea 0x7f41f8405d8d32)) (q (w 0x99417384d10466 0x1694128863707f6 0x156c41885390f46 0x56414e85550aa6) (w 0x44c02e8118810f 0x35c06285c5010e 0x1b9c0ac88710152 0x1b941aa86f30dea))) (q (q (w 0x7d433c405d81da 0xaa4372405d80ba 0x17437640c581da 0x1760c286fb0792) (w 0x9ec34c88251301 0x22ec1e98a0a83eb 0x1b940fa867902b2 0x7d6200839f01da)) (q (w 0x1bb402e86eb0df6 0x18c1584213830a 0x18e37680ed0dca 0x664132c29d0a5d) (w 0x18c33c80cb8196 0x1bac20082130152 0x1b9437d818500ba 0x1004065405d81da)))))) (q (q (q (q (q (w 0x2a407686e50df6 0x40451640cb85ca 0xf8c1968a2c8203 0x4041838b2f0876) (w 0x1bec56a81990d32 0x1b94065867900ba 0xe54597410181da 0x178c1d4890314ae)) (q (w 0x40602e81010dd6 0x14e20c2c8d10331 0x3642aa80870806 0x1b9437986f50dce) (w 0x18c37583c10dda 0x18da109c0ed0152 0x5220efc1df041e 0x4fc299831d0042))) (q (q (w 0xb9c0ef8771103e 0xb1c1fd8403038a 0x36415389d7058a 0x46407080df09c6) (w 0x1bac1e082130226 0x1bd437386ed00c6 0x1b940ac80a90de6 0x32c33c810101da)) (q (w 0x149c4dc40218df6 0x40c35b8307165e 0x2cba031c05d0d32 0x28a41a540cb8876) (w 0x56c5054101888e 0x4cc037839d0cb2 0x3b437280dd0202 0xde41bd83f70dda)))) (q (q (q (w 0x1be424a88c2827f 0x3b4372806f0cb2 0x230c32c406f8de2 0x171437c8069092a) (w 0x1b941e38339075a 0x6620a4c6f101da 0x157408b83d30552 0x19e40ac844d0bf6)) (q (w 0x3b4372805900d6 0x182c324878e841f 0x15c0d386f9027a 0xdec378837f041e) (w 0x18ec1a540578de6 0x52418480570b8a 0x8437d813f00de 0xdec22383f700c6))) (q (q (w 0x1741f58b2f06f2 0x124021812280af 0x54c0ac86791002 0x66407686e50d6e) (w 0x136401a8a208087 0xd60cc8275078a 0x1260ac80870231 0x1240e281df05cd)) (q (w 0x207c1a087430162 0xb1416383fb0806 0x1b9c4eb84e3054e 0xdbc14e86f30dea) (w 0x12607686e502b2 0x14d401d8a490b89 0x2ac05884030682 0x12451e87c51416))))) (q (q (q (q (w 0xa7437a86e702b2 0x1261b780ed0dca 0x6842738467025d 0x8d412781db103e) (w 0xd042a785630172 0x21e13d8a0c80df 0x1b9c037801d0b8a 0x1b9414e86f30dea)) (q (w 0x942037c67901da 0x7f40378637008a 0x169c29f82e305ce 0xf4420185e10bb2) (w 0x1bd43738a3d1416 0x11607686e5053a 0x111c35b88230695 0x13941fd87a680df))) (q (q (w 0x11406e806e8173 0x19e41b784d9076e 0xf141ce83ad0092 0x40401e40458dda) (w 0x54c0ad8659005e 0xde40248679008a 0xeac1d68b2f06fe 0xd41e583c5073a)) (q (w 0x1b9437d86b700ae 0x1bb4010805d01da 0x7d4375402f80c6 0x1bb401086fb005e) (w 0xc84003402f80c6 0x2c1c40f40078422 0xb9c06386410442 0x27542cf860b0c06)))) (q (q (q (w 0xdbc37c84950506 0xb7c1848b2f0de2 0x1b9437a86e70796 0x84379805d01da) (w 0x1bac20183fb07ee 0xd201ec6fb0802 0xfdc07686e5053a 0x8401e84010dd6)) (q (w 0xcc03340358df6 0x17141d88b2f01a2 0x1943c183cb05be 0x10c32c8679048e) (w 0xd40a9815b02b2 0x1b941fb84010dd6 0xbc34c805d01da 0x442017c6fb0042))) (q (q (w 0x54c0ac86790042 0x3b4372815b0cb2 0xd641281f68067 0x1bec01780330189) (w 0x6641e98006807b 0x1b9c01a8679007a 0x1a6437980ed0dca 0xbc01080630dda)) (q (w 0x248c0cc40078066 0xbe12e81988043 0x662019c1a30331 0x9d40cc403584b6) (w 0x10e06a8198807b 0x662022c0c30331 0xaf40cc40498476 0x176467819880af))))))))) (q (q (q (q (q (q (q (q (w 0x662032c8ab0331 0x25440cc40679132 0x30e465819880df 0x662062c9650331) (w 0x269c0cc40c79276 0x3564ca819881a3 0x662080c9d30331 0x10fc0cc41118cfe)) (q (w 0x4be4e581988233 0x66209ec9250331 0x91c59a413f8596 0x6865a681988293) (w 0x6620d1c2471675 0x27cc0cc41c5847e 0x77e453819883b7 0x6620f6c1ed0331))) (q (q (w 0x28840cc41f584be 0x34e069819883ef 0x6620feca850331 0x9cc0cc405380a6) (w 0x6662a68198841f 0x48405e806b0c31 0x7fa035c881023a 0xae205ec4670956)) (q (w 0x3e430c411d888a 0x846352812181fe 0x84e20b84290031 0x6ee2558a0f0375) (w 0x23a211dc0b10945 0x1440d8423f85b2 0xc43b0405184d6 0xe3c1a742478ea6)))) (q (q (q (w 0xa840ce8344849f 0x5e00b8136833b 0xaec13781fb0d41 0x9200bc0170752) (w 0x2abc3b440258062 0xaca09bc293053a 0x9b402482c31576 0x2bac4b381a704d6)) (q (w 0x96e24a84ab09c6 0x1aa12ec40102e1 0x9ec13886a501de 0x97e10c8b5080d7) (w 0x3a137c391133d 0x9ba007c3ad0756 0x414068426f80d2 0x41c0bf888881a3))) (q (q (w 0x1ff2139c72504e3 0x9d63d187b70956 0x94a141c1130aa6 0x32a0dac1b515a6) (w 0xdc1ee40cb8872 0x282441d80cb0032 0x1a641d486b7084e 0x1bbc35b865a806f)) (q (w 0x1bbc42d803700c6 0x1bba01bc03700c6 0x2a34379406390b6 0x1e944da86f08197) (w 0xa8637c80cb0c92 0x5940cc82eb08b9 0xa7416f841f0cae 0x1b9435b82a10782))))) (q (q (q (q (w 0x93c22d42a181da 0x147420e80bb054f 0x2ee34c82a10016 0x21cc23f80790121) (w 0x17d432c806902c2 0x1b9434c86af1452 0x8b41c084ab01da 0x1c21586f30df2)) (q (w 0x2ee35b80bb0dde 0x17f41b2819f0a65 0x6b20cfc59d0aa6 0x1edc24185190e02) (w 0x119c255837d033e 0x19e40ac85d302b2 0x10ac11680cd0076 0x1b9437386f50152))) (q (q (w 0x1bcc01b86ed01da 0xb541f9419f8de2 0x28a403481610d86 0x10ac1c0822d0cb2) (w 0x3b437286b70bea 0xdc22380bb0696 0x7d4379819f0956 0x107428e809a806f)) (q (w 0x14740c6824f0d32 0xde37c80370dde 0x7b414e83590df1 0x3b437286f30de2) (w 0x242a04dc0370df6 0x11541ac89af0782 0x1fd432485ff0df2 0x1bbc04d80ed0786)))) (q (q (q (w 0xdc37d80bb000e 0x17a201bc6f10de6 0xb0c48e84c710a6 0x12ac28c86990206) (w 0x3b4372409b8dda 0x67e1638b168177 0x143422f8293121d 0x145437d84e10a3a)) (q (w 0x3b437284ab1572 0x186c3db86270b4e 0x6b41618326835b 0x6b6255861b10a6) (w 0x71c26385b303fd 0x24720ffc9f50a2a 0x3dc3dd42a18992 0xaa62118413165e))) (q (q (w 0x62419982b50d31 0x5dc130838d0236 0x255a08dc3370552 0x14320c4c0070a0e) (w 0x3d405f892d09ba 0x6240a182610656 0x46c3778007152a 0x171426e80be81eb)) (q (w 0x214c5be40bf81d6 0x2844d086590da6 0x46c37786b70636 0x1422050c4ab0de2) (w 0x3c417a80a1017e 0x1b9437980f50d32 0x1bbc00386f901da 0x1a050c8250236)))))) (q (q (q (q (q (w 0x1bbc34c82cf002a 0x26a003c0a10236 0x114200ac5ef0f6e 0xe64380819f0eae) (w 0x214c307861b0c9a 0x544c889a903a2 0x1bac37386f50bfe 0x12ac3788467006e)) (q (w 0x17c430581d0802b 0x1bcc23384ab002a 0xf3437886e70dea 0x2ec01b86eb0df2) (w 0x540ac80ba802b 0xd5a003c0070cf2 0x1b4c37386f3035a 0x2b6458380630e1e))) (q (q (w 0xdc37585db1162 0x3b437280070dde 0x138c37c86f1092a 0x18e43db80ca802b) (w 0x5637d86f9002a 0x541fb83630de5 0xf3437886f50df6 0x5607686e50df2)) (q (w 0x109428e8abd06e5 0x1e00386ef002a 0x86c110829706ed 0xf641ac88630c92) (w 0x125457584ab0fea 0x1bc437386f5004a 0x1bac07686e50de6 0x1be400386ed006e)))) (q (q (q (w 0x5621b806c800f 0x8c24b85350b61 0x2682011c47308e2 0x14cc0a740378c8e) (w 0x1edc285406390c2 0x2a72036c4ab10a6 0x13940c5409b834e 0x194c4b88b7a8143)) (q (w 0x5d439340bb8d22 0x19840188662817f 0x177c1dd84ba8063 0x89c10b87e70bfe) (w 0x155426784d10466 0x2d452685c913da 0x55c0308009032e 0x32e3a684f50916))) (q (q (w 0x3ae058805f0b29 0x15742ba86cb00c5 0x259c18840ed8b4e 0x16bc1ff8835096e) (w 0xe8c162821d036e 0x53c4c88235013a 0x3ac03182e305ce 0x161c429859500b6)) (q (w 0x20c42cf87ed108e 0x9542c7855b0226 0x13bc0f5409d82b2 0x32c33181791462) (w 0x1ac342842b085a 0x1d7415b851f000e 0x32e11f86c90a42 0xadc06588e305e1))))) (q (q (q (q (w 0x32e11f851f0d92 0xe2452689870985 0x156c243830e81d7 0x14f405582910516) (w 0x3740908231003a 0x2104161826d04ce 0x6ac24b85310b56 0xd0c35281a70352)) (q (w 0x12ac13f837d15c2 0x564112872f0ec6 0x1d843af800914d6 0x1ac3428767000e) (w 0x80200ec0cb0e36 0x64404e40f5844a 0x1614420877108c2 0xffc1fc80f5070a))) (q (q (w 0x2d42558159044a 0x2d40f087e881eb 0xa4c3f7411382b2 0xd0c21584930a22) (w 0x1d343af8a6b09ba 0x56400382250226 0x32c38d806b0d0a 0x46e3b087670956)) (q (w 0xf9c090c323006d 0x6ac0e3881f0b66 0xe143af8ae106fa 0x80416282c7070e) (w 0x12ac0ac82251082 0x1d840358685000e 0x1c6c08d87630e5e 0x7401e87670196)))) (q (q (q (w 0x12ac2f3875e803b 0x21b43af411b8ec2 0x1ac34280b50287 0x4dc249811a829f) (w 0x1d9c11280b5029e 0x1ac34280cb0e36 0x743ae851d000e 0x1d9c112811a829f)) (q (w 0x2a400380cb0e36 0x1d740a7874d07d2 0x4dc0a1411b803a 0xfa4054811b0926) (w 0x1c6c3b3814f0e9a 0x1d7428e80070196 0x14740f6411b803a 0x46e08d801d0eba))) (q (q (w 0x540d780db0031 0x55433186a5084a 0x1d7428e811b02a6 0x1c6c0358685003a) (w 0x3e40dc40158196 0x760888185080e 0x15fa065c6e9000d 0xb8c17382c5043a)) (q (w 0x1a9a06dc81715a2 0x23cc548411b8882 0x31c203413785d2 0x3cc07488f30092) (w 0x1a9a063c153026e 0x3a4350813d066a 0x23cc0a980ef01e6 0xba410740c7818e))))))) (q (q (q (q (q (q (w 0x4ea063c0c705b2 0x1be03b806f028e 0x4de32981590cc9 0x4ee0aa815b0d0d) (w 0x18bc02e882f12e9 0x10c02282ab00f2 0x9ac0628b4705a6 0x1243668185027e)) (q (w 0x25d44cc805c827b 0x10c0d082ab00f2 0x4fc13580c5168e 0x4f40ac81d7030a) (w 0x46c0a982d90092 0x1e6063813b026e 0xaac0168a2704cd 0xd40178077168e))) (q (q (w 0x684316802d8186 0xb2017c04903ae 0x5643668b570086 0x1e407f80f9005e) (w 0x12408d813b026e 0xb6063815305b2 0x20c017c39b0129 0x3e407f8205080e)) (q (w 0x1de02482d504ce 0xaac203804300dd 0x1dc00980f901fe 0x444490810080df) (w 0x8416c81c50d42 0x1de0a9802d00de 0xb0c00381690d61 0x27c0fb40798d56)))) (q (q (q (w 0x82c01780490d42 0x1e40888267040a 0xa4c15580570016 0x1bc34b804900ee) (w 0x1a42017c153005a 0x99c11181a7126e 0x2c5a38689000e 0x3fc0d082450186)) (q (w 0x75c329868b0ce6 0xb406382d90092 0x20343374057805e 0x2d1c1498267034e) (w 0xcc11c86670016 0x6c334800d00ca 0x55420880ff01f2 0xb4024802f00ae))) (q (q (w 0x9412d866e801b 0x6c33381190cc6 0x10c06c80450cc2 0xb40aa813f0cd2) (w 0x1254348401b801a 0x119c342890d004a 0x63c11186890232 0xaac0a8805d000e)) (q (w 0x31406c81a1034e 0x194c09f868b04d6 0xb64024801b03ae 0x6e006802d018e) (w 0x12c027896f12b9 0x10c0a982d9080e 0x314155805d008a 0x12409f886704d6))))) (q (q (q (q (w 0x3600d800d005a 0x3200dc3a70a59 0x1504012400d807a 0xbe1578024805b) (w 0x92019c1790601 0x294051404b811a 0x15e06481d4809f 0xef426884cd08f9)) (q (w 0x1c82037c1971612 0x29a03bc68b024e 0x140a03cc64f0c22 0x10d435140838802) (w 0x125402b408d8e9a 0x2ac11a825280af 0x27e41d86a6812b 0x11a412183d70a4d))) (q (q (w 0x170c1ef862f1456 0xaec36683170626 0xd9c52440a38752 0xeb40438406814b) (w 0xa84314408789b2 0x28e420340c38f6e 0xb0c40440c596de 0x3408181851702)) (q (w 0x3c4bb40c7807a 0xc6c1948263006e 0x22c03f8b19110a 0xa4c577407f82c2) (w 0x15b42b581930f6e 0x11ac06b84068193 0x8240d840d783ca 0x90c07e831504d2)))) (q (q (q (w 0x3cc074840681fb 0x3ce25584d681d3 0xd02080c2990bed 0x127424d821f019e) (w 0x4663018280819f 0x296411a8ad303e1 0xef425083fd09ee 0x214c30188471476)) (q (w 0xc342c3858d0b1e 0x65c41c82550616 0x46e012839f08ce 0x38419088d913ed) (w 0x17c0ca8764826f 0x1b4380853c8277 0x1dc4170859d0f6e 0x18a036c4ab044a))) (q (q (w 0x156c2cf81bf021e 0x16342c788310ae2 0x14cc03681911622 0x101a031c2250276) (w 0x13c293406d814a 0x29cc4ff84070886 0x11a436683a9013e 0x27e54b8718809f)) (q (w 0xd02052c3f70559 0xf944ee410f8b16 0x4f618f84788277 0x50e0bd81650ca9) (w 0x2dea0a3ca970d25 0x12b409e414f8452 0x126c31984c715e6 0x1b64050850109fe)))))) (q (q (q (q (q (w 0x15a209ec7a50802 0x217412a8b010052 0x277c13e40299062 0x56e2fd86130ca2) (w 0x2d1c0ec824104d1 0x1f8415f41618026 0x191430a4179832e 0x1aa427182bf03ce)) (q (w 0x620bdc6ab0d3e 0xc4c0bd8a090872 0xea41818a330612 0x28fc3a8417b8026) (w 0x17a20c5c7590313 0x62a0cfc64b0c1a 0x100c1fd815902f6 0x5ee1fb80070802))) (q (q (w 0x1a220c5c0cd0d15 0x2a40c58179019a 0xa7451989ff0612 0xfdc200817b02a2) (w 0x15d457d4179800e 0xda4303829b052a 0x4a20bdc225057e 0xaec0f4412984f6)) (q (w 0x1aaa0c5c7850752 0x2a405a868b0546 0x14d42ea82908343 0x1f24418805b012a) (w 0x8940cb803f0166 0x1cec1fc877702b2 0x3c416e41ad8f02 0x1aac0d6868b02be)))) (q (q (q (w 0x1e140c587530342 0x3c60bc8787000e 0x9fc1be853d15c1 0x1d440d0c4ab044a) (w 0x1d540a880b10156 0x2a44ff87590e56 0x6b6078800707ee 0xea44ff82bb011d)) (q (w 0x23a0dbc75b011f 0xc6c01b408f87ee 0x124c28784e1125a 0xfdc43685e70526) (w 0x40c0ac8751044a 0x1d644a986a302a2 0x6b41fb81b7011e 0x6b60788179000e))) (q (q (w 0x11242df84ad0985 0x19ac0d5817b0f2e 0x17fc2ba861d118e 0xffc1fc82bf0c0e) (w 0x3041dc80b7015e 0x4a20bdc225016a 0x1aa40af812981ee 0x5ee0bd8b3d036f)) (q (w 0x54c06d828f0d79 0x4a42d388530fda 0xafc30385fd0c0a 0x2d434880c10772) (w 0x5ee0bd877d0f12 0x14fc3db88190db5 0x1ecc54186270c36 0xbf417c88388373))))) (q (q (q (q (w 0x2b840d4857f0372 0x65c233827f06fa 0x1a240dcc2250956 0xf3402a80f507f2) (w 0x1540dc81b702f6 0x3d61fc817b079a 0x140a285cd0ba1 0x3d417e80010006)) (q (w 0xfe41e680550372 0x56c40f400182f6 0x2b840da81a90a7e 0x12dc0cb80b313da) (w 0xb6c2ef87c68007 0x12dc00182150976 0x56404e829b052a 0x24c0944003832e))) (q (q (w 0xc049c691000b 0x1d140bd83ff07f2 0x43be80010f12 0x3c40bc8007035a) (w 0x276543802a8003 0x65c14584d10b45 0x3c60c0876c8167 0xea45218017009d)) (q (w 0xd9207ac751009f 0x19840aa88931106 0x1d3c341851d05ee 0x65c02787550eb2) (w 0x1704003809d01ea 0x41fb84f5067a 0x1dcc1ac876a809f 0x276103829d0eda)))) (q (q (q (w 0xd8435883590d55 0x27421a80f5853a 0x4c10383cd0606 0xc1c127845c828b) (w 0x1a8c0b2815b8206 0x5143a783cd011a 0x13e00083f7009e 0x13844a1881b1239)) (q (w 0x4ec204408d8926 0x14c436d85e50b0e 0xd6c18681a915a6 0x2cc13f837d15c2) (w 0x13d4255876b08ce 0x524399876f01e2 0x258a09dc773044a 0x1a0a2c60b0c92))) (q (q (w 0x2134094413b8276 0x4027813b02f3 0x1840a6877c8277 0x25ac33781a30d22) (w 0x21020a6c51d045e 0x54c55381051512 0x93c4a3849300fa 0x65c5708343034e)) (q (w 0xa9c21986a90032 0x25ac2a582030956 0x1f60a6851d045e 0x80c03e824f14f5) (w 0x4ec003807d8a3a 0x13c00083f701e2 0x4600880fc8277 0x276000813b0139)))))))) (q (q (q (q (q (q (w 0x19ba07ec43502b5 0x28fc34882890e1e 0x3f20adc29d032e 0x56c35440fd82ca) (w 0xfdc07e83cd01ea 0x13c000813b040e 0x5dc0944001813a 0x6003809d0002)) (q (w 0x13e1d4883b0d39 0x1c6438e84010e51 0x35c54b804e813b 0x3aa06bc001009f) (w 0x3ae393865d0c3e 0x177c5a3860b0bd1 0xe5c1b68493094e 0x119c500810300f6))) (q (q (w 0x2cc184869d0026 0x1c9c25580b501d6 0x1ee38f8721000e 0x149c26a84a70149) (w 0x2641f183df0392 0x1a74009889b0206 0x1c9c25580b501d6 0x19f41fb807b000e)) (q (w 0x2a5c38c871d0e42 0x1c7a03dc00101ae 0x247432485ff135e 0x2742718a330612) (w 0xfdc39487270e42 0x10043ac40998002 0x10043a9409d8f22 0x8c43f940a58f0e)))) (q (q (q (w 0x9e408183af028a 0x1dfc05a81970d66 0x1ab43a840d78eb6 0x29605280d70802) (w 0x26a075c8490d05 0x294003409b8586 0x1cfa052c09d01d6 0x67448b82990f6e)) (q (w 0x1db4399876b0dd2 0x1c20283fd09c6 0x2943a782070ee6 0x1ee03d8099011e) (w 0x5f4232894b049d 0x23e03d83f70a46 0x1c6438f80b50fe1 0x1f2c117865d002e))) (q (q (w 0x1c9c33e8447040e 0x23c07e869c8133 0x1ee1fb807b0002 0x403d88f70251) (w 0x214109822a8003 0x1ee00982cd0112 0x20c43f385cf0db5 0xaec504806c810b)) (q (w 0x62036c3a90c76 0x149a044c7bb06ea 0x4c0b6408f8026 0x3d60098836814b) (w 0x170a073c01301cd 0x4c01940fd8026 0x4e00980c48067 0x53a062c4e310d5))))) (q (q (q (q (w 0x4a62558b810c36 0x29209dc2bf0725 0x51616883190482 0x56414e825710e9) (w 0x56e0b88750829f 0x18e20b6c1710d11 0x138c23385db0186 0xea441d81e88187)) (q (w 0x11d4198875282e3 0x25c30080a9016a 0x65c2ed84950c7e 0x2a5c3c384e30eee) (w 0x1c7a04bc0770e42 0x101a0bdc77f152e 0xaec099c0110266 0xea4027872904f2))) (q (q (w 0xb0c2dc81fe809f 0x12644d6816f0bd2 0x214037860b0c92 0x12ac1e680550e32) (w 0x2a5c06b418188ce 0x35e0bd80970302 0x35c05a809f0eb5 0x4ca027c01f009e)) (q (w 0x138c16b871f04f2 0x23a04fc3a90576 0x101c51582430766 0x27fc52e831701fa) (w 0xaec04f80a90692 0x23e1d4801f08d2 0x1aa414981450ccd 0x2d404082d706a6)))) (q (q (q (w 0x138c11b815b04f2 0x23c27a801f012e 0x5b4349404f809e 0x25c027867d152e) (w 0x137c390404f803e 0x1c742128098811f 0x13c10387cb1582 0x26605a82d6812f)) (q (w 0x1db400b87530eee 0x28c054834881af 0x1daa04fc017013e 0xbca051c2d709be) (w 0x2d43a7875102fa 0x28e27182790146 0x28c38c80990e3d 0x138c00f80d7013e))) (q (q (w 0x1232027c04f012e 0x19f40a386890582 0x400f804f0d16 0x1edc48e404f800e) (w 0x1fb406d8070812f 0x17a430986110b4e 0x266255811280e3 0x12ac26384e900e1)) (q (w 0x1c611288430586 0x62c3a980b50109 0x53c0ac803f0f0e 0xf3402a868b0eee) (w 0x1aa40b8877e813f 0x1b435940a38ea2 0x35e1d482bb03d2 0x1c4161819f0a25)))))) (q (q (q (q (w 0x1cac35181031082 0x264051846701ae 0x894255814f02b2 0xcfc274812080e3) (w 0x1a0c2d987970372 0x6ac0b881c70af6 0xdf457086930352 0x1a243398a3f04fe)) (q (w 0x27c25580710182 0x1c61e68055044a 0xa036c06d0d61 0x2141ae85f11322) (w 0x13d40d1806f0166 0x1df403680bf0eb2 0x1a443c2874502b2 0x1c02a800100e2))) (q (q (w 0xe02782d9079a 0x1b600b81710d4d 0x1dac3a88b0f00f9 0x8f4541406f81e2) (w 0x12ac305861d017a 0x3944f5407188ce 0xafc0d0802700be 0x20c42ff809514a2)) (q (w 0x71c2a885b300e2 0xdf457081a90356 0x12ac037819704fe 0xf3402a806d01e2) (w 0x1c0278003044a 0x21d404b8638804f 0x28fc14e84e30eee 0x1c0008027040e)))) (q (q (q (w 0x1c2013c04f0006 0x15ec2d98797010a 0x2b840d481ab038e 0x1a0c344827f06fa) (w 0x1a2c34384ab002e 0x411280270182 0xf34003804f00aa 0x10940a640278006)) (q (w 0x31202ac0170eb2 0x65c02a8207053a 0x5c3ac81a30efa 0x13c00080270ee6) (w 0x1642001c003000e 0x32c24a824b0492 0x1dc38f80c30bb6 0x187c5bd4017803e))) (q (w 0x59c34e40278cba 0x1c745c0861b004e 0x3dc00f84ab1532 0x1c084807704f6) (w 0x4f824e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14429167669),(1,14429650997),(2,14429659248),(3,40),(4,436896446344929305),(5,16913277052),(6,4362502177),(7,117112150016204),(8,14429913235),(9,7933059319582753439876),(10,16980295766),(11,7084112724839719411736),(12,14631420108),(13,119998505561547816065613828),(14,7896062231049772498996),(15,917568),(16,12617556020),(17,59152937974807478700554955917302505478),(18,8322211925),(19,911181902666552644992034668585),(20,567608602120696844904411353793161001803796),(21,14228332628),(22,436896998315573313),(23,436896998315261972),(24,1139528367697166352),(25,140750441873553),(26,846777896961998900),(27,549501283859210310),(28,1126023616599310495),(30,1515572),(31,8437762201608271202782193664729120),(32,87420906348644),(33,10000310324),(34,10000425012),(35,11806425149670160539665),(36,1466420),(37,4169401057656674099225),(38,1581168),(39,139102650572864),(40,6789203555527037231254),(41,138546787024920),(43,126038375570812574338818089),(46,12617809972),(49,10323037393352326603737091088841672559692043403270),(50,139100570034228),(51,11007066164),(53,14362550358),(58,18777495625971922452900379875065798681),(59,6845628440),(60,235303072489542),(61,7859182267445802090641),(63,169133740868225758673197622896775518417343671505313893),(64,4612122914324513988633),(65,114852565035850290759737397),(67,959382729375514756),(68,123709488201878),(69,112710613344391),(70,1130533806182031408),(71,15100330048),(72,62870046294216368882516103),(73,14429323288),(74,1387137824704372755),(77,860279345632829541),(78,1135023661846896733),(80,1711436583985127484),(82,58337681405932864185557137),(83,1720571877821046854),(92,563003285842657312),(93,111226783863323117767434264),(96,548888),(99,64985629377865144882069552),(100,6024502121279165402314186647052329),(101,563012082606768181),(103,28135300469020532069232304747031250388287192449030),(104,968380035508502580),(105,101166211055668),(106,106115489890356),(108,14295408692),(113,15033639008),(115,8117526747124434411668),(116,10268893316),(117,9298113859840010592280),(118,589386673867261185762188627655140204290066),(120,16979378272),(121,169882936025191),(122,139102516404377),(125,12953559092),(128,1387177408666705940),(130,14429642884),(131,1012719580152844817852717539348),(133,37783101291041913840508953),(135,2292174755704676234238833057022001),(136,12751790132),(138,123709353992340),(140,1607853794032132156),(141,17614360282429496646496306924706144276),(142,34897589233779443760299203435465136777009732010037),(143,2535563671855190409825249164050436),(147,1581209),(148,55616122234458444153757713),(149,118209849327769),(150,138552828133500),(151,869298094122106932),(152,14430150789),(155,31133049957863237821300743),(156,14295769140),(157,484582695740388723586099905649049239650345),(158,567650473512517738081088230285010819760132),(159,101165137297460),(160,9445872500150744842264),(161,15100813328),(164,8264825944947502260245),(165,11363577191111498047513),(168,14227767320),(176,828758000491815062),(177,37782510945671615986565152),(180,37783101291024319976538153),(183,13208377720165357707305),(186,76170148739817613377937461),(188,14429659232),(189,8322318400),(191,10330568516987066195975),(193,307041169708493863709477290050),(194,12751913012),(195,4612194981816908087344),(196,64077680634546715391074345),(198,140754468692181),(201,126038634221539773659914281),(204,120960574963764),(208,18777495630926099686827799996226748420),(210,4612172442924828983328),(215,140754468700379),(216,11678310534),(217,4612194984565821710377),(221,34155954874767764374192136),(222,1950085029682266120),(229,14942245541958624911366),(231,37783101291024319976439840),(234,126038375570805974517588009),(237,12953223220),(239,139100570148916),(241,4612194981816639914064),(243,37783433323410446352719904),(246,2097204),(247,562985690703667232),(249,8302021238599640678559),(250,16980287540),(252,2398261396959851085841),(253,15101239429),(254,950360687451996212),(256,4169459609949052469280),(259,16912449632),(262,59153140828614983371089976507165425700),(264,117657878691926),(278,120960574341233),(285,11363433067675876794373),(287,117660697698390),(291,139102583947366),(294,462804790350093481308189430282135533568004),(295,15101280465),(300,309519165960660268824102510624),(302,4612194981816908390485),(303,13577312601638340780073),(306,4612100396326712680468),(311,113812608000135),(312,1012719580152844824450391343129),(313,3925312291963820732886496538083335138504343577),(314,1860048775423909910),(315,11806353092076122742801),(319,3726535069304258691113),(321,34155954825223219798261780),(322,32038858743756181790359570),(323,210014305050715),(326,15033171992),(327,108211847827263496127111200),(337,10671562900),(338,37480611392548597437677612),(348,4237311749177297981555786200275051154778791982),(351,13134545706772720951337),(372,10268876852),(375,549474892828344352),(383,835608),(386,529902414494705247877689942041),(402,10268868720),(407,563010433071095840),(413,7584178224),(416,15053020595190753755202),(417,34156213174254881670037540),(422,279807395833728110513388732462),(424,4501514517373711433798),(425,34155733486817281222803473),(427,61146779985817524549330004855967055916),(428,563012082741321788),(437,15101239443),(440,13209409044479287631951),(446,34156213151735781605679149),(448,16980287621),(453,15348082927576656674823),(460,111234309995293603084910637),(464,1878069770197835802),(466,188022595969046),(467,188022327025683),(474,13577312605485356417069),(500,139103322153108),(515,9798992004),(528,279807698323495988993156718633),(560,122105677222655503727239200),(564,227),(567,34156213174253781957345348),(570,13134644792563807584292),(576,1459212463857246217),(583,1896106156053831718),(584,37783101291024319976538160),(590,309519165997544756919495245870),(591,4612235513113774497824),(594,463924643528040470),(602,3209972179399069605907),(607,1032519373351505834276999733268),(617,1927607717301207090),(623,1843393),(642,115154353777909426801123369),(653,31133049908314295937155076),(662,1787965337157812228),(665,1823994134176776196),(671,3547445),(683,3449113),(685,3514649),(686,3547417),(687,3318043),(692,32040223973969267557703684),(696,3481897),(697,262474421489161483201370275844),(701,1783483730447679532),(704,140752589594769),(705,14794766178158820032578),(706,14942340130748496445506),(713,37480611406061045989883948),(716,1013430876330262687),(723,3547457),(724,3252549),(726,1013411081497002131),(735,14610298737421724516418),(745,391830761445163027),(749,1711436585461653596),(764,1139528367697231896),(767,3416421),(769,3481957),(774,3449191),(778,945823066051963421149261996076),(779,13577312605488041173069),(784,3481969),(786,202866405638224),(793,37783101318059662709923844),(797,14295490707),(815,51177427936563469212387987541813526534),(822,1072075721021279122924192833544),(854,563012082741321769),(863,1139527816599248960),(869,10920936384940078211079),(871,11806208974137992618001),(874,139102516355174),(876,15385147560759206117436),(877,11363649242107862130708),(884,4612194980714644938793),(952,1819512527936544812),(969,1540287703248683087),(970,123709957972128),(972,154487222870038),(973,25636610110),(977,3383639),(978,3416445),(979,4612235510914415558688),(981,3210116292387652419604),(982,139102919499972),(984,138003474981012),(985,123314603042287727034376258),(987,3383679),(994,26296350424615403810635796),(996,279803767727882993844539785224),(1011,3416405),(1013,17180704792),(1014,3514721),(1018,25636610158),(1019,37783433354950489835978772),(1029,4612194981816639914016),(1033,484582695801235959953653036336204828999716),(1039,262470492037476332793191841836),(1056,495431697299800096),(1058,1860087808757915735),(1059,3514709),(1065,3383655),(1073,13208377720165559361615),(1082,208915598639164),(1085,12415565848),(1086,4612100396326712680473),(1087,139102516355184),(1088,101165808427141),(1092,15089733919008555704326),(1093,3449175),(1094,3137879),(1096,1540287703248216071),(1097,10920981420936351916049),(1103,549492487027671072),(1106,3514711),(1112,14020088513050473668653),(1130,1265558230038773780),(1133,138550881255488),(1156,14020088513050473570349),(1166,210014909112423),(1179,4612194981816907989030),(1185,1657386792527913008),(1190,139104999973052),(1191,11806425149670160670752),(1193,14227988564),(1194,117661972086867),(1203,1612349146651205670),(1205,79169199677481),(1206,101167016493119),(1220,563003285909782560),(1229,307041169708493863709275947074),(1232,1612350795918647366),(1242,1711436585461653564),(1252,3099395315889445421062),(1256,10330559509787811454981),(1259,563003285909766176),(1264,1441220604597854240),(1267,10920927381589449711621),(1285,3579082729299630096406),(1295,193520556679200),(1298,97868280225945),(1307,9445872506202488479932),(1309,1603340847884836900),(1311,4612194980714980483113),(1316,14765695109),(1317,8296352310013454361379438493581316),(1328,1724939137335443526),(1329,68727060881475),(1334,22951944259),(1335,235851083300934),(1338,1585329197751148561),(1339,139102516822169),(1350,210015110439015),(1351,101165808427143),(1353,12617964798070036307989),(1355,2072769),(1372,1720443784716410942),(1378,10920688686960572833809),(1386,4612122914324849532953),(1392,33249260523574189116170278),(1395,37783101291044111387181097),(1396,37783101313563211451580452),(1397,13245325257006199382081),(1407,1711473419906539573),(1416,11363487112520941248532),(1440,10805780496),(1449,129661205300309603727384597),(1467,2535563671855448907461402672087084),(1468,4612194978517433884692),(1472,1860087811241025639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696164 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x42402780170e51 0x57c3554017824e 0x2d02027c27b0256 0x9ec09580f70252) (w 0xc0bc8017009e 0x600180050002 0xe3a98ad50f0d 0x60c1af835b08dd)) (q (w 0x22943c940059336 0x160128004802f 0x1e943db86210239 0x138c2aa85530ab2) (w 0x4041648ab8809f 0x190c31c853f0f6e 0x160c2cb84e30572 0x1b618e835080ab))) (q (q (w 0x57431380610379 0x8640d4810706ae 0x15402781c30382 0x13e2c185610682) (w 0x5742b481951125 0x156c4238107077e 0x2d42c6858f0ae2 0x160c2b08341073e)) (q (w 0x8d40ca852c80ab 0x13e402a825104aa 0x2d409b804b009e 0x10141fe85bf073e) (w 0x1e42648a6e80ab 0x292a01bc31d006e 0x1dc4014819b0bb2 0x95408782350922)))) (q (q (q (w 0xa74079814b04a2 0xd042c2839f016a 0xe1c31286168053 0x1be44683a480c3) (w 0x224450f89c9057d 0x3b42f085fb0c0e 0x56405580b5032e 0x1a34093872280e3)) (q (w 0x1a4c093872880fb 0x1a24093871e810b 0xa1c106891c812f 0x1edc301886302de) (w 0x119c2c3858d10a6 0x1a0c09387188133 0x17c0ca87c8813f 0x38403184610a66))) (q (q (w 0x9ca031c2830ba6 0x1ac34240a38fda 0x1c9c09386908167 0x214c3db80a6817b) (w 0x1da2053c94f0b3a 0x9bc00c4015802a 0x2a5c3c340bf8f5a 0x8cc0d485928187)) (q (w 0x8c36d82550376 0xe6404a86cb1392 0x119c0cb82bf0c2e 0x161c2fe861b0efe) (w 0x12ac46d88450ad6 0x81c3c68749004a 0x5400380c3152e 0x2a5c04240238002))))) (q (q (q (q (w 0x22c34e40238046 0xafc0138309017e 0x15ca013c5fd0c36 0x1426580610476) (w 0x1edc4d08287123a 0x26404a802710a6 0x1c8c38a84ab006e 0x540cb84670e52)) (q (w 0x8b400087210e3a 0x1ca421580070e3e 0x1afc33e40058046 0x160118729000a) (w 0xcc2f78a750061 0x91c28f8279108a 0x1d3c38c809f0047 0x5401280050eb6))) (q (q (w 0x1f22002c01f0002 0x118429980b100be 0x65c25a803f0326 0x1e04116803b0eee) (w 0x9e21581590e76 0x250c4e4829b0275 0xb1c162894f02fe 0x17f430d80ab070e)) (q (w 0x804420859d0aa6 0x9425582750506 0x9c018c159044a 0x1ecc32882868067) (w 0x18c08688890cda 0x564255820101c2 0x229403c403b844a 0xcec01d82fb14da)))) (q (q (q (w 0xc2405f403b844a 0xec019403f8116 0x1c0008015004e 0xc43c34027800a) (w 0x1e1c01d8001002a 0x1c0008015004e 0x1bc1434027800a 0x2b841a181a9069a)) (q (w 0x12ac0cb827f006e 0x5439982250ed6 0x322019c0010eda 0x6841a189e70926) (w 0x37c3b584ab032e 0x1dbc103842b0066 0x54013876d0e66 0x1400382250002))) (q (q (w 0xce36a868a804f 0x2e0430e807f0175 0x16415f85fd0bfe 0x3242d481bf0902) (w 0x6a424984970af6 0xdf45708343034e 0x1a2407f819704fe 0x8b419d84ab01ea)) (q (w 0x894000828d08d2 0x21c53b40378856 0xe0401b8673019a 0x9400280070066) (w 0xce0138001002a 0x21a01bc2a30d65 0x16606683c51492 0xcc34980cd006d)))))) (q (q (q (q (q (w 0xc40034027804e 0x143ad82470e9e 0x400a8025004e 0x91c00280070076) (w 0x94013874f0eb6 0x17e2018c001002a 0x1d6c018802b8056 0x400a8025004e)) (q (w 0xe9450f8812804f 0x17842fd86070536 0x12d425280ed0f8a 0x1df4233819700e2) (w 0x5643c287890e8a 0x1dcc0028001002a 0xafa018c007004e 0x7e4303866f007e))) (q (q (w 0x1df40cb807101da 0x1d143c28381080e 0x1e4431d81590f12 0x37c35880250eb2) (w 0x1dcc00280070062 0x160008015004e 0x1d64002887f0d21 0x5401280270f22)) (q (w 0x5f432e40058002 0x93c2b684651126 0x5ec0c68197097e 0x147421280070b02) (w 0x1400583e90152 0x25340468a36804f 0x6341278465026a 0x3c42128027044a)))) (q (q (q (w 0x1c1f4851d088e 0x2b12013c0050016 0x16042b6866f12d6 0x1c9c3be8197097e) (w 0x2a40038027152e 0x2c28e842507d2 0x5943514027800a 0x9c0d7824f08ca)) (q (w 0x10940008015004a 0x9e002800b0a3a 0xfa406681410ce5 0x9c015800b0a3a) (w 0x5401280050016 0x1ab43af40058002 0x9e0008761000a 0x33c32f831d1525))) (q (q (w 0x9cc1fd844904be 0x13f427f83a71122 0x222c31087ed1212 0x193c2ae853f0f4a) (w 0x1944324864b0c9a 0x6c2015c4e3151a 0x1ec018c26701fe 0x29417681d30482)) (q (w 0x1dda019c27905a2 0x17c413940378dd2 0x15c3bb403b8aaa 0xee3c0873b0076) (w 0x55c35580330cd1 0xdc149803b02a6 0x28fc3bb40378e42 0x28a01bc0370077))))) (q (q (q (q (w 0x193c546403f8ab6 0xdc5318037007e 0x1aa40198666807f 0x1ab401582930e3e) (w 0xfc0ab8153006e 0xce0028007004e 0x1de201fc6ad0e6d 0xdc01f80330d5a)) (q (w 0xce0028007004e 0x1fb457f8a6d04e5 0x16943d187a50aae 0x253c2ce859f0b42) (w 0xcc16c829d02b2 0x9e0038005004e 0x9c3b686ad0ed5 0xd02013c007000a))) (q (q (w 0x17c43058271051e 0x58c20181d50aaa 0x56405c877d032e 0x1d9c3b9801f053a) (w 0x9c3c287450f12 0x9e0028001000e 0xce03b86ad0d11 0x49c06682a30d39)) (q (w 0x1401380070066 0xde51f86888067 0xdc06682a30d51 0x140038033147e) (w 0x9ec0914033804e 0x9dc337807302e6 0x1df400381d50b3e 0x2f4348829d019a)))) (q (q (q (w 0x14013828d0066 0x137c356871e804f 0x1c0028033811e 0xa1a01fc027006f) (w 0x167418e849d0f6e 0x55402380a7034a 0x5a416282c7044a 0x1040484047853a)) (q (w 0x11c333839b00d2 0x28fc39b86a902ca 0xfc51f875f0eee 0x8b40028001000e) (w 0x1a22020c027083e 0xfc14e80cb00b2 0x9c20f80050082 0x22c0f98018807f))) (q (q (w 0x19bc0a185990736 0x7c20f86cf0d62 0x1061b581fb080e 0x3340bb80e70d61) (w 0x64c2cf80410d22 0x7c14e80070efa 0x14013841f007e 0xfe182875c804f)) (q (w 0x582001c0030ed9 0x7340e982410062 0x1a94018c2d1014a 0xd4c04086630526) (w 0x2d4200823f000e 0x43ae874d0e36 0x1982020c027000a 0x17bc53a86a30062))))))) (q (q (q (q (q (q (w 0x1d5401588450526 0x1c6413c87530e56 0x9c00280070096 0x1b45bb402b8082) (w 0x2a32018c4e3073e 0x125402a40478f6e 0x12e1fe8405009e 0x12c1de88450b95)) (q (w 0x9e41cf84e300da 0x1d3c38e8149000e 0xac3b687330ede 0x9c00281090082) (w 0x1e942ed824c8057 0x19241c383210fce 0x2bc05b81e306a2 0x12ac5bc806d0fea))) (q (q (w 0x1dc200839f09c6 0x2cc013809f00fa 0xa3400280c10002 0xd643a8402b8056) (w 0x9c27a8003053a 0x106002802b15aa 0xe7c271806d0051 0xa643e83fd080a)) (q (w 0x104399876f0e9e 0x13d4000803f0006 0xe002802b004e 0x1a01fc02702a1) (w 0x146c1e740418076 0x2bc1cf85d907a2 0x12e2008265016e 0x28430880170c65)))) (q (q (q (w 0x1e9409e86d90106 0x2dc025839f053a 0x1c51f8265015e 0x2cc01f84010082) (w 0x40158003051a 0x5e00f8003800a 0x5d413280a90649 0x1dcc3ac809d002e)) (q (w 0x9c00284f50006 0x1d7a00bc0370007 0x140038a3f0002 0x10400b402b802e) (w 0x1de40144037800a 0xac01b81890e6e 0x140038a3f004e 0x15cc5304029802e))) (q (q (w 0x133c11a8615032a 0x3cc1288b1104aa 0xe8414e84ab09c6 0x11e4092849b0c16) (w 0x1dc4190855f0842 0x2c4426782350cbe 0xb1416384ab04a2 0xa7407982250922)) (q (w 0x22c43d2838a8057 0x1b4018811f0322 0xb1c1cf84e30182 0xa741128491058a) (w 0x18e2018c0b7015e 0xc40154037808e 0xec01b887515fe 0x30414e82d902a2))))) (q (q (q (q (w 0x5c00380290166 0x5e01380050002 0x1e14003811b0ef9 0xa7405a87890e8a) (w 0x1d9c0138759003e 0x600280170002 0x220420380e90b59 0x1a440bb827b151e)) (q (w 0x600180170002 0x5ac0778a2500a1 0x7741da400384f6 0x5e1b88450800b) (w 0x1ec400780390031 0x59420f81150b32 0x40c3ca8088801f 0x207a00cc43502ca))) (q (q (w 0x107c0cc4017802e 0x8440c240278002 0x343b081cf0586 0x69c4b640298002) (w 0xb1c14284d28057 0x2b45a9829f08ee 0x275c0168989065e 0xe7c0ac84e3005e)) (q (w 0x9400a402d8002 0xde00080fa8063 0x36201ac0010069 0x402440398002) (w 0xfe000805c8077 0x21ea020c0010309 0x403240478002 0x12e00080668093)))) (q (q (q (w 0x352010c0010041 0x4152404f8002 0x26000800880a3 0x4ba02ac0010221) (w 0x409f40578002 0x17600081da80b3 0x7b202fc00103bd 0x40fa40618002)) (q (w 0x19600080d280c7 0x14a033c00103f9 0x409c40538002 0x116000804480d3) (w 0xba201ec0010079 0x4021406d8002 0x1be00080d08087 0x3200ec0010039))) (q (q (w 0x4063400d8002 0x10e02184068003 0xfa02bc0a900ad 0xd201fc293031e) (w 0xb2038c0a90526 0x1004405402d8802 0x1242034073804a 0x37402c405f80be)) (q (w 0x11402140798152 0xa4c02a80350087 0x138c44f87a70586 0x149403040458076) (w 0xec098801280f7 0x1c00480928027 0x16607b805880fb 0x16203ec07d0ee5)))))) (q (q (q (q (q (w 0x26c032405980da 0x12402f810500aa 0x4c341825d00a6 0x164344868b0022) (w 0x1c004807d008e 0x89400086a68023 0x443b6807d000e 0x63c1618ae88027)) (q (w 0xa4c010804f00de 0x81c24a8505136a 0x12ac009871d152e 0x1f4008876b0eda) (w 0x243424011800e 0x443ae800700d6 0x4603187908013 0x544200800d0089))) (q (q (w 0x1ddc01687508027 0x1e4505402d8ef2 0xbe1cf8401005e 0x4600884f500f5) (w 0x1261e680310eb1 0x4402480470025 0x278400b40138012 0x169c445860d0fda)) (q (w 0x1854328864b0c9e 0x1cac3a9804507f6 0x7bc01e802f0eaa 0x564016849f03ce) (w 0x4c00bc4e30012 0x4400380090092 0x1ea008c04d0e4e 0x14028401380c6)))) (q (q (q (w 0x186c16382c5129e 0x3442288410b3a 0x254c0038225007a 0xc438c87550ea6) (w 0x4c0088009079a 0x1cc006871e800b 0xb60a887eb0d5a 0x5c38f86ad0e41)) (q (w 0x13d42928007005a 0x440048013000a 0x1a0a009c069000b 0xf34012812d0046) (w 0x1409380110012 0x2a3403b40178026 0x3ac2ed86390f6e 0x13d409382d9012e))) (q (q (w 0x1d4408587768047 0xec01b8056805b 0x1c356875316f2 0x4c00b8023005a) (w 0x160048011000a 0x18c3ba40118ee6 0xac55c4013800a 0x4c42987b712ce)) (q (w 0x443b5876d0956 0x5e002803d0076 0x17f44da803f1475 0x12543b680170c72) (w 0x143b580130022 0x1c1618ae68027 0x69c01d803d04ce 0x9438e8aeb12ce))))) (q (q (q (q (w 0x4c3a7876d0956 0x44002876b0012 0x84168801c8023 0x4401b86a700ba) (w 0x241e6800501c6 0x2601c800e800b 0x1ac400280190ecd 0x27440bf801a801f)) (q (w 0xa5c2ae888b0af6 0x1e6c17786510c96 0x4601284e303de 0x2742009c799022d) (w 0x72c299830d11aa 0x5e1cf80e101be 0x4c3d5805b0395 0x138c0f38771002e))) (q (q (w 0x4e3be800f004a 0x2600280090d61 0xec00280030d61 0x4c0f380108007) (w 0x1df43c48745000e 0x1d64012800d09c6 0xc348800f0012 0x14740304003803e)) (q (w 0x1aa2004c0050016 0x1c11287770002 0x1ab400140018006 0x600480070002) (w 0x1400080190d55 0x82005c0150003 0x1d8401481870526 0x1d7c00382250016)))) (q (q (q (w 0x1401980030002 0x600480070006 0x63c149811908e9 0x13640338309006a) (w 0x107c01c80270796 0x1aa2005c0050006 0x6c449b8689144a 0xb0c02a8267034e)) (q (w 0x89401e803b039e 0x3400480070006 0x123c025400f85fe 0xa4c4a780430b42) (w 0x1aa407c84070042 0x15413381a7126e 0xec0e782c30082 0x1c0018225007a))) (q (q (w 0x2a008c00d0012 0x240088777007a 0x96403887f68017 0x2c3a9895500ea) (w 0x1e0439d8777092a 0xf34006800f0022 0x138c01e803b0002 0x600380030012)) (q (w 0x1a002c4df0009 0x1438f84950366 0x1c8400480030002 0x1000a) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h44 h47 h52 h58 h59 h63 h64 h78 h91 h100 h108 h116 h122 h124 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u124 (R u116 (R u100 Z2681 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2687 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2690 100) 116) 124)
  have u84 := (R u124 (R u116 (R u100 Z2693 100) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696164 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1140 21),Z2341,Z3778⟩,⟨Z332,(R u124 Z1439 124),(R (R Z2619 u52 52) u59 59),Z3927⟩,⟨Z556,(R u101 (R u65 Z1692 65) 101),(R Z3182 u64 64),Z4037⟩,⟨(R u21 (R u1 Z842 1) 21),Z2009,Z3534,(R Z4148 u115 115)⟩⟩,⟨⟨(R u1 Z38 1),Z1197,Z2369,Z3829⟩,⟨(R u65 Z437 65),Z1518,Z2771,(R Z3968 u15 15)⟩,⟨(R Z616 u108 108),Z1785,Z3306,(R Z4072 u115 115)⟩,⟨Z906,(R u57 Z2070 57),Z3616,Z906⟩⟩,⟨⟨(R u1 Z92 1),(R u121 (R u91 Z1274 91) 121),(R Z2432 u127 127),Z3877⟩,⟨Z489,Z1548,(R (R Z2881 u52 52) u64 64),Z3991⟩,⟨(R u78 Z721 78),(R u37 (R Z1888 u5 5) 37),Z3341,Z4093⟩,⟨(R u21 Z1044 21),(R (R Z2143 u44 44) u58 58),Z3666,(R u21 Z1044 21)⟩⟩,⟨⟨Z158,(R Z1340 u122 122),Z2485,Z3907⟩,⟨Z521,(R (R Z1628 u28 28) u64 64),Z3105,Z4014⟩,⟨(R u78 Z805 78),(R u101 Z1932 101),Z3472,(R Z4126 u115 115)⟩,⟨(R u21 Z1081 21),(R (R Z2220 u108 108) u123 123),Z3724,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1166 85),(R Z2353 u14 14),Z3784⟩,⟨Z382,(R u85 Z1478 85),(R u37 (R u21 Z2719 21) 37),(R Z3932 u114 114)⟩,⟨Z565,Z1712,(R Z3205 u122 122),(R Z4042 u114 114)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2031,Z3564,(R Z4154 u120 120)⟩⟩,⟨⟨(R u1 Z45 1),Z1202,(R u78 Z2373 78),Z3833⟩,⟨Z459,(R u78 Z1529 78),(R (R Z2802 u114 114) u120 120),(R (R Z3973 u15 15) u114 114)⟩,⟨(R u78 Z647 78),(R u100 Z1798 100),Z3318,Z4077⟩,⟨Z943,(R u121 Z2093 121),Z3620,Z943⟩⟩,⟨⟨(R u65 Z116 65),Z1293,Z2450,Z3882⟩,⟨(R u78 Z496 78),(R (R Z1574 u15 15) u27 27),(R u57 Z2924 57),Z3998⟩,⟨Z771,(R u101 Z1894 101),Z3372,Z4099⟩,⟨(R u85 Z1060 85),(R Z2168 u122 122),Z3696,(R u85 Z1060 85)⟩⟩,⟨⟨(R u100 Z174 100),(R (R u91 Z1390 91) u123 123),(R (R Z2537 u114 114) u115 115),(R Z3911 u115 115)⟩,⟨(R u91 Z541 91),Z1636,(R u63 (R u57 Z3117 57) 63),(R Z4021 u84 84)⟩,⟨Z809,(R u101 Z1937 101),Z3505,Z4131⟩,⟨(R u85 Z1104 85),(R Z2299 u47 47),Z3747,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1180,Z2358,Z3791⟩,⟨Z401,Z1496,(R u101 (R u85 Z2746 85) 101),(R Z3936 u120 120)⟩,⟨Z576,(R Z1735 u36 36),(R Z3210 u122 122),(R Z4046 u120 120)⟩,⟨Z894,(R u100 Z2044 100),Z3570,(R Z4163 u120 120)⟩⟩,⟨⟨(R u65 Z67 65),Z1235,Z2412,Z3854⟩,⟨Z473,(R u78 Z1538 78),(R u63 Z2814 63),(R (R Z3977 u15 15) u120 120)⟩,⟨(R u78 Z705 78),(R u116 (R u100 Z1850 100) 116),Z3323,Z4084⟩,⟨(R (R Z985 u84 84) u115 115),(R u121 Z2106 121),Z3641,(R (R Z985 u84 84) u115 115)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1311 u28 28) u58 58),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3886⟩,⟨Z500,(R u91 Z1585 91),(R u57 Z2928 57),(R Z4002 u114 114)⟩,⟨Z775,(R u101 Z1901 101),Z3424,(R Z4116 u114 114)⟩,⟨(R u85 Z1065 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3712,(R u85 Z1065 85)⟩⟩,⟨⟨(R u100 Z182 100),(R u91 Z1421 91),(R (R Z2563 u52 52) u58 58),Z3916⟩,⟨Z545,Z1655,(R u121 Z3150 121),(R (R Z4026 u84 84) u114 114)⟩,⟨Z813,(R u37 Z1959 37),Z3512,Z4136⟩,⟨(R u85 Z1109 85),(R u101 Z2316 101),Z3759,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1189,(R u78 Z2365 78),Z3823⟩,⟨Z405,Z1507,Z2766,(R (R Z3963 u15 15) u84 84)⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1763 u114 114),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),Z4068⟩,⟨Z899,Z2052,Z3611,Z899⟩⟩,⟨⟨(R u65 Z71 65),(R Z1256 u27 27),Z2421,Z3873⟩,⟨(R Z481 u14 14),(R u78 Z1543 78),Z2862,Z3983⟩,⟨(R u78 Z717 78),(R (R u100 Z1866 100) u108 108),Z3331,(R Z4088 u114 114)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2135,Z3651,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z141,(R Z1336 u122 122),Z2471,(R Z3900 u84 84)⟩,⟨(R u78 Z504 78),Z1606,(R u121 Z2944 121),Z4008⟩,⟨Z796,(R u37 Z1908 37),Z3436,(R Z4120 u120 120)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2209,Z3718,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u124 (R u91 Z1427 91) 124),(R (R Z2615 u52 52) u59 59),(R Z3922 u84 84)⟩,⟨(R u91 Z550 91),(R u37 (R u1 Z1666 1) 37),Z3178,(R (R Z4030 u84 84) u120 120)⟩,⟨(R u78 Z817 78),(R u101 Z1986 101),Z3519,(R Z4142 u114 114)⟩,⟨Z1129,Z2330,Z3763,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1144 21),Z2343,Z3780⟩,⟨Z334,Z1447,Z2700,Z3929⟩,⟨(R u91 Z557 91),(R u101 (R u65 Z1698 65) 101),(R (R Z3184 u58 58) u64 64),Z4039⟩,⟨(R u21 (R u1 Z847 1) 21),Z2011,Z3557,(R Z4149 u115 115)⟩⟩,⟨⟨(R u1 Z39 1),Z1199,(R u78 Z2370 78),Z3830⟩,⟨(R u65 Z440 65),(R Z1524 u14 14),Z2777,(R Z3970 u15 15)⟩,⟨(R Z617 u108 108),(R Z1787 u36 36),(R u124 Z3309 124),Z4073⟩,⟨Z926,(R u57 Z2074 57),Z3617,Z926⟩⟩,⟨⟨(R u1 Z102 1),(R u121 (R u91 Z1277 91) 121),(R Z2433 u127 127),Z3879⟩,⟨(R u78 Z491 78),Z1553,(R (R Z2884 u52 52) u64 64),Z3992⟩,⟨(R u78 Z723 78),(R u101 Z1889 101),Z3351,Z4094⟩,⟨(R u21 Z1050 21),(R (R Z2164 u108 108) u122 122),Z3668,(R u21 Z1050 21)⟩⟩,⟨⟨(R Z163 u36 36),(R u91 Z1368 91),(R Z2486 u108 108),Z3908⟩,⟨(R (R Z533 u15 15) u27 27),(R (R Z1629 u28 28) u64 64),(R u63 (R u57 Z3106 57) 63),(R Z4017 u84 84)⟩,⟨(R u78 Z806 78),(R u101 Z1933 101),Z3496,Z4127⟩,⟨(R u21 Z1085 21),(R (R Z2221 u108 108) u123 123),Z3735,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1167 85),(R Z2354 u14 14),Z3786⟩,⟨Z391,(R u85 Z1481 85),(R u37 (R u21 Z2720 21) 37),(R Z3933 u115 115)⟩,⟨Z566,Z1729,(R Z3206 u122 122),(R Z4043 u115 115)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2033 u36 36),Z3566,(R Z4155 u120 120)⟩⟩,⟨⟨(R u65 Z63 65),Z1216,(R u78 Z2374 78),Z3835⟩,⟨Z462,(R u78 Z1532 78),(R u63 Z2811 63),(R (R Z3974 u15 15) u115 115)⟩,⟨(R u78 Z648 78),(R u100 Z1800 100),Z3319,Z4081⟩,⟨Z946,(R u121 Z2096 121),Z3632,Z946⟩⟩,⟨⟨(R u65 Z117 65),Z1294,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3883⟩,⟨(R u78 Z497 78),(R u91 Z1580 91),(R u57 Z2925 57),Z3999⟩,⟨Z772,(R u101 Z1895 101),Z3412,Z4100⟩,⟨(R u85 Z1061 85),(R (R Z2169 u108 108) u122 122),Z3707,(R u85 Z1061 85)⟩⟩,⟨⟨(R u100 Z176 100),(R (R u91 Z1391 91) u123 123),Z2551,Z3912⟩,⟨Z542,Z1647,(R u63 (R u57 Z3118 57) 63),(R Z4023 u84 84)⟩,⟨Z810,(R u101 Z1941 101),Z3508,(R Z4133 u114 114)⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),Z3749,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1182,(R u78 Z2359 78),Z3792⟩,⟨Z402,Z1500,Z2753,Z3938⟩,⟨(R (R Z588 u28 28) u44 44),(R u100 Z1749 100),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z4048⟩,⟨Z896,Z2046,Z3598,Z896⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),Z2413,Z3861⟩,⟨Z474,Z1539,(R u63 Z2815 63),(R Z3979 u15 15)⟩,⟨(R u78 Z706 78),(R u100 Z1851 100),Z3325,Z4085⟩,⟨Z990,(R u121 Z2109 121),Z3644,Z990⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1312 u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3895⟩,⟨Z501,(R u91 Z1591 91),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4003 u115 115)⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),Z3432,(R Z4117 u115 115)⟩,⟨(R u85 Z1066 85),(R (R Z2194 u44 44) u59 59),Z3713,(R u85 Z1066 85)⟩⟩,⟨⟨(R u100 Z185 100),(R u91 Z1423 91),(R (R Z2565 u52 52) u58 58),(R Z3919 u15 15)⟩,⟨(R u91 Z546 91),Z1657,(R Z3155 u127 127),(R (R Z4027 u84 84) u115 115)⟩,⟨(R u78 Z814 78),(R u37 Z1961 37),Z3514,(R Z4137 u120 120)⟩,⟨(R u85 Z1110 85),(R u101 Z2317 101),Z3760,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1191,Z2366,Z3826⟩,⟨(R u1 Z408 1),Z1511,Z2767,(R Z3964 u15 15)⟩,⟨(R Z613 u108 108),Z1765,(R u63 (R (R Z3237 u47 47) u59 59) 63),Z4069⟩,⟨Z900,(R u100 Z2055 100),Z3613,Z900⟩⟩,⟨⟨Z88,(R u121 (R u91 Z1265 91) 121),Z2426,Z3874⟩,⟨(R Z484 u14 14),Z1544,Z2863,Z3984⟩,⟨(R u78 Z718 78),(R u37 Z1873 37),Z3333,(R Z4089 u115 115)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2138 u44 44) u58 58),Z3661,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z149,(R Z1337 u122 122),(R Z2482 u108 108),Z3901⟩,⟨Z505,Z1608,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4009 u120 120)⟩,⟨Z797,(R u37 Z1910 37),Z3437,Z4122⟩,⟨(R u21 Z1077 21),Z2211,Z3719,(R u21 Z1077 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u124 (R u91 Z1430 91) 124),(R (R Z2616 u52 52) u59 59),Z3923⟩,⟨Z551,(R u37 (R u1 Z1672 1) 37),(R (R Z3179 u58 58) u64 64),(R Z4032 u84 84)⟩,⟨(R u78 Z818 78),(R u101 Z1995 101),Z3521,(R Z4143 u114 114)⟩,⟨(R u21 Z1130 21),Z2332,Z3764,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u85 Z1156 85),Z2346,Z3782⟩,⟨Z335,(R u21 Z1458 21),(R u37 (R u21 Z2710 21) 37),Z3930⟩,⟨(R u91 Z558 91),(R u101 (R u65 Z1703 65) 101),Z3188,Z4040⟩,⟨(R u21 (R u1 Z849 1) 21),Z2019,Z3560,(R (R Z4150 u115 115) u120 120)⟩⟩,⟨⟨(R u1 Z43 1),Z1200,(R u78 Z2371 78),Z3831⟩,⟨(R u65 Z441 65),(R Z1525 u14 14),Z2778,(R Z3971 u15 15)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1788 u36 36),(R (R Z3314 u120 120) u127 127),Z4074⟩,⟨(R (R Z932 u84 84) u114 114),(R u57 Z2076 57),Z3618,(R (R Z932 u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1280 121),(R Z2434 u127 127),Z3880⟩,⟨(R u78 Z492 78),(R u63 Z1557 63),(R (R Z2885 u52 52) u64 64),Z3995⟩,⟨Z760,(R u101 Z1890 101),Z3352,(R Z4095 u120 120)⟩,⟨(R u21 Z1057 21),(R (R Z2166 u108 108) u122 122),Z3670,(R u21 Z1057 21)⟩⟩,⟨⟨(R Z164 u36 36),(R u91 Z1378 91),(R Z2487 u108 108),Z3909⟩,⟨(R (R Z538 u15 15) u27 27),(R (R Z1631 u28 28) u64 64),(R u57 Z3111 57),(R Z4019 u84 84)⟩,⟨(R u78 Z807 78),(R u101 Z1934 101),Z3500,Z4128⟩,⟨Z1102,(R u37 Z2281 37),Z3742,Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1169 85),(R Z2355 u14 14),Z3787⟩,⟨Z392,(R u85 Z1482 85),(R u101 (R u85 Z2736 85) 101),Z3934⟩,⟨Z567,Z1732,(R Z3207 u122 122),Z4044⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2034 u36 36),Z3568,Z4158⟩⟩,⟨⟨(R u65 Z64 65),Z1222,(R u78 Z2375 78),Z3837⟩,⟨Z463,(R u78 Z1536 78),Z2812,(R Z3975 u15 15)⟩,⟨(R u78 Z651 78),Z1809,Z3321,Z4082⟩,⟨(R Z957 u27 27),(R u121 Z2100 121),Z3635,(R Z957 u27 27)⟩⟩,⟨⟨(R u65 Z118 65),Z1305,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3884⟩,⟨(R u78 Z498 78),Z1582,(R u57 Z2926 57),Z4000⟩,⟨Z773,(R u101 Z1896 101),Z3417,Z4114⟩,⟨(R u85 Z1062 85),Z2170,Z3708,(R u85 Z1062 85)⟩⟩,⟨⟨Z178,(R (R u91 Z1392 91) u123 123),Z2560,Z3913⟩,⟨Z543,Z1653,(R u121 Z3137 121),(R Z4024 u84 84)⟩,⟨Z811,Z1957,Z3509,(R Z4134 u115 115)⟩,⟨(R u85 Z1107 85),(R u101 Z2310 101),Z3756,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1187,Z2361,Z3810⟩,⟨Z403,Z1501,Z2764,(R Z3961 u15 15)⟩,⟨(R (R Z589 u28 28) u44 44),(R u100 Z1751 100),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4065⟩,⟨Z897,(R u100 Z2048 100),Z3601,Z897⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1245 57),Z2415,Z3866⟩,⟨Z475,(R u78 Z1540 78),(R u63 Z2823 63),(R Z3981 u84 84)⟩,⟨(R u78 Z709 78),(R u116 (R u100 Z1854 100) 116),Z3327,Z4086⟩,⟨Z992,Z2112,Z3645,Z992⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1314 u28 28) u58 58),Z2464,(R Z3897 u15 15)⟩,⟨(R u78 Z502 78),(R u91 Z1596 91),(R u121 Z2940 121),(R Z4004 u115 115)⟩,⟨Z794,Z1905,Z3433,Z4118⟩,⟨(R u85 Z1068 85),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3715,(R u85 Z1068 85)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u124 (R u91 Z1424 91) 124),(R (R Z2567 u52 52) u58 58),Z3920⟩,⟨Z547,Z1658,Z3158,(R Z4028 u84 84)⟩,⟨(R u78 Z815 78),(R u37 Z1970 37),Z3515,Z4139⟩,⟨(R u85 Z1111 85),Z2325,Z3761,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨Z35,Z1193,Z2367,Z3827⟩,⟨(R u1 Z421 1),Z1513,Z2768,(R Z3966 u15 15)⟩,⟨(R Z614 u108 108),Z1782,(R u124 Z3302 124),Z4070⟩,⟨Z901,Z2064,Z3614,Z901⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1268 121),(R Z2429 u127 127),Z3875⟩,⟨(R u78 Z486 78),(R u78 Z1545 78),Z2875,Z3987⟩,⟨(R u78 Z719 78),(R u37 Z1875 37),Z3337,(R Z4090 u115 115)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2140 u44 44) u58 58),Z3663,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z152,(R Z1338 u122 122),(R Z2483 u108 108),Z3903⟩,⟨Z512,Z1609,(R u124 (R u116 Z3096 116) 124),(R Z4010 u120 120)⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 Z1911 37),Z3439,Z4124⟩,⟨(R u21 Z1078 21),(R (R Z2217 u108 108) u123 123),Z3721,(R u21 Z1078 21)⟩⟩,⟨⟨(R u78 Z291 78),(R u124 Z1433 124),(R Z2617 u52 52),Z3925⟩,⟨(R u91 Z554 91),(R u37 (R u1 Z1677 1) 37),(R (R Z3180 u58 58) u64 64),Z4035⟩,⟨(R u78 Z819 78),(R u101 Z1998 101),Z3524,(R (R Z4144 u114 114) u120 120)⟩,⟨(R u21 Z1131 21),Z2335,Z3775,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1157 85),(R Z2352 u14 14),Z3783⟩,⟨Z372,(R u85 Z1475 85),(R u37 (R u21 Z2716 21) 37),Z3931⟩,⟨Z560,(R u101 (R u65 Z1704 65) 101),Z3199,Z4041⟩,⟨(R u85 (R u65 Z862 65) 85),Z2025,Z3563,(R Z4152 u115 115)⟩⟩,⟨⟨(R u1 Z44 1),Z1201,Z2372,Z3832⟩,⟨Z455,Z1527,Z2799,(R Z3972 u15 15)⟩,⟨(R u78 Z645 78),(R u100 Z1796 100),Z3317,(R Z4075 u120 120)⟩,⟨Z936,(R u57 Z2080 57),Z3619,Z936⟩⟩,⟨⟨(R u1 Z104 1),Z1288,Z2435,Z3881⟩,⟨Z495,(R u63 Z1562 63),(R u57 Z2923 57),Z3996⟩,⟨Z761,(R u101 Z1891 101),Z3359,(R Z4096 u120 120)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2167 u108 108) u122 122),Z3694,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z172,(R (R u91 Z1389 91) u123 123),(R u57 Z2490 57),(R Z3910 u114 114)⟩,⟨Z539,(R (R Z1632 u28 28) u64 64),(R u57 Z3112 57),(R Z4020 u84 84)⟩,⟨Z808,(R u101 Z1936 101),Z3501,(R Z4129 u120 120)⟩,⟨(R u85 Z1103 85),(R u37 Z2284 37),Z3746,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1170 85),Z2356,Z3789⟩,⟨Z400,(R u85 Z1488 85),(R u101 (R u85 Z2745 85) 101),Z3935⟩,⟨Z570,(R Z1734 u36 36),(R Z3209 u122 122),Z4045⟩,⟨Z883,(R u100 Z2042 100),Z3569,Z4159⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1230 u84 84) u120 120),Z2409,Z3840⟩,⟨Z469,Z1537,Z2813,(R Z3976 u15 15)⟩,⟨(R u78 Z702 78),(R u116 (R u100 Z1847 100) 116),Z3322,Z4083⟩,⟨(R Z962 u27 27),(R u121 Z2102 121),Z3639,(R Z962 u27 27)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1310 u28 28) u58 58),(R (R Z2459 u47 47) u64 64),Z3885⟩,⟨Z499,(R u91 Z1584 91),(R u57 Z2927 57),(R Z4001 u114 114)⟩,⟨Z774,(R u101 Z1898 101),Z3420,Z4115⟩,⟨(R u85 Z1064 85),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3710,(R u85 Z1064 85)⟩⟩,⟨⟨(R u100 Z180 100),(R (R u91 Z1393 91) u123 123),(R (R Z2562 u52 52) u58 58),(R Z3914 u120 120)⟩,⟨(R u91 Z544 91),Z1654,(R u121 Z3138 121),(R Z4025 u84 84)⟩,⟨Z812,Z1958,Z3510,Z4135⟩,⟨(R u85 Z1108 85),(R u101 Z2313 101),Z3758,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1188,(R u78 Z2362 78),Z3817⟩,⟨Z404,Z1504,Z2765,(R Z3962 u15 15)⟩,⟨(R (R Z590 u28 28) u44 44),(R u100 Z1753 100),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z4066⟩,⟨Z898,(R u100 Z2050 100),Z3610,Z898⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1254 57),Z2417,Z3868⟩,⟨Z479,(R u78 Z1542 78),(R u63 Z2824 63),(R Z3982 u84 84)⟩,⟨(R u78 Z714 78),(R u116 (R u100 Z1856 100) 116),Z3328,(R Z4087 u114 114)⟩,⟨Z995,Z2117,Z3649,Z995⟩⟩,⟨⟨Z139,Z1326,Z2470,Z3899⟩,⟨(R u78 Z503 78),(R Z1603 u127 127),(R u121 Z2941 121),Z4007⟩,⟨Z795,(R u37 Z1907 37),Z3434,Z4119⟩,⟨(R u85 Z1069 85),Z2207,Z3716,(R u85 Z1069 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u91 Z1426 91),Z2606,Z3921⟩,⟨(R u91 Z548 91),Z1659,Z3166,(R Z4029 u84 84)⟩,⟨(R u78 Z816 78),(R u101 Z1985 101),Z3517,(R (R Z4141 u114 114) u115 115)⟩,⟨(R u85 Z1112 85),Z2329,Z3762,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1194,(R u78 Z2368 78),Z3828⟩,⟨(R u65 Z434 65),Z1515,Z2770,(R Z3967 u15 15)⟩,⟨(R Z615 u108 108),Z1784,(R u124 Z3303 124),(R Z4071 u114 114)⟩,⟨Z903,(R u57 Z2067 57),Z3615,Z903⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1271 121),(R Z2431 u127 127),Z3876⟩,⟨Z488,(R u78 Z1546 78),(R (R Z2880 u52 52) u64 64),Z3988⟩,⟨(R u78 Z720 78),(R u37 Z1879 37),Z3339,Z4092⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2141 u44 44) u58 58),Z3665,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z155,(R Z1339 u122 122),(R Z2484 u108 108),Z3905⟩,⟨Z516,(R Z1627 u28 28),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),Z4013⟩,⟨(R u78 Z804 78),(R u37 Z1913 37),Z3447,(R Z4125 u114 114)⟩,⟨(R u21 Z1080 21),(R (R Z2219 u108 108) u123 123),Z3722,(R u21 Z1080 21)⟩⟩,⟨⟨Z331,(R u124 Z1436 124),(R (R Z2618 u52 52) u59 59),Z3926⟩,⟨(R u91 Z555 91),(R u37 (R u1 Z1678 1) 37),(R (R Z3181 u58 58) u64 64),Z4036⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1999 101),Z3525,(R Z4146 u114 114)⟩,⟨(R u21 Z1133 21),Z2340,Z3776,(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
