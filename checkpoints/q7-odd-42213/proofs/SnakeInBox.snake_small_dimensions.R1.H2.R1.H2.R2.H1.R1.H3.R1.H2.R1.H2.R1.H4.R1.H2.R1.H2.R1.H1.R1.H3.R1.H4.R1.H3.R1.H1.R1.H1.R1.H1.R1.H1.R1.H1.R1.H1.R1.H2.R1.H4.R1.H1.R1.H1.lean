import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2751765 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716168335497) (lf 1712209) (lf 69827176546366)) (node (lf 84122371432581) (lf 1378133375302656018) (lf 119311441764553) (lf 3350935)) (node (lf 86321931657349) (lf 4094074925) (lf 140202699579599) (lf 116558702215196)) (node (lf 414347110381682700) (lf 127008023060679) (lf 15638012073) (lf 414347110381682700))) (node (node (lf 10000343173) (lf 3288703013) (lf 15101206729) (lf 17249018081)) (node (lf 918828891648401540) (lf 103916265447573) (lf 123709622395033) (lf 3178833)) (node (lf 5838675991) (lf 1040447) (lf 15504023779) (lf 116561655005256)) (node (lf 123156108116112) (lf 43985364615176) (lf 16040911023) (lf 123156108116112))) (node (node (lf 2617434119) (lf 8707709976289488437388) (lf 981902380739747986) (lf 3326223)) (node (lf 10403094675) (lf 101167016493206) (lf 53332555817045) (lf 3195245)) (node (lf 13745371906056) (lf 46734143692805) (lf 56631493189671) (lf 136354475212896)) (node (lf 99517145063557) (lf 1794255) (lf 1153051262549885104) (lf 99517145063557))) (node (node (lf 13745036271621) (lf 3288719401) (lf 52232641372183) (lf 3309863)) (node (lf 29138736029701) (lf 4094124059) (lf 69825498701903) (lf 98965710602256)) (node (lf 7969822190145161576584) (lf 954875284611965060) (lf 128108608659657) (lf 7969822190145161576584)) (node (lf 15503532199) (lf 13758931085) (lf 140754200363224) (lf 15503532199)))) (node (node (node (lf 1106053) (lf 8560118005452542083208) (lf 53331750363153) (lf 141304358985919)) (node (lf 110512261111941) (lf 1466515) (lf 136904298930391) (lf 3293509)) (node (lf 117108257235077) (lf 11658617006051033448476) (lf 53332622934096) (lf 1277980)) (node (lf 846764701413179532) (lf 118211393151111) (lf 200118431744044) (lf 846764701413179532))) (node (node (lf 13221601413) (lf 7315234853) (lf 1728595) (lf 3195139)) (node (lf 44533509398543) (lf 846777897163571348) (lf 8265118743802991411352) (lf 3342673)) (node (lf 10256777027746147745798) (lf 139650796044462) (lf 59930162274341) (lf 1638472)) (node (lf 55528357437477) (lf 119310502109321) (lf 140203773452463) (lf 55528357437477))) (node (node (lf 10134560903) (lf 4228243495) (lf 51132995510293) (lf 3277077)) (node (lf 14161240211) (lf 12416622745) (lf 53332555767837) (lf 3211631)) (node (lf 88520954929289) (lf 11953868503918762827780) (lf 56631426072614) (lf 139653278580836)) (node (lf 125906229436549) (lf 6241787981) (lf 811091) (lf 125906229436549))) (node (node (lf 40133852274697) (lf 3288670225) (lf 51682885550102) (lf 3244331)) (node (lf 46731190509573) (lf 4501284810151336230938) (lf 6376087639) (lf 1179664)) (node (lf 6107144219) (lf 47834058006599) (lf 15638257833) (lf 6107144219)) (node (lf 1035923583082487942) (lf 7449747535) (lf 1153058409375531192) (lf 1035923583082487942)))) (node (node (node (lf 1089541) (lf 483373) (lf 14027448521) (lf 1153061709118554334)) (node (lf 110512261243017) (lf 33538661834773) (lf 136903762043033) (lf 3293511)) (node (lf 117110136348821) (lf 103916332548252) (lf 1153045214564909264) (lf 139649252048936)) (node (lf 34086605471758) (lf 1035945575865442438) (lf 130307430383788) (lf 34086605471758))) (node (node (lf 7231862348606289805445) (lf 12685025453) (lf 6107619411) (lf 3293443)) (node (lf 7674638247921714299016) (lf 12416606375) (lf 8255152219) (lf 3277149)) (node (lf 118207768879239) (lf 507964) (lf 59380406452260) (lf 1736788)) (node (lf 55528894341157) (lf 8560262138234951729288) (lf 17248936113) (lf 55528894341157))) (node (node (lf 13355835527) (lf 11879702695) (lf 50583239688212) (lf 3178789)) (node (lf 29138736029715) (lf 16711622809) (lf 12839352759550854397980) (lf 3342703)) (node (lf 119307817394325) (lf 125907840344261) (lf 131407143297191) (lf 2031736)) (node (lf 1026919682631049348) (lf 7315497029) (lf 2056419) (lf 1026919682631049348))) (node (node (lf 79791760533807327459983364) (lf 11879702673) (lf 122610110881943) (lf 3178801)) (node (lf 83418980732527781374738436) (lf 12819325083) (lf 8523604055) (lf 109961363914776)) (node (lf 119859250946194) (lf 56629748359175) (lf 16712016101) (lf 119859250946194)) (node (lf 26940786663433) (lf 5302181903) (lf 8255135803) (lf 26940786663433)))) (node (node (node (lf 4630618117) (lf 1532077) (lf 14027432137) (lf 1148555359906676926)) (node (lf 95118293082253) (lf 32988906012692) (lf 136903762026697) (lf 3244363)) (node (lf 1237015) (lf 516155) (lf 1153045214162190496) (lf 126455917625396)) (node (lf 123705863938201) (lf 44535120453641) (lf 1648378493358686254) (lf 123705863938201))) (node (node (lf 2617319431) (lf 15906218149) (lf 14295916691) (lf 3211529)) (node (lf 1543675923) (lf 12819259559) (lf 4501428942933745877018) (lf 3162467)) (node (lf 963853893275631750) (lf 1613893) (lf 1044961022799544484) (lf 1753174)) (node (lf 10773348927599370608644) (lf 745551) (lf 1153052362330144944) (lf 10773348927599370608644))) (node (node (lf 1122313) (lf 16040452263) (lf 972894631594852500) (lf 3326245)) (node (lf 46732801122323) (lf 1116994424494424216) (lf 6510338139) (lf 3309947)) (node (lf 6789122479188201341064) (lf 125908377247941) (lf 1071984270166769830) (lf 6789122479188201341064)) (node (lf 1324083581899038726) (lf 14027432133) (lf 1859763) (lf 1324083581899038726))) (node (node (lf 110510650499207) (lf 11879653521) (lf 972895731106496662) (lf 3178813)) (node (lf 117108257235091) (lf 9224227824150620029082) (lf 123710025162959) (lf 1245208)) (node (lf 51131384569883) (lf 12027736546106405347334) (lf 136904835899561) (lf 51131384569883)) (node (lf 26391030841352) (lf 14027448463) (lf 16846119099) (lf 26391030841352))))) (node (node (node (node (lf 155653) (lf 6789194545579406164104) (lf 53331750412361) (lf 69827176415294)) (node (lf 110510650499205) (lf 1482931) (lf 136903762043093) (lf 3178821)) (node (lf 99516339658901) (lf 4094074909) (lf 1144037465621479630) (lf 117658213859356)) (node (lf 720662262378037388) (lf 118210990497927) (lf 136904835670185) (lf 720662262378037388))) (node (node (lf 11074084997) (lf 4094042157) (lf 123709085524113) (lf 141304291852512)) (node (lf 3154255887) (lf 101716973625493) (lf 136904298930329) (lf 3211601)) (node (lf 47830433718279) (lf 8523341871) (lf 15436906723) (lf 117661166649416)) (node (lf 123156108083344) (lf 119310502125765) (lf 17114718415) (lf 123156108083344))) (node (node (lf 4764917767) (lf 3288719399) (lf 1744981) (lf 3178773)) (node (lf 12013707411) (lf 104465954029718) (lf 53332555816989) (lf 3244397)) (node (lf 1677901832) (lf 55530236715013) (lf 61029808136231) (lf 1835104)) (node (lf 125906229469349) (lf 14631420108) (lf 1007715) (lf 125906229469349))) (node (node (lf 22541666164741) (lf 3288719377) (lf 51682885648454) (lf 3326247)) (node (lf 46730922074117) (lf 8254890043) (lf 6510338127) (lf 109960827043856)) (node (lf 7969822190145161560200) (lf 1026932878649892996) (lf 128108608659625) (lf 7969822190145161560200)) (node (lf 127004935774343) (lf 1695823) (lf 140754200363192) (lf 127004935774343)))) (node (node (node (lf 1204357) (lf 8560118009301034123400) (lf 12396576851988690042896) (lf 141304358887615)) (node (lf 92919001391241) (lf 12550824083) (lf 123709622509721) (lf 3342661)) (node (lf 117110136316053) (lf 103916399665309) (lf 6510329948) (lf 139648446742556)) (node (lf 4228079639) (lf 127008023044231) (lf 15906676941) (lf 4228079639))) (node (node (lf 11074183301) (lf 7315365933) (lf 5839167571) (lf 3227907)) (node (lf 360314359609671692) (lf 828761849185206420) (lf 1794139) (lf 3178845)) (node (lf 10268893331) (lf 4228358193) (lf 59380406698052) (lf 139651399532616)) (node (lf 29139809902597) (lf 8560262142083443769540) (lf 1144045712428351662) (lf 29139809902597))) (node (node (lf 11208302727) (lf 3154436111) (lf 50583239802948) (lf 3227927)) (node (lf 7748434236364146507923) (lf 16711622837) (lf 53332555702301) (lf 3244399)) (node (lf 101715631349911) (lf 11953940561512800755716) (lf 60480052314150) (lf 136354877866086)) (node (lf 810742502202318980) (lf 7315529805) (lf 811059) (lf 810742502202318980))) (node (node (lf 40134926016521) (lf 11215841098488869093392) (lf 122610110882003) (lf 3260715)) (node (lf 46732801187861) (lf 12819341499) (lf 8523604059) (lf 139647641436176)) (node (lf 10404369013426366930962) (lf 56630151028807) (lf 136904835915977) (lf 10404369013426366930962)) (node (lf 1384489) (lf 5436465167) (lf 2056315) (lf 1384489)))) (node (node (node (lf 1409359877) (lf 483375) (lf 15101206735) (lf 1153061709118554302)) (node (lf 6198790635083801870468) (lf 29140480991253) (lf 123709622493385) (lf 3342663)) (node (lf 117110136283269) (lf 103916332482716) (lf 1013431976446263456) (lf 109963242962996)) (node (lf 51678791516174) (lf 1646665) (lf 1957999) (lf 51678791516174))) (node (node (lf 1105927) (lf 15906250925) (lf 5839151123) (lf 3326211)) (node (lf 7674638256168252850316) (lf 12819308711) (lf 6241869851) (lf 3293533)) (node (lf 14429659287) (lf 4161241136) (lf 128108474179749) (lf 139652204838996)) (node (lf 55528894275589) (lf 8560262142083443769480) (lf 17248919761) (lf 55528894275589))) (node (node (lf 11208417415) (lf 12819243183) (lf 119311307530389) (lf 3195173)) (node (lf 46730922074131) (lf 101716973658265) (lf 1826911) (lf 3252619)) (node (lf 101715094446217) (lf 125908377215173) (lf 1071984270166999238) (lf 139654620758136)) (node (lf 1368103) (lf 5167947789) (lf 2056403) (lf 1368103))) (node (node (lf 79791760605864921497911300) (lf 97318390276241) (lf 119311441649815) (lf 3211569)) (node (lf 83418980840616371454885892) (lf 16845889723) (lf 8523604047) (lf 123155503644696)) (node (lf 1286173) (lf 56630687948871) (lf 15638241481) (lf 1286173)) (node (lf 26940786647049) (lf 7449862223) (lf 1702429936633724986) (lf 26940786647049)))) (node (node (node (lf 2483200005) (lf 1532079) (lf 114912724066449) (lf 17249067257)) (node (lf 112710479126669) (lf 29140413874196) (lf 119311307448473) (lf 3260747)) (node (lf 1677910035) (lf 8523341883) (lf 1859683) (lf 136351522422836)) (node (lf 123705863938193) (lf 43985364631620) (lf 1648386740299874350) (lf 123705863938193))) (node (node (lf 4764803079) (lf 12684992653) (lf 14698602707) (lf 3326217)) (node (lf 3422740499) (lf 12819161239) (lf 14967070931) (lf 3309923)) (node (lf 1253401) (lf 46734412161093) (lf 1062975421309026468) (lf 139652339056726)) (node (lf 99517413531813) (lf 181425459019852) (lf 1071986469257216176) (lf 99517413531813))) (node (node (lf 22541666164743) (lf 16040583343) (lf 117112082825364) (lf 3162407)) (node (lf 15944596496389) (lf 1531963) (lf 53332690001999) (lf 3342715)) (node (lf 7969714099905612644488) (lf 117111747289221) (lf 1071983720075411622) (lf 7969714099905612644488)) (node (lf 1324114368627269638) (lf 15906513101) (lf 1728691) (lf 1324114368627269638))) (node (node (lf 92919001325703) (lf 1466419) (lf 999917878962077846) (lf 3195197)) (node (lf 99516339626131) (lf 1548349) (lf 140202833862871) (lf 139648178307096)) (node (lf 51129237020685) (lf 118211393167559) (lf 128108474212521) (lf 51129237020685)) (node (lf 26391030824968) (lf 14966972615) (lf 139654822838458) (lf 26391030824968))))) (node (node (node (node (lf 155655) (lf 8560118009301034123428) (lf 53331750412305) (lf 69826371108926)) (node (lf 92919001325701) (lf 12148170899) (lf 119311441764505) (lf 3195205)) (node (lf 117108525703317) (lf 4094009373) (lf 1843297) (lf 123155772080156)) (node (lf 846764701413228692) (lf 127007083520135) (lf 9150634525732254580904) (lf 846764701413228692))) (node (node (lf 13221568645) (lf 7315267629) (lf 14027399313) (lf 3162371)) (node (lf 9961593105863934074886) (lf 103915996881045) (lf 136903761928345) (lf 3244369)) (node (lf 5838659603) (lf 17114325179) (lf 1876069) (lf 123158724870216)) (node (lf 1351717) (lf 119311039013063) (lf 17114718383) (lf 1351717))) (node (node (lf 4765048839) (lf 4228259887) (lf 51132995625029) (lf 3195157)) (node (lf 14161191059) (lf 104465551376534) (lf 51133398294557) (lf 3309933)) (node (lf 1677885448) (lf 55531042086981) (lf 60480052543558) (lf 139653010145376)) (node (lf 125905424130181) (lf 1679437) (lf 1007699) (lf 125905424130181))) (node (node (lf 40133852209157) (lf 3288703017) (lf 51682885648406) (lf 3162411)) (node (lf 46732801155093) (lf 4228341811) (lf 8523620447) (lf 123154966773776)) (node (lf 1946378259) (lf 1026937276964839556) (lf 16712016103) (lf 1946378259)) (node (lf 15503581351) (lf 5436465223) (lf 140754200232120) (lf 15503581351)))) (node (node (node (lf 1204359) (lf 8560118009301034107016) (lf 12396644407632502292496) (lf 140204578693311)) (node (lf 110511187435657) (lf 1482805) (lf 136903762043081) (lf 3211591)) (node (lf 99516339626117) (lf 103915996946589) (lf 6510329936) (lf 98967321215016)) (node (lf 6375563287) (lf 963883583378350214) (lf 15906676909) (lf 6375563287))) (node (node (lf 13221666949) (lf 3984766962290204639244) (lf 6107603027) (lf 3252619)) (node (lf 6493974569610265067656) (lf 846776247694688404) (lf 6376104027) (lf 3195229)) (node (lf 118207768879251) (lf 4161241136) (lf 59380406698020) (lf 123159530176596)) (node (lf 55528894308389) (lf 7969930299079227113608) (lf 17248936173) (lf 55528894308389))) (node (node (lf 13355786375) (lf 7449468967) (lf 50583239802900) (lf 3293467)) (node (lf 1220629) (lf 12416524441) (lf 51132995575837) (lf 3285391)) (node (lf 88520954912905) (lf 11953940565911115702276) (lf 128108608413863) (lf 1884262)) (node (lf 1026915284316102788) (lf 5436448781) (lf 679987) (lf 1026915284316102788))) (node (node (lf 40134926082057) (lf 97318524493969) (lf 119311441748167) (lf 3309867)) (node (lf 46732801122309) (lf 12685107355) (lf 69825364418639) (lf 85772107743256)) (node (lf 102814874558611) (lf 56630687899719) (lf 136904835915945) (lf 102814874558611)) (node (lf 26940786663461) (lf 6375989319) (lf 8523833435) (lf 26940786663461)))) (node (node (node (lf 2483101701) (lf 163831125229612) (lf 123709085573265) (lf 1153061709118423230)) (node (lf 7379454313395251101828) (lf 33538661720085) (lf 136904298930389) (lf 3162443)) (node (lf 6641530511650192507012) (lf 103915929829532) (lf 1153045214564843680) (lf 123157382692916)) (node (lf 51681207468046) (lf 44535120453701) (lf 69826438291535) (lf 51681207468046))) (node (node (lf 1006706695) (lf 12684992677) (lf 14430150867) (lf 3350935)) (node (lf 7674638256168252833928) (lf 12819308695) (lf 6376087635) (lf 3342685)) (node (lf 14429642899) (lf 507952) (lf 1062977070778040516) (lf 123159664394326)) (node (lf 10773132750418941878276) (lf 8560262142083443753096) (lf 17248690353) (lf 10773132750418941878276))) (node (node (lf 13355901063) (lf 12819226791) (lf 118761551708356) (lf 3227941)) (node (lf 29139004465171) (lf 136901614280857) (lf 53332690034775) (lf 3187075)) (node (lf 119307280490633) (lf 117111478853765) (lf 1071984270166999206) (lf 2080894)) (node (lf 56628003282983) (lf 7315628109) (lf 2056371) (lf 56628003282983))) (node (node (lf 84122371432583) (lf 11879686313) (lf 999917878962176198) (lf 3244337)) (node (lf 86321931657363) (lf 12550824091) (lf 123710025195735) (lf 125354526933016)) (node (lf 33537051025429) (lf 56630687883271) (lf 15638241449) (lf 33537051025429)) (node (lf 26391030841380) (lf 14027448519) (lf 17114816731) (lf 26391030841380)))) (node (node (node (lf 4630683653) (lf 12483674284) (lf 15101206733) (lf 141304358969569)) (node (lf 95118293049477) (lf 32988905898004) (lf 136903762026649) (lf 3293515)) (node (lf 47830433718291) (lf 516143) (lf 6913040483) (lf 1474612)) (node (lf 123705863905425) (lf 40136872591368) (lf 17114718439) (lf 123705863905425))) (node (node (lf 2617368583) (lf 15906349229) (lf 14430134419) (lf 3244303)) (node (lf 3025491222364862709779) (lf 104465954128038) (lf 14698569883) (lf 3342691)) (node (lf 13745439023113) (lf 55530505183301) (lf 1062977070777794724) (lf 125359358771296)) (node (lf 95119098552453) (lf 1695949) (lf 1153052362329948336) (lf 95119098552453))) (node (node (lf 40133852209159) (lf 8781505959783715618958) (lf 118761551593620) (lf 3211559)) (node (lf 29139004497941) (lf 4228358203) (lf 69825498701911) (lf 83572547584016)) (node (lf 7969822190145161576596) (lf 125907840311429) (lf 15638257893) (lf 7969822190145161576596)) (node (lf 11745435815) (lf 14027432077) (lf 137454121795762) (lf 11745435815))) (node (node (lf 110511187370119) (lf 3959857203) (lf 999917328870719638) (lf 3244349)) (node (lf 117108525670547) (lf 4094124085) (lf 140202833862863) (lf 92369446043676)) (node (lf 51131384569877) (lf 127007486189767) (lf 16712016073) (lf 51131384569877)) (node (lf 101716168335525) (lf 16040714439) (lf 2089087) (lf 101716168335525))))) (node (node (node (node (lf 141838207991812) (lf 8560081976655523119240) (lf 53331750395977) (lf 141304358985967)) (node (lf 110511187370117) (lf 1532083) (lf 123709622509769) (lf 3227973)) (node (lf 99516071190661) (lf 33538661785629) (lf 53332690051153) (lf 126454307012636)) (node (lf 846764701413228684) (lf 127008023109831) (lf 1941613) (lf 846764701413228684))) (node (node (lf 11074117765) (lf 4094009381) (lf 15101206673) (lf 3187075)) (node (lf 113261375774854) (lf 846777897163571364) (lf 9150593986187843240136) (lf 3293521)) (node (lf 5838659591) (lf 17114325167) (lf 55531981545509) (lf 125357748158536)) (node (lf 29140078370853) (lf 119310502125705) (lf 140203773452495) (lf 29140078370853))) (node (node (lf 9597689991) (lf 7449485359) (lf 46734814781461) (lf 3227925)) (node (lf 14161207443) (lf 12416622761) (lf 53332555767885) (lf 3342701)) (node (lf 88520954929301) (lf 55531042021381) (lf 60480052543526) (lf 1867876)) (node (lf 125906229502117) (lf 5436448837) (lf 1007667) (lf 125906229502117))) (node (node (lf 22541666230281) (lf 3288702993) (lf 47834259308566) (lf 3195179)) (node (lf 29139004465157) (lf 8254906427) (lf 69825364451415) (lf 125353990062096)) (node (lf 3959660571) (lf 1630279) (lf 15638257865) (lf 3959660571)) (node (lf 15503515783) (lf 6376005711) (lf 136904768684216) (lf 15503515783)))) (node (node (node (lf 9798992004) (lf 385069) (lf 123709085573321) (lf 140203773386943)) (node (lf 110512261177481) (lf 33538661834789) (lf 119311441666201) (lf 3227975)) (node (lf 117108525670533) (lf 103916332548268) (lf 6510313552) (lf 1376296)) (node (lf 6375858199) (lf 1035941177416278150) (lf 15906480301) (lf 6375858199))) (node (node (lf 13221798021) (lf 11879686309) (lf 5704933395) (lf 3260675)) (node (lf 7674566190327676371080) (lf 846777897163456660) (lf 6241869907) (lf 3244381)) (node (lf 10268893319) (lf 4161241136) (lf 55531914428452) (lf 136353669906516)) (node (lf 55528088969221) (lf 8560226109437932765320) (lf 17248936145) (lf 55528088969221))) (node (node (lf 11208351879) (lf 7449600047) (lf 46734747664404) (lf 3326235)) (node (lf 15944596496403) (lf 16711622825) (lf 12839366271999406604316) (lf 3309935)) (node (lf 101715631349909) (lf 117111747322053) (lf 127008828350631) (lf 139653412798566)) (node (lf 1026919682362613892) (lf 6241755205) (lf 67076786634802) (lf 1026919682362613892))) (node (node (lf 79790579942186610048679940) (lf 11879702697) (lf 122610110881991) (lf 3326251)) (node (lf 83417800140907063963435012) (lf 16845873339) (lf 6376054863) (lf 98966247473176)) (node (lf 120407060603027) (lf 47833655336967) (lf 128108608430249) (lf 120407060603027)) (node (lf 22542605918217) (lf 7449731143) (lf 8523833403) (lf 22542605918217)))) (node (node (node (lf 4630585349) (lf 1433773) (lf 123709085556937) (lf 1153061708313116862)) (node (lf 86321394720901) (lf 32988906012708) (lf 123709622493337) (lf 3195211)) (node (lf 7822122132367603810436) (lf 1564735) (lf 9445746397715736690848) (lf 125356405981236)) (node (lf 88521223381137) (lf 40136939708425) (lf 69826438291503) (lf 88521223381137))) (node (node (lf 1543577607) (lf 11611185293) (lf 14698586323) (lf 3178761)) (node (lf 1204243) (lf 12416508055) (lf 8255168603) (lf 3318163)) (node (lf 14429642887) (lf 491568) (lf 1062977070778040484) (lf 136353804124246)) (node (lf 10773348923201055662084) (lf 647245) (lf 1153052362330144976) (lf 10773348923201055662084))) (node (node (lf 13356032135) (lf 11745419407) (lf 118761551708308) (lf 3309861)) (node (lf 46731190509587) (lf 136901614182553) (lf 69825498701915) (lf 3219847)) (node (lf 119307817394313) (lf 125907571875973) (lf 1044962122311188646) (lf 119307817394313)) (node (lf 56627600613383) (lf 6241755149) (lf 1859795) (lf 56627600613383))) (node (node (lf 92918464454791) (lf 11879686289) (lf 999917878962176150) (lf 3309875)) (node (lf 99516071190675) (lf 16845856923) (lf 140202833862875) (lf 126454038577176)) (node (lf 51129237069845) (lf 12027664488512367419398) (lf 136904835899593) (lf 51129237069845)) (node (lf 22542538801160) (lf 14966989007) (lf 17114816699) (lf 22542538801160)))) (node (node (node (lf 4630814725) (lf 1417261) (lf 123709085556881) (lf 17249067233)) (node (lf 918820095555379332) (lf 103916265447589) (lf 136904298930377) (lf 3342667)) (node (lf 1677910023) (lf 8523341871) (lf 194620404039779) (lf 139650057355316)) (node (lf 88521156264080) (lf 43985364631560) (lf 16040911055) (lf 88521156264080))) (node (node (lf 4764852231) (lf 15906218125) (lf 14698569875) (lf 3293455)) (node (lf 10134659219) (lf 104465954128022) (lf 1126021967331868826) (lf 3178861)) (node (lf 1677901844) (lf 55531042054213) (lf 1892455) (lf 126458870415456)) (node (lf 125905692598437) (lf 1794253) (lf 1153052362061512880) (lf 125905692598437))) (node (node (lf 40134925950983) (lf 1450033) (lf 1761367) (lf 3227943)) (node (lf 46731190542357) (lf 4094124083) (lf 6510338135) (lf 85771570872336)) (node (lf 7969822186296669536392) (lf 125908377182341) (lf 136904835916005) (lf 7969822186296669536392)) (node (lf 11342766215) (lf 15906480325) (lf 2039929) (lf 11342766215))) (node (node (lf 110512261111943) (lf 3557187603) (lf 123709622509781) (lf 3277117)) (node (lf 117110136283283) (lf 4094124061) (lf 140202699612375) (lf 109961632350236)) (node (lf 270231922305826828) (lf 113812943986823) (lf 16712016041) (lf 270231922305826828)) (node (lf 92919941079177) (lf 16040845519) (lf 69827176546398) (lf 92919941079177))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118a3abc36d08c5 0x4fa3acc37309b6 0xa0c15f475b81ca 0x1d7e21584648ebb) (w 0x2823b0c5c50c05 0x137c234476387c2 0x1d9e07282988ecb 0x15523b4c36d08d1)) (q (w 0x174c308476b8bb2 0x62417681708edb 0x3f4007476f8306 0x115422b802d0ee3) (w 0x1dd6215844c8ee7 0x1dde27c837b08f5 0x1de6089835508b1 0x15123b2c1210ec9))) (q (q (w 0x42c22b477b8a3a 0x1c9424787348efb 0x122c25087228eff 0x172429747238efe) (w 0x1e062bd85348eff 0x17fa3c1c38108f1 0xd3c22a47858b8a 0x13ec1c1847a8f0f)) (q (w 0x1e2e0dd821c8f13 0x14623c6c34f08b9 0x160c2f3478f8842 0x1e4e2e1852e8f23) (w 0xeec33686b70d39 0x169410e4795842a 0x1e660ef82c08f2f 0x1e6e07f82850551)))) (q (q (q (w 0x3a3cec0ff001d 0x6ec157479f8706 0x85431a866e8f43 0x1e8e21a84568cdf) (w 0x14ba3d2c1df0585 0x1b4c32547a78b96 0xb24166870c8c97 0x1ea616686fc8e1b)) (q (w 0xf661d883d90765 0x11723d5c22f0439 0xb0a3d6c34f01fa 0xc9410e47af83ba) (w 0x1ece2f686028f63 0x113a3dac5db0581 0x19b410a47b78b9a 0x10fc0b784be8cdb))) (q (q (w 0x12fe3b0846482df 0x4bc3dcc12b001d 0x1ef618182988f77 0x1e723dfc1ad0539) (w 0x43c22e479d8226 0x10e41e1800f069e 0x56a3e0c773086e 0x97c19b47c3811a)) (q (w 0x1f1e08081628f8b 0x17723e4c3530a71 0x10641da47cb8bf2 0x179a3e7c34f0f9b) (w 0x173414c47d18596 0x1f5626e84628fa7 0x15c1c684350ee5 0x1f6630d85e08faf))))) (q (q (q (q (w 0x97c3edc3210669 0x1f7e369862a8fbb 0x7d23f0c0070cd2 0x1f7c34c47e3835a) (w 0x17ea3efc3bb000e 0xa242ee82bf05e6 0x1e2e3c582aa8fcb 0xaaa3f3c6d30d31)) (q (w 0x10ac3ea47e98506 0x95e12b80a68fd7 0x14323f6c1ad0a5d 0x18d431947ef89ca) (w 0x18d614280ca8c67 0x14aa3f8c0cd08a1 0x17723f9c44b0b92 0xa1c10e47f5850e))) (q (q (w 0x1324075844c8fef 0x1fee0d2829a8ff3 0x11323fec46f0bc1 0x8cc2db47ff81ca) (w 0x1ff430b42338b7e 0x20062f182b30ffb 0x1642401c4830bc1 0x8722dbc5b70466)) (q (w 0x4840a148058bee 0xe7a404c06d100f 0x4640a1480b80da 0x203e19f844a901b) (w 0x18ae316862b000d 0xe72316c06d0289 0x19c0a1481180da 0x205621d87ca9027)))) (q (q (q (w 0x16342c5821d0786 0x1c4c19f8716902f 0x206e33786d09033 0x16ea40ec25f0669) (w 0x1fdc15f481f8802 0xae440b482183ca 0xae62c681e51042 0x3c1b083bf0fc9)) (q (w 0xae429a8537005e 0x1f9614182a68573 0x1f923f0c7e10429 0xb2c3f44817838e) (w 0x19a633482149043 0x87234cc6990775 0x1e2a185c30d0616 0x20423c5c5d505de))) (q (q (w 0x186c3aa4823867e 0x15344008754904b 0x1640a248018aa2 0x20064128800904f) (w 0xaa2414c7b70535 0x8d4154482b8056 0x20be072829a905b 0x1f92418c0970311)) (q (w 0xb2c3ae48338596 0x20de2e38602906b 0x18963138625000d 0x1c74313c0e50289) (w 0x1d1a41cc06d0596 0x11cc23682b91046 0x78438788390bce 0x153c2a6805706ce)))))) (q (q (q (q (q (w 0x20042fe83870886 0xae637c83810e52 0x11b638484c90899 0x1be4400c3670ec9) (w 0x142a15cc2b90e72 0x46423448238992 0x20ee17d83369073 0x206a41ec42b08cd)) (q (w 0x180c12785990636 0x6b40fb481b8bfe 0x210624c85e6907f 0x16ea421c35f0a71) (w 0x3c0e485910f8a 0x87417785dd0872 0xbec1c683bd07ea 0xaa411a84830932))) (q (q (w 0xb2c14188210bce 0x153402b879d03ca 0xae4398854f0aa2 0x164607081448a9f) (w 0x1f0215cc2b90e61 0x1f0602b838d0932 0x1f5a3e2c0990165 0x1f063e083810906)) (q (w 0x1f523ebc06d0285 0x9ec15f48458b9a 0x21261af845c908f 0xdf4425c8090e51) (w 0x1ce40f0870f0df2 0xd4c3df8746909b 0x19c3748425076a 0xc0c24c814500b2)))) (q (q (q (w 0x1f041c6870901ba 0xae42a68057109a 0x1efe0f0870f0df2 0x1c24426c0dd0289) (w 0xe1c39487c100da 0xae438787bf0702 0x20fa15cc6f903c2 0xa242ee47bf80da)) (q (w 0xae438e47c18872 0x12442f342b98a9e 0x153e15c82d10a9a 0x153c39c87eb1049) (w 0x15342f1873106ce 0x179a2a7c2b905a2 0x9a43ed47eb893a 0xb443f5854e909f))) (q (q (w 0xa6215cc2b90a9a 0xc84301454f81d6 0x214e21a847690a3 0x17723f5c2d10fd5) (w 0xc3a17ac2f705ea 0x2440b142f785da 0x215e134833690ab 0x124442cc2d10bcd)) (q (w 0xb5616a85e690b7 0xc5211ac2350625 0x178a188c3110432 0xe94119431585a2) (w 0x20141fd85e1071a 0xacc3fe86130c2e 0x15442a6805703ca 0x178a1d2c54d0bc6))))) (q (q (q (q (w 0x189c39947fd8596 0x127c388872b00da 0x1ff438f85e1092a 0xe9437d874503c2) (w 0xc5615c854d062a 0xc5415c86210e89 0x153619c845c874b 0xc5618a861b0749)) (q (w 0x14b21d2c4f110a1 0x16e2388c29b0b96 0x179a2dcc5bf07b6 0x13c4234471f8906) (w 0x17242a2485186da 0x108c1d6485d88ce 0x59c0b4879490bf 0x218621083ac82d3))) (q (q (w 0x86610b82190651 0x20ca431c2eb0625 0x11d2415c2831056 0x11e2432c43b09ea) (w 0x3a433c135087a 0x1b5c3424869826a 0xb02435c6a30d0b 0x1e52436c05500ae)) (q (w 0x1552437c5950b2e 0x15ac2f348718a42 0xafc12a81e890e7 0xaaa43ac5db0f6a) (w 0x21de08381630046 0x145a43cc4170a31 0x15f4390487b8826 0x21fe04387c690fb)))) (q (q (q (w 0x572440c4f10ea9 0x8d2441c1610042 0x8d615582a905d6 0x119a442c1e50579) (w 0x11fc42948878852 0x222e1b684669113 0x155a3d5c2530f55 0x13c43af488d809a)) (q (w 0x18ce3198006911f 0xe82448c4fb08f5 0x79c160489380d6 0x225e1758328912b) (w 0xc4a3d8c3270f61 0x72415548998436 0x96612c82bc9137 0xa0c3ae82550581))) (q (q (w 0x227e28e8546913b 0x225e3ae889d112d 0x11da416c82d0555 0xbbc2ee48a189f6) (w 0x22963d8875c9147 0xdb4453c51d0a91 0xa0c44b82a89153 0x22ae1a981cc912f)) (q (w 0x1772456c2ab08b2 0x14c15e48af818a 0x162c1a885349163 0x22d629085529167) (w 0x201245bc02508b1 0x22e630b86150b4a 0xd2c1dd87e70d0d 0x1ca419f87468fcf))))))) (q (q (q (q (q (q (w 0x9c11b81cc9177 0x1d8e0148762804f 0x1dda027c04f04ad 0x121c3c44257890e) (w 0x1e26165882a8eef 0x1a415c12110a1 0x18a400346318c62 0x1e31780068c53)) (q (w 0x852317c6650429 0x19ac10a46658cce 0xa0633b8280842b 0xeea333c6950775) (w 0x1a6c1dd466b8d2e 0x1a5634e83ba8cef 0x147a1ddc69f0775 0x1aec28f46978d7a))) (q (q (w 0x147e35c851e8d37 0x17ca34ec6db0be5 0x1b5432d45f38db2 0x18be36a862e8cb7) (w 0x147a333c6d50ccd 0x1b5c322451f8daa 0x194e36b86528c8b 0x1ab233dc6d70cf5)) (q (w 0x1b5c360469f8dae 0x18a636b86288d5b 0x19aa332c6d70cc9 0x1b4c323466b8dae) (w 0x195636986548c8f 0x1a1a32fc6d30cbd 0x1b4c34746878da6 0x1e36680068d1f)))) (q (q (q (w 0x19da10ac6cd0429 0x1adc31f46778d9a 0x193635b864c8c7f 0x1a42344c6b70d11) (w 0x1adc35346918d6e 0x1ace35b86b28d4f 0x1a52318c6b70c61 0x1a0432046958d6e)) (q (w 0x196634086588c83 0x198a327c6810c9d 0x1a0431d46638d02 0x1a062e5829a8c77) (w 0x14c235bc1ad0e21 0x1e9c14b46b9835a 0xc0c38446bb835a 0x9fc13e87e08d7b))) (q (q (w 0xa7414c81ab0d83 0x15cc1a983b48d9b 0x1b560f085568da7 0xaa236bc2350579) (w 0x17542fb882d0626 0x1b6614282aa8bef 0xcc236dc7b1057d 0xc0c19b47118642)) (q (w 0x10842c083b28f4f 0x22f6181871090a3 0x14bc11283d10f29 0xdbc31548bf8a5a) (w 0x230623284690866 0x230e27784e90d29 0xaaa462c12f001d 0x3a463c2830382))))) (q (q (q (q (w 0x232e3da88c983be 0x13f4466c4130a21 0x234621c800e919f 0x82415e83250f55) (w 0x16742b4876b0416 0x9c0c448d383c2 0x10b43ef4027855e 0x37c0a248d5885e)) (q (w 0xabc0d2852e91af 0x114422580cd0b92 0x236e3db829891b3 0x1f8246ec4830bc9) (w 0x1eca46fc1d503ae 0x36c0a247b389ae 0x238e26c850a91c3 0x142a472c4c10895))) (q (q (w 0x239e26084d789ae 0x4fa471c4c111c5 0x23ae06988e98236 0xa0c06681a50559) (w 0xc2410a867e91db 0x19fe0038648842b 0x18c226bc4c309ad 0xcfc1d048ef819e)) (q (w 0x20c05a48f180da 0x47c0a148f3812e 0x33422b48f580b6 0x14c4031834891ef) (w 0x4dc43448f983f6 0x914123860090d3 0x914123860491f7 0x7dc020862491fb)))) (q (q (q (w 0x38c06985290286 0x102c226844b00ce 0x1b1433386a7085a 0xf2c1f385890d7e) (w 0x894294c50f0a16 0x47c3ef48ff8726 0x240e06681449203 0xab2482c2690815)) (q (w 0x1040fb49078506 0x19aa484c05b0286 0x9a420586a311c6 0xd14287850b07ce) (w 0x23fe1c988ff0fe6 0x242e33386bf0b11 0x203a486c2250796 0x8944868529085a))) (q (q (w 0x14a6287850b07ce 0x23fc29488bb0fe5 0x23fe03181f68a53 0x14c2486c2251215) (w 0x199c350490f803a 0xe0423a49118816 0x245611285889227 0x741a486330d15)) (q (w 0x10d42408476922f 0x246e0c783309233 0x21a248ec01d0289 0x10d424089190ef2) (w 0xd0c26c8900923f 0x46423e83671022 0x101c0a281430172 0xf9c48f872900da)))))) (q (q (q (q (q (w 0x142c39884d3086a 0x102a294c5290a1e 0x19fc079486b90d6 0x247e02185488cff) (w 0x24861238243113d 0x248e03180e30289 0x2352492c51d0a59 0x249e2268451068a)) (q (w 0xfce1f683f30a89 0x18ca48ec0631239 0x6bc0a281430172 0x10448f492983e6) (w 0x19d63158674923f 0x2452495c3c70691 0x16742df492d8796 0x24be28e852a8b7f))) (q (q (w 0x23fa487c1af121d 0x1afc36386251252 0x24a647a892891ff 0x24c61e783d50a61) (w 0x24ce06980cf09a1 0x1a6433b862b0d62 0x24de1ea890c926b 0x24e648a866f0d8d)) (q (w 0x3ce26084c301e5 0x24ee18d85ef0c05 0x131c265811f0cfd 0x243c480493d8172) (w 0x240605c84ad126e 0x18ca49fc449122d 0x12b41dd893511d2 0x25061ea852a926b)))) (q (q (q (w 0x33c34386af09a1 0x1abe224893f0692 0x24060a189010289 0x16742b383810aa5) (w 0x250e28e891e927f 0x7cc29484e31201 0x1914079866a9203 0x116a322c40b0d46)) (q (w 0x3cc1dd4945886a 0x23d449480070c92 0x51405c81af051a 0x652003c1f30286) (w 0x19a418c833105c2 0xfac079c8f50c56 0x14a4480850d000e 0x2e40d7826504c2))) (q (q (w 0x24f40f98143028a 0x7cc0d78143028a 0x24d2003c529051a 0x245429846499262) (w 0x1a8c34286ad0692 0x1434322840b01a6 0x4fc49889090c92 0x19160a1806300da)) (q (w 0x1b1447f86b31265 0xee43578531122a 0x1b403181f10c8a 0x24c44848143027e) (w 0x24ac260866a83e3 0x1a1435689150a62 0x1916498840b0d46 0x197448a892503b5))))) (q (q (q (q (w 0x2e431986290d8e 0x1432342c1f7028a 0x5fa322c6490c8a 0x46c079417f85fe) (w 0x1914271850d07d6 0x2424132868500da 0x9a413081f11262 0x196c0ed40f3851a)) (q (w 0x14bc48a851d0d7e 0x18c48e81f70a62 0x1c484893101e6 0x17fa003c2610a52) (w 0x3ce270850d07d2 0x14320f8c0b90cfd 0xbc00743eb87d6 0x1e00387468a53))) (q (q (w 0x23e40ed86630d15 0x6bc03181fa8c8b 0xc2406788e88c93 0x18bc33686790c62) (w 0x249403686448cb7 0x8ac0fa81fb1262 0xb7447a865b0352 0x19163248337066a)) (q (w 0x196e21a84810f05 0x191433cc31d0669 0x46c3144645851a 0x4fc48481db0cba) (w 0x7d429889250892 0xb7410a81a90456 0xc7414684c90c92 0x1c3228337066a)))) (q (q (q (w 0x1a162ce85588c8b 0x1ab60a288ed03f5 0xcd40a1818f0a15 0x69429846af80da) (w 0x34c31586a48d7f 0x16c03389270816 0xf1c1e587f28d4b 0x1a9441d86ac91d3)) (q (w 0x142c1f388e91246 0x10446a46a58a1e 0x100c0a181f90896 0x51407183a111d2) (w 0x166241dc06d067e 0xf1c43548ed8d96 0x197c0ed486b9256 0x924334851d11f3))) (q (q (w 0x8ac19a81f50a5e 0x21ac48381a50a62 0x1ab409f8067019a 0xcd418c82fb031e) (w 0x23d41f38649066e 0x1914285850f000e 0x14c600386450d5e 0x1a92300c5ef0c01)) (q (w 0x14c432280071076 0x161c2e040078e8e 0x984132866c8a63 0x192618f83348c8b) (w 0x1a962d081e50aa9 0x1ce2356c4e50a15 0x100c2864007800e 0x20ee03683a08d5f)))))))) (q (q (q (q (q (q (q (w 0x22b2435c5d10c31 0x1de414280ff105a 0xe0c09b8478915b 0x240621a847c91ff) (w 0x1e52483c2ff0661 0x10b422549099276 0x6061e68180923b 0xe721e6c3210c09)) (q (w 0x147429749298686 0x120421a89129257 0x24ce2c985fe9227 0x159c49ac3810765) (w 0x251e07f8456927b 0x1d524a4c3e70a15 0x1e240e6494b89ca 0x18aa4a6c2cb0fca))) (q (q (w 0x23d647a88eb1246 0x148c41a860d0bb9 0x17942b2846b08e2 0xb2c141861b0ffa) (w 0x11c62c9889e88d7 0x7e2306c42d11c9 0x101c28748e584c2 0x120c22b494f898e)) (q (w 0x186c4014951886a 0x25562ea82aa92a7 0x255e08c836708f9 0x256623e85d70aad) (w 0xec24adc37b0785 0xeaa1ecc3d906ca 0x11624aec3b3004a 0x4dc23d495f81fe)))) (q (q (q (w 0x168c2db49618706 0x259604d818892c7 0x259e088830b0551 0x19e24b4c05d0285) (w 0x248419a426384c6 0x6c32a81b48cf3 0x25ae1b5839a8cab 0x143a1f9c3f30a19)) (q (w 0xf942a249499292 0xfce1f9896d87d2 0xaf24b7c4e30a19 0x13fc23a497183ba) (w 0x25d6214844c92e7 0x11424bbc2290369 0x15524bcc34701c6 0xc562fe8553062a))) (q (q (w 0xb0a4bdc4090a19 0x40c154497d8232 0x260630e85e492ff 0x219a4c1c3fb0721) (w 0xcfc1ce49858702 0x2626026838e930f 0x57a446c04b1119 0x11da4c5c2c10096)) (q (w 0x1ed423c498d8266 0x1f400747b58266 0x264626f850a931f 0x11dc4c9c3fb071d) (w 0x265e21e8479132b 0x26660ae804902c5 0xd2a455c3551155 0x7324cdc6250d06))))) (q (q (q (q (w 0x116a0e6c2ab105a 0x71c29b499d886e 0xae42aa499f8b1a 0x137c28649a18aa6) (w 0x269629085369347 0x186c4d3c5710bc5 0x96612d82589353 0x20d24d5c43508f1)) (q (w 0x7a2458c2831162 0x157c2f149ad80a6 0x26c6114890a935f 0x26ce08e81230c65) (w 0x26d634c83bb1182 0x15de2bb848d0bcd 0x185c30a82591009 0x123443942598f62))) (q (q (w 0x26de19f852e90e7 0xd4c22a49b98a3a 0x11fc3d149bb8926 0x205e1868816937b) (w 0x26aa4dfc10d1135 0x108428b49c1826e 0x12b425a844c8a2f 0x270e29085dc896b)) (q (w 0x115a46bc06d11ad 0x4fa4e2c455005a 0x9a419a49c781be 0x272e06e813e9393) (w 0x208a4e6c6210a21 0x125c3be49cf89ba 0x108424385108efb 0x43c1aa845c93a3)))) (q (q (q (w 0x2756213851493a7 0xaba1bec37d0aa5 0x18424ebc2d30386 0x8e40e549d98b3a) (w 0x2776048815e93b7 0x1e424efc35308b1 0xfec23c479185ae 0x15f43ec49e188ee)) (q (w 0x153e181854e8fb3 0x17824f1c5650bc1 0x15423b49e58abe 0x2940ca49e788ea) (w 0x27ae1c4847a93d3 0x1e424f6c6210bc1 0x12043c34791894a 0x41422b4787886a))) (q (q (w 0x27c620883b493df 0x11724f9c4bd08ad 0x27de08589f586a6 0x115a4fcc4fb0a21) (w 0x4c44f549fb8872 0x10e44ef49eb89f2 0x27fe1c0855893fb 0x279a500c2690659)) (q (w 0x10f43c14a038876 0x16160f58584940b 0xeb2503c3170661 0x4c423d807d07ee) (w 0x282e1c784749413 0x1e8a4fbc49b13ed 0xb12506c10b090a 0x10ec23b4a0f862e)))))) (q (q (q (q (q (w 0x14e44ed85349423 0x10841da49db8bae 0x285618183309427 0x5824fec0f913f9) (w 0x4bc4c54a1780fa 0x2866126859a9317 0x7ea50dc61b0bc5 0x7841604a1d84d2)) (q (w 0x288608582aa943f 0x288e025804d0f69 0xaaa1dfc3bf0a05 0x582512c1c301ee) (w 0xcba513c4a10122 0x1a9c3304a2985ce 0xb1c15446a7881a 0xb1c0e187e89457))) (q (q (w 0x20e04183ac945b 0x187c1de841312c5 0x28be083800e92c7 0x15c442d4a3181ee) (w 0xf5425683ba9467 0x152412681d8946b 0x148436a4a378a8a 0x36407686329473)) (q (w 0x103c20b83c29477 0x1b063608298882f 0x20b24b9c43b12e5 0x122c23d4a3d820e) (w 0x158c51c4a3f8266 0x85c10d830e9473 0x29061f28378861f 0x12fa521c6950be5)))) (q (q (q (w 0x22ba25fc4f10642 0x8c410148af85e6 0x842bf820c948b 0x2926066862c948f) (w 0xafa3ccc1370f31 0x4fc1988119062e 0x12fe09084be9497 0x293630c84d308c9)) (q (w 0x1192438c1e510e1 0x148449f47858f0a 0x29460338144949f 0x294e2c984d30c2d) (w 0x178a52ac3df06c1 0x10e44564a578c3a 0x29661ca8508915b 0x296e097807b02b1))) (q (q (w 0xc5252ec35308b5 0xb3c2f343158b3a 0x1e3e250878e94bf 0x129a42ac4a110a9) (w 0x29860ae81590122 0x173a2a6c0cd0a99 0xf242684a638bda 0x1084249851894cb)) (q (w 0xf942e287d494cf 0x159418a40f381e6 0x28160968a04862b 0x207a534c48f0f05) (w 0x108c479481f8b26 0xb2c45848f38336 0x27f624d89fc9163 0x231a502c48f1409))))) (q (q (q (q (w 0x187c46748c7858e 0x28961698a24919f 0x265a52dc2cd14b5 0xa145124997801a) (w 0x23a61e488e8944b 0xf661d8802d07b1 0x232e43388cb08f1 0x29ae26084c70775)) (q (w 0x23ba536c51d0fd9 0x16c0fb40db81b6 0x187c4ea48ef83ae 0x29be16785e293ab) (w 0x1792538c5230bb9 0x28ec5354a738596 0x29de4078a75889e 0x29e6219811d08cd))) (q (q (w 0x15fc5374a7b86da 0x1084249851094fb 0x2a062e4844c94ff 0x11924bfc2d312fd) (w 0x4b40074a83823a 0xe8c22b4a858262 0x189432180ee8747 0x2a2611081b8950f)) (q (w 0x2a2e27284df0e75 0x11f2303c6070bb9 0x107428a4a8d89f6 0x28ae1418a2a951f) (w 0x2a46029805708f5 0x2a4e024804d08f5 0x20a54ac38110c9 0x13a4232408386aa)))) (q (q (q (w 0x1a4c1bc4a978242 0x1d9e13e87669533 0x142a22dc5d708b5 0x297a54dc50d0792) (w 0x77c1054a9d8af2 0xb3437c4a9f80f6 0x2a8e33b86b09543 0x99c3ca4a6594ca)) (q (w 0x2a962868a9b1222 0xa5a553c76b0581 0x10243744aa9835a 0x8bc2dd4aab8e52) (w 0x189431b4aad8472 0x195a039c0730c6f 0x762557c1b70c62 0x18120ecc6690cbe))) (q (q (w 0x123452f4ab189da 0x12c45214a5f8b06 0x11da521c5cf124e 0xa6a23bc43d026a) (w 0x8c1024ab3835a 0x8f40c44ab58416 0x2a4c0ad423f847e 0x4cc4294a938262)) (q (w 0xa6400d8aae90a7 0xda42314aaf852e 0x28ec34b44ed89da 0x4fa55bc36d06de) (w 0xb1c3f24ab98242 0x78c1c585569577 0x2afe24787c2957b 0x1a62543c0b9150d))))))) (q (q (q (q (q (q (w 0x1fda560c4db09aa 0x1fde16186db03ba 0x144a561c7b10c31 0xcec3ef4ac587b6) (w 0x13c40908464958f 0x2b2e026838c9593 0xde2566c55d0aa9 0xb02567c6990d1e)) (q (w 0x3940a04ad18266 0xaf44d682be95a7 0x2b560848162935b 0x20e254cc6331531) (w 0x58241cc2c506ce 0x3d40074ad78266 0x56c56dc10115b3 0x10d44e24add832e))) (q (q (w 0x89c115852c95bf 0xa4016876e95c3 0xbf4180866e8053 0x2b963b0875695c7) (w 0x237a573c08d0765 0x2b9a574c27d04fe 0x18dc0384ae7891e 0x2bae11383368c6f)) (q (w 0x56a576c06d03f5 0x7d24c4c4791312 0xc5c4be4aef91be 0x2bc630f861092fb) (w 0xcda579c057071d 0x42c1544af5852a 0x2be619f844e95ef 0x25de29789770a55)))) (q (q (q (w 0x2bee0d4826503f5 0x2bf60d783470a5d 0x2bfe0eb8375114d 0x143a580c01b0a5d) (w 0xcf6203833d1282 0x9ac032805d0ce9 0x180618d86008ceb 0x19b2581c2c70eb9)) (q (w 0xeea582c31f0636 0x43c4244b0787de 0x2c2613487a69093 0x1e52585c5c30a8d) (w 0x1ac1cf43e987d2 0x2c3e04b876e961b 0x2c46124824f0a8d 0x2772589c10902bd))) (q (q (w 0x10143ca4b15891e 0xcfc3bf440584c6 0x17343fc477f901e 0x3b43154b178a9e) (w 0x16c09181409633 0x2c7602281f89637 0x2c1258fc3790076 0x2a1a590c337060a)) (q (w 0x10ac3af84630086 0x4c0d781fa9647 0xb74113866c835f 0x7e40fd86310492) (w 0x4f40918335066e 0x7d457581b8964b 0x18cc1ba846695d7 0xdc41e4b279366))))) (q (q (q (q (w 0x2ca60eb837503f2 0x1f9c3448b051561 0xb7c1974b2b8696 0x14aa596c28105ca) (w 0x1a641a2844b146a 0x1d7c23383ed096e 0x34c071842b164a 0x18c43158b2d0b9e)) (q (w 0x34c071842b164e 0x112a25bc51d1652 0x166a295c3451282 0x7b444f88a707de) (w 0x1b1c3688915124a 0x139c49d49419242 0x227c2ca866d0776 0x250448a892503da))) (q (q (w 0x99459386310d8e 0x38c273caff04c2 0x10ac28e852b01a6 0x7d40d4886e922b) (w 0x1ac426741a9913e 0x1ad426746778cee 0x119c23189b3096a 0x10ac226844f079e)) (q (w 0x28d61dc84ce8d63 0x245414684b71571 0x16c58e49159572 0x2c764d9863308ce) (w 0xc2612483090659 0x2bec0fc81db0426 0xfb41bc4b27827a 0xfb458f4b2988ce)))) (q (q (q (w 0x2c94215875f08ce 0x38c2158b1d0d26 0x2c9c3af4b2581a6 0xeec33e865d095a) (w 0xdbc1b4862b0c52 0xcfc40788e91022 0x10ac58e8b2511e2 0x34c07180df051a)) (q (w 0x2c96090875e8cfb 0x1a4c59281211651 0x34c071842b0c66 0x48c02d8142964f) (w 0x1032593cb271653 0xdbc1b486330d52 0x23c419f88e91022 0x9a406980e3164e))) (q (q (w 0x103655c89150cfa 0x147425b852b09cd 0x12de06980e30856 0x142c1f284c10d31) (w 0x10ac28684631536 0x29ac474850e89cf 0x139c26d8ac10cfb 0x1aa609189b30c56)) (q (w 0x136c02d806d1531 0x1aa43af84670286 0xa3420684b70856 0x1c3c55c80d301c6) (w 0xb961728280881b 0x7dc0fd824303b5 0x1aac1f68666896f 0xf3c25a84cf0d62)))))) (q (q (q (q (q (w 0x1aa6215844d089e 0x119c358c04503ed 0x133a48ac12300b6 0x8441404ac18d56) (w 0x83c0ed42118372 0x12dc54481b903f2 0x2c9e33184b68373 0x266c40583e70775)) (q (w 0x248c230811d1366 0x12d458d844d079e 0x10ac227840d164a 0x2a2448a480b827e) (w 0x245632c8b1d0c66 0xc6419882e10321 0x2c6e1308645014a 0x6e258ec5f30b9d))) (q (q (w 0x18a4318865d0cae 0x150434e85ce965f 0xcd45758b2d05ba 0x19c54b8b1b066e) (w 0x195c48a88f50c7a 0x119c02d8a990c62 0xa3406980e30856 0x1034278880700da)) (q (w 0x48423383ed1016 0x7e2206cb250856 0x266a31ec1f71512 0x512405c017072e) (w 0x10343874915802e 0x19145908334881b 0x202c0a24aeb9276 0x2c862a186049637)))) (q (q (q (w 0x2ae420680e50e39 0x139e31584e6881b 0x29ac592c3e50a19 0xc040d8829c9663) (w 0x18142588b068363 0x2c1e3188b050c06 0x3941a381b11366 0x2cce091811d079e)) (q (w 0xe9259ac0e51571 0x1a545754b378962 0x2ac2560c6671582 0x2cdc56083ef0642) (w 0x113c231844d079e 0x25045964ab18856 0x173c05d86310c66 0x83c18449418a3a))) (q (q (w 0x9a40fa81db0426 0x18ec29384b700e2 0x1a4c2e7867b0cc6 0x2a641bc80bb0d1a) (w 0x118c184c0431282 0xee425884c5079e 0xd1c3af840d0856 0x4943194527867e)) (q (w 0x19ee021863b8776 0x17444a0c7b10c25 0x159c2ce85530466 0xcfc378861f0842) (w 0x1bdc379842b089e 0x103437d867b06e6 0x118c1b383cf0ebe 0x113c5588527068e))))) (q (q (q (q (w 0x227a33dc42b089a 0x24342cd892503da 0xbfc173832f113f 0x14742e78a430426) (w 0x1b2405d8379099e 0x19ac319868f0d56 0xf3c1dd86990cce 0xcfc1a38043089a)) (q (w 0xeaa109c42b089e 0xcb2173c5670842 0x59c0bc8a438c8a 0xc5c35584cf032a) (w 0x4943ae86310c4a 0x10c1e781190592 0xd1c3af842b08c6 0x19ec10983f10a4e))) (q (q (w 0x2ac4226844f0a4e 0x5e621584630ebe 0xd9c1b982e70e31 0x1c5440c84a10c76) (w 0x10c1e7833902f2 0xd1c292875f08c6 0x11342278ab10a4e 0x6e20bcc67b0856)) (q (w 0x199c34c86510cbe 0x194433181b88427 0x266a28fc51f0d2e 0x149e02183cf024a) (w 0x147c2e784b10425 0xdb4109cb2f0176 0x10ac2938369072e 0xb0228fc043079e)))) (q (q (q (w 0x173c13d85278592 0xc640ca463b8962 0x190426780a502d2 0x199c1dd87950d56) (w 0x15045938696814b 0x59c0ca464183ee 0x1a7c33284cf0632 0xfc41b984b70cba)) (q (w 0x10ac320863b014a 0x74c12180430232 0x7ec132826903ee 0x147c00b801f0e3a) (w 0x10ac23183cf0ebe 0xd041b487de814b 0x1134052844e82cf 0x10340bc86f90856))) (q (q (w 0x5e63198b06814b 0x1e5228fc40d0df1 0x18ee49d8261164a 0x19061b981d50f29) (w 0x18ea331c8f90cd1 0x2b8419b463b84ca 0x130428e81a90c82 0x19ee5928ace8353)) (q (w 0x10c49d863b0352 0x13043af842b08c6 0x227a0d4c33f079e 0x98434a8acf0d9e) (w 0x1a5e1f289a28c77 0xb8c514463b8c76 0x1a5c34a83090be6 0x173a184c0430c76))))))))) (q (q (q (q (q (q (q (q (w 0xf3c18445f385c6 0x13043af842b08c6 0x6a419f83470992 0xe5c10941a9881a) (w 0x10ac3ab834106d2 0x7ea109c043079e 0x5c00f89a3120a 0xf3c33387e70d42)) (q (w 0x84c34b83098982 0x1d7c21584630352 0x10ac226844f014a 0x6a60f38556814b) (w 0x3a426284cd0fbd 0x4c00d81fa8427 0x1a5e16486f88c77 0x197c25b83211641))) (q (q (w 0x7dc13082650cd2 0x10c009801b0c76 0x1a8614185268d3f 0x183c3d8823f0b79) (w 0x66c4ea861f058a 0x1bb436e8283084e 0xb02376c6f30df6 0x1a8437647198506)) (q (w 0x7dc12f826903a6 0x2c8c009801b0c76 0x1bb63af8119019a 0x19140fc80ab00e1) (w 0x65418e831903b6 0xf941f8836906e6 0x18c431c865d0426 0x3a40bd81770c52)))) (q (q (q (w 0x118c02180b90dda 0x1a12038c75f0856 0x1a8437c40ab8ace 0x197425b417b8232) (w 0x1bb63188aea87e3 0xa7240cc33b0775 0x20da44fc1a70602 0xa6c14e81fb0656)) (q (w 0x19a247cc017003e 0xa5418081f5049a 0x1914190832f0c0a 0x3b406c862b0c62) (w 0xf3c47c8178920b 0x2a1a0bcc44f113e 0x2e4021869f0dda 0x118c20680a51276))) (q (q (w 0xa7234fc75f0856 0x19a2376c1a70446 0xeea376c6ed11fa 0x181430183ef0bda) (w 0x172c570880a91f3 0x69c14d829d03f6 0x1bb447c83230cd2 0x19bc47c46ed9276)) (q (w 0x19da405c2610656 0x180c30285ed07de 0xdb40ed81f89453 0x1a2432f834b072e) (w 0x28a418f8b050cd2 0xa642a781ad1016 0x227c0bc827f0536 0x1d7c23180431276))))) (q (q (q (q (w 0x10ac226844f079e 0x202c00181789017 0x10ac2318043089a 0x24ec482480b8ebe) (w 0x59c55b8a62920b 0x364215833f0676 0x1a7c482880a94c7 0x1d7c21584630086)) (q (w 0x7419f8b2e9017 0x10842b983aa920b 0x8ac2c44ab18942 0x8ae0d686b7053a) (w 0x113422783cf0dd9 0x118c02186330c56 0x12da376c75f0856 0x1bb2560c39706da))) (q (q (w 0x6b41a3829b04fe 0x5e2575c42b089e 0x12da0bcc29b04fe 0x7dc33486410cbe) (w 0x1d643ab87e68c83 0x17bc16e8602960f 0x2c1412686048bdf 0x1e541cb88fd03f2)) (q (w 0x131c2608acf0d2a 0xda45954b218bde 0xa645838b2107de 0x6ac0d386ed04fe) (w 0x113c3af84630086 0x113457584c70982 0x10c22681790856 0x5e63af842b08c6)))) (q (q (q (w 0x5e451d8b310a15 0x1d7c21584630086 0x22d20bcc80b0d3e 0xcba34fc55d0b3a) (w 0x1bb63348645063a 0x12c42e7827d051e 0x266c1b681670d36 0x6ac0d6862b0c62)) (q (w 0xa3e02183cf0856 0x98c560863703f5 0x18c4334865d0c8a 0x202e021862b0c52) (w 0x18fc1dc84b313d1 0x1914134832b0c82 0x5c0fb81fb0486 0xa6c14e827d1016))) (q (q (w 0x10c1e7889f051e 0x10ac231844d089e 0x1a5434d428f8ebe 0x2c721dcc36906da) (w 0x18fe1b483b90d2a 0x2943af8125051d 0x18ac376428f881a 0xc6417446418c62)) (q (w 0x36425884b30c82 0xa5414981a701da 0xbf4258869c8d37 0x190234ec2970b9e) (w 0x9f41488645045a 0xc74334422d8c62 0x18dc0fc46418632 0x19a40ca80a30496)))))) (q (q (q (q (q (w 0x190419682ff02ea 0xe5c48240a38c56 0x7cc1d0417586da 0x1904267832f0792) (w 0x3ac0d382950d36 0x7ce2248a3b0d6a 0x7d4197831d03b5 0x92e13e82910c8a)) (q (w 0x28ec21581f30d3a 0xcc20f9cab706da 0x69c14a832d8c82 0x2e407686378c56) (w 0xedc51a469b8086 0x173c14883368d3b 0xba22a0c1f50a82 0x191432082fd04fa))) (q (q (w 0x12c4259854104ca 0x2bba174c6310c56 0xa5c18082fd0c8a 0x133c1eb83d5045a) (w 0x1a7454c863105d2 0x3ac21581f30d36 0x28ec35a86310c56 0x10c07686290cba)) (q (w 0xc042c441f38172 0x6b435c86bb1262 0x28ec363844903e6 0x17c452141f38086) (w 0xa542e781670c82 0xcec56081a70526 0x18c4315842b156e 0xba607686290cba)))) (q (q (q (w 0x202a1ebc0b90c6d 0xa5c259c30105fa 0xf441e983d7045a 0x2e407682e91336) (w 0x19142a0422d8086 0xa5c2e3827d0496 0x112c11681ad0966 0x1974318842b03e6)) (q (w 0x2e402180ed0c52 0x118c1478179081a 0x1a9a0f9c75f0856 0xe8425b82690792) (w 0x2c8c009801b0c76 0xdb40ba844b0426 0x19120bac42b06d2 0x18ac0518641120e))) (q (q (w 0xc1419b40a38c62 0x2c8c051822d84ca 0x10ac23180430172 0x6743e140a38ebe) (w 0x1bbc38986e10942 0x112c13480710e2a 0x5d4051801d0c76 0x4640668179081a)) (q (w 0x118c021828f0172 0x1c60f9875f0856 0x113422783cf1335 0x5d640c844a8147) (w 0x10ac53a83950a19 0x112a0bcc3690086 0x5e6215817914b2 0x9fc31f85f30531))))) (q (q (q (q (w 0x7ce21583b902ce 0x131c5358a3b089e 0x92e1b4842b0982 0x10ac3af817908c5) (w 0x118c592830882f3 0x139a147c1790856 0x118c02180b901da 0x113c174c75f0856)) (q (w 0x1422147c42b051e 0x2e4076899b078e 0x10c147844d0896 0x5e43af842b08c6) (w 0x5ec38e417980e2 0x4c00d81f703a6 0x1324206875f1646 0x142c0bc80a500e2))) (q (q (w 0x1b1c115417980e2 0x131c1a3827f0c66 0x6b4226844f0536 0x118c3af804305d2) (w 0x5ee0bc842b00e2 0x6bc4878b251219 0x130426384c91646 0x2940bc8071081a)) (q (w 0x296215846302f6 0x1c6052850b00e1 0x1ba439484011619 0x187c4ea878f0a2a) (w 0x1ba40c78a00814b 0x2940cc819d0d7a 0x134c23087430df2 0x5e613e8644814b)))) (q (q (q (w 0x2ac4394836f03e5 0xd9c3a186f90e8e 0xf3c25a80a508ce 0x10ac2278339089a) (w 0x59a052c75509be 0x28ea0b3c33b06de 0x59c1dd8467024e 0x5ee06c842b0676)) (q (w 0x5ea0d7c4a10a2d 0x224a0bdc4ef09d2 0x275428a86e90802 0x6640d7872902f6) (w 0x3ac38484d30c3e 0x7ce26f8742835f 0x2940d7c6f9035e 0x2963aa840d00e2))) (q (q (w 0x1b1426d86b30d39 0x24c42c4890b0606 0x1adc25a889f053a 0x8ae0d6842b089a) (w 0x7da147c03b0d61 0x6bc11542e9806e 0xba20d7c40d00e2 0x8ae14784670082)) (q (w 0x29605281af0ea9 0x29403885fd1101 0x6be02f839e814b 0xa3e0d383070539) (w 0xba6290859d1599 0xc1e1b7805f0739 0x119c44583970371 0x6e61a586330176))))))) (q (q (q (q (q (q (w 0xa0417282df0661 0x198434181b90006 0x1a5433383bb0cae 0x113422783cf096a) (w 0x8420dcc4ef0856 0xf9c0d742118cae 0x1a2434a834b07da 0x14000822b0422)) (q (w 0x113c25a83cf0372 0x294038842b089a 0x59409280bc800b 0x19140b4817e817b) (w 0x7dc0fd81d504ca 0x7c00b8019096e 0x19dc33080bd0c66 0x13bc1e786950776))) (q (q (w 0x113c03884b5000a 0x195a002c42b089a 0xe7c31e834b0d12 0xf9c23380370082) (w 0x119a00cc00107da 0xdbc02f863d0082 0x6434a87e70cae 0x12d41e780050002)) (q (w 0x1c4215844d089e 0x1603884df014a 0x226c41687bb1149 0x1d1c3aa86970506) (w 0x33400cc71d0df2 0x59606b8212817b 0x1c420684f10179 0x14d2002c005014a)))) (q (q (q (w 0x4c1d040bd8aba 0x2f629080bc82d3 0x120b4c3c902d1 0x147425b400583d6) (w 0x4009801b15fa 0x6323865f01de 0x1c2077c165089d 0x3a0bfc1eb09be)) (q (w 0x1c2405b819910fe 0x128438e86970002 0xd9c17340018df2 0x2bfc093874d08ce) (w 0x406b8633035f 0x128434c83bb1316 0x1ca427784e90506 0x1c7437c87430d2e))) (q (q (w 0x5fc20680a500e2 0xce422680cd101e 0x7ac2258345068e 0x572000c0050856) (w 0x12840cc887f0f72 0x64418c86448373 0x1a3c233803f163e 0x230c34c8aff024e)) (q (w 0x1c24266816502ee 0x1ca4250898b0372 0x1d0c25680050856 0x7ac03884ef02fe) (w 0x2754374403f819a 0x1c2447481991126 0xfc18381650cee 0x12b400284d30892))))) (q (q (q (q (w 0x1c4277817f0e86 0xd9c430403f83d6 0x4940078467010e 0x128434c862b016e) (w 0x1f44368860816f 0x22ec25081af016e 0x113c19c8347068a 0x1a5c2778283007e)) (q (w 0x149421587430eaa 0x437c84ad000a 0x7ac206807102fe 0x13c40f580a50e3a) (w 0x1a12000c1eb00e2 0xe6a002c1e10ad2 0x14da01fc3ed07ce 0x15d40df80718b1a))) (q (q (w 0x6fc2c6853c814b 0xb1c28f40b78aea 0x5de48f8a36824f 0x50c319803b08cd) (w 0x5fe21580d31366 0x1b8a093c2c9024d 0x88419741918116 0xcda0d7c297155e)) (q (w 0xc0433641b98442 0x5fc1dd41d585fa 0x84630f825883ef 0x84e37980e50e29) (w 0xd1427784e903ed 0x10ac226844b12f2 0xabc11d821083ef 0x4ac00781c10062)))) (q (q (q (w 0x1284141898b02be 0x3343ba42118122 0xce445d82110477 0x84609380010e1e) (w 0xd9c1b680050e99 0x74c453874c84b3 0x128404888508503 0x1be4108844a8593)) (q (w 0x134c215852503ee 0x7de26f87430eaa 0x7dc3a3823b1459 0x1ca20fbc0010e1e) (w 0x1c240cc885502f6 0x39407586f91542 0x1c74226844b019a 0x137c387874303ee))) (q (q (w 0x1bd20bdc0010856 0x5fa0fbc71701ca 0xb4c42a417f81c6 0x84638787430e52) (w 0xc3418587b112e1 0x1e8211dc2831456 0xb9619387b10616 0x6ec173ca45055d)) (q (w 0x149c15e81490f62 0x77c29341498506 0x6ec04282e68613 0xdbe097830885cf) (w 0x8ea1dcc0010e1d 0x2ae211dcab9019a 0x1be411d870901be 0x293211dc3b9024e)))))) (q (q (q (q (q (w 0x74c08c82bb08e2 0x244250815e87a7 0xf5c454872887af 0x74c0f0874d07a6) (w 0x49c2fb842b0292 0x52609d80190332 0x41c0a38309001d 0xee4141814901ee)) (q (w 0x3a0a3c1f30476 0xaf409587b105ce 0x1d320a4c2830a4e 0xb9e0e981e11152) (w 0x6452d82110292 0x49e093813b0002 0x3dc083836f001d 0xee411d8147024e))) (q (q (w 0x49e38e84df0506 0x1e920a3c3190f29 0x9d410e4149825e 0x2454354421184de) (w 0xc743ca423b889e 0xcdc198827d0442 0xc0c075854f053a 0x10ac072823a86df)) (q (w 0x1be40f98505024e 0xdbe277836e8477 0x5ec256823b099a 0x664384423b824e) (w 0x1ca412c839a87a7 0x33438782cd10aa 0x19dc1e483cf089e 0x12b4000842b09de)))) (q (q (q (w 0x7cc11d83d30a0a 0x12b41b741f382f6 0x5ec0f984cd024e 0x5ee0e18aba824f) (w 0x1d520f9c7bb02c1 0x24542274127824e 0x2cc4215817f1366 0x142c3af84630df2)) (q (w 0x92a0bfc1270856 0x1ec43fb423b867e 0xda411d8a7684b3 0x164c3bd423b8496) (w 0x8ee215823a8497 0x1c7408182e51605 0x464386870f0e12 0x142c264875f0002))) (q (q (w 0x1d1a1b7c12702fe 0x6940df890b124a 0x9d43a6820d0eb2 0x96410f88d30b02) (w 0x1ca4048813b1542 0x130408c80010e1e 0x1d7c021823b098e 0x142c1b7842b08c6)) (q (w 0x1be20bfc17f024e 0x49c3af823b8242 0xc26141830884b3 0x2143738a25001d) (w 0x1ca21b7c07b0116 0x4ec00c86a105ce 0x1d7c08c83b907ae 0x1c34093817f0e86))))) (q (q (q (q (w 0x1a8200cc00104b2 0x6407b81071192 0x9641dc875f0232 0x59c0774019824e) (w 0x3be262842b06d2 0x1cf200cc0190e39 0x1d0a173c73f1472 0xbf4336417f82fe)) (q (w 0x1241014369955e 0x103607286f887cf 0x118645d8a390e99 0xcdc19882670c81) (w 0x6640ce86de88cf 0xdb4002870688e3 0x6643d483d70dfe 0x754233400586ce))) (q (q (w 0x22c37484b384c6 0x1c3c00282cd02b2 0x3ac06681190002 0x10c076862b0c62) (w 0x1d7c215846301b2 0x640bf8259024e 0x28c0d8832c800b 0xa740b3801f0c56)) (q (w 0x153c18184c504fe 0x113c226804307a6 0x289c39440a38856 0x464196c13b1542) (w 0xe4c1b6846087a7 0x10ac227836707a6 0x1d7c23180a30772 0x140bf8259024e)))) (q (q (q (w 0x1c2a002c0190856 0xa0c50f40198992 0x49e08c875e8147 0x1b52002c0050ea9) (w 0x5fe2b78a1f0bb2 0x5d2108c2110415 0x3a406b81650c66 0x3a61a08ac681af)) (q (w 0x1c420b2c4f10009 0xa0c154817585f6 0xc1443742598e1a 0x59c19883ef159e) (w 0xf3c19081250c0a 0x1dd422786fd098a 0x10c12c80cd0206 0x59449d875f08c6))) (q (q (w 0x14000842b0a3e 0x34c071863282cf 0x1bdc51c86f484b3 0x1c9c1eb873c87a7) (w 0x12d6127859888c3 0x112c54381691451 0xc842f680e901ae 0x2e42318043074a)) (q (w 0x1421584ed0ebe 0xdba06bc1650276 0x143420483a50f26 0x2a1c224815f0036) (w 0x14144e7850b094e 0x177c22f844301ae 0x1d7c23180430232 0x59c169813b02ca)))))))) (q (q (q (q (q (q (q (w 0x35e002842b0726 0xc8409280ef1451 0xe5428680ef8086 0x35c3ba844f079e) (w 0x5943af842b08c6 0x3bc23140d7800a 0x10ac22783cf0ebe 0x268c00280cd0eea)) (q (w 0x35c066844f072a 0x35e215816508c6 0x3be1698a2d08c1 0xeec319801d1601) (w 0x18141f780ef0a56 0xe9419085c30bda 0x118c021811902ce 0x1d7c05c80d70856))) (q (q (w 0x1d1a0b4c00502ca 0xdbe19982fb13ae 0x170c0ca852f0152 0xe94190816b0816) (w 0x29ac335864f0d46 0x112400d850d07ca 0x142c26384c1150e 0x24ec05c8169139e)) (q (w 0x1d7c21584630086 0x59c09d800502ca 0x18cc47c401b81ae 0x3bc1a38321024a) (w 0x10ac23180430232 0x2b8419940a9879e 0x18142cb886f154a 0x2a941b740ef8a3a)))) (q (q (q (w 0xc8430280ef0b2e 0x130428683e5159e 0x1dd422783cf0152 0x118c021893b0036) (w 0x140b2875f0856 0x2a7a00dc0d702ce 0x1c9439e800f0af6 0x67416486e28153)) (q (w 0x99c0548367065a 0x21bc182833304be 0xfbc3198acf068e 0x17b43028a2911f2) (w 0x24ec1d28321024a 0x10ac23180430232 0xf3c16980050ebe 0x2a44e787088153))) (q (q (w 0x3dc0838775089e 0x35c00d80cd0206 0x14215816502ce 0x1425f86f88037) (w 0x84200dc71d0036 0x5fc50f83a7050e 0x113a054c58103c2 0x64206bc28d0426)) (q (w 0x11c41e481590742 0xc8425988f900de 0x18cc31c83d70276 0x10c31486310c56) (w 0x33406c80eb01da 0x1d7c08c844f08c6 0x6c00280010856 0x1b92077c2cd02ca))))) (q (q (q (q (w 0x2cc438281970966 0x2984318862b0c66 0x36407580ed0086 0x4642278463019a) (w 0x10ac22f84430ebe 0xb340b2801b0bbe 0x165c1b440ef81de 0xe840d783790602)) (q (w 0x23e403783c90a56 0x12cc2e385c30c0a 0x1aac34e83a50642 0x18ac31986390d1a) (w 0x10c31486250c62 0x39406c80eb01da 0x10ac3af844f08c6 0x59400d80050002))) (q (q (w 0x18cc59840018a0a 0x118c06c80ed0086 0x6c215875f089e 0x406b406f82ca) (w 0x6c21580ef00de 0x22f41908a288003 0x118c282806f879e 0x59400d80050856)) (q (w 0x1bc00240d78002 0x6c0b2842b08c6 0x2ccc08e8b1a80df 0x3be02183cf0892) (w 0x118c1ca89a300dd 0x1be00081650856 0x2c14092c86f0c09 0x5a6180871082cf)))) (q (q (q (w 0x59e1e7869502ce 0x59a0bfc5ed0749 0x143439f416786e6 0x181418b82c303c2) (w 0x59c56783e507de 0xb341e7893b02fe 0x118c03780430232 0x6c002842b0ebe)) (q (w 0x1be06b800102ca 0xb9c26089b507a5 0x118c276836706da 0xf3c1a0833f0856) (w 0x3be07786f282ff 0x3bc26081670cf5 0x118c02183cf1276 0x6c0bf875f0856))) (q (q (w 0x59400080d700de 0x197c34c4001800a 0x171c0c584b880df 0x13b453180e911f2) (w 0x28ec06c844b0676 0x10ac22684630086 0x564259819081af 0x18c406b86ff0332)) (q (w 0xf5c23180430c56 0x594002875f0232 0x3ac06c80cd059a 0x4215844d01da) (w 0x18c425940ef8036 0x65c02186e50c56 0x3b4530870508c6 0x46406680d901d6)))))) (q (q (q (q (q (w 0x110c3af87750a16 0x10ac00d85df08be 0x40b282cd01de 0x7dc2bd83ae81df) (w 0x1b741a28423011e 0xa3419084b311f2 0x1bca047c3670672 0x35c378808f0a16)) (q (w 0x10c51d862b0c62 0x364076844b08c6 0x594002875f0eea 0x10ac00d80010ffe) (w 0x6da000c3b901de 0x1614d8299044e 0x295a00dc2830dad 0x31c007408f8af2))) (q (q (w 0x1d5206bc5230bba 0xc2c0ee82bd064e 0x1d42077c2830552 0xf3c33b41658002) (w 0x49e26e812682cf 0xc2c0e087bb1139 0xa0c081897f1042 0x94c1f3813882ff)) (q (w 0xa0c18581dd057a 0x64608c888e8317 0x225c07d810d001d 0x17f40c882c103be) (w 0xa940c541918506 0x16d4105418b81f6 0xce42c183af14de 0x14744dc852f0e56)))) (q (q (q (w 0x82c2d88558835f 0x6bc3a7856d14de 0x21b402487b10e92 0x6ec09c88b103be) (w 0x62c419817b034a 0x62e07d828308be 0x62c0d7c8c90581 0x64407780fb021a)) (q (w 0x3be0b2828302fe 0x7740f0878b01ad 0x1d0c3108a7c81af 0x3bc0b28709139e) (w 0x28b406b801a82ff 0x20840e082830552 0x1d3c4dc872a8037 0x1d24105856d0b06))) (q (q (w 0x12417587b10f56 0x69400d88b103be 0x28b441082a9105a 0x2fc517401b8506) (w 0x5fc00d80bf0272 0x35e22f816501de 0x2fc004812f022d 0x594221801b01ae)) (q (w 0x12a200dc17f01de 0x14f42f3820d0752 0x222a047c579011e 0x1be43a687290242) (w 0x177430487fd0b06 0x31410c808f0a46 0x10ac22f844301ee 0x291c0d7408f8506))))) (q (q (q (q (w 0x874118823d011e 0x8d405182a505d6 0x23e1418835113a 0x148c10e88af001d) (w 0x1e24419817b0376 0xb040ef8235011e 0x6c0518835113a 0x1c74141816501de)) (q (w 0x2a4565820a8037 0x96c1fe821d04ea 0x15b43b586d50bce 0xb0414385d90586) (w 0x28e2b685e2811f 0x6c16782c70e35 0x16842aa401b8002 0x35e21385188153))) (q (q (w 0x3be2bf86210bd1 0x45e042807b001d 0x29520bfc42b15f1 0x62e29c8537005a) (w 0x6462c583510a79 0x6be27b84fd0785 0xec41da83f50721 0x7de3108164836f)) (q (w 0xafa047c1e1011d 0x7c46d4211940e 0xa96436800e8427 0x10ac3ab87910e51) (w 0x49c047874d09ba 0x7dc3a1845f0eaa 0x59430d816505ae 0x1be459a801a811f)))) (q (q (q (w 0xe42a4401b811e 0x15e42f3408f873a 0x7de3158640824f 0x29f2164c41d0a31) (w 0x28a00dc1650036 0xe9c10540a3859e 0x1f7a0b2c1e10daa 0x1132173c37506e6)) (q (w 0xa720b3c44f02ce 0x24cc4d0432d802a 0xda62048892868f 0x14e2147c28f0d99) (w 0xdf21abc3570392 0x9fc14d436f8b3e 0xde6352821c86e7 0x17921bec55d1349))) (q (q (w 0x17ac1a3439585a2 0x9f43ca43478ba2 0x17c0eb81f8874f 0x75e2d4887080bf) (w 0x11021d4c1011061 0x1fd417c80c9097a 0x121c54a40c9850e 0xf4e2428852879f)) (q (w 0x5221ebc47f15bd 0x15cc0c84149859a 0xdbe2b3836e8323 0x2a5a1f3c2251271) (w 0xb1c172440b8862 0x5962b7816485cb 0x512211c4a50bd1 0x1754162446180d2))))))) (q (q (q (q (q (q (w 0x1296040815a88e3 0x129e37f80eb0e25 0x1812254c5d9057d 0x17642c982c5062e) (w 0xd9c08c85570ab2 0x12ce26e87d508ca 0x143225bc4990bc1 0x47409f44b99482)) (q (w 0xa740d986c0823b 0xe40ed41b38362 0x12f607e89fa83b7 0x210c267c02b08b9) (w 0xbf432244e786be 0xa6418b884689d3 0x43c0c445198662 0x94c10e451f812e))) (q (q (w 0x14ae1f3852c8a4f 0x164c2ac876b1071 0x17143b085ff062e 0x19b2259c4dd0966) (w 0xb122a0c2ff060a 0x15a4259456d850e 0x9f414c456f83c2 0xc040dc829c8af3)) (q (w 0x16262b588408373 0x7ea2cbc49313e9 0xd641e145a195ea 0x16a619c86ba86b3) (w 0x1e1446083ef11d9 0x18a41f843ef88d2 0x17561e3839c87e3 0x1d822f2c12312d1)))) (q (q (q (w 0xfbc3c28465049e 0xe141aa88d087df 0x12641d983b508ae 0x223400744658ad6) (w 0x117401285d70872 0x15ac24c846508ae 0xcc418d864488cb 0xd9c443456b866e)) (q (w 0x189432180f08bd7 0x1aec2a6829c81e3 0x22f4380454d835a 0xa7413f89168be3) (w 0x182621b84548be7 0x12da24ec49d0729 0x13dc4ec46378afa 0x18ee20e85108c73))) (q (q (w 0x45231fca5310b9 0xf441a44643817e 0x13b6276881a8c8f 0x132e20384cb0a1d) (w 0x2872327c2610669 0x184319466780d6 0x193a33bc3bb1222 0x9c410e464f863e)) (q (w 0xd4c24d845484e3 0x1a3647e83348cf7 0x1aea268caa309a1 0x17ce0d68aa90be6) (w 0x1642347c06311c1 0x3cc286459180c6 0x12d42ff40f389ba 0x17240bb8468896b))))) (q (q (q (q (w 0xa5a2ffc75706da 0x130c285417982f2 0xc8c30244d589aa 0x1a6e3dd815e8647) (w 0xeba34ec49b13b9 0x512350c57b06a6 0xdb4408432d865a 0x13c42e287568d47)) (q (w 0x4244ed43a5874a 0x150606d854089e3 0x1a9e1da804d0755 0x11a2354c0651251) (w 0x2a0a091c12306ea 0x15c1c643758866 0x852219c5530aaa 0xc7c19746ab95c2))) (q (q (w 0x9ac3178670865f 0x1ac60998a688ce3 0x1ace4ac860f0ab1 0xb0a35ac1ad136d) (w 0x39431646b995e6 0x1b1e2cf88b48d8b 0xf3236ac95d001d 0x1f4c22643cd89ca)) (q (w 0x10642d58aac8daf 0x1c422d5c217077a 0x18843a146dd8d7a 0x117427884548dbf) (w 0x11cc436838c89e3 0x15542ab82c10b3e 0x1b8619f892e88e7 0xe7a371c0690c4d)))) (q (q (q (w 0xb12372c14312ae 0x11dc36a405780ae 0x121c207837b12c2 0x175c23a440f89f2) (w 0x11e425d85028dab 0xe1c2a944bb88f6 0x4c09f45038b4e 0xdc49345a78286)) (q (w 0x1b9e4bc813f028a 0x115a376c35908a9 0x5c46a46ef8bb6 0x514228844d006e) (w 0xec2a446f1827e 0x250c0a186f38072 0x1bde08889bc8deb 0xf9a37ec62113c5))) (q (q (w 0x18841ca47018632 0x2fc09c44a38946 0x1c1e24480ee8e0b 0x1ad635a85c915f1) (w 0x108e30d857d0845 0x118e21884ad08c5 0x4cc1e9899308f1 0x25aa386c485086a)) (q (w 0x36458c471392da 0x1c5e217844c8e2b 0x222238dc0e50d69 0xe40a0472789f6) (w 0x34c07186308e7f 0x1d6624184588e93 0x11723afc4951301 0x13d44f34775892e)))))) (q (q (q (q (q (w 0x4be09783088f0b 0x19e2184c0d10c51 0x1e5433cc51d1622 0x1e2e1b687648f13) (w 0x133a363c3870d8d 0xfe405644cf805e 0x162c29a43f9816a 0xbc01587588f1f)) (q (w 0xffc23d4759886a 0x1040a143ff87fa 0x1b4372479180ba 0x1e4e1698b148dcb) (w 0x6223d0c43912bd 0xd320c1c18305ee 0x13d450842f7878e 0x104e20989cc8f4b))) (q (q (w 0x1dd216ac49105a9 0x10e44a34775820a 0xac061800e8f53 0x115c01288d08187) (w 0x6643ba899902c6 0x16fe30f85be804b 0x56a3dcc6410669 0x67406b47c38202)) (q (w 0x1f4e004811481af 0x27023efc5710bc1 0x12343ec47f78716 0xa2e14580ca8fff) (w 0x115a405c58b0179 0x280c1c7480f9492 0x174315481992e6 0xdac074481b80ca)))) (q (q (q (w 0x2f62c680bc9063 0xefa419c087131d 0x24ec09243bf877a 0x1b1e2ae86c6824b) (w 0x142225ac4b50c05 0x20c2284c4e10806 0x11442a4842f085a 0x2af2418ca81089a)) (q (w 0xb0241ac5210ac6 0x1a8241cc289026a 0x22da350c07f06fe 0x43c3b848478212) (w 0x1f4e00687d28ee3 0x144a1afc35f1289 0x100c4b748518336 0x1e5e3cb8ac290a7))) (q (q (w 0x196a42ac2f10a4d 0x1f82430c35510d2 0x1f8628e89210dea 0xb5e38782d70df1) (w 0xcca184c0e10611 0x496092830504ce 0xc1617582310a4d 0x7da199c0170691)) (q (w 0x50c132811b023e 0x18aa0fbc331066e 0x6a21a4c11b023e 0x14844cf4527870a) (w 0x10fc3e548818ac2 0xdbc35283c3043a 0xaa415b86348f97 0x162c3e548878506))))) (q (q (q (q (w 0x149c1ab800f0506 0x158644085610a42 0x794438825b0589 0xf0c459838c84b7) (w 0x14842ab83fd0f97 0x220621f843d001a 0xa0c17582b30551 0x223e1b783c2911b)) (q (w 0x14e429b83df06c2 0x1484064875d053e 0x10f421c85d30016 0x1552063c43f018e) (w 0x314063888d1102 0x4d43e540c58a42 0x155c2aa82c507fa 0x177417985f9001a))) (q (q (w 0x31e2908283018a 0x14e429b83df111d 0x2fc3ae82a30316 0xbcc063888701fe) (w 0x177417a82ef0bf2 0x3161418521018a 0x14840f2899f0439 0xa8c03840c7818a)) (q (w 0x2fc12d82c1043a 0x148406380c50506 0x14dc11e82ac80e3 0x20f439c40c9838e) (w 0x2a410e423d8e62 0x31406380710192 0x226a038c2830a42 0x2a60e483570316)))) (q (q (q (w 0xab410e84411145 0xe340c5858d0782 0x240e483570a6e 0x155c0298894818b) (w 0x148405482a5001e 0x1a5a029c0710506 0x14c11e87390242 0x1a5c25f875480a7)) (q (w 0x79c00780a90e72 0x148402983670aae 0x3a029c0710506 0x154c43881e7018a) (w 0x1c414185210aaa 0x149c00740a98b3a 0x32429c802d0316 0x1c41418521038e))) (q (q (w 0x14e0548052805b 0x10dc1ac878f0785 0x15416282f30bba 0x8741418551071a) (w 0x14c29086a5133e 0x210c00740a98b3e 0x31e0e4800e818b 0x3260f380c5818a)) (q (w 0x148403880a90aae 0x3242aa40a980a6 0x32602980710a42 0x2a41a985610a69) (w 0x14e29080530192 0x2a629080710189 0x62c38b0351 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(2,88255274419400942389723140),(3,8412530502476195242009),(12,9371648620262064889941),(13,11342110805),(18,68010047306130619840536724),(19,564557484216872355952596328596),(20,8043667713235424002181),(22,8560329707623464476845),(31,52232104517700),(39,13825794191),(41,1044962122512646325),(43,896320791397974151),(47,463910897015136263),(55,162184005533772),(56,1044962122512375955),(57,21762140573662811898560516),(65,65289853509024612403519621),(71,3800470672084522532871),(81,140754200354985),(82,125909249401001),(84,8560329707623531585670),(85,1148544912062988454),(91,125907236135081),(94,127008962543789),(97,98417364869254),(98,1044962122311327879),(99,1031423831544316038),(107,1153045214161739921),(109,1823973793681547270),(116,27203967239142594794635270),(119,1121520016770400425),(120,25388475337673277540712452),(121,69825498636367),(139,92919001399433),(142,47830433693715),(145,463922444504342535),(146,314467903286734918135088128017),(147,1121522215793655977),(151,99517144965255),(163,3320765255824324280364),(164,104464947290247),(178,69823804988457783964074153),(179,29017540467535421450190868),(180,8523259949),(183,1126021967331434643),(186,1548415),(187,10847149439983603220503),(188,14905239456675306741796),(189,125906699329705),(191,454911396825079828),(192,3394565743465518546964),(193,6641602573642813833356),(200,125907840344228),(215,140202833862860),(216,55528894341140),(217,3726512548007116963846),(219,574473699433001609407595872390),(220,3557138452),(230,68915560935102388437680260),(234,222105442885678),(235,1148545463832322223),(236,2140029502325107515398),(237,1324114368627269641),(248,25389360799404313821626372),(249,7969822190145161461892),(251,270238519308386308),(264,101167016362044),(265,3136216737647807332357),(266,2250764014361342476316),(268,17047216301),(277,391858250309730311),(278,3020234781),(281,1153052362061512877),(282,7047484998006233858196),(285,10201260055),(287,1067448230181314708),(293,131398552559686),(299,1013428127551529110),(300,1842018978516606982),(305,385041),(312,102266461061265),(320,126455045201990),(325,7748474768760792842387),(327,18135842856279375626797062),(338,896317492863058052),(348,1121523314164293729),(356,1153045214162165920),(362,1121523864993964185),(363,136901613125656),(370,9408699764637844086932),(371,31133160660864922755940356),(372,140203236565158),(379,11953940565911451246596),(386,12819341489),(387,391853304319385607),(388,1769943792292634630),(389,103915996954781),(391,12685050031),(392,12685050012),(394,140204444541154),(401,69826371108911),(406,270245116378251269),(407,69823015288879),(409,11953868503918762827785),(414,454917444944371785),(419,75869282704328803736100958),(420,218254736023556),(427,8560320698774204096645),(428,1031444175731146949),(431,1031442526463230085),(436,436889300593090577),(439,127008761307337),(441,29139474219027),(442,51682885181459),(444,1044962122311090348),(446,129757876101284),(458,140754200232089),(465,7859258841836291661972),(466,69825901289545),(467,27203708975707367282163756),(468,6936696433977102311557),(476,11275001941),(477,224306412503116),(479,139653010940109),(486,8523726945),(487,1040455223679312073),(489,122060220833945),(491,123709488275589),(492,574473094970082794893888102536),(499,490934144717955118),(500,33551012273072582468943916),(501,53332622827535),(503,38387158331941711673212932),(504,30829121195326570865147908),(505,56631426293839),(508,7637744768020833730696),(511,1076479072627450006),(514,29319771904421380357455889),(517,6107619353),(518,83568588398613),(519,1044958823038181577),(521,1121520017173315791),(523,123709689569481),(529,1148554807667523737),(537,71939646596776410226475208),(557,124808865546388),(560,40133852299281),(561,51133398310982),(562,9187518997333227937940),(563,26575601681),(565,9408960999258379182261),(566,702614873888669716),(568,138001461330070),(569,574474002033404904787401916582),(571,122060287959187),(590,140754200207513),(593,16711950489),(594,65287897906426778783719557),(595,7379508363184359145493),(596,124807321944214),(601,8560329672983143260247),(602,13503588686185123004494),(603,1153058409375506633),(604,98531217871284160220946438),(605,76775054659769705311027350),(606,118761551274131),(607,8523538457),(613,53331481927709),(615,118761551339653),(616,3431499767861163425820),(618,53332421566493),(619,69825498669085),(627,8560320698775210991749),(628,1819487788119498793),(630,314473645979544013250186780716),(632,574473397201542199400822276249),(641,9408884439714182652111),(644,572010485164662857),(651,9445746397715736633504),(652,828744798835220500),(655,7859159740101682143365),(659,1044962122311213191),(660,108312969494662),(661,30528992849413294539522084),(664,1153049061915754605),(672,2250709958520020836358),(678,7969952762092520382505),(679,46732801359901),(693,222109872128041),(694,104466155356310),(695,1040424431178752087),(699,1121522215726686392),(700,32989308690452),(706,9150634525732254580777),(708,1121523315104096440),(712,29139809804293),(715,1031448024021803156),(720,238717171281338376),(723,1677901829),(724,887264655956156457),(725,76775349870719781553152165),(731,9445804950009255952588),(732,1153052362061488304),(735,9408884439714115485872),(746,364833905914200072),(754,47833654960135),(757,116011832107030),(759,69825297096763),(760,954848891433025589),(761,250089278182088114108220383238),(763,9408969982265559056532),(767,10847149437785721085992),(768,8523726907),(771,9482775003198496850098),(772,120411020501188),(774,53332421550148),(786,213856219611140),(787,46732801155080),(788,216055242866692),(789,218254266122244),(790,40134926082068),(791,213858904293420),(792,222652312633348),(793,224851335888900),(794,7748447747163028619411),(795,140754200207561),(796,9445881521098727366875),(797,1153045214564909261),(798,88255274414892394825711620),(799,633902376145341804362129260566),(800,26575626284),(801,6641530511650326749316),(802,222105241526313),(803,11953981098307493601284),(804,8523218991),(805,3252503),(806,3318043),(807,8523210793),(809,3219749),(810,14646949005897947717653),(812,3350821),(813,1040449725718405270),(815,3252519),(817,3763397025106856566790),(818,216057927548972),(819,40134926172177),(820,217707194990636),(821,216060075294796),(822,222105241501740),(823,224854020571180),(824,2140043014223769698320),(826,1480737233094692327419541605974025),(827,1825617434191872281617177306537990),(828,6913040431),(829,1031441426750709913),(830,15052998081041377378381),(831,25389360799403214108672004),(832,54429382639636),(834,1148545463832068262),(835,3252549),(836,3318085),(838,69825297104943),(839,22541934731269),(840,3318087),(842,222657145061452),(843,12416622616),(844,217709342736460),(845,7969822186296535220356),(846,64382716314351885230456980),(847,140203236565190),(848,69218862422775455957721223),(849,3800421132488487018521),(850,127558852821167),(851,8560262142083443753095),(852,454903699236659205),(853,30528992781859300330291228),(854,8523620444),(855,53332622827593),(856,1040449725517078681),(857,631419546256445733528854118550),(858,3726625148993387438100),(859,486444288650321940),(860,69520835587228885514125462),(861,454900949786730537),(862,10469482549),(863,90716957876292),(864,18135842856281024290144260),(866,382846104058011673),(867,127008962699471),(870,18135842856281025699545094),(873,8449581680390435315848),(874,1022439175701061830),(875,414377898989232148),(876,828761848245551251),(877,1148519071996018838),(878,10470023221),(879,17249017952),(880,486445391383535689),(881,382846104057880593),(882,67103316034363521415585817),(883,3726656680789526388756),(886,8449590689239293116622),(887,118761551454356),(888,3394583758416937951252),(889,56631425572871),(890,463926293533237255),(891,1013428127954018461),(894,136904701649112),(896,490934145053499438),(898,963853893275656326),(899,1121520016703291561),(902,8486470664937689784454),(904,1040444),(905,463924642991120452),(906,1787975784867209222),(907,50583239294995),(908,101167217819798),(909,3726625148993387438105),(911,1121523864994226360),(913,977365238222078024),(915,1148541614467752086),(927,175654130839355399),(932,1824004580007124998),(939,463922444504809545),(940,1121514519010779269),(941,46732801155094),(943,1148554809278374072),(944,69825297276990),(945,108313439240333),(946,53332152991769),(947,382838957635182617),(948,463922444504735766),(949,1071984270166614182),(950,1153061708313116883),(951,8043501078399339872396),(952,117108525670534),(953,972894631594532998),(954,1013427027301343385),(955,9408852905719019782279),(956,7969952822025367494789),(957,60480052568134),(958,1013427028241064089),(959,454914145604149284),(960,8707894651363880632489),(961,8523368657784919367830),(962,8302021240249378291847),(963,118211795853513),(964,31133566502746443095687212),(965,463924093772177433),(966,972894631259349140),(968,40134791864327),(969,64987179210648400935698580),(970,3320765255823988736044),(971,1148555358832640172),(972,968375086901174407),(973,959370087072440467),(974,117110136283270),(975,968384434159108228),(976,972894630655205523),(977,118761685950612),(978,1013430327178879126),(979,3557163037),(980,118761551470739),(981,105015844151461),(982,7969952819276588228755),(983,855785096015585430),(984,17114325164),(985,69825498669118),(986,7969961822626411495577),(987,46733808001044),(988,26575503404),(989,10268893316),(990,29140413816852),(991,3726571094801937383449),(992,137454121820307),(993,65287897924442826694787205),(994,62870636653085369849487502),(995,65288783381671362859958405),(996,8560320698775009566884),(998,8560262140434176311432),(999,8560262144832491298952),(1000,136904768684213),(1001,810733705035423879),(1002,572010484829143110),(1003,40134926082070),(1004,140204444418249),(1005,1040432),(1006,1450111),(1007,140754200338648),(1008,255046175609776619138863742980),(1009,454892702644117542),(1010,103366442524836),(1011,30226466255621554296102916),(1012,101167217803412),(1013,136904768659609),(1014,454917442998018089),(1015,8523620432),(1016,81919790981188),(1017,486444291267928132),(1018,137454121795771),(1019,1040450275608535175),(1020,436895898602479645),(1021,90713266470932),(1022,140754200363189),(1023,140204444410057),(1024,109407917236249),(1025,1153058409375523029),(1026,140204578291884),(1027,5838675976),(1028,47833655091225),(1029,127008962617540),(1030,10133643272),(1031,7969952822016776413209),(1032,328801260268757017),(1033,22541666271249),(1034,1017933926738911410),(1035,1031425481885720733),(1036,631418941461512557183219908808),(1037,1787969185918369801),(1038,1450046),(1039,1062977067220328529),(1040,136901345706132),(1041,53332622876701),(1042,17249017982),(1043,9194119188),(1044,382843355278901268),(1045,572013783363952665),(1046,828761849185280148),(1047,382835108740366361),(1048,31133234438832366857388038),(1049,110511187443849),(1050,1040457422433755271),(1051,69825297104947),(1052,118209849376915),(1053,360328106927792153),(1055,454892702174330888),(1056,1121523864859910328),(1057,8560320698775009263749),(1058,572010484829044787),(1059,7969952822022145908869),(1060,1031443076219117701),(1061,109957001584665),(1062,29139004497928),(1063,8523161617),(1064,8302034751047790207121),(1065,6510207049),(1066,105015240130715),(1067,4026867729),(1068,136904768684185),(1069,136904768675993),(1070,495452589698629654),(1071,68010047252095123510665352),(1072,1040449725718405317),(1073,105016045437084),(1074,1013430327178879174),(1075,118761685827731),(1076,14429642884),(1077,1148548762098712766),(1078,109413756452999),(1079,38387490413869084560539692),(1081,1121523315238314168),(1082,8486452634594114191494),(1083,65288783476258500376731781),(1084,9445746394416463552672),(1085,9445746397715736682656),(1086,1121524414547656776),(1087,65289410679057909577621637),(1089,7969822190145161576581),(1090,1040435979876712623),(1092,1013431976379195542),(1093,463918595878494230),(1096,9408852906269715513494),(1098,1040432680938946695),(1099,1144015472569794708),(1100,103915594285212),(1102,101167217893526),(1103,29140078370836),(1104,9408852906269715611798),(1107,56631627399206),(1109,7859218307238809895077),(1110,65289853477490068022427795),(1112,136901949825159),(1116,1153061707239112876),(1117,125357748035653),(1118,8523259933),(1119,250093509938992619872183500836),(1120,14647138180724011745284),(1122,84122774159492),(1123,99517144924293),(1125,65289927250955563173068932),(1126,1153045214564909263),(1127,140202833805519),(1130,3136320334185749331972),(1131,382846103252607001),(1132,56826302738913760392159300),(1134,1153058408234655928),(1135,31131979875570177766735876),(1137,6510305365),(1138,25841275027464),(1139,69825498669141),(1140,55531042119757),(1141,5704458259),(1143,463893304023654407),(1144,3726625152843020312601),(1145,8301940153461960220805),(1146,218258762702873),(1147,118761551708181),(1149,69827176046639),(1150,69825296998447),(1151,972895731106521223),(1152,999917329072046230),(1153,9999425544),(1156,38386863166017186210103340),(1157,490941842641748012),(1159,486444287844851717),(1161,1040453574143418569),(1164,999917329072070806),(1165,6375833623),(1166,50583642480708),(1167,56631425687559),(1168,56631627227183),(1169,46731995848709),(1170,59380540940324),(1173,56631627382820),(1174,200118431785009),(1175,59380540940356),(1178,70126220906306276918108296),(1179,490943492714512433),(1181,8523595835),(1182,8523368657784785150088),(1183,1148544913740849353),(1184,1153061709118554284),(1185,56631627014151),(1186,118211795779732),(1188,6510313551),(1189,17046446175),(1190,9187505472788638302376),(1191,53332018831433),(1192,136903627808916),(1193,1148554809748152533),(1194,1130504673687797908),(1197,981902929958609095),(1198,8560262142083443769477),(1200,999917878962102407),(1201,1148545463630962895),(1202,7564011834922329342097),(1203,7859141737249454276765),(1209,1148538315999994054),(1210,116004651442196),(1211,88255311515560969450618884),(1212,454914145603756037),(1213,53332622778385),(1214,101166210342935),(1217,1035950524204638342),(1218,1040450275608436883),(1219,454910296508121096),(1220,38219686411668413205998678092641648788),(1222,999917878962176153),(1224,6510313559),(1226,569517707998579934010404946054),(1227,8486475169636828758163),(1230,120410819035284),(1232,9187550532977523703905),(1233,6510272592),(1235,140754200338616),(1236,140204444524728),(1237,972895731307823254),(1238,8486358059002610696360),(1239,1153058409308528824),(1240,490941842641748005),(1241,1842020078028251140),(1243,454917444139032612),(1245,1031448024021876937),(1247,8449437547608159789189),(1248,972895731307823239),(1249,1126026915805282482),(1250,118761551708293),(1251,46731190542358),(1252,4161085457),(1253,29139004497942),(1256,1153045214564901065),(1257,972894630990553221),(1258,1148541614937079953),(1260,1153061709118496990),(1261,70126147096801536703266948),(1263,8449581680390569533588),(1264,972895731106570390),(1265,140754200355032),(1266,1153058409308528856),(1267,999917878962176135),(1269,8302007728900203028615),(1270,136904768757976),(1271,972894631594533017),(1272,8560262141533687939208),(1273,986407079945396372),(1275,1031441426146566297),(1276,9445881507353825304784),(1278,1031441426146336915),(1279,8781695141207319584934),(1282,1040449724912705683),(1284,534855084371945943980223701127),(1285,569519521424225367597751271558),(1286,118211795656857),(1287,97867676172351),(1288,999919528296767638),(1289,8560302678878136598664),(1290,4161183773),(1291,65289410679057909309161607),(1292,1648386740299874343),(1293,140204444549304),(1296,7859141737249454194841),(1297,7969961814927749488775),(1302,125906229469332),(1304,99516071190662),(1305,136904567349401),(1307,10847149439983603220486),(1309,1842018980395655174),(1310,6789217068525815013509),(1311,1013431976379072665),(1316,81918515552281),(1317,828760191997779988),(1319,1148544913942175945),(1320,22541666254865),(1326,1031441426750709908),(1327,136903627710633),(1330,28110846098320300186370076),(1331,1153045213960806560),(1333,1837521980522930254),(1334,463926291520200745),(1336,1126026365982359730),(1337,140754200232117),(1340,47833453633555),(1341,463918595274121235),(1343,1153045214564884681),(1346,118207768879236),(1348,10773348927599706152964),(1349,139652338819167),(1350,9408852905719624155286),(1351,1153045214564819104),(1352,999917878961823879),(1353,67103352950413652806238343),(1357,6510329933),(1358,136904567357609),(1363,8781695141205238923414),(1364,454896551270432809),(1365,109960827248721),(1366,1071984268623061157),(1369,454892702778335252),(1370,8560118009301034123397),(1372,5838675988),(1375,64987179116064012466552977),(1377,1148555359906676908),(1378,8744770122914773704864),(1380,69824827506713),(1384,968375086901149849),(1385,382835107062530056),(1386,65289853400915678338285701),(1387,7969961814928219381896),(1388,707149264137011332),(1389,86321931657350),(1390,65287787225962336325009542),(1393,224854221955118),(1394,4685936917166730846270),(1395,70125630574459423940616337),(1396,31131795439656287464644612),(1398,328789163828871193),(1400,1148555359906701534),(1401,1035941177416278183),(1403,7859159753297432559769),(1404,454910297112125460),(1405,55528357437448),(1410,222109872152620),(1412,29139809837073),(1413,67627347927078),(1415,65892360834247392234709125),(1417,65289853400911829846261893),(1418,64987179224159199817810068),(1419,53332018634781),(1428,47831507476487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751765,get4 s2751765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c1ae859f0785 0x32406385388193 0x794016821d102a 0x1c414185570aa6) (w 0x148402980c50152 0xf0c40a8378818f 0x3c0e4853906ba 0x2a40388283005a)) (q (w 0x31c1c38521018a 0xd7429d402d80a6 0x157401640538392 0x20b436d8896805b) (w 0xd6429a40718506 0x31e14387aa8153 0x844d085d708b1 0xec421285af0126))) (q (q (w 0x24e24c85670756 0x1dea05ec3530179 0x2752064c8a71432 0x10bc57c418b8336) (w 0x194432b86250e92 0xea20cdc05d00ca 0x10ec3c241a9832e 0x96e0688372847b)) (q (w 0x262214fc3c914c9 0x1b40fb42ef93c2 0xbce21085be83ef 0x202a17ac7630305) (w 0x17d431c435d86a2 0x1ec445c43618c3e 0x2014128855486e7 0x85c44c42518ba2)))) (q (q (q (w 0xe36110852c86f3 0x279a1d4c1330db5 0x13e428943df89f6 0x29410e443b882a) (w 0x10fe25487af014b 0x2962ec82870149 0x10fe15f8287087d 0x93e124824f0a95)) (q (w 0xbde1cf82f70739 0xcc2220c62d0e51 0x6c39844598d7a 0x3ba289c7390e1e) (w 0x1c1c3878513092a 0x3be38782cf0e1e 0x1ba2289c41d0785 0x21c3e145519392))) (q (q (w 0x2409c80708aa7 0x33409cc1cd0016 0x5fc38e82830596 0x3bc39481eb0e8e) (w 0x1cc424487390946 0x8ec445417f892a 0x1c740bf802d0e9a 0x1ce421584a30e52)) (q (w 0x5fe24a87310912 0x1be4072844101dd 0x1254398817f0946 0x1c7436f8a7282ff) (w 0x3bc39485050e36 0x1d1c0bf84a30df2 0x117419c87ec8857 0x29cc3a6871d0a3a))))) (q (q (q (q (w 0x3bc28286df0dfa 0x10ac398874702fe 0x18b437c442b819a 0x10ac39480ef0946) (w 0x3bc36f87de81df 0x27b2077c50502fe 0x3be077857d093e 0xcc20bfc4371375)) (q (w 0x1d32215c3350446 0x4cc39c44958ed2 0x11ca251c001093f 0x28c20b2c1e102ca) (w 0x40c236412f825e 0x6c1dc446d819a 0xee646387ba8037 0x20b417683790439))) (q (q (w 0x10e414286350f36 0x8d40a4800e850b 0xee41428283118e 0x52600d873105a6) (w 0x8d642385db10ed 0x3a142c7bb02b9 0x206040807580ea 0xa1c2fc84371385)) (q (w 0x1a941b7821d0786 0xbb61ae80bd0a42 0x121c1e7841712b9 0x199c374435d8e86) (w 0x1c3c1428729033a 0x5240d284cf1156 0x11740128a21105a 0x1df42ed84970216)))) (q (q (q (w 0x1a5a012ca0d0e72 0x1d0c01283798276 0x58c11a8284804b 0x58e09d86970216) (w 0x57c34e88ad1065 0x8d609d86970216 0x2044a58aab0a19 0x57c41687a90db6)) (q (w 0x4ec11a86970506 0x288211ac0250216 0x52c3dd8283099e 0x15420a5c163046a) (w 0x5d457b4163832e 0x5d63aa83790506 0x46444284df0929 0x259c0ba86db0f62))) (q (q (w 0x1ce424d8729004a 0xa0c416814b090a 0x19a211ac10b06f2 0x99426f80111182) (w 0xcdc08c87bb063a 0x1c3c16d86db0662 0x8d40a4831302ea 0xa0c57b882d05f6)) (q (w 0x1214394873906f2 0x42c012814b0936 0x2254418874c804b 0x33407b800f0066) (w 0x74c1d48071147a 0x6c39c81330582 0x42e14180250e62 0xa0c08380f70549)))))) (q (q (q (q (q (w 0x9c0b1870e8293 0x40c18582e5102e 0x22741d484c90e12 0xa0c09982bf062e) (w 0x94398801b0e72 0x2a4449e8874804f 0x1ba4269808d131a 0x143c20089c90a16)) (q (w 0x52e24781330e1e 0x1ce4099812f1629 0x52c01287310036 0xc5c013810b0e52) (w 0x4cc14182bf0582 0x94398801b0e72 0x40c0cb8184804f 0x208c28687091556))) (q (q (w 0xbc417580250e62 0xafc44e8219043a 0x1ce41c981330506 0x139401287310036) (w 0x208a085c0270eaa 0x4cc3c9412f9296 0x94398801b0e72 0x3c1c188ca8297)) (q (w 0x2a14169848f01ee 0x1cc400d8739020e 0x42a0a5c14b004a 0x42e0a5872905a6) (w 0xb4c0af86d9022d 0x58e01287310946 0x5d6245810b0e85 0x1cc400d873902c6)))) (q (q (q (w 0x7fc41c4163804a 0x42c3a1848b02be 0x58c0e08a85001e 0x1cc4169801b0e72) (w 0x5d40af4163804a 0x1ce40b1813100f6 0xb4c01287310036 0x1ce42bf82d482c7)) (q (w 0x1d4401287310036 0x25d41ef416382c6 0x3c066801b0e72 0x58c0a8810701ee) (w 0x42c3a180250e62 0x1d8427988d482eb 0x1144226833b0682 0x3340ba87550642))) (q (q (w 0x1cc40a587290066 0x41c07b800f004a 0x134c4c6417582c6 0x7fe19084290ec2) (w 0x134c54885750411 0x70c41a874d024a 0xc840ff8af90e8e 0x45c00d8739019a)) (q (w 0x3dc007814b0e52 0x1ba41698151020e 0x13340858743033a 0x40c3848175098a) (w 0x496012873102c6 0xe241e1861f0c75 0x1d5444884fb0f4a 0x5440858743024a))))) (q (q (q (q (w 0x1cc400d8739150a 0x41c07b800f004a 0x9c3a1410b82c6 0x2a1408581610916) (w 0x3dc08b82d3020e 0x1cc400d873902c6 0x10bc0744125804a 0x11442848175885a)) (q (w 0x1324092875508da 0x42c0b0848b0e86 0x2a1408b800f0066 0x40c08380f70e12) (w 0x52c3948163019a 0x1cc400d873905a6 0x5d422640f7804a 0x2aac287410788a2))) (q (q (w 0x41c06681590102 0xcc00687550a12 0x1ca400d87390262 0x582085c0250e62) (w 0x42c3a1848b1446 0x1cc400d87390262 0x123c50b410b804a 0x13243a141178262)) (q (w 0x584081848b0e12 0x1cc400d873902b2 0x12c38c4103804a 0x4c408b810b0206) (w 0x94398801b0e72 0x1d1a085c13b0d2e 0x4cc44b41178aba 0x4ec0858a310d2e)))) (q (q (q (w 0x94398801b0e72 0x4ec34b80268217 0x4960858743004f 0x122c096843d1141) (w 0x1ddc518815a8297 0x4940a588330916 0x1cc400d87390216 0x6c39c8133004a)) (q (w 0x127a0b1c0250e62 0x5d601287310036 0x174c27d83ff15e1 0x49424581751142) (w 0x1cc400d87390216 0x14c3a341ff804a 0x1640408095130e 0x52c07b815b1526))) (q (q (w 0x22842eb81630e52 0xf0c562889106ce 0x13ec0ba87a503fe 0x6c39c848b0216) (w 0x14e09280250e62 0xce408182a30a75 0x113c226804d0e8e 0x14c0668a3115f2)) (q (w 0x10a444881630e52 0xf0c56288a10bae 0x13ec0ba87a503fe 0x6c39c848b0216) (w 0x13609280250e62 0x1c22029c94b0a15 0x6740cb8743025e 0x1d543ed82690dd2))))))) (q (q (q (q (q (q (w 0x1343878027012b 0x9e07b80250e62 0x224434b814900e1 0x1d0c245809502ea) (w 0x6c39c813b004e 0x13438780250e62 0xf5446a402581ee 0x1b8419f845115f2)) (q (w 0x206c2ea839e804f 0x166c36486cb0cd6 0x25630f8a7e809b 0x190207bc8f50f71) (w 0xd6c22e410391ea 0x49613b82708217 0x4be1c1808d15b9 0x52618b881d0b71))) (q (q (w 0x28fa0b1c4db0d5d 0x1aca0bac38709f2 0x17244bb41ff8702 0x51457c80650336) (w 0x87440287f4846b 0x50c08f825884e3 0xeec34c881b028a 0x238c4a7885311d6)) (q (w 0xb4e08084a4850b 0xcd412182470a95 0x169c173424f849e 0x137c3b2812106ea) (w 0xb6e090846885ab 0x7ea172c24f0c5d 0x6d200fc017003e 0x88c1f4419b8336)))) (q (q (q (w 0x1ecc49d8a9b0a1a 0xcd438883cd11fa 0x13f443d41b58642 0xbae264873085cf) (w 0x1cc2178c5f70e39 0xc4e39c830b8036 0x1e7a19dc33914d9 0x5be2fa84ff02de)) (q (w 0xeaa19fc4ff1421 0x2524373434186fe 0xde627d837286b7 0x21a41c1c7a50785) (w 0x256a1c4c487081e 0x121c09a88670f4a 0xea627a89d0873f 0x1be21d5c4930f19))) (q (q (w 0x2a6c26843b9804a 0x24ac1e88332879b 0xbf43b34333924a 0x193c0ea856a879f) (w 0x38406883d58c62 0x1ce41f4c5e50c5a 0xffe36287310906 0xbb4207c48d0625)) (q (w 0xb4437c83ff0e52 0x28c4d789e50e1e 0x1d542af802d0e3a 0x2612228c521062a) (w 0x149c189800f091a 0xbb62af852105da 0x1cc40548437101d 0x1d542cf83ff0d8a))))) (q (q (q (q (w 0xbc1768729062a 0x11442d685350a6e 0x1c742af85211342 0xc4a017c70f005a) (w 0x2a642c87eb0922 0xb3c54e80a502c9 0x16c405486f9005e 0x157c35289a108a2)) (q (w 0x2a437c402f8a42 0x2a60eb8270814b 0x2132077c0ef0e85 0xbc077416580da) (w 0x864431894c805f 0x100423241d79162 0x1c38e42718a1a 0xc5624885e885db))) (q (q (w 0x1c3c052871b0e61 0x28c4f184830e8e 0xbc2b287fd0e3a 0xffc38e44518e52) (w 0x294404873887ff 0x159422887290e1e 0x18dc20740a38146 0xfc2051c9e30146)) (q (w 0x103e036883f0f22 0x4e614181110271 0x3142d88ab5001d 0x28c07785651342) (w 0x216a062c2cf1072 0x38420744518aca 0x1b40d6814501a2 0x10d43fb8772881f)))) (q (q (q (w 0x1c6c38487310906 0x1c036871d109a 0x114437c802f0e8e 0x1e07787290e72) (w 0x3c3ed825f1569 0x31441c85d90f32 0x1c38782cf03c2 0x15bc003c5650e72)) (q (w 0x441f740c581de 0x1e7403881cd0232 0x14fc141813903ae 0x1fac26e861b005e) (w 0x117c18980c501de 0x28c3948565000e 0x31438785e707fe 0x4e63948565014a))) (q (q (w 0x96c31680e107e1 0x4e4165871d035a 0x314387806d0bca 0x14fc3a38729014a) (w 0x1e0038565005e 0xb2c43985890625 0x109437440c5800e 0x189c02c8067127a)) (q (w 0x12342b280a50e1e 0x31438e800714be 0x24a033c3130e62 0x3bc1c087f710c2) (w 0xb3c24c87eb0146 0x19c39c85651082 0x79c25940a5800e 0x4e607780a50aca)))))) (q (q (q (q (q (w 0x3bc05285650965 0xbe4120821c839b 0x3f40608311013e 0x27c4f980ca813f) (w 0x10942da85b30786 0x9c204fc4390822 0x19c07780a509ba 0xecc02c8903000e)) (q (w 0x73c0078347013e 0xac40498355069e 0x79415c82b3056e 0x28c0178139039a) (w 0xb3c24c87eb018a 0x1c2b280671082 0x1be405280ef09ba 0x1e2b280670fd6))) (q (q (w 0x2092017c8690f05 0x1d2003c0a3000e 0x1152033c15b05a6 0xf0a03ac4350906) (w 0x236438e40938216 0x28e21b8456813f 0x29628684ad09a1 0x1ca2060c41f10a1)) (q (w 0x1ca2062c313091a 0xd6a062c0c50932 0x105c1da40cb8992 0x6da085c35302fe) (w 0x159c4ff413986aa 0x6de1bd8a0882ff 0x13c20dac4e50369 0xbca0e6c49b06a6)))) (q (q (q (w 0x1bdc38e41cf8ace 0x446088871c83af 0x9c61e084ff1031 0x9140dc83a70531) (w 0x6e2158c331066e 0xc3438e42b381ba 0x6ee0dd871c8573 0x1c72153c2a70e39)) (q (w 0xaa438e42ab8556 0xb2e165871c8553 0x1c72156c2ad0e39 0xa3408a42af855e) (w 0x436086871c822b 0x1c7207dc0fb0e39 0xa8438e40ff81fe 0x44e089871c8543))) (q (q (w 0x1c72151c2a30e39 0xb1c38e41c18382 0xa0e141871c858f 0x1c720e1c1c30e39) (w 0x72438e41c7838e 0xb4e14682d88393 0x7420e5c28d0395 0x1f9438e41d1851a)) (q (w 0xbce410871c85b3 0x1c7217cc7fd0e39 0x11ac38e430d905a 0xd1e3bc871c8623) (w 0x1c721aac9670e39 0x205c38e437b93ee 0xfbe4df871c874f 0x276a187c28d061d))))) (q (q (q (q (w 0x28b438e43ff851a 0x11463f4871c882f 0x1c72232c79d0e39 0xa34253417b82f6) (w 0xd5e1ab871c88d7 0x60a236c28d0c85 0x1e8438e4183851a 0x1c6038871c88e7)) (q (w 0x1f4a17ac28d05e9 0xb438e4495851a 0x127e38c871c805b 0x1c72012c0250e39) (w 0x1f4438e44a392aa 0xee61dc871c894b 0x20ba0e6c28d0399 0x5c00a844f0b9a))) (q (q (w 0x5e2458270802b 0x84e07682130539 0x1bb2146c4871269 0x3a253c47f086a) (w 0xf5c22b80bf13ce 0x11fc39384fb086a 0x5f60be8a50817f 0x2ca431580db0239)) (q (w 0x1a3c18d8b050cd2 0x36e198822d0c9e 0x271208ec787073d 0x23fc0078435090e) (w 0x47608e8487086a 0x1a62112c2250719 0xbb21c6c62b1536 0x15cc29a439f805a)))) (q (q (q (w 0x26da1ebc3510b16 0x126c36944b3834a 0x732262c9fd1066 0xfd41e141cd8ae6) (w 0x15ec3c083b107b6 0x10dc2eb849b06a6 0x73426289fd1066 0x4520e6c67b06f6)) (q (w 0x11742eb843909ce 0x15cc0e6835308aa 0x1fc4f883c2822b 0x10dc1ff800f07ae) (w 0x115442484bd0bae 0x45608a857306a6 0xffc00784110d41 0x15cc1a984390786))) (q (q (w 0xf0c208834086f7 0x454239800e8683 0x106435343b186a6 0x175c1a343418682) (w 0xd041d8434786ae 0x15cc08a834706a6 0x1ce208ac3530c12 0x1204200850d09be)) (q (w 0x10dc1e14341822a 0x124c1a08742868f 0x124c3a14341822a 0x12416243b1822a) (w 0x15a025c3af0096 0x71c29e405580aa 0x10dc1bd40578b1a 0x182c16989ac86f7)))))))) (q (q (q (q (q (q (q (w 0x260c2d1886a87b7 0x2ab41ed85c087eb 0x14d429e85d9045e 0x85c05b80bd0b1a) (w 0x12642b981cd06a6 0x12a05bc341022a 0x1441d7404b80aa 0x9bc0ee807f04ba)) (q (w 0x1f2410e81cb0b4a 0xd4c02585d9050e 0x2dc3d883410ae6 0x7f406182c480a3) (w 0x2dc3d881cb087e 0x45424080510e0a 0xfd41c840bd839a 0xebc10082d28187))) (q (q (w 0x176425482c50186 0x14438280bd0f92 0x12042b981cd06a6 0x1ec41a081150932) (w 0x30c1d74051816e 0x2401580210f92 0x12042b9835300a2 0x2dc3d88341022a)) (q (w 0xac29080a88057 0x4542298573016e 0xd9c422829a8057 0x51437c40518e72) (w 0x73402883af00b2 0x45424080cd0682 0xec40158755034a 0x1462b987c906a6)))) (q (q (q (w 0xe32054c1cd0df1 0x1c2426e84d70246 0x29e41f187550e9a 0xebc39c83670722) (w 0x240088021021e 0x2a6c33b850c8043 0xdd426b814501e6 0x1d8456440b789ba)) (q (w 0x3f4007804b062e 0x137409180b70e12 0xe4c39c87550e9a 0x2a401085d9019a) (w 0xd4c01580510a42 0xd0408a84810ae6 0x1f5439c40218762 0x260c1fe8ac30eaa))) (q (q (w 0x2401183af06ce 0xd1c1bd858d06de 0x14d41eb85d30852 0x8422d8a5d0f92) (w 0x454240857306a6 0x36a010c3b10682 0x1c3c374870902fa 0x1dbc28586f90e72)) (q (w 0x2a2c03c80a10346 0xdfc3d883af0eaa 0x10e41a3800f0096 0x267420b83d706ae) (w 0x124c0e6845b14ba 0x15cc02b83b10682 0x1204010828306a6 0x1ec40254023822a))))) (q (q (q (q (w 0x1ce423284bf0eaa 0x45424081cd0df2 0xd4c2b980570682 0x8601180210506) (w 0xa6a011c40b05a9 0x27ba015c1ef15d2 0xec319404b886a 0x15e0e382ac80a3)) (q (w 0x15e2022c04503b1 0xe6412740a185fa 0x2de245898c8153 0x1224432823d071d) (w 0x30e07586d6817b 0x36e47d82431615 0x112c0a185c90de5 0x38c12c87e70692))) (q (q (w 0x3ce1dd86990de2 0x2f600383c10179 0x41a07ec1c90559 0x38c3f341078e2a) (w 0x456225844d078e 0x11f2091c7f10559 0x8d20bec55b056e 0x16441ea41a381be)) (q (w 0x5ee0bd870e8393 0xe841cd801300a1 0x14617587088027 0x1c3a0e4c8ef0391) (w 0x15cc1b241ef841a 0x70e0e1870e83fb 0x1c3a093c1270e1d 0x4b44cb407b80f6)))) (q (q (q (w 0x1c3a096c491000e 0xe0436a42018412 0x5243094209927e 0xacc12286c08293) (w 0x4fc19b80370662 0x83606e8303028a 0x19a210bc2cb0ebd 0xe1c0be422f91ea)) (q (w 0x3f20bec4f90b3e 0x187c4fc40fd821a 0x8f62c0870e846b 0x21e2049c10f0125) (w 0x123c0db42458926 0x96630f8378836f 0x36a097c48f025d 0x141c0c040db848e))) (q (q (w 0xa600580288303 0x52033c19700cd 0x147437a401581c6 0x9762bf870e81c7) (w 0x1c3a139c2730e1d 0x6f4387427584ea 0x6ee0dd870e837b 0x1c3a14dc5830e1d)) (q (w 0x158c38742ad8aea 0xade2bd870e8567 0x1c3a169c5690e1d 0x9e438742cf859e) (w 0x9be137870e84f3 0x1c3a136c26d0e1d 0x244387408b8116 0x216042870e8123)))))) (q (q (q (q (q (w 0x1c3a03bc0770e1d 0x704387407f80fe 0xb36166870e8383 0x1c3a163c2c70e1d) (w 0x78c38741dd83ba 0x7860f0870e83c7 0x1c3a0dfc1bf0e1d 0x22438741c5838a)) (q (w 0x77e0ef870e8113 0x1c3a102c2050e1d 0x82c38742038406 0x81e103870e8417) (w 0x72a0f4c1eb03d1 0x37c06541cb83d6 0x14e411c81ca8197 0x53c0f741eb8a6a))) (q (q (w 0x1734115414d829a 0x19c20a7c2970be6 0x124c42f42d591f6 0xc4c30d84b685d7) (w 0x1e2c394434188be 0x1d321a0c0ef0682 0x7221a3c0071056 0x843a381ad04b6)) (q (w 0x31442084a5059e 0xd043aa83470e52 0x1c3a6845f0626 0x81a0e4c7290afa) (w 0x1d0a1a0c1e105a6 0x12fc39c4347836a 0x21441c800e86af 0x10841464365859a)))) (q (q (q (w 0x16743aa8347051b 0x1034413831302fe 0x1cc40078839058e 0x155c2eb86b10df2) (w 0x1d521b7c3130702 0x6f41004379836a 0x2240ff87b1056a 0x4643ad82c683ff)) (q (w 0xde40ff82c5057a 0x1ac437c85d90e62 0xc4c1c085570bae 0xc4c1c0836f06ba) (w 0x250c01c8ad283ff 0xd761668ad0856b 0xad40ec82fd0365 0x6c4453877b049a))) (q (q (w 0x9e1b580268367 0x131c26083f30f11 0x19420ecc51d06b6 0xa64002822705ca) (w 0x12126c5cb0d02 0xa66329862904fe 0xa6432e824d146d 0x19402e83cf0366)) (q (w 0x17609d840d028a 0x8320b3c4f302cd 0x6ce06e8303065a 0x872106c1df001d) (w 0xb0a126c27504de 0x1ed2129c1dd04a6 0x126c09c426f83be 0x8f41d941398012))))) (q (q (q (q (w 0x1a2c17b42998122 0x2d402380b285cb 0x8740b6800e808f 0xb0a059c1e503ce) (w 0x1ae20f2c1df026e 0x79e21a89ab13c2 0x5840ae8a2315b1 0xdae441832d8266)) (q (w 0x10e01d80430281 0x5064e9816f12e5 0x20e415f832703d1 0x1f40078a050512) (w 0x4cc0af80870122 0x5b60b6828a82df 0x15620f3c13303cd 0x2c4a0f1c38503c6))) (q (q (w 0xf84058428b810a 0x9e410583b5009e 0x68420d83bd047a 0xdbe4ca89aa8163) (w 0x72a1bdc1c51085 0xa1c12641cb8b56 0xdfe166835d0416 0x1f32137c79f04dd)) (q (w 0x7ca1a8c3510ae6 0xfec579438595aa 0xa944e0800e870f 0x44c3ac82f2854b) (w 0xb3c14d85e685e7 0xdbe21a836e8537 0x20e415f825503d1 0x82a09ac289026a)))) (q (q (q (w 0x31e16182c1018e 0xb0c0f4c1dd0439 0x95636d87b1050e 0x11421c6c51d0965) (w 0xb4c10541c38386 0x246c3ab438f83c2 0x31c10043919116 0xebe0ef807f0403)) (q (w 0xa6a1d8c25d1435 0x1c4c4d8429b8932 0xed628e86e11256 0x78a1dec2ed0771) (w 0x8120f1c23d0b3a 0xf742de42058376 0x11da1e3c58f0482 0xd940078867070e))) (q (q (w 0x55e03d808502ae 0x5c11a88cf0a25 0x66c1d040178916 0x8a41da88e91076) (w 0x1dfc3f98979123a 0x66e39487471176 0x8a627d83df1415 0x1c241e18199151d)) (q (w 0x1034075848b119a 0x1cc435a83130e62 0x35e24b80d681d7 0x16742df823304a1) (w 0x8d627b85148467 0x94620e858f0b79 0x9140d784930a2d 0x1ec042800e848b))))))) (q (q (q (q (q (q (w 0xfe402780ac80f7 0x9cc0f7820b046e 0x6f410640ad8116 0xa2403d40c7818e) (w 0x77c03b82028417 0x77c09b849e80ef 0xa141dc4137858e 0x1124009420d8e52)) (q (w 0xed43a3401381b2 0x7bc19c82ad0c1a 0x40404e81bd0062 0x794144807b001e) (w 0x4cc12a8275057e 0xab40564031859a 0x24843748747032e 0x238c429879504c6))) (q (q (w 0xc5c198833505fa 0x2c5c3a687090062 0x4cc12a821f129e 0x943948313059a) (w 0x1ca414286f88063 0xc63a187310062 0xafc0cc831708b1 0xb3409985db02c2)) (q (w 0x1ec24584fb016e 0xb3456b409d8296 0x113c2148a8c815b 0x51409f83970232) (w 0x1be402e840d06ce 0x1be40d9870880bb 0x50c08f87488297 0x19b4475881b028a)))) (q (q (q (w 0x1d320dec31d0c82 0x1ca4018809d00ba 0xc640de405d8626 0x1c4c2168936813b) (w 0x33428e86e115f2 0xabc0cd87471176 0xcc419a82fb02f6 0xee43a68729013a)) (q (w 0x964163821f0376 0x1cc4189805d0062 0x93c277804c8063 0x48416d840b10ba) (w 0x3a026ca7b06da 0x17607a810104de 0xf6407a80b112b5 0x9d40a681bf018e))) (q (q (w 0x5bc12a833f047a 0x2441668133015a 0x19a204ec031091e 0x47c1a4807304c6) (w 0x5140dc801511d6 0x1be407283cf0eb6 0x5604e80310726 0x27627d861f13a1)) (q (w 0xc4c3988031002a 0xb3443f81f2802b 0x2b625081990122 0x268c4c883c90045) (w 0xfbc43486da8047 0x762058c283074e 0x89445f86410caa 0x238c19883370632))))) (q (q (q (q (w 0x31e28e83f30cf2 0x53649b8445125d 0x5341ad8447013d 0xb7417183350b9e) (w 0x31c17d86ab05be 0x1d1c28e867907e6 0x238c16381730162 0x60407940b18772)) (q (w 0x271c28784e3031a 0x14406f80cb1046 0xee447180b10e12 0x5401883930e86) (w 0x48a00ac3130e9a 0x14f429b83390bb2 0x5404e80308163 0xc61b3824a802b))) (q (q (w 0x5639880150625 0x31e15d83050405 0x16740f0876b06b9 0x32e37c801505a6) (w 0x32c3a182850e51 0x16740f0817e8197 0xe3a065c0150196 0x4ac192807b049a)) (q (w 0x1dac1668aa7057a 0x37e2ce82d303c2 0x144a065c0cb0625 0x27642e882330a06) (w 0x3ce1b0861f09f6 0x25040d7827504a1 0x7842aa85d10c22 0x32c30f82d30b3a)))) (q (q (q (w 0x81200ac731002a 0xaf419287b1049a 0xb4c14182c703c2 0xcd427483308197) (w 0x53606c87168247 0x1b020b7c19712c9 0x1904091417f8e2a 0x18c31586310372)) (q (w 0x4fc0a2811b023e 0x15e15c805680c7 0x18aa0c0c8d70e11 0x190406885a100b6) (w 0xc042c8833500c6 0x214c34a405b866e 0xd2a031c8e3129e 0x10bc05d844f1566))) (q (q (w 0x2a6c09487150006 0x1a1c325818f0082 0x2acc263834a8083 0x10bc0a6827f089e) (w 0x1d32001c00301b2 0xf40c984d30412 0x20a201ec63111be 0x7e0d580ed003e)) (q (w 0x6c03180410079 0x166c2a5874c807b 0x64c26984e30412 0x7e401b803b006a) (w 0x17f4394848f007a 0x238c0b5866f0da2 0x7c318864d0f4e 0xc7433680630006)))))) (q (q (q (q (q (w 0x5432086870632 0xee437c87430626 0xee41808336803f 0x16c00a401f803e) (w 0xb1407e8868806b 0xde18987090506 0x74c01b82ed0e85 0x3dc116822703ea)) (q (w 0x5400d833705f6 0x7e18b801f006a 0xd618e817f0c81 0x1f8c0fd824903b5) (w 0x40c37c403b835a 0x13ec30a85d3016e 0x7c18b80150c3e 0x13ec45c403d8626))) (q (q (w 0xf410f83130c3e 0x7e19a8317003e 0x19b201eca4f0e51 0x2b72020c31900c6) (w 0x1be40468133091e 0x10447a80330e52 0x1c243748641006a 0x984134832b0426)) (q (w 0x48a01acb1704ca 0x16e00a804180c6 0x2ee099812f15cd 0x109405d88f50df1) (w 0xbf439486690ae6 0x1c24374833100b6 0x9a43a18b17006a 0x5400f826104ca)))) (q (q (q (w 0xee413281028177 0x138c1f5819481b3 0x143c2e4811481db 0x1a642cd84c70a8e) (w 0xb8401b81d301da 0x23d4365866905fe 0xbec29285fd11c6 0xee414280d90662)) (q (w 0x7c13282610e9a 0xde00a87430176 0x15cc04c80510161 0xbec374820d0482) (w 0x1ec4198858d038e 0x97c3a18037062e 0x2ec00a801f04d2 0x9f41a2852a806f))) (q (q (w 0x6b455486bb0b96 0x3b433e86948163 0xc32688e302d6 0xcac58b800380b6) (w 0x2b8c34581d505fa 0x7c00a82610162 0x543a183bd0e8e 0xde18980370002)) (q (w 0xf4016803500b5 0xc4c00a8037003e 0xbf41958002806b 0x2c40ea868915c6) (w 0x98401a8b170e8e 0x541de801f002a 0xe3a180350002 0x1ba400b818b0295))))) (q (q (q (q (w 0x7c00a826909f6 0x5e001809d0006 0x60431680cd00ad 0x109c2e085730e52) (w 0x1d1c37483b90b1a 0xc30f825f0506 0x5c00f801504d2 0x3ca00bc00304b2)) (q (w 0xc4c0018017022e 0x1b842c28530802f 0x1ca201ac5250726 0x1ba4213803513a2) (w 0x187c12f85df0e9a 0x5c00f801504d2 0x128a01ac00309f6 0x18b411c817d019a))) (q (q (w 0x94437c85bd0786 0x1ec405b80eb084e 0x1db439485d10dd2 0xd840e789d90c2e) (w 0x97c27d80350b3a 0x5413480030c3e 0x1cc41898017003e 0x560d6814e8007)) (q (w 0xd9c1cc880d1201 0x7e0348674802f 0xd624282cd03cd 0x19431881d50d81) (w 0x4fc0a2811f0236 0x51405480378372 0x1c244e586f8807b 0x16e0e281ee80af)))) (q (q (q (w 0x256a032c0a50a1d 0x274c0a0879f0f5a 0xdec43440698902 0x7743cb886b08e2) (w 0x276156821b0b4a 0x21a4052c10f06bd 0xc21a836708fa 0x181c28d85448153)) (q (w 0x87430c82870b26 0x1ec41b9809d100a 0xe6a04ec003086a 0x146c19c8545103e) (w 0x16340df85370a7a 0xab4054809d04ea 0x5c36480c8813b 0xcf401b80650612))) (q (q (w 0x1d1c28e80e30cf2 0x17f40a581b3013a 0xf4c37c88530886 0x1d0c3a687290006) (w 0x4640348056813b 0x15e240891908ea 0xc1e98435013a 0x16414a814480d3)) (q (w 0x2ab42c383410a5a 0xcf403284010b76 0x1d1c19881b310a6 0xb4c3a187290df2) (w 0x21ac561831704ea 0xba42aa85d10a36 0x1674169891303c2 0xc1e9844300d2))))))))) (q (q (q (q (q (q (q (q (w 0xaac0e0886880cb 0xb1c141846500e2 0xc0328069826e 0x27616980f280cb) (w 0x11fc04e88cf0451 0xc21a8065023a 0x1b42d0862c80cb 0xd2417e8668813b)) (q (w 0x274130826503ee 0x1ca437c87d70b22 0x15c00183d300ca 0x15e001843507a6) (w 0x196402f8a8911dd 0xd34341868b0c4a 0x5c05c8811003a 0x18b437284070286))) (q (q (w 0x1b41cf85250e9a 0x110c22f83b905da 0x1ca40328003086a 0x841de401780ae) (w 0x194001845f002e 0xa00bc74300ae 0x5ba00bc017017e 0x4240074057820a)) (q (w 0xd40f082c280bf 0x1bba032c2cd0266 0xcc41ae86bd020a 0x37c23c831715e6) (w 0x10d4242813300ca 0xe4c00b85010006 0x2761ac894480cb 0x1b0c19b892d0a59)))) (q (q (q (w 0x173c31582910526 0x2743a3851d01c6 0x38406884b1095e 0x142c01e829f019a) (w 0x110c3a6850d10a6 0x134c27f85010006 0xf600b84fb0e86 0xe2c04984bd001d)) (q (w 0xb4c0f0868508de 0x1be40a581b3007a 0x140427f800300ca 0x1960018069002e) (w 0x117417d85a90e8d 0xf0c0828057013a 0x9840a34057890a 0x130c3d38a15045a))) (q (q (w 0x142c42980570e12 0x134c37c897b0dd2 0x140427f83c3078a 0xee40328003002e) (w 0x6b429f83f080af 0x1b43a3803d023e 0x34406e85910fae 0x15c31680cd013a)) (q (w 0x5c28084ff00ca 0x274176403d8006 0x15c316803d019a 0x13fc280800308be) (w 0x13ec3a18065002e 0x2443e7403d802e 0x1e1c3944057847a 0x5c28084ff0786))))) (q (q (q (q (w 0x1a1200bc003007a 0x2c5c385403d83c2 0x6439940658e66 0x9e1b880268033) (w 0x24e3fc85cd0f79 0x1dc2a381a50d01 0x5641c78adb0e9e 0x65c0d48a85059a)) (q (w 0x97c12382430116 0xc7413183350dd6 0x1a5415881d505f6 0x29ac009809d802e) (w 0x1ea009c50f098e 0xb4c0f0837f1072 0x12b427180128153 0xb340ac40138a1e))) (q (q (w 0x41c0198adb0163 0x25c54284d90d32 0x22c0cb8279016a 0x102420185070dd6) (w 0x253c00b80130802 0x27406680b08027 0x9e405a8097150a 0x1304375808b032e)) (q (w 0x142c20084090806 0x1bec4a780130a1a 0x562009c0170e66 0x1a3204bc2cd0266) (w 0x27634a8909160a 0x172c25a8371011d 0x112411082970b8e 0xc040dc83371476)))) (q (q (q (w 0x1b3c1dd850b013a 0x239c28684030d2a 0xab40e8408f929e 0x4e0da8012813b) (w 0xa1400b81b50e65 0x6d439540138026 0x4e00980b1802e 0x1394032c01700c9)) (q (w 0x4c032808f0026 0x5c2f8873280cb 0x24a032c01300ca 0x19439086ff08d6) (w 0x283c41b40138026 0x75419b406584f6 0x18c18e83190c8a 0x1e52020c0130082))) (q (q (w 0x2c2031c86f0646 0xa1c0f440418082 0x23e15f82c3043e 0x18e272820f00c5) (w 0x24e27085950c09 0x1c7a058c26b0fb5 0xb3c1d840b5859e 0xc5c0478b04816f)) (q (w 0x1b84429890a811f 0x26a43a380e50372 0x1ca4003874d059e 0x1cc426384c10eaa) (w 0x2e612e88251006 0x2e416b83150df1 0x1e5205cc25d104a 0xc0417e809300c6)))))) (q (q (q (q (q (w 0x131c26087110642 0x97405a873100c7 0x2d605c80070e9a 0x97441282cf0bd1) (w 0x1d3205cc0b5091a 0x1cc405c800700c6 0x2d63a880b50536 0xc8404987b30799)) (q (w 0x65c55f409389ca 0x1244168836a8173 0x1d44003874c8177 0x56c5878a848193) (w 0xda437481970102 0x1c394812d04e2 0x2ea040c491019a 0xac3f140bb8266))) (q (q (w 0x1ada015c923028a 0xbf4015826107ce 0xae0d6829d0602 0xce42b88a6d0e8d) (w 0x209439880751006 0x3640b9809281b3 0x1cc419d80748127 0x1d4404980c880eb)) (q (w 0x11b41b74093816a 0x25444e28021092a 0x1cc43a384350906 0xb4438f40d9800e) (w 0x36439887470ae2 0x1d4405a809300ea 0x18b406240758192 0x15c403188250bc2)))) (q (q (q (w 0x18e20687470df2 0x1be2049c7b71565 0x131c031840d0056 0x1ba2031ca330057) (w 0x2ee05d8197109e 0x1d5445d80810125 0x108a040c7470176 0x2ec3aa808105a2)) (q (w 0xe52015c02b00c6 0xac02840638922 0x1d4406480750886 0xea405e402b816a) (w 0x81a028c5130c42 0x3409a4075838a 0x18b4392400d800e 0xae01580ee8103))) (q (q (w 0x24e20a841f0785 0x13ec288841300a1 0x1d42028c4890c3a 0x13e4253402b8056) (w 0x95c1c140b589ea 0x14a450940bb890e 0x8f4007808903de 0x2f607c807a8113)) (q (w 0x72a054c2cd0151 0x15cc1a88191010e 0x57407a807a810f 0x10f403340c582c2) (w 0x122c4f540d985de 0x3ae167812681bb 0x1cc2029c05301dd 0x14c3a840ed8d8a))))) (q (q (q (q (w 0x33422040f38056 0x120c4a9825d08ae 0x189c39840f7886a 0x3dc076872881fb) (w 0x1be43a880f3016e 0x12343ec80f281db 0x18a076c75101da 0x1d4407680530c36)) (q (w 0xacc2aa402b8056 0x116a029c52103c2 0x2ac2aa85d70746 0x2ae11e859d03c2) (w 0x784160820b0401 0x17a076c2cd05a6 0xab403a405f81f2 0x57c1d7805e80eb))) (q (q (w 0x3de095807a81e7 0x2643e28047014d 0x6240c1830f0462 0x1eec25e8066814f) (w 0x125c0cc83c10052 0x1cc2014c1050eea 0x7343a34067893a 0x22c1c240f98df2)) (q (w 0xf34285408b833a 0x41e01587388207 0x1d4412e82cf0bc5 0x4640478ae48213) (w 0x179406880e10c62 0xdb455c846909ba 0xc4c26e829b0e52 0x1c01580ef0e9a)))) (q (q (q (w 0x20943a882cf020e 0x2024003c7510212 0xfa4003408f820e 0x7243a84007820e) (w 0xb92003c107000e 0x1c3aa40ef9366 0x23c31b8728800f 0xc4c3a880070c36)) (q (w 0xe9439c40078056 0x19a047c0c90056 0x1d4400386fb104a 0x1c37c408f811e) (w 0x23c30d8067000f 0x3e439440678ea2 0x1ca42be87ea811f 0x1cc40338751000e))) (q (q (w 0x1e01587390036 0xae00380410e65 0x19e1b6863f0ed1 0x1162a280450a8d) (w 0x2222064c1dd0579 0x4f407740b5816a 0xde06d803681df 0x41e2e285ed02cd)) (q (w 0x1ccc3a280410e75 0x1fea084c0070006 0x16408c834100ca 0x1960f08145027e) (w 0x6e4032810705a9 0x2142083c2790fb6 0x19437484d3084e 0x97c47b847f08c2))))))) (q (q (q (q (q (q (w 0x11fc21a814b0fb6 0x41c37440658e9a 0x6cc07286e3079e 0x1d3428280650e62) (w 0x1d52032c739068e 0x43e0038107802e 0x19603281158e72 0x45e3aa80170e71)) (q (w 0xf208dc4bf00c9 0x1d3416987551002 0xf0c2e88148807b 0x187c1b089630866) (w 0x1674029803d0e86 0x1d34169811b0eaa 0xf61c9806508be 0x10600380410e61))) (q (q (w 0xf9420384d10d59 0xd64408883b0956 0x157405281eb0672 0x1c243a686c70a42) (w 0x1d0c020844302ca 0x1061c9803d0e72 0x104029c40f0e8d 0x203405a4041807a)) (q (w 0x1b407e873900da 0x45c01e804100a6 0xf601e8809000e 0x10639a80170e89) (w 0x14e1e1809b014d 0x1f6a032c0db0c91 0xbda01bc03d006e 0x18c440d837101c6)))) (q (q (q (w 0xbda052c6690d12 0x29e344863106e2 0xc6c582801f0fc2 0x3941988337063e) (w 0x19b200fc0d101c2 0xbf403280a5814a 0x34407080e5003e 0x45401e803702d2)) (q (w 0x7c415804c803f 0xde316801f807a 0x237c33687bf014d 0x34407080e500da) (w 0x69c1328aec809b 0x13446f88e4814f 0x13606880e100da 0x38402682fd03ed))) (q (q (w 0x7c01e8037014e 0x1fc0ff401f8df2 0x1d0c08e828d03c2 0x1d3439c82d30e52) (w 0x1c08b801f036a 0x78c3b880aa806f 0x12fc3aa81b30e12 0x117c3a687290626)) (q (w 0x8ba01bc01f006e 0x1004041403d8c9e 0x1d0c40987ef0dd2 0x474240811910d2) (w 0x117c08b83810cb6 0x227c01e404d800e 0x1cc4072807f879e 0x1ca43a68117009a))))) (q (q (q (q (w 0xdc003801f08be 0xec1958178809b 0x96c31886610246 0x16440108747035a) (w 0x7c39480371652 0xde02687390626 0x39402182b5114d 0x51403080b08077)) (q (w 0x28dc2ca8376809b 0x19cc0264045808a 0x1522026c0a10cca 0x18c4021891f0e7e) (w 0x13400285cb04fe 0x284336862f0ca2 0x1a4402240058372 0x10e332865d0cda))) (q (q (w 0x1a2449586470a59 0x11628e81d5052a 0x147401d81b10085 0x42a002c3cf000a) (w 0x1201dc493056e 0xd5a002c0e500ca 0x1cc43a18729023a 0x12021c1b5003e)) (q (w 0x10c072807f0036 0x45a002c01f006e 0x1c01b80050046 0x18ac23380728087) (w 0x1d1c0718679008a 0x169c02c80d10076 0x1d0c09088071572 0x6c00f87290086)))) (q (q (q (w 0x1408b87550006 0x1d1a01dc007006e 0x3342cb845d0676 0x10c3a184931572) (w 0x45c3aa80030076 0x7c01b8729000a 0x5c3814005800e 0xc399401f8e16)) (q (w 0x1600286f8806f 0xee3a687390152 0x3143dd80850f8d 0x742021c005059a) (w 0x94c0ac82030202 0xa1c144832900f6 0xb3416182c10432 0x1f741c74045800a))) (q (q (w 0xb3407687bb010a 0x37c3aa404d800a 0x582026c04d000a 0x186002815d017a) (w 0x182032c0030ea9 0x1ce002838501ee 0x2a6c231816300dd 0xdb426f89910bfe)) (q (w 0x197c0bb806680df 0xc5c2e486410c3e 0x1e9c50a839104ce 0x1ba40cc87090d7a) (w 0x1d0c24b808b00e6 0x1ca4166836d00de 0x134002874d0eaa 0x4e43dd80f280cf)))))) (q (q (q (q (q (w 0x8f416680910936 0x1ce4026800500ce 0x1343a683a500cf 0xa6401885b680df) (w 0x188c200823d00ae 0x177c28284dd0a1a 0x1343a680670bfa 0x126c09d80f9039a)) (q (w 0x14003806f0e52 0x1d0c05686dc8063 0x1403787290062 0xc6189873900ce) (w 0x123c048805d02bd 0x1c2402bc133059a 0x17645e80050062 0x684136853300ed))) (q (q (w 0x1154082832906c6 0x1a6c1008287077e 0xa2c0ab81df10da 0x1c3401a83d31356) (w 0x4c242843500c2 0x1c00b804d0a0a 0xc40028133059a 0x80410c809c8027)) (q (w 0xd60ef81e50406 0x1f6c0808adb04be 0x5c021815702be 0x4cc1668007009a) (w 0x13602e8031000a 0x77c10082ad0089 0x1c00b809715b6 0xc40028133059a)))) (q (q (q (w 0x5c0048034808b 0x1409982cd000e 0x77419440098062 0x10f441c816d057e) (w 0xe3439e40358512 0x16a030c0750406 0xa54013405b855a 0x1cf428e89b7114e)) (q (w 0x4403081d300b6 0x97c0048035001e 0x1140a887db0662 0x1c8c01d8133059a) (w 0xc84242872d08be 0x17400980050916 0x1c0188017009a 0x1ec0aa80348013))) (q (q (w 0x4cc1668007002e 0x1340048031000a 0x33428c40098dba 0x1409982cd02be) (w 0x66402140118062 0x15c00980410916 0xc422f8005000e 0x1ccc24280108027)) (q (w 0x9ec144854f00f6 0x1c0188017000a 0x7c18182110606 0x1c22f80090026) (w 0xc40028133059a 0x6dc0fe83b28013 0x461df84bb07ee 0x4e0048261065d))))) (q (q (q (q (w 0x1012013c04b0009 0x256a018c50d1536 0x11ec5088695078a 0x238c01884d309c6) (w 0xc7418c830103aa 0x1bac1348335066e 0x9c01587330172 0x1d1400281330012)) (q (w 0x30a013c007002e 0xc0c3d187330032 0x1d1422f8027003e 0x2582013c007002e) (w 0xac3cf807d0022 0x2b6c08280f50202 0x5c3a280050266 0xa3a008c027000e))) (q (q (w 0x17c0198331063a 0xc0c06680050012 0x1ccc00c86d68057 0x4400f83030056) (w 0x1d1422f8027019a 0x461a38007002e 0x121424781b50211 0x1d0c008845f000a)) (q (w 0x227c00986cc8023 0x5bc1e140138012 0x140cc848b0876 0x17ec0438a708033) (w 0x10f40b68009000a 0x154c0078a050512 0x1e9400b80bb00fa 0x1c0cc848b02b6)))) (q (q (q (w 0x5e00880050266 0xc844e480190dd1 0x122c09987a50012 0x14a00cc2fb000a) (w 0x1ba404980d902ea 0x122c09987a510ae 0x5c00c80050332 0x5e08780090022)) (q (w 0x9dc42a856d02e1 0x2bc0238187009e 0x272437480930136 0xf0c0cc80090642) (w 0x37424581310f4a 0xbec1968153000a 0x3340cc848b0026 0x40400780110066))) (q (q (w 0x43c002801701ea 0x2c2400440118dba 0x117c00881168027 0x8ac0784011800e) (w 0xa742e6827f0686 0x4ec0d68aa90d76 0x1ce200bc009000a 0xde43a140118022)) (q (w 0xd9c34f874c8033 0x134421884630eae 0x268c26f84070806 0x1c00880011322) (w 0x4ec292808f0032 0xcca00fc0050e86 0xe433486630d0e 0x7ec18082fd0492)))))))) (q (q (q (q (q (q (w 0x215c4e486670fc6 0x1c008800104d2 0x2312013c009035a 0x2340ad812b13a6) (w 0xae0cb81050936 0x168c3a680b30ab5 0xf0c3ab836708b6 0x10c423183630132)) (q (w 0x147c0c481850956 0x264426f88530206 0x640cb810512ca 0xac394801705f6) (w 0x1d1c01386e90002 0x1c240028743003e 0x1d5200bc0070022 0x664533861f0fb6))) (q (q (w 0x660048269000a 0x1d1c1b6837d0e99 0x1ac0d281ad073a 0x8fc00c87290cce) (w 0x41400486e905ea 0x1dd419c81990022 0x28c1ac4019800a 0x170c2e484ec803f)) (q (w 0x15343f68a6d0602 0x134c3aa801f0e8e 0xa442887290c3e 0x64213802b01ae) (w 0x5c3ba84970672 0x1c2408280110012 0x8d41e14017800a 0x6630f82e70592)))) (q (q (q (w 0xedc2e5827d117d 0x9840d680151552 0x135418187a7011e 0x2400080050276) (w 0x1d0c0038011002e 0x2aa41a68306802b 0x39c06a827d0c66 0x1a6415887950d0e)) (q (w 0x8b40b182610776 0x135418187a70996 0x1d0c00b80090002 0x2600a80070022) (w 0x109c00c88bd0ea9 0x5c00986e9033a 0x1cc40028009092e 0x1600380110002))) (q (q (w 0x6d408b4007804a 0xb4011874c8013 0x1400480070df2 0x18b406780a48013) (w 0x1a406d82ff0d1e 0x1f6c388842b0e9a 0x1c24394802d0642 0x1ce408b81d7023a)) (q (w 0x1d0c00386f90886 0x25f2008c0050012 0x1194198813f03be 0x5ec0e182fb019a) (w 0x1400386f9058e 0x50c00e80ee8027 0x1b4351862d06da 0x5e003823a802b))))) (q (q (q (q (w 0x1644ef85eb0759 0x5c09f8143019a 0x1ca41a984930842 0xb43a68013002a) (w 0x149400487430022 0x1400386f90886 0xbcc00682a48013 0x120c07582830596)) (q (w 0x2600280090ea2 0x1ce400980211095 0x1e00386f90012 0xa9a004c01b0e71) (w 0x14155400d800a 0x4e00282a88023 0x44200ac005055d 0x1407f4017800a))) (q (q (w 0x6e00282a08033 0xa8a00ec0050225 0x14141401f800a 0x9600282d88043) (w 0xc32013c00505f1 0x1404f4029800a 0xc600282f08057 0xc42019c0050429)) (q (w 0x1433f4035800a 0xee00281f08073 0xd52021c00505d9 0x1431e4045800a) (w 0x12e0028070808f 0xee2016c0050059 0x14232404d800a 0x14e00280fa809f)))) (q (q (q (w 0x43202bc0050595 0x140e04059800a 0x176002821680b7 0x6ea02fc005058d) (w 0x140d14061800a 0x1a6002817a80cf 0x4da035c0050385 0x14065406f800a)) (q (w 0x17b42568602800b 0x16602c800e80e3 0x292a01bc0370e5d 0x33403482fb0042) (w 0x1a6026805f00d6 0x45a035c0070e61 0x1ce3a8845f068e 0x1c2406088f30711))) (q (q (w 0x1ba449d82ff09a6 0x10ac4e4825f007a 0x13419087db0e22 0x15cc243806b00d2) (w 0x150c074881080eb 0x24ec023859509d6 0x18c401e86570c02 0x1494190811f0856)) (q (w 0x34c03681431246 0x1ca403580690c5a 0xb4026874d00ea 0xb63a8810700e6) (w 0x1c4417d8a490025 0x844d388250e52 0x13401680570aee 0x1c185402d80d2)))))) (q (q (q (q (q (w 0x42003c02d0e72 0x12a00ec01d00b6 0x74434800f0032 0x66010805f00de) (w 0x20ec1e584eb1215 0xd0c48785ef07da 0x150401d80330d52 0x193c3168711023e)) (q (w 0xb60368afb0286 0x88c49d88fd0065 0xc84215803c8067 0xf6026893b0077) (w 0x7b43498377114d 0x38c29788f10c66 0x16641a288e90a3a 0x13ac36586990c02))) (q (q (w 0x23ac47a803b09e6 0xf432789230fb6 0xf602980588077 0x1cc2023c0070e8d) (w 0xa02029c347023a 0x219c41c802f06ce 0x1bc044800b087a 0xd1c3ee848700be)) (q (w 0x52005c0530076 0xf401f89370d7e 0xac384803300e2 0x6439888bb00ce) (w 0xc84394805f00de 0x11c38882fb0fb6 0x11c026800b000e 0x1ca401d802c802b)))) (q (q (q (w 0x1340058047009a 0x12fc39c8015008e 0x233c1e1400b809a 0x1f0200ac3ab0146) (w 0x45a007c00f0062 0x77c02740198016 0x17c01082c10096 0xcdc1e887008057)) (q (w 0xbec492852f0662 0x3340088013034a 0x19e40158119027e 0x17c02680470a3a) (w 0xc9c06440138042 0x3a015c05f0042 0x4c032400f809e 0x31c01240138016))) (q (q (w 0xaf402487b100c2 0x11400781df0582 0xac02f8021003a 0x4e0098750801f) (w 0x148c3a7800f0005 0x1d52007c0070016 0x124027401d8016 0x1840068011018e)) (q (w 0xaf400e80030f62 0x4c00781e10582 0x1d2a006c05f0042 0x4c0068753000a) (w 0x2dc00e40058016 0x12e43b24005800a 0x1459484df0046 0x169c1ba8038801b))))) (q (q (q (q (w 0x2ca409084df1572 0x140218173000a 0x10a007c04d000e 0x1c002804d0242) (w 0x18cc349800c8023 0x1a3c008813f019e 0x3c0218b290e12 0x1d0c0038005009a)) (q (w 0x124c00b8014801b 0x460d78094801f 0xd3c00840138756 0x183c09283c68023) (w 0x1ec400d801f035e 0x1544368095064a 0x13c03c801105d6 0x914007819f0026))) (q (q (w 0x84026813b0c3e 0x36394800d003a 0x1ccc43e861b004d 0x36005800d006e) (w 0x102007c8090085 0x3c00580051012 0x14003804d001a 0x1c00780048023)) (q (w 0x23744038734801f 0x3c3a0861b00ae 0x134008800500da 0x3e398801d001a) (w 0x64008c8090009 0x1cda009c00d009a 0x17400980bf0022 0x3c00e800d009a)))) (w 0x3e221800d8e62 0x340058001022d 0xc00b0ea6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2081016),(1,17114497145),(2,40),(3,229),(4,1753173),(6,84),(7,213),(14,254),(16,179),(20,101167016550548),(26,1148554809479782615),(33,1026874047126118425),(40,140204444491991),(43,2039993),(49,140754200223897),(64,8265042117726663024660),(441,140754602934444),(1023,140204444410057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (w 0x400780030ea1 0x1be402180808003 0x8402b8029019a 0xd41b98007000a) (w 0x430d87ff00c6 0x144003801d08be 0x340048001003a 0x0)) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h56 h58 h59 h62 h64 h79 h91 h110 h120 h122 h123 h126 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3979 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2751765 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1023,Z2011,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z178,(R (R Z1256 u17 17) u27 27),Z2251,Z3613⟩,⟨Z496,(R u32 Z1511 32),Z2425,Z3950⟩,⟨(R (R Z693 u16 16) u142 142),Z1799,(R u120 Z2692 120),(R (R Z693 u16 16) u142 142)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1077 21),(R u120 Z2054 120),(R u120 Z3307 120)⟩,⟨(R Z296 u69 69),Z1326,Z2267,Z3689⟩,⟨(R u15 Z519 15),(R u32 (R u15 Z1563 15) 32),(R u121 Z2516 121),Z4103⟩,⟨(R (R Z827 u79 79) u96 96),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u120 Z2839 120),(R (R Z827 u79 79) u96 96)⟩⟩,⟨⟨(R u1 Z102 1),Z1128,(R Z2112 u97 97),Z3390⟩,⟨(R u65 Z437 65),(R (R u91 Z1391 91) u123 123),Z2330,Z3811⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1727,Z2610,Z4138⟩,⟨Z923,(R u101 Z1895 101),(R u120 Z2911 120),Z923⟩⟩,⟨⟨Z152,(R u32 Z1187 32),Z2188,Z3505⟩,⟨Z473,(R u21 Z1455 21),Z2390,Z3901⟩,⟨Z616,(R Z1760 u97 97),Z2676,Z616⟩,⟨(R u91 Z971 91),(R u101 Z1938 101),(R (R Z3099 u122 122) u123 123),(R u91 Z971 91)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1039,Z2029,Z3241⟩,⟨Z183,(R u121 (R u91 Z1277 91) 121),Z2255,Z3639⟩,⟨Z500,(R Z1525 u62 62),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3959 u62 62) u126 126)⟩,⟨(R Z723 u110 110),Z1809,(R (R (R Z2777 u53 53) u56 56) u62 62),(R Z723 u110 110)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1083 21),Z2064,Z3319⟩,⟨Z363,(R Z1337 u122 122),Z2271,Z3696⟩,⟨(R Z536 u27 27),(R (R Z1603 u79 79) u96 96),Z2560,(R (R Z4112 u62 62) u126 126)⟩,⟨Z896,Z1859,Z2850,Z896⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1140 21),Z2135,Z3417⟩,⟨(R u65 Z450 65),(R u91 Z1423 91),Z2342,Z3820⟩,⟨Z596,(R Z1734 u33 33),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4147⟩,⟨Z929,(R u37 Z1907 37),(R u57 Z2926 57),Z929⟩⟩,⟨⟨Z159,(R u32 Z1199 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3521⟩,⟨Z477,(R Z1470 u157 157),(R u15 Z2395 15),(R (R Z3916 u62 62) u126 126)⟩,⟨(R u15 Z622 15),Z1770,(R u120 Z2680 120),(R u15 Z622 15)⟩,⟨(R Z985 u81 81),(R u37 Z1961 37),(R Z3104 u122 122),(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1046 21),(R u120 Z2043 120),(R Z3258 u123 123)⟩,⟨Z187,Z1294,Z2259,Z3649⟩,⟨Z504,(R (R Z1549 u96 96) u126 126),(R Z2482 u110 110),Z4033⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R Z1817 u97 97),(R (R Z2804 u117 117) u126 126),(R (R (R u15 Z745 15) u16 16) u143 143)⟩⟩,⟨⟨Z87,(R u85 Z1104 85),(R u57 Z2076 57),Z3325⟩,⟨Z402,(R u91 Z1369 91),(R u37 Z2284 37),Z3746⟩,⟨Z547,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z4122 u62 62) u126 126)⟩,⟨Z901,Z1868,(R u120 Z2894 120),Z901⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1156 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3488⟩,⟨Z462,(R u91 Z1430 91),(R Z2354 u62 62),Z3825⟩,⟨Z604,Z1750,Z2639,(R (R Z4165 u62 62) u126 126)⟩,⟨(R Z934 u81 81),(R u37 Z1911 37),(R u121 Z2939 121),(R Z934 u81 81)⟩⟩,⟨⟨Z163,(R u120 Z1218 120),Z2203,Z3545⟩,⟨Z481,(R u85 Z1487 85),(R u15 Z2401 15),Z3928⟩,⟨(R (R Z670 u69 69) u79 79),Z1775,(R u120 Z2684 120),(R (R Z670 u69 69) u79 79)⟩,⟨Z995,(R u37 Z1971 37),(R u57 Z3124 57),Z995⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1062 85),(R u120 Z2049 120),(R Z3263 u123 123)⟩,⟨Z287,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2263,Z3665⟩,⟨Z512,(R u32 (R u15 Z1556 15) 32),(R Z2487 u110 110),Z4043⟩,⟨Z816,Z1825,(R (R Z2829 u53 53) u56 56),Z816⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1109 85),(R u121 Z2100 121),Z3352⟩,⟨(R u1 Z408 1),(R u91 Z1378 91),(R Z2299 u173 173),Z3765⟩,⟨(R Z560 u79 79),Z1712,(R Z2591 u122 122),(R (R Z4131 u62 62) u126 126)⟩,⟨(R Z908 u17 17),(R u37 Z1879 37),(R u120 Z2907 120),(R Z908 u17 17)⟩⟩,⟨⟨Z141,(R u85 Z1168 85),(R Z2167 u122 122),Z3496⟩,⟨Z469,(R Z1446 u96 96),(R u15 Z2386 15),Z3871⟩,⟨Z612,Z1755,(R Z2645 u123 123),Z612⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1932 101),(R u121 Z2943 121),(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨Z174,(R u120 Z1227 120),(R Z2220 u123 123),Z3598⟩,⟨Z489,Z1496,Z2413,(R (R Z3938 u62 62) u126 126)⟩,⟨Z681,(R Z1788 u33 33),Z2688,Z681⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1988 101),(R u121 Z3150 121),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1036,Z2016,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z180,(R u121 (R u91 Z1265 91) 121),Z2252,Z3632⟩,⟨Z497,(R u32 Z1512 32),(R Z2432 u79 79),Z3951⟩,⟨(R Z719 u110 110),Z1800,Z2693,(R Z719 u110 110)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1078 21),Z2055,(R (R Z3313 u96 96) u126 126)⟩,⟨(R u15 Z308 15),Z1328,Z2268,Z3690⟩,⟨Z521,(R u15 Z1573 15),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4104⟩,⟨(R (R Z828 u79 79) u96 96),Z1846,(R u120 Z2840 120),(R (R Z828 u79 79) u96 96)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1130 21),Z2117,Z3412⟩,⟨(R u65 Z440 65),(R (R u91 Z1392 91) u123 123),Z2333,Z3813⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1728,Z2613,(R (R Z4139 u62 62) u126 126)⟩,⟨Z924,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2923 57),Z924⟩⟩,⟨⟨Z155,(R u32 Z1190 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3506⟩,⟨Z474,(R u21 Z1456 21),(R u15 Z2391 15),Z3906⟩,⟨Z617,(R Z1761 u97 97),Z2677,Z617⟩,⟨Z972,Z1958,(R (R Z3100 u122 122) u123 123),Z972⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1040,(R Z2034 u56 56),Z3246⟩,⟨Z184,(R u121 Z1280 121),Z2256,Z3641⟩,⟨Z501,Z1532,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3960⟩,⟨(R u15 Z736 15),Z1811,(R u120 Z2791 120),(R u15 Z736 15)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1085 21),(R u57 Z2067 57),Z3321⟩,⟨(R (R Z377 u16 16) u136 136),(R Z1338 u122 122),Z2276,Z3742⟩,⟨(R u91 Z541 91),(R u32 Z1608 32),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4113⟩,⟨Z897,Z1865,(R Z2858 u117 117),Z897⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1141 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3425⟩,⟨Z455,(R u91 Z1424 91),Z2344,Z3821⟩,⟨Z597,(R Z1735 u33 33),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4151⟩,⟨(R Z930 u81 81),(R u37 Z1908 37),(R u57 Z2927 57),(R Z930 u81 81)⟩⟩,⟨⟨Z160,(R Z1205 u56 56),Z2197,Z3522⟩,⟨Z478,(R u85 Z1475 85),(R u15 Z2398 15),Z3917⟩,⟨(R Z643 u5 5),Z1771,Z2681,(R Z643 u5 5)⟩,⟨Z989,(R u37 Z1962 37),Z3105,Z989⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1050 21),(R u120 Z2045 120),(R Z3259 u123 123)⟩,⟨Z188,Z1296,Z2260,Z3651⟩,⟨Z505,(R (R Z1550 u96 96) u126 126),(R Z2483 u110 110),Z4038⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1818,Z2806,(R (R (R u15 Z746 15) u16 16) u143 143)⟩⟩,⟨⟨Z88,(R u85 Z1106 85),(R u57 Z2080 57),Z3327⟩,⟨Z403,(R u91 Z1372 91),(R u37 Z2285 37),Z3747⟩,⟨(R u91 Z548 91),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2583,Z4123⟩,⟨Z903,Z1869,(R u120 Z2899 120),Z903⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1157 85),Z2147,Z3489⟩,⟨Z463,Z1434,Z2382,Z3854⟩,⟨Z605,Z1752,(R Z2641 u123 123),Z4166⟩,⟨Z936,(R u37 Z1912 37),(R u121 Z2940 121),Z936⟩⟩,⟨⟨Z164,Z1220,Z2205,Z3546⟩,⟨Z484,(R u85 Z1488 85),(R u15 Z2402 15),Z3931⟩,⟨Z671,Z1782,(R u120 Z2685 120),Z671⟩,⟨Z1001,(R u37 Z1972 37),(R (R Z3129 u53 53) u62 62),Z1001⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1066 85),Z2050,(R u120 Z3295 120)⟩,⟨Z288,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2264,Z3666⟩,⟨(R u15 Z513 15),(R u32 Z1557 32),Z2488,Z4047⟩,⟨Z818,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z2830 u53 53) u56 56),Z818⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1110 85),(R u121 Z2102 121),Z3359⟩,⟨(R u1 Z420 1),(R u91 Z1384 91),(R u101 Z2313 101),Z3773⟩,⟨Z565,Z1723,(R Z2592 u122 122),Z4132⟩,⟨Z920,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2908 120),Z920⟩⟩,⟨⟨Z149,(R u85 Z1170 85),(R (R Z2168 u110 110) u122 122),Z3498⟩,⟨Z470,Z1447,Z2387,Z3872⟩,⟨Z613,Z1756,(R Z2646 u123 123),Z613⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z1934 101),(R u121 Z2944 121),(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨Z175,Z1235,(R Z2221 u123 123),Z3599⟩,⟨Z491,Z1500,Z2414,Z3939⟩,⟨Z689,Z1796,Z2689,Z689⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1995 101),(R (R Z3155 u117 117) u126 126),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1037,Z2020,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z181,(R u121 Z1271 121),Z2253,Z3633⟩,⟨Z498,(R u32 Z1514 32),Z2435,Z3952⟩,⟨(R Z720 u110 110),Z1801,Z2697,(R Z720 u110 110)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1080 21),(R u120 Z2056 120),Z3317⟩,⟨(R Z323 u5 5),Z1331,Z2269,Z3691⟩,⟨(R u15 Z525 15),(R u91 Z1592 91),Z2541,Z4105⟩,⟨Z883,Z1849,(R u120 Z2841 120),Z883⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1131 21),Z2122,Z3413⟩,⟨(R u65 Z441 65),(R (R u91 Z1393 91) u123 123),Z2336,Z3816⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1729,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4140⟩,⟨Z925,Z1905,(R u57 Z2924 57),Z925⟩⟩,⟨⟨Z156,(R u32 Z1193 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3517⟩,⟨Z475,(R u21 Z1458 21),(R u15 Z2392 15),Z3909⟩,⟨(R u15 Z619 15),(R Z1763 u97 97),(R u120 Z2678 120),(R u15 Z619 15)⟩,⟨(R u91 Z980 91),(R u37 Z1959 37),(R (R Z3101 u122 122) u123 123),(R u91 Z980 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1041,(R Z2035 u56 56),Z3253⟩,⟨Z185,Z1288,Z2257,Z3644⟩,⟨Z502,Z1543,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4017⟩,⟨(R u15 Z737 15),(R Z1813 u97 97),(R u120 Z2792 120),(R u15 Z737 15)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1102 u150 150),(R u57 Z2070 57),Z3322⟩,⟨Z400,(R Z1339 u122 122),(R u37 Z2278 37),Z3743⟩,⟨Z542,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4115⟩,⟨Z898,Z1866,(R u120 Z2887 120),Z898⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1142 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3447⟩,⟨Z459,(R u91 Z1428 91),Z2347,Z3823⟩,⟨Z602,(R Z1737 u33 33),Z2630,(R (R Z4152 u62 62) u126 126)⟩,⟨(R Z932 u81 81),(R u37 Z1909 37),(R u57 Z2928 57),(R Z932 u81 81)⟩⟩,⟨⟨Z161,Z1214,Z2198,Z3524⟩,⟨Z479,(R u85 Z1481 85),Z2399,Z3918⟩,⟨Z650,Z1773,Z2682,Z650⟩,⟨Z990,(R u37 Z1969 37),(R u57 Z3117 57),Z990⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2046,(R Z3260 u123 123)⟩,⟨Z190,Z1305,Z2261,Z3661⟩,⟨Z506,(R (R Z1552 u96 96) u126 126),(R Z2485 u110 110),Z4041⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1819,Z2823,(R (R (R u15 Z748 15) u16 16) u143 143)⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1107 85),(R u121 Z2093 121),Z3328⟩,⟨Z405,(R u91 Z1373 91),(R u37 Z2287 37),Z3749⟩,⟨(R u91 Z554 91),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R Z2588 u122 122),Z4124⟩,⟨(R Z904 u17 17),Z1870,(R u120 Z2905 120),(R Z904 u17 17)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1166 85),(R (R Z2164 u110 110) u122 122),Z3491⟩,⟨Z465,Z1436,Z2383,Z3866⟩,⟨Z606,Z1753,(R Z2642 u123 123),(R (R Z4167 u62 62) u126 126)⟩,⟨Z943,(R u37 Z1913 37),(R u121 Z2941 121),Z943⟩⟩,⟨⟨Z172,(R u120 Z1221 120),(R Z2217 u123 123),Z3547⟩,⟨Z486,(R u85 Z1490 85),Z2409,Z3932⟩,⟨Z677,Z1785,(R u120 Z2686 120),Z677⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1985 101),(R u121 Z3143 121),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 Z2051 120),Z3296⟩,⟨Z290,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2265,Z3668⟩,⟨Z516,(R u32 (R u15 Z1561 15) 32),(R u57 Z2490 57),(R (R Z4048 u62 62) u126 126)⟩,⟨Z821,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u120 Z2837 120),Z821⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1111 85),(R u121 Z2106 121),Z3385⟩,⟨(R Z429 u137 137),(R (R u91 Z1389 91) u123 123),(R u101 Z2320 101),Z3774⟩,⟨Z567,Z1724,(R Z2593 u122 122),Z4133⟩,⟨Z921,(R u101 Z1889 101),(R u120 Z2909 120),Z921⟩⟩,⟨⟨Z150,Z1180,(R (R Z2169 u110 110) u122 122),Z3500⟩,⟨Z471,(R u21 Z1449 21),Z2388,Z3895⟩,⟨Z614,Z1757,(R u120 Z2674 120),Z614⟩,⟨(R u91 Z967 91),(R u101 Z1935 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u91 Z967 91)⟩⟩,⟨⟨Z176,(R u57 Z1242 57),(R Z2222 u123 123),Z3601⟩,⟨Z492,(R u32 Z1501 32),Z2416,Z3943⟩,⟨Z690,Z1797,(R u120 Z2690 120),Z690⟩,⟨Z1017,(R u101 Z1996 101),Z3211,Z1017⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1038,Z2022,Z3239⟩,⟨Z182,(R u121 (R u91 Z1274 91) 121),Z2254,Z3635⟩,⟨Z499,Z1517,Z2437,Z3954⟩,⟨(R Z721 u110 110),Z1808,Z2753,(R Z721 u110 110)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1081 21),(R u120 Z2057 120),Z3318⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1336 u122 122),Z2270,Z3694⟩,⟨(R u15 Z530 15),(R u91 Z1597 91),Z2551,Z4106⟩,⟨Z894,Z1853,Z2849,Z894⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1133 21),Z2126,Z3415⟩,⟨(R u65 Z447 65),(R u91 Z1422 91),Z2340,Z3817⟩,⟨Z592,Z1732,(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z4146 u62 62) u126 126)⟩,⟨Z927,(R u37 Z1906 37),(R u57 Z2925 57),Z927⟩⟩,⟨⟨Z158,(R u32 Z1196 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3519⟩,⟨Z476,(R u21 Z1462 21),Z2394,Z3910⟩,⟨(R u15 Z621 15),Z1765,(R u120 Z2679 120),(R u15 Z621 15)⟩,⟨(R u91 Z982 91),(R u37 Z1960 37),(R (R Z3102 u122 122) u123 123),(R u91 Z982 91)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1044 21),Z2042,Z3257⟩,⟨Z186,Z1293,Z2258,Z3645⟩,⟨Z503,(R (R Z1548 u96 96) u126 126),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R (R Z4032 u62 62) u126 126)⟩,⟨(R u15 Z743 15),(R Z1814 u97 97),(R u120 Z2795 120),(R u15 Z743 15)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1103 85),(R u57 Z2074 57),Z3323⟩,⟨Z401,(R Z1340 u122 122),(R u37 Z2281 37),Z3745⟩,⟨(R u91 Z546 91),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4121⟩,⟨Z899,Z1867,(R u120 Z2893 120),Z899⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1144 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3449⟩,⟨Z460,(R u91 Z1429 91),(R Z2353 u62 62),Z3824⟩,⟨Z603,Z1749,Z2636,Z4153⟩,⟨(R Z933 u81 81),(R u37 Z1910 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z933 u81 81)⟩⟩,⟨⟨Z162,(R u120 Z1215 120),Z2201,Z3525⟩,⟨Z480,(R u85 Z1482 85),(R u15 Z2400 15),Z3923⟩,⟨Z651,Z1774,Z2683,Z651⟩,⟨Z992,(R u37 Z1970 37),(R u57 Z3118 57),Z992⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1060 85),Z2048,(R Z3262 u123 123)⟩,⟨Z284,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2262,Z3663⟩,⟨Z507,Z1553,Z2486,Z4042⟩,⟨Z814,Z1822,Z2824,Z814⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1108 85),(R u121 Z2096 121),Z3351⟩,⟨Z406,(R u91 Z1375 91),(R u37 Z2290 37),Z3756⟩,⟨(R u91 Z558 91),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R Z2589 u122 122),Z4130⟩,⟨(R Z906 u17 17),(R u37 Z1873 37),(R u120 Z2906 120),(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1167 85),(R (R Z2166 u110 110) u122 122),Z3495⟩,⟨Z466,Z1440,Z2385,Z3868⟩,⟨Z609,Z1754,(R Z2644 u123 123),Z609⟩,⟨Z946,(R u37 Z1914 37),(R u121 Z2942 121),Z946⟩⟩,⟨⟨Z173,(R u120 Z1224 120),(R Z2219 u123 123),Z3560⟩,⟨Z488,(R u85 Z1493 85),Z2411,Z3933⟩,⟨Z678,(R Z1787 u33 33),Z2687,Z678⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1986 101),(R u121 Z3144 121),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1076,Z2052,(R u120 Z3298 120)⟩,⟨(R Z295 u69 69),Z1325,Z2266,Z3670⟩,⟨(R u15 Z517 15),(R u32 Z1562 32),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4049⟩,⟨(R (R Z824 u79 79) u96 96),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u120 Z2838 120),(R (R Z824 u79 79) u96 96)⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1112 85),(R u121 Z2109 121),Z3388⟩,⟨(R u65 Z434 65),(R (R u91 Z1390 91) u123 123),(R Z2325 u110 110),Z3810⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1726,Z2594,Z4134⟩,⟨Z922,(R u101 Z1891 101),(R u120 Z2910 120),Z922⟩⟩,⟨⟨Z151,Z1182,Z2170,Z3501⟩,⟨Z472,(R u21 Z1452 21),(R u15 Z2389 15),Z3896⟩,⟨Z615,Z1758,Z2675,Z615⟩,⟨(R u91 Z970 91),(R u101 Z1937 101),Z3052,(R u91 Z970 91)⟩⟩,⟨⟨Z177,(R u57 Z1245 57),Z2250,Z3602⟩,⟨Z495,(R u32 Z1503 32),Z2420,Z3949⟩,⟨(R (R Z692 u16 16) u142 142),Z1798,(R u120 Z2691 120),(R (R Z692 u16 16) u142 142)⟩,⟨Z1018,(R u101 Z1998 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
