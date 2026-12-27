import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2751910 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 97318390276241) (lf 141302345474209) (lf 1474612)) (node (lf 7379454317793297612932) (lf 55531042054213) (lf 1007667) (lf 7379454317793297612932)) (node (lf 83573018345606) (lf 14832771277) (lf 3277077) (lf 83573018345606)) (node (lf 1368103) (lf 52232641470535) (lf 3539285) (lf 1368103))) (node (node (lf 11074117765) (lf 1387141674136125460) (lf 128108474179749) (lf 126458870415456)) (node (lf 7748434236364146507923) (lf 47834058006599) (lf 2040055) (lf 7748434236364146507923)) (node (lf 720660063086346376) (lf 14966989007) (lf 3424553) (lf 720660063086346376)) (node (lf 1333091880732508168) (lf 14967087323) (lf 3391845) (lf 1333091880732508168))) (node (node (lf 13355786375) (lf 136901614280857) (lf 9076870068535266394278) (lf 13355786375)) (node (lf 83418980840616371454885892) (lf 127008023109831) (lf 136905708339384) (lf 83418980840616371454885892)) (node (lf 103914654638221) (lf 6510223377) (lf 3408183) (lf 103914654638221)) (node (lf 1532079) (lf 123709890928845) (lf 3482023) (lf 1532079))) (node (node (lf 79790579942186610048679940) (lf 4094074909) (lf 1639370194458083372) (lf 79790579942186610048679940)) (node (lf 7822122132367603810436) (lf 1044945627757707400) (lf 3162371) (lf 7822122132367603810436)) (node (lf 29140078370853) (lf 14295916691) (lf 3227975) (lf 29140078370853)) (node (lf 7449468967) (lf 123710025162959) (lf 83572547584016) (lf 7449468967)))) (node (node (node (lf 9798992004) (lf 3557187603) (lf 1153045214564843680) (lf 125357748158536)) (node (lf 113809185431687) (lf 11953868503918762827780) (lf 1666398938913718322) (lf 113809185431687)) (node (lf 1253401) (lf 15906480325) (lf 3473689) (lf 1253401)) (node (lf 6912548903) (lf 1540282755446259734) (lf 3490135) (lf 6912548903))) (node (node (lf 13221798021) (lf 101716973625493) (lf 1062975421309026468) (lf 1867876)) (node (lf 46732801122323) (lf 56629748359175) (lf 2023639) (lf 46732801122323)) (node (lf 828750302635262088) (lf 16040845519) (lf 3195179) (lf 828750302635262088)) (node (lf 101716168335497) (lf 9224371956933029675162) (lf 3359079) (lf 101716168335497))) (node (node (lf 13356032135) (lf 136351858458776) (lf 9076870067985174806694) (lf 13356032135)) (node (lf 117108525670547) (lf 963883583378350214) (lf 17249034479) (lf 117108525670547)) (node (lf 8117414157133615890572) (lf 123709085556881) (lf 3277117) (lf 8117414157133615890572)) (node (lf 3288702989) (lf 1008927827197264028) (lf 3506547) (lf 3288702989))) (node (node (lf 110510650499207) (lf 103915996946589) (lf 7449927759) (lf 110510650499207)) (node (lf 204823) (lf 181425459019852) (lf 3260675) (lf 204823)) (node (lf 55528088969221) (lf 1744981) (lf 3424585) (lf 55528088969221)) (node (lf 11745419407) (lf 14967038159) (lf 109961363914776) (lf 11745419407)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 15504023779) (lf 123159530176596)) (node (lf 7674638247921714299016) (lf 125908377247941) (lf 2023603) (lf 7674638247921714299016)) (node (lf 153933305790472) (lf 15906480269) (lf 3490077) (lf 153933305790472)) (node (lf 10847144907794660253702) (lf 999917328870719638) (lf 3375457) (lf 10847144907794660253702))) (node (node (lf 1543577607) (lf 846776247694688404) (lf 1612349146651181094) (lf 1543577607)) (node (lf 46730922074117) (lf 12027736546106405347334) (lf 3080313) (lf 46730922074117)) (node (lf 120407060603027) (lf 5436465225) (lf 3326251) (lf 120407060603027)) (node (lf 8560081976655523119240) (lf 53332555767837) (lf 3342701) (lf 8560081976655523119240))) (node (node (lf 40134925950983) (lf 12819341499) (lf 136904835915977) (lf 40134925950983)) (node (lf 117108525703317) (lf 1477224663142154308) (lf 1153058960071049438) (lf 117108525703317)) (node (lf 157236471185422) (lf 1728595) (lf 3408193) (lf 157236471185422)) (node (lf 12685025453) (lf 6510338139) (lf 3424633) (lf 12685025453))) (node (node (lf 84122371432581) (lf 21475328048) (lf 16040911023) (lf 84122371432581)) (node (lf 5838675991) (lf 5436448837) (lf 3416479) (lf 5838675991)) (node (lf 125905692598437) (lf 1531274456545656852) (lf 3195211) (lf 125905692598437)) (node (lf 3288719401) (lf 193520556818524) (lf 1245208) (lf 3288719401)))) (node (node (node (lf 4630814725) (lf 29140480991253) (lf 59930162274341) (lf 1736788)) (node (lf 1543675923) (lf 1026937276964864197) (lf 1859795) (lf 1543675923)) (node (lf 101715631349911) (lf 6375989319) (lf 3309863) (lf 101715631349911)) (node (lf 1384489) (lf 9076798001593970114710) (lf 3490145) (lf 1384489))) (node (node (lf 2617434119) (lf 170427658059798) (lf 128108608413863) (lf 2617434119)) (node (lf 46732801187861) (lf 113812943986823) (lf 141303956185273) (lf 46732801187861)) (node (lf 10478164998020038606868) (lf 6510223437) (lf 3473717) (lf 10478164998020038606868)) (node (lf 483375) (lf 12839352759550854397980) (lf 3375473) (lf 483375))) (node (node (lf 22541666230281) (lf 1548349) (lf 136904835899561) (lf 22541666230281)) (node (lf 99516339626117) (lf 128106595147973) (lf 1153056760510791870) (lf 99516339626117)) (node (lf 123705863905425) (lf 6107619411) (lf 3522881) (lf 123705863905425)) (node (lf 15906218149) (lf 6376087639) (lf 3539321) (lf 15906218149))) (node (node (lf 92919001391241) (lf 21475328048) (lf 7315529777) (lf 92919001391241)) (node (lf 712727) (lf 7315497029) (lf 3547567) (lf 712727)) (node (lf 125905692565637) (lf 120960574963860) (lf 3342667) (lf 125905692565637)) (node (lf 3288670225) (lf 123710025212113) (lf 117659019165736) (lf 3288670225))))) (node (node (node (node (lf 1106053) (lf 1466419) (lf 1153045214564942032) (lf 116561655005256)) (node (lf 86321394720901) (lf 46734143692805) (lf 811091) (lf 86321394720901)) (node (lf 117657945956498) (lf 15906513101) (lf 3375385) (lf 117657945956498)) (node (lf 3154452519) (lf 52232641372183) (lf 3359063) (lf 3154452519))) (node (node (lf 13221601413) (lf 1387137825643986964) (lf 1062977070778040516) (lf 136354475212896)) (node (lf 1220629) (lf 56630151028807) (lf 16712130791) (lf 1220629)) (node (lf 828750302635278484) (lf 16040730831) (lf 3457321) (lf 828750302635278484)) (node (lf 1333091880732491784) (lf 16846135515) (lf 3457381) (lf 1333091880732491784))) (node (node (lf 13355835527) (lf 136901614182553) (lf 8781695141208057757862) (lf 13355835527)) (node (lf 86321931657363) (lf 118211393151111) (lf 140754200363192) (lf 86321931657363)) (node (lf 121506840682637) (lf 123709085573321) (lf 3473719) (lf 121506840682637)) (node (lf 12483674284) (lf 123709890928797) (lf 3539313) (lf 12483674284))) (node (node (lf 79791760533807327459983364) (lf 4094009373) (lf 130307497500845) (lf 79791760533807327459983364)) (node (lf 1237015) (lf 1044949476249747592) (lf 3187075) (lf 1237015)) (node (lf 55528357437477) (lf 14698602707) (lf 3342663) (lf 55528357437477)) (node (lf 11879702695) (lf 15101321431) (lf 85771570872336) (lf 11879702695)))) (node (node (node (lf 1089541) (lf 483379) (lf 1153045214430625952) (lf 126457259802696)) (node (lf 113261375774854) (lf 117111747322053) (lf 2056439) (lf 113261375774854)) (node (lf 1261021641035644936) (lf 13758931085) (lf 3490073) (lf 1261021641035644936)) (node (lf 56627600613383) (lf 118211661586583) (lf 3539287) (lf 56627600613383))) (node (node (lf 7231862348606289805445) (lf 846777897163571364) (lf 1892455) (lf 1884262)) (node (lf 29139004497941) (lf 56630687948871) (lf 16577781975) (lf 29139004497941)) (node (lf 1269787) (lf 8781650092566125265038) (lf 3244331) (lf 1269787)) (node (lf 128104447385737) (lf 1810525) (lf 3457383) (lf 128104447385737))) (node (node (lf 1122313) (lf 1531963) (lf 136904835916005) (lf 1122313)) (node (lf 117110136283283) (lf 1035941177416278150) (lf 17249034463) (lf 117110136283283)) (node (lf 157231907782670) (lf 123709085524113) (lf 3326269) (lf 157231907782670)) (node (lf 4094009381) (lf 995415378645057692) (lf 3252619) (lf 4094009381))) (node (node (lf 92919001325703) (lf 103916332482716) (lf 7449927727) (lf 92919001325703)) (node (lf 5838675991) (lf 1695949) (lf 3293443) (lf 5838675991)) (node (lf 55528894275589) (lf 1531274456545771588) (lf 3457353) (lf 55528894275589)) (node (lf 16040452263) (lf 1843297) (lf 123155503644696) (lf 16040452263)))) (node (node (node (lf 4630618117) (lf 102266662445202) (lf 15436906723) (lf 125358553464916)) (node (lf 7674638256168252850312) (lf 117111747289221) (lf 2056419) (lf 7674638256168252850312)) (node (lf 153933305774088) (lf 8707854109071898083468) (lf 3490079) (lf 153933305774088)) (node (lf 127005338443943) (lf 1108007568553951382) (lf 3408225) (lf 127005338443943))) (node (node (lf 2617319431) (lf 846777897163456660) (lf 1612345298024710182) (lf 2617319431)) (node (lf 46732801155093) (lf 12027736550504854511622) (lf 3080313) (lf 46732801155093)) (node (lf 119859250954395) (lf 6510223439) (lf 3375413) (lf 119859250954395)) (node (lf 8560118005452542083208) (lf 53332555702301) (lf 3211631) (lf 8560118005452542083208))) (node (node (lf 22541666164741) (lf 12685107355) (lf 136904835915945) (lf 22541666164741)) (node (lf 99516071190661) (lf 1477220814650114056) (lf 1153058960071049406) (lf 99516071190661)) (node (lf 88521223381137) (lf 5839167571) (lf 3440961) (lf 88521223381137)) (node (lf 15906250925) (lf 53332690001999) (lf 3449251) (lf 15906250925))) (node (node (lf 110510650499205) (lf 2621500) (lf 131407076245678) (lf 110510650499205)) (node (lf 188435) (lf 6241787981) (lf 3449251) (lf 188435)) (node (lf 99517145063557) (lf 121510330785989) (lf 3244363) (lf 99517145063557)) (node (lf 401455) (lf 1585320401457348688) (lf 117658213859356) (lf 401455)))) (node (node (node (lf 10000343173) (lf 33538661720085) (lf 1603340847750594628) (lf 123159664394326)) (node (lf 1812111379) (lf 954875284611965060) (lf 1859763) (lf 1812111379)) (node (lf 101715094462601) (lf 7449731143) (lf 3326247) (lf 101715094462601)) (node (lf 10920688686960707141640) (lf 6376104027) (lf 3514795) (lf 10920688686960707141640))) (node (node (lf 4765048839) (lf 20804059158) (lf 127008828350631) (lf 4765048839)) (node (lf 46732801122309) (lf 127008023060679) (lf 140754200477928) (lf 46732801122309)) (node (lf 10478164998020038557708) (lf 6510223433) (lf 3506485) (lf 10478164998020038557708)) (node (lf 163831125229612) (lf 123709890978005) (lf 3408241) (lf 163831125229612))) (node (node (lf 40133852274697) (lf 4094124085) (lf 128108474212521) (lf 40133852274697)) (node (lf 117108525670533) (lf 128107132035271) (lf 1126035162746568894) (lf 117108525670533)) (node (lf 88521156264080) (lf 5839151123) (lf 3547567) (lf 88521156264080)) (node (lf 15906218125) (lf 6376054863) (lf 3219847) (lf 15906218125))) (node (node (lf 110511187435657) (lf 1613893) (lf 202317522370640) (lf 110511187435657)) (node (lf 5838659591) (lf 5167947789) (lf 3383707) (lf 5838659591)) (node (lf 125906229436549) (lf 117112082825364) (lf 3391829) (lf 125906229436549)) (node (lf 401449) (lf 123710025212065) (lf 123156577386536) (lf 401449))))) (node (node (node (node (lf 1204357) (lf 434227) (lf 1013431976714698912) (lf 117661166649416)) (node (lf 112710479126669) (lf 55531042086981) (lf 811059) (lf 112710479126669)) (node (lf 117657945956486) (lf 14027432077) (lf 3408153) (lf 117657945956486)) (node (lf 56628003282983) (lf 1540282755446358038) (lf 3408215) (lf 56628003282983))) (node (node (lf 11074183301) (lf 1387141674136010772) (lf 1062977070778040484) (lf 1835104)) (node (lf 29138736029715) (lf 56630687899719) (lf 16712130775) (lf 29138736029715)) (node (lf 828746454143238280) (lf 14966972615) (lf 3506473) (lf 828746454143238280)) (node (lf 101716168335525) (lf 14832853147) (lf 3506533) (lf 101716168335525))) (node (node (lf 11208417415) (lf 101716906541208) (lf 9076843046387410583718) (lf 11208417415)) (node (lf 99516071190675) (lf 127007486173319) (lf 2056411) (lf 99516071190675)) (node (lf 121508719763613) (lf 123709085573265) (lf 3506487) (lf 121508719763613)) (node (lf 3288703013) (lf 123709890863261) (lf 3359091) (lf 3288703013))) (node (node (lf 79791760605864921497911300) (lf 11658617006051033448476) (lf 15906472108) (lf 79791760605864921497911300)) (node (lf 1677910035) (lf 1044949476249731208) (lf 3227907) (lf 1677910035)) (node (lf 29139809902597) (lf 14430134419) (lf 3375433) (lf 29139809902597)) (node (lf 11879702671) (lf 15101321423) (lf 109960827043856) (lf 11879702671)))) (node (node (node (lf 1409359877) (lf 417811) (lf 1859683) (lf 1638472)) (node (lf 6493974569610265067656) (lf 125908377215173) (lf 2023651) (lf 6493974569610265067656)) (node (lf 153933305790484) (lf 15906611405) (lf 3522841) (lf 153933305790484)) (node (lf 6912598055) (lf 122609976533143) (lf 3277149) (lf 6912598055))) (node (node (lf 1105927) (lf 846777897163571348) (lf 61029808136231) (lf 2031736)) (node (lf 46731190542357) (lf 56630687883271) (lf 2039929) (lf 46731190542357)) (node (lf 1946378259) (lf 1712209) (lf 3260715) (lf 1946378259)) (node (lf 128105521225897) (lf 53332555817045) (lf 3539303) (lf 128105521225897))) (node (node (lf 22541666164743) (lf 4094124083) (lf 128108608659657) (lf 22541666164743)) (node (lf 86321931657349) (lf 1035945575865442438) (lf 17249001711) (lf 86321931657349)) (node (lf 157236471218198) (lf 1008921229322191048) (lf 3350935) (lf 157236471218198)) (node (lf 7315365933) (lf 1826911) (lf 3375481) (lf 7315365933))) (node (node (lf 110511187370119) (lf 12819316910) (lf 1648378493358686254) (lf 110511187370119)) (node (lf 1677910023) (lf 1794255) (lf 3326211) (lf 1677910023)) (node (lf 10773348927599370608644) (lf 1531274456545771540) (lf 3490121) (lf 10773348927599370608644)) (node (lf 16040583343) (lf 53332690051153) (lf 125354526933016) (lf 16040583343)))) (node (node (node (lf 2483200005) (lf 1482805) (lf 1876069) (lf 126458065109076)) (node (lf 7674638256168252833928) (lf 125907840311429) (lf 2056403) (lf 7674638256168252833928)) (node (lf 101715094462613) (lf 1695823) (lf 3522847) (lf 101715094462613)) (node (lf 95668787273862) (lf 1108003719927611542) (lf 3440993) (lf 95668787273862))) (node (node (lf 4764803079) (lf 20804157478) (lf 1612349146650951718) (lf 4764803079)) (node (lf 29139004465157) (lf 118211393167559) (lf 3080313) (lf 29139004465157)) (node (lf 1286173) (lf 53331750395977) (lf 3391797) (lf 1286173)) (node (lf 8560118009301034123400) (lf 51132995575837) (lf 3285391) (lf 8560118009301034123400))) (node (node (lf 40133852209157) (lf 12819325083) (lf 128108608430249) (lf 40133852209157)) (node (lf 117108257235077) (lf 1477224663142154248) (lf 1153058960070918334) (lf 117108257235077)) (node (lf 123705863938201) (lf 6107603027) (lf 3473729) (lf 123705863938201)) (node (lf 12684992677) (lf 6510338135) (lf 3473785) (lf 12684992677))) (node (node (lf 92919001325701) (lf 21475328048) (lf 7449976913) (lf 92919001325701)) (node (lf 5838659603) (lf 7315529805) (lf 3482023) (lf 5838659603)) (node (lf 125906229469349) (lf 121510330785941) (lf 3260747) (lf 125906229469349)) (node (lf 3288703017) (lf 193520556818512) (lf 1277980) (lf 3288703017)))) (node (node (node (lf 11074084997) (lf 11363464594523139899412) (lf 1603340847750594596) (lf 1753174)) (node (lf 10134659219) (lf 1026932878649892996) (lf 1728691) (lf 10134659219)) (node (lf 88520954912905) (lf 7449862223) (lf 3375401) (lf 88520954912905)) (node (lf 1333091880732508196) (lf 6241869907) (lf 3539297) (lf 1333091880732508196))) (node (node (lf 10134560903) (lf 101716973658265) (lf 131407143297191) (lf 10134560903)) (node (lf 83417800140907063963435012) (lf 118210990497927) (lf 1153058410315186360) (lf 83417800140907063963435012)) (node (lf 121508719730843) (lf 53331750363153) (lf 3522869) (lf 121508719730843)) (node (lf 1433773) (lf 123709890977949) (lf 3441009) (lf 1433773))) (node (node (lf 40134926016521) (lf 4094124061) (lf 136904835670185) (lf 40134926016521)) (node (lf 117110136348821) (lf 1044949476249747652) (lf 17249018081) (lf 117110136348821)) (node (lf 123156108116112) (lf 14430150867) (lf 3342661) (lf 123156108116112)) (node (lf 3288719399) (lf 123710025195735) (lf 3416479) (lf 3288719399))) (node (node (lf 110512261243017) (lf 46734412161093) (lf 202317522141232) (lf 110512261243017)) (node (lf 118207768879251) (lf 7315628109) (lf 3178761) (lf 118207768879251)) (node (lf 810742502202318980) (lf 120960574849172) (lf 3473749) (lf 810742502202318980)) (node (lf 401425) (lf 123710025113761) (lf 125355600674856) (lf 401425))))) (node (node (node (node (lf 1204359) (lf 3959857203) (lf 1153045214564941984) (lf 123158724870216)) (node (lf 1171471) (lf 55531042021381) (lf 679987) (lf 1171471)) (node (lf 117657878806662) (lf 14832738501) (lf 3424537) (lf 117657878806662)) (node (lf 2751782919) (lf 1540278906820018198) (lf 3473751) (lf 2751782919))) (node (node (lf 13221666949) (lf 101716973740181) (lf 1044961022799544484) (lf 126459138850916)) (node (lf 46730922074131) (lf 47833655336967) (lf 2023655) (lf 46730922074131)) (node (lf 828750302635278472) (lf 16040714439) (lf 3522857) (lf 828750302635278472)) (node (lf 101716705222823) (lf 14698569883) (lf 3539301) (lf 101716705222823))) (node (node (lf 13355901063) (lf 136351858458792) (lf 9076870068535266164902) (lf 13355901063)) (node (lf 117108257235091) (lf 127008023044231) (lf 2056379) (lf 117108257235091)) (node (lf 8117414157133615939732) (lf 123709085556937) (lf 3522871) (lf 8117414157133615939732)) (node (lf 4094042157) (lf 121510330736797) (lf 3391859) (lf 4094042157))) (node (node (lf 84122371432583) (lf 103916399665309) (lf 1957999) (lf 84122371432583)) (node (lf 47830433718291) (lf 745549) (lf 3252619) (lf 47830433718291)) (node (lf 55528894308389) (lf 14698569875) (lf 3408201) (lf 55528894308389)) (node (lf 12819226791) (lf 14967070935) (lf 1179664) (lf 12819226791)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 6913040483) (lf 117661971955796)) (node (lf 7674566190327676371080) (lf 117111478853765) (lf 2023635) (lf 7674566190327676371080)) (node (lf 1261021641035644936) (lf 14832738445) (lf 3440925) (lf 1261021641035644936)) (node (lf 6912532487) (lf 1108007568553951430) (lf 3318163) (lf 6912532487))) (node (node (lf 1006706695) (lf 828761849185206420) (lf 1612349146651181126) (lf 1006706695)) (node (lf 29138736029701) (lf 12027664488512367419398) (lf 3080313) (lf 29138736029701)) (node (lf 6107144219) (lf 53331750412361) (lf 3309867) (lf 6107144219)) (node (lf 6789194545579406164104) (lf 53332555767885) (lf 3309933) (lf 6789194545579406164104))) (node (node (lf 40133852209159) (lf 4094124059) (lf 128108608659625) (lf 40133852209159)) (node (lf 99516339658901) (lf 1646665) (lf 17248936159) (lf 99516339658901)) (node (lf 157236471218190) (lf 1008921229322190992) (lf 3375425) (lf 157236471218190)) (node (lf 11879686309) (lf 53332690034775) (lf 3408249) (lf 11879686309))) (node (node (lf 110512261111943) (lf 21475328048) (lf 16040911055) (lf 110512261111943)) (node (lf 47830433718279) (lf 14631420108) (lf 3350935) (lf 47830433718279)) (node (lf 99517413531813) (lf 1531270608053633044) (lf 3539273) (lf 99517413531813)) (node (lf 1450033) (lf 1585320401457348688) (lf 126454038577176) (lf 1450033)))) (node (node (node (lf 4630683653) (lf 33538661834773) (lf 55531981545509) (lf 136353669906516)) (node (lf 1204243) (lf 125908377182341) (lf 2056371) (lf 1204243)) (node (lf 88520954929289) (lf 5436465223) (lf 3227941) (lf 88520954929289)) (node (lf 126455515504774) (lf 1108007568553853078) (lf 3473761) (lf 126455515504774))) (node (node (lf 1543626759) (lf 20804157462) (lf 131407277777095) (lf 1543626759)) (node (lf 46731190509573) (lf 127007486189767) (lf 3080313) (lf 46731190509573)) (node (lf 51131384569877) (lf 5436448841) (lf 3424565) (lf 51131384569877)) (node (lf 8560118009301034107016) (lf 12839366271999406604316) (lf 3342703) (lf 8560118009301034107016))) (node (node (lf 40134925950981) (lf 16845856923) (lf 136904835899593) (lf 40134925950981)) (node (lf 117110136316053) (lf 1477224663142137864) (lf 1153058959534047422) (lf 117110136316053)) (node (lf 123705863938193) (lf 5704933395) (lf 3506497) (lf 123705863938193)) (node (lf 11611185293) (lf 6510338127) (lf 3506553) (lf 11611185293))) (node (node (lf 110511187370117) (lf 2621488) (lf 7449976881) (lf 110511187370117)) (node (lf 188423) (lf 6241755205) (lf 3514795) (lf 188423)) (node (lf 125905424130181) (lf 120960574963908) (lf 3293515) (lf 125905424130181)) (node (lf 401453) (lf 193520556802128) (lf 116559507521576) (lf 401453)))) (node (node (node (lf 13221568645) (lf 1387141674136125476) (lf 1603336999258325028) (lf 125359358771296)) (node (lf 12013723795) (lf 1630279) (lf 1126035161941164210) (lf 12013723795)) (node (lf 101715631349909) (lf 14027448519) (lf 3408169) (lf 101715631349909)) (node (lf 1333088032240467976) (lf 8255152219) (lf 3375461) (lf 1333088032240467976))) (node (node (lf 11208302727) (lf 136901614280873) (lf 9076870068535266394310) (lf 11208302727)) (node (lf 83418980732527781374738436) (lf 127007083520135) (lf 140754200477880) (lf 83418980732527781374738436)) (node (lf 121506840682645) (lf 5436416017) (lf 3359031) (lf 121506840682645)) (node (lf 1532077) (lf 121510733455517) (lf 3457393) (lf 1532077))) (node (node (lf 40134926082057) (lf 4094074925) (lf 7315693645) (lf 40134926082057)) (node (lf 117110136283269) (lf 936859236700815496) (lf 17249009888) (lf 117110136283269)) (node (lf 1351717) (lf 14698586323) (lf 3211591) (lf 1351717)) (node (lf 7449485359) (lf 15101321435) (lf 3383707) (lf 7449485359))) (node (node (lf 7379454313395251101828) (lf 55530505183301) (lf 202317387923504) (lf 7379454313395251101828)) (node (lf 118207768879239) (lf 14027432133) (lf 3178773) (lf 118207768879239)) (node (lf 1026915284316102788) (lf 1761367) (lf 3490133) (lf 1026915284316102788)) (node (lf 97318524493969) (lf 123709890896033) (lf 1376296) (lf 97318524493969))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141c317c5d30b29 0x3640b982328c63 0x18d61a983848c67 0x18de03680770011) (w 0xe2231cc5dd0b41 0x44428184fb0b06 0xfa41c7463b87aa 0x177c2c1463d8952)) (q (w 0x14fa320c5650c7f 0x191628186438bbe 0x191e102810d046e 0x3c408646498166) (w 0x123c24a84d08c97 0x193e31f85028c9b 0xe12240c481046d 0x3240044651890e))) (q (q (w 0xddc1bc80270ca7 0x195e10282368cab 0x12a41c9465981f2 0xd4c07c83868cb7) (w 0xe4424783968cbb 0xe5e1f082b50723 0x197e06f828f06f5 0x121c13080ab0441)) (q (w 0x198e11f84c08cc3 0xde2332c40f085d 0x1174261466781ae 0x14dc2e9850e8cd3) (w 0x154210ec21d0276 0x177c2c8450f8bba 0x13ec2e284888cd7 0x14de2e985368b8b)))) (q (q (q (w 0x19b62d585c10b0d 0x15ea337c6430a65 0x19ce2c986718bba 0x160a33ac45b0845) (w 0x166c2cc466b8cd6 0xfd433cc5570cef 0x143c29a427584ea 0xe5233dc26f0a1f)) (q (w 0x17742c9467d8576 0xdc433983ee8cff 0x1a06145837687df 0x19a2341c2bd0721) (w 0xf8c3414685847e 0x1a1e321854e8d07 0x9bc2a985370449 0x1a26145837c8a6f))) (q (q (w 0x88a345c53f0469 0x177c2dc468d840a 0x1a1c13b45b98b52 0x144627b85108d1f) (w 0x166425984f70bad 0x14bc2c785768b33 0x12fa348c1bb05d2 0x8441164693894a)) (q (w 0x32c00446958196 0x1a6622e84c08d2f 0x14c234dc2bd0011 0x1302298c1bb09de) (w 0x17742e7469d894a 0x1a34259869f8a6a 0x1a8e1ae83788d43 0xbba352c485083d))))) (q (q (q (q (w 0xb8a353c3bf078e 0x14d2354c2e105fe 0x166c29d46ab8bba 0xdbc111857f0d5b) (w 0x168c2e0857c8aff 0xfda357c41f06de 0x3241be46738ce6 0xdc2358c28b078e)) (q (w 0x174c2e846b38ce6 0x1ad625885d18aa6 0x19c42e746b784ee 0x16a62ef85a88d73) (w 0x6ea35dc48706dd 0x128425f452f8a5e 0x1afe18382ee8d7b 0x4c41d446c18742))) (q (q (w 0x1a9c32a413186ce 0x195627d868a86cf 0x9ca345c0df0d2d 0x1b0e29a84f10aa2) (w 0x1b1e10286c58442 0x8c2364c0ab04c2 0xc0413582e5003a 0xbbc004828b06fa)) (q (w 0x1b2e24e835f06c2 0xbbc10883a3093d 0xde4147828b0012 0x1b2e34586cb06f6) (w 0xf1c14580db06f9 0xd7c1b082ef0012 0xf1c34446cd86ce 0x1b3e1af82ef0d13)))) (q (q (q (w 0xdf2368c0d106ce 0x18dc14582e50602 0x1b4e1af836105de 0xbbc1d083a309b5) (w 0x1b4c1bd83790516 0x1b5606380088da7 0x1b4e36986d781aa 0x482287c50f0441)) (q (w 0x7ec13c46d980f6 0xdec36083788db7 0xd741c986d70d83 0x1b7e24a84da8dbb) (w 0x1b8629a85dd0a3d 0x154a371c1fd04f1 0x1192372c5210ba6 0xadc36946e78612))) (q (q (w 0x1b4e21e84390092 0x1b3a374c28d084d 0x704365836701ba 0x130411f8195037a) (w 0x13ec2a786da8d97 0xb241ae83668d9f 0x91426046eb8092 0x1bbe2e985688ddb)) (q (w 0xfd416a86f18b2a 0x178602e85e08de7 0x14ac37ac5cb09c9 0x76423246f78002) (w 0x148237cc423084e 0x16541fa46fb8ba6 0x1bf6168856909e6 0xba400086f50ae5)))))) (q (q (q (q (q (w 0x1bfe14b86f88deb 0x1592380c205043d 0x154c13b46558caa 0x81411a470389e6) (w 0x1c1e0b3841e8e0b 0x282276c4ef09d9 0x74c37344ef8422 0x5d421281b7084e)) (q (w 0x131424f41b7847e 0x1423281bf0426 0xbbc37c83630536 0x120c20d46e7836e) (w 0x13c42bd85a106d6 0x1c262cd85888b43 0x16441f8470b8a8a 0x1c3e0b3819c8e1b))) (q (q (w 0x1c362c184fb0e19 0x1c461d880b906d9 0x10e4389c4a30975 0x19fe33f85348e2b) (w 0x8ea38bc67904e5 0x19fc11047198a8a 0x13ec29f87048cff 0x1c6e19d83f689f7)) (q (w 0xe2227dc4fb0a9d 0x7ec13b471d8e16 0x78c0d381948e3f 0x1c860fd81a0834f) (w 0xb542b684f70a4a 0x1c9602f87238676 0xe24393c70b0471 0x18ea394c0f1040a)))) (q (q (q (w 0x166c2b6463b81d6 0xb54395c5250adb 0x13e4286472d8342 0x1cbe140836a8a1b) (w 0x139627384e50001 0x432273c05f05a5 0x18bc290473181c6 0x13e4293462f87ee)) (q (w 0x151e27c85468a4f 0x8b431982110011 0x1cd619d82d48e67 0x13e429e473780be) (w 0x1bde37b81ba8a7b 0x66a39cc6f107ed 0x7ec02c83410c5e 0xb420cdc7250bca))) (q (q (w 0xcec359462f8676 0x14ae29581ba8e77 0x70a2b9c57305d1 0x1ccc133c26904ce) (w 0x10e4251866284d3 0x16fe2e085be8cc7 0xfdc23f85978b2e 0x68438185208e67)) (q (w 0xfdc37882d08a43 0xb42378c33b0502 0x1bc430647038502 0x9b239ec29f0c52) (w 0x81432a473f837e 0x79c0ca823f0c02 0x8fc2ff46558302 0x2cc02f87418c02))))) (q (q (q (q (w 0x136a3a1c10d0222 0x38c32d84950caa 0x15ac27a85090e86 0x2cc13486008cab) (w 0x64c074810d0146 0x128c2fa86550bfe 0x13d4284843d0092 0x16541fa83cd0ad6)) (q (w 0xcec381856909e6 0x183414f81810e4a 0xaec39e83b10c52 0x109c18486e684d3) (w 0x13040d281a9084a 0xa7c30687250bfe 0x10ec21c81810946 0xda413482c10576))) (q (q (w 0x14d42ee8504834b 0x13ce31c856684d3 0x17c227ac1fb0e1d 0x18e428f41a5834a) (w 0x11fc27c85c28a6b 0x7404044f98ab2 0x7560ea822c8103 0x15aa2b4c0e90c91)) (q (w 0x1956284856b8b82 0x20c0a446e78226 0x17c37387348e07 0x1c3e074823a8dcf) (w 0x191611d86450221 0xdaa39ec6710a09 0x13840004743875e 0x154413c44e189c6)))) (q (q (q (w 0x13c62bd84f109c7 0x15ee2fa83b106d9 0xe1c2c484f70e31 0xd4c0c0829f01e2) (w 0x6960d2861d0be2 0xe1a27bc5c10a45 0xd4c078864b0c9e 0x1c661d883f08b13)) (q (w 0x442393c727070d 0x174c283474581da 0x8e22e9c5530a0f 0x13c43884747890e) (w 0x1c9430244f184c2 0xcec37e46058bf2 0xcec33f83f48dfb 0x1c960558261040a))) (q (q (w 0x12425182b70d95 0xe1a365c43b0872 0x198c2ff47478e8e 0x1d2e14b84268e93) (w 0x1d1a3a6c49709b5 0x1b3c29fc53f0b06 0x60414f860501e2 0x9643a486630be2)) (q (w 0xd9c13546058d96 0x12430282c106ba 0x4021b3c1c1037a 0xe8c24f86058422) (w 0xdec1c9830705de 0xb041ae86c106f2 0x124345843b0946 0x10ee01480088747))))))) (q (q (q (q (q (q (w 0xdf424e83610462 0xd9c024868b06f2 0x24c0a180908d83 0x8c40af80810336) (w 0x1b041d583c90e9a 0x10f40c084a3053e 0xfac331868b0be2 0x78c0f381e90e92)) (q (w 0xc7c17682eb06ce 0x1b2c1d182c9064a 0x174c08840818092 0x198c04081948287) (w 0x2060d286190092 0xb220cdc1a50c31 0x1baa0d2c0490d9a 0x196a0d2c1a50576))) (q (q (w 0x1ab411041e3879a 0x38c1b3c10d0a16 0x2ac39283cd0726 0x18340d285f504c2) (w 0x128c15d82c106ba 0x66e2f882050336 0x66c30e83d50e51 0x66e2f88181053e)) (q (w 0x6961c4866b07e9 0x1cc21d1c6550221 0x66c30045d38a0a 0x90430040818102) (w 0x10e425184c10337 0x2141a646558102 0x198e0a9808d0126 0x9dc33cc67907ed)))) (q (q (q (w 0x1b0619d81a48d5b 0xd32365c05d0e45 0x1b36049808d060a 0x148c2e085430e09) (w 0x7e42f346cf89ea 0x7f427d82768dd7 0x179a27dc1530bce 0x1c8c025805d0cc6)) (q (w 0x69c0ca85ff03d2 0xb0430684c10486 0x12414f81810576 0x128c21c808107d6) (w 0xd4c07c87268cc7 0x60415b86d10c32 0x179a368c049053e 0x1b2c18f804b0126))) (q (q (w 0x1b4430682c90e46 0x69c0ca85ff03d2 0xa7c0c084c10486 0x10e404082050092) (w 0x198c30e86550946 0x20432a818109f6 0xec4339871089f7 0x79c36f466386a6)) (q (w 0x90c08f819506f2 0xf2433186190982 0xcec17582ed064a 0xfac024860d0592) (w 0x13c208fc61d0bea 0x7ec369861906a6 0x90c0ca85ff03ce 0x12430e811f0982))))) (q (q (q (q (w 0x195427d85f5087a 0x47e25184390102 0x186413c80b90a1d 0x4642ff86dd03f6) (w 0x47c16084c10486 0x17d413082050092 0x10e4040865509f6 0x1b342f3411f8946)) (q (w 0x7a439186cb0096 0x90c0d381950bfe 0xaec160860d0982 0xfac024829f0302) (w 0x47c25184390102 0x177c07c853e823f 0x17fc0fd82790a9e 0x69e30e829f0302))) (q (q (w 0x47c0d382430981 0x128c27d85f504c2 0x20632a80810872 0xe2208fc6c3043d) (w 0xd741c941a78e1a 0x10f623c82788873 0x4a2046c1e90119 0x7e413c41e980fa)) (q (w 0x13c638b83f488f3 0x8ea27dc2410981 0x1892287c2770d0e 0x14fe38a84dd0102) (w 0x148c2e085090221 0xdea32ac1a10a47 0x177c2cf466386ba 0x19ce02f81a08bbf)))) (q (q (q (w 0x128c22584110889 0x1b2e1f0838e8d87 0x1b361b183dd071d 0x179602f80590bc9) (w 0x1302368c4570981 0x7411746d388a2 0x16aa36ec0d30252 0x17042d145ab8b82)) (q (w 0x128c22584c08b47 0x1b7e31f85cc8b83 0x1c361a984af070a 0x6e00d801d0465) (w 0x1ae625786b906d9 0x1c460f380450329 0xe1c20f85df0b05 0x160e20782a50502))) (q (q (w 0xdea2efc0410889 0x126c115471581ae 0x1c5e24d822e8457 0x2391c35d0e29) (w 0xf8c1c844ed89da 0x74e0e984288e4b 0x9aa394c05d05ad 0x103c21847478382)) (q (w 0x7560ea822e8e93 0x41a3a6c3e30cb5 0x1562083c0050006 0xa340bf45598ab6) (w 0x1d46117837b0e9f 0x40e08280070205 0x1452082c01f06f5 0x156413b45158ab6)))))) (q (q (q (q (q (w 0x135c24584d88ab7 0x1834140862889af 0x1d4e25284ba89b3 0x8ea369c4a30da5) (w 0x13ac000475581f2 0x6274800089d7 0x6ea274c5290375 0x15c417441bb8a5a)) (q (w 0x14b62ba82e88a53 0xba22b8c57705d1 0x171c24442e98af2 0x12262e484888aeb) (w 0x142a2bac5dd0ae9 0x166c289450b8b36 0x13a62ed84e88a27 0x145a294c5db0a51))) (q (q (w 0x172c2b045178b96 0x62da80008ac3 0x14b20ddc5b50375 0x163c275452d8b6a) (w 0x15c62c7857089d7 0x152a28dc54d0a35 0x11640db454b8a9a 0x153635a8278836f)) (q (w 0x9be32c868704dd 0x15de0b386a5043d 0x1bda2bcc2610be9 0x5fa103c209040e) (w 0x163e11781d5003a 0x15de35586390aed 0x8822cdc0f9046d 0x16d610284b10d3e)))) (q (q (q (w 0x5d42e3c211045d 0x172e2e882728b93 0xa9c27245d18966 0x176e1c2838906b6) (w 0x222eec1fd0d6d 0x1a7e333868786c2 0x672137c26104dd 0xd5437a46a58dca)) (q (w 0xec438d46e586ae 0x1d6619d82d68eaf 0x1d6e1d880ad0d65 0x1d76089873d06e1) (w 0x1cca39cc73905ad 0x107a3afc45f0672 0x28c241823302be 0x19c431c837106d6))) (q (q (w 0x1d8e02686e48ec3 0x1aac33886bb0441 0x6140c586f68ecb 0x17642ac871e8ecf) (w 0xce41744769896e 0x6243a4476b8666 0x1dbe1e883f08edb 0x44c1b680530ec5)) (q (w 0x11823b1c3b1015a 0x13b22d7c5710b5e 0x44405880a701da 0x29c08647718226) (w 0x134276477381ca 0x1dd63b9877100a6 0x3943bbc20d046d 0x1dbe1d6876e8ef3))))) (q (q (q (q (w 0x8da3bdc3e705dd 0x19c4321836d090e 0x3a408685050a06 0x9940dd85488efb) (w 0x15261d7875e8377 0xde2000c0010a01 0xae416f450181ba 0x1dfe15a863c8ebf)) (q (w 0xfda3c0c0df06f1 0x15241d887630666 0x68c20c847e8ec7 0x17c14082d68833) (w 0x1e1619c83f68f07 0x8da3a2c04d0e89 0xc741fa478781d2 0xc763b582e908fa))) (q (q (w 0x18b2280c35d0a01 0xaec1c747898ed2 0x77411d478b8956 0x600080c08f1b) (w 0x3060ef81dd0e91 0x77e02980b10225 0x106a3c7c50d0bb1 0xbf420d4791881e)) (q (w 0x1e563c784b68f27 0x68a3cbc25904e5 0x19f23ccc16900a6 0x142c086479b86ba) (w 0xbc417a85a08f3b 0xdec18383c885e3 0x1e7e318811085eb 0x1e860f881f50a5d)))) (q (q (q (w 0x84406581d50ea1 0x143408847518cbe 0x14242b582d68f47 0x1db418d84328f4b) (w 0x1e2a3d3c189081e 0xc1c14e478b86ba 0x32c3d4c37906f6 0x77c27247ab800a)) (q (w 0xb4a0efc7450ee6 0x1afc1bd474584f6 0x151c2d646bf86f2 0x14d629a841e8f5b) (w 0x18323d7c56b09cd 0x3a40a147b180be 0x1ec63d881fb04ee 0x1df23d9c31f0699))) (q (q (w 0x125c117477d815a 0x1ede09f80e08f6b 0xe623bec3b10ef9 0xad41774399853e) (w 0xa2c1df82ee856b 0x17d406e837b0d46 0x1ee61ae877f06ba 0x19dc3ba876f0639)) (q (w 0x15542ab85070b7e 0x7ec13b85490aa6 0x1ee418ec6290c32 0x190c11b45498f62) (w 0x133c22347758a9e 0x18ac3dcc2bb0f16 0x190c11d81810312 0x12940fd82770a9e)))))))) (q (q (q (q (q (q (q (w 0x18623ddc4b901d2 0x141c2a886710ec6 0x9dc2ab86770aa6 0x15243dd862903f6) (w 0x197a2a4c7890f62 0x624287476386ba 0x10fc0f581948f77 0x7c16e41eb888a)) (q (w 0x1eec31547bd85c6 0xe5407181fb0f7f 0xd7425284c108a2 0xb6434b837a8f83) (w 0x13043e082d9857a 0x1a5e3b1835d094a 0x1a5a3e0c0cb06f5 0xc743d887890a92))) (q (q (w 0x7ec07487be863b 0xd7416c454988a2 0x7b423942d98ec6 0x1efe01e82de8d2f) (w 0x12ec3d885490f11 0xc763c4831d094a 0x5222a4c3650011 0xc7430e4085810a)) (q (w 0x1e262b182b2863b 0xcbc168831907e9 0xd7416c838e8f63 0x306060827685b3) (w 0x5423e1c29f071d 0x63411a415181d2 0x1f1e1eb83f48f8b 0x11023e4c3e7071d)))) (q (q (q (w 0x14fe250843f0a7e 0x1f2e21b83270595 0xfd23e6c6770bad 0x33c11647cf867a) (w 0x1f4e1a184088fa3 0x1af2049c0870125 0xd4c35c46bd89ba 0x1dc06981288d73)) (q (w 0x1f5e3e584d08fab 0x177a3ecc28105a5 0x19ac1c245df807e 0x1ecc048466b87e2) (w 0x12bc3e683f48f67 0x1c409447cd8676 0x1f761a0847e8fb7 0x1f7e0fe83410e65))) (q (q (w 0xe541c983250595 0xfda3f0c4a506ca 0x1c622cbc47d0b2e 0x10840bf45998b32) (w 0xf409447e38052 0xa3c3a747e58246 0x1f9e0ea817e8e9f 0x16e421a47e9845e)) (q (w 0x30c0668008886b 0x10fc04084408187 0x16e61ea83f48103 0x1fae22584110845) (w 0x2023f6c35d0729 0x1fbe251844b0822 0x1fc6251844b0979 0xdda336c66d0865))))) (q (q (q (q (w 0x7543f147f386ba 0x1fd614683768fc7 0xe1a3fbc40f0839 0x1b7c25947f981e2) (w 0x190c2e646df8ff2 0x8dc3fec4b30ff7 0x81411047ff840a 0x1e763ce853a9003)) (q (w 0x200e1bb802706f1 0xb2a3d7c7af0a11 0x10ea402c45d08a6 0x201e119822d0422) (w 0x162a2c4c0a30b11 0x7e4137455b8ab6 0x36c147837c9013 0x11bc15b843e9017))) (q (q (w 0x5d4119480d894e 0x7e435b480f847a 0x4de09b82729023 0xe52409c0b90441) (w 0x7640be48158956 0x206603e8124902f 0xdea33ec4ab0cf9 0xaec170481b851a)) (q (w 0x1a661218698903b 0x207e1c983250729 0x1e1a410c4a50725 0x11443894823840a) (w 0xde4183837a904b 0xbd617a8378904f 0x20a629c85a3083d 0x2082415c2c10c79)))) (q (q (q (w 0x164c38d482d87d2 0x1dd4139482f8ce2 0x20c60fc82768eeb 0x1aa2419c1890e09) (w 0x135241ac2bb08a2 0x122212ac25704aa 0x112c38942578e12 0x20de1e0837c8913)) (q (w 0x20e626e84a10975 0x20ee1c780470725 0x20ea161c2c30721 0x151241ec4a506ba) (w 0x1e1c0a6883f8a26 0xd8c177484181d2 0x1aa41ca83910642 0xfc02284a505c6))) (q (q (w 0x210e0228394807f 0x1fe2422c155080d 0x17c320c2d30c82 0x134434b84d4908f) (w 0xde2424c4a10d2f 0x127a1d3c3a7074a 0x125441d484b8406 0xa341be484d8916)) (q (w 0xde2428c0d7109f 0x3fc161485386c2 0x15360fd854c8587 0xea242ac3611035) (w 0x1af21d4c3df098a 0x3c432b48578482 0x216e1b1883a90b3 0x11f242ec4530981)))))) (q (q (q (q (q (w 0xd9433e485f83f6 0x7ac01f844490c3 0xfe22882bb094a 0xfa431c23f0d39) (w 0x117443148658822 0x163e03e858e90c7 0x172e25982590b95 0xfc2433c28d05b9)) (q (w 0x35c351486987aa 0x21b61b1839290d7 0x126421388170845 0x21560638854902f) (w 0x8ba437c0d7045d 0x49a438c175018a 0x163c092487380fa 0x75e0eb817c8b1f))) (q (q (w 0x1522039c07305bd 0x12ac1c88393058e 0x129e253843e8a93 0x13ba3cdc4ab0f35) (w 0xbba43ac3610196 0xd0e1a18877868e 0x3c443cc651046d 0x88243dc63f0c86)) (q (w 0xd8c3e44207840e 0xf0434047c98952 0x151438486348d03 0x21fe32c80f910fb) (w 0x160a3cac7950219 0xa9431d458386a6 0xa0420f488180be 0x12cc3c781129107)))) (q (q (q (w 0x1274117478f8096 0x221e1ae881a910b 0x12f2184c3090535 0x12fa25ec4a109ba) (w 0xd843a848898482 0x222e19382c88ea3 0x1e12446c3030845 0x1f40904785875e)) (q (w 0x2246190840a911f 0x2182449c2f30771 0x1ff4382486181fa 0x20861ae88208ffb) (w 0x20b2040c4a30101 0x8f4438482d86ba 0x1f8600387e090e3 0x111a3dcc4ab0f71))) (q (q (w 0x21c2221c443091a 0xd843d544478422 0xbc617982f08f57 0x1ede00180070f6d) (w 0x21c61d683af05d1 0x17a2383c40f0e0d 0x1c122f0c5e50bc2 0x10722f2c1890a8e)) (q (w 0x1db42f285a708ee 0x11de2078189033a 0x67a2f2c16b0445 0x21ba0c5c18b009a) (w 0x123c24887150fc6 0x12fe12080d7097e 0x88a327c64f0ff1 0x93411a47e39052))))) (q (q (q (q (w 0xa4210829c9053 0x103c152842e8843 0x2256078810e885f 0xe1a3e8c23d0fa1) (w 0x117c20d4897854a 0x226e241827f1133 0x2f2236c1e108d9 0x5b205ec4e109fe)) (q (w 0x34c3ed416d838a 0x3f40628122838b 0x35c3f3886e8fb7 0x21be23884428fcf) (w 0x132626684c9093d 0x2f2266c891080d 0x224607880f501f6 0x7760ee81e108f9))) (q (q (w 0x78606585c90f55 0x172601e80410721 0x227625582bb0d99 0xe12039c28f00e5) (w 0x44244fc0eb07b2 0x116431348a181d6 0x14640c8462788a6 0x14b42c6451989d6)) (q (w 0x53a449c8931147 0x179a01bc14d006e 0x13f20a6c60d067a 0x19603288a589c2) (w 0x88a453c33b08f9 0x172409048a982ce 0x26405e48ab81fe 0xf4c1e785728133)))) (q (q (q (w 0xc341818404915b 0x204e1308812880b 0xdf2457c27d0de9 0x1122458c28f01aa) (w 0x127438a48b38302 0x35c3f2822d100e 0x15cc2b082b0916b 0x22de0c4870e8563)) (q (w 0x68245cc4a50da1 0x1b840d148bb8312 0x3f406381248dc3 0x54c0618120818f) (w 0x72c0e6841c8187 0x96c12f85308397 0xabc2768562839b 0x2294031431b8636))) (q (q (w 0x22f602f81a280c7 0x9e2421c0491085 0x35c116421b8436 0x22fe25084c0845b) (w 0x106c279c4f305a1 0x230e0af81a29183 0xdba10fc167043d 0x82c11a48c58502)) (q (w 0x2cc1408764918f 0x58c0fa81a28ecb 0x5a4143841e9193 0x171610685c49197) (w 0x2336295818709c9 0x3be07380ef09d9 0x14ba13fc27f1181 0xebc1fb48c183e6))))))) (q (q (q (q (q (q (w 0x234601d84ec919f 0x21e2469c4df09a1 0x139243cc3d501f2 0x61c27548d581f6) (w 0x23660fe827691af 0x1e5246dc0bb09c9 0x1e4c1b5479581d6 0x16341db4793850a)) (q (w 0x5b40cf43b78a5a 0x13d20b6c1891176 0x984112419f8ece 0xa8437a452d82ce) (w 0x97c112458d8506 0xa9c2c6476782c2 0xbe423f42a784fa 0x10a401081d685f3))) (q (q (w 0x1dac17c82e88043 0xbe607a877683af 0xe1a23fc45505b9 0x3bc08884ed006a) (w 0xe1a077c353014e 0x3e43aa82f911a2 0xf661ed83d905d2 0x173431f85d90a8e)) (q (w 0x173c338836b002e 0x163635c8353095e 0x109c24d87970461 0x18a4306817508b6) (w 0x17fc2c6828504fa 0x1564338836b04f6 0x1ae42ec85cf0146 0x126e3b48353095e)))) (q (q (q (w 0x163612d825f0a5d 0x17642a386590c01 0x107a24dc49b095e 0x1e409446b9881e) (w 0x178e2ee85e28eef 0x11b236fc3530dbd 0x3bc23d85b7085a 0x16fc1b780b10eaa)) (q (w 0x151c28686710c7e 0x175417e82f305ee 0xedc2ec85cf0b9a 0x17c436f8319096a) (w 0x3be24d839b06a6 0x3bc2f880ad0f29 0xf5431240ef87aa 0x10b63b485fe8633))) (q (q (w 0x63434882630ba1 0x2dc1b782a70562 0xf641c3803b0416 0x18fc3aa859b05f2) (w 0x173c2e685470ce2 0x2de1da84b50bb2 0xd4c0aa81590bc6 0x3e41ed849b0736)) (q (w 0x7a416b860c831b 0xec05e80a3001a 0x1d5417c836f070e 0x151c338863f0ada) (w 0x17642e785cd0bae 0xedc17982f7096a 0x8f407c810906a6 0x3e4216818d016e))))) (q (q (q (q (w 0xd4c07783db0632 0x18041ea849b0736 0x17642a38658816f 0x2de05b80ef8962) (w 0x2de05b80f90e19 0x22ba0c6c46d0e09 0x2c427642a78506 0x103c3c942b1814e)) (q (w 0x107a17cc6390ce2 0x192a18cc62909b2 0xe1e1a9836f0e7a 0x1cba1dac66d0ff1) (w 0x2dc31643d9905e 0x14fa236c6bd07b7 0x22238c45308e2 0x224223dc07500d6))) (q (q (w 0xdbc20f8897002a 0x159433886390c7e 0x103c15282d10ace 0x11c4133401586a6) (w 0x1f4224dc2330e2e 0x159613381c3041e 0x21bc18c829f09e5 0x15942388193081a)) (q (w 0x114c24d815f02de 0x33c19d80150c56 0x105426c860d026a 0xec41ec416f8c4a) (w 0x1834312816f0bea 0x5be1ed835308da 0x64e06782670465 0x116427d848d036d)))) (q (q (q (w 0x5bc314844708f6 0x128434c416f87b6 0x106a0b7c3db02de 0x6de21782d108ea) (w 0x6da133c5590b85 0x161c31c856b0b56 0x103c15288970b0a 0xa042f8862b01e2)) (q (w 0x12f20dbc60d06a6 0x6de0db831988a6 0x15642c487970465 0x189c44b82a50b16) (w 0x18242f684bd01e2 0x5bc1ed8353036e 0xcec3ad8014836f 0xa0431285f10c56))) (q (q (w 0x114c314860d002b 0x5bc1ed81b70982 0x18aa0dbc3db0942 0x17c407885830632) (w 0x6dc0af816f07b6 0x160a18cc6290c1a 0x57c2f8862b01e2 0x114c00a43d98946)) (q (w 0x6dc1ed83d90982 0x18a4306816f0632 0x5be0568386802b 0xc220dbc4a310b9) (w 0x9e2138425004e 0x13042468491045e 0xda400a845902ea 0xaac0d2401587b6)))))) (q (q (q (q (q (w 0x22fa0d2c3d30666 0xf6c00a830988ba 0xef41e282ee802b 0x99e13382768633) (w 0xf6a00ac0150c01 0x44200ac015047e 0x5430043878f4a 0xf66027810e802b)) (q (w 0xb84172831f0599 0x10be26e83da8837 0x21fa236c6510441 0x54217862507aa) (w 0x11c622c84c0885f 0x81432e870b0b35 0x1834229862b054a 0x17c412186690986))) (q (q (w 0x10be1ed842f002a 0x5421780f10c91 0xab415586f4802b 0xf5443e859a885f) (w 0x12f634782368937 0x9c224dc0f90935 0x7fc0e144f389f2 0x9843ba42018402)) (q (w 0x15960fe87dc89f3 0xeda0a4c2590291 0xcf43944567866e 0x161e02e87348b07) (w 0x7aa2c4c643118d 0x121435745b79116 0x182622b84ba8bc7 0x11da313c0450889)))) (q (q (q (w 0x59c2a184f70b56 0x20ca32ec83308ef 0xc0be466d8cde 0x138e2bb84e28cdf) (w 0x7aa34cc1830d9d 0x55420546cf853e 0x1c2e10288128dbf 0x140a386c1f30b19)) (q (w 0x1cac3ac471790f6 0x1c0e06687028e57 0x22523adc359113d 0xe6c1db479380be) (w 0xede3d684328737 0x3c41da84850e4d 0x13d446b858c876b 0x1cac0d146998d32))) (q (q (w 0xd0433c88d88e57 0x3e42ad86508f2b 0x14fa24dc49b07aa 0x156e208844b08de) (w 0x195a328c6a504ed 0x1e7411146a581c6 0x1d12073c20901ce 0x18c40864209853e)) (q (w 0x96012837c8c63 0x21a23a2c2970e96 0x1c3413b47978cee 0x1134374470d84e6) (w 0x230413b479d8822 0x14ba3d2c25d04c6 0x15ca297c25d04c6 0xe142ed83591136))))) (q (q (q (q (w 0x86e10d81a28bb7 0x86a3d6c29105dd 0x142428584f70aae 0x1a1a3e8c1fb0222) (w 0xb941bc82bf051e 0x22343c45105c6 0x7c24c83610bbe 0x1144343837906fa)) (q (w 0x17c3e8401f8946 0x1564293821a8d0f 0x1cdc1c183f48437 0x1a1c10d856f0b3a) (w 0xe0e02f833b03f6 0x2fa1c2c3590709 0x9d205fc4e109fe 0x13e227fc33b03f6))) (q (q (w 0xc8c17744f9840a 0x90c0db468785fe 0x19ee33d821e8e6f 0x200225fc4bf0985) (w 0xd9a134c10d04d2 0x81407883678156 0x1aac31f846c8fa3 0x11b608685050a06)) (q (w 0x81407c871d0b35 0x190c31f88788e3b 0x127e1af849e8fbb 0x26e106809b1081) (w 0x11b239fc1bd0e7d 0xe8c16a446d8156 0x81413083668ff3 0x8e424183b686cf)))) (q (q (q (w 0x90425f43b78e4e 0xed424383b6897f 0x9a60788268876b 0x4be097812d0de9) (w 0x6241dac0f10769 0x62415283b48deb 0x21ec28188a08e4f 0x7ec2f081a2905f)) (q (w 0x21be0fd826e90bb 0x1022325c7170c95 0x14bc139471787ca 0xece1d983f68a5f) (w 0x7c413b4879866a 0x1644434452f8a5e 0x1642445c7dd10fb 0xce41d948918fba))) (q (q (w 0xece45183b88673 0x98e13181f504f1 0xdf21dcc44d05c9 0x1e94139489581a2) (w 0xa842ed47a58ae2 0x1f422d82e48bb7 0x3d446a489b851a 0xce619c87a4913f)) (q (w 0x1e9605780a509d9 0x108a22dc45b0dd1 0xd361a6830305fe 0x205a374c7dd0b99) (w 0x10416e48a381aa 0x176c1c448af85ca 0x5ec14b84288713 0x59c130811e8bb7))))))))) (q (q (q (q (q (q (q (q (w 0xe0e1c186e6917f 0x1d62373c8910b71 0x13dc19d81fb0832 0x6ba20cc5bf0ad6) (w 0x5cc0c981ff011a 0x8f403c81530106 0x2361f1838e80f3 0x64e15d84550889)) (q (w 0xa043f184870d5d 0xd741c741ff82ce 0x17d4437861c888b 0x60c46646af8bfe) (w 0x224626e862490df 0x228e1be88a306ed 0x219423388a70c19 0x16fc419862b0fde))) (q (q (w 0x9cc2a785550c86 0x15e42ff86af03f6 0x1abe44882430336 0x17fc31488bf0be9) (w 0x66c12182050d5e 0x123624686f88337 0x1e42357c4891091 0xf843e948918502)) (q (w 0xe3c24c84488fa7 0x12a404648c18956 0x231e0018100811b 0x129a3cfc05f0f3d) (w 0x432253c46f0582 0xed2006c111001a 0x1d52156c18f055a 0xbc0198151107e)))) (q (q (q (w 0x1044225843e876b 0x127441347558946 0x12cc3fd878c907f 0xcc37b478d8d6e) (w 0x8ec00681110416 0x1de4286878d046e 0x1bde25985d90a8e 0x1246248849d071d)) (q (w 0x118629885b108c1 0x229a298c44b084d 0xa943604435886a 0xe0e15283828b63) (w 0x1aac31f8661112d 0x2ac08685050a06 0x1b0618e85f88cc3 0xabc2af858909d1))) (q (q (w 0x13a61488464855f 0x91a2c4c8270539 0x1ffa3fdc123111e 0x2a446d47ff81c6) (w 0x1f0e1e687c2911f 0xa22133c267114d 0xf0c1be42898aba 0x64e25581928abb)) (q (w 0xe3a280c3c30a01 0x23361f18897894a 0x1be2468c45103d5 0x128c46848d588ae) (w 0x235e11f81b691a3 0x236608884190a11 0xd4c3c9873d1189 0x73e0e781d28e7b))))) (q (q (q (q (w 0x1be20e9c4c5093d 0x223616e849f911a 0x2246dc0d506f5 0x21da46ec0c501a6) (w 0x101c266840b07be 0x10841bd487789ba 0x237e1198421904e 0x49213fc45f04fd)) (q (w 0x8f425084fb0356 0x16262c487148357 0x1f820d1c5230345 0xa401245238896) (w 0x206c1468816804b 0x6760fd819c8e2b 0xcf619e867908f1 0xede0c482a5076d))) (q (q (w 0x1c022d8c3d50b61 0xca41c846798a7a 0xf343e64701864e 0x189e31381ea8f9b) (w 0x1b2e25582c10d95 0x1f0240bc23d1031 0x1ba425947c186c2 0x159e19885668dd3)) (q (w 0x14c2470c3dd10d9 0xa3c46d45318822 0x238e1df837891b7 0xde22aec0d10ab9) (w 0xb32472c3610196 0xee600180770772 0x4a2473c6bd0c49 0xcec35648e988f6)))) (q (q (q (w 0x23b607e839491d7 0x23be17582ed0791 0xfd2433c45710cd 0xa4441b48f18f3e) (w 0x1f4c08c8396906f 0x3fc07e8008872f 0x23ce22e84ba8fa7 0xe1a43dc87b10f9)) (q (w 0xcfc1c3487d81c6 0x18c631883f6867f 0x23d63e4885b0595 0x13e02a804f09c9) (w 0xc8c18f864d0c79 0x23e6252844491ef 0x206c146849911a9 0x2296452806091ab))) (q (q (w 0xaca3a1c27d0e85 0xb4616882d7006a 0x41240ac2c71029 0xf34379410581aa) (w 0x23ee1ca8393053e 0x20f4410809d0011 0x17440e3827691fb 0x17642ac86f78dee)) (q (w 0x131434b48ff896e 0x200c47e86a29203 0xcbc3e3490386ba 0x241e12185f0920b) (w 0x8418949098bfe 0x2409588748043 0x40c04380890296 0xa7c03988f90656)))))) (q (q (q (q (q (w 0x144c3b6843308ce 0x3a42a185450b56 0xbbc1ff83fb0e1e 0x62420783c10776) (w 0x17c4412862b0bfe 0x56c2008685097e 0x10041e18685097e 0x164370852c80e7)) (q (w 0x2260fc81670156 0xe5c0adc26f0c39 0x7e404485f10d7a 0x24243e8861c8113) (w 0x17fc22e86690ea6 0xbec097431384c2 0x1c1c09d81390026 0x13dc2d185110316))) (q (q (w 0x2ac29685390a76 0x2242f381590be2 0x1804130831302ce 0xeac41280730c56) (w 0xc541e185f50802 0x4e1e083bb05de 0x22039c74b0011 0xaa039c07302f6)) (q (w 0xa54214408981b2 0x50c36d40d982f6 0x4ee02f8386825f 0x50e23781d305dd) (w 0x5720c5c5e10e41 0xc1401041d38122 0x8618783110616 0xb4a17dc3b902f9)))) (q (q (q (w 0xd541b743058732 0x157c2b185290562 0xc4e25284fa8623 0x23b218ac1530e05) (w 0xfa447b432b86ca 0xe6606b8588872f 0x224a073c0a501cd 0xf5443d42f385e6)) (q (w 0xcfe02d833e87f7 0x25404781e50115 0x7960de8746812b 0x148a1ffc335119d) (w 0x100612083131172 0x1be2126c24d046d 0x12fe208837d061a 0x214a291c3bd1089))) (q (q (w 0x77c2b9452d8192 0x77c3ad85728a73 0x225a0efc50b0e12 0xb2a2c4c84d0596) (w 0x100c426838f068e 0xb2e24a848b05d6 0x1802245c79f0e35 0x23e40ad45a39112)) (q (w 0x17d41a2831f0dd6 0xc041dd83c305de 0xd740ad434587f2 0x1bac2ae83770bea) (w 0x1dd20adc34905fe 0x34407c83f98af2 0xd7c1ee83790c3a 0x81420384cd05de))))) (q (q (q (q (w 0x133635e82410c02 0x20842f388090c39 0x4640ac83fd0bea 0xd140ad84cd02aa) (w 0x90430081091212 0x55c047415b8d7a 0x16c11085e70af2 0x28c306810b0096)) (q (w 0xde4340830b05fe 0x23e1ae83c106ee 0x23c17fc5690c31 0x142c2898151010e) (w 0x15042a280e90d56 0xf741f0882305de 0x912043c205079a 0x42441c86bd08ba))) (q (q (w 0x198c30c408f842a 0x1404e8765053a 0xbac11b81010a82 0x225c41d80e3100a) (w 0xf8c25082050e9a 0x20e422c86290212 0x1d942e9409d8c1a 0x212430c87010166)) (q (w 0x27424a835d0c9a 0x91422984590c52 0x85430688390d7a 0x27608483e309ba) (w 0x1c040a8c0e30c91 0x7b4122845308e6 0x135441c86bd0c32 0x85424a835d0c9a)))) (q (q (q (w 0x4241f184dd0942 0xa740a8874c853b 0x18641e1890282a3 0xf8c04e857902a2) (w 0x4640ad8408813b 0xf8c26e88210d26 0x4b40e4886e82a3 0x4e410e85370476)) (q (w 0x15e412586430a22 0x59c13685330a76 0x2e410289091026 0xb6c3e540b98bea) (w 0x18a400580b90986 0x1354357800903da 0x131407180fd09a2 0x148c43686cd10b6))) (q (q (w 0xeac180839705de 0x137425084070812 0x17c40a8861907c6 0x1aac2a886e28173) (w 0x17d42f385791026 0x186405c815502b2 0x2e610285f102a2 0x9aa047c08f0139)) (q (w 0x125c26382310e7e 0x1a2c26884d70842 0x20f416c85010f96 0x1374252835d11f2) (w 0x27641c860107c6 0x122435784950b11 0x183402f875d09b2 0x1c3a096c3e309ba))))))) (q (q (q (q (q (q (w 0xa7c21985ad0a8e 0x103c0c48495112e 0x2094314862b1092 0x1374252812d0c12) (w 0x1af411f85ff07c6 0x4b604e86190c02 0x4b417582ed0795 0x18642fa80ad0756)) (q (w 0x1cfc0e14139813a 0x134426a825503da 0xbbc1b184c50752 0xf8c2018397094a) (w 0x10dc25d415189ba 0xcfa0e4c4d10d2e 0x1d3424480e309b2 0xd242f384950596))) (q (q (w 0xd1c30689030c32 0x87626e83e30806 0x72426c887d0721 0x17c402d821d0d5e) (w 0x240c30c84a502aa 0xd1c3068397065a 0x100c0a883490bce 0x3843db84dd07c6)) (q (w 0x180411f817f0462 0x9b4047800304a2 0x17c40f681010e7e 0x193408c84d50d5e) (w 0x124435e849506ca 0x129447c8391119a 0x2122070c3e309ba 0x13441758839086e)))) (q (q (q (w 0x38426e83e3094a 0x2e42d140e185d6 0x2e626e84a50be2 0xc6405c808f0271) (w 0x2e417580e1043a 0x18ac24e86ca81c3 0x19140af81890462 0x17fc02c81f90346)) (q (w 0x23c30086bd047e 0x179c17780b901d2 0x10240ab813f028a 0x13741de82ef072e) (w 0x23c04e413987c6 0x27609c80b90796 0x1864056808f0259 0x17d404e82ed0776))) (q (q (w 0x54405c83ab0272 0x101c1808408811f 0x13741f1808f01c2 0x2760ac8776811f) (w 0x240c07183c307f1 0x180404382051042 0x17fc35e8909047e 0x242411f860105fe)) (q (w 0x1802043c5ff0d7a 0x1af4484823f0ad2 0x16c2f340b98bfe 0x142c20388a102ae) (w 0x208c38e8545079a 0xa9433085f50786 0x12ec30684530c56 0x137405c861911e6))))) (q (q (q (q (w 0x3c411f86010942 0x1af4043861d1212 0x17c417405b8bfe 0x564375826e810f) (w 0x1b7c20580b98bea 0x21fc30c815b0782 0xbbc04385f10b46 0x128426e83e507be)) (q (w 0x18a2043c3cd00b6 0x17d43f580ad0e7a 0xf14183830d0c32 0x16c393862b0782) (w 0x1cbc0b7839a815b 0xd4c167862909b2 0x17c078812e81c3 0x1712096c05b0be2))) (q (q (w 0x21bc1c48381082e 0x1fe41c3885d0316 0xd240fd88c90f32 0x12242018629065a) (w 0x18fc27b824d0902 0x140c28486390c86 0x4b426e81110a0a 0x1c9c02f862b015a)) (q (w 0xb3c02d85f101e2 0x1b3a056c857010e 0x9ec14d86410006 0x18e4441412d8df2) (w 0x21bc46481630a3e 0x8dc11d84850416 0xa8417880e0825f 0x17c32087830c6a)))) (q (q (q (w 0xa0420a835301e2 0x150c2b585410ce2 0x15e2070c5450e12 0x168c203857702aa) (w 0x1cbc1d580e10be2 0x21c1f585410ce2 0x16c1a984dd0942 0x19642d140e18502)) (q (w 0x4e607084dd0942 0x1cf405880a7025d 0x4e42f880f100be 0x4b2053c05b01c2) (w 0x112c3f88245015a 0x1c9c02f862b0822 0xb3c02d81990212 0xd4c1b484dd0942))) (q (q (w 0xeda058c0a70c52 0x1224102862b01f2 0x18a405885f10b46 0x1374250805b014e) (w 0xf7c1e082ee814f 0x56c204840b07ca 0x2c40aa80b88163 0x187425085a300b6)) (q (w 0x2ec34c40b1811e 0x18a4454821f0152 0x183435584f70c12 0x196405385410a86) (w 0x12842d1805b040a 0x2c430c808f0c3a 0x2c641885e6814f 0x21ba053c4dd014d)))))) (q (q (q (q (q (w 0x2e60fd87991192 0x134432284931165 0xeec177831f0646 0x2b420484070c56) (w 0x914043805f0e4e 0x1374250805b0332 0x17c4047861d01e2 0x1c5c1774087814e)) (q (w 0x21dc1dd83c10686 0x1af426e80870c1a 0x8dc10580b8810f 0x13dc31486730ef2) (w 0x140c28484890c86 0x1c9c088862b03f6 0x1374047861d01e2 0x17c402d80ad80be))) (q (q (w 0xa2c17740b9814e 0x100c16f83e507be 0x16414f85e70696 0x16ac0d084330096) (w 0x62411d854309ee 0x18a4315840f0026 0x128426e8609104a 0x1834043805b03f6)) (q (w 0x29c2f880f10172 0x4c047861c8027 0x151417c81de8027 0xaac1a988b70a82) (w 0x187431586290dea 0x137404788250c12 0x186405385f10942 0xaca009c05b0026)))) (q (q (q (w 0x2b430640598622 0x16c05385f10026 0x16e23b82388027 0x1fd2043c5e30afd) (w 0x179a047c35f0776 0x2b60ac80a78bba 0xf6a05cc0d30252 0xb240f540e18026)) (q (w 0x17fc0fd849a81f3 0x15ea070c0e10c4a 0x18da096c0a3019e 0x4be2c781250422) (w 0x38209cc3ab0629 0x38c2d84015802a 0x18340f0847b024a 0x18940db862b0612))) (q (q (w 0x8f400a86190026 0x964101822c827f 0x17642a385d10b36 0x5430c81518962) (w 0x4fe09f862d047a 0x75412981e50385 0xd8410884ef0d2a 0x41424e86dc82af)) (q (w 0x5661d5888a820b 0x4a43f281050d3e 0x5430c80130c4a 0x18642e588b482b7) (w 0x56e0ad862d002a 0x58e03880670011 0x4fc2ff81fb0a1d 0xe6424e87e682df))))) (q (q (q (q (w 0x18b20bfc6d30b82 0x624315817f02a2 0x5430c80e302de 0x1f4c30e813f0bfe) (w 0x5be216862c82a3 0x4fc0a8817f8482 0x5fa0a8c7d30c3a 0xeec333417f847a)) (q (w 0x8f4216418b86be 0x1fa20e1c0130c5a 0x187414981c3027e 0x20fc41b886b06fa) (w 0x5ba0e1c0d70782 0x18720b7c6250026 0x4a408287d302b6 0x18b2082c0d70246))) (q (q (w 0x201c12c80130ba2 0x187439183e10586 0xbbc0bf816f027e 0x35c312818b0386) (w 0x4a40f0847a827f 0x56e06b823d03d2 0x1a4432d80e30499 0x1ec419a83cd07a2)) (q (w 0xeac13d83f707e2 0x7c4435872306ba 0x1ba413b861d03ea 0x17642a385590ba2) (w 0x12d42eb86770ada 0x18b409f815b0bfe 0x5be30681050482 0x1f4c40886d90bcd)))) (q (q (q (w 0x5bc374861d0ec6 0x17fc08282410c5a 0x41609f80d702b6 0x3cc07b816909d5) (w 0x17d411d86b90a5e 0x54c2ac85470c72 0x12c42f385d90b9e 0x18ac2ff81891022)) (q (w 0x1e6c40b827b0c52 0x56e06b8723110e 0x49440c87510c6d 0x56c30e416981ae) (w 0x904316813f0dd2 0xfc20adc10502d2 0xd7433b83ab03c6 0x12d430e85d710d6))) (q (q (w 0x4fc120862d0dd2 0x15640b180b082d3 0x12dc12c85d90d2a 0x58a058c5ff0ba2) (w 0x9cc2f382590d2a 0x5140ab416f9062 0x237a0abc8e50d2a 0x21ac34e835d028a)) (q (w 0x58c0ae87dd0c3a 0x18b40b7854f02ae 0x41409f83eb0162 0x5a409285ff02b6) (w 0x11ec09240b181ae 0x2c406b823d03c2 0x1ecc24840b182b6 0x9ac04583a103a2)))))))) (q (q (q (q (q (q (q (w 0x5740f288ef05ea 0x201c1178145041e 0xa3c18380290046 0x1c8c1ae80ff0fa6) (w 0x4fc1f580d710d6 0x41405881170232 0xa408381508053 0x205a014c0b101ae)) (q (w 0x187406786330fa6 0x2c60148619002a 0x17d438c83d70671 0x17443b782590162) (w 0x175c33b85d90ab2 0x183401486190966 0x1ae40c84105885a 0x934414815f01ee))) (q (q (w 0x33c13282330372 0x21c42fa851b0a96 0x13643b087b10762 0x17642a382150c52) (w 0x19dc2b685cf0c72 0xa430c84b30bae 0x4fe12c82cf0332 0xb41b883d7054d)) (q (w 0x241ab83b10e32 0x33c069812d0bea 0x4fc223880f0146 0x1adc13981c704b2) (w 0x19c42ec85590ede 0x12cc2eb86770b9e 0x41421680290c32 0x33c0a98146820b)))) (q (q (q (w 0xfd42fa83ab029a 0xa430c871907e2 0x9340e381ba827f 0x17642ac854704e6) (w 0x51625986b70f1a 0x51e0718215026a 0x8ec11b820d10dd 0x1764131825d0a8e)) (q (w 0x17fc25886b50ba2 0x2e4082862482a3 0x51c2fa8151047a 0x38c3e9800b00ee) (w 0xa430c80150c3a 0x2b6056862480ef 0xe441e688730b32 0x8f40628009057a))) (q (q (w 0x186400a861d0fa6 0x2c42fa80d30052 0x5cc3e940b1847a 0x2c440b82330173) (w 0xa430c80150c3a 0x218c31685cb047a 0xa430c80150c3a 0x41611e81048163)) (q (w 0x8f409285c708f5 0x189404e80a6828f 0x6ba04ec23d020a 0x5740f28201032e) (w 0xf34402838e814f 0x7f414c827505d6 0x1e40a085e70112 0x3fc3e98117014e))))) (q (q (q (q (w 0x8bc0a38259041e 0x1cdc2528233110a 0x1894189833b08b2 0x1874058860d0026) (w 0x8f40148619002a 0x6aa03cc09d0c5a 0x186400a861d0172 0x22604e862d0052)) (q (w 0x8bc03c821111d1 0x1cea03cc23d0112 0x11641d8808989b2 0x187400983130c4a) (w 0x18340148619002a 0x33c2fa80a30162 0x414316409d80f2 0x27431680ad013a))) (q (q (w 0x8f406987d3024e 0x187403c80c508f6 0x1e60148619002a 0xa04141816d0565) (w 0x145c2b0872905aa 0x74004409d8ae6 0xd440f18718803b 0x1874067812d0bea)) (q (w 0x19dc2e78671002a 0xa430c84af0bae 0x175c33b8756814f 0xe404c40ad895e) (w 0xa0c0dd824d1052 0xdac1b681f103ea 0x15641f685d104ee 0x173c33885d90a8e)))) (q (q (q (w 0x15c16b4039895e 0x3dc2b982a709ca 0x5141e883d701e6 0x175c2b681090072) (w 0x1d0c10a85ff015a 0x1e425785cf0ce2 0x53a01cc0290c32 0x7bc095832d0126)) (q (w 0x96413b813f07ea 0x175c33b85150ba2 0x15642ff88310bce 0x24e03c84af0bb2) (w 0xd4415380570609 0xf3401c83d70dca 0x24c1ff80f301ee 0x187425481450ede))) (q (q (w 0x19dc2b682cf002a 0x17fc05684af0bae 0x854014861900f2 0xcbc01b82a68073) (w 0xf3416a82d30ede 0xcac32d812b053e 0x58c04b836509de 0x179c05380390096)) (q (w 0x5430e84a91062 0x176428a85590bfe 0x12bc2eb86770ada 0xde014861900f2) (w 0x1f3c2f380710125 0x1f4c2eb8677059e 0x12bc01b80150c3a 0x15ca01cc0290c32)))))) (q (q (q (q (q (w 0x1d0c01c83d107ae 0x61c243820d09ca 0x1f4c11d82370016 0x5430e803701c6) (w 0x19c42ec85470bfe 0x186403c84af0b9e 0x18aa01bc6250052 0x18dc0fc88611176)) (q (w 0x1b6409085e70096 0x17642938077014e 0x189401b860d095e 0x18642ff80150c3a) (w 0x1d3201bc0790052 0x48201cc0fd06ca 0xe431b868311ba 0x186400a861d006e))) (q (q (w 0xdb203bc0770052 0x2f42f382590272 0x54441882710bea 0x1e8400585ff0212) (w 0x121c106820b09d6 0x17fc11d8237030e 0x15642a386710016 0x1f4c25a85d90b9e)) (q (w 0x187403c821501c6 0x2e0148619002a 0x7ec2ec85271175 0x18ac09084b50096) (w 0x17fc16182c111ba 0x2c39283e300f2 0x186400a861d006e 0x36431440938052)))) (q (q (q (w 0x12c0b1807f0fb2 0xe403c81211156 0x1d3424c80770c1a 0xbbc2028725053e) (w 0x12a400588e10126 0x186400a861d07c6 0x10a203fc0370052 0x18a413d81270452)) (q (w 0x2374462836f0082 0x19c42b6807f0146 0x1dc30685cf0bae 0x1d3424c83510e4a) (w 0x238404982ef080a 0x18741f184a90016 0xdc0148619002a 0x1bac45d400b896e))) (q (q (w 0x16742e085270c56 0xf341f783f509b2 0x17d42e4814d0762 0x237402580670c6e) (w 0x48c09380a3019e 0x4c31280790bfe 0x2c31682410fb6 0xa430c80150c3a)) (q (w 0x1bec1eb809c806f 0xeb41d781870dde 0xcf4290855304ea 0x6c12c81f908f2) (w 0x18342f3814d0096 0x23743ea81c50252 0x189401b80ff0fa6 0x2c31680130482))))) (q (q (q (q (w 0x186400a861d042a 0x2e03c85ff0052 0x17241b2801d1109 0x1bac461401b8726) (w 0xa7c2938395110a 0x5341fa86f30b3a 0x4c31280790bfe 0x6c1e6804b0c1a)) (q (w 0x12940058117023a 0x186400a861d0482 0x10043f4401b8052 0x6c0b180710422) (w 0x5430e8117023a 0x2c03c80290c32 0x189200dc62d0482 0x7630680130112))) (q (q (w 0xdc412e827d08c1 0x156433886db04c6 0xfdc235859d0b26 0x7ec19d87330b2e) (w 0x7420a85c10c56 0x4c31283b10c1a 0x49405180cf0bea 0x186412080790bfe)) (q (w 0x13642c1401d8052 0x154c31586ef0b82 0x7e428782770312 0x18b400986250bce) (w 0x7ec47540378c1a 0x54c2fa83b100cf 0x6c00e80e3006e 0x2c03c85ff0c1a)))) (q (q (q (w 0x18b400986250482 0xaba005c0290c32 0x1e9c21981cb006a 0x16a413c80c10342) (w 0x16442ac85270c72 0x7ec207859d0b26 0x38c287401b8312 0xec42fa80cf025e)) (q (w 0x18940c4801b07ee 0x1b4c31582cf0026 0x7ec12088b90c52 0x186400a861d0016) (w 0x1e42ff862d0052 0x169c46580628037 0x143c2ac803101e6 0x7ec0c482770a42))) (q (q (w 0x18a4207801b0682 0xb3c36988b90c56 0x1e42ff81090016 0x18b400986250482) (w 0xa430c80150c3a 0x2c03c842c8017 0x7607488fe8037 0x10c2018c2b10f11)) (q (w 0x14c201ac46b030a 0x6040af86c30412 0x1bbc37d81a1117a 0x12e43eb403780be) (w 0xaf403d80c280c7 0xbea038c0e30722 0x1be444681d90606 0x16f203bc5310fd6))))))) (q (q (q (q (q (q (w 0x1fbc233885f006e 0x1dc201bc1fb0676 0x1dcc1748573009e 0x13e3b783ff120a) (w 0x240203cc0ed07b1 0x3a437b407b85da 0x2261f4877a80ff 0x1862049c0ff1029)) (q (w 0x1ea04bc61d002a 0x36c329407b87ce 0x8140c4805a8133 0xf9c098869a80b7) (w 0xf9c436409d898a 0x6c2f840a78952 0x14c42748424815b 0x2c60be844b0822))) (q (q (w 0xa3411484bf0fd5 0x2e62e0844b0f3a 0x1bfc14b830d0fd5 0x2f622584110e8a) (w 0xde2ff80370c19 0x1892060c29505dd 0x143439840c38026 0x202c2968008818b)) (q (w 0x160c10d856e819f 0x1f0c3fc405d80ba 0x17c47d80e311e2 0xc7430040d38676) (w 0x34e1ae80d281b3 0x21e0ff8483010d 0x21a06dc4990cf9 0x200a043c28102ce)))) (q (q (q (w 0xc0423f40ed8d4e 0x32c11841058516 0x37c12241178422 0x22fa08ec8b106fa) (w 0x13ac3864123840a 0x4ae1e78384824f 0xbca096c0ed0f51 0x1c742dc875b062e)) (q (w 0x1c2433b888b07aa 0x2ac05988590a8a 0x4c63ee8502825f 0x4be09780f1021a) (w 0x4e609788d70c01 0xb84221868705c5 0x50648381b6827f 0x220a2c005118d))) (q (q (w 0x1da0a3c54901fe 0x1044251845109f6 0x84a03bc55b051a 0x118c337414d837e) (w 0x14c437c80f909f6 0x1044225855b0fd6 0x3f42a440f98946 0x46c1ca4147828e)) (q (w 0xfc15d88350932 0xd7c471414f8946 0x5360a6814282a3 0x55e25185b70a7d) (w 0xfa0adc33b0dcd 0x54c04a40db81b6 0x12c2f385f50106 0x1bbc39a85871026))))) (q (q (q (q (w 0x170c2de829f0a7a 0x2f423e81eb0c32 0xcec0fd82050006 0xd344848601028e) (w 0xc4c23384cf0c1a 0x21942ad85c10912 0x18a4208844b0fde 0x30c1f581410946)) (q (w 0xa44003814c8107 0x2f407c81570162 0x128c27d809700ee 0x1fbc22584110282) (w 0x17c404186290186 0x344043861880ef 0x1872041c60d0146 0x30c306809582b6))) (q (q (w 0xd74415812c8163 0x22fc2fa8083082a 0x12b40058601040a 0x2c40a080770bfe) (w 0x143c0c1858c8163 0x54c09080e30cf6 0x12c02884eb0bce 0x1cac05480bb00ba)) (q (w 0x2c430c8281010e 0x7ec45f85f50106 0x1834300820502ce 0x30c25685ff0016) (w 0x207a028c0770282 0x1442f8405d8202 0x9ec29a84f480a3 0x1034221837b0302)))) (q (q (q (w 0x203415b846f0932 0x3440a8868905de 0x18040b381230bea 0x12b42f885ff0016) (w 0x14422880770282 0x47c1d081488107 0x2074190802305de 0x53c1c787bd0336)) (q (w 0x1f4c08c81150236 0x1b4c10281670932 0xfc41282bb01b6 0x17fc00580970c02) (w 0x50425184ad0be2 0x20c028845100ee 0x8e1a187bc8017 0x110c0fd81810a1d))) (q (q (w 0x38c22885fb099e 0xfc24c838f01b6 0x17fa01fc4a30576 0xdfc0058051863a) (w 0xfa03bc8d710ca 0x235c04b80771072 0xfe3008451104a 0x12c061863b0c39)) (q (w 0xadc177830105ca 0x235c00588d1053e 0xd741af849908a2 0x177c170407786e6) (w 0x12641b98077057e 0xdea03bc4a308a2 0x42408140838d16 0xe9443a80878016)))))) (q (q (q (q (w 0x20c145800905de 0x197c15b82bb057e 0x1dfc177408380ee 0xc742fc878b0742) (w 0xa3414588d70016 0xdfc04340b18f82 0x45c0de874e810f 0xbd4221813d032a)) (q (w 0x13bc1d382ef08de 0xa2c06180b1010e 0x235c00387c10196 0x1e041807708a2) (w 0xb841808069069d 0x210c3dc406985ba 0x2405c831d0bf2 0x114441288d70016))) (q (q (w 0x1dc0ac865f0946 0x180401f8013000e 0x11409f40078186 0xa3c08e4045807a) (w 0xf3c19c85f480ef 0x155c2ce83f507a6 0x374086850b0a1a 0x20e00580f10146)) (q (w 0x12641af8687087d 0xc72043c37906fa 0x1e742ff800b0106 0x235c19680870452) (w 0x20e22884a30982 0xc7407881310215 0x28c46b800b0bfe 0x219c171801f0096)))) (q (q (w 0x7e06184510106 0x1dc00f82bf0011 0x130401f800711ca 0x180446b84a308a2) (w 0x181c423861a800f 0x18c040401f8bf6 0x9ec1928327003e 0xd741be88850592)) (w 0x9424a83510932 0xa7c004878101be 0x239446b800b0946 0x7f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389360799403214108672004),(3,136904701452340),(5,16711999512),(6,153933305790469),(9,2040033),(10,712789),(13,1482905),(14,991257),(15,4543789650007277836852715160371225),(16,8449626711986783191181),(17,8560302679977648242821),(18,120960574595205),(19,70126147164364328548991125),(20,14295670937),(24,252565763055637102942576877574),(26,1612345298024521769),(27,75264155698206997044011033),(28,123709487784083),(31,5050891987315379206438220100706438),(34,70126220915305778919956615),(39,12987768889119206875161),(40,8412530541509596594201),(44,56494258839589876377581648941754294278),(45,463926290513469462),(46,74356870952121120754647174),(50,21762140573662811898560516),(51,53332488560681),(52,574471886228703599404045074567),(56,67103315993873461336481815),(57,70126147164364877029589126),(60,1261048029516038151),(61,1153056759973896407),(63,21475827737),(66,66498484090639526938181777),(68,14967038156),(70,123709488251078),(71,1031448024424554697),(73,1040449725516685447),(74,14362091593),(75,1753300),(76,117108525670534),(77,51678724399123),(78,66499000721093323551645828),(83,14698602646),(86,1482776),(91,8120885333),(94,1121523316177936517),(95,25388475337673277540712452),(96,1031444175261311109),(97,2039904),(98,238054401056788),(99,7933059319581075726472),(103,990909029500035206),(105,74356870965571441194770457),(108,8412152194057900466201),(112,11275001941),(115,391842307055493139),(118,959382183176544389),(119,8120885301),(130,69823620503004848523362473),(131,14362534021),(145,55528894308381),(147,1441181019024703492),(149,1540284404982276118),(151,53332152852505),(155,175928101806101),(156,9187518973136522108953),(157,2951807851952473317398),(161,74357756490422700442484914),(162,10201784453),(163,1040453574142926980),(173,6510272585),(198,13504412838869617721397),(201,8523413693780588830886),(205,1157562005848293529),(206,162730472685604),(207,6003848288856504240121924827627524),(209,1771072098453726347272),(210,463924093772226582),(211,3579091739247999762454),(221,2250764014361342476316),(230,224854221955118),(231,1031448572636569773),(233,554660008236449403129098764424),(235,123324010841229073163264048),(238,202315508604967),(245,74357498236005667501834374),(259,762589200042650530362150666244),(277,1022420481855627428),(294,170428396429334),(299,1544801748974714930),(307,60479649685552),(308,391846156487041044),(319,3726683699638444826694),(324,15052921508301967499268),(339,27203967239142594794635270),(342,56630687506439),(344,1842018978516606982),(346,981902929958609095),(360,812187196989031197201966637124),(372,224306412503116),(378,8265123246852728389780),(383,14227513369),(397,33550864658584844682444804),(398,8412530502476195242009),(417,123709689569481),(435,29139004497942),(449,31133418915280304214450201),(456,122060220711062),(465,180871340670984),(473,3431499767861163425820),(474,423386195406430215),(476,4645201700444790253693602452676741),(509,53332488675353),(524,15680187379546696523784),(525,70126184003803232857030790),(535,31133160660864922755940356),(538,33249260505570787199418406),(540,1108007568553975958),(541,108312969494662),(542,175929175973948),(545,1071984270166769830),(546,1108007568553976006),(557,8449626716386238996644),(566,28412966764657727714304022),(568,1121531562514907305),(580,140754200355045),(581,3579082721600297181206),(582,1112516666678935748),(591,1044961022799651012),(595,1044962122311327951),(606,3355836438),(612,1157556511042060466),(624,213856219611140),(625,3726548580652896616489),(627,12101392913613734617113),(629,222652312633348),(630,224851335888900),(632,53332622835772),(633,59378997100592),(636,3557007382),(637,1121531562716209305),(639,436900845800882217),(643,3449113),(645,3514649),(646,3547417),(649,3514655),(652,30829305680793252013326340),(656,26391030841352),(659,3547433),(660,216060075294796),(661,217707194990636),(664,1121523316177797284),(668,84628128169806164329308185),(670,3547445),(671,1121527164670107874),(675,3547447),(676,1040453574142902404),(678,8120664105),(684,3547457),(685,136904701681871),(690,202317388062737),(691,3542193746401039032348),(692,5704687641),(693,3481929),(694,3514697),(696,222657145061452),(697,217709342736460),(698,1878068121400131634),(700,10469482549),(710,222105442885678),(720,15385071001765033975876),(724,3383655),(727,4021840617514677665836),(728,463924093772177430),(730,66524480446484),(735,3481969),(736,136904701681848),(749,8707894651364685815941),(750,991249),(754,11363649242107861958661),(770,815249949046530182),(772,1153058410315161801),(787,74357498236005667501834391),(791,1477234008990990404),(792,3579082725447514112020),(795,110511187443849),(796,3416421),(798,118211594543302),(799,3383639),(801,3383607),(803,29138736037908),(805,51682885181460),(807,1265559329550417945),(808,26391030841380),(810,1771072099553237975048),(811,20804182038),(814,56631627259945),(816,31133049917337438513209366),(818,1612349146651205702),(821,3579091739247999860758),(822,169881459138601),(824,3416405),(825,10920801280799883444249),(826,8707894651363880632489),(827,3514721),(828,238048294379556),(831,1589803657367797780),(836,959379434061930644),(837,117110136283270),(838,169328347742228),(839,2547760),(840,3320765255823988736044),(841,140754200223928),(843,9445859000901500125390),(845,968384434159108228),(848,66524010545172),(849,120960709206164),(850,20804984885),(851,121510330744989),(852,1044947826982305928),(854,53332488618032),(856,959379434061930643),(857,3579082728199984545812),(861,1531270607113969684),(863,981901830849675412),(864,68916667739741308687400985),(866,32988906012692),(867,4026966036),(868,3557007385),(872,1121531562515046584),(874,959350843269759108),(875,117108257235078),(877,21475328041),(886,9187586561771119640728),(887,3449161),(888,3726679202636424093766),(890,463918595072925721),(893,3449129),(894,436900845800964164),(898,20804182054),(899,13134545706772720951337),(901,169330495365149),(902,27114602549),(904,105014636109975),(905,140754200363239),(906,574473397090807682966138028164),(909,193520556802121),(910,51682885550133),(911,2621481),(913,968391031027835033),(914,123709488152726),(918,24181209932205710035435528),(924,3579082725450735714312),(928,136901613223976),(932,1612349146651205670),(938,1121527164602982598),(940,1477234008990973960),(943,7674777890300112208007),(945,968391031363379333),(947,1387137825308483604),(948,991273),(949,224306882363473),(950,1612349146651205673),(951,193520556793941),(954,4026941462),(958,53332018438169),(959,118211594543305),(960,990909030104211589),(961,99135643833552435346219033),(962,193520556744781),(963,20804157465),(967,75324666880020),(968,1603340847884836932),(969,10330568534579856220180),(970,6510313489),(971,235851754471511),(977,238045945315336),(978,1842001386330562566),(980,8412674679794329354372),(981,1026937826452086931),(982,1031444175731146949),(983,10367398970685036765209),(984,12987985061900918005828),(986,1130504673687797908),(989,56628070391830),(991,7674750867053080666247),(992,117111143178387),(994,170431214927919),(995,193520556703823),(996,14698602694),(998,122603667464265),(999,1585320401457192977),(1004,12101519022649973981192),(1006,27716755543),(1007,59380138213393),(1008,9187514494832574906515),(1009,30528992813381748808515604),(1014,1108003720128938134),(1015,1121527164602982497),(1017,120960709206212),(1018,1031445275242807497),(1019,1603340847884836900),(1021,74960817217960544197329044),(1022,8120606758),(1023,10134429749),(1024,169328817643540),(1025,120960574963845),(1029,990909029500035205),(1030,1044962122311262409),(1033,1387155418031472669),(1034,1040449725516660871),(1037,1031441426750709908),(1040,1121518367436087446),(1041,20804182041),(1042,140754200355017),(1043,117112082899092),(1046,1121514519011123350),(1049,170431214952489),(1050,9187518998432538239112),(1053,1108007568553951367),(1054,1121518367436087431),(1055,117111747141780),(1056,51680402161689),(1061,1126035161941164083),(1063,1031445275242733716),(1064,8449599694788474871961),(1066,1031441426146336915),(1076,193520556802135),(1077,990910129817165977),(1080,1837521980522930254),(1084,1585320400316342301),(1088,3800466176181677662233),(1090,950360688592978068),(1091,1031442526463664276),(1095,1787975784867209222),(1096,13134568225872584286281),(1098,990909029164490905),(1100,1603336999258398788),(1101,8449568166842304110745),(1102,1040455223679312073),(1103,218258896773124),(1105,574473397349116151990498689177),(1106,12090143720935419795259396),(1107,1657385142522028080),(1110,1783478785128718412),(1111,1044949476249731207),(1112,990909029500002437),(1116,1121522215726686392),(1119,454892702778335261),(1120,8781690632659889864870),(1129,9224489064818267652318),(1130,9187509990133704761492),(1131,136904701288617),(1132,30528955942405000778661896),(1133,959382182840967301),(1138,120960574726291),(1139,16711614560),(1143,123160135065756),(1146,74357424408493128867758280),(1148,1121518367436087494),(1150,9187478466036428349572),(1153,1121518367771648213),(1156,136901613125656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751910,get4 s2751910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x134c22481e70329 0xa4c25c82ef08de 0xd7c1be888503d6 0x37c01284950932) (w 0xfc46b84a30f02 0x4ea012c8e50012 0x106201fc60d0676 0x18a4306850900be)) (q (w 0x12e18e80f1021a 0x28c1be827b007d 0x17fc18e804b01e2 0x112c01fc8d70016) (w 0x144061404b8186 0xfc061406386fe 0xde411384c880ef 0x104425184c10e26))) (q (q (w 0xdf411485308103 0x20c14881428107 0x10443aa8081093a 0x128c02584c100ee) (w 0x17043d680828097 0x9ec01f801e80ef 0xb1c162835f00ee 0xd44025829f004a)) (q (w 0x1e4a00fc00b11ae 0x17ec303861b0c9e 0x7c1be80a3007e 0x2c1a8835f00ee) (w 0xb1c162829f11ae 0x1e4a00fc0250096 0x17ec303861b0f5e 0xa7c46b800b007e)))) (q (q (q (w 0x9ec012804b058e 0x7c1bc80a306ee 0x112c0408440807f 0x12400f803f0822) (w 0x4c25180250096 0x186a00fc601000e 0x3c424540258d82 0x2c30680c3063a)) (q (w 0xfe46b83ab0bfe 0x235c06180370015 0x1804003801f007e 0xde1bf8050803f) (w 0xfe30f831d0bf9 0x139c0c383310061 0x15ac08786730f06 0x16042be850d0a4e))) (q (q (w 0xc60fd805f0502 0x126005805f0745 0xcc432a818700b1 0x1243c184e7066e) (w 0x7ec02f82810856 0x235c225837f007e 0x3a400540498016 0x12c01880488097)) (q (w 0x10ac18e86110c0e 0x235c225837f007e 0xdc2fd40318016 0x2c00f80070062) (w 0xc6225860111ae 0x184a01bc0e10bed 0x3c402f80e111b2 0xfc0708602807f))))) (q (q (q (q (w 0xfc00a8610807f 0x2c0188025006e 0x7c003860111ae 0x25a003c0130896) (w 0x189c1c8401f803e 0xe2c30284c8804b 0x5ec06085308063 0xde2ad80a70a92)) (q (w 0x9401b82c70061 0x424251853f099e 0x104438988d70016 0x1c46b800b00c6) (w 0x442003c01f0c02 0x1b24003401f81d2 0x1f2417740258016 0xde097861c8063))) (q (q (w 0x1c3e4803f8186 0x4e406140498016 0x85408482450c3a 0x128c260800b000e) (w 0xbbc22880490576 0x1a024c451101a 0x912025c00b05fe 0xc8422182e30352)) (q (w 0x1c10a81090652 0xe3c22884c10016 0xaec01884a30576 0x2c024803f0932) (w 0xaec01b4031800e 0x2c0038377020a 0xfe018828b0186 0x2c01f835d006d)))) (q (q (q (w 0xe3a01bc0c3000e 0x64c2218499099e 0x25c15d88350352 0x128c41284c1006e) (w 0x128c376803108a2 0x1c10a800b0212 0x27c004403188a2 0x1324267883d1042)) (q (w 0x104405e87ef0912 0x174076403786ba 0x42425180050006 0x191a002c35d0016) (w 0x324004881501c6 0xc400387a90146 0xdc002835d0016 0x30c01285f50096))) (q (q (w 0x4bc00340058c3a 0x16061800b000a 0x1e055826104d1 0x1c52005c1890339) (w 0x18dc27d841b0006 0x115c002837b091e 0x1f8a001c855051a 0x1a22012c28702d6)) (q (w 0x12541bd403181a2 0xfe14688a2806f 0x23d2024c0dd0c01 0x1802025c2ed07ce) (w 0x8bc30040518422 0x17606b860080b3 0x1802031c2330c01 0x37c30040778196)))))) (q (q (q (q (q (w 0x20e11e86008103 0x922043c1750c01 0x854123409f842a 0x2c610a817c8157) (w 0x180205cc7230c01 0x1eac30040bd8456 0x32e42886008193 0x180206bc7630c01)) (q (w 0x1a2c30040db90d6 0x37e2ed860081bb 0x1802070c2150ff5 0x1cc30040ed8f82) (w 0x8610a802080e7 0x180200dc01b0c01 0x1ed430040298052 0x2b6056860081f3))) (q (q (w 0x179201fc215007d 0x1852080c2870d76 0x1eea081c617000a 0x4c316410583f6) (w 0x7ec07587ba8217 0x126440d41158c1e 0xb9402080dd00e6 0x136a020c0ed05ba)) (q (w 0x11bc22a88c10e22 0x126424a8391101a 0x1ce15d84ab071e 0x1fb208bc35d0efd) (w 0x34440d41198f7e 0x41c05581248237 0x10a40ed802a8157 0x2ac004410782f2)))) (q (q (q (w 0xb9422b82b90dae 0x18dc44d828d05be 0x37a055c35d10aa 0x2408380ab08ca) (w 0x126417582b90dae 0xa3442a863705be 0x2c40e781d28157 0xf0418681210852)) (q (w 0x11c1dc8375078e 0x11341ae82cd0086 0x18dc14682df05ca 0x2ac17780290042) (w 0x226c24c885506be 0x15e42da862c8043 0x8442788950146 0xa3417284570052))) (q (q (w 0xf22010c8550c6e 0x115c31640298602 0xd0c014803f0087 0x1192023c35f0042) (w 0x116c33a81710606 0x2ae0108499051a 0x11c06880030c59 0x234a023c0ab06ba)) (q (w 0x37e17783230642 0xd0c24a848f0602 0x11c256835f0042 0x121401a8206820f) (w 0x894110816102ca 0x173429e85a90af2 0x17fc31584b30bb2 0x24051844d005a))))) (q (q (q (q (w 0x22c4427803f112a 0x11c42a828d020e 0xc06f40358156 0xd4065805d0602) (w 0xd7401083430156 0xe247849506be 0xf041a1875f05dd 0x1b43fa828d011e)) (q (w 0xc46d88550012 0x187443486248043 0xeac25885d70cee 0xb7c1d08028806b) (w 0x1b407f82bd0722 0x21540048021006a 0xc08d87f511b6 0x18243164035851a))) (q (q (w 0xfc0cd862c807f 0x1b4426f803e808f 0x8416d848d008e 0xc0401a828d0236) (w 0xb82010c0030fea 0xd403680210086 0xc46d88550012 0x10c1724021851a)) (q (w 0x2403680350042 0xc46d828d10aa 0x35c03b80088007 0x157c1684021910e) (w 0xcec2b340358a52 0x10e05d8100807f 0x1f62023c2b30fb1 0xa22019c0330076)))) (q (q (q (w 0x1074008845f09da 0xaec0464011883e 0x1b604385fe8077 0x17fa03bc4710bfd) (w 0x624396406b80d6 0x1407e87e0810f 0x23e0d985fe811b 0x734348876b0f8d)) (q (w 0x12a403d40ab84be 0x12e254804a80f7 0x92039c3e900e5 0x90c2ff40258176) (w 0x37e22c85fe8197 0x17fa080c45d0bfd 0x11542ff4107889e 0x4760d685fe8237))) (q (q (w 0x17fa03ec07d0bfd 0x1bc2ff407580ea 0x47e0bb85fe80df 0x17fa041c0830bfd) (w 0x6c42ff412d836a 0x7640cc80b0825f 0x1302058c423084e 0x4e625281318196)) (q (w 0x88a09dc6790bb1 0x43e057810f001e 0x14ac0af888f0445 0x96c0c0818f025e) (w 0x1f1438281ef03ee 0x151c29e827704e6 0x20ca097c2050ab2 0x22a09ec1fb0d1e))))))) (q (q (q (q (q (q (w 0x1a9c405408b8382 0x1f241df809c827f 0x4e204ec117027e 0x1284098413981be) (w 0xf43f6414181be 0x7bc096403d857a 0x404260412d8302 0x2c624c80b08287)) (q (w 0x324028806d00b1 0x5c34640518106 0x2c41bb40178032 0x12c200cc457051a) (w 0x15c438640598276 0x1ac03a80088163 0x1d612d80aa80d7 0x13b4153800f0eb1))) (q (q (w 0xb5a055c3ad10e2 0xdbc0078355007e 0x2ec00b86a106e2 0x173c33885d90a7a) (w 0x5e25885d70ada 0x63c32b80f3024d 0x5c2a385590e0a 0x12c42ec853d1026)) (q (w 0x3e42684017840a 0x5e00b862a807f 0x183205dc6a50241 0x742f84017802e) (w 0x5c07cc01b0193 0x1fc05640178c32 0x1e1403a827280ff 0x19dc2ec85590ede)))) (q (q (q (w 0x8143e284b30bae 0x18ac25985d90a8e 0xccc3e340758c4a 0x15643c280b10243) (w 0x175c33b876f0bb2 0x1c42f340b1896e 0x20042bc85dd0cae 0x1a94070407187c6)) (q (w 0x28c25685f502aa 0x14f4385854700e2 0x5c03a84b70bb2 0x151c41185f0802f) (w 0x186400b84b70bb2 0x2dc058861a802f 0x1fc00b809680e3 0x5e25785d90ab2))) (q (q (w 0x18a203ac2851131 0xcc4023407f8cca 0x158c27e81dd00c2 0x3cc27684e10a32) (w 0x1c142ee80330cae 0x2c431240338086 0x29c06084268087 0xf8c0a3811f0d4a)) (q (w 0x5c2088107094e 0x17c425b85d90a8e 0x33405d40478086 0x1ac38585f502aa) (w 0x151c1f18039028e 0xe625b85d90a7a 0xe42f480330bd9 0x14f42a380b70856))))) (q (q (q (q (w 0x15b42e786710bb2 0x12dc2ea85bf0bae 0x15a40218017008e 0x1aa41774033812e) (w 0x46c03e87c900e6 0x2c42f540398576 0x6043fe40438072 0x1a840af878f011e)) (q (w 0x27c02180b30236 0x5c0198039095a 0x114004403980e2 0xec392802306ca) (w 0x46c04b889d0576 0x3e401c80170066 0x21200bc7690c32 0x1dbc29c402382a6))) (q (q (w 0x9a019c7850242 0x1a941c94027817a 0xee25684de8073 0x5c1ae84a90071) (w 0x12cc2ec85470f9a 0xfa01cc60d0c4a 0x111441d83270876 0xc1c028808905de)) (q (w 0x2e406d805d0106 0x12a4025803b0072 0xda01cc01706ba 0x1a5c07e800901aa) (w 0xd7425484391076 0x45c03d82ef0516 0x22c0484037802e 0x38408e813302ba)))) (q (q (q (w 0xaf41c680c70142 0xac16f82e50d36 0x20fc1be830f0052 0x16d402c80a302be) (w 0x2e403e835d095a 0xc42bc80310516 0xbbc14580b9006e 0xe408b84df00f6)) (q (w 0x742f88017095a 0xde2c682068057 0xd7425487ff0725 0xe600e80ad002e) (w 0x27434d86b10569 0xd201dc117027e 0x34401140358f62 0x15e42f383ab0be2))) (q (q (w 0x9cc3e783f104b2 0x17642eb85590cee 0xf3400b86250966 0xfa41f382ef07c6) (w 0x8e07c801d0072 0xfe1ae805d104d 0x24c41388030da9 0xfc41d5835d0be2)) (q (w 0xac25b85d70cee 0xbbc1f183cd002e 0xae01c83e907ce 0x1532018c0310c19) (w 0xf9c17780310af2 0x5c011803907d2 0x462015c02b0be2 0x12406e869b0052)))))) (q (q (q (q (q (w 0xa2c41380ed06ee 0xac01f85e901ae 0xf8c00b835d0952 0xe41f483e705de) (w 0x1892011c01d0046 0x8e011803907c6 0x155c2838677009d 0x223c36240298aa6)) (q (w 0x1c143e2818f039a 0x15cc386854f0c86 0xebc1d688710ae2 0x404098402b840a) (w 0xe619d84f08063 0xa7c2ce80c50fd9 0xfe19d86fd07ea 0x222021c0e90ee9))) (q (q (w 0x15e436340458516 0x183401f85f101a2 0xf3413d80a3008a 0xeac48187f30d46) (w 0x814021403f894a 0x4e42d4807e8087 0xa8c23485f10b22 0x18ac01585690242)) (q (w 0x183401f8619000a 0xfc17f40478c5a 0x1d24096847c809f 0xccc23485ad0b86) (w 0x1f4314802b025e 0x13c48485f11172 0xfc30c80050c56 0xae31680470202)))) (q (q (q (w 0x97c12d8527033d 0x7ec38384e30b4e 0xae09e802a807f 0x18b4023c0050c55) (w 0xae31680c30056 0x49a019c6770065 0x44c03c80e500aa 0x14342ac833b0c62)) (q (w 0x2292027c71b0b3a 0xa7c31e40518152 0x2cc02740558c5e 0x9ec02a40598c32) (w 0x13c051837b0d7e 0xd7438d85950dde 0xac02c80050096 0x13e30685f10c5a))) (q (q (w 0x13c02ac0c30c59 0x15e433f83f2809f 0x208405180d1079a 0x7f425e4059824a) (w 0xbd409481530bce 0x38c07f800901aa 0xcec1ae820500b2 0x12c04680cb00d6)) (q (w 0xaa40284009800a 0x1bc435987390f2a 0x103c30c8281004a 0xcec08482050c52) (w 0x2409c80050c56 0x13c316802b0186 0x26306862d0026 0x1409e80670c41))))) (q (q (q (q (w 0x24316802b0026 0x1409e860a804b 0x263168009004a 0x1a9c47c804506ed) (w 0x15e402140258076 0xd7408b80248057 0x17c417f85f10056 0xc2012c62d0012)) (q (w 0x4f4315402b894a 0x2401280050056 0x51441640098c5a 0x12c1ae87a90d7e) (w 0x2940324025800a 0x43408781110aca 0x18e4286853d0b76 0xbf417b87910b4e))) (q (q (w 0x4aa015c05b040a 0xecc1cf839d04ae 0xab400a82050056 0xae0788367081e) (w 0x1f7c2ce80650f45 0xba43b5845f07ee 0x191c05780a50f4a 0xee130846c8063)) (q (w 0x85c1fa843d0fed 0x15d42c8810d0432 0x18fc2ac850d0c72 0xe74095858b0b0a) (w 0x69420783b3073e 0x14f4087403b8076 0xd6c2ce842f0a1a 0x19ac1f8848706b2)))) (q (q (q (w 0x13e201dc03b034e 0xe2021c8ad113e 0x2c0c6403984c2 0x14a42d785b302c2) (w 0x16fc33b88a710f2 0x155c27986430df6 0x7ec2a785530aaa 0x98419d86db117e)) (q (w 0x2d43624045840a 0x10e13082050086 0x1982025c2a5010d 0x2430e404f81e2) (w 0x18ac02785f080a3 0x103c13f404f800a 0xa9419d86290086 0x18b402380390282))) (q (q (w 0xf3c1e980448073 0x13c130803909fe 0x17ca01cc0510c5a 0x1834004803902b6) (w 0x24240a140398c4a 0xc31440438942 0x48c04b80038be2 0x1c004862d0086)) (q (w 0x42c2fa80510072 0xe62d88046800f 0x30c30680090c3a 0x2430e80eb0c5a) (w 0xf3c173803a808b 0xae01580310077 0xb941bb8499093d 0xac314404f851a)))))))) (q (q (q (q (q (q (w 0x33c016806f009e 0x69408082cf002a 0xc2015c0c301e2 0xc607881a5055a) (w 0x264318832d115d 0x13e14688d50146 0x13c314803b0061 0x3c401583ab078e)) (q (w 0x11416781010186 0x2430e8047002a 0x1c72015c62d000e 0xf54021860d054a) (w 0x1874023802b0c4a 0x75a015c0090c5a 0x18e431f85bb0256 0x44276803f0b3e))) (q (q (w 0x59c07381a300a6 0xb400c8629081e 0x7ec00a80cf1016 0x18ac0d283830c1a) (w 0x115c0274019800a 0x443cb85a4805b 0x59c07381a3009a 0xf1c0168629081e)) (q (w 0x5400380190756 0x18ac1c1860d03f6 0x18b4004861d000a 0xac004861d01d6) (w 0x1d9c01b401180aa 0x15c23580bf09d6 0x12c07a866d086a 0xa940fd818901f6)))) (q (q (q (w 0x5409a80390676 0xa00cc0050c56 0x18ac00c860d0cba 0x1401580110c4a) (w 0x24316861d000e 0x2430e80150c32 0x3bc001c62d0026 0xe00180230c3a)) (q (w 0x2606480078036 0x46001874100ed 0xaf422b803d05c1 0xc252828d0042) (w 0x1c06985f08033 0x4400c860d0186 0x66004862d094a 0x153c08681370e35))) (q (q (w 0x1514321850b0cee 0x18b200dc0e90f0e 0x128400840218012 0x23bc03440118042) (w 0xddc14f804901ba 0x127c24c86f506f6 0x183414684570082 0x187400385f10026)) (q (w 0x84002862b0032 0x187444080030022 0x30c00385f10032 0x4401080050c56) (w 0x6607481048023 0x10c2011c0030159 0x121400784330636 0x16a437d82350016))))) (q (q (q (q (w 0x154c07b80f30c86 0x9dc3dd85210a9e 0x5a005c18903f6 0x5e316800f8022) (w 0x18a015c50b0065 0x9e0018011004e 0x1bbc33b80ab07ed 0x154c2ab80f701e6)) (q (w 0x9dc328810508d2 0x62419d81fb04ce 0x1d0406f8026805b 0x40a013c00300da) (w 0xb3c25680110016 0xc45c874106fe 0xac2ab871e8063 0xc45c87410062))) (q (q (w 0x1d0425086d08057 0x452018c003002e 0x1872019c02b0022 0xc40198015802a) (w 0xc600b80230056 0xac01880150c29 0x8c00b80050022 0x4600886188057)) (q (w 0x964306802904e5 0x5c0158023004e 0x18ac01180190022 0x122008c017000a) (w 0xc04040178006 0xae00181ba804f 0x362000c0030001 0xc3a040318006)))) (q (q (q (w 0x4400780548007 0x4600c8620801f 0x71c0154019800a 0xa1422f85a08057) (w 0xba401782b08067 0x1d400f810d0296 0x142c28983d707a2 0x15042a288410c72)) (q (w 0x3a4105824d049e 0xbc0f9802a805f 0xa43be827304ee 0x153c09b4029881e) (w 0xf541fd87dd0c96 0x26c00680008057 0xac3ee864b0a06 0x164a000c0f107aa))) (q (q (w 0x361d787850066 0x1f7428183b5003d 0x1832000c3d50002 0x8425080030286) (w 0x960078024803f 0x17d4265884b0035 0x9400b802711fa 0x424209835d0d26)) (q (w 0x25400780050942 0x8400184a10286 0xc473801f0046 0x18a2001c6190042) (w 0x14007862b0052 0x8400f80030046 0xc06180208007 0x8c00080308007)))))) (q (q (q (w 0x188a000c00f0006 0x2401180010032 0x7408540018006 0xd2000c0010046) (w 0x155c1d686ef0cee 0xb400686ad0aa6 0xcec0fd828104ee 0x17ba004c0030002)) (q (w 0xdfc00280310016 0x17aa005c00f0006 0xc002800b0022 0x17b2005c0070042) (w 0x3c1bf80310012 0x11d43c140098006 0x16a42b688910eda 0x147c28e85250c72))) (q (w 0x7ec02f81890342 0xc30f85eb0c42 0x14004800f0002 0x4c01080070016) (w 0x80150042 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h27 h28 h31 h32 h44 h52 h56 h58 h59 h62 h64 h79 h108 h122 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3979 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have good : Claims4 f s2751910 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1220,Z2477,(R (R Z4048 u62 62) u126 126)⟩,⟨Z191,Z1726,(R u57 Z2925 57),Z191⟩,⟨(R (R Z559 u79 79) u91 91),(R u101 Z1933 101),Z3417,(R (R Z559 u79 79) u91 91)⟩,⟨Z936,Z2181,Z3715,Z936⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1311 u28 28) u58 58),Z2583,Z4134⟩,⟨Z455,Z1770,(R u127 (R u121 Z3026 121) 127),Z455⟩,⟨(R Z613 u108 108),(R u101 Z1986 101),Z3510,(R Z613 u108 108)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z2304 101),Z3776,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z118 65),Z1436,Z2642,(R u65 Z118 65)⟩,⟨Z484,Z1808,(R (R Z3102 u108 108) u122 122),Z484⟩,⟨Z711,(R u56 Z2031 56),Z3574,Z711⟩,⟨(R u85 Z1066 85),Z2366,Z3830,(R u85 Z1066 85)⟩⟩,⟨⟨Z162,(R u32 Z1512 32),(R (R Z2778 u53 53) u62 62),Z162⟩,⟨Z507,(R Z1868 u108 108),Z3317,Z507⟩,⟨Z894,(R u121 Z2100 121),Z3645,Z894⟩,⟨(R u21 Z1142 21),Z2413,Z3895,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1245 57),(R Z2486 u108 108),Z4106⟩,⟨Z333,(R Z1734 u33 33),(R (R (R u57 Z2929 57) u58 58) u59 59),Z333⟩,⟨Z565,(R u101 Z1937 101),Z3436,Z565⟩,⟨(R u27 Z945 27),(R (R Z2195 u44 44) u59 59),Z3722,(R u27 Z945 27)⟩⟩,⟨⟨(R u65 Z71 65),Z1328,(R Z2592 u122 122),(R (R Z4146 u62 62) u126 126)⟩,⟨Z469,Z1775,(R u127 (R u121 Z3037 121) 127),Z469⟩,⟨(R Z617 u108 108),(R u101 Z1998 101),Z3519,(R Z617 u108 108)⟩,⟨Z1023,Z2325,Z3784,Z1023⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1443 u91 91) u96 96),Z2646,(R u65 Z130 65)⟩,⟨Z492,(R Z1813 u97 97),(R u127 Z3239 127),Z492⟩,⟨Z723,Z2052,Z3602,Z723⟩,⟨(R u21 Z1079 21),(R Z2379 u126 126),Z3840,(R u21 Z1079 21)⟩⟩,⟨⟨Z174,Z1543,(R u56 Z2812 56),Z174⟩,⟨(R u27 (R u15 Z518 15) 27),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3323,(R u27 (R u15 Z518 15) 27)⟩,⟨Z899,Z2117,Z3654,Z899⟩,⟨(R u85 Z1167 85),(R u127 Z2425 127),Z3928,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),(R u121 Z2516 121),Z4115⟩,⟨Z402,Z1755,(R u121 Z2938 121),Z402⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z1941 101),Z3456,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R Z959 u17 17),(R Z2218 u108 108),Z3758,(R Z959 u17 17)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1339 u122 122),(R (R Z2616 u52 52) u59 59),(R u1 Z90 1)⟩,⟨Z474,(R Z1788 u33 33),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z474⟩,⟨Z651,(R u56 Z2017 56),Z3525,Z651⟩,⟨Z1038,Z2342,Z3817,Z1038⟩⟩,⟨⟨Z151,(R u85 Z1475 85),Z2681,Z151⟩,⟨Z498,(R (R Z1839 u44 44) u52 52),(R u127 Z3258 127),Z498⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z2064,Z3615,(R (R (R u15 Z749 15) u16 16) u31 31)⟩,⟨(R u85 Z1104 85),(R u15 Z2386 15),Z3860,(R u85 Z1104 85)⟩⟩,⟨⟨Z178,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u127 Z2850 127),Z178⟩,⟨(R u27 Z522 27),(R u37 Z1906 37),Z3331,(R u27 Z522 27)⟩,⟨Z922,(R (R Z2143 u44 44) u58 58),Z3663,Z922⟩,⟨(R u32 Z1187 32),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z3938 u62 62) u126 126),(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1296,Z2560,(R (R Z4122 u62 62) u126 126)⟩,⟨(R u1 Z408 1),(R Z1759 u97 97),(R u121 Z2942 121),(R u1 Z408 1)⟩,⟨Z597,(R u37 Z1969 37),Z3505,Z597⟩,⟨Z989,Z2222,Z3762,Z989⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2630,(R u1 Z102 1)⟩,⟨Z478,Z1798,Z3096,Z478⟩,⟨(R Z694 u16 16),(R u56 Z2025 56),Z3568,(R Z694 u16 16)⟩,⟨(R u21 Z1050 21),(R Z2354 u62 62),Z3826,(R u21 Z1050 21)⟩⟩,⟨⟨Z158,Z1500,Z2688,Z158⟩,⟨Z502,Z1847,(R u127 Z3262 127),Z502⟩,⟨Z821,(R u57 Z2076 57),Z3619,Z821⟩,⟨(R u85 Z1109 85),(R u15 Z2395 15),Z3864,(R u85 Z1109 85)⟩⟩,⟨⟨Z184,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u56 Z2875 56),Z184⟩,⟨(R u27 (R u15 Z531 15) 27),(R u37 Z1911 37),Z3339,(R u27 (R u15 Z531 15) 27)⟩,⟨Z928,(R (R Z2166 u108 108) u122 122),Z3670,Z928⟩,⟨(R u32 Z1199 32),Z2463,Z4024,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1235,(R Z2482 u108 108),Z4103⟩,⟨Z284,Z1727,(R u57 Z2926 57),Z284⟩,⟨(R (R Z561 u79 79) u91 91),(R u101 Z1934 101),Z3432,(R (R Z561 u79 79) u91 91)⟩,⟨(R u27 Z941 27),Z2188,Z3716,(R u27 Z941 27)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1312 u28 28) u58 58),(R Z2588 u122 122),Z4138⟩,⟨Z459,Z1771,(R u121 Z3027 121),Z459⟩,⟨(R Z614 u108 108),(R u101 Z1987 101),Z3512,(R Z614 u108 108)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z2310 101),Z3780,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z127 65),Z1440,Z2643,(R u65 Z127 65)⟩,⟨Z486,Z1809,(R (R Z3104 u108 108) u122 122),Z486⟩,⟨Z712,Z2042,Z3577,Z712⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2368,Z3832,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z163,(R u32 Z1514 32),Z2798,Z163⟩,⟨Z512,(R Z1869 u108 108),Z3318,Z512⟩,⟨Z896,(R u121 Z2102 121),Z3651,Z896⟩,⟨(R u85 Z1156 85),(R u127 Z2414 127),Z3896,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨Z35,(R u57 (R u27 Z1248 27) 57),(R Z2487 u108 108),Z4107⟩,⟨(R (R Z352 u69 69) u79 79),Z1749,(R u121 Z2935 121),(R (R Z352 u69 69) u79 79)⟩,⟨(R (R Z586 u16 16) u28 28),(R u101 Z1938 101),Z3437,(R (R Z586 u16 16) u28 28)⟩,⟨Z946,Z2211,Z3724,Z946⟩⟩,⟨⟨Z87,(R Z1336 u122 122),Z2594,(R (R Z4152 u62 62) u126 126)⟩,⟨Z471,Z1782,(R u121 Z3039 121),Z471⟩,⟨Z618,Z2009,Z3521,Z618⟩,⟨Z1031,Z2329,Z3789,Z1031⟩⟩,⟨⟨Z141,Z1447,Z2675,Z141⟩,⟨Z495,(R Z1814 u97 97),(R u127 Z3240 127),Z495⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z2055,Z3604,(R (R (R u15 Z745 15) u16 16) u31 31)⟩,⟨(R u21 Z1081 21),(R Z2380 u126 126),Z3854,(R u21 Z1081 21)⟩⟩,⟨⟨Z175,(R (R Z1550 u96 96) u126 126),(R u56 Z2813 56),Z175⟩,⟨(R u15 Z519 15),(R u101 Z1889 101),Z3325,(R u15 Z519 15)⟩,⟨Z903,(R (R Z2138 u44 44) u58 58),Z3656,Z903⟩,⟨(R u85 Z1168 85),Z2435,Z3931,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1282 u81 81) u91 91),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4116⟩,⟨Z404,Z1756,(R u121 Z2939 121),Z404⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1957,Z3465,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z969,(R Z2219 u108 108),Z3759,Z969⟩⟩,⟨⟨(R u1 Z91 1),(R Z1340 u122 122),(R (R Z2618 u52 52) u59 59),(R u1 Z91 1)⟩,⟨Z475,(R Z1791 u33 33),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z475⟩,⟨(R (R Z668 u69 69) u79 79),(R u56 Z2019 56),Z3563,(R (R Z668 u69 69) u79 79)⟩,⟨Z1039,Z2344,Z3820,Z1039⟩⟩,⟨⟨Z155,(R u85 Z1481 85),Z2682,Z155⟩,⟨Z499,(R (R Z1842 u44 44) u52 52),(R u127 Z3259 127),Z499⟩,⟨Z814,(R u57 Z2067 57),Z3616,Z814⟩,⟨(R u85 Z1106 85),Z2387,Z3861,(R u85 Z1106 85)⟩⟩,⟨⟨Z180,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R Z2855 u117 117) u120 120),Z180⟩,⟨(R u27 (R u15 Z524 15) 27),(R u37 Z1907 37),Z3333,(R u27 (R u15 Z524 15) 27)⟩,⟨Z923,Z2148,Z3665,Z923⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z2459 u16 16) u64 64),Z3951,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1305,(R (R Z2562 u52 52) u58 58),Z4124⟩,⟨(R u1 Z411 1),(R Z1760 u97 97),(R u121 Z2943 121),(R u1 Z411 1)⟩,⟨Z599,(R u37 Z1970 37),Z3506,Z599⟩,⟨(R Z1010 u28 28),(R u37 Z2278 37),Z3763,(R Z1010 u28 28)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2636,(R u1 Z104 1)⟩,⟨Z479,Z1799,(R (R Z3099 u108 108) u122 122),Z479⟩,⟨(R Z697 u16 16),(R u56 Z2028 56),Z3569,(R Z697 u16 16)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2356,Z3827,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z159,(R u32 Z1501 32),Z2689,Z159⟩,⟨Z503,Z1850,(R u127 Z3263 127),Z503⟩,⟨(R (R Z824 u79 79) u96 96),(R u57 Z2080 57),Z3620,(R (R Z824 u79 79) u96 96)⟩,⟨(R u85 Z1112 85),(R u15 Z2400 15),Z3868,(R u85 Z1112 85)⟩⟩,⟨⟨Z185,Z1712,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z185⟩,⟨(R u27 Z532 27),(R u37 Z1912 37),Z3341,(R u27 Z532 27)⟩,⟨Z929,(R (R Z2167 u108 108) u122 122),Z3708,Z929⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2465,Z4025,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 (R u27 Z1239 27) 57),(R Z2483 u108 108),Z4104⟩,⟨Z288,Z1729,(R u57 Z2927 57),Z288⟩,⟨(R (R Z563 u79 79) u91 91),(R u101 Z1935 101),Z3433,(R (R Z563 u79 79) u91 91)⟩,⟨Z943,(R (R Z2193 u44 44) u59 59),Z3718,Z943⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1314 u28 28) u58 58),(R Z2589 u122 122),(R (R Z4139 u62 62) u126 126)⟩,⟨Z462,Z1773,(R u121 Z3028 121),Z462⟩,⟨(R Z615 u108 108),(R u101 Z1995 101),Z3514,(R Z615 u108 108)⟩,⟨Z1017,(R u101 Z2311 101),Z3782,Z1017⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1441 u91 91) u96 96),Z2644,(R u65 Z128 65)⟩,⟨Z488,Z1810,(R u127 (R u121 Z3143 121) 127),Z488⟩,⟨Z713,Z2046,Z3578,Z713⟩,⟨(R u21 Z1077 21),Z2370,Z3833,(R u21 Z1077 21)⟩⟩,⟨⟨Z164,(R Z1525 u62 62),(R (R (R Z2803 u117 117) u120 120) u126 126),Z164⟩,⟨(R u27 Z515 27),(R Z1870 u108 108),Z3321,(R u27 Z515 27)⟩,⟨Z897,(R u121 Z2106 121),Z3652,Z897⟩,⟨(R u85 Z1158 85),(R u127 Z2416 127),Z3906,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 (R u27 Z1251 27) 57),Z2488,(R (R Z4112 u62 62) u126 126)⟩,⟨Z400,Z1752,(R u121 Z2936 121),Z400⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 Z1939 101),Z3439,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u27 Z954 27),Z2214,Z3746,(R u27 Z954 27)⟩⟩,⟨⟨Z88,(R Z1337 u122 122),Z2613,(R (R Z4165 u62 62) u126 126)⟩,⟨Z472,Z1785,Z3052,Z472⟩,⟨(R u15 Z619 15),Z2011,Z3522,(R u15 Z619 15)⟩,⟨Z1033,Z2330,Z3792,Z1033⟩⟩,⟨⟨Z149,(R u21 Z1452 21),Z2676,Z149⟩,⟨Z496,(R Z1817 u97 97),(R u127 Z3242 127),Z496⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R Z2058 u120 120),Z3613,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨(R u21 Z1085 21),Z2382,Z3858,(R u21 Z1085 21)⟩⟩,⟨⟨Z176,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z2832 u53 53) u63 63),Z176⟩,⟨(R u27 Z520 27),(R u101 Z1895 101),Z3327,(R u27 Z520 27)⟩,⟨(R Z908 u17 17),(R (R Z2140 u44 44) u58 58),Z3658,(R Z908 u17 17)⟩,⟨(R u85 Z1170 85),Z2437,Z3932,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1288,Z2541,Z4117⟩,⟨Z405,Z1757,(R u121 Z2940 121),Z405⟩,⟨Z594,Z1958,Z3467,Z594⟩,⟨(R (R Z983 u81 81) u91 91),(R Z2220 u108 108),Z3760,(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R Z2619 u52 52) u59 59),(R u1 Z92 1)⟩,⟨Z476,Z1796,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z476⟩,⟨Z671,Z2022,Z3564,Z671⟩,⟨Z1040,Z2347,Z3823,Z1040⟩⟩,⟨⟨Z156,(R u85 Z1487 85),Z2683,Z156⟩,⟨Z500,(R (R Z1843 u44 44) u52 52),(R u127 Z3260 127),Z500⟩,⟨Z816,(R u57 Z2070 57),Z3617,Z816⟩,⟨(R u85 Z1107 85),(R u15 Z2389 15),Z3862,(R u85 Z1107 85)⟩⟩,⟨⟨Z181,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u56 Z2862 56),Z181⟩,⟨(R u27 Z528 27),(R u37 Z1908 37),Z3335,(R u27 Z528 27)⟩,⟨Z924,Z2150,Z3666,Z924⟩,⟨(R u32 Z1193 32),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z3959 u62 62) u126 126),(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1309 u28 28),(R (R Z2563 u52 52) u58 58),(R (R Z4131 u62 62) u126 126)⟩,⟨(R u65 Z434 65),(R Z1761 u97 97),(R u121 Z2944 121),(R u65 Z434 65)⟩,⟨Z602,(R u37 Z1972 37),Z3508,Z602⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z2281 37),Z3764,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z116 65),Z1434,Z2639,(R u65 Z116 65)⟩,⟨Z480,Z1800,(R Z3100 u122 122),Z480⟩,⟨Z707,Z2029,Z3570,Z707⟩,⟨(R u85 Z1060 85),Z2359,Z3828,(R u85 Z1060 85)⟩⟩,⟨⟨Z160,(R u32 Z1503 32),Z2693,Z160⟩,⟨Z504,(R Z1865 u108 108),(R u127 Z3296 127),Z504⟩,⟨(R (R Z827 u79 79) u96 96),(R u121 Z2093 121),Z3641,(R (R Z827 u79 79) u96 96)⟩,⟨(R u21 Z1130 21),Z2409,Z3875,(R u21 Z1130 21)⟩⟩,⟨⟨Z187,Z1723,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z187⟩,⟨Z542,(R u37 Z1913 37),Z3351,Z542⟩,⟨(R Z930 u81 81),(R (R Z2169 u108 108) u122 122),Z3712,(R Z930 u81 81)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2470,Z4026,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z1242 57),(R Z2484 u108 108),Z4105⟩,⟨Z300,Z1732,(R u57 Z2928 57),Z300⟩,⟨(R (R Z564 u79 79) u91 91),(R u101 Z1936 101),Z3434,(R (R Z564 u79 79) u91 91)⟩,⟨(R u27 Z944 27),(R (R Z2194 u44 44) u59 59),Z3721,(R u27 Z944 27)⟩⟩,⟨⟨(R u65 Z70 65),Z1317,(R Z2591 u122 122),Z4141⟩,⟨Z463,Z1774,(R u127 (R u121 Z3036 121) 127),Z463⟩,⟨(R Z616 u108 108),(R u101 Z1996 101),Z3515,(R Z616 u108 108)⟩,⟨Z1020,(R u101 Z2320 101),Z3783,Z1020⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1442 u91 91) u96 96),Z2645,(R u65 Z129 65)⟩,⟨Z489,Z1811,(R u127 (R u121 Z3144 121) 127),Z489⟩,⟨Z720,Z2048,Z3579,Z720⟩,⟨(R u21 Z1078 21),Z2373,Z3835,(R u21 Z1078 21)⟩⟩,⟨⟨Z172,Z1532,Z2806,Z172⟩,⟨Z516,(R u37 Z1875 37),Z3322,Z516⟩,⟨Z898,(R u121 Z2109 121),Z3653,Z898⟩,⟨(R u85 Z1166 85),(R u127 Z2420 127),(R (R Z3916 u62 62) u126 126),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),(R u57 Z2490 57),Z4114⟩,⟨Z401,Z1753,(R u121 Z2937 121),Z401⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1940 101),Z3454,(R (R Z589 u28 28) u44 44)⟩,⟨(R u27 Z956 27),(R Z2217 u108 108),Z3756,(R u27 Z956 27)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1338 u122 122),(R (R Z2615 u52 52) u59 59),(R u1 Z89 1)⟩,⟨Z473,(R Z1787 u33 33),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z473⟩,⟨(R u15 Z622 15),Z2016,Z3524,(R u15 Z622 15)⟩,⟨Z1036,Z2340,Z3816,Z1036⟩⟩,⟨⟨Z150,(R u21 Z1455 21),Z2677,Z150⟩,⟨Z497,Z1818,(R u127 Z3245 127),Z497⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R Z2061 u120 120),Z3614,(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R u85 Z1103 85),Z2383,Z3859,(R u85 Z1103 85)⟩⟩,⟨⟨Z177,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u127 Z2849 127),Z177⟩,⟨Z521,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3328,Z521⟩,⟨Z920,(R (R Z2141 u44 44) u58 58),Z3660,Z920⟩,⟨Z1182,(R (R Z2457 u16 16) u44 44),Z3933,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1294,Z2551,Z4121⟩,⟨Z406,Z1758,(R u121 Z2941 121),Z406⟩,⟨Z596,(R u37 Z1959 37),Z3491,Z596⟩,⟨(R (R Z988 u81 81) u91 91),(R Z2221 u108 108),Z3761,(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2626,(R u1 Z99 1)⟩,⟨Z477,Z1797,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z477⟩,⟨Z690,(R u56 Z2023 56),Z3566,Z690⟩,⟨Z1041,(R Z2353 u62 62),Z3825,Z1041⟩⟩,⟨⟨Z157,(R u85 Z1493 85),Z2687,Z157⟩,⟨Z501,(R (R Z1844 u44 44) u52 52),(R u127 Z3261 127),Z501⟩,⟨Z818,(R u57 Z2074 57),Z3618,Z818⟩,⟨(R u85 Z1108 85),(R u15 Z2391 15),Z3863,(R u85 Z1108 85)⟩⟩,⟨⟨Z182,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u56 Z2863 56),Z182⟩,⟨(R u27 (R u15 Z529 15) 27),(R u37 Z1910 37),Z3337,(R u27 (R u15 Z529 15) 27)⟩,⟨Z925,(R (R Z2164 u108 108) u122 122),Z3668,Z925⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R (R Z2461 u16 16) u44 44) u64 64),Z4023,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1310 u28 28) u58 58),(R (R Z2565 u52 52) u58 58),Z4133⟩,⟨(R u65 Z446 65),Z1765,(R (R u121 Z2945 121) u122 122),(R u65 Z446 65)⟩,⟨Z603,(R u101 Z1985 101),Z3509,Z603⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z2284 37),Z3775,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z117 65),Z1435,Z2641,(R u65 Z117 65)⟩,⟨Z481,Z1801,(R (R Z3101 u108 108) u122 122),Z481⟩,⟨Z710,(R u56 Z2030 56),Z3572,Z710⟩,⟨(R u85 Z1062 85),Z2362,Z3829,(R u85 Z1062 85)⟩⟩,⟨⟨Z161,(R u32 Z1511 32),(R u56 Z2765 56),Z161⟩,⟨Z505,(R Z1866 u108 108),(R (R (R Z3316 u96 96) u120 120) u126 126),Z505⟩,⟨Z883,(R u121 Z2096 121),Z3644,Z883⟩,⟨(R u21 Z1133 21),(R u127 Z2411 127),Z3881,(R u21 Z1133 21)⟩⟩,⟨⟨Z190,Z1724,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z190⟩,⟨Z547,(R u101 Z1932 101),Z3412,Z547⟩,⟨(R Z932 u81 81),Z2170,Z3713,(R Z932 u81 81)⟩,⟨Z1214,Z2476,(R (R Z4032 u62 62) u126 126),Z1214⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
