import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 91882494649641645491191824) (lf 59380406698020) (lf 126458065109076)) (node (lf 9731940485) (lf 101716973658265) (lf 62129856716849) (lf 9731940485)) (node (lf 2214797329) (lf 141300197728417) (lf 3326231) (lf 2214797329)) (node (lf 128104447385737) (lf 7583965263) (lf 3342703) (lf 128104447385737))) (node (node (lf 7231862348606289805445) (lf 8855234388183685070992) (lf 56631426072614) (lf 7231862348606289805445)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 811091) (lf 7748434236364146507923)) (node (lf 10773348927599370608644) (lf 14295834821) (lf 3162411) (lf 10773348927599370608644)) (node (lf 4094042157) (lf 679955) (lf 1245208) (lf 4094042157))) (node (node (lf 1122313) (lf 4026966066) (lf 128108474212521) (lf 1122313)) (node (lf 3691175943) (lf 139101174472877) (lf 68726792364093) (lf 3691175943)) (node (lf 56628003282983) (lf 127007083520135) (lf 3350935) (lf 56628003282983)) (node (lf 4228259887) (lf 671766) (lf 1884262) (lf 4228259887))) (node (node (lf 84122371432583) (lf 34088551759894) (lf 16980517101) (lf 84122371432583)) (node (lf 119309428007049) (lf 12819325111) (lf 3162371) (lf 119309428007049)) (node (lf 127005875298439) (lf 1810641) (lf 3178833) (lf 127005875298439)) (node (lf 1450033) (lf 16980353237) (lf 109963377180726) (lf 1450033)))) (node (node (node (lf 9798992004) (lf 106114751783057) (lf 128108474179749) (lf 131956831289446)) (node (lf 11745222791) (lf 833265998702641304) (lf 62129789599792) (lf 11745222791)) (node (lf 10805780625) (lf 9445602264933595480224) (lf 3293467) (lf 10805780625)) (node (lf 8560118005452542083208) (lf 62127843385361) (lf 3277179) (lf 8560118005452542083208))) (node (node (lf 4764803079) (lf 3557187603) (lf 1071984270166999206) (lf 4764803079)) (node (lf 99516071190661) (lf 68723570860085) (lf 2056403) (lf 99516071190661)) (node (lf 99517145063557) (lf 125907571875973) (lf 3309867) (lf 99517145063557)) (node (lf 4094009357) (lf 50583239802948) (lf 109961363914776) (lf 4094009357))) (node (node (lf 40134925950983) (lf 103916265447589) (lf 1080992018976014504) (lf 40134925950983)) (node (lf 10268893319) (lf 35738356244535) (lf 68726725247036) (lf 10268893319)) (node (lf 56628540203047) (lf 44535120453701) (lf 3260741) (lf 56628540203047)) (node (lf 7449468967) (lf 14564360392) (lf 100066832859176) (lf 7449468967))) (node (node (lf 110511187370119) (lf 855785096552530070) (lf 15906676909) (lf 110511187370119)) (node (lf 7969822186296669536392) (lf 1564847) (lf 3252619) (lf 7969822186296669536392)) (node (lf 26940786663461) (lf 1941701) (lf 3342685) (lf 26940786663461)) (node (lf 62126769446959) (lf 655392) (lf 138550679928886) (lf 62126769446959)))) (node (node (node (lf 4630814725) (lf 97318390276241) (lf 1062975421309026468) (lf 4630814725)) (node (lf 7674638256168252833928) (lf 4094124083) (lf 9445818464107210014896) (lf 7674638256168252833928)) (node (lf 1351717) (lf 55531042054213) (lf 3244321) (lf 1351717)) (node (lf 483373) (lf 14027399313) (lf 98965710602256) (lf 483373))) (node (node (lf 10134560903) (lf 12282405043) (lf 132506789404901) (lf 10134560903)) (node (lf 810731505810817156) (lf 68723570810925) (lf 1728691) (lf 810731505810817156)) (node (lf 125906229502117) (lf 125908377182341) (lf 3178813) (lf 125906229502117)) (node (lf 15906250925) (lf 117112149942421) (lf 138548666662936) (lf 15906250925))) (node (node (lf 40133852209157) (lf 846776247694688404) (lf 68727060930605) (lf 40133852209157)) (node (lf 12282159239) (lf 106115691405495) (lf 1139548160517701820) (lf 12282159239)) (node (lf 10847144912193109417990) (lf 43985364631560) (lf 3227975) (lf 10847144912193109417990)) (node (lf 11879702695) (lf 8255152219) (lf 105565196386356) (lf 11879702695))) (node (node (lf 110510650499205) (lf 106115288719541) (lf 61029808201775) (lf 110510650499205)) (node (lf 155037179535378) (lf 35738221944865) (lf 3326211) (lf 155037179535378)) (node (lf 26391030841380) (lf 1941645) (lf 3342691) (lf 26391030841380)) (node (lf 62125695672361) (lf 194620404039779) (lf 126456722931776) (lf 62125695672361)))) (node (node (node (lf 13221601413) (lf 132503030833297) (lf 56631493189671) (lf 13221601413)) (node (lf 10134659219) (lf 4501284810151336230938) (lf 9445818463007429755056) (lf 10134659219)) (node (lf 55528894308389) (lf 1459221260487163973) (lf 3211559) (lf 55528894308389)) (node (lf 1532077) (lf 696403) (lf 116557896908816) (lf 1532077))) (node (node (lf 11208417415) (lf 12282388627) (lf 132506789404841) (lf 11208417415)) (node (lf 30238247673863) (lf 139101174472891) (lf 1702428837122097210) (lf 30238247673863)) (node (lf 1026915284316102788) (lf 4899528711) (lf 3211583) (lf 1026915284316102788)) (node (lf 15906349229) (lf 990909030104334484) (lf 1572928) (lf 15906349229))) (node (node (lf 40134926016521) (lf 34638307581975) (lf 1639378441399468076) (lf 40134926016521)) (node (lf 1677901832) (lf 12953575607) (lf 140754267521214) (lf 1677901832)) (node (lf 100616656707719) (lf 8560262138234951729288) (lf 3195211) (lf 100616656707719)) (node (lf 12819226791) (lf 8389369947) (lf 126455917625396) (lf 12819226791))) (node (node (lf 92919001391241) (lf 106115288719513) (lf 16175194287) (lf 92919001391241)) (node (lf 10805797015) (lf 35738154827808) (lf 3227913) (lf 10805797015)) (node (lf 101716168335525) (lf 7449731143) (lf 3342701) (lf 101716168335525)) (node (lf 62126769446953) (lf 59930162520101) (lf 125357748158536) (lf 62126769446953))))) (node (node (node (node (lf 155653) (lf 106114751783081) (lf 55531914428452) (lf 131955623329876)) (node (lf 11611021453) (lf 106115288604825) (lf 62129722499121) (lf 11611021453)) (node (lf 4362346521) (lf 7121298999747529801888) (lf 3195163) (lf 4362346521)) (node (lf 6789194545579406164104) (lf 5436465169) (lf 3252619) (lf 6789194545579406164104))) (node (node (lf 1105927) (lf 1466419) (lf 60480052314150) (lf 1105927)) (node (lf 99516071190675) (lf 1548349) (lf 811059) (lf 99516071190675)) (node (lf 99517413531813) (lf 15369576645) (lf 3195179) (lf 99517413531813)) (node (lf 7315267629) (lf 14295916691) (lf 92369177608216) (lf 7315267629))) (node (node (lf 40133315338247) (lf 3557179428) (lf 132506789159081) (lf 40133315338247)) (node (lf 10256632912558071889926) (lf 139100905971885) (lf 68727664902236) (lf 10256632912558071889926)) (node (lf 30239321546759) (lf 13423403142) (lf 3178821) (lf 30239321546759)) (node (lf 7449485359) (lf 5503500310) (lf 1966192) (lf 7449485359))) (node (node (lf 92918464454791) (lf 105015777091751) (lf 139104396091565) (lf 92918464454791)) (node (lf 6789122479188201341064) (lf 1564859) (lf 3187075) (lf 6789122479188201341064)) (node (lf 819750800968704134) (lf 1941713) (lf 3211601) (lf 819750800968704134)) (node (lf 35737416622121) (lf 6241787937) (lf 116560447045686) (lf 35737416622121)))) (node (node (node (lf 1089541) (lf 132504104607919) (lf 1062977070778040516) (lf 138553901154406)) (node (lf 6493974569610265067656) (lf 864792845361676440) (lf 62129655382064) (lf 6493974569610265067656)) (node (lf 12953329817) (lf 9445602264933327044768) (lf 3326235) (lf 12953329817)) (node (lf 8560118009301034123400) (lf 7583965201) (lf 3309947) (lf 8560118009301034123400))) (node (node (lf 2617434119) (lf 3959873587) (lf 1044962122311188646) (lf 2617434119)) (node (lf 117108257235077) (lf 35738221977645) (lf 2056371) (lf 117108257235077)) (node (lf 125906229469349) (lf 15369674949) (lf 3326251) (lf 125906229469349)) (node (lf 7315365933) (lf 6174711890) (lf 116558433779736) (lf 7315365933))) (node (node (lf 13745036271621) (lf 846777897163571364) (lf 1941613) (lf 13745036271621)) (node (lf 12282175639) (lf 35738356211759) (lf 1153060609606910172) (lf 12282175639)) (node (lf 56628540137479) (lf 40136939708425) (lf 3293509) (lf 56628540137479)) (node (lf 4228243471) (lf 14564360344) (lf 105564391079976) (lf 4228243471))) (node (node (lf 110512261111943) (lf 828762948696850582) (lf 1957999) (lf 110512261111943)) (node (lf 7969822190145161576584) (lf 1581121) (lf 3260675) (lf 7969822190145161576584)) (node (lf 22542605918217) (lf 1613965) (lf 3318163) (lf 22542605918217)) (node (lf 62125695688721) (lf 6174670880) (lf 109964048269376) (lf 62125695688721)))) (node (node (node (lf 306264566675865605) (lf 132503030833321) (lf 1062977070777794724) (lf 306264566675865605)) (node (lf 1812127763) (lf 8254890043) (lf 8892402629997261095088) (lf 1812127763)) (node (lf 29140078370853) (lf 46734143692805) (lf 3178789) (lf 29140078370853)) (node (lf 483375) (lf 16174948497) (lf 100065222246416) (lf 483375))) (node (node (lf 11208302727) (lf 12550840499) (lf 128108608659657) (lf 11208302727)) (node (lf 1237015) (lf 11658900736126696767532) (lf 137454121795762) (lf 1237015)) (node (lf 125905692565637) (lf 1630279) (lf 3195197) (lf 125905692565637)) (node (lf 12684992677) (lf 990910679573217476) (lf 1376296) (lf 12684992677))) (node (node (lf 40134925950981) (lf 846777897163456660) (lf 68726792429613) (lf 40134925950981)) (node (lf 1253401) (lf 12953575611) (lf 1153060608667254972) (lf 1253401)) (node (lf 100617059377319) (lf 43985364615176) (lf 3293511) (lf 100617059377319)) (node (lf 12819243183) (lf 549489738181656602) (lf 109963242962996) (lf 12819243183))) (node (node (lf 92919001325701) (lf 101717107974313) (lf 1648379043718479918) (lf 92919001325701)) (node (lf 155037179789339) (lf 35738289143856) (lf 3350935) (lf 155037179789339)) (node (lf 22542538801160) (lf 1062970472298741900) (lf 3178861) (lf 22542538801160)) (node (lf 35737416605713) (lf 15504023779) (lf 131954281152576) (lf 35737416605713)))) (node (node (node (lf 11074183301) (lf 106114751733905) (lf 61029808136231) (lf 11074183301)) (node (lf 14161191059) (lf 12819341499) (lf 1007715) (lf 14161191059)) (node (lf 55528894341157) (lf 1459212463588810756) (lf 3227943) (lf 55528894341157)) (node (lf 1532079) (lf 6107603027) (lf 126453501706256) (lf 1532079))) (node (node (lf 13355901063) (lf 1482805) (lf 128108608430249) (lf 13355901063)) (node (lf 1677910023) (lf 139100906021045) (lf 2072827) (lf 1677910023)) (node (lf 1026919682631049348) (lf 6912860231) (lf 3277119) (lf 1026919682631049348)) (node (lf 15906218125) (lf 990910679573102740) (lf 1638472) (lf 15906218125))) (node (node (lf 40134926082057) (lf 34088551858214) (lf 139104396091621) (lf 40134926082057)) (node (lf 17593863946248) (lf 12953575599) (lf 17249050865) (lf 17593863946248)) (node (lf 127005875314855) (lf 8560262142083443753096) (lf 3244363) (lf 127005875314855)) (node (lf 16040452263) (lf 68725718605909) (lf 131953475846196) (lf 16040452263))) (node (node (lf 110511187435657) (lf 101717107875993) (lf 16040911023) (lf 110511187435657)) (node (lf 1319063) (lf 106115691421873) (lf 3326217) (lf 1319063)) (node (lf 92919941079177) (lf 1712209) (lf 3211631) (lf 92919941079177)) (node (lf 62125695639569) (lf 55531981545509) (lf 131954818023496) (lf 62125695639569))))) (node (node (node (node (lf 141838207991812) (lf 97318524493969) (lf 59380406452260) (lf 131956697071716)) (node (lf 9731956871) (lf 864792845495992488) (lf 62129789829200) (lf 9731956871)) (node (lf 4362346513) (lf 9445602264933595545776) (lf 3244315) (lf 4362346513)) (node (lf 8560118009301034123428) (lf 7583965257) (lf 3187075) (lf 8560118009301034123428))) (node (node (lf 1543577607) (lf 3691421747) (lf 128108608413863) (lf 1543577607)) (node (lf 117108257235091) (lf 35738222026805) (lf 679987) (lf 117108257235091)) (node (lf 95119098552453) (lf 125908377215173) (lf 3244331) (lf 95119098552453)) (node (lf 4094009381) (lf 14228807826) (lf 100065759117336) (lf 4094009381))) (node (node (lf 22541666164743) (lf 4026966052) (lf 1080992019110461640) (lf 22541666164743)) (node (lf 10268893331) (lf 1135012671898730668) (lf 68727664902204) (lf 10268893331)) (node (lf 56628540153895) (lf 15436669062) (lf 3195205) (lf 56628540153895)) (node (lf 4228243495) (lf 573462) (lf 2064508) (lf 4228243495))) (node (node (lf 110510650499207) (lf 105015642742935) (lf 16980484325) (lf 110510650499207)) (node (lf 7969714099905612644488) (lf 12819292335) (lf 3195139) (lf 7969714099905612644488)) (node (lf 1035923583082487942) (lf 1712269) (lf 3178845) (lf 1035923583082487942)) (node (lf 26941189333009) (lf 753744) (lf 125356540198966) (lf 26941189333009)))) (node (node (node (lf 2483101701) (lf 132503030849681) (lf 1062977070778040484) (lf 138554572243056)) (node (lf 7674566190327676371080) (lf 1531963) (lf 132507192074417) (lf 7674566190327676371080)) (node (lf 12953329809) (lf 9445602263833815416992) (lf 3178785) (lf 12953329809)) (node (lf 8560118009301034107016) (lf 12396716465226540187664) (lf 3342715) (lf 8560118009301034107016))) (node (node (lf 4764917767) (lf 3691405331) (lf 1071984270166769830) (lf 4764917767)) (node (lf 117110136316053) (lf 68723839311925) (lf 1859795) (lf 117110136316053)) (node (lf 125905424130181) (lf 14295801989) (lf 3178801) (lf 125905424130181)) (node (lf 11879686309) (lf 5704925252) (lf 125354526933016) (lf 11879686309))) (node (node (lf 40133315338245) (lf 846777897163571348) (lf 68727060930661) (lf 40133315338245)) (node (lf 100615582834823) (lf 1432179870104240174) (lf 1153060609606910140) (lf 100615582834823)) (node (lf 10846928735012546469894) (lf 43985364631620) (lf 3342661) (lf 10846928735012546469894)) (node (lf 7449600047) (lf 14564262040) (lf 116559507521576) (lf 7449600047))) (node (node (lf 84122371432581) (lf 855785096552431766) (lf 62129856897103) (lf 84122371432581)) (node (lf 7969822190145161560200) (lf 35738356260897) (lf 3293443) (lf 7969822190145161560200)) (node (lf 26940786663433) (lf 1941725) (lf 3162467) (lf 26940786663433)) (node (lf 35737416605737) (lf 1859683) (lf 116561118134336) (lf 35737416605737)))) (node (node (node (lf 11074084997) (lf 106114751766673) (lf 1892455) (lf 11074084997)) (node (lf 3422740499) (lf 4228341811) (lf 9445818464107209818288) (lf 3422740499)) (node (lf 55528357437477) (lf 55530236715013) (lf 3227941) (lf 55528357437477)) (node (lf 163831125229612) (lf 132505178546321) (lf 105562780467216) (lf 163831125229612))) (node (node (lf 13355786375) (lf 12148170899) (lf 128108608659625) (lf 13355786375)) (node (lf 30238247673875) (lf 11658900734477227950124) (lf 8389615707) (lf 30238247673875)) (node (lf 125906229436549) (lf 5302198343) (lf 3309885) (lf 125906229436549)) (node (lf 11611185293) (lf 990910679573217428) (lf 1474612) (lf 11611185293))) (node (node (lf 22541666230281) (lf 1499191) (lf 1639371844329701420) (lf 22541666230281)) (node (lf 18143619768329) (lf 106115691372719) (lf 17248936127) (lf 18143619768329)) (node (lf 96218610196615) (lf 7969930299079227113608) (lf 3342663) (lf 96218610196615)) (node (lf 11879702671) (lf 1810525) (lf 116560312827956) (lf 11879702671))) (node (node (lf 110511187370117) (lf 101717107974297) (lf 1648378493358686254) (lf 110511187370117)) (node (lf 12550627475) (lf 35738289143840) (lf 3178761) (lf 12550627475)) (node (lf 26391030841352) (lf 5436465223) (lf 3195245) (lf 26391030841352)) (node (lf 62126769446957) (lf 15436906723) (lf 138551351017536) (lf 62126769446957)))) (node (node (node (lf 13221666949) (lf 132504104607913) (lf 60480052543558) (lf 13221666949)) (node (lf 14161207443) (lf 12550824091) (lf 1007699) (lf 14161207443)) (node (lf 55528894275589) (lf 1459221259681832964) (lf 3309863) (lf 55528894275589)) (node (lf 12483674284) (lf 5704933395) (lf 131951059927056) (lf 12483674284))) (node (node (lf 13356032135) (lf 33538661834789) (lf 132506789388489) (lf 13356032135)) (node (lf 3691192343) (lf 106115557138605) (lf 2056379) (lf 3691192343)) (node (lf 1368103) (lf 6912794631) (lf 3309887) (lf 1368103)) (node (lf 1433647) (lf 5570617367) (lf 1736788) (lf 1433647))) (node (node (lf 79790579942186610048679940) (lf 34088551858198) (lf 16175177957) (lf 79790579942186610048679940)) (node (lf 2147688456) (lf 1581247) (lf 17249050817) (lf 2147688456)) (node (lf 127004935774343) (lf 745551) (lf 3293515) (lf 127004935774343)) (node (lf 16040583343) (lf 8389369941) (lf 138550545711156) (lf 16040583343))) (node (node (lf 110512261177481) (lf 106115288703145) (lf 1974385) (lf 110512261177481)) (node (lf 855771900466610318) (lf 106115557105825) (lf 3277079) (lf 855771900466610318)) (node (lf 101716705222823) (lf 5436465225) (lf 3285391) (lf 101716705222823)) (node (lf 62126769446929) (lf 59930162274341) (lf 138551887888456) (lf 62126769446929))))) (node (node (node (node (lf 1106053) (lf 132503030849705) (lf 125909316706469) (lf 138553766936676)) (node (lf 11745239183) (lf 864792845495992472) (lf 62129789829168) (lf 11745239183)) (node (lf 1297071879269580816) (lf 9445602264933595545760) (lf 3277083) (lf 1297071879269580816)) (node (lf 8560081976655523119240) (lf 5436416017) (lf 3219847) (lf 8560081976655523119240))) (node (node (lf 2617319431) (lf 3959857203) (lf 1071984270166999238) (lf 2617319431)) (node (lf 117110136283283) (lf 68723839311931) (lf 67076786634802) (lf 117110136283283)) (node (lf 125905692598437) (lf 117111478853765) (lf 3260715) (lf 125905692598437)) (node (lf 7315234853) (lf 1744981) (lf 105563317338136) (lf 7315234853))) (node (node (lf 40133852209159) (lf 103915996995749) (lf 1080992019110232232) (lf 40133852209159)) (node (lf 100615582834835) (lf 1564735) (lf 68727664771132) (lf 100615582834835)) (node (lf 56627600613383) (lf 1646665) (lf 3227973) (lf 56627600613383)) (node (lf 3154436111) (lf 119311307448473) (lf 98967321215016) (lf 3154436111))) (node (node (lf 92919001325703) (lf 855785096552530086) (lf 139104127590573) (lf 92919001325703)) (node (lf 7969822190145161576596) (lf 1564855) (lf 3227907) (lf 7969822190145161576596)) (node (lf 1384489) (lf 1810629) (lf 3195229) (lf 1384489)) (node (lf 62125695688745) (lf 753696) (lf 131953610063926) (lf 62125695688745)))) (node (node (node (lf 4630585349) (lf 106114751766697) (lf 1044961022799544484) (lf 4630585349)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 141303419314353) (lf 7674638256168252850312)) (node (lf 106113677861009) (lf 1613893) (lf 3211553) (lf 106113677861009)) (node (lf 385069) (lf 16174948553) (lf 1179664) (lf 385069))) (node (node (lf 4765048839) (lf 11289668611578937106450) (lf 1071983720075411622) (lf 4765048839)) (node (lf 117110136283269) (lf 68723839311917) (lf 1859763) (lf 117110136283269)) (node (lf 99517413499013) (lf 15369543813) (lf 3309875) (lf 99517413499013)) (node (lf 12685025453) (lf 121510330785941) (lf 126454038577176) (lf 12685025453))) (node (node (lf 22541666164741) (lf 828761849185206420) (lf 62129722662957) (lf 22541666164741)) (node (lf 12282159251) (lf 1432179320012849198) (lf 1153060609606779068) (lf 12282159251)) (node (lf 10847144907794660253702) (lf 40136872591368) (lf 3211591) (lf 10847144907794660253702)) (node (lf 4058562945784431820814) (lf 6241869907) (lf 100067638165556) (lf 4058562945784431820814))) (node (node (lf 92918464454789) (lf 855784546461073558) (lf 62129856897071) (lf 92918464454789)) (node (lf 155035032051730) (lf 35738356162593) (lf 3318163) (lf 155035032051730)) (node (lf 26940786647049) (lf 1810573) (lf 3309923) (lf 26940786647049)) (node (lf 26941055115281) (lf 6913040483) (lf 125357211287616) (lf 26941055115281)))) (node (node (node (lf 11074117765) (lf 132504104607917) (lf 61029808365639) (lf 11074117765)) (node (lf 369322658980085779) (lf 8254906427) (lf 9445818464106941382832) (lf 369322658980085779)) (node (lf 29139809902597) (lf 55531042021381) (lf 3309861) (lf 29139809902597)) (node (lf 1433773) (lf 1728595) (lf 109960827043856) (lf 1433773))) (node (node (lf 13355835527) (lf 12550856883) (lf 132506789404873) (lf 13355835527)) (node (lf 1677910035) (lf 106115557187765) (lf 8389615675) (lf 1677910035)) (node (lf 810742502202318980) (lf 6912811079) (lf 3326269) (lf 810742502202318980)) (node (lf 15906218149) (lf 972894631594852500) (lf 1490998) (lf 15906218149))) (node (node (lf 40133852274697) (lf 30239992635415) (lf 1639378441600868396) (lf 40133852274697)) (node (lf 2147688470) (lf 12953575607) (lf 16846282943) (lf 2147688470)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 3162443) (lf 127005338443943)) (node (lf 16040468655) (lf 6241869909) (lf 125356405981236) (lf 16040468655))) (node (node (lf 110512261111941) (lf 106115288719529) (lf 16175194343) (lf 110512261111941)) (node (lf 12483518610) (lf 35738289045536) (lf 3211529) (lf 12483518610)) (node (lf 26391030824968) (lf 7449747535) (lf 3244397) (lf 26391030824968)) (node (lf 35737416572945) (lf 1876069) (lf 116561655005256) (lf 35737416572945)))) (node (node (node (lf 13221798021) (lf 132504104607889) (lf 60480052543526) (lf 13221798021)) (node (lf 14161240211) (lf 16845856923) (lf 1007667) (lf 14161240211)) (node (lf 10773348923201055662084) (lf 1459221260487139332) (lf 3326247) (lf 10773348923201055662084)) (node (lf 3288703013) (lf 745555) (lf 138548129792016) (lf 3288703013))) (node (node (lf 7305658333200028598407) (lf 32988906012708) (lf 132506789388457) (lf 7305658333200028598407)) (node (lf 3691175955) (lf 139101174472885) (lf 2072701) (lf 3691175955)) (node (lf 30239724216359) (lf 12027736546106405347334) (lf 3326271) (lf 30239724216359)) (node (lf 3288719399) (lf 671814) (lf 1867876) (lf 3288719399))) (node (node (lf 79791760533807327459983364) (lf 30239925518358) (lf 132507057823917) (lf 79791760533807327459983364)) (node (lf 119307817394313) (lf 12819325111) (lf 17248952513) (lf 119307817394313)) (node (lf 127005875364007) (lf 22146662478) (lf 3342667) (lf 127005875364007)) (node (lf 8781505959783715618958) (lf 1567320846287716436) (lf 105565330604086) (lf 8781505959783715618958))) (node (node (lf 110512261243017) (lf 106115288703129) (lf 62129856946257) (lf 110512261243017)) (node (lf 1318945) (lf 141300197728433) (lf 3293463) (lf 1318945)) (node (lf 97318121808009) (lf 62127843434569) (lf 3309935) (lf 97318121808009)) (node (lf 91880723694654925561987088) (lf 59380406698052) (lf 125358553464916) (lf 91880723694654925561987088))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xefa307c337077d 0x8c413446118676 0x18561cc83c08c27 0xb4e16982db0339) (w 0x93230bc2250481 0xcdc1e2461984fe 0x187625784288c37 0x97230fc0bd01ad)) (q (w 0x12941e04621893e 0x1896112825c8c47 0xeaa313c4bb0995 0x32400446298732) (w 0x175a316c0c50c57 0x18be2ed85dd08b6 0x1072318c10b01d5 0x1374267463387de))) (q (q (w 0x116c31346358976 0x18e62c385588c6f 0x133a07ec2dd01f9 0xafc31a463b8976) (w 0x18fe174819c8c7b 0x9a2320c2e704d9 0x11042f7464385ce 0x17b2322c5cb0bd6)) (q (w 0x102a323c5eb078e 0x9ec2ef46498882 0xa0c2e4464b8b96 0x169a325c64b04f2) (w 0x192c2d285a304ee 0x193632185de8b4b 0x3f2327c2250485 0xc841d940fd8216)))) (q (q (q (w 0x194e25d84cc8ca3 0x16e2281c5870a05 0x48c0ce46558c62 0x16d405685bc8caf) (w 0x196e107819c8cb3 0x193a32ec2830b65 0x71c12d465f801a 0x112c26841c78396)) (q (w 0x13bc27f41cb87aa 0x14a42b5855c89df 0x93227fc19506be 0xc2a330c0a7046a) (w 0x133a331c10b05ba 0x14aa332c3d50546 0x9b2295c19509e6 0x128c201466782b2))) (q (q (w 0x171c13d85ce8cd3 0xa0413a85c88cd7 0x9ec2db466b8cd6 0x1402337c5b30cdb) (w 0x8e4004450189e6 0xb86170819c8ce3 0x134a339c2d704d1 0x12c413546758896)) (q (w 0x19e608580e28cef 0x62a294c5290329 0x9aa33dc43b02ba 0x19c60ad83410ce2) (w 0x19f606680c70011 0x103a33fc07b01c9 0x18e42bd4681864a 0x160c273463986be))))) (q (q (q (q (w 0x1a1600285250d07 0x1a1e15d82c30339 0xd7c00286830ab5 0x1a262c1855a8d07) (w 0x96a345c49b0801 0x13cc278468d844a 0x28611a80a089e3 0x93416f81b30339)) (q (w 0xb7e1188613049e 0x5c2279c2370965 0x8dc0ce468f8232 0x179422685e68d23) (w 0x1a561c283ea8d27 0x5f60e8817d02c5 0x5d234bc4bd0339 0x139c002469983f2))) (q (q (w 0x11342fd44e789d2 0x15406d44e98bf2 0x1a7602d834e8d37 0x1a7e2e983110bad) (w 0x35a350c52b0b01 0x78417b46a38166 0x57c34882688d4b 0x1aa6118824a8d4f)) (q (w 0xd42355c1570339 0x652356c05b070a 0x127c12046858d0a 0x149629281948d5f) (w 0xffa358c4a304b5 0x156c1af46b38936 0x1ad615b819c8ab7 0x67235bc49d098d)))) (q (q (q (w 0x6cc12646b98422 0xe141c585968d77 0x1afe233840c8d7b 0x12360c1030b71) (w 0xc0a270c4e309c2 0x12ec26c44e385ae 0xf0c252825e8d87 0x1b1e198840e8d8b)) (q (w 0x5ca364c44d0985 0x12ca365c05b0232 0x170a366c3a30472 0xa7425946cf83f2) (w 0xac4262429d853e 0x7dc17c429f88a2 0x1ad615e86b48da3 0x1b4e12184a30801))) (q (q (w 0x124624b83630921 0x107236ac05b02e9 0x82435a46d78942 0xb4a36cc30b060e) (w 0x1b6e183830d042a 0x23a36ec38906a1 0x11ec0ce46df810e 0x75c0d782208dc3)) (q (w 0x107a371c30b060e 0x161c2a246e587de 0x1936059864c8a8b 0x1b9e01d803d04d5) (w 0x1082374c11104a5 0xfcc21446eb8942 0x1bbe105830a8ddb 0xc2a378c44d0989)))))) (q (q (q (q (q (w 0xaf435a82d303a2 0x82404381de8de7 0xaf435a86f305a6 0x85c0ce46f38db6) (w 0xc1c18682d105aa 0x1bde0af82668deb 0x1be61f783370841 0x99a37dc6eb0785)) (q (w 0x1bac1df46fd85b2 0xcdc1e146eb866e 0x1c0605683b68dff 0x93a381c4af0495) (w 0x13c40024705895e 0x1c1e02c835289e3 0x122a384c20b0d69 0xb5435a470b8712))) (q (q (w 0xb82386c30d0616 0x4d412742e185ca 0x184c0ec826a85cb 0xccc1df41d98462) (w 0x1aee35d824e8e1f 0x184a374c2a30dd1 0xfbc210471185c2 0x7660ec82de8e27)) (q (w 0x67216fc2d90c25 0x1b0a38ac2c10572 0x109a0ebc71503ae 0xb5c136471787e6) (w 0xd7c34485468e33 0x32c3214689863a 0x1c2437a471b8462 0x85c18647098e1a)))) (q (q (q (w 0x9c416f470d857a 0x1c6e13a871a85bf 0x193233dc06b0cf5 0x43436d464d817a) (w 0x75e17f81d68e3b 0x12379c10d0de5 0x139400244ed89da 0x16275800489cb)) (q (w 0x652275c5210329 0x149c0ca45218a46 0x8be297822e832b 0xd7a291c55706bd) (w 0x15741af45278ab2 0xd7e2af835e8a5f 0xfc22abc57107e1 0x15b41f845598ade))) (q (q (w 0x15762c484b887e3 0x12e22afc58d0971 0x161427544b98b16 0x148e2c2852289d7) (w 0x14ca1f8c58507e1 0x161c2b345338b0e 0x15b62c385748acf 0x1482272c58709c9)) (q (w 0x161c29345218b0e 0x13e62c184f88a4f 0x146a28ac5830a29 0x160c2a3451b8b06) (w 0x15462c185508a8f 0x122a4c57d0a91 0x15f40ca40058afa 0x14262b58508832b))))) (q (q (q (q (w 0x154a2a5c56b0a95 0x15ac27645538ad6 0x14be2b5852e89db 0x142a29fc5410a7d) (w 0x150428f450b8a82 0x13ee2a084fa8a3f 0x9b229bc5410a6d 0xbec0eb45418d4e)) (q (w 0xbee08c86d283af 0x1a122b5c2ad0b89 0x45c2b7c229044e 0x10aa2b8c2450482) (w 0x6e4267457582b6 0x6240d6813a8afb 0x160e0ae843b0cf6 0x12f435d82c50499))) (q (q (w 0xb8413445858956 0x29405580088b0f 0x7f4226870a8b13 0xe8419c84e68b17) (w 0x93a2c6c3c1078a 0x564004467b8252 0x2233bc6770d4f 0xb6c18546d38746)) (q (w 0xc2a0ebc71503ae 0xc3c1dc42db85aa 0x75e0eb83068e17 0xc6a38fc01b0495) (w 0x126c261431b8a86 0xe6c34147218802 0xe141a9439b873a 0x1abe35784c6873b)))) (q (q (q (w 0x1c8e0a081470d09 0x1b0c225846b090d 0x13ac29882b48e4b 0x854104819c8e4f) (w 0x85605a84e68413 0x3c2394c38106bd 0x72c24540938126 0x14e416740f187d6)) (q (w 0x7e417c41cb8a42 0x1cb62bf84748e57 0x1cbe05a822d04b9 0xf7a398c04102ed) (w 0x1082399c5230aca 0xf843284735828a 0x1cde0a1825e8ca3 0xc2239cc44b0909))) (q (q (w 0xafc2dc473b85ba 0x2e605c82148e7b 0xffa10ac05b01b9 0x65429d473f889a) (w 0x1d06147853b859a 0x107a3a1c4b7098d 0x194a3a2c46f0282 0x149c2b1474789ba)) (q (w 0x15cc22b4749871a 0x5ca3a5c1a30a46 0x137c39d474d8222 0x804275852c8e77) (w 0x1d3e0d184568403 0x3723a8c05501b9 0x6fc1304753809e 0x70412d47558382))))))) (q (q (q (q (q (q (w 0x1d6615387428eaf 0x108239dc10d0e75 0x6fc372475b805a 0xfbc200475d8386) (w 0xe6e1cd83aa8ebf 0x1d6a3b0c2bf0b89 0xfbc1ff475b8056 0x136c26e85f287ff)) (q (w 0x183426f85f48ec7 0x16c1a8460d8ec6 0x114c0d084c48ec7 0x1ace35984c48ecb) (w 0x223b3c37d06a1 0x1a2c3b24769803e 0x5ac12f445388a6 0x1d9621b835682d7))) (q (q (w 0x17123b5c0af0011 0x16e43b6c7610c6a 0xb0c23186528edf 0x1dce26d863a8ee3) (w 0x1dd60f181ed0a51 0xd3a3b8c4db0ee1 0xd9c1db4777862a 0x1de60538367876a)) (q (w 0x1ad23bdc44d0915 0x1c7437986d903ba 0x82c0ce46d9821a 0xe1c1f4420b842e) (w 0x1bce255824e842f 0x130a38ec6d90b2d 0xabc17c477d896a 0x1dae053876a8eff)))) (q (q (q (w 0x10ac21381db02c5 0x1c7e38f824c83b7 0x1e0623083e10c4d 0x6723c1c75d05ed) (w 0x61a3c2c213040e 0x52412d47878082 0x52c12f47898596 0x14a429284ed0172)) (q (w 0xddc1ba841c8f17 0x129a3c7c3e90f1b 0x15ec23947918446 0x7ce0f982f88f27) (w 0x11523cac2ad0989 0x30a2b9c4eb0ae6 0x232002c00509fa 0x1a400444fd86de))) (q (q (w 0x75e16c81d68f2f 0xf023ccc45d0931 0x13740eb479b8166 0x1e7626e86c283af) (w 0x122a3cfc38507d1 0x32407547a18716 0x1e9606280088f47 0x1e9e38682d3060d)) (q (w 0x3b23d4c3370699 0xc723d5c0e70062 0x4e23d6c4e10a86 0x1ec612787af8d76) (w 0x1ece22f81310819 0x223dac38507c9 0xe40b247b781a2 0x2dc05d84f082cb))))) (q (q (q (q (w 0x156c1af858d0f73 0x43410483028f77 0x1b7602b86dc8f7b 0xf0a3dfc3d907cd) (w 0x741da47c1817a 0x8d43b4401d8766 0x35a3b4c253049a 0x1da41dc47c38206)) (q (w 0x1f1e0db81368f8b 0x1f26141810b01cd 0xeda3e5c10b01d9 0x42433f47cd864a) (w 0x42403c80e28cff 0x1f460fb82f68f9f 0x62a02bc05701b5 0xc0a3e9c0670506))) (q (q (w 0xc941dd47d585a6 0xe8c3e647d7815a 0x1f660fc84888f9b 0x102a3ebc3c70fad) (w 0x1f1e256840f0f8e 0x3aa3e6c0a50f99 0x122a3edc0cd00d2 0x9ba3eec4d10896)) (q (w 0x136c26547df85ce 0x11ca22dc4bb08b6 0x56c13547e18392 0x1f96056824e8fc7) (w 0x1f9e09580a3049d 0xbca3f4c07f01d5 0x6d409b4297852e 0x1fae15682f4836b)))) (q (q (q (w 0x97a038c07106a9 0x8cc12547ed8c46 0x80c32d47ef8256 0x1fc623b842c8cb7) (w 0x107421081c90299 0x1fd606a83e88fe7 0x29c05047f786a2 0x32c13640a18746)) (q (w 0x15be2b782408ff3 0x89411480110009 0x61a3fdc241048a 0x1be03781250422) (w 0x47a3fec4690821 0x13b428a80c10e6e 0xcfa3ffc5290a4a 0x14bc25c480186ea))) (q (q (w 0x19ee057867a9007 0x93a376c15f0dd9 0x11dc36148058962 0x112c15184d0900f) (w 0xfac24582f907aa 0x7f60fe838b020a 0xf923eac10b0fa9 0xb4c37743498692)) (q (w 0x1bbe3d3870d0d6a 0x102a386c3250771 0x8dc13347a786c6 0x19d615186749013) (w 0x39c071807f0791 0x203619b86ac9017 0x1b7a407c4a90771 0x40c17c4811840a)))))) (q (q (q (q (q (w 0xa0c03980ec9027 0x201e26d8806902b 0x1cea3e6c3c70f99 0xa043f3473b843e) (w 0x161625d85848fcf 0x160a384c2710e11 0x137c3774583800e 0x114e0cf84528ddf)) (q (w 0x1de23f3c2350fcd 0x1ac2c147798746 0x205e08c864e8b07 0x90a40cc3d706bd) (w 0x86424c481b823a 0x2dc1e1481d88c6 0x1ae240fc3370742 0x1fbc0c4818d03a2))) (q (q (w 0xa4412d46b98256 0x1ac420f4821851e 0x10720e1c1c30382 0x208e1f786b1866e) (w 0xefc1a683970e15 0x209605e80d88e17 0x17742d8871b0bd1 0x20a605b83c0904f)) (q (w 0xefc05b833b0d05 0x8b412f482b8c2a 0x72423a482d817e 0x20c6140880a905f) (w 0x1fb2419c19f0241 0x1ebc3f247ed817a 0x196c18547af815a 0x4a41968020906b)))) (q (q (q (w 0x641b783b8906f 0x1cc33d84b1106e 0x18b400cc27f015a 0x2403386788cf7) (w 0x6413f80ad0fce 0x55435a47e78cf6 0x19c07182fd0306 0x2b412782350012)) (q (w 0x19e241bc01904fe 0x19e633d827f015a 0x1d7a41cc47b0859 0x1d842e185c1089a) (w 0xd0c26f88390b7e 0x5ec03382d30616 0x196c33c80df0302 0x1f9c41b81110d6a))) (q (q (w 0x9fc15e82b70cf6 0x80c3ea40df878e 0x2b406f82530246 0x324071467984fe) (w 0x8cc33c819c8cf7 0x9fc1298123049a 0x60a06fc0ad01be 0x1a2c378467982aa)) (q (w 0x643e980088d17 0xbf40bf80ec8de3 0x5fc3bc86f082ff 0x5fe056827f01be) (w 0x19c32d86790339 0xaf415b82350012 0x9fc0568253049e 0x5ec3e546798032))))) (q (q (q (q (w 0x19e406f827f015a 0x2408587aa82f7 0x9fc056824d046a 0x1f2a00cc0df0032) (w 0x5ec00c817f0302 0x9fc05680df0cf2 0x37e370842e8033 0x5ee1c583870bf5)) (q (w 0x5fe0df81c90911 0xcfa038c32700e1 0x89c12041818aaa 0x1b8625683b88cf3) (w 0x167e2fe83870b3d 0x124e0db81ad0925 0x53227ac4e109e9 0x12220a6c5250a36))) (q (q (w 0xf4440146f1870a 0x129a1cdc4a70736 0xcd41a6455d8aba 0x128c20f476186fa) (w 0x1f2e0a2825f0ef3 0x1aa23e9c1190485 0x54c34847d584e6 0xb92348c26d0b0e)) (q (w 0xeea3f3c0a904ea 0x200e19380ab078e 0x20de11280bd04b9 0x10a241cc3dd0755) (w 0x12c4380483b8862 0x20fe02d8824907b 0x15462ad8551067d 0x5d2420c1450df1)))) (q (q (q (w 0x114427f4843828a 0x99c0b28268908b 0x1e8622687a082cb 0x602423c2a90c2d) (w 0x12943e0418189e2 0xe8425347c184be 0x212e05f83c09093 0x1ebe11882750f5d)) (q (w 0x213628c81a50a41 0x1c8a3fcc27b0ff1 0x5da427c2270452 0x13d402f4851822e) (w 0xcf406086fa89eb 0x214e08182f68df7 0x5da28ac5150a49 0x11bc27f485580b6))) (q (q (w 0x113408c875e90af 0xcdc3fb83c490b3 0x13b428e47f7870a 0x444122451d8fe6) (w 0x21761ec83e490b7 0x5da42fc227047d 0x1c4a430c11503da 0x19e20a3c147067a)) (q (w 0x16c1a946798552 0x14940a184e686a7 0x218e0fc82f28287 0x1ca2432c0bd0c29) (w 0x219e1f383e907b2 0x21a625b82a90989 0x1492435c1a109fd 0x40c3f544f989f2)))))))) (q (q (q (q (q (q (q (w 0xa401387c08fd7 0x148428c47c1817a 0x21be16382f490db 0xaca436c86d029d) (w 0x1222298c4eb0a62 0x3042734871839a 0x1bee0a586fa90e7 0x21d60e281cd083d)) (q (w 0x60a43bc0ab01d1 0x6ac24548798222 0x1f4608287d090f7 0xcfc43ec3790911) (w 0x2ec272854f1002 0xe6430a83bf016e 0x11405d80d890ff 0xa401781749103))) (q (q (w 0x440bb4883867e 0x220c400887c910b 0xefc01684f10aaa 0x185405f83990c2a) (w 0x220e06084f090fb 0x1ee4278833d0785 0xa5414882f2910f 0x1f7c2db4889845e)) (q (w 0x1c4c1bc84729117 0x1d3c3af81690dca 0x1d3e3ae85790b02 0xf44253475d910e) (w 0x223e1cc882a911b 0xc5c3ae80b70c29 0x223a3aec399075a 0xeac0a3875d07b6)))) (q (q (q (w 0x51e1cc83ad062e 0xa3c15a818f059d 0xf6e081885305f2 0xfa43aec801077d) (w 0xf7418883db028e 0x14e43dc85550756 0x2dc276853509ca 0xc5c08180d70176)) (q (w 0x20620a3c399075a 0x51c0fc887f0c22 0xeac08180d70f72 0xe641d683170622) (w 0x201a0a3c5b30476 0xf5c2ad43db85ce 0xfa41df83e706ea 0x21940a345358732))) (q (q (w 0x16dc16f85b8828f 0x134439c85f2900f 0x201a39cc4bb0ee6 0x51e30a80b3028e) (w 0x5cc0bb81bf02a1 0x51e43281468ee7 0x129c0908191045d 0x146428b83d10ee6)) (q (w 0x155c02d83350f76 0x1ee43d684e509da 0xefc05d80b7017a 0x10cc09e842a845f) (w 0x3c00885eb02e6 0x17c41f9822f0626 0x17bc1cc83bf0666 0x5cc09e87de90ff))))) (q (q (q (q (w 0xcdc3d6800f0022 0x8ec2ef823110fe 0x2ec05b80bd0166 0xeac1d683bf0c2a) (w 0x8c4445487f8732 0x440b9813d0b6e 0x222e19b87ad001e 0x222c11781030ea5)) (q (w 0x2cc1cc83bf0476 0x8be05d80b7017a 0x21fa3a9c4b70989 0xe641d583ad045e) (w 0x63c0a8422f8c2a 0x1dcc419812102ea 0x51e0a3822e8243 0x1dca117c2eb100d))) (q (q (w 0x2cc11748078a3e 0x51e0a38615017a 0x48243fc4b9094d 0x139427685190a2e) (w 0x5cc41981749117 0x51e0a385b29067 0x223e007834b0f59 0x1dca448c00f01b9)) (q (w 0x146441583750fea 0x4643dc84e51032 0x2ec05b80bd062e 0xf5c1d683bf0c2a) (w 0xd7a3fac3990756 0x2dc3dc87ad066a 0x6fc29848938176 0x5cc0bb82270342)))) (q (q (q (w 0x224c0088243048a 0x1fd444780dd0206 0xeac1d683d707ba 0xefc05b80bb0b6a) (w 0x51e0a383990c2a 0x14c6155811b0489 0x1d3a0a3c1470b65 0x13b4278888903f2)) (q (w 0x1d3e1f784a7012a 0x63c0e282b505e5 0x7dc0b881510326 0x13ec1fd877300be) (w 0x155425385330a3e 0x60419f80950a9e 0x1b0a0c0c02d0e9e 0x16820c7c47b05d2))) (q (q (w 0x5a43724193828e 0x7e43a584730ebe 0x16dc13a8710856b 0x144c28d8120867f) (w 0x20ca239c5230ab6 0x482299c4a704ae 0xfc42ab85130a3e 0x129c1e884728243)) (q (w 0x25644580950242 0x155c28b83d10a65 0x11ce27780c28243 0x1d4a277c4330fe1) (w 0x440b94533854e 0x223c19b81450f5a 0xc4c19a86828a9f 0x13c427681208aaf)))))) (q (q (q (q (q (w 0x223c1cc83130aae 0x48601680bf0a9e 0x16d2341c2790e31 0xfcc215422f845e) (w 0x50427f46c38866 0x15fc15a41418676 0xad60f1852f0aa2 0x179a19fc771067d)) (q (w 0xcfe413833f0e36 0xa4c14b45e783f2 0x60629781810972 0xdd41bc87d9067d) (w 0x2cc2dc85e70302 0x17d439e8738852f 0x126c0b48400867f 0xbc4115829904b6))) (q (q (w 0x129a0b4c77505de 0x14a417982998526 0x4fc12c825707f6 0x115c0b4817502ee) (w 0x41427a816990c2 0x24c19f85350fb2 0x2064282837506f2 0x13c427384ed0af2)) (q (w 0xb41ea8297017e 0xf5c30a8399077e 0x95e188831707ba 0x1ec1ca87650bb1) (w 0xad42c885db0c22 0xa5e19981f703f2 0x17643ec83db0bb5 0x604308837506f2)))) (q (q (q (w 0x5a20c0c5dd0b9e 0x24c082805f10fa 0x141429a84f70c22 0x139427685791032) (w 0x60405f84f109ce 0x95c2e8869f052e 0xfdc18b83110326 0xefc016830f028e)) (q (w 0xf741eb86150732 0x140400180c28127 0x252061c8190d12 0xc4c19a834b0242) (w 0x25601683990c1e 0x2212061c3d70185 0x1c6c2db4121801e 0x136c31b85be82d3))) (q (q (w 0x17ec36186088303 0x13bc30542578c0a 0x95c0c086070bfa 0xde40b987d9027a) (w 0x1eb42a8801106ea 0x5a405f854f111e 0xf5c016833307aa 0x18bc205418187ba)) (q (w 0x17643ec83f30866 0x175c308837506f2 0x30c001854e84af 0x174c12b86890aa2) (w 0x2542d085b90302 0xb418781470126 0xf5c30a8399077e 0x9e4339409387ba))))) (q (q (q (q (w 0xf543b685b4812b 0xeac1d6809307ba 0xb540ce40938732 0x11cc3ba418185a2) (w 0xa5e21b87f084af 0x121215ac5190ee5 0x12177c37506f2 0x7942924313805a)) (q (w 0x44c155824483cb 0x44c0d08244867f 0x11ce17085408697 0xbec12281ab08ad) (w 0x146c3b944578232 0x5060b985250282 0x12e6308860f0d11 0x13be21884770e2d))) (q (q (w 0x1601681170009 0xc4c007825702ed 0xb40028243044e 0xcdc2978558800b) (w 0x14bc43f4257866a 0x39a189c33504ae 0x79c292450184f2 0x7bc0f2450583e2)) (q (w 0x6fc27a817283cb 0x796273852503ca 0x5c20f7c2a910bd 0x12122a0c72303ca) (w 0x147c0a8454f8836 0x173e19a833706be 0x2232117c22f0b71 0xeb408c85570ab2)))) (q (q (q (w 0xe64112864f0756 0x1eb41d645d7866e 0xf44149855e8bb3 0x177608b864e8abf) (w 0xe6440b85d70bb1 0x30405f85dd09da 0xd261a483a88baf 0x8a418982990481)) (q (w 0xeb41cc82570aae 0xd2412bc39907ae 0xe6430a83bf005a 0xa641ee83488533) (w 0x157214cc399077e 0x150c2a482a507e2 0x8a4308831d0482 0xb400280c30006))) (q (q (w 0xf5c30a8399077e 0xe641df86150bae 0x223c42840058532 0x12e42ac43138f5a) (w 0x14dc1598293094e 0x90c2a6854b0226 0xc114831d0482 0x89c0df81408007)) (q (w 0x17741a5824302e6 0x1eb44478313022e 0xefc01680050006 0xf5c14c86150732) (w 0xe641d58399075a 0x24c1cc8839028e 0x20040bf84568007 0x7942aa85790d1e))))))) (q (q (q (q (q (q (w 0x13c427685410a52 0xc440d58229044e 0x90c12283dd062e 0x4641d583ad05f6) (w 0xe6430a83bf005a 0x94a001c003028e 0xc049400584fe 0x24e19c85568007)) (q (w 0x10440a0c0170369 0x6d626e85b8828f 0x20ea0f2c0bf0785 0x108a149c3f308ee) (w 0x10c42054299828a 0xc4e0fc848a8567 0x122a159c3f30565 0xc76242847503ce))) (q (q (w 0x14a21a4c25902e1 0x59c001434b8596 0x1c8437484c88007 0x127c26243a9889a) (w 0x16e4086858e88af 0x14de00185b28973 0xc1c186820f05a5 0x10e02183508a83)) (q (w 0x104a0f5c1eb020d 0x152621f812708be 0x14922acc2e70d21 0x196a0f5c51103d6) (w 0x42c33185410572 0x15e614184dd0abb 0xb0415c82d31069 0x196a2a0c4dd0a82)))) (q (q (q (w 0xb46186830705a2 0xae438a865b05b5 0x3e415042b985a2 0x3e6348819d046e) (w 0x8fa168c75b0fe5 0xaac29442db893e 0x33c00445d7854a 0x179e084858e8bbb)) (q (w 0xbd22fac4c1090d 0x33433345fb854e 0x904152839a8c0f 0xc5c1f784e70452) (w 0x15042f4439b875a 0x4ac3ea46098bbe 0xf741ea876e8c5f 0xeb231bc6290b6a))) (q (q (w 0x199e1cc87b91122 0x199c1f483751031 0xefc2d081030ccf 0xe6431486370c2a) (w 0x80c10780f88c6f 0xfa207cc2d9060a 0x1ee441585551002 0x155c07f80dd001e)) (q (w 0x2dc1cc83bf0176 0x15062a085c48aaf 0x90c2f880111055 0x1934320822302b6) (w 0xeb42ab86090a82 0x168430a80b30176 0xf741eb81930732 0x16da2a0c6370c52))))) (q (q (q (q (w 0x20ac2f8455784ee 0xe64322843b062e 0x4042ca46098bd6 0xd64020807d01ba) (w 0xccc2ab85eb0c12 0xeb41df830f0126 0x169430a80bb016e 0xe6431483d70a82)) (q (w 0xe9c1e581930006 0x64e18882568127 0x168408186670755 0xe640498615077e) (w 0x24c43285a08127 0x95e1c585948127 0x13c41fd855f094d 0x185c1d680110bb2))) (q (q (w 0x64c1d643118c9e 0xf742bc85c48327 0xd6604985370c52 0x1a1c3c284790929) (w 0x132c26683610576 0x64a1d5c4bb08c2 0xc420c9c3dd0732 0xd642dc4311844a)) (q (w 0xb0c09187d486b3 0x16dc2da83cb8e22 0x2cc33585c50b66 0x554044803e87f7) (w 0x55626d83aa8113 0xc5c2df84410d71 0x1704308881909e2 0x214343803f02ba)))) (q (q (q (w 0xeb400483c90112 0x1e405180a901d6 0x7f42f3858f1062 0x16d414081550b86) (w 0x2fc2e284bb0b66 0x2cc00183a707f6 0xe641df802d0666 0xd6431483dd0c2a)) (q (w 0xf742e2403f8126 0xe6c06140898c52 0x12241bc85510ab6 0xb41f187fb05e2) (w 0x28e1d683dd07ae 0x634061c1b309a5 0x136c221821308c6 0x11041cd85be82ab))) (q (q (w 0xdec1ba83570aa2 0x170c05183e90a6a 0xeb42ac830f02aa 0x2cc00185b70cde) (w 0xf741eb83d50666 0x64c2dd807f0112 0xe641df8615005a 0x34c1ac8629007e)) (q (w 0xc42001c5370126 0xfc0c98003017e 0xefc016862907ba 0x1702001c3990c2a) (w 0x11bc244403f866e 0xb2c0f482f68113 0x1f8c25785748127 0x19c33d40a38876)))))) (q (q (q (q (q (w 0x5760cf82f882ab 0x28a0c9c2e10ff1 0x2cc3ef40a38ce2 0xdc401041b381ae) (w 0x1c0c35f819c8623 0x6340e886870fde 0x10320e8c12b0312 0x195a18bc40f06d2)) (q (w 0xd6612682530466 0xdc62458377090d 0xdde22e83230825 0x110409683290825) (w 0xc4609683290622 0x1d021ccc6e70011 0x20dc1cdc25f038a 0xeb63ae83e48757))) (q (q (w 0xf5e020833306ad 0x1a121fdc0c704d5 0x8440c1414b8296 0x64e03c8193024e) (w 0xd2a230c515023d 0x12c3dc434b8592 0xae425d80f88097 0x199412040f984ee)) (q (w 0x53e426814e8573 0x1a6a231c3870e0d 0x4043a844958202 0x91433a82fa8997) (w 0xca409a840e899b 0x134e141855c8653 0x10a228ac47b0f39 0xb4c28a453588f6)))) (q (q (q (w 0x14d2160c7150582 0x1b7a28ac19d0d56 0x41402f4535841a 0xb8e171863e8a6f) (w 0x3aa2a0c38307d1 0x11406d45518196 0x36e11384fe808b 0x30e23380c30d7d)) (q (w 0x215a2abc47b0dd9 0x44c11f455988da 0xa8404f83a4847f 0x5d204fc23709e6) (w 0x8c43f342a18092 0x157e13d86068abb 0xc421bbc43d06ed 0x9ec0c9431180ee))) (q (q (w 0x70e0a481c28327 0x173a07cc4dd01f1 0x9e40eb45798672 0x176635084748b9f) (w 0x1682303c1170485 0xe142e146098206 0x7d40f4852a8c2b 0xd66343835883eb)) (q (w 0x9ba314c4af04d1 0xa94120463785c2 0x133608c84cc8c7f 0x15ba326c2290485) (w 0x14c62988245023a 0x14bc40083cf077d 0xb0431a43cf8aa6 0xf6e1ed86028aa7))))) (q (q (q (q (w 0x91232bc3d507cd 0x18ea0b7c2f902de 0x37432b816f0546 0xe5440e847282df) (w 0x132c06b85910166 0x174c0b785db086e 0x133a0b7c21502de 0x2cc13484ab0cae)) (q (w 0xa8c42980d7058e 0x16dc0b781f905f2 0x12ec2be862682df 0x11cc1f383d50afb) (w 0x5bc2e480d70166 0x30a0b7c2eb0516 0x17bc23983f30866 0x17ac06b80b3099a))) (q (q (w 0x154c10a85d10516 0x30e0b783e707aa 0x172c1f383d50aa5 0x30e2db816f0186) (w 0x154c00183e10b79 0x16fa061c0c30d82 0x112c23385b505f6 0x174439585da82df)) (q (w 0x134415184db0482 0x9a411184ab02de 0x30c32b847305ce 0x16cc14580d70166) (w 0x5be2db80c309ba 0xf941d6839f0e51 0x30c26e86c084d3 0x57c0ce40c382de)))) (q (q (q (w 0x30e06185a082df 0x16f21d6c1170ee5 0x10cc34044678006 0x74c0ce447387e6) (w 0x88c15c83e683a7 0x35c05984bb0fbe 0xc2ea85ed0206 0x3740f087868573)) (q (w 0xdb426744ab85f2 0x6ca267c4bb0ca6 0xf842be819d046e 0x56c15c8103031e) (w 0x216c25542b98b72 0x8440fe85988957 0x90c28a8111030e 0x1f7c11184af046e))) (q (q (w 0xf6e25d815b07b6 0x61c0d883e109a1 0x8dc12185150222 0x12ec0ad8223095e) (w 0x12aa0d8c15b0fbe 0x1041ed81b10546 0x40c06b80dd0166 0xd9a0d8c00302b6)) (q (w 0x240588341079a 0x14540fe859100de 0x12c411b82390aea 0x175425d815b095e) (w 0x1a8c3ef85db0006 0x56c26d81b10206 0x3c2037c0c30572 0x61c0f0821104ae))))))))) (q (q (q (q (q (q (q (q (w 0x8dc12185150222 0x1043ef8223095e 0x183406b80dd0166 0x1b040ad84bb097e) (w 0x88c36081b281e3 0x174407882a30482 0x30c0ad82b900de 0x3c6081879e80df)) (q (w 0x13420c3c6030bee 0xa8c1f083b306d2 0x1f7c11184b10482 0x2cc3e141b18976) (w 0x174a0d8c15b0362 0x61c0d885db01e2 0x14c2078c003079a 0x10e407841878bae))) (q (q (w 0x1be03780c30876 0x47440d83150cd1 0x16341cf855a81e3 0x1bc2dc41b18782) (w 0x1bc16080f880df 0x1be2d085b70186 0x30e15182f10fb9 0xa3c0e28047029d)) (q (w 0x97412f88250c2e 0x3e605e82250c9e 0x17440a7c0bd0f85 0x59c20a80f90367) (w 0x62421d85ea81f3 0x185c09e804105da 0x20dc12f882501ae 0x2f4112864f0222)))) (q (q (q (w 0x95414380f90366 0xa3c43640f980de 0x185c0e287c1034a 0x193c41b825f104a) (w 0x154a0d9c0bd044a 0x3e40d985d507c2 0x1bc20a800302ce 0x193c0b581b281f3)) (q (w 0x1b6a0b5c0bd044a 0x53c2e884dd0582 0x5ac2e380550b22 0xa2441280d701fe) (w 0x2f412a841501f2 0x574122405580de 0x1542d0406f8556 0x97c01783c480ab))) (q (q (w 0x139415a40f98182 0x5ae2a1831e82bb 0x1ffa022c0bb0089 0x88e11281190226) (w 0xf02021c3890085 0xe844254257873e 0xf140158698850f 0x232144c3390092)) (q (w 0x30439b408d810a 0x55614181548183 0x190215ac1190489 0x51437542b98196) (w 0xbc605e84948583 0x8021edc4a50c1d 0x2b430c4201837e 0x12ae1cf860e892b))))) (q (q (q (q (w 0x2c228ac3c70ca1 0x2f41e240b18132 0x3941d187968a63 0x18b41e38803076a) (w 0x200c3d745539006 0x836106819c8aeb 0x16cc2da84cd0b7d 0x18d22bec3e10e7a)) (q (w 0x163a2c6c5b907c2 0x15f42c645918202 0xe5c38783548afb 0x145628a83c700f6) (w 0x7e430282b50bb5 0xbe436785b28b1b 0x16663c0857d0546 0x1c9430284cd0bb5))) (q (q (w 0x163417982c70c4e 0x21042dd44cd8546 0x2b40b485c10aa6 0x16fc2d0819d031e) (w 0x16cc26682c30576 0x15f42cc80ff0206 0x5a626783e10f02 0x16d20c7c7810b85)) (q (w 0x119431342bb8e7a 0xd6a0b4c16907c2 0xc2a03dc3c700f6 0x20f2087c10f04f2) (w 0xeca161c495078e 0x72a185c325078e 0x2b41dc4495839a 0x14c18a839c899b)))) (q (q (q (w 0x6d60da8168899f 0x220a2bec04f0f71 0x188c07c458d850e 0x163614384f10b1a) (w 0x1666236833b0c65 0x5c20b4c4db02d1 0xa540a884a707f2 0x1604290851f0b1a)) (q (w 0x133c19b84750af6 0x7341df83c1005a 0x154c2dd4151889e 0xad41fcc659052b) (w 0x1f6418982f302a2 0xf442e181f90186 0xc25f8733073e 0xf541f480ff0976))) (q (q (w 0xf3c396415187ca 0xbec39381150ebe 0xb42258487039a 0xa3c1df83c109a2) (w 0x1cac17b839f0546 0x12fc1ea83e30e66 0xf3e1c281f90006 0xa8c268844b05f5)) (q (w 0x12ec00183f9056a 0xe2c2f383e107f3 0x5a40a885c3070a 0x13c20a8c5b3036a) (w 0xa2426783bf0742 0x170c3ec83f906f2 0x3fc1ea83df0ad2 0xc25f83e907ca)))))) (q (q (q (q (q (w 0xe042e1428986ba 0x16cc0b481510512 0x5a42e14151836a 0xf9c1e783e88513) (w 0x16cc0a882890c12 0xfa21bcc1b50976 0xde42e183810c12 0x16fc0b48151036a)) (q (w 0x5a630a83e882a3 0x10cc088873106ad 0x111a1bcc32508e6 0x444208841307e6) (w 0x122c0bb830f0896 0xd1c0fd80590e0e 0xfe61c88514879f 0xcdc25082d10789))) (q (q (w 0x1e5c1aa44478c1e 0xc2c1cb83bf0666 0xfa41ea837b1006 0x1f341e3832507ce) (w 0xa243cf85ba889f 0x17a227c151089e 0x5c400681a509f2 0xde42d7841b02ea)) (q (w 0x4a02fc3330b52 0xc640d481a5009e 0x14e42a2852109ca 0x17c05b80bd059e) (w 0x112c0168487039a 0xe7c26883c1077e 0xbdc39982a3051e 0x12ec2d981f90e56)))) (q (q (q (w 0xa243cf838b0702 0xf9c1f483d506f6 0x5441fb8003097e 0x1382009c44f036a) (w 0xd4400783a10092 0xcd43b08565077e 0x22016c73307be 0xd24167404980da)) (q (w 0x14fc22c8191034e 0x11d42bd85810ada 0xe7c0e683c10c1e 0x30c01682f306ba) (w 0x1bc41f2831307aa 0x7e400184bf070a 0x163c19283f8805b 0x12ec01681050b76))) (q (q (w 0x6d400985b30512 0x40c2d0815107ee 0x134c009c1b50026 0xa041ac402d89ba) (w 0x54626d878080bf 0xe7c28c856707bd 0x1fa20c8c60f088e 0x9ec06585bb078e)) (q (w 0x5440b441a98b6e 0xa2601685b8836b 0x13b4047834b0d49 0x16fc2c7811d010a) (w 0xa54052864f0012 0x179c2dd807f1006 0x185c15585c30716 0x544009822501f2))))) (q (q (q (q (w 0xf9c1ea83e906f6 0x3e614481b5050e 0x174c03c881100bd 0xe2c2f385530b2e) (w 0x6d407c86590b86 0xdec0a880130006 0x17e1f383d507d2 0xc3c10888790805)) (q (w 0x5642af83b305c2 0x17c4004867707de 0x165407480a3014a 0x1fc401838b0cfa) (w 0x17ac32385df0be6 0x28e0b3864b0bde 0xf1c03f866f01d1 0xe7c1e080b30b76))) (q (q (w 0x170207cc1670e66 0x16fc11d858307fe 0xbdc18784830cb2 0xf1c33b82c70766) (w 0x16ec337855f019a 0x2ac05280090b6e 0x59c2e1838101f2 0x3e61f383d507d2)) (q (w 0x28a108c0cb0f9d 0xf5402f81b501f2 0xc25f83e907ce 0x17e0a8802d0026) (w 0x30a051c3350361 0xf941ea86170976 0x22c1b2808e8187 0x21c10280790117)))) (q (q (q (w 0x16d414083590b1e 0x170c1c280ff0186 0xa24082801302a2 0x30c32c40f980be) (w 0x170c1c2828901f2 0x3e602f81510006 0x163a0d8c66d0025 0x4140dac5b70422)) (q (w 0x19020d8c0130362 0x16dc3378159019a 0x6c405580a50012 0x4c0b380f90b72) (w 0x18b207cc05f005a 0xf041cb83b7064e 0xf1c03f80e50166 0x9a20d8c0130b76))) (q (q (w 0x61c0bf878907c6 0x1634276868d0aaa 0x185c011881b05da 0x196400485bf044a) (w 0x16e40d880ab014a 0xb400182870b86 0x3e402f80ff02a2 0x17c07f80f90352)) (q (w 0xf5422d802d8026 0x17e3cf85c307ce 0x3e601683e108b5 0x3e42e183850185) (w 0x742061c05f0512 0x170403c8281086a 0x1c2c19b858f0b6a 0x170c1c283e507aa))))))) (q (q (q (q (q (q (w 0xa2408280c30cb2 0x4c001805f01f2 0x173c2dc405f805a 0x3e40b480ff0b6e) (w 0x294353407980be 0x163c0da81930156 0x4140b385b70cde 0x17c07c816900f2)) (q (w 0xd6a02fc02d0026 0xc941e3807f0882 0x30e1bd85bb00f3 0x18c207cc01307d2) (w 0x1f3403f88030c56 0x5a614185bb078e 0x30e1ea80c307c9 0x16ec2c7839100f1))) (q (q (w 0x30c0b485b9020a 0x17c016801301f2 0x17e05f8872805b 0x1be429381c90f25) (w 0x3c18f40c39046 0x79207cc351069a 0x17427b84e50742 0x1bec1a68351001e)) (q (w 0xa042da405d866e 0x61e19b853082d3 0x63e25f860d031d 0x43403e88110e29) (w 0x112c2a741938c6a 0x6a626e86270b82 0x6a42f8833b0e65 0xc25f83e507aa)))) (q (q (q (w 0xb3414786168353 0xe7c0d487290a7e 0x8ec02a83c50782 0x2f412f81c5031e) (w 0xb42d08837044a 0xc2410d858e831f 0xaec2dc82dd09ba 0x168430f80ff0202)) (q (w 0x63e0168013031e 0x53c0d4c02d0b41 0x1e44137418f831e 0xd5a0d8c13d0832) (w 0x1d7a0dac441064a 0x120423f82f9047a 0x5460a885c283a3 0x17842ef81930b25))) (q (q (w 0x16e413b81d68327 0xe2c0c984b903af 0xdec1ea81510f3e 0x63c00983e907ce) (w 0xefc1cf87328327 0x8460c785b683cb 0xfbc37281d1094d 0x6d403e858e83a3)) (q (w 0x6c42dd81d10b7e 0xef4173873307a2 0x4c00184bf0666 0xe0425d81fd06f6) (w 0x8441c081e50166 0xfa41f3819101ae 0x4c0b3818f0352 0x64c0a884bf0006))))) (q (q (q (q (w 0xb402a85c10b6a 0x84413983ca805b 0x4c01680d70166 0x3c202402d8352) (w 0x75c009400f801a 0x6a4016810301fe 0x5e413740138422 0x1f1a016c4af0c52)) (q (w 0x34413741518156 0x5e6028877681a3 0x2ee05d833d0789 0x14720c7c3a11051) (w 0x18fa0c8c337103e 0x28c1e24193844e 0x3460b080d08147 0x21da0d4c105042d))) (q (q (w 0x2bc17241b180ea 0x74608286d0836b 0x50a0ebc00d02e1 0x5441d94143827e) (w 0x12841df41518776 0x113424341e58f1a 0x84601e826e83fb 0x5be1f9816f085d)) (q (w 0x1e9210bc4ad085d 0x314024422780ea 0x39c3d582270b2e 0xf4149404981da) (w 0xac411f40c589de 0x8f622584c8844f 0xd7a11fc0f50589 0xc2f1426987b2)))) (q (q (q (w 0xa261c483ce8503 0x8ec15186590499 0x12dc25a8844852b 0xb1e2ac84848577) (w 0x4543af81a302e1 0xb3e15682f2822b 0x1322172c1f903f9 0xc3c1fe83bb07aa)) (q (w 0xc2619a83c485db 0xbea189c3d90ef9 0x46c16d42fb889a 0xee208dc29f0562) (w 0xefa18cc3d50ed6 0xe8c14e433d873e 0x2ac1db429d8142 0xb7c01c86fc8157))) (q (q (w 0x93201cc23104e2 0x21d43c14349815a 0x11c0c8435987de 0x7e40b8419180a2) (w 0xb3e0fc82ce86bb 0x68e0d581a305f1 0x1961a0806506ad 0x2aa1a0c39b04b9)) (q (w 0x1b8c26c40ab864e 0xc7631c831c86cb 0x122a1bcc22b0285 0xf40be438983e2) (w 0x1e620bec4270852 0x1174159438f871e 0x14402384e68723 0x13bc06283428767)))))) (q (q (q (q (q (w 0xace22f82b2876f 0x1cfa1dec54701f1 0x1d43cb43cb87de 0x236030808c87a3) (w 0x15a1efc1a50809 0xecc2ad40578202 0xa0c085880a87f3 0x7961ba81e48507)) (q (w 0x6be14d81af03a5 0xdca0e9c65f01b9 0x12841684147828e 0x27a168c3c5077e) (w 0x774137437585c2 0xff60af86ed03bb 0xfcc137829b06e9 0xe8c25481990462))) (q (q (w 0x98c1264375813a 0xc5a131c2310536 0xfcc04f86130492 0x27604e83a30952) (w 0x26c04e826306e9 0x27434b84b2813b 0x6640cd83f30462 0x27e0988316813b)) (q (w 0x2741f9815f033a 0x9bc26b84b28333 0x10a411880990136 0x94204dc3f30332) (w 0x666098840d0372 0x6640ce80cf07f9 0x8c41f9809d0136 0x27619483428137)))) (q (q (q (w 0x2409a832f081d 0x26c1f9842902c2 0x1a5c1d284b28493 0x98e04d823107e6) (w 0x27e13183f3013d 0x10ac01d809d0011 0xfcc04f815f07fa 0x2204ec09b0462)) (q (w 0x27e00481350d8e 0x4c40cc83b1081d 0x9bc26b82e10966 0x27c0b0842b0076) (w 0x27404d823107e6 0x10c42e1409b8492 0x9c437e409d8136 0xe7c1e141618462))) (q (q (w 0x150c2a685230f72 0x1d8c008831f06fe 0x6660fc869d10aa 0x16ac0cc81610bd9) (w 0x19f413542498666 0x17dc124855d04ea 0x10cc11883f70b9a 0x92604d8425086a)) (q (w 0x157413a83fb0731 0xc12442638462 0x92400186028493 0x1682124c09b0862) (w 0xfdc2d985bb0332 0x98c19984350866 0x9241d3809b084a 0x443b94199813a))))) (q (q (q (q (w 0x14642a1831f0002 0xdfc19e85270a46 0x17ac02d869d0ec6 0x2740cc85a70b96) (w 0x10541fb825502c2 0x98c19984350866 0x9241d3809b084a 0x5bc0af81dc813b)) (q (w 0x27604e8231033a 0x9440dc832b0821 0x8c414e809d0262 0x27606783f3014e) (w 0x10441b683cd0775 0x1ff2067c32b07e6 0xb84068415f8262 0xcac0af81618462))) (q (q (w 0x4d4067416f87e6 0x10cc0b780090aba 0x2204dc09d0136 0x27404d80af02c2) (w 0x26e1f9832b02be 0x119a04ec4350b65 0x5041b9409b8136 0x5061e381b0819f)) (q (w 0x1b120afc3250565 0xc0a013c029004e 0x18ca014c10b04fe 0x5520b0c7130fc2) (w 0x10f41c741558216 0x6663eb857482df 0xa220c8c05b0321 0x33c1bb41b182ce)))) (q (q (q (w 0xc8c1c840cf88ba 0x77617088088373 0x926138818104cd 0x2052128c75702e1) (w 0xa3c12e42898152 0x2a4002428f8522 0xa4605e83c08153 0xa6e00180130c01)) (q (w 0x16f414ec0130b89 0xc5e08185368567 0xcbe0e281cd0845 0xd1219ec31f069d) (w 0x940134373886e 0x35c2be80dc804b 0x7b60f6877e804f 0xefa18dc5230635))) (q (q (w 0xc4c39442ef85de 0xcd43b34375889a 0x83610c820c871f 0xefa1c8c37d07d1) (w 0x1a5c2794399872e 0xe8c38643a5833a 0xe2622883888763 0x22a1c0c38107c9)) (q (w 0x1922045c08500c2 0x4fc128436386c6 0x16d413f86ee84a3 0xf0e35a85b48777) (w 0x1e2a1fdc2bf0b69 0x10c43d943fd816a 0x16142da43ff87e6 0x8b611683788807)))))))) (q (q (q (q (q (q (q (w 0xde611882750fc9 0xb32202c0690f45 0xcec297853d108e 0x20dc1e083c5073e) (w 0x89405e825f0292 0x10661548742859b 0x189412f81c50295 0x5543d2414b844a)) (q (w 0x1409482838506 0x1d1c1b6863c8837 0x9c42da42bf857e 0x109611488488847) (w 0xf601e803306a9 0x9b2213c7090b69 0x912215c0330062 0x132c2c741a7834e))) (q (q (w 0xf761ee85bc885f 0x9c437780fb05bd 0x1e52138c5b50b86 0xabc2954435893e) (w 0x10d621a8240888f 0x219a16ac2d50ded 0x1134345444f804e 0x116e16485fa88b3)) (q (w 0x98223fc2cb0bb1 0x85a116c25d045a 0xbb422c42178066 0x23212ec44d0d66) (w 0x1e842c7408d8212 0x1672176c5c30b7e 0x4f43f8417b82f6 0x5ae291816a8907)))) (q (q (q (w 0x16d21aec14506b9 0x1d5443843198632 0x12a638f85b4894f 0x54225cc05101b1) (w 0x10920a8c3c7064a 0x207c1fc4425896e 0x8d611a85b487f3 0x70403780db0481)) (q (w 0x16d206dc2f505f2 0x67c16d427f84fe 0xaac0d182f90f2a 0x68e36080d6833f) (w 0x16d2097c12f0b69 0x92c2da41238246 0x93e12785b48497 0x16d2126c24d0b69))) (q (q (w 0xaf42da42ab856e 0x2b605685b4856f 0x16d2129c2530b69 0x2bc2da40a7814e) (w 0x9f613e85b4815f 0x16d2094c1290b69 0x9d42da427384e6 0x8c611885b484eb)) (q (w 0x16d2123c2470b69 0x4ac2da42338466 0x4c609885b48257 0xa2a09ac1350b69) (w 0x8ec142428b8476 0x4de11d8136850b 0x16d209dc23b0275 0x7642da42bd8d52))))) (q (q (q (q (w 0xb6e16f85b483b3 0x16d216fc71b0b69 0x1aec2da42f58e02 0x12ee38285b4896f) (w 0x16d2267c76b0b69 0x1c742da44d18db2 0x135e3eb85b489a7 0x16d226dc7c50b69)) (q (w 0x1f942da44dd8ed2 0x28605085b489cb 0x16d200cc0190b69 0xea42da44ef8aba) (w 0x13ce31785b48753 0x16d2194c3290b69 0xb0c2da41998332 0xa5614a85b48587))) (q (q (w 0x2c202ac23b00a9 0x142da40b18476 0xd261a485b4800b 0x16d2266c4cd0b69) (w 0x19842da44f78f62 0xe601c85b489f3 0x33a014c0290b69 0x27c2da40cf8476)) (q (w 0x14563d985b4813f 0x16d20a3c23b028d 0x6d42da426384c6 0x26e04d85b4836b) (w 0x16d2124c2490b69 0x1bcc2da42898512 0x147e40285b48a3b 0x16d2054c0a90b69)))) (q (q (q (w 0x106c2da437986f2 0xffe1ff85b48837 0x54215fc2bf0b69 0x7ec0bb41518476) (w 0x6c623e81b08477 0x12ce25e82330965 0x104225ec2a308b1 0x12c412383b906da)) (q (w 0xa9c22342478656 0x50c15084ec888f 0x7600e80b08287 0x51412d84a30e69) (w 0x117421e840a8163 0xe8c1b3425b8646 0x7240e6868c8543 0x12260f384890647))) (q (q (w 0x821b2c51d06c9 0x4ce09984110376 0x170c2e0835d0b6d 0x12040b841bb8b66) (w 0x177c0a2829907d6 0x6ec32285f10be6 0x104407f827f0222 0xf541b680e501d2)) (q (w 0xfdc13184d7015a 0x10f403c84ad068e 0xd1401d803d0666 0xc941aa835b0866) (w 0x6ee3e683d1078e 0x3a4072810b0509 0x16e2131c3c7075e 0xebc074826304f2)))))) (q (q (q (q (q (w 0x21bc1374263878e 0x98c175856b050a 0xf8407280e901fe 0xec01e84b1075e) (w 0xd541ad8433068a 0x6ec1e883c7064a 0x17a2072c0790f9a 0x98e30b824108ae)) (q (w 0x2c4416832f0445 0x171415485c1028a 0x16dc2d9864f022e 0x1194258863704c6) (w 0x3940a3844b08d2 0xd1401e803b0376 0xd6c1aa84330666 0x12b41e3832500f2))) (q (q (w 0xd8401ec7cd07a2 0x128c3a2856e8163 0x9141208113022e 0x2260f3808881cb) (w 0x13fa089c4c107c9 0xac4308808910ba 0xdec1cb80e50552 0x17142e085b30b86)) (q (w 0x2421e84330046 0xf4058880302a2 0xc941b140238f9a 0x8a044c03d095a) (w 0x135a011c0890026 0x8e01e802306c2 0xe2c0fd81130915 0x1abc2d985c30b1e)))) (q (q (q (w 0xf61ea83e10b8a 0xd841aa803709f9 0x1a41e3803d0212 0xdc1b08078806f) (w 0x2ac3e6800905ea 0xc94011830b078e 0xf63cb835a806f 0x10f401e83610615)) (q (w 0x8c01b87cd0156 0xd12011c325078e 0x8c2d040378372 0xe541bd83e90b22) (w 0x87426f816e807b 0x1e6156824480d3 0xd5c019803104dd 0xee01d82108067))) (q (q (w 0x22622f81310825 0x5140b983d70841 0xf421e83250b82 0x128414840ab8b66) (w 0xf64410886a8163 0x94426184c502e2 0x16bc2d881450c22 0x102c22580b10b46)) (q (w 0x128c24d84a107da 0x8c21e83250156 0x4441bb40ab8026 0x4aa055c1b90156) (w 0x2ac1bb81110c9e 0x44411e84128157 0x10f41928079055a 0x8c00985b107aa))))) (q (q (q (q (w 0x2c403485a68163 0x1e42ef40b18046 0x2cc0d140798bd2 0x44403c82e1005a) (w 0x2ac21e840b0826 0x4c05883250a92 0xd5a034c45d00d2 0x4dc0038015006e)) (q (w 0xddc01e843d064a 0xa2c0b2403780d2 0x126425784df09aa 0x117c0d684930816) (w 0xc9401b819702be 0xddc011803d087a 0xde05585b700d2 0xf542d086c107cd))) (q (q (w 0xdc23e82710046 0x16da01bc0ab0b6e 0x2643db40698156 0x96c1bb80cf005a) (w 0xb9c01b803d064a 0x6c1bb402d80d2 0xec019401b805a 0xce00482e1005b)) (q (w 0xc9400d86e104b5 0xe8c019401b806e 0xf4370870d0652 0xc9421e8089006e) (w 0xce034801b0462 0xf4170802d099d 0x8c4192843d0112 0x6e034801b0066)))) (q (q (q (w 0x11b419d86d7077d 0xce22381f2805b 0x14a201bc1ab07bd 0x59c1e7403d8286) (w 0x1e627985b280d3 0x16ca044c3dd0b89 0x4ac2d94099831a 0x2c61dd85c28157)) (q (w 0x8ea067c6bd02f5 0x3962c785c300b2 0x106a054c1350151 0x2241d441098032) (w 0xeea044c5ff0c06 0xc04441138216 0x50e13f824c8257 0x1a4c274828f0079))) (q (q (w 0xf5426384c30356 0x136c161849d0742 0x2a400180890782 0x32426e80090016) (w 0x12c407b80fd0166 0xafc2e282350462 0x7540de81e10b66 0x44c08481ad0442)) (q (w 0x8cc13f80050f7a 0x1616e80290286 0x82c014c27f0cc5 0xbb201ec0050556) (w 0x171407285bb0046 0x16cc0f0800507f6 0xf417e83650222 0x9fc155865b0412))))))) (q (q (q (q (q (q (w 0x1415b82d30052 0x1e92014c0030b7a 0xa418087c90512 0x4aa01ec155000a) (w 0xf414183c90622 0x141fd85c504fe 0xf601484df0032 0x131c26483810575)) (q (w 0x170404581da8113 0xd343d4858f0666 0x147c266830f0e0e 0x1332054c5bb0b66) (w 0x22c04f83a30656 0x44422c80e50b7e 0x154c2dd85b30152 0x4d436983188153))) (q (q (w 0x91c27240e58812 0x1a42c7808b01ca 0x16ec1c280a90892 0x16cc04483d50aa6) (w 0x13da034c2a3037a 0x1b8425d801f080e 0x2241ea8069095e 0xa8c13f80b109be)) (q (w 0xc0417f83fb0b8a 0xf0c0de803d0052 0xb6a00fc00508ce 0x156a014c6b70f36) (w 0xb41c28337077a 0x17042e185bb08b2 0xa41ea83d90332 0xde408883a70546)))) (q (q (q (w 0xb5400c83fb0b8a 0x9fc00284670786 0x9c2002c01f0462 0x1600f800508fa) (w 0x16ca00cc10b0809 0xc32c401f80ce 0x6242d94005800a 0xf619984828053)) (q (w 0x19e08182df0b41 0x16ca034c0130501 0x142d040898886 0x2a626785bc8117) (w 0x922058c0030565 0xab414a40e58462 0x3f6156843481ef 0x16ca084c1170445))) (q (q (w 0x84c2d94113841e 0x49609285b28257 0x16ca091c1230b65 0x86c2d941358406) (w 0x51e10e85b28287 0x16ca0a8c43f0b65 0x10e42d941558882 0x59621d85b282bf)) (q (w 0x16ca0b7c2770b65 0x81c2d9417b84fa 0x63610285b28313 0x16ca03ec07d0b65) (w 0x1cc2d9407f80fe 0x18e03185b280e7 0x16ca035c06b0b65 0x9ec2d941298252))))) (q (q (q (q (w 0x68e13985b28333 0x16ca0a9c1530b65 0x56c2d9415782ae 0x49e09385b282b7) (w 0x16ca096c12d0b65 0x5642d9407780ee 0x5a60b485b282b3 0x16ca0c2c1850b65)) (q (w 0x62c2d941838306 0x58e0b381628317 0x4da09cc1670271 0x103c20581b702ce) (w 0x177c0ac8008826f 0x8c413a834882cf 0x56c0b7826c8357 0x130420041ad85ae))) (q (q (w 0x6de12182450946 0x5dc0b984530401 0xab4022857082ef 0xe7c4438580808b) (w 0x207c19b80c302c2 0x37407f842682c3 0x4940c041b989be 0x6060b7802904ce)) (q (w 0x1bf20ddc17b0609 0x14020dec15b02de 0xa6a052c0c7014a 0x4940c1405580aa) (w 0x213c015815c83ab 0x1f4c07880d90452 0x3c6365805b0232 0x12f20edc2ad0569)))) (q (q (q (w 0x56434141e18222 0x51c33140cd819a 0x1b1a0f9c65d09be 0x4b604e83f3025a) (w 0x4ec0ce82370301 0x62c0148113026a 0x162209dc16502b6 0x39e07380eb003e)) (q (w 0x8dc13681530339 0x262075c58705c2 0x724347412b8256 0x2520c0c1e703fa) (w 0x1cc0ea40958472 0x8e41d280090226 0x3340ad84af0962 0x193a0eac65d037a))) (q (q (w 0x21a429d41fb8022 0x42208dc44d0236 0x42632786170552 0x7f61c485d90909) (w 0x37c21481650685 0x65c0cd847b095e 0x7540de80cd02b6 0x256063809481bf)) (q (w 0x65e246848f09b1 0x10c409e874d081d 0x1caa0cdc29307e6 0x19c13a823101ee) (w 0x99c0d7818481ef 0xf0c0a980e483ab 0x8e40b340e5856e 0xd440f2816082a7)))))) (q (q (q (q (q (w 0xfbc19b819102f2 0xe7c30387ba82c3 0x220b3c60f094a 0x60a0bcc01f00e6) (w 0xd7a031c15900c6 0x68443d419183ea 0x1be03783fc8343 0xe720a6c1c90299)) (q (w 0xb1a0e4c1fb0cbe 0xd420fac3d90982 0xcdc1c2802d07f2 0x80e2b586168403) (w 0x81633c857301f9 0x60a095c1230255 0x2620c1c265035e 0x37203ec14300fa))) (q (q (w 0x1182025c0d70096 0x185c32786790562 0xf0c23c8490840f 0x1dc004420989be) (w 0x55c0c5406b80d6 0x14aa03bc15f0312 0x219c0cf81e90cf2 0x62615681031026)) (q (w 0x1dea021c3390085 0x145c0d2811f03d6 0x13b432786170cf2 0x46c103418b850e) (w 0x46e02f8625094e 0xba4043818d03bd 0x672043c47b02ae 0x21742bc418d8966)))) (q (q (q (w 0x13820efc38502fe 0x150c27583f1084a 0x5cc0f38117063e 0x16c0ef86cb0daa) (w 0xce419b83850712 0x5ce1c286ad06a6 0x20b400682c109e9 0x51437d835d1086)) (q (w 0xe2c1f441df83f2 0x113a0efc1df020a 0x5143f641e98206 0x97c115853a83d7) (w 0xb64087420784c2 0x17c0eb8174821f 0x13c41241d784b2 0xb3c03382f6809f))) (q (q (w 0x83e11282268417 0x204c0f681e30089 0x150429740458206 0xd2c29281d704ae) (w 0x7443e882a70596 0x74608281ed03ee 0x8943c4806f0f85 0x40c15281d30206)) (q (w 0x80c2dc406f8c2e 0x21c1e1830283a7 0xb740bd8143021a 0xffc0ab818c810f) (w 0x72a086c29307e6 0x19c10a41578cf2 0x1f6424a82ce831b 0x7de04e840c83af))))) (q (q (q (q (w 0x149200ec01d0769 0x1cba108c2a90562 0x15c205ac0b50736 0x4418d42139102) (w 0x2f411283aa8437 0x4ea110c2b1043b 0x6f411c816f00d6 0x4ee1f981f680d7)) (q (w 0x1fc430e803b0685 0x24201dc15b05ce 0x17c11640838106 0x88e2c480ec83ef) (w 0xc9c038837300f5 0x5e2038c395078e 0xa84004407b818e 0x97c017833c818f))) (q (q (w 0x151c27380b90766 0x88430b402f8a4a 0x1e7c08180b10b6e 0x6f4258801c8173) (w 0x170400ec5b9035a 0xd1c1e684670312 0x2c434a83d50172 0x1ed41ea801c8313)) (q (w 0xd1c1e684670b82 0x170c0c481030172 0x2e614d860a803b 0x89430b80b5005d) (w 0xe141c484890392 0x854081867902e6 0x119c1d380b105f6 0x45c403401d803a)))) (q (q (q (w 0xd443dd835f0672 0x16c1c783e307b2 0x742e1402f842a 0x743fb85c2803b) (w 0xcd41bf8762803b 0x7600e85a0816b 0x144408380430315 0x10e1c281c90236)) (q (w 0x143a08dc3d90f69 0xcd407c41738a4e 0x143c2a2817301f3 0x15602a85c482e7) (w 0x62628d83ad09cd 0x15da0c5c4570481 0x3c422a80b70312 0x220419f80fd01b2))) (q (q (w 0x16da078c83f00b6 0x57c23b81b30076 0xee00e83470b82 0x16fa07ec11902ed) (w 0x3f400e8347076e 0x85401781010832 0x11f441f85c100b6 0x3c400e80550076)) (q (w 0x7423e80550076 0xee03485e8805f 0x13842a580470679 0x532023c5130a2e) (w 0x1ac421086ff0056 0x47c12184a3094a 0x6940a5402b866e 0x2f432786170972)))))))))) (q (q (q (q (w 0x108202ac679103e 0xac425186b1029a 0xd3c00882450486 0x19e419b800100a2) (w 0xac40d3818a8003 0x4023802b0023 0xcdc33c805502c2 0x11f4058881f0006)) (q (w 0x59a000c02f003a 0x419b876303ca 0x193a000c5a1005e 0x90200ec617034a) (w 0xcbc179402b87b6 0x1ca4245402f83c6 0x7742ab819c808f 0x56c0b2816f00d6))) (q (q (w 0x1ac093847280a3 0x16ec2db85b900a2 0x119c00085c10366 0x1560e0815680a3) (w 0x6cc081819f0fd6 0x2c402882ad1026 0x67c037805480a3 0xab408187eb1026)) (q (w 0xf9c0df85f480ab 0x128c295846f083e 0x3412282430562 0x219c06b80dd0f72) (w 0x63c077400d8cf2 0x1a61cf84b507a6 0x9a40348845008d 0x13ac284852d03fe)))) (q (q (w 0x902023c52b0a52 0xf8c0fa817f0ef2 0x138a035c46f0cf2 0x16e42c7816f0286) (w 0x1ac35782a30b6e 0x3fc33c802d008e 0x144166800d0202 0x11440c5400d8162)) (q (w 0x36058800d0562 0xfa2023c1e507d1 0x148c0258561071a 0xf9c02383d904d2) (w 0x97 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10201145397),(1,85),(2,12953264180),(6,5608319140353525743641),(7,59380405968901),(8,8389042221),(9,2072789),(12,7969898769482849132679),(13,132506520821961),(14,3691421741),(15,84121834545192),(17,125908377215129),(18,3691061255),(19,224852879605785),(20,8560118003803140194344),(21,56629748269109),(22,7584145487),(23,3800344566896238387241),(25,123617277034373528068292625),(27,55529901105197),(28,106115154108468),(29,12214829110),(30,1085495069047840807),(31,15435636807),(33,2535580996970594937871070121959448),(34,4611978785392072925209),(35,6912860192),(36,65288783381669163500634128),(37,4612190478215334330393),(39,30239321432069),(40,684603222010429465),(42,563006582632652825),(43,40133852315665),(46,31132791662921506829303824),(47,218256749289476),(49,55617340003327623834951720),(50,70126220870269782511984775),(51,100609676443681),(52,10404526658109250682905),(53,309519165776197325088692207649),(56,72845639850064455517913221),(57,84121834528808),(59,8892371076208741384232),(60,1031427681042202664),(61,824242854582886440),(62,70125113998062017532010536),(63,110511187370024),(65,7674638263316085088392),(67,1040437626525876264),(68,132506789158952),(69,12952436760),(70,936832844864520327),(73,508942495712141344),(74,106115154256019),(76,8560118009300698333224),(77,127008962437172),(78,128108608659496),(79,70126147164364874680680500),(80,959351393092788276),(81,4899127300),(82,65289853441460719838240915),(83,117107988783156),(84,81922609545268),(85,125905154768936),(86,117108257234996),(87,117107988668468),(88,124),(90,508950193501446169),(92,15436054630),(93,6912417799),(96,30239925542919),(97,4132534598803936362569),(98,132506655170695),(99,972894627433595012),(102,869295343665209384),(103,131954818285649),(104,1040435979809603719),(109,3320765249776809058336),(111,1040437629076840488),(114,869298644212678696),(115,65289853400915678338400296),(117,828762948294066216),(123,453132300403244411548143616041),(124,11953940565911384219721),(132,4611933745547038760978),(134,8892371100950101131304),(135,9445602261084499288209),(137,106114751766568),(138,463926289976598566),(141,68727060783177),(144,37936372719621),(145,95118829191208),(146,95118829854760),(148,90718635196456),(149,72846340749789057327202344),(150,1040457422299242536),(151,95118829854772),(152,125905692565556),(153,69219341984059481622904965),(154,106114751782952),(155,70126147164355527891656745),(156,1026915284114505769),(157,1062976521021718568),(160,7859218300090709098629),(161,106114751537192),(163,132504104607784),(167,4362526745),(168,132506789388328),(169,475424290046519946943859703848),(170,128108474212392),(172,100616522227752),(173,127005875298344),(174,252556090025577527100190015492),(175,132506789404712),(177,819750800901324841),(180,101715093651496),(181,3689754184893097091076),(185,10662668484050518933577),(188,84122438541352),(189,106115287646248),(190,71939646596776408280121521),(192,4612194980714175127593),(193,472950223541218124266982146088),(194,8560118009300832780328),(195,56629748228121),(198,6751837129488111837209),(199,204819),(200,4169369527510138044465),(201,4362559541),(202,220455974060076),(203,1126032413631692977),(204,101717107744808),(205,8892371100949161517064),(208,62127776178221),(209,101717106917416),(212,4899479569),(213,959370087005102132),(215,12819341489),(216,1031386441974095889),(218,8449568153646620778548),(219,563005485000073252),(220,8892199938864890191880),(221,77378373754336014173110312),(225,56628540219439),(227,30239925592079),(228,508946893758701573),(229,283758665985802284),(232,562985691240538129),(233,138551350452277),(234,574461306762619314506298589224),(235,2535580999086252029196168107229225),(236,828762946817654836),(237,563005483121025065),(239,4169428067157797052440),(240,851271047671849061),(244,563012080190693401),(245,56628540153881),(246,562985690569449504),(247,68723436593188),(249,132504104411176),(251,14646994047941803843588),(253,37936842579973),(254,2535581007550097924652413114236969),(256,508963388782092313),(257,138542827626549),(258,37783064384025373071228972),(259,2361430964706048524310),(260,8892375584757110931508),(261,55312968442330208312623145),(262,132503634845841),(263,562980193548214313),(264,1783494176009527342),(265,2213848004917117394969),(267,8781690626611434561671),(269,3320792278522204299301),(270,2361457991252219101209),(273,65289853400915678338285702),(275,562979093835259945),(279,82467667492916),(280,12282388532),(281,12550823988),(282,12013690932),(287,9298023808193461969043),(293,846777896962129972),(295,828760198978109492),(296,247725470450524196),(297,846777896022474804),(299,745494),(302,65289853238766847614820412),(308,224308761436238),(312,106115153920052),(314,101717107744820),(331,1085494517279801510),(334,1745020),(335,563017031214342189),(346,55529364168745),(348,101167352037529),(350,846777897297674292),(352,56629748228137),(358,4612149924377070575641),(360,1324114919993819176),(367,12282175540),(368,12819292332),(369,1564844),(370,4612194985665198825513),(375,62129655398479),(376,30239321432081),(381,563012082606710825),(388,5302198294),(393,8389492827),(395,79791760718464258031009796),(396,7859258839083149664308),(397,3320792278522204299268),(398,34156139360249840832987177),(401,61026586763311),(407,56629546967087),(416,2361457991252017774614),(421,1819489987813892140),(428,463926291318824992),(431,27381153870),(435,118761551708308),(440,62129655373872),(442,1837537375028027473),(444,959367336950964276),(448,7584055375),(452,563012081197359145),(456,5302198304),(460,1728582),(462,62127306473480),(472,8449599694788474601619),(475,132506655170760),(485,563012082741321796),(513,1130509071935504436),(529,106115288719412),(533,855785096552194183),(535,9664012313),(551,563012078580006937),(557,562985691509088288),(561,40136738152465),(563,212),(569,1040457422299799716),(575,274853519207739438184538759212),(596,846777896961876020),(597,6912958537),(603,828760199582089268),(605,1022418281489924148),(613,2751668241),(615,117107988676660),(616,1153027619828146228),(617,77378632022261638986366992),(624,213856219611140),(626,7859141735599247138868),(627,218254266122244),(628,8855464086055177527368),(631,1031424930250530868),(632,224851335888900),(636,959370087072161844),(637,3350793),(639,405366851309518892),(641,3219739),(642,1783487578738401321),(645,3350811),(650,8892375604550803234868),(656,216057927548972),(661,224854020571180),(663,27179827278),(664,4698071065),(665,68726725025851),(666,8892267488468502978696),(677,3318085),(680,7969822202790015082632),(681,8117526769664489889940),(685,26575847502),(707,828762948696899734),(708,117108257235078),(709,4612194980715517452305),(716,62129320009807),(719,1135017066924834897),(722,833201119059836952),(748,4095636594410358423596),(750,100615448477828),(755,10805780496),(771,29140413915141),(772,10201079841),(774,141295566585920),(776,6912884815),(779,4026982453),(781,6912811030),(783,3691249689),(784,67624126308374),(785,417814),(788,1022421581367271574),(790,10268893316),(801,101167352135830),(806,3557064723),(810,7969822186296669438016),(812,84122639433780),(814,106115288473640),(828,8389091381),(830,100615582834820),(831,7969898747490334834833),(834,2140029502323630850052),(838,34088551882790),(843,16845750444),(849,10133700633),(854,508946894765236249),(855,68725651243061),(857,563009333827764284),(868,563017031214735452),(870,1126024165952250003),(873,117112149426308),(878,508946894765105169),(880,1022438075987951764),(885,6912811046),(890,77380144655277889710121120),(893,6912663559),(901,8117526740522062389318),(913,31131979875570177766735876),(917,508942496047636512),(925,132504104698001),(927,563012082607079492),(930,508963389318750249),(932,4132476041012858912784),(940,68725651284027),(943,59380540940324),(944,5302198340),(957,563012082606932016),(966,56631426162767),(967,56631426146336),(975,7583899680),(979,1044961022799651012),(980,56630218137668),(991,8389353504),(997,495452587550908438),(1004,508967236401635369),(1005,65289410679070554162667655),(1014,3691298841),(1030,508963387640979481),(1031,1130524467044843668),(1035,55529028624425),(1042,3691192328),(1046,3691298835),(1047,1648378493358686247),(1055,40135865737241),(1058,37783101318059662709833774),(1068,4612194981816908029993),(1070,8389353552),(1073,508942496182009897),(1082,56631426015279),(1088,2751668231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1be2dd801b0b7d 0x4740db40ef8b86 0x3be13484f101de 0x146420e84710a41) (w 0xcec30882d10942 0x119c05d818f01de 0x2ee0088679059a 0xe3403485030ac5)) (q (w 0x3be33c83e50e92 0xfbc077878d07c9 0x170c23380bb00de 0xf9a025c04b0202) (w 0x34025406f84d2 0x15402880010162 0x812006c0b100a2 0x127c14f40118022))) (q (q (w 0x112c208404b844e 0xab402240518222 0x10ba022c00d0162 0xad415185b90e76) (w 0x16fc02285c3001a 0x42dd85c30036 0x1ac109405588ce 0x1704227804b0d5e)) (q (w 0x16fc122811108e6 0x3402a846705f6 0x354311406b8162 0x2c326815d0486) (w 0xfcc23981370222 0x220419285c10866 0x130c03488448017 0x14ac0ca82690a0e)))) (q (q (q (w 0x12c24f84a30e8a 0x14140ba4069805a 0x36405b84e70e46 0xe8404b40b79102) (w 0xd7c28584f101e6 0x181c05b80d504ae 0x2204005802d00d2 0xaa42df844f0096)) (q (w 0xbec025806b043a 0x2c4006805508ce 0x168400085bb008a 0x80a005c10b0003) (w 0x39c000400d8026 0x40cc82b8808b 0x342db815b00ab 0x34c021879e801b))) (q (q (w 0x342dc40438002 0x51c26f830c80d3 0x170c02185ba80d7 0x185c151810b00d6) (w 0x1a432e829d001a 0x2cc32a40438002 0x197411280010682 0xf1c30b82b10b72)) (q (w 0x10c2e2800100fe 0x16da006c00d0026 0x4006806901be 0x42c00c8222801b) (w 0x10e03f8019878e 0x73a006c00d08cd 0x71c0e18323065e 0x74a034c2250292))))) (q (q (q (q (w 0x342e0406b8026 0x7ec067834c812f 0xc0c02f84df0286 0xa8c1088341060e) (w 0x432e82eb044a 0x7430b82dd0016 0x16ec04b833700d2 0x7241468684803b)) (q (w 0x4d4089860d033a 0xd041818307017e 0x197417582250546 0x1a437d86170002) (w 0xcdc16e80010216 0x18342cf81a080bf 0xa8c18183070286 0xb7402f861705d6))) (q (q (w 0x25c00e85fd0216 0x4035865d0026 0x1ac32e8018803b 0x66000801d00fe) (w 0x42a8807b0089 0xab401585ba803b 0x1baa015c5b9012e 0xec2fe8055027a)) (q (w 0x64006802b0172 0x5040a9402b8026 0x169406582b90c86 0xac00c85df01a6) (w 0x642db403b8002 0x11615680da8033 0x1141f483830bcd 0xf1c00e80ff0f7e)))) (q (q (q (w 0xac01d80010332 0x200ec29d0032 0x2015c01d03e6 0xcc4099403b8196) (w 0x44c0928099088a 0x2401d80eb0c52 0x25416c858902f2 0x432e800d019a)) (q (w 0x10c00e80190056 0x119c000801d0cba 0x16da00cc2b5001b 0x8c2dd401d80d6) (w 0x205c2df80010057 0x2fc084403b801a 0x3410782250682 0xe4403740438c2e))) (q (q (w 0x14340ba8059020e 0x45c27884e10382 0x4fc128882d0d1a 0x30400080d30086) (w 0xbac01d800d044a 0x762db829d003a 0x34c3cf8173020d 0xee08d83850002)) (q (w 0x4200ec01d08cd 0x341568337005e 0xbe1db85c08023 0xfdc01185bb0022) (w 0x46000829d0b86 0x16fa021c1db0019 0x4614e80430022 0x16ec1c2819303ad)))))) (q (q (q (q (q (w 0x12c00e82550046 0xa7400680010022 0x4614e80430b7e 0xc3c1a8819b007d) (w 0x34231838700b2 0x7f425082ee807f 0x60442c81ef0802 0xe140068119089a)) (q (w 0x1f6c03a80088087 0xf1c13c80a50aa2 0x400e85bb0216 0x170a022c0110b72) (w 0x3600681b1007e 0x170c10f84df021d 0xec2dc801d0002 0xc1fb800d0b1e))) (q (q (w 0x360088045053a 0xa8c2e184df0de9 0x342df80190086 0x16e413c80450016) (w 0x4400e8001053a 0x122000c0030b7a 0x1b4c086400b8bce 0x3600080c5025a)) (q (w 0x8c4055815503a9 0x4600080790346 0x121a00cc01b0b75 0x11bc1f6817100a2) (w 0x6e0e58745038a 0x40a885150589 0xee000808a803b 0x27409d8369081d)))) (q (q (q (w 0x170a01fc0010156 0x12fc2728233003a 0x2b405584bb04a6 0x414e800502d2) (w 0xd44026816a803b 0xcdc01687a900ba 0x7408d85c1070a 0xfc1d383f70056)) (q (w 0x2b405584bb053a 0xba00ec00102d2 0x7da011c0230582 0x156c29780530696) (w 0x1c2a016c761073a 0x5ac1c0833507aa 0x46c1c4802d0242 0xfdc2e181f9070a))) (q (q (w 0xac01180ad074e 0x76000829d003a 0x8e00080050b71 0x3e200ec5a1003a) (w 0x1f641a5847f0a96 0x93a015c2c90712 0x170a017c235014e 0x186c2f840198032)) (q (w 0x53c05e85f3001a 0x2640208824801b 0x5ec0558151028e 0x6400685c30002) (w 0x53c2dc400d803a 0x10e080861e807f 0x16ec0aa807d0b1e 0xfc00080ab02f6))))) (q (q (q (q (w 0x21c10085c0807f 0xfc02b85b90b1e 0x7405e8257029e 0xba006c001001a) (w 0xec404f402f8002 0x102c032836d0152 0x163c19284330f4e 0x7ac2e083f30b76)) (q (w 0x7400683a705e2 0x74006883f0002 0x161a00ec5b7001b 0x13bc33e82750262) (w 0x1684000823106f2 0x6bc215403f803a 0x5640d181850052 0x6bc13340298002))) (q (q (w 0xcdc36e858f00c6 0x5640d182310b82 0x442dd85c30002 0xa40a8809b02b2) (w 0x68c0da802f0012 0x405580790462 0xa6000818c8023 0x170415383250035)) (q (w 0x7e4395820b0b76 0x26c03381ed0032 0x66000829d0022 0x8bc0da80390bb9) (w 0x411885b90846 0x7401f800d0032 0x170c0dc85b8801b 0x16c2e0880d0002)))) (q (q (q (w 0x26c008800d0052 0x36000803f003a 0x4600081690b41 0x92a00cc001025d) (w 0x4127401b8002 0xa60008422803b 0x2ba01fc00104a5 0x411a40458002)) (q (w 0x12e00082308093 0x1962026c0010465 0x415e40518002 0x15600081d880a7) (w 0x12da02cc00105bd 0x4201405f8002 0x19600084d280c7 0x282034c0010951))) (q (q (w 0x418c406b8002 0x1e600084f880eb 0x133a01cc0010071 0x4138407b8002) (w 0x22e00084d080fb 0x1204ac0010159 0x40b440058002 0x266000817a812f)) (q (w 0x19a04dc0010251 0x40d140678002 0x27e0008122813b 0x6ea050c0010355) (w 0x407b40a58002 0x2a600081b8814f 0x4aa055c0010411 0x407240ad8002))))))) (q (q (q (q (q (q (w 0x60008086815f 0x119a043c0490011 0x1a4004400d801a 0x26c00e406980f2) (w 0x342df40b7808a 0x11404d803e8173 0x4e201fc0790012 0x29c2f2404580be)) (q (w 0x1e600685ef0b5a 0x2402f823f00d5 0x17e05b803f00f6 0x72011c0230b41) (w 0xfa022c00d008a 0xcc27f403f815e 0x1e3c1f383d904d2 0x4141f7845b06b2))) (q (q (w 0xe1425580c28067 0x176019805d06fa 0x1441e380330015 0x1742d085bb012e) (w 0x2e423380b10006 0x53c2db400b8b6e 0x1b32005c00b0067 0x14603d800900c6)) (q (w 0x168404a80cb00a9 0x1560058467013a 0x1440ac86a304d5 0x10541fa82eb016e) (w 0x2c033809d0096 0x2e233800d00aa 0xb8404f818300a5 0x56413582670062)))) (q (q (q (w 0x27402580b700a2 0x3b407d80e880a3 0x168404a807f078e 0x38a008c4670022) (w 0x2dc31681a90bce 0x1dc056819d009a 0x1360af8095012e 0x18b4004804900bd)) (q (w 0x7e04b8073003e 0x38c0c880b30611 0x46c29985e70ef6 0x170c226858b070a) (w 0x16ec2df801f009a 0x171400582eb0b82 0x25404b80110026 0x2e2d0800d08ce))) (q (q (w 0xf1409e8333052d 0x2a008c0bd0fda 0xf41e2400b8066 0x7e05e815f0fda) (w 0x341fa805108cd 0x60c018807a8067 0xb8404f801b003a 0x56c135826708ce)) (q (w 0x27402582eb0066 0xc40c1400b8016 0x12c017801b0012 0x86c3af401b813a) (w 0xc622683cb0b32 0x292019c00b0b71 0xf604480ab05ba 0x51c26f80050b52))))) (q (q (q (q (w 0x51c26f803c800b 0x17840218064807b 0x26426f8005007a 0xc2002c5c30066) (w 0x35a018c44d0626 0x1704000858f0202 0x2e42db80bd0062 0xcc00985c50076)) (q (w 0x166a000c00508ce 0x137c00f81870116 0x2f402b85c30132 0x2c01980230b6e) (w 0xc54007839c800b 0x2f42df844d0146 0x4c01d85c50b6e 0x423380050066))) (q (q (w 0x128c1a04001801a 0x1134359873f006e 0xb8404f801a800b 0x2dc0ad826704d6) (w 0xfa005c09d0096 0x2c1fa80510072 0x342338001013a 0x21d410340018006)) (q (w 0xe000814504c2 0x19fc31680c900e1 0xf1c04a81d10b1e 0x16ec2e185b90002) (w 0x119c14e85a108ce 0x168402c85b70076 0x16fc08a80028017 0x51429887cb082e)))) (q (q (q (w 0x405e84370b82 0x132c0004003801a 0x170423587ca8037 0xe5410f8011092e) (w 0xbc405e858f0006 0x53c00085b909be 0xe2e185b70016 0x40c023802700dd)) (q (w 0xccc1cc40118002 0xc841f3835700ea 0x37421b80d10082 0xb9c02580110b82) (w 0x40c00d858f072a 0x16e4001829d0016 0x16ec2e1800300fa 0xbc004400388ce))) (q (q (w 0x2e070806d00c2 0x1b403080870089 0x85a008c00101c2 0x6e0638367006a) (w 0x203c370819702f9 0x234042836b011e 0x7e1c98477012a 0xee4106836b0121)) (q (w 0x241d1806b01ea 0x25431680e3003e 0x3d4035401f8726 0x2340488009041a) (w 0x18b41c9801f06de 0x8641c980828013 0x6a004c00905c6 0x11dc04a80090016)))))) (q (q (q (q (q (w 0xcb404080208017 0x2e04a800b00da 0x25400480110035 0x65c216400988ee) (w 0x14d404881630d2e 0x1c23b83430726 0x5c00c800105c6 0x179c0058009002a)) (q (w 0x16842e081d10b1e 0x4c2e283470582 0x1e2db80010006 0x1e00380590b41) (w 0x16c069860901b9 0x1e00380030002 0x20fc2db40098046 0x2e00180090002))) (q (q (w 0x402d80a90b71 0xc003800b0012 0x1882001c5c308ce 0x1b2405982af08fe) (w 0x16fc33f825d05ca 0xf543ac83810b1e 0x2541e385e70aa6 0x7442d0800d0002)) (q (w 0x400985c503be 0x940078316800f 0x11d4417809302ea 0xdd429784fb0afe) (w 0x1dec172831306e2 0x77c00385f909d2 0x4c2e281f908fa 0xc2db800d0002)))) (q (q (q (w 0x4c0f485c4800f 0xc42d640098002 0x171417c82a30142 0x19c00181f90026) (w 0x1762005c001001a 0xa9c2438371039a 0x1cac0f682f7089a 0xbac005829d00f2)) (q (w 0x19c12a800303f2 0x1e2338001000e 0x1c004c0090005 0xe040b5400788ce) (w 0xb443181210982 0x122c2f282c10056 0x7e442e83890ef6 0x40038003070a))) (q (q (w 0x1e2005c29d001a 0xe140fc82eb0ef6 0x95400080070006 0x119c004829d0016) (w 0x16e2004c023000f 0x13c18d400b800e 0x4001844d06e2 0x81c0b68824801f)) (q (w 0x1400781f103ce 0xc05e8257000e 0x2c405c80090002 0x78400e40058b6e) (w 0xa401c807b00d2 0x1e05c800b0096 0x1405884670006 0x2441f85e4800b))))) (q (w 0xc72005c00d0002 0x1ab419b800b089a 0x2405a811b070a 0x1405880010006) (w 0x400384668003 0x119c1d380030162 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h15 h28 h44 h52 h58 h59 h60 h63 h64 h78 h79 h111 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u127 := (R (R (R Z3960 u14 14) u63 63) u78 78)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u43 := (R (R (R Z3951 u14 14) u78 78) u107 107)
  have u48 := (R (R (R Z3952 u14 14) u78 78) u112 112)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1206,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4117⟩,⟨(R u102 Z286 102),Z1434,Z2869,(R u102 Z286 102)⟩,⟨(R u48 Z795 48),Z1648,Z3430,(R u48 Z795 48)⟩,⟨Z1031,(R u48 Z2019 48),Z3825,Z1031⟩⟩,⟨⟨Z87,Z1231,(R (R (R Z2618 u52 52) u59 59) u179 179),Z87⟩,⟨Z455,Z1496,(R u57 Z2926 57),Z455⟩,⟨(R Z908 u17 17),(R u102 Z1749 102),Z3517,(R Z908 u17 17)⟩,⟨(R u21 Z1078 21),(R u57 (R u43 Z2080 43) 57),(R (R Z3918 u14 14) u78 78),(R u21 Z1078 21)⟩⟩,⟨⟨Z141,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2689,Z141⟩,⟨(R u43 Z532 43),Z1541,Z3178,(R u43 Z532 43)⟩,⟨Z943,Z1801,Z3613,Z943⟩,⟨(R u21 Z1131 21),(R (R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59) u171 171),(R (R Z3954 u14 14) u78 78),(R u21 Z1131 21)⟩⟩,⟨⟨Z172,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u102 Z2793 102),Z172⟩,⟨Z611,(R u127 Z1592 127),Z3317,Z611⟩,⟨Z982,(R u102 (R u101 Z1933 101) 102),Z3689,Z982⟩,⟨Z1182,(R u102 Z2372 102),Z4053,Z1182⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1216,Z2583,Z4150⟩,⟨(R u79 Z343 79),(R Z1444 u124 124),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u79 Z343 79)⟩,⟨(R u79 Z808 79),Z1656,Z3447,(R u79 Z808 79)⟩,⟨Z1039,Z2030,Z3870,Z1039⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),(R Z2642 u123 123),(R u1 Z92 1)⟩,⟨Z499,Z1507,(R u121 Z2940 121),Z499⟩,⟨Z923,Z1754,Z3524,Z923⟩,⟨(R u21 Z1084 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3928,(R u21 Z1084 21)⟩⟩,⟨⟨Z151,Z1325,(R Z2699 u124 124),Z151⟩,⟨(R u79 Z543 79),Z1554,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 Z543 79)⟩,⟨Z954,Z1819,Z3637,Z954⟩,⟨(R u21 Z1142 21),(R (R (R Z2270 u107 107) u112 112) u124 124),Z4018,(R u21 Z1142 21)⟩⟩,⟨⟨Z176,(R Z1390 u123 123),(R u102 Z2798 102),Z176⟩,⟨Z615,(R u127 (R u79 Z1599 79) 127),Z3322,Z615⟩,⟨Z990,(R u102 (R u101 Z1937 101) 102),Z3749,Z990⟩,⟨Z1191,(R (R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64) u176 176),Z4063,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1220,(R Z2592 u122 122),(R u1 Z45 1)⟩,⟨Z405,(R u21 Z1452 21),Z2907,Z405⟩,⟨Z883,Z1726,Z3471,Z883⟩,⟨(R u21 Z1046 21),(R u102 Z2050 102),Z3901,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1265 121),Z2674,(R u65 Z116 65)⟩,⟨(R Z506 u78 78),Z1518,(R u121 Z2944 121),(R Z506 u78 78)⟩,⟨Z927,Z1758,Z3598,Z927⟩,⟨(R u85 Z1106 85),Z2152,Z3938,(R u85 Z1106 85)⟩⟩,⟨⟨Z156,(R Z1339 u122 122),Z2768,Z156⟩,⟨(R u79 Z555 79),Z1580,(R Z3209 u122 122),(R u79 Z555 79)⟩,⟨(R Z962 u17 17),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3645,(R Z962 u17 17)⟩,⟨(R u85 Z1156 85),(R u37 Z2284 37),Z4035,(R u85 Z1156 85)⟩⟩,⟨⟨Z180,Z1421,Z2825,Z180⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1620,Z3327,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u102 (R u101 Z1941 101) 102),Z3774,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1195,(R (R (R Z2511 u17 17) u33 33) u53 53),Z4072,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1224,Z2610,(R u65 Z68 65)⟩,⟨(R u65 Z434 65),(R Z1470 u157 157),Z2911,(R u65 Z434 65)⟩,⟨Z898,(R (R Z1733 u33 33) u38 38),Z3500,Z898⟩,⟨(R u85 Z1062 85),(R u57 (R u43 Z2067 43) 57),Z3907,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1277 121),Z2680,(R u65 Z128 65)⟩,⟨Z520,Z1530,(R (R Z3129 u53 53) u63 63),Z520⟩,⟨(R Z932 u81 81),(R u43 Z1774 43),Z3608,(R Z932 u81 81)⟩,⟨(R u85 Z1111 85),(R Z2168 u122 122),(R (R Z3946 u14 14) u78 78),(R u85 Z1111 85)⟩⟩,⟨⟨Z160,Z1358,(R (R Z2778 u38 38) u53 53),Z160⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u127 Z1586 127),(R u127 (R Z3259 u123 123) 127),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z970,Z1868,Z3663,Z970⟩,⟨(R u85 Z1166 85),(R u48 Z2332 48),Z4043,(R u85 Z1166 85)⟩⟩,⟨⟨Z184,Z1426,(R u127 Z2841 127),Z184⟩,⟨(R u79 Z751 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3353,(R u79 Z751 79)⟩,⟨Z1017,(R u37 Z1970 37),Z3817,Z1017⟩,⟨Z1200,Z2548,Z4106,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1213,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4120⟩,⟨(R u102 Z289 102),Z1437,Z2875,(R u102 Z289 102)⟩,⟨(R u48 Z796 48),Z1653,Z3443,(R u48 Z796 48)⟩,⟨Z1036,(R u48 Z2020 48),Z3854,Z1036⟩⟩,⟨⟨Z88,Z1235,(R (R (R Z2619 u52 52) u59 59) u179 179),Z88⟩,⟨Z488,Z1500,(R u57 Z2927 57),Z488⟩,⟨Z920,(R u102 Z1750 102),Z3519,Z920⟩,⟨(R u21 Z1080 21),(R u121 Z2100 121),Z3922,(R u21 Z1080 21)⟩⟩,⟨⟨Z148,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2692,Z148⟩,⟨(R Z533 u15 15),Z1544,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z533 u15 15)⟩,⟨Z944,(R (R (R Z1813 u97 97) u103 103) u107 107),Z3632,Z944⟩,⟨(R u21 Z1133 21),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R (R Z3957 u14 14) u78 78),(R u21 Z1133 21)⟩⟩,⟨⟨Z173,Z1372,Z2794,Z173⟩,⟨Z612,(R u127 (R u79 Z1595 79) 127),Z3318,Z612⟩,⟨(R Z983 u81 81),(R u102 (R u101 Z1934 101) 102),Z3690,(R Z983 u81 81)⟩,⟨Z1187,(R u48 Z2450 48),Z4054,Z1187⟩⟩⟩,⟨⟨⟨Z35,Z1217,(R Z2588 u122 122),Z4152⟩,⟨Z400,(R Z1446 u124 124),(R (R (R Z2885 u52 52) u64 64) u184 184),Z400⟩,⟨(R u79 Z809 79),Z1657,Z3449,(R u79 Z809 79)⟩,⟨Z1040,(R u48 Z2031 48),Z3871,Z1040⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1248 57),(R Z2644 u123 123),(R u1 Z102 1)⟩,⟨Z500,Z1511,(R u121 Z2941 121),Z500⟩,⟨Z924,(R u102 Z1755 102),Z3525,Z924⟩,⟨(R u21 Z1085 21),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3929,(R u21 Z1085 21)⟩⟩,⟨⟨Z152,(R Z1336 u122 122),Z2753,Z152⟩,⟨(R u79 Z544 79),Z1558,(R Z3205 u122 122),(R u79 Z544 79)⟩,⟨Z956,Z1822,Z3639,Z956⟩,⟨(R u21 Z1143 21),(R (R (R Z2272 u107 107) u112 112) u124 124),Z4019,(R u21 Z1143 21)⟩⟩,⟨⟨Z177,(R Z1391 u123 123),Z2806,Z177⟩,⟨Z616,Z1606,Z3323,Z616⟩,⟨Z992,(R u102 (R u101 Z1938 101) 102),Z3756,Z992⟩,⟨Z1192,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z4067,Z1192⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z1221,(R Z2593 u122 122),(R (R Z61 u10 10) u130 130)⟩,⟨(R u1 Z417 1),(R u21 Z1456 21),Z2908,(R u1 Z417 1)⟩,⟨Z894,Z1727,Z3488,Z894⟩,⟨(R u21 Z1050 21),(R u102 Z2053 102),Z3902,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1268 121),Z2676,(R u65 Z117 65)⟩,⟨Z512,(R Z1524 u14 14),(R (R (R u121 Z2945 121) u122 122) u123 123),Z512⟩,⟨Z928,Z1765,Z3599,Z928⟩,⟨(R u85 Z1107 85),(R Z2164 u122 122),(R (R Z3943 u14 14) u78 78),(R u85 Z1107 85)⟩⟩,⟨⟨Z157,(R Z1340 u122 122),Z2771,Z157⟩,⟨Z565,(R u127 Z1583 127),(R Z3210 u122 122),Z565⟩,⟨Z967,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3649,Z967⟩,⟨(R u85 Z1157 85),(R (R Z2299 u47 47) u173 173),Z4038,(R u85 Z1157 85)⟩⟩,⟨⟨Z181,Z1422,(R (R Z2830 u53 53) u63 63),Z181⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3328,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u102 Z1957 102),Z3810,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1196,(R u121 Z2516 121),Z4075,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1225,Z2613,(R u65 Z69 65)⟩,⟨(R u65 Z441 65),(R u85 Z1475 85),(R u57 Z2923 57),(R u65 Z441 65)⟩,⟨Z901,(R (R Z1734 u33 33) u38 38),Z3501,Z901⟩,⟨(R u85 Z1066 85),(R u57 Z2070 57),Z3911,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1288,Z2683,(R u65 Z129 65)⟩,⟨(R u43 Z521 43),Z1533,(R u127 (R u121 Z3132 121) 127),(R u43 Z521 43)⟩,⟨(R Z934 u81 81),(R u43 Z1782 43),Z3610,(R Z934 u81 81)⟩,⟨(R u85 Z1112 85),(R Z2169 u122 122),(R (R Z3949 u14 14) u78 78),(R u85 Z1112 85)⟩⟩,⟨⟨Z161,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2790,Z161⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u127 Z1588 127),(R u127 Z3292 127),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z971,Z1870,Z3665,Z971⟩,⟨(R u85 Z1168 85),Z2335,Z4046,(R u85 Z1168 85)⟩⟩,⟨⟨Z185,Z1428,(R u127 Z2850 127),Z185⟩,⟨(R u111 (R u79 Z757 79) 111),Z1634,Z3359,(R u111 (R u79 Z757 79) 111)⟩,⟨Z1018,Z2011,Z3820,Z1018⟩,⟨Z1201,Z2551,Z4110,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1214,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4144⟩,⟨(R u79 Z331 79),(R Z1442 u124 124),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u79 Z331 79)⟩,⟨(R u48 Z797 48),Z1654,Z3445,(R u48 Z797 48)⟩,⟨Z1037,(R u48 Z2028 48),Z3866,Z1037⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1239 57),Z2630,(R u1 Z90 1)⟩,⟨Z489,Z1501,(R u57 Z2928 57),Z489⟩,⟨Z921,Z1752,Z3521,Z921⟩,⟨(R u21 Z1081 21),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3924,(R u21 Z1081 21)⟩⟩,⟨⟨Z149,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R Z2694 u124 124),Z149⟩,⟨(R u79 Z539 79),(R Z1550 u78 78),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z539 79)⟩,⟨Z945,(R (R (R Z1817 u97 97) u103 103) u107 107),Z3633,Z945⟩,⟨(R u21 Z1140 21),(R (R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59) u171 171),(R (R Z3959 u14 14) u78 78),(R u21 Z1140 21)⟩⟩,⟨⟨Z174,Z1384,(R u102 Z2796 102),Z174⟩,⟨Z613,(R u127 Z1597 127),Z3319,Z613⟩,⟨(R Z985 u81 81),(R u102 (R u101 Z1935 101) 102),Z3742,(R Z985 u81 81)⟩,⟨Z1188,(R (R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64) u176 176),Z4057,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1218,(R Z2589 u122 122),Z4163⟩,⟨Z401,Z1447,Z2892,Z401⟩,⟨(R u79 Z811 79),Z1658,Z3469,(R u79 Z811 79)⟩,⟨Z1041,(R Z2034 u38 38),Z3872,Z1041⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1251 57),(R Z2645 u123 123),(R u1 Z103 1)⟩,⟨Z501,Z1513,(R u121 Z2942 121),Z501⟩,⟨Z925,(R u102 Z1756 102),Z3545,Z925⟩,⟨(R u85 Z1103 85),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3932,(R u85 Z1103 85)⟩⟩,⟨⟨Z154,(R Z1337 u122 122),Z2764,Z154⟩,⟨Z546,(R (R Z1577 u15 15) u63 63),(R Z3206 u122 122),Z546⟩,⟨(R Z957 u17 17),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3641,(R Z957 u17 17)⟩,⟨(R u21 Z1144 21),(R (R (R Z2274 u107 107) u112 112) u124 124),Z4023,(R u21 Z1144 21)⟩⟩,⟨⟨Z178,(R Z1392 u123 123),Z2812,Z178⟩,⟨Z617,Z1609,Z3325,Z617⟩,⟨Z995,(R u102 (R u101 Z1939 101) 102),Z3765,Z995⟩,⟨Z1193,Z2488,Z4068,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1222,Z2594,(R u65 Z64 65)⟩,⟨(R u1 Z420 1),(R u21 Z1458 21),Z2909,(R u1 Z420 1)⟩,⟨Z896,Z1728,Z3491,Z896⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2056,Z3903,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1271 121),Z2677,(R u65 Z118 65)⟩,⟨Z515,(R Z1525 u14 14),(R u57 Z3111 57),Z515⟩,⟨Z929,(R u43 Z1770 43),Z3603,Z929⟩,⟨(R u85 Z1108 85),(R Z2166 u122 122),(R (R Z3944 u14 14) u78 78),(R u85 Z1108 85)⟩⟩,⟨⟨Z158,Z1341,(R (R Z2776 u38 38) u53 53),Z158⟩,⟨Z570,Z1584,(R u127 Z3246 127),Z570⟩,⟨Z968,Z1866,Z3651,Z968⟩,⟨(R u85 Z1158 85),Z2329,Z4039,(R u85 Z1158 85)⟩⟩,⟨⟨Z182,Z1423,(R (R Z2832 u53 53) u63 63),Z182⟩,⟨(R u79 Z656 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3351,(R u79 Z656 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1959 37),Z3811,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1197,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4077,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1226,(R (R (R Z2615 u52 52) u59 59) u179 179),(R u65 Z70 65)⟩,⟨(R u65 Z447 65),(R u85 Z1490 85),(R u57 Z2924 57),(R u65 Z447 65)⟩,⟨Z903,(R (R Z1735 u33 33) u38 38),Z3505,Z903⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2074 57),Z3914,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z130 65),Z1293,Z2685,(R u65 Z130 65)⟩,⟨(R u43 Z522 43),Z1537,(R u127 (R u121 Z3144 121) 127),(R u43 Z522 43)⟩,⟨Z936,(R u43 Z1785 43),Z3611,Z936⟩,⟨Z1129,(R u43 Z2185 43),(R (R Z3950 u14 14) u78 78),Z1129⟩⟩,⟨⟨Z162,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u102 Z2791 102),Z162⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u127 (R u79 Z1589 79) 127),(R u127 Z3294 127),(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z972,(R u37 Z1879 37),Z3668,Z972⟩,⟨(R u85 Z1170 85),(R u48 Z2341 48),Z4048,(R u85 Z1170 85)⟩⟩,⟨⟨Z186,Z1431,Z2859,Z186⟩,⟨(R u79 Z771 79),Z1646,Z3427,(R u79 Z771 79)⟩,⟨Z1020,(R u48 Z2016 48),Z3823,Z1020⟩,⟨Z1202,Z2560,Z4112,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1215,Z2577,Z4146⟩,⟨(R u79 Z334 79),(R Z1443 u124 124),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u79 Z334 79)⟩,⟨(R (R Z798 u14 14) u15 15),Z1655,Z3446,(R (R Z798 u14 14) u15 15)⟩,⟨Z1038,(R u48 Z2029 48),Z3868,Z1038⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1242 57),(R Z2641 u123 123),(R u1 Z91 1)⟩,⟨Z495,Z1504,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z495⟩,⟨Z922,Z1753,Z3522,Z922⟩,⟨(R u21 Z1083 21),Z2117,Z3925,(R u21 Z1083 21)⟩⟩,⟨⟨Z150,Z1319,(R Z2698 u124 124),Z150⟩,⟨Z541,Z1553,(R (R (R Z3181 u58 58) u64 64) u190 190),Z541⟩,⟨Z946,Z1818,Z3635,Z946⟩,⟨(R u21 Z1141 21),Z2264,Z4017,(R u21 Z1141 21)⟩⟩,⟨⟨Z175,(R Z1389 u123 123),Z2797,Z175⟩,⟨Z614,(R u127 (R u79 Z1598 79) 127),Z3321,Z614⟩,⟨Z989,(R u102 (R u101 Z1936 101) 102),Z3743,Z989⟩,⟨Z1189,(R (R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64) u176 176),Z4061,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1219,(R Z2591 u122 122),(R u1 Z39 1)⟩,⟨Z404,(R u21 Z1449 21),Z2903,Z404⟩,⟨Z820,Z1712,Z3470,Z820⟩,⟨(R u21 Z1044 21),(R u102 Z2049 102),(R (R Z3896 u14 14) u78 78),(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1256 u17 17),(R Z2646 u123 123),(R u1 Z104 1)⟩,⟨Z505,Z1515,(R u121 Z2943 121),Z505⟩,⟨Z926,(R u102 Z1757 102),Z3560,Z926⟩,⟨(R u85 Z1104 85),Z2150,Z3933,(R u85 Z1104 85)⟩⟩,⟨⟨Z155,(R Z1338 u122 122),Z2766,Z155⟩,⟨(R u79 Z550 79),(R (R Z1579 u15 15) u63 63),(R Z3207 u122 122),(R u79 Z550 79)⟩,⟨(R Z959 u17 17),(R (R (R Z1842 u44 44) u52 52) u164 164),Z3644,(R Z959 u17 17)⟩,⟨(R Z1154 u151 151),(R u37 Z2281 37),Z4034,(R Z1154 u151 151)⟩⟩,⟨⟨Z179,(R Z1393 u123 123),Z2813,Z179⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1614,Z3326,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z1001,(R u102 (R u101 Z1940 101) 102),Z3773,Z1001⟩,⟨Z1194,(R u57 Z2490 57),Z4071,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1223,Z2606,(R u65 Z67 65)⟩,⟨(R (R Z429 u10 10) u137 137),(R u21 Z1462 21),Z2910,(R (R Z429 u10 10) u137 137)⟩,⟨Z897,Z1732,Z3495,Z897⟩,⟨(R u85 Z1060 85),Z2064,Z3906,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1274 121),Z2679,(R u65 Z127 65)⟩,⟨(R u43 Z516 43),Z1527,(R u57 Z3112 57),(R u43 Z516 43)⟩,⟨(R Z930 u81 81),(R u43 Z1773 43),Z3604,(R Z930 u81 81)⟩,⟨(R u85 Z1109 85),(R Z2167 u122 122),(R (R Z3945 u14 14) u78 78),(R u85 Z1109 85)⟩⟩,⟨⟨Z159,Z1355,(R (R Z2777 u38 38) u53 53),Z159⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u79 Z1585 79),(R u127 Z3252 127),(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z969,Z1867,Z3661,Z969⟩,⟨(R u85 Z1159 85),(R u48 Z2330 48),Z4042,(R u85 Z1159 85)⟩⟩,⟨⟨Z183,Z1425,(R u127 Z2837 127),Z183⟩,⟨(R (R (R Z669 u69 69) u78 78) u109 109),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3352,(R (R (R Z669 u69 69) u78 78) u109 109)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1961 37),Z3813,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1199,Z2541,Z4103,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1228,(R (R (R Z2616 u52 52) u59 59) u179 179),(R u65 Z71 65)⟩,⟨(R u65 Z450 65),(R u85 Z1493 85),(R u57 Z2925 57),(R u65 Z450 65)⟩,⟨(R Z906 u17 17),(R (R Z1737 u33 33) u38 38),Z3506,(R Z906 u17 17)⟩,⟨(R u21 Z1077 21),(R u57 (R u43 Z2076 43) 57),Z3916,(R u21 Z1077 21)⟩⟩,⟨⟨Z139,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2686,Z139⟩,⟨(R u43 Z528 43),Z1539,Z3158,(R u43 Z528 43)⟩,⟨Z941,(R Z1788 u33 33),Z3612,Z941⟩,⟨(R u21 Z1130 21),(R (R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59) u171 171),(R (R Z3953 u14 14) u78 78),(R u21 Z1130 21)⟩⟩,⟨⟨Z163,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2792,Z163⟩,⟨Z609,(R u79 Z1591 79),(R u127 Z3299 127),Z609⟩,⟨Z980,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),Z3670,Z980⟩,⟨Z1180,(R (R Z2354 u14 14) u38 38),Z4050,Z1180⟩⟩,⟨⟨Z187,Z1432,Z2862,Z187⟩,⟨Z777,Z1647,Z3428,Z777⟩,⟨Z1027,Z2017,Z3824,Z1027⟩,⟨Z1203,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4116,Z1203⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
