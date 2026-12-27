import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 385069) (lf 52232641470535) (lf 3318163)) (node (lf 11342585993) (lf 97318524493969) (lf 53332690001999) (lf 3162439)) (node (lf 14295670933) (lf 17114325167) (lf 495453140528185382) (lf 123155503644696)) (node (lf 319523) (lf 1679437) (lf 7315726385) (lf 125358687682646))) (node (node (lf 2483200005) (lf 4094042157) (lf 123709622509721) (lf 3211543)) (node (lf 1187857) (lf 32988905898004) (lf 17114603743) (lf 3342673)) (node (lf 828750302635262088) (lf 14295867589) (lf 7047258153) (lf 15033720928)) (node (lf 88255274414894044026257412) (lf 5436465223) (lf 1876181) (lf 139653278580836))) (node (node (lf 2617434119) (lf 7449485359) (lf 14967070875) (lf 3162407)) (node (lf 1204243) (lf 4228341811) (lf 53332622934048) (lf 3342691)) (node (lf 14832607373) (lf 14430036103) (lf 8389501029) (lf 11275165736)) (node (lf 10847144904496058220550) (lf 16040714383) (lf 68727664902236) (lf 10847144904496058220550))) (node (node (lf 9739988966106397196292) (lf 1450033) (lf 139103322218715) (lf 3326259)) (node (lf 46732801122309) (lf 12685107381) (lf 55531981545509) (lf 116557896908816)) (node (lf 53328528744465) (lf 1044953874766020744) (lf 7449927727) (lf 15033983072)) (node (lf 468400752277372964) (lf 123709085556881) (lf 140754603065566) (lf 468400752277372964)))) (node (node (node (lf 1335429) (lf 876591) (lf 51682885648406) (lf 3211529)) (node (lf 112709673787525) (lf 3959857203) (lf 69825364418639) (lf 3293511)) (node (lf 1252013892092182534) (lf 4094042145) (lf 130857454854310) (lf 15771828248)) (node (lf 1368227) (lf 6241755205) (lf 60480119504944) (lf 138552827412566))) (node (node (lf 10000343173) (lf 7315365933) (lf 14564368537) (lf 3326231)) (node (lf 97316511015053) (lf 12752191654) (lf 140202699579599) (lf 3293533)) (node (lf 7969822190145161560200) (lf 15369543813) (lf 128108608659625) (lf 1335403)) (node (lf 125906229469349) (lf 7449731143) (lf 8523849851) (lf 139653412798566))) (node (node (lf 13355786375) (lf 7449600047) (lf 68725987057755) (lf 3309863)) (node (lf 3422740499) (lf 12685107355) (lf 141302345474265) (lf 3309935)) (node (lf 990895282853200012) (lf 15637995717) (lf 8389500973) (lf 13087703092)) (node (lf 11342766215) (lf 53331750412305) (lf 68726725247036) (lf 11342766215))) (node (node (lf 9731907719) (lf 401455) (lf 123709890928845) (lf 3326269)) (node (lf 99516071190675) (lf 16980091053) (lf 486445941139456036) (lf 126453501706256)) (node (lf 1319065) (lf 745551) (lf 69826438291503) (lf 1925315)) (node (lf 97318121824421) (lf 6107603027) (lf 140203706269886) (lf 97318121824421)))) (node (node (node (lf 1335443) (lf 1925293) (lf 122060287959238) (lf 3244301)) (node (lf 13758734477) (lf 1482805) (lf 123710025195735) (lf 3244363)) (node (lf 13745439023113) (lf 4026925088) (lf 1908841) (lf 11275624488)) (node (lf 29139809902597) (lf 14832771277) (lf 1007667) (lf 15033262176))) (node (node (lf 13221601413) (lf 12684992677) (lf 6376104027) (lf 3293473)) (node (lf 114910844559501) (lf 12416622761) (lf 9371954918371161194702) (lf 3244383)) (node (lf 1532059) (lf 56630687948871) (lf 1925227) (lf 17046986878)) (node (lf 8412526040113757855906) (lf 14027448519) (lf 8523833403) (lf 17047576702))) (node (node (lf 1122313) (lf 11879702671) (lf 68725987057741) (lf 3244331)) (node (lf 10335977619) (lf 4094124085) (lf 9445746397716005126304) (lf 3277179)) (node (lf 14966841487) (lf 14564335813) (lf 110016824868412175078228012) (lf 125356405981236)) (node (lf 15503581351) (lf 5436448785) (lf 69827243663455) (lf 15503581351))) (node (node (lf 84122371432581) (lf 3288703017) (lf 15101305037) (lf 3326271)) (node (lf 10268876933) (lf 8523341871) (lf 1892455) (lf 139647641436176)) (node (lf 15100813465) (lf 1679555) (lf 140203773255855) (lf 123159530176596)) (node (lf 101716168335497) (lf 1744981) (lf 17249042656) (lf 101716168335497)))) (node (node (node (lf 1409359877) (lf 1925307) (lf 123709622509781) (lf 3227925)) (node (lf 11745239183) (lf 33538661720085) (lf 140202833862871) (lf 3178833)) (node (lf 13745371906056) (lf 55531042086981) (lf 860263) (lf 1597603)) (node (lf 55528894341157) (lf 15906611405) (lf 67076786634802) (lf 126459138850916))) (node (node (lf 1543577607) (lf 15906218125) (lf 8255168603) (lf 3227941)) (node (lf 7674638247921714299016) (lf 101716906541208) (lf 53332689952801) (lf 3342687)) (node (lf 12684845197) (lf 1468229558850871302) (lf 1007723) (lf 117659019165736)) (node (lf 56628003282983) (lf 14966972615) (lf 68727732019293) (lf 56628003282983))) (node (node (lf 13745036271621) (lf 12819226767) (lf 12839492374438441861196) (lf 3195187)) (node (lf 46732801122323) (lf 8389107765) (lf 13060772241828668530722) (lf 10939924496)) (node (lf 999903581619568782) (lf 1044953874766020804) (lf 1135037413930401964) (lf 138550545711156)) (node (lf 26940786663461) (lf 14027448465) (lf 69827176546398) (lf 26940786663461))) (node (node (lf 10268778629) (lf 3288670225) (lf 9298167940976811344076) (lf 3227973)) (node (lf 117108257235077) (lf 17114325179) (lf 61029808136231) (lf 98966247473176)) (node (lf 15100813457) (lf 1925327) (lf 7449976937) (lf 15772319828)) (node (lf 8560081976655523119240) (lf 46734747664404) (lf 3227907) (lf 8560081976655523119240))))) (node (node (node (node (lf 155653) (lf 483373) (lf 47834326425623) (lf 3326211)) (node (lf 11342651529) (lf 97318390276241) (lf 69825498701911) (lf 3211591)) (node (lf 7822230218758660702340) (lf 4228358193) (lf 131407277777063) (lf 125354526933016)) (node (lf 417827) (lf 5436448837) (lf 7047094321) (lf 126458199326806))) (node (node (lf 4630683653) (lf 7315267629) (lf 14564384921) (lf 3227927)) (node (lf 1771031555610981269512) (lf 12416622741) (lf 140202699612375) (lf 3178845)) (node (lf 972865490711117960) (lf 15369609413) (lf 7047258153) (lf 15302156388)) (node (lf 99517413531813) (lf 6376005711) (lf 1876149) (lf 15435915366))) (node (node (lf 4764917767) (lf 4228243495) (lf 122060556427418) (lf 3211559)) (node (lf 1543675923) (lf 8254906427) (lf 53332622835744) (lf 3309933)) (node (lf 846764701211852940) (lf 15503777927) (lf 7315693645) (lf 15771959336)) (node (lf 10847144907794593103878) (lf 8781650092566125265038) (lf 68727664902204) (lf 10847144907794593103878))) (node (node (lf 9740061023700435124228) (lf 3288719401) (lf 15101305051) (lf 3178813)) (node (lf 10182836929063844724740) (lf 16980091067) (lf 57731139018789) (lf 117657408552976)) (node (lf 6509830169) (lf 1044953874766004360) (lf 8523735119) (lf 15302418532)) (node (lf 468396903785332744) (lf 15101206673) (lf 140754603065534) (lf 468396903785332744)))) (node (node (node (lf 1597573) (lf 876603) (lf 47834259308566) (lf 3227913)) (node (lf 11611021453) (lf 3557187603) (lf 12913153249393756520526) (lf 3342663)) (node (lf 1252047976952643590) (lf 4161241136) (lf 127558852591782) (lf 138548666662936)) (node (lf 1351717) (lf 7315497029) (lf 59380607877168) (lf 139652339056726))) (node (node (lf 11074084997) (lf 11879686309) (lf 15101272217) (lf 3195163)) (node (lf 97316511015049) (lf 1556664) (lf 14967038159) (lf 3342685)) (node (lf 155035032051730) (lf 117111747289221) (lf 15638257833) (lf 1925283)) (node (lf 125905424130181) (lf 5302181903) (lf 8389615707) (lf 16912449643))) (node (node (lf 11208351879) (lf 4058562945784431820814) (lf 68725718605909) (lf 3326247)) (node (lf 5570224147) (lf 12819325083) (lf 9445746397716005191888) (lf 3252619)) (node (lf 990895282853150860) (lf 14564335815) (lf 7315497005) (lf 116560312827956)) (node (lf 15503532199) (lf 5436465169) (lf 17249050845) (lf 15503532199))) (node (node (lf 92919001325703) (lf 3288719377) (lf 139103322218709) (lf 3162431)) (node (lf 117108257235091) (lf 1135011022429913260) (lf 468429893160960036) (lf 9664552976)) (node (lf 1319057) (lf 876623) (lf 110621361574202983892762670) (lf 16913031292)) (node (lf 101716705222823) (lf 5704933395) (lf 141304359002337) (lf 101716705222823)))) (node (node (node (lf 1597587) (lf 1433763) (lf 14899937495) (lf 3293453)) (node (lf 918828891648401540) (lf 33538661834789) (lf 140202833862875) (lf 3260747)) (node (lf 18143619768329) (lf 1614019) (lf 7047274597) (lf 12080021539)) (node (lf 55528894308389) (lf 14027432077) (lf 811091) (lf 15772418144))) (node (node (lf 13221666949) (lf 11611185293) (lf 6241869907) (lf 3326241)) (node (lf 114910844690577) (lf 12416622745) (lf 1843297) (lf 3277151)) (node (lf 1794203) (lf 56630151012359) (lf 893035) (lf 98967321215016)) (node (lf 8412526040113556504708) (lf 14966989007) (lf 8255135803) (lf 139654889193596))) (node (node (lf 13745036271623) (lf 12819226791) (lf 68725718556749) (lf 3260715)) (node (lf 1220629) (lf 8389107771) (lf 9445746397715736690848) (lf 3309947)) (node (lf 104464343318670) (lf 14027366537) (lf 139104127590605) (lf 126455917625396)) (node (lf 15503515783) (lf 6510223377) (lf 69827243663423) (lf 15503515783))) (node (node (lf 92918464454789) (lf 3288702993) (lf 16980386013) (lf 3350935)) (node (lf 12147957909) (lf 1432213954964701230) (lf 61029942616135) (lf 10200834072)) (node (lf 15100813457) (lf 1925325) (lf 1144045712696983758) (lf 125358553464916)) (node (lf 128105521160359) (lf 51132995510293) (lf 3162371) (lf 128105521160359)))) (node (node (node (lf 2483101701) (lf 1053944579064430754) (lf 14564384981) (lf 3277077)) (node (lf 13892722831) (lf 32988906012708) (lf 15101321431) (lf 3211601)) (node (lf 17593863946248) (lf 55531042021381) (lf 7047274537) (lf 14227767331)) (node (lf 55528894275589) (lf 15906480269) (lf 2072805) (lf 15301697636))) (node (node (lf 2617319431) (lf 8707709976289488437388) (lf 4501428942933745877018) (lf 3260709)) (node (lf 7674638256168252850316) (lf 4228358203) (lf 53332555735073) (lf 3162467)) (node (lf 14832328845) (lf 14430101703) (lf 1941739) (lf 123156577386536)) (node (lf 56627600613383) (lf 16040714439) (lf 68727732019261) (lf 56627600613383))) (node (node (lf 22541129293829) (lf 16040583343) (lf 12839492372788973043788) (lf 3227955)) (node (lf 29138736029701) (lf 8389107757) (lf 1876069) (lf 92368640737296)) (node (lf 122058542678158) (lf 972891882010476680) (lf 1957999) (lf 139650057355316)) (node (lf 22542605918217) (lf 123709085573265) (lf 69827176546366) (lf 22542605918217))) (node (node (lf 11342520453) (lf 401449) (lf 1826911) (lf 3260741)) (node (lf 117110136316053) (lf 1564847) (lf 495453140528414790) (lf 13087473688)) (node (lf 123705863905425) (lf 1794243) (lf 7449976913) (lf 138552693194836)) (node (lf 8560118005452542083208) (lf 50583239688212) (lf 3252619) (lf 8560118005452542083208))))) (node (node (node (node (lf 155655) (lf 876589) (lf 52232641372183) (lf 3350935)) (node (lf 1207006484530044932) (lf 97318457409704) (lf 69825498701903) (lf 3227975)) (node (lf 47830433718291) (lf 4228358177) (lf 131407143297191) (lf 126454038577176)) (node (lf 811043) (lf 6241787981) (lf 60480388137040) (lf 14362173526))) (node (node (lf 4630814725) (lf 4094009381) (lf 15101272277) (lf 3277079)) (node (lf 2951623176328392572936) (lf 846777897163456660) (lf 14967070935) (lf 3244381)) (node (lf 972878685320454292) (lf 15369674949) (lf 860201) (lf 15436374118)) (node (lf 125905692598437) (lf 7449747535) (lf 1745077) (lf 15772467302))) (node (node (lf 4765048839) (lf 7449468967) (lf 1810525) (lf 3227943)) (node (lf 3422724115) (lf 3959840795) (lf 53332488618016) (lf 3342701)) (node (lf 990879889287708812) (lf 118211393151111) (lf 7315693613) (lf 138549740404776)) (node (lf 11745435815) (lf 1712209) (lf 68727664771132) (lf 11745435815))) (node (node (lf 84122371432583) (lf 26941189333009) (lf 14832853205) (lf 3195197)) (node (lf 10182981059645083369476) (lf 12685058221) (lf 59930162274341) (lf 123154966773776)) (node (lf 6509830161) (lf 647245) (lf 8523735087) (lf 15436636262)) (node (lf 468400752277372936) (lf 1008921229322190992) (lf 140754602934462) (lf 468400752277372936)))) (node (node (node (lf 1335431) (lf 10994736881380318609442) (lf 51682885550102) (lf 3293449)) (node (lf 13758505101) (lf 3959840787) (lf 12913288357932669026382) (lf 3162443)) (node (lf 1253401) (lf 4161241120) (lf 1071984270166769830) (lf 139648178307096)) (node (lf 29140078370853) (lf 7315628109) (lf 1007715) (lf 125359358771296))) (node (node (lf 13221568645) (lf 12685025453) (lf 1008925627905638552) (lf 3244315)) (node (lf 97316510998665) (lf 1507494) (lf 17114587351) (lf 3162463)) (node (lf 155037179789339) (lf 8412670172895966150788) (lf 15638241449) (lf 16912449571)) (node (lf 99517413499013) (lf 7449862223) (lf 8389615675) (lf 16913358972))) (node (node (lf 13356032135) (lf 11879702695) (lf 53332555767885) (lf 3162411)) (node (lf 3025491222364862709779) (lf 104466222637210) (lf 8302034753247350751392) (lf 3187075)) (node (lf 14966595727) (lf 14027382921) (lf 68726792429645) (lf 117659824472116)) (node (lf 127004935774343) (lf 6510223437) (lf 1153060608667254972) (lf 127004935774343))) (node (node (lf 10268778631) (lf 3288703017) (lf 15101305045) (lf 3211583)) (node (lf 12147925139) (lf 1564735) (lf 486445941139210276) (lf 15771762704)) (node (lf 1843361) (lf 876635) (lf 140203773452495) (lf 17047249022)) (node (lf 97318121824393) (lf 6107619411) (lf 17249059068) (lf 97318121824393)))) (node (node (node (lf 873787397950718084) (lf 1532079) (lf 14497276102) (lf 3293455)) (node (lf 1216014783430647814) (lf 33538661834773) (lf 15101321435) (lf 3293515)) (node (lf 18143619751945) (lf 1630403) (lf 7047274597) (lf 12080930868)) (node (lf 55528088969221) (lf 14832738501) (lf 811059) (lf 138553498501216))) (node (node (lf 7231862348606289805445) (lf 12684992653) (lf 8255152219) (lf 3178789)) (node (lf 6493974569610265067656) (lf 12416524441) (lf 53332690051153) (lf 3293535)) (node (lf 14698111123) (lf 56630687883271) (lf 909419) (lf 13087604776)) (node (lf 1368103) (lf 16040730831) (lf 114248139091603012690067514) (lf 1368103))) (node (node (lf 22541129293831) (lf 11745419407) (lf 12839366271999406669900) (lf 3309867)) (node (lf 29138736029715) (lf 68723570860085) (lf 9445746396616225063072) (lf 3342715)) (node (lf 122056529363086) (lf 14564237449) (lf 139104127393965) (lf 12080472116)) (node (lf 8486285992611741450374) (lf 12396644407632502292496) (lf 69827243532351) (lf 8486285992611741450374))) (node (node (lf 9731907717) (lf 401453) (lf 14832804045) (lf 3178821)) (node (lf 14295441557) (lf 1564859) (lf 61029808365639) (lf 10939990040)) (node (lf 10805780625) (lf 1695939) (lf 1076488969238724782) (lf 126458065109076)) (node (lf 101716705222821) (lf 50583239802948) (lf 3187075) (lf 101716705222821)))) (node (node (node (lf 4630585349) (lf 1417261) (lf 119311441764505) (lf 3293461)) (node (lf 11745222791) (lf 32988906012692) (lf 140202833862863) (lf 3244369)) (node (lf 17593863929864) (lf 1459212463857246212) (lf 7047274537) (lf 14228414548)) (node (lf 88253503491431971867082756) (lf 8707854109071898083468) (lf 2072789) (lf 15772450916))) (node (node (lf 4764803079) (lf 3288719399) (lf 14967087323) (lf 3309861)) (node (lf 7674638256168252850312) (lf 4094124083) (lf 53332622934096) (lf 3228003)) (node (lf 12684796045) (lf 15503843527) (lf 1958123) (lf 125355600674856)) (node (lf 56628003266567) (lf 13893165199) (lf 68727731888189) (lf 56628003266567))) (node (node (lf 22541666164741) (lf 16040452239) (lf 12839492374438441812044) (lf 3277107)) (node (lf 46730922074117) (lf 68723570810925) (lf 59930162520133) (lf 98965710602256)) (node (lf 1318945) (lf 1044949476048404616) (lf 8523735143) (lf 14228676692)) (node (lf 26940786647049) (lf 15101206733) (lf 69827176415294) (lf 26940786647049))) (node (node (lf 92919001391241) (lf 3288670225) (lf 53332690034775) (lf 3293509)) (node (lf 12147925125) (lf 17114325167) (lf 495453140528414758) (lf 116558433779736)) (node (lf 1335331) (lf 1925339) (lf 7449976881) (lf 139652204838996)) (node (lf 8560118009301034123400) (lf 990910679573102740) (lf 3260675) (lf 8560118009301034123400))))) (node (node (node (node (lf 1161947396767268868) (lf 483375) (lf 51682885648454) (lf 3178761)) (node (lf 9731940485) (lf 97318457409680) (lf 69825364451415) (lf 3260743)) (node (lf 47830433718279) (lf 4228259873) (lf 130857454854342) (lf 10201423896)) (node (lf 1351843) (lf 7315529805) (lf 60480388137008) (lf 15772336214))) (node (node (lf 9463472261) (lf 7315234853) (lf 123709622493337) (lf 3293463)) (node (lf 2951695242168969052168) (lf 12752191654) (lf 17114587355) (lf 3277149)) (node (lf 972878685320454280) (lf 14295801989) (lf 15638257893) (lf 1925155)) (node (lf 99517145063557) (lf 6375989319) (lf 138553767657652) (lf 138553901154406))) (node (node (lf 11208302727) (lf 4228243471) (lf 53332555817045) (lf 3260711)) (node (lf 1812127763) (lf 12819341499) (lf 141302345490649) (lf 3285391)) (node (lf 990895282853200020) (lf 8486466157489704943750) (lf 8389501005) (lf 139649252048936)) (node (lf 96218610196615) (lf 6510223439) (lf 563017030879117372) (lf 96218610196615))) (node (node (lf 92918464454791) (lf 3288719401) (lf 16980353243) (lf 3309885)) (node (lf 10268876947) (lf 16980091061) (lf 486445941139456068) (lf 125353990062096)) (node (lf 1297089471455625232) (lf 745549) (lf 69826438291535) (lf 1597547)) (node (lf 468400752277356552) (lf 5839167571) (lf 1153061708313116862) (lf 468400752277356552)))) (node (node (node (lf 1597575) (lf 1433773) (lf 122060287959238) (lf 3326217)) (node (lf 11610988677) (lf 11289668610479358230546) (lf 12913288357382577635406) (lf 3195211)) (node (lf 18143619768341) (lf 4161142816) (lf 130857387475110) (lf 11274616867)) (node (lf 55528357437477) (lf 14027432133) (lf 1007699) (lf 126458870415456))) (node (node (lf 11074117765) (lf 15906250925) (lf 1794139) (lf 3277089)) (node (lf 114908697043081) (lf 1556646) (lf 17114587343) (lf 3211615)) (node (lf 1269907) (lf 1630279) (lf 128108541542568) (lf 16912769148)) (node (lf 6641602578041397330052) (lf 6375989263) (lf 8523833435) (lf 17046683755))) (node (node (lf 891803995215036551) (lf 12819243183) (lf 68725987057749) (lf 3195179)) (node (lf 10403094675) (lf 1548349) (lf 9445746397716005191840) (lf 3219847)) (node (lf 14966546575) (lf 15638143175) (lf 68726792429613) (lf 123157382692916)) (node (lf 11745419399) (lf 53331750395921) (lf 2089087) (lf 11745419399))) (node (node (lf 11342520455) (lf 26941055115281) (lf 139103322218701) (lf 3277119)) (node (lf 14295408787) (lf 8523341883) (lf 1062977070777794724) (lf 138548129792016)) (node (lf 10805780625) (lf 1486246157188972620) (lf 140203773452463) (lf 117661971955796)) (node (lf 128104984289447) (lf 5839151123) (lf 17249059040) (lf 128104984289447)))) (node (node (node (lf 1089541) (lf 1925295) (lf 14899929286) (lf 3178773)) (node (lf 9731956871) (lf 29140480991253) (lf 123710025162959) (lf 3342667)) (node (lf 17593863946260) (lf 1613893) (lf 57731273498665) (lf 1597475)) (node (lf 29140078338053) (lf 13758931085) (lf 679987) (lf 139653010145376))) (node (node (lf 1105927) (lf 15906349229) (lf 6376087635) (lf 3195173)) (node (lf 7674566190327676371080) (lf 101716973658265) (lf 53332690051105) (lf 3318163)) (node (lf 10403094669) (lf 1468220762757849094) (lf 876643) (lf 116559507521576)) (node (lf 25841275035655) (lf 14027448463) (lf 2072701) (lf 25841275035655))) (node (node (lf 22541666164743) (lf 16040452263) (lf 12839492374438441861204) (lf 3326251)) (node (lf 46730922074131) (lf 4094074925) (lf 6913040483) (lf 83572547584016)) (node (lf 122058542678170) (lf 15638143185) (lf 1067481769849749676) (lf 15772057652)) (node (lf 1384489) (lf 15101206735) (lf 69826438225983) (lf 1384489))) (node (node (lf 92919001325701) (lf 3288702993) (lf 16980353229) (lf 3195205)) (node (lf 99516071190661) (lf 17114325179) (lf 56631493189671) (lf 92369177608216)) (node (lf 15100813465) (lf 1794255) (lf 1144045712696787118) (lf 14227955796)) (node (lf 128105521225897) (lf 50583239802900) (lf 3195139) (lf 128105521225897)))) (node (node (node (lf 4630618117) (lf 3288703013) (lf 15101272279) (lf 3326229)) (node (lf 927837190414786694) (lf 29140413874196) (lf 15101321423) (lf 3293521)) (node (lf 119309428007061) (lf 1459221259950268420) (lf 860261) (lf 14362632278)) (node (lf 88255274378863047984037892) (lf 1695823) (lf 2072757) (lf 138553766936676))) (node (node (lf 1543626759) (lf 4228259887) (lf 14832853147) (lf 3326245)) (node (lf 7674638256168252833928) (lf 8254890043) (lf 436900847076114464) (lf 3309923)) (node (lf 14832607381) (lf 15503909063) (lf 1941613) (lf 126455112319016)) (node (lf 10846892702916925472774) (lf 16040845519) (lf 68726792364093) (lf 10846892702916925472774))) (node (node (lf 22541666230281) (lf 8781505959783715618958) (lf 123709890978005) (lf 3309875)) (node (lf 46732801155093) (lf 11658900734477227950124) (lf 59930162520101) (lf 13087408144)) (node (lf 2214797329) (lf 1044953874094915720) (lf 7449927759) (lf 14362894422)) (node (lf 216195324652584968) (lf 14027432081) (lf 69826371108926) (lf 216195324652584968))) (node (node (lf 10268844169) (lf 401425) (lf 69825498701915) (lf 3342661)) (node (lf 14295408773) (lf 2089151) (lf 468430992672604198) (lf 117657945423896)) (node (lf 303139) (lf 1053962173398220994) (lf 7449747505) (lf 123159664394326)) (node (lf 8560118009301034107016) (lf 1761367) (lf 3293443) (lf 8560118009301034107016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101a2dac5390b69 0x45a3dac3310902 0xb9415247b781be 0xa923dcc0fd035a) (w 0x17723ddc0fd034e 0xf9c20447bd8b52 0x17042c783f48f7f 0x1f0e2c785dc8f83)) (q (w 0x24a3e2c52b06b9 0x16941964397872e 0x37c14e47c78b46 0x27e12e809e8f93) (w 0xdfa3e5c55d0bb5 0x10223e6c49f092a 0xf9c1fb47cf8b2e 0x1f4e2d485c48fa3))) (q (q (w 0x1f5609780ed0285 0x1f5e24b833b0821 0x49a323c6c70c8d 0x135c27d47d982e2) (w 0x1f761f384068fb7 0x1dc23efc6cf0d1d 0x16223f0c42b0852 0x108c3bf47e38a32)) (q (w 0xbfc15347e58856 0x1fa617f82aa8fcf 0x1c323f5c52d0e05 0xcfc28547ed8fd2) (w 0x1fc619f84148fdf 0x17623f9c5a90bb1 0x10ac3cb47f58b1e 0x1fe62d485da8fef)))) (q (q (q (w 0x68c0d4879d0435 0xd0420841a9830e 0x18aa3fec4990ff7 0x1884084462b8d9e) (w 0x20060b481528fff 0x482401c0f30241 0xc841fe480582d2 0x20260b48154900f)) (q (w 0x1042405c2ed061d 0x1804313480d895a 0x189e2ce874a8c03 0x1adc34a480f8b3e) (w 0x2046106836f0caa 0xa92409c1c90559 0xbb415548158346 0x8343028656902f))) (q (q (w 0x20660e482a68caf 0x13aa40dc3e707f1 0x12b4209481d8b2a 0x20860b48122903f) (w 0x1d2a311c6cb0c45 0x1cca411c0f301ea 0x18a2412c2b3056a 0x209e08486298c0a)) (q (w 0x1052414c22b0435 0x147c381482b8682 0x20be09780d0905b 0x72c286483181de) (w 0xbde17b821a9067 0x13aa41ac44f0e15 0x6240fd483789ae 0x126c2084839830e))))) (q (q (q (q (w 0x20f62d785dc9077 0x83241fc59707f1 0x15742ef46558caa 0x4d609a84429083) (w 0x210e26b855d09f5 0xa82422c1890559 0x11d440348478326 0x212e03f81229093)) (q (w 0x12c2426c27f0621 0x54c1dc884f8882 0x165c14e43b982b6 0x214e36585f890a3) (w 0x1a4242ac0070ca2 0x214e1b7800710a6 0x13a242bc6cb0d21 0x120c20348598b1a))) (q (q (w 0x21760b284c490b7 0x217e09984670885 0xb8e17182e90435 0x13aa019c0330739) (w 0x181430148618326 0xfd42c984e68c07 0x218e0c981e08c0b 0x16a42e048658a42)) (q (w 0x21a616c831090cf 0x130a435c5490b85 0xf14262486d87a6 0x17ec2fc800690df) (w 0xa7c2cb83f68bf3 0x21c609881568bf7 0x1702439c2d90b89 0x215410648758716)))) (q (q (q (w 0x21de2c8829c90ab 0x21e643982d901be 0xb6443b487b8e66 0x1944106487d90e6) (w 0xfdc2c785c08ca3 0x22062c684e690ff 0x86a348c69106dd 0x1712170c2e505c2)) (q (w 0x17a2441c3f50b1e 0x4cc221488588f6 0x2192444c4a7110f 0x5ac05f488b84f6) (w 0x223e06f829e911b 0xfd2448c5910bb9 0x17cc0034893889a 0x120c3ee45f38bea))) (q (q (w 0x5fc0c1888e8beb 0x2256099837e8fbb 0x17a244bc5410b81 0x36c08e489985fe) (w 0x227609781469137 0x227e0458283017d 0x1712450c08b0175 0x120c3a348a38b22)) (q (w 0x4cc0a348a58e72 0x152416e85c2914f 0xdbc3ef86ae9153 0xbaa247c48f0fbf) (w 0x20c09442c98592 0x22b613c83109157 0x2252457c5650bb1 0x1f340ad8157077a)))))) (q (q (q (q (q (w 0x126c26647cd862a 0x22c618b83fc912b 0xa7c459c59509d1 0x22de2c984fa916b) (w 0x26405e48b98816 0x22f62ae85d89177 0x103a45fc08b0295 0x135c27e48c18922)) (q (w 0x19de36786769187 0xa92026c04d0559 0xeec2bb48c58316 0x159c2b488108777) (w 0x132e22284ca918f 0x13ea464c55d1185 0xf7426a48cb8b1a 0x233e2a085c2919b))) (q (q (w 0x492468c54109d9 0xff2014c1270052 0x3cc15248d3888a 0x97e04c825e91ab) (w 0xb3246bc4450fa5 0x106420948d98262 0x2376098814691b7 0x20a246fc55d0ee9)) (q (w 0x15743f94829849e 0x180e301800691c3 0xab2471c4990821 0x74c15648e5808e) (w 0x23a604c815a91cf 0xbda475c0970179 0x94c15642f785fa 0x126420948ed8556)))) (q (q (q (w 0x6d417682a691df 0x161a479c5df11e3 0xb3c46248f58aba 0x23de2ad85e8918b) (w 0xbec153825502b5 0x23ee26b84fe91f3 0xf0a47ec22b0509 0x9f437748ff8136)) (q (w 0x240e18b80349203 0xc7c1b788570cf1 0x24162a0854710af 0x241e10d82f90bc9) (w 0xe5a04fc3c1013d 0x14f42b940318062 0xd1e18a8346872f 0xcb22b9c53d0ae9))) (q (q (w 0xc4c3e3432d8626 0x1f1e20f87d68aeb 0x15da0eac18903a9 0x14ec2ab45778a7a) (w 0x156629d85588aaf 0x6ca0d7c187035d 0x61c0d841b3830e 0x1f5e15987e88363)) (q (w 0xeea414c1871051 0x14cc2a843bb8a7a 0x7060c081c08aa3 0x70a0dfc181037d) (w 0x60c14741c38302 0x6760bf819c851f 0x13622b5c5350ad5 0x5fc0cf44d98a6e))))) (q (q (q (q (w 0x6860bf81a0833f 0x1f323fec41f0ff9 0x14cc48247cd82da 0x231e29a88c6920b) (w 0x1a2ffc5ff000d 0x17f400345f78bee 0x17f6326820c800f 0x832326c64f0419)) (q (w 0x196c147420d8ca6 0x194e32e828e8c9f 0xa3a32cc659051d 0x1984147465b8cbe) (w 0x1976346836e851f 0xdba32fc68f06dd 0x1a541b746618d26 0xdbe34b836e8d1b))) (q (q (w 0x1362347c6bd09b1 0x1afc26c46938d82 0x136635d84d88d2b 0x16d234bc6d10b69) (w 0x1b4c2da46bb8daa 0x19ae366866a8b6b 0x1a02320c6cd0c81 0x1b3435646818d9a)) (q (w 0x17f636685fc8d5b 0x136232ec6cd0cb9 0x1b3c31b44d98d9a 0x199636786648c6f) (w 0x19322fbc6cf0bed 0x1b3c32c464d8d9e 0x197e367865e8cb3 0x1862305c6cb0c15)))) (q (q (q (w 0x1b2c31c46198d96 0x191636586448c73 0x1a1233cc6cb0cf1 0x1b2c32746858d96) (w 0x1a3e365868e8c9f 0x19ea31dc6c70c75 0x1b1c343467b8d8e 0x1e36380068d0f)) (q (w 0x1982106c6c70419 0x1adc30646618d8e 0x184e35b86128c1b 0x187230ac6b70c29) (w 0x1adc318461d8d6e 0x19f635b867c8c63 0x1a7a344c6b70d11 0x1adc354469f8d6e))) (q (q (w 0x1ad635b86b48d53 0x1a322ffc6b70bfd 0x19cc338468d8d6e 0x18fe339863e8ce3) (w 0x183a325c6730c95 0x19cc30f460f8ce6 0x19a633986688c3f 0xa3a319c6730c65)) (q (w 0x1da400a428f8ce6 0xdd61ba80148ce7 0x52189c3130029 0x1d9c00a46b78e2e) (w 0xc5618a80148d7b 0x521b8c3710029 0x1cd400a437b86f6 0x1b063b180148d7f))))))) (q (q (q (q (q (q (w 0x52363c75d0029 0x1db400a46cb8ed6 0x1b3e3af80148d9b 0x52368c7650029) (w 0x1d8400a46d38df6 0x1bee3a480148dab 0xdfa00ac6df0029 0x1c641bf40138026)) (q (w 0x2e005837e8dbf 0x1b7a007c00f06fd 0x1cac339437f8e56 0x1ade0be86b68ce7) (w 0x1a4a35ec7290d79 0x61434a4693830a 0x13660c284d88d2b 0x1afa0c2c1850d1d))) (q (q (w 0x1c8c360468f8e22 0x1b0638e86c68d7f 0x1b32363c72f0d95 0x1c7c36746cb8e62) (w 0x1b3e39286d08d9b 0x1b52368c6f50da5 0x1c5437d46d38e42 0x5636c80148dab)) (q (w 0x22d236cc595053d 0x64c27646df8326 0x64c40e829a8df7 0xa2c14488548e2f) (w 0xa8414e81910e33 0x1cd60e5850a8e57 0x1d26249849d001d 0x1d762ae88f31185)))) (q (q (q (w 0x1a3a3afc2f70555 0x1d4a3b0c0eb01f2 0x9fc18747638aba 0x1d9e28f87508ecb) (w 0x1e7a3b4c51f0f41 0x147c3b9476b8a3e 0x20760e585088edb 0x9f613e805f03cd)) (q (w 0x164445ac1930535 0x19d418e48f3919e 0x13a42c685c09213 0xfac1f488529217) (w 0x243e1e684c4921b 0x164c152818b09d5 0x24461fd83f501a6 0x1712489c83f0539))) (q (q (w 0x6ec42a491590ee 0x6d40f049178372 0x17f433182de9233 0x246e23b81488cc7) (w 0xdba41ec47f1079 0x176248ec3c7079a 0x161248fc91d0b5e 0x189408549218a86)) (q (w 0x9ec1884923800e 0x14cc29a8586924b 0x6040bf81e0924f 0x217e252885e9253) (w 0x1afc495c0ed105d 0x104491492d810e 0x46c0f280dd01ae 0x1542497c929023a))))) (q (q (q (q (w 0x1662498c68d0d86 0x11fc260493389ba 0x70c0f04935888e 0x13842cc493789c2) (w 0x24ee25685e89273 0x111c260493d8ab6 0x243e226890e927f 0x250632e86a308b5)) (q (w 0x2fa4a1c4e50b15 0x11344084945810e 0x177425e85630b62 0x1b2a4a3c83d0bbe) (w 0x25263d8800b001e 0x252e0438075017d 0x2fa475c06911d5 0x21c03a800b07b2))) (q (q (w 0x14cc29a8584929b 0x25461d68584929f 0x12b44a9c41b0825 0x255e2ae858492ab) (w 0x139a4acc44f10cd 0x113c262495b8a82 0x14e42e187aa92bb 0x16a4467495f8a66)) (q (w 0x25662a0895892c3 0x16ac15f86571239 0x258e2e485c1098a 0x25962a0844f1215) (w 0x52c0d683990475 0x24b410d800b01fa 0x26409981310d7e 0x56c0ab80970136)))) (q (q (q (w 0x24b6495879d0e46 0xdbc2c483ad0985 0xd24b3c927123a 0x34c18b8087035a) (w 0xfdc1fa86c70436 0x243404b80990262 0x17402b815b02ae 0x24bc495816b00a2)) (q (w 0x11ec1e983c70dde 0x1cbc49484c1098a 0x135c0e149698f5a 0x15140c781e109d2) (w 0x24bc16f80570402 0x111c4b3864b0cd2 0x249c487829112d2 0xc4418782ed0576))) (q (q (w 0x258a334c79f02c6 0x63c2c3830f0492 0x113c49389650a82 0x1afc069890292cb) (w 0x25c1fb83f511fa 0x56c48680a904a2 0x14402e8057125a 0x75c497892b02d6)) (q (w 0xf4c37384c108f6 0x13141e68929078e 0xc3c1768311059e 0x19a4227816312ca) (w 0x259a054c9271252 0x92432b89630892 0x161c16982db079a 0x58c188830f0b16)))))) (q (q (q (q (q (w 0x2a43bd87730a82 0x167c13d8929124e 0x14e42e040a98a4a 0x23f625584108cd3) (w 0x2a2481c5ad0b89 0x9042ed40a98b4a 0x9042ef492d847e 0x8c276492f847e)) (q (w 0x1a6632e869892c7 0x19fa4b2c33f081d 0x259e011831d0c06 0x3962f9861701c9) (w 0x179212fc2fb04bd 0x14dc274496985fe 0x25b623d895292d7 0x19a24b7c2bd0b31))) (q (q (w 0x193c2cc46698a66 0x25ce11085c892e3 0x25d62a683190c09 0x1702481c2d31205) (w 0x25de2a683831102 0x230a4bcc04309fd 0x4724bdc241047a 0x13a24bec05d01ba)) (q (w 0xc64486497f89ae 0x13ea4c0c3f707f6 0x26161d38983875a 0x25e24c3c67f0639) (w 0xe0c18e49798082 0x262e26b84e69313 0x13b24b1c19512c5 0x17624c6c389071a)))) (q (q (q (w 0x17724c7c5390a6a 0x259a4c8c2ef0b62 0xe34273499387e6 0x265e2d2877a932b) (w 0x25e24ccc33f0a0d 0xe942ec499b89ae 0x25aa4cec4850986 0x8842e1496b8a66)) (q (w 0xbbc186499f8a9e 0x268e26f85989343 0x22042e149a58b72 0x153c42c899e9103) (w 0x269e01081e2933f 0x2c009800f0d7d 0x25ce11189729353 0x79a4d5c5f10bc9))) (q (q (w 0x1fc24d6c19500ba 0x167c4cb49af8836 0x26c60da81e4932f 0x18161c183870c09) (w 0x177204ac0950145 0x14dc27349b3890a 0x16c42ed49b58a66 0x26e60da82ae936f)) (q (w 0x1f024ddc0130629 0x21523e0c383070e 0x113c260485585b6 0x26fe2d585c4937b) (w 0x19524d0c2d31341 0xc3a4e0c26304da 0x3c36649c385e2 0x27163c380130016))))) (q (q (q (q (w 0x2042337c66f05e5 0xfa41fa49c79322 0x272e20d89649393 0x13024e6c33f06c1) (w 0x63c27649cf8746 0x121423f868c93a3 0x121423f869093a7 0x1ec4009894893ab)) (q (w 0x275e256877c9293 0x13124ecc5410b15 0x276e22683cf879e 0x277629e85e10f61) (w 0x277e48882cf1105 0x26ee19d83411375 0x17024f0c38309cd 0xcec47e49e38b56))) (q (q (w 0xd84016835893cb 0xcb61968358805b 0x2d24f3c4770295 0xed42bb49e9812e) (w 0x27ae4bd830e876b 0xcda4c2c9850985 0x273c26249ed808a 0xe941d084fa939f)) (q (w 0xc424c2c98513df 0x714154427384e6 0x27c6251840e838b 0xfea4f9c2270339) (w 0x170a4fac31b01ba 0x189408449f785b2 0xf5c26949f9800e 0x27f6097868e93f7)))) (q (q (q (w 0xb644ffc5411101 0x280e28f873c9403 0x1312502c3d30b15 0x19d418f4a0787a6) (w 0x146447a4a098be6 0x15942d888109417 0x101c2ef85dd0752 0x283e22787d2941b)) (q (w 0x284607380f10d1d 0xa9a509c0ed0d1d 0x37c1fb4a15836a 0x28662b185d8942f) (w 0x13a250dc27f0b11 0x284a50ec4d70a26 0x25cc1884a1381fa 0x10dc1fb497385b6))) (q (q (w 0xb6447944378862 0x288612e815a943f 0xc9c1fe4a238bce 0x5cc2664a2581fe) (w 0x15b419e8506944f 0x28ae20e881e9453 0xcb22f3c4a10bcd 0xc94277402d805a)) (q (w 0x52c0138122865b 0x58c260402781e2 0x28be0b7884a945b 0x28c60b7807d0241) (w 0x134a519c279061d 0x16ec2734a3582e6 0x28e60b684ce946f 0x48a51dc16110d9)))))))) (q (q (q (q (q (q (q (w 0x107c3fd4a3d80da 0xf7426647fb8936 0x29062ae87f8947f 0xff2521c05f0239) (w 0x8e42ac4a45864a 0x292624f84cc948f 0x21aa525c33f0a19 0x5b4266486b85b6)) (q (w 0x28d2527c471149b 0x8dc2ac4a358942 0x294613d85888ab3 0x492529c2d90535) (w 0x62c2774a5581e6 0x296622783f494af 0x1d9252dc2ed055d 0x12942094a5d82ca))) (q (q (w 0x29860e581fa94bf 0x492531c06d024d 0x9ec1854a6582ee 0x29a617f82ae94cf) (w 0xd8a535c1650621 0x72c1564a6d8106 0x29c6130830a94df 0x2992539c083024d)) (q (w 0x12642f04a758856 0x29e6161830a94ef 0x6ba53dc6450385 0x6d453441af8466) (w 0x1cd253fc4ff14fb 0xb641864a818a56 0x2c00986c09507 0x2362542c779001e)))) (q (q (q (w 0x3dc36042f985f2 0x3c43604a8781d2 0xcc42fa4a8981ce 0x2a361f3840a9517) (w 0x2a3e1c6843106dd 0x13ec27f8245037d 0x23fe1ec88fe9523 0x180a549c1130985)) (q (w 0x220a54ac0d901c2 0x4c3684a97889e 0x2a66384800b001e 0x2a6e0c982d90aa1) (w 0x2a761eb83dd001d 0xa7254fc2c70435 0xb742e247198e32 0x2a8e03f81209543))) (q (q (w 0xa84145802513f1 0x1cd24fcc3f3053a 0x89c2e44aa58a52 0x9741e08572954f) (w 0xb74553829a8ae7 0x83c10a82ea954f 0x2aa61d08338842b 0x294e0bf818314a5)) (q (w 0x1c4a555c68d0b69 0x3f435b4a5394a6 0x24a613d8928955b 0xa92405c80b0555) (w 0x3b45564aaf85c2 0x2ab615882ad0392 0x2aba558c5411215 0xac44764ab3834e))))) (q (q (q (q (w 0x1c9c0be8ab2956b 0x2ace1588ab5155a 0xb2c10d81a3155d 0xaac55986b701a2) (w 0x1c9c0be8813156a 0x14220becaad0562 0x149449446b783a2 0x5f60be87278e1e)) (q (w 0x1022494c47b082d 0x11ec45e47f58fea 0x16a424185d8955b 0x2ace22787d0955f) (w 0x104a55ac0831009 0x107c2084ab7883e 0x294e0be8a529573 0x1c4a55dc3c50b09))) (q (q (w 0x155a3eec17d0fba 0x166c2abc39b0472 0x22aa55ec5cd0296 0x2afe15a88ab8856) (w 0x78a560c0830241 0x5fc0c080510a4a 0x606560870f0242 0x1bcc0c082b50e4d)) (q (w 0x60c14f41818fba 0x34c0be871302fe 0x1f7437981690302 0x5fe06988b082fb) (w 0x13520c0c2811175 0x16bc2cc41838766 0x116e1c2845a8de7 0x1352387c4831459)))) (q (q (q (w 0x163c42d4713884a 0x130a393c99d0742 0x167438d47dd878a 0x5f6529872d02fa) (w 0x23ea38dc1630621 0x108c3f8472d8a2a 0x22ee19f8aa49163 0x2a1a1cdc39b148d)) (q (w 0x145446148fb81f6 0x266e28a899a945b 0x210a523c533151d 0x14cc49848438a26) (w 0x256e28f895a9263 0x2a6a529c15f1465 0x87c4cf4a87844a 0x2a3e2298974933f))) (q (q (w 0x25da302c3850c09 0x114c3e04977870a 0x147429187988f83 0x111c226836e9537) (w 0x145426b88609587 0x17342ab814a90c3 0x2b164bd81e08aaf 0x78a563c19b053d)) (q (w 0x2822564c1bb00ae 0x17ac2f04a0982fa 0x2b361f184d49597 0x2b3e1f781050815) (w 0x6642c888af0e31 0x2b460be82a1053a 0x1eca4d4c79d1351 0x2b4e3ac870b0fae)))))) (q (q (q (q (q (w 0x47408d80c312cd 0x4142044ad582fa 0x414198885295af 0x214e0be87bf080e) (w 0x2b6632f86af0919 0x11142624adb8f5e 0x2b7e2a184e695bb 0x2b861b7844b07e9)) (q (w 0x2b8e0be86031412 0x21d6229887507e9 0xfd42e2802310a9 0x15aa42ac17d07ee) (w 0x185c0714ae5848a 0x2b02573c17d0be6 0x87c0d04ae9856e 0x2bb62b785e895d7))) (q (q (w 0x2bbe2a08859119d 0x3c00580130029 0x60c2674af18dda 0x8f412285888307) (w 0x28662c78a1895e7 0x24c257ac0df0dbd 0x2bde2c285890446 0x18e42fc8057033d)) (q (w 0xb6c2e24af982fa 0x9ce0af827295f7 0x51c12c8235153d 0x8d60ab8809028a) (w 0x13a41c585451021 0x230212cc17d09d6 0x121c2ec4809867e 0x5cc0aa48c18b5e)))) (q (q (q (w 0x2bf63458338953f 0x5f424384891021 0x1f2614487c895ff 0x2c061f083db0015) (w 0x1302581c5eb12d1 0x231a582c4c3070a 0x5f44a348c782fa 0x1cae0be872a928f)) (q (w 0x17ca48bc17d122d 0x5f400345f382fa 0x17de0be85f6800f 0x180a486c17d1219) (w 0x5f42fc460382fa 0x17fe0be85fe8bf3 0x195a32ac17d0ca9 0x5f4328465782fa))) (q (q (w 0x17f60be85fc8ca3 0x832326c17d0c99 0x5f44c0420d82fa 0x248e0be89229303) (w 0x20424e3c17d138d 0x5f44e0481182fa 0x198e0be86629383 0x3924c9c17d1325)) (q (w 0x5f44b340e582fa 0x28360be8a0c92cf 0x1c624fcc17d13f1 0x5f454a471982fa) (w 0x2a5615a870a82fb 0x2662583c5a10f01 0x17fc32a4b098a4e 0x72c29485089617))))) (q (q (q (q (w 0x2c3e2f98606961b 0x17fc31e4b1180c6 0x19140df4b13833e 0x12242ef4b158ca2) (w 0x260421a8aaa962f 0x120c2ef4aab8b32 0x1b4a34bc5990d2e 0x1e4c009800b001e)) (q (w 0x11dc2338a989633 0x2c762ca84fc9637 0x52a58fc193053d 0x23b2590c239046e) (w 0x1a8c22a48ed8566 0x845894b238cba 0x1612589c29b053a 0x2c962b185d90746))) (q (q (w 0x1ffa593c29909d9 0x87c38c47ff8bee 0x47415081070036 0x8343374b29822e) (w 0x19be0cc829a841b 0x2b9a595c4231095 0x11f43484b2d8186 0x10a41fe4b2f8902)) (q (w 0x3e619380f91663 0x143a193c4730b99 0x64c2fd4b338396 0x2cde22783f6966b) (w 0x111422785cd0f59 0x120c3de4b398a76 0x2cf62d0879c9677 0x277259fc5250e85)))) (q (q (q (w 0x3cc38449dd88f6 0x1a4434283389683 0x281e0b08a069687 0xf525a2c0df0231) (w 0x12241c386998d32 0x1fd42c488c10906 0x2d1e298855d11ea 0x215a5a4c53d0bcd)) (q (w 0x23041fa8b4b8046 0x157429883e70fa2 0x2d3420f89c4969b 0xe8c26984d1088a) (w 0x17642a383c508f6 0x15742d488f50b12 0xde41b98b490f62 0x1de43a1851b06fa))) (q (q (w 0x2d3621284d29693 0x206a5a7c5491021 0x10943bc4b5181be 0x2d563018afc96a7) (w 0x20725abc59d0f59 0x16843bc481d8a7a 0x2d6e1f7859896b3 0x19ca5aec0f10241)) (q (w 0xa125afc0e901ee 0x2d8610b82110a56 0x2d8e1b083e3050d 0x2d9610b82110509) (w 0x2d9e29e847b1131 0x48c07880e70629 0x1ffc2054b6982ea 0x2d945b0881c96d7))))))) (q (q (q (q (q (q (w 0x2cce29e8b3296c3 0x20c5b6c42b0fb1 0x19be16b866e96df 0x163427d8405168d) (w 0x14642ae87cb0bbe 0x2d1e5b087a504c2 0x200a5b8c2b5054d 0xb645ab48038106)) (q (w 0x2dd62cd87ac96e7 0x7d41544b7785b2 0x1f4215812283eb 0x1e4c384814b0062) (w 0x2a5c06f80d3088a 0x1eb4175881b1106 0x16842cd83170ef2 0xbb40ae81f509de))) (q (q (w 0x8445bb830b0622 0xa44130853b0432 0x135424c85ec96f3 0x108401880b1099a) (w 0x34c3c987090296 0x244c54b80df088a 0x1de43d682eb1106 0x13bc2d0859b062e)) (q (w 0xc44176815d03ea 0x14ec10c82110616 0x1e1c5bb829104c2 0xf142c5403196f2) (w 0x266c48641f584c2 0x1c240b18117130a 0x14c420f84230f26 0x2d843d284d70a2a)))) (q (q (q (w 0x26cc40f87b09107 0x2d843d28985060a 0x15840de88c29367 0xfa42988811121a) (w 0x17f417887ca837b 0x11642f586a30f62 0x220c0de89b30f26 0xfa4222838d0b9a)) (q (w 0x66c1fc83fb0b1e 0x14c427584e70532 0x1e9426b85150a76 0xb4416b82cf16c2) (w 0x2dcc3bc82d90f5a 0xf8c0408362837b 0x85c108841f050e 0x96422385fa9107))) (q (q (w 0x52c2af856101a6 0x2cc05887e309ca 0x2041b183c503ea 0x14c410b8211050e) (w 0x1e9426b851504c2 0x2772058c31716c2 0xf1419784bd1086 0xa1c040836306be)) (q (w 0x84405884450b96 0xc5c5b087a5042e 0x2ce52d830e8163 0x2c4211870902c6) (w 0x6f418b88830f26 0xb445b987ad0ef2 0x1e7413082cf05b2 0x24ec3d840318062))))) (q (q (q (q (w 0x14f424c85e883eb 0x220e52d830a8b97 0x17a2018c2610062 0x2845a349b38942) (w 0x17342f587b1050e 0xb3c16c87ad08e6 0x85c1088a5b0616 0x2dc24eec2610a76)) (q (w 0x1c245a387b105fe 0x984187816302ca 0x1e1c52d89dd0f26 0x168c3ce40318062) (w 0x2d1e15882ac93bb 0x1d5a401c2b71005 0x13a2018c031168e 0x29da5a3c2250452))) (q (q (w 0x9244084a778a7a 0xb4416b865696f3 0xa24145891696f7 0x2dfe301868a96fb) (w 0x206c06f85750ead 0x15d618b83730ef2 0xb4c5c0c2db1021 0x2c3e58780609707)) (q (w 0xa125c2c2250621 0xc610b82110062 0x178a5c3c163061d 0x1e1a5c4c53d05fe) (w 0x39c3394b8b88fa 0x2e3e31c8650971b 0x2e462d5844b0b81 0x19dc32f89899312)))) (q (q (q (w 0xe0c4f783d50d36 0x13a4273858b004a 0x1e9426b82610a62 0x179a33bc54116c2) (w 0x1c222f3c53d05da 0x107c211879302c6 0xa740698b2a93df 0x2d940fb82ac9727)) (q (w 0x3643ff40318062 0x11c0f681d483ef 0x1cb41978b6283db 0x7b40da8211084a) (w 0x1e9401881ef042e 0x2d942d0879d16c2 0x2dcc2d2875696c7 0x10a438481630622))) (q (q (w 0x256c5ab4b9584c2 0x7b45ca835f062e 0x1e4c396832f042e 0xc40da81ef16c6) (w 0x2d942d0879d09ae 0x13ba5b1cb610f4a 0xfd20f4c1ef03d2 0xc5c23d85ed0996)) (q (w 0xf140f488bd0b36 0x16243ce858d0b26 0xa142ae88c309fa 0x98429d82170422) (w 0x2d843d28031036a 0x14642e78b630ef2 0x1c22265cb610f4a 0x10ac19487870aea)))))) (q (q (q (q (q (w 0x1d0c3ce81e9083e 0x1e9429d851d0a2a 0x132c5b1803116c2 0x2e5640b830a8997) (w 0x1d5c2cd87ad05b2 0x7ac130879d13ba 0x2d443844b978062 0xc5c20f842b0f0e)) (q (w 0x23245cb4b518ef2 0x1e942658031036a 0xa12265cb6516c2 0x85c10888c983ae) (w 0x4a426385e896cb 0x34c0ae82ed0bce 0x2ddc1fc83110616 0x7b4130853d07ce))) (q (q (w 0x2d8426587b1042e 0xc5c0f58b630ef2 0xc45b2874303d2 0xbb42e541298a76) (w 0x4a416c87870616 0x27743ab859b0f5a 0x1e7426587b104c2 0xf8c0f783608253)) (q (w 0x7b41088287050a 0x1e94396832f042e 0x131e01881b516c2 0x15d2094c1290856) (w 0xc429d81e90652 0x85c108828516c6 0x107c3c381290e12 0x8440f782848997)))) (q (q (q (w 0x1d5a2bac031042e 0x1eb45a88b658b3e 0x2841f1867706ba 0x1cb41978575050e) (w 0x844265879d0a2a 0x85c01881ed036a 0x1e4c5b18b610f4a 0xa1c2638792850f)) (q (w 0x1eb416c8912850f 0x1d5c2cd831701be 0x84414289dd03d2 0x1de4018853b042e) (w 0x1e4c094870916c6 0x215a094c2870f3a 0x16ac50484ff0666 0x8c06c838b0b1a))) (q (q (w 0x245454b85c50b92 0xc40da853105b2 0x113c26d8b610f4a 0x2dd40948b630ef2) (w 0x2a5a143c5a30eae 0x166c18b87ad05b2 0x1d0c4ee81e90eae 0x14ec26d82870a3a)) (q (w 0x1de45b087a50062 0x1e1a0f4c12916c6 0x13ac0de82991036 0x145426b8b630ef2) (w 0x2d843d281e90f3a 0x1454130858a837b 0x2d843d281e90f3a 0x15844084287878a))))) (q (q (q (q (w 0x2e2a263c5310667 0x111c26284bd13de 0x2c41ae83c5098e 0xb440de83170632) (w 0x85c0f682cf168e 0x230c1d484d70ef2 0x4a428a872d065e 0x6d45b087a50f3a)) (q (w 0x7a414885a70062 0x7ac1308b9516c6 0x218c3a181ef0062 0x145401881b504c2) (w 0x2d843d281e90f3a 0x58c40187088163 0x131a0dec12902ba 0x13145a382bb088e))) (q (q (w 0xf140de8311061e 0x13ac1c5831706ba 0x85c0f68261143a 0xea426b8b630ef2) (w 0x1454396832f1186 0x1e940f4879d0252 0x2c43ab81b516c2 0xd72265c03103de)) (q (w 0x7b418b84e5050e 0x1e74396832f042e 0x6d45b087a503d2 0x1eb20f6c03103de) (w 0x24440f7c44f0b3e 0x14545b1877903da 0x1e940f4879d0252 0x2c43ab84cb16c2)))) (q (q (q (w 0xc42018c03103d6 0x98401882cf037a 0x84414280b10eae 0x58c5a04031842e) (w 0x4a614c83108163 0x170a0dec44f10f1 0x90c40841e98b52 0x7b62ff864883d7)) (q (w 0x12f210bc2ed1481 0x37c48942858906 0x15142a18810850f 0x15d618b88d28997) (w 0x169e06080970ce5 0x78a33bc2890535 0x9b40f3491189f2 0x101454849ef831e))) (q (q (w 0x180a5a0c4d71336 0x17402b80bd0b4e 0x4622d3c03100a2 0x13aa5a8c10501ae) (w 0x1cb25b0c1950636 0xdba5b1c1bb066a 0xbbc4db4b758912 0xf5434d864d16ef)) (q (w 0x28b42a283a10372 0xe1c2cd879d1086 0x14c42ae88f50fc6 0x57c3a1827b0a4a) (w 0x1145464b8b8e12 0x17e42d3810703ca 0x2e56298869106de 0x2e5e2a186050b15))))))))) (q (q (q (q (q (q (q (q (w 0x64c26f800512e1 0x19140f281e70386 0xfe427281e092e3 0x25c402b81150386) (w 0x1de24b8c64507d2 0x16bc4b88b998b3a 0x15942b186511022 0x162c2c485450a86)) (q (w 0x1c244c8827b0a62 0x91432b49718a4a 0x16bc4f781e50bb2 0x1a6c350865f0b4e) (w 0xc44a5853107aa 0x1bb43c983e302ba 0x225234dc99102be 0x28642034895883e))) (q (q (w 0x18145cc4a198742 0x14944b88a190d36 0xf8c44a878704f6 0x1c24239815f0dda) (w 0x2d4234dc79302ba 0x14c41b78b950b4e 0x10943bc8b9712e3 0x11ec2448487099a)) (q (w 0x166c3ce89ad0d36 0x252c5c588950f0e 0x9ec292803107c6 0x57c376815d0e86) (w 0x1a6e3c9870908e6 0x198c15c8a1510c9 0x1d0c13d85310b3e 0xb5c3ab4b8b8b6e)))) (q (q (q (w 0x166c3ce859f1716 0xc3c15d82ed05e2 0x1d0c13d869b0622 0x204421887bc8d37) (w 0xb4c182856512ee 0x161c2c58b250b82 0x21ac2988541119e 0x112c5ac4b8b8b52)) (q (w 0x17142e1838d06de 0xbc418285630cae 0x14c44c887bd0bb2 0x2e2c3ce85a910d6) (w 0x1e1a5acc52504f6 0xc2c1698aff1612 0x16242a385650bae 0x9ec298853d0b16))) (q (q (w 0x2e5629285a910d6 0xc145cdc57b0ff1 0x134422287d30b82 0x2d6423d8b95078a) (w 0x2e2c3ce815d0b52 0x2d225acc52504f6 0x11ec1e282ed169a 0x157445e87e31482)) (q (w 0x5745c58b590f4a 0x16a43a1827b0a4a 0x112c5a984d49693 0xf144bb8811088a) (w 0x15042c58b250b82 0x16a43a185250a62 0xbc43ab816d13ba 0xc4418789a105b2))))) (q (q (q (q (w 0x17b42d4886b1692 0x173c13d869b0f5a 0x1fe234dc7430f26 0x2cf25a4c8110576) (w 0xf8c2664b3d8a82 0x131432b891c969b 0x8a459c82ef05e2 0x17bc1878935059e)) (q (w 0x173c29881630622 0x215a5a9c7090966 0x16bc1fa83f701ba 0xf1c2bd85d90b1e) (w 0x1c2429884bd079a 0x2d661c684c48af7 0x1d0c34d827b16a5 0x2e2c5ab87789717))) (q (q (w 0x30c020810a96af 0x169c08d811d03ca 0x18a40b5894b12e2 0x58c49a897d123a) (w 0x161c2b180310a62 0xf4c37683cd078a 0x9ec29287090b16 0x1e922d3c7ad1732)) (q (w 0x2d5c2d349719396 0x2d222d3c7430d36 0x12145a982670afa 0x113c3e9857b08fe) (w 0x151c2a485410a62 0x15ec59e87788af7 0x22bc15d8b808af7 0x2c9429888af8f7a)))) (q (q (q (w 0x17042e184510892 0x2cf62d485250af6 0x1e1c2c2855d12e1 0x2cf423d8483096a) (w 0x15ec2e0844f0ef2 0x149434d85a70b52 0xbfc4d9457b8e86 0x1a6e3d885a78a7a)) (q (w 0x14f44d949718af6 0x1e4a4d9c7b105da 0xbb42f4497192e2 0x11ec2bd87b10a7a) (w 0x16ac21885c0967b 0x219422381ea9693 0x1e743ab877905ae 0xaec2cd859f0b3a))) (q (q (w 0x130c1888b05078e 0x1c2429881630982 0x178a5a9c9710e86 0x1ec429e8b578be2) (w 0xbb44b884b30af6 0x43c3e8457b96a6 0x112448e4b538f7e 0x180a5c0c4c10986)) (q (w 0x2e1a5c5c105020e 0x2cf44b887090af6 0x15ee4b88709170e 0x25c62d682d50b85) (w 0x15ee3a1827b0af5 0x207259ec4511021 0x2e763d28b958a56 0x15ec2c48b9f8aba)))))) (q (q (q (q (q (w 0x1e941978b329743 0x22f45d2c4071747 0x2e9e2bd85af07da 0x2e725d4c5310d31) (w 0x2ea45d5c38711ea 0x15ec0af8ba11432 0x1e725d0c709174e 0x20443d28543161a)) (q (w 0x1624114855d0ac6 0x15ec298853d0b16 0x2eb616b8b649753 0x28645d68bab1021) (w 0x2e9c5d083111752 0xbbc178857b0a62 0x207640e87a49743 0x2e845d3c5110a32))) (q (q (w 0x17ac2f34ba18af6 0x1e4c5d087b10bcf 0x1f0c2ae8ba49743 0x2e8434d857b0bbe) (w 0x15ea5d0c7ad0f26 0x126c55b4ba9974e 0x111416785cc9757 0x2ebe5d587868b9b)) (q (w 0x13f25d0c7931742 0x1fd42c68107162a 0x2e745d8c55d117a 0x15ec0eb853105de) (w 0x1ec45d9cba90e12 0x2ec45d24bb58bce 0x75c29889910f86 0x1a6c384857b1752)))) (q (q (q (w 0x1eb413a8269176a 0x2ec615882aa974b 0xe41458ad115f1 0x47414e82a1003a) (w 0x14c406f8287022e 0x1d5c46d87790e12 0xbbc328849b1762 0xc1c18185e70f62)) (q (w 0x9d42bd853105da 0x2e7c2ef45e784d2 0x17ac53b4ad18af6 0x1ec42f38ad094ef) (w 0x88440845e794ee 0x2e942f3878694ef 0x179e3d687931742 0x16a4178886b1765))) (q (q (w 0x26ce3c985e71366 0x26cc568c7bd0d35 0x2e724d9c5e70f26 0x1ec42d4857b117a) (w 0x1e1c3c982ed0b96 0x1e4a2e5c5e71366 0x172e2e585e715a2 0xc2a2f3cb950af5)) (q (w 0x16124d9c2db04ea 0x192c48e85890446 0x90c0228b15037e 0x16bc2d884fd09f6) (w 0x1e9445e855d0b1a 0x15ec0eb85310bce 0x206a568c5cb1752 0x3741ad8af9862e))))) (q (q (q (q (w 0x41408385f9065e 0x1efc2168691080e 0x14c41f8844707ce 0x1e1c38485cb0966) (w 0xf142608b051732 0xf4c3768081078e 0x1c240b184c30af6 0x2eb41884b9d8b96)) (q (w 0x12b45ce4b9f84ea 0x14f456887b10bd2 0x2d925cec7ad05da 0x111c1e3881105a2) (w 0x2c14186827504d2 0x58c5c384c10986 0x1eb438485cb0a62 0x2e763d68b99173a))) (q (q (w 0x14f43d882ed16ad 0x2e742db85cb0966 0x2e243d84ad195a2 0x16dc25985f11713) (w 0x2e742e58ad10f7a 0x2a0e0b18a828b97 0x1162568c0df16c9 0x12245b2c6610d4e)) (q (w 0x2e862e58531173b 0x2e825d2c53d1595 0x2b4440d87d10712 0x2e943d884870e12) (w 0x172c23d87ad0f26 0x2c8c1c2858895a3 0x16125d0c531060e 0x9d457f8385071a)))) (q (q (q (w 0xbc41778ba10622 0x121c24485310bae 0x10942664ba18b96 0x1eb45688b98974b) (w 0x2e661c48b6495a3 0x1e1c2e5847b156d 0x1ec2568c79315a2 0x19525b3c48316ce)) (q (w 0x274c16782690f92 0x113459c8b9f0b12 0x58c2e58531096a 0x12cc2e785ef0e12) (w 0xf34012890c9673 0x13141fb83fb0bf6 0x14c4242855d1672 0xe42e585e70f4a))) (q (q (w 0x1d5c06f8117023a 0x179e38481630b3e 0x14f42f388990f61 0x2b443d685cb08f6) (w 0x172c5b387868bcf 0x2ce44b685ca9673 0x179e56885e70ef2 0x147c4b6c59b0f39)) (q (w 0x1e922f3c7ad0bce 0x180c19783351666 0x43c06b80dd151a 0x1342568c57b0e12) (w 0x1f442228b3387c6 0x121c43a836f15a2 0x1ec42f685a90912 0x14c40af86ed0b4e))))))) (q (q (q (q (q (q (w 0x1c242db85cb08f6 0x5743c383e70bce 0x2d242a089dc95a3 0x1e4a4eec5e70b96) (w 0x6742764b3995a2 0x17041b783f30c7e 0x14c42d4848910d6 0x3742e5857b03ae)) (q (w 0x1a6c2f385410e12 0x168c3ce8a8f13ba 0x1ec25b3c5e70eae 0x17e434885a70912) (w 0x114c0828107003a 0x206c3e88117023a 0x14c44ee8b3916ce 0x1c243c387930b96))) (q (q (w 0x162a4eec7570bce 0x16943bc4b39870a 0x2c8a4eec9dd0eae 0x121c3e985c30a8e) (w 0x169c3d885a90912 0x1e4c2e5853115a2 0x27742f382d90f0e 0x942a4819e95a3)) (q (w 0x2d9e15088cf0b86 0x151c2e083850b09 0x179c5d087d2973f 0x2ea62f487b09743) (w 0x2ca417680df1742 0xb64188830d04d2 0x172c23d85310a7a 0x27742f387090f0e)))) (q (q (q (w 0x85c3d249dd95a2 0x29bc5d887b1042f 0x179c2bd82b10b4e 0x15042c245a78f26) (w 0x111420f84ce95a3 0x11ec16c85ed0fa6 0x27743c985b70b96 0x179c2e785a70eae)) (q (w 0x1e4c34d879302da 0x29bc10b8bb08b4f 0x85e2f3857b0562 0x85c3d885f10bc1) (w 0x16dc2e5847b0a7a 0x85e2f385a70966 0x277617882ef0ca9 0x175c4548b9f13a6))) (q (q (w 0x179c2e585310b52 0x11ec29e82ed1752 0x85c3ab85a70b96 0x169c10b87571506) (w 0x15ec5d385e70e12 0x298c5af8124842f 0x5c410b82b30856 0x232c3e5457b842e)) (q (w 0xacc15545a78aba 0x2a322f3c2170b97 0xf9c43a47099336 0x2ca6215812490eb) (w 0x25b25afc42b042d 0x25b615781b51116 0x1d5a5d0c0e7042d 0x3c410b496d92da))))) (q (q (q (q (w 0xad44b687429753 0x74c157496d842e 0x1eb4176896c975b 0x291a4b6c7930af6) (w 0x224430185db075a 0xa7c18d85910516 0x34c36f87d11036 0x14401d8b5f0246)) (q (w 0x1e74432819303ce 0xc2c5b987790b36 0xad43a1827b12da 0x1e4c2bd8757042e) (w 0x2e34092496d8f5a 0x2e3610b8b5f0052 0x85c5c68b5f14c5 0x85a4b6c79312da))) (q (q (w 0x2d7c3c94b8d82e2 0x1e4c5c6896c9767 0x52a4b6c793175e 0x26e40f240938126) (w 0x2ebe18582ed171b 0x2ebc13c8a2f0dd9 0x19cc5d0812300a2 0x15ec3ab817105b2)) (q (w 0x1caa5d7c743042e 0x2ed629882a1031a 0x34c09180650125 0x84418582f1176a) (w 0xdc222821706e6 0x34c03281228127 0x24b413c872b0dda 0x2ebc01b809304da)))) (q (q (q (w 0xb643e985a90a62 0x2d7c2bd875702e2 0x9c10b82b50e86 0xb643e9844516be) (w 0x85c2bd875702e2 0x24c4968bb486e7 0x4945d780d3006e 0x16a43a18bb30052)) (q (w 0x85c1b981710fa6 0x16dc175875705b2 0x25b42bd82110432 0x2e8433940938f26) (w 0x49c014812500d6 0x5c41b980931766 0x25b42db82eb042e 0x1e4c2bd82110432))) (q (q (w 0x24e1d4836e8053 0x233a10cc46d07f9 0x1a6a1b9c6510b5a 0x1494014c7930052) (w 0x207428c80288af7 0xa4288857b0e86 0xbb43de87ac8053 0x120c3d885e70b3e)) (q (w 0x6c22bdc0290f62 0x28bc1a880350b36 0x19cc5d480871296 0x1bb4097807f012e) (w 0x85c018821102ca 0x173418840318052 0x6c6014853b0982 0xc60ad803102ad)))))) (q (q (q (q (q (w 0x1de450683cd128d 0xc2c2b28b7305ae 0x14c43e185df107a 0x6c2108c0290906) (w 0x158c59e40318062 0x2abc3e984491152 0xc43d685a905b2 0x17bc10882ed05e2)) (q (w 0x12cc258853104f6 0x1d5c1ff837d06f2 0x1ec424189910af6 0x85a018c7430052) (w 0x13f2018c03102d2 0x157445e81b18b1a 0x2e540da87a50423 0x85c014848316e2))) (q (q (w 0x21045d1885a86a3 0x120c1a882ed0f86 0xc63d880310052 0x1e741a8ca7d1115) (w 0x1f5c3ab87430b36 0x2e242f88031042e 0xa425980310b9e 0xdf615a87e886f3)) (q (w 0xc6018821706f2 0x13f21bcc451079d 0x19ca1e7c2430492 0x1bb402380711256) (w 0x5740b280b10242 0xc34058c029042e 0xacc15582ad05da 0x2e4c10b44b1842e)))) (q (q (q (w 0x1e72298c0310f0e 0x6d43d2888b1612 0x14c42c882af117a 0xbb401887870a7a) (w 0xc440b286ed02ba 0x12c43ab802904f6 0xc43c3853d03ea 0xad415541f585da)) (q (w 0xbb410b81f50e86 0x14c625689aa83eb 0x2e4a29dc53d1275 0x14ec29ec7b11122) (w 0x5740188787042e 0xa418681650dda 0x14ee258875703ea 0x1bb429d82ff0a79))) (q (q (w 0xa4186815d02ca 0x1d5c0188787042e 0x4920fac1f50962 0x7bc26044b18846) (w 0xacc3bc82ad0162 0x2c601482170b4a 0x5740b28b2b0dd9 0x1d5a0f7c029042e)) (q (w 0x108c41540b18162 0x2ea40738673042e 0x2614263453b842e 0xcbc3d284d709f6) (w 0x166c20a88b10f3a 0x7bc2608b05088e 0xc43c382170846 0xb643d682d105ae))))) (q (q (q (q (w 0xa40fa8b730ef2 0xc43c3853b0162 0x2c61e2835a8053 0x104a0f7c2290b15) (w 0x1e1c10b81f58846 0xa6014847b0062 0xa2018c1651465 0x2e9c0144217967e)) (q (w 0xea42c44029842e 0x1a0c5548339042f 0x101c08281070bee 0x1952263c3e70f7e) (w 0x46229dc68d031e 0x79229ec057020e 0xce401e857b808a 0x1a0c5c5840b0b9b))) (q (q (w 0x85a2f3c65f06de 0xe8c2c446738742 0x10dc2f3869b875a 0x177c2b286628ddb) (w 0x131c38689910f7a 0x2bfa3a1c30b124e 0x11643fc82d30aca 0x19742f386a30e1a)) (q (w 0xe243a184370d36 0x249c1f383f707f2 0x1d922f3c27b0616 0x25c36d474382be) (w 0x102c34585cc8eaf 0x1de602b81110c06 0x43c205832f0a1d 0x6d415782ed061e)))) (q (q (q (w 0x131c34d877903ca 0xf9c4d6877981ae 0x2cb23c3c27b09e2 0x1efc20387938086) (w 0x151457f479d87ce 0x175c2c485870c0a 0x1e9649382ef05e2 0x38c2e680c31519)) (q (w 0xdbc348861f0d0a 0x1e7434d84870c3f 0x6540f347ad924e 0x15045a447b18032) (w 0x1c34565861f0e16 0x1e743d6847b0d36 0x1e1c3808b970f62 0x13c4148827b124e))) (q (q (w 0x252c417868e8f0f 0x1b6c01b83e30f5b 0xdbc3a1816d0c06 0x1d043a384870f4a) (w 0x1ec6263869b172e 0x1d142a08b4915b1 0x1a6c3d885cf1596 0x1d045cb84c708f6)) (q (w 0xbd416647b18e76 0x1a3c170821b025e 0xa438880970132 0x2fc4a580bd0116) (w 0xb3636d83e302f2 0x35c3d8881d84fe 0x1e1c37b873b01ba 0x3743bc478789e2)))))))) (q (q (q (q (q (q (q (w 0x1e1c39e870304f6 0x131a3bcc4f107ce 0xfdc1fc83890dda 0x24da376c92707ce) (w 0x16bc46085990aca 0x17dc32f864b0192 0x10c2e686830d16 0x1e1c50c82168f0f)) (q (w 0x2c0a10bc407124e 0x112c38587878942 0x19cc2e686830cbe 0x1efc20382170e1a) (w 0x1bb449383f70712 0x19ce1f383f90636 0x1c343d289b30bcd 0x1a8c22c831b0dda))) (q (q (w 0x9ec493869b0cba 0xfdc21b83f90712 0x173c24645e787ce 0x1a6c33086b30bce) (w 0x1bb43808673086e 0xfdc1c4827b124e 0x179e1f383f90636 0x1a6c339cb430815)) (q (w 0x131c0028105086e 0xc6c1fb83890f62 0x20743a083e707f2 0xa442f386f70e76) (w 0x17401281e68f4b 0x1cf4381827b0dda 0xf9c3bc83f90f4a 0xe9c205477989e2)))) (q (q (q (w 0x1de23d8c7bf0f4b 0x1bb438142a38546 0x9ec0f2801d0bce 0x74c50983e707f2) (w 0x13c414882ad036a 0xa8e151877901a6 0x102c0228b7f1551 0x37406b810f03ca)) (q (w 0x1c2a3bcc3e7022a 0x1c0c2a0881d8b3e 0x1de613d830f0ef2 0x16fc2cf85e70f3d) (w 0x16242c3877907ee 0xa441f3827b0616 0x1d0c166477989e2 0xbb43bc86f70e76))) (q (q (w 0xa8c281855b055e 0x89432a42cd8a4e 0x79c2ff82430576 0x41c187831103ca) (w 0x6823bcc10f0222 0x7940f08115170a 0x24ee50483f4926f 0x1f8c2c38387148e)) (q (w 0x180c31e893709f2 0x102c34d83350bfe 0x3741f387790f7e 0x251e13d892701ae) (w 0x2e2c30183350815 0x1f042a3858a92db 0xc7c21889c88f83 0x2a324d9c67f06de))))) (q (q (q (q (w 0x6ec19a81e50072 0x12c12a81d48377 0x29a417f89c982b6 0x277458b4a0d82da) (w 0xb0415e830a9427 0x291c2734a338cb6 0x10e4348831907ea 0x1de43df840b074e)) (q (w 0x14e406b80dd07ce 0x17fc2fc8a330b32 0x35c06e83e712da 0x287253ec4d70376) (w 0xb7c0ce85990b76 0x2d1c31e86671466 0xc3c18885ff0576 0x16ee26b810f1336))) (q (q (w 0xfd2162c2c50875 0x1662333c319132a 0x265629c820b0ca6 0x214c0ec83ad1185) (w 0xfcc22584eb0d22 0x9b41f386551206 0x17e42ff84d704c6 0x1c4ca80d701ba)) (q (w 0x135c06b80dd07ce 0xc3408787b09657 0x166422582c10d22 0x19542d6890305a6) (w 0x3741f385ff0bf2 0xc7c57047b181ae 0x10d42cc4ae18cfe 0x17fc3558a3308b2)))) (q (q (q (w 0x76c4614b3d92da 0x197459fc53512d6 0x10dc1d384590d46 0x4145a887bf0816) (w 0xfdc1c48291167a 0x135c1f383f90636 0xcc44c14b3d96c6 0x14e41b7898390a6)) (q (w 0x25b42ff8a330b32 0x153c50e4b5f87ce 0x2dce0dc81db1022 0x230c0f0818f118d) (w 0x76c4b58b7296ff 0x16a42cc828d16fe 0x2cfc32f4b7389ae 0xe9c5b9848d0d5e))) (q (q (w 0x4145a887bf0816 0x135c1f3844b16be 0xa4459e8b3f96c6 0xfe418d83f70712) (w 0x12845064b3d87ce 0x2d7e1d487f2941b 0x18a384c3350e11 0x260c3484b6382be)) (q (w 0xf9c00385f9132a 0xc6c59e86ec9307 0xd1a59ec3e707f2 0xd7405e83bd012e) (w 0x2cf613d8b3c877b 0x2e2c21b86ab08b1 0xfe41c4840b080e 0x11625b9c3e707ee)))))) (q (q (q (q (q (w 0xda419c4b8586d2 0x1a2c3558b7308b2 0xe2408c81071716 0x2e261f383f707f2) (w 0x9742828a690775 0xb34151835d017a 0x130c55484068547 0x1bb43da8ac2859b)) (q (w 0x45c5c5827b124e 0xfe418d83f702c6 0x76c5bf4b9387ce 0xce4246820b12d6) (w 0xe9c34086ad0cba 0x116459f86ec8417 0xfdc1c4820b0d46 0x10dc1f383f90636))) (q (q (w 0x46413d8b9300ae 0x2e4c59e420b8816 0x1bb630780628d5b 0xcc4460854116c9) (w 0x2cf6421855d11ea 0x13c459e8a0d0e8d 0xfe43a083f70712 0x2cf6356873b07ce)) (q (w 0x102c08c803d0671 0xdbc3488b8b0d0a 0x2cf426384370d36 0xfe418d83f70712) (w 0x131e356874107ce 0x10c450688410e8d 0x2d4408e8983060e 0x1c2429783bd00a2)))) (q (q (q (w 0x136c1ff84f109ae 0xc6c1fb8389062e 0xf9c1fc83e304c2 0xef613f86db02e6) (w 0x41c18485f906e5 0x2d4408c811d1712 0xef439f82a300a2 0x9a436d83e302e6)) (q (w 0x131c130827f04ea 0x136c148810d0e76 0xfe43a0831b062e 0xb32151c6ad07ce) (w 0x1a2c1b78b2f0f6a 0x4140838b8b0bf2 0xa8c0b18447022e 0xe2418d86ad0e82))) (q (q (w 0xa8e1f383f707f2 0xa8c148827b14f9 0x102c02b857a859b 0x17321b9cb8b0c06) (w 0xf9c3df840b074e 0x70c1048778877b 0x41c0f285f70c86 0xdcc34583bd0222)) (q (w 0xef606b80dd07ce 0x170a263c5371329 0x78c2c684df05a6 0x131c0e187b10ca2) (w 0x17e42fb80070c86 0x3741f38111020e 0x137e131826d01ae 0x1a44328844b1205))))) (q (q (q (q (w 0x1ab622589be8af7 0xef24dfc27b0ef1 0xa8c16683bd84f6 0x1c2638778859b) (w 0x3741f3810709be 0x1a4226fca8f01ae 0x2c1426083a1088e 0x29f61f384c3080e)) (q (w 0x2cbc56186050989 0x1c2638a7d0902 0xf9c0838b8b0bf2 0x196c2cc4b3d82c6) (w 0x2d043a389910b5e 0x17fc4c18643141a 0x199c27881070bee 0x1d124c1c3e709ae))) (q (q (w 0x2c0c10182070af6 0x121c2cc87470cb6 0xdbc2fc85ff0872 0x102c23d8331066a) (w 0x25b433389830f7e 0x260e3a083e709ae 0x21c00584710295 0x26c09781330d1e)) (q (w 0x128436d815b02ae 0x74c12387470146 0xabc32a808513ba 0xbb416782bb05b6) (w 0x5b43a0830f0622 0x252c4fe42478052 0x29a40ab81d307c6 0x1b6c25089fd85fe)))) (q (q (q (w 0xeac3f980a50e8e 0x101c57e83a10752 0xeae0b6873f07ce 0x15ee3a082690af5) (w 0x2943a389fd0db5 0x15ec1d183af0912 0x267c04283ab08f6 0x1d14547824704c2)) (q (w 0x17fc308816d0b3e 0x4440838b8b0bf2 0x260c39f80d3021e 0xa4415180dd01ae) (w 0x2d2434c40a5859a 0x170a123c5410b16 0x1d0412343ab8a9e 0x91c13087ac848f))) (q (q (w 0x5740af86db07c6 0x2d5401b803d0236 0xe9c2cf8745151e 0x260c05287bf0816) (w 0x34c14883e70e76 0xb3415180d701ba 0xdbc18c83f4814b 0x120423e86031586)) (q (w 0x46c3df840b007a 0x1d040528163167a 0xa8c06e80d7059a 0x196a052c29107ce) (w 0x196a123c591058a 0x8f40e142a38582 0x1972160c1e303ce 0x11645b986a3074e))))))) (q (q (q (q (q (q (w 0xfdc1fc8389086e 0x2e2c56142c587ce 0x12dc2408117059b 0x4622bdc3e707ee) (w 0x18465c5860300ae 0x102c34cc04503c5 0x196a3d6c10700ae 0x28224c1c1a10406)) (q (w 0xe2408389fd820a 0x9413d81e695fb 0x170a59fc01d1607 0x2cfc57e4b518b5a) (w 0xf9c1fb8b8987f2 0x8040e14b958f7e 0xb0457581a103ca 0x190c31e8947172f))) (q (q (w 0x4444a3c5f70bfe 0x2941488b9501ba 0x2e563df8107020a 0xf9c1fb80a51711) (w 0x1a741ea85849713 0xc7c29985350cf2 0x17402f84b710ae 0x102c08c8117074e)) (q (w 0xfe421b83891712 0x2e5405283e707ee 0x37406b89469713 0x2e240888291020e) (w 0x2bac3d64947814a 0x2e8631f83730c06 0x18ec00381a10f59 0x176a5d1c205098e)))) (q (q (q (w 0x78c5d3c5b109f2 0x18f457589c1060e 0x8942ea830a9753 0x28cc27b81a10b32) (w 0x18f45d481e503ce 0x2ea61d385ff16aa 0x2ea419a827b0b99 0x1a2c20583a70236)) (q (w 0x25ba5d4cba31742 0x16c44db830d09ea 0x25be13689c113ba 0x28cc2ea84f70b31) (w 0x18f44b7830f126e 0x15c08a85ff16aa 0x1ae424689379752 0x37406b8ba11746))) (q (q (w 0x102c1d38291014a 0x2e5421883e7128e 0xe9c5d18ac31712 0x251c5d08b950816) (w 0x2945c480dd01ae 0x26ca4b7c3e70522 0x24da4dbc48d06ce 0x35c5d1840b074e)) (q (w 0x2e8c4db83e701ba 0x2e8435c840b074e 0x24de1f380dd01ae 0x2945c48947172a) (w 0xe0c18f49478522 0x19fc4a38163098a 0x2e2406e80d71742 0x25bc1fa8291014a))))) (q (q (q (q (w 0x2bac0f2494787ce 0xe24504496f83c6 0x2e264358810936f 0x251c05285a30e79) (w 0x251e00e8a08814b 0x4641d3801d10ad 0x7408e4b958816 0xfdc2bd84b71747)) (q (w 0x2e522bdc3e707f2 0xfe41c487bf086e 0x162a5d4c3e707ee 0x17b42684baf84fe) (w 0x13e44314bb387c6 0x26444e0865b1182 0x1fa43ad4bb586da 0xb5c48b888a976f))) (q (q (w 0x2edc0c982a10512 0x2d5426b8599176a 0x11641b4836d086a 0x16fc150436d8bfe) (w 0x179a5dacaf50326 0x112c5da875510a6 0xe24083810d06da 0x184435583f707f2)) (q (w 0x1efc08283e7080e 0xfdc1fc87bf15fa 0x1e1c3ad436d87ce 0xdb22f3c7590e9e) (w 0xdb61f383f9167e 0x37c06e8755137d 0x1efc08282b906da 0x20421b6c10d014a)))) (q (q (q (w 0x18463f9898f0752 0xb125dcc3311021 0x14cc1624bbb8eaa 0x2e525ddcbbb15ea) (w 0x2ef629e875513fa 0x16625b9c40516e5 0x251c29c85370516 0x2dcc5dfc1191752)) (q (w 0x10dc29e8bbb177a 0xf9c1fb83f90712 0xdbc2448bb696e7 0x2ed410587551716) (w 0xfdc1fc8389086e 0xdb415c8b7307ce 0x27f2105c10d014a 0x14f45de8bbf0a7a))) (q (q (w 0xfdc1fc8389086e 0x2dd42f3453d87ce 0x14f24fec7551716 0x82e1b680a50416) (w 0x37c3aa80d7137d 0x2dce24385e68a7b 0xdce1b7827b06e5 0xef25b9cb730eaa)) (q (w 0xe9c5b9866709ae 0x35c1f3853d0816 0x2cac3bc43bd81be 0x35c06f810709be) (w 0x17fc32d44df951e 0x13942cc87ad0a7b 0x2d241fa890309ba 0xdcc1f384310872)))))) (q (q (q (q (w 0x2a3c26f840b074e 0x1d5406b83e7077a 0x21d41b7437381be 0xef624384890b52) (w 0x35c06f89bf126d 0x2941b6875506e6 0xfe2105c20b01be 0x1741f380dd1606)) (q (w 0x2e4c57e420b8416 0xf9c1fb83f90f7e 0xdb40b1897c86db 0xdce1d084c286db) (w 0x1d540878b8b06de 0xf9c203836d01ba 0xc6444944df8f7e 0x43c49f84df0ef3))) (q (q (w 0x137e1f387bf06da 0xfd425f83831411 0x137c5cb83311586 0x17dc2ff86430c7a) (w 0x37408781111716 0x41c082875506da 0x4461f384070f7e 0x214c1d08a930581)) (q (w 0x17dc2998ac30c86 0xc6c57a81931716 0x101c3df8107020a 0xfdc226844707f2) (w 0x4721b6c3e701be 0x137e4a384bf82c6 0xfdc1fc844d06da 0x414083811101be)))) (q (q (w 0x46a088c3e70f7e 0x17e45c5805702c6 0x11f42408b2f06de 0x1d542bd80d701ba) (w 0xdb61f387790222 0xe0c3bcc1630989 0x2e841b78ac307ea 0x15ec06e80d706da)) (w 0x11f424083e70eaa 0xdb610580a50222 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,657604719426961424),(19,8117540273316546420869),(20,235),(22,70126110225840185393381574),(24,53330475032593),(25,71334740861516985945653381),(38,13356171399),(73,15053043121985788936263),(74,5476443726140886613743508215889926),(79,131401304367238),(82,6678478016600699740185),(84,8412530502476195242009),(88,972886384317628497),(89,11140464672),(114,3099287203109908037636),(124,120960574496901),(136,445689849793138615821313318937),(148,238717171012993045),(154,122060556427411),(190,1842018980395655174),(191,990910679572062229),(192,7674633757517434462344),(193,9445746396616225054880),(194,218259904036963),(206,10773132750418941878276),(207,10773348923201055662084),(208,10773348927599370608644),(212,6863004042621361627236),(215,810740302977540228),(216,554003234286264358),(217,1026919682631049348),(221,31435871731119442756968455),(222,563003285439946777),(223,1324083581899038726),(224,1324114368224616454),(225,1324114368627269638),(226,104465954103465),(234,1035923583082487942),(244,69827377856572),(245,262470492037476331143924383783),(246,162179173105668),(247,468418345805676589),(250,14899929241),(251,25691629129781720024924164),(261,50778721778975155612360729),(262,4649056922773817245740),(264,572014334193680422),(266,138551150149807),(267,11601829023916354619596714968864118572356066271236),(268,1013428677709955220),(282,579423041885843644115089301652),(291,1000283964893958988116212998162),(300,2150192940044241336510272697122852),(303,1071953480082833553),(313,32988368936977),(318,468396903651024913),(322,572010485164728400),(323,382843355748802585),(327,1842004136921817106),(337,1819488887564034066),(352,88859885123832280323784710),(354,2515281263158860577172741284855812),(356,1135011022027194523),(358,2150175606465433851069543798202372),(368,1053946228801650850),(369,1139539361270186146),(379,1148546560659128482),(380,17114300603),(393,887298196832829572),(394,896305396087570564),(403,1153060608667295932),(406,1062977070777933988),(409,274854729056008854737420501036),(419,1035945575865442438),(424,140194510970921),(438,50778721738441657239805977),(439,1837526928123871308),(440,923326993851793540),(441,436900846203625504),(442,932334193106534532),(444,563003284902903825),(445,986377388634980484),(446,17114144921),(447,119860593524899),(459,139654017630414),(461,16913375373),(469,563017030409093165),(474,139654017458350),(476,76775054650753708889211022),(477,139654017376430),(478,123315119636695131959779413),(487,468430992672546863),(539,52232909922324),(557,12839492372788973043793),(583,38085074455495893823635532),(600,968375085693083796),(607,53327991832584),(611,1801498680323637266),(613,32947139749155317058322478),(620,213861857525859),(623,247617327112417571060689551366),(664,1148556458478723262),(669,2150185509078721687464053985058853),(670,2140056527769685770244),(680,13429788191944442740780),(683,77380587534779238151618708),(684,138554371571901),(693,13503584176538181550126),(697,16040902799),(698,972894627433259077),(699,139654017433774),(701,32040113316027771843190804),(723,572014334193483838),(730,14905536733288342437946),(733,1159778963441930563139139264268357170305843204),(741,12752167065),(742,98531291680769657035685929),(755,810717210481524788),(761,213856219611140),(762,572010484829167686),(763,216055242866692),(764,218254266122244),(765,414377898519330836),(766,1751958533056086060),(767,222652312633348),(768,3318039),(769,224851335888900),(770,468429892288651341),(773,3252489),(774,3318025),(775,3350793),(776,2576175533086661006099687254900780),(777,3318029),(778,3318031),(780,3252501),(782,3318037),(783,79328117759325935279950677376647362230653532892209156),(785,3252503),(787,139100301197364),(788,3350807),(789,3219739),(792,3318049),(793,3350817),(795,3219749),(796,3252517),(797,3285285),(799,3350821),(800,3186983),(802,3252519),(803,3285287),(805,3350823),(806,1769972931565568044),(807,1787960941393371154),(808,1783483730447679532),(809,1801471740275482642),(810,1819512527466643500),(811,1842030525603495980),(812,1769946542883889170),(813,1819486138784964626),(814,1751958535203831884),(815,1769972933713313868),(816,1806001730732277836),(817,37480611392548597437677612),(818,3219773),(819,3837377684775725842509),(820,8389484636),(821,3187007),(823,55528894382125),(824,3350847),(825,2150187984959132326650525448847366),(827,32989308690468),(828,3252549),(829,3285317),(830,3318085),(832,3187015),(834,3252551),(835,3285319),(836,3318087),(838,1824016129241759820),(839,756685010740740136),(840,1783483732595425356),(841,224307217989731),(842,222108194734179),(843,544472392338743929706584993514618278592562),(844,3837242545447534395399),(845,57180980633648),(847,3318097),(852,3318109),(854,68725584339004),(858,3318111),(859,130857454854319),(861,15053110685878018850874),(862,80273342496875),(863,1026900988382969956),(864,954843394345042004),(867,1134987379439861884),(869,1143994578694602878),(870,963850593599782998),(871,1035908187637710950),(872,684627416702812184),(873,1008886589873487968),(874,810728206269186100),(876,54429382639636),(879,3984965149811403989012),(886,15089616805076205092868),(889,572011034853392434),(893,3984965149812410720297),(900,463926292795531271),(903,572010485164728345),(905,9445746396616023736480),(907,3837377668281373466665),(908,262461424171356899302904479748),(909,53330340872217),(915,4685909891720273322016),(917,262461424171356899304313880582),(918,56631627399206),(922,127558852591785),(929,4160954385),(932,9408893443614701092999),(939,756683361539653648),(942,6788973833459308732510),(943,1148546560189366434),(944,7859069664260307075112),(945,1035926878865449012),(946,4161011729),(947,125356406022196),(948,139653278580841),(949,138553766936681),(950,125358553505876),(956,53332488618009),(963,17114833121),(969,2619671858843062804484),(974,28412966877247168307175428),(978,427889798859579414),(984,170158797719304950284180415973943501037574),(986,463924093772251215),(987,382835107532316694),(988,101167217877125),(989,846777897163497605),(990,69827377741886),(991,51682885672982),(992,563007133730840624),(993,69825297276990),(994,8523332619641111781512),(995,15101255887),(996,382838957635182617),(997,69827176489022),(998,1053966021554659518),(999,51682885394454),(1000,50583374045204),(1001,69827377725500),(1002,846776246486589580),(1003,17114243225),(1004,1013428675763445896),(1005,495453140528439366),(1006,114905475432480),(1007,1580821749363753036),(1008,119307280056404),(1009,60480052396080),(1010,119307280056406),(1011,17114267814),(1012,2089144),(1013,1049431632111239192),(1014,101165271334936),(1015,127558852731046),(1016,15503917271),(1017,69827377872990),(1018,572017632124526614),(1019,1144033612632408160),(1020,69827377872958),(1021,15101255815),(1022,140202833797255),(1023,108099036648620036),(1024,104463940657294),(1025,99517145022617),(1026,101165338624136),(1027,990910679573176468),(1028,1040455223679320279),(1029,12348424224),(1030,140202229817542),(1031,16979230772),(1032,32039854985043497118449708),(1033,12349415559),(1034,6936804533563641110676),(1035,1507391),(1036,104465954054279),(1037,47834460618772),(1038,99516003876888),(1039,17114530007),(1040,118757524668552),(1041,84122639433780),(1042,101715093651496),(1043,1841985443277717510),(1044,1053947328648847525),(1045,14497276039),(1046,125354526973976),(1047,1212563),(1048,1745043),(1049,1071984270166769833),(1050,9297843613625530097688),(1051,468430992873914404),(1052,1044936279962443912),(1053,123709555400902),(1054,69825498669118),(1055,46733808001044),(1056,69825901346878),(1057,69825901404230),(1058,1507491),(1059,454896551270359060),(1060,118761551667348),(1061,972865490711117969),(1062,4026794001),(1063,9371954918370892693659),(1064,45633759518740),(1065,144296839291692997547935750815162031980548),(1066,20771662150582052776581281220162371590),(1067,32040223973969267557703684),(1068,554002134774620196),(1069,572010484829143110),(1070,53332488618001),(1071,16980336855),(1072,463926291520200745),(1073,3837377660034230853670),(1074,454892702644117542),(1075,69827377856604),(1076,68723033899040),(1077,8389607469),(1078,53332622442513),(1079,114905475416096),(1080,122058542899360),(1081,68727664771125),(1082,563017029469773901),(1083,67623992074260),(1084,563000536660877337),(1085,54407860551667615931891737),(1086,68725651185684),(1087,563009333223923732),(1088,4612172464368527114300),(1089,11140562992),(1090,140203706007647),(1091,14899970267),(1092,17114562779),(1093,55528894308390),(1094,936845489248239752),(1095,382835108740366361),(1096,69825297104947),(1098,1013430876867526816),(1099,68727664844892),(1100,17114710238),(1101,238708374114467845),(1102,990895282853150867),(1103,7674624750318179721352),(1104,7674638263316085088398),(1105,68725651243059),(1106,9371909852130196578344),(1107,990912327162527892),(1108,68727664451629),(1109,8301863588420205617300),(1110,32988100558865),(1111,2576175541549732120287690179051581),(1112,15503909017),(1113,486445941139071012),(1114,454896551270432809),(1115,495453140528291910),(1116,4058752127208035762198),(1117,127008962699433),(1118,69827176489054),(1119,8117414164280642797713),(1120,69826371084375),(1121,495453140528439334),(1122,828761847171096613),(1123,38387490413869084560539692),(1124,97318457409577),(1125,554003234286264390),(1126,9445746396616225038496),(1127,68727664844860),(1128,563007134804508708),(1129,972894630654935133),(1130,846777897163456665),(1131,121504558719036),(1132,12752224443),(1133,123709958054101),(1134,990895284665188500),(1135,1035944471051493460),(1136,69827377815646),(1137,1148541614534877382),(1138,12349153415),(1139,15503655047),(1140,999903582626250897),(1141,936845490254913671),(1142,12148138137),(1143,140202833805527),(1144,12348547111),(1145,563005482785480745),(1146,572016533284118576),(1147,140202632265839),(1148,122058140147872),(1149,815235655193903188),(1150,118761685901510),(1151,1071978770998018193),(1152,1134986279256465449),(1153,8389361723),(1154,4612176960270029594628),(1155,77380661348778229326250146),(1156,1747442840008957956),(1157,4612172464368527310884),(1158,32039670540121858879045636),(1159,53332018831392),(1160,33551528880983088218537992),(1161,382843355748802580),(1162,563000534983155732),(1163,262474420308376188456381071364),(1164,752158315597078564),(1165,9334975842585475760268),(1166,1837526928593731665),(1167,123315119569141137683497041),(1168,495453140394049613),(1169,387322213545590788),(1170,4026867744),(1171,7181500464),(1172,14430027871),(1173,1482899),(1174,69827176046639),(1175,69825296998447),(1176,37480722248671019093557292),(1177,4501496501875354673202),(1178,572010485097603104),(1180,4501460462632102674469),(1181,247615816287243020933561106436),(1182,140202162503791),(1184,37480611536681379847323724),(1185,3837377674879047172133),(1186,7674638256168252801157),(1187,3689691126247949672454),(1188,1144034165945630846),(1189,936845490254913669),(1190,70730204146703035830247557),(1191,7181500496),(1192,486445940736655439),(1193,14899929301),(1194,17114521813),(1195,572016533284118608),(1196,572025878931578965),(1197,68726255534148),(1198,563003285440167968),(1199,16912310332),(1200,69827377799228),(1201,3984965149810598518789),(1202,127008492945623),(1203,3099395315889445421062),(1204,17181958366),(1205,58830852235300),(1206,123616465476733266517180420),(1207,722988418703555085364703068164),(1208,68726724976693),(1209,68725651120160),(1210,4612154448320146350157),(1211,563007134804615245),(1212,468430992672219143),(1213,468430992873758767),(1214,382828510462550021),(1215,486445941273698340),(1216,262473817100029646078455365636),(1217,1000343807017002160010809196548),(1218,3837386691975785865248),(1219,1837514832556367876),(1220,97927603561242183510564868),(1221,486445941273698372),(1222,468429892825489444),(1223,8523702366),(1224,8523595835),(1225,3431436709216217350150),(1226,14757877198009343049746),(1227,12147720276),(1228,130857454854359),(1229,56631627014151),(1230,572024229395554336),(1231,563007134804353069),(1232,69827377455136),(1233,4501496501875354517541),(1234,37782953708079925550268453),(1235,3837107435808439205893),(1236,1026940575633997924),(1237,1148556458478780606),(1238,3837377657284981891077),(1239,15503909077),(1240,752158315597078536),(1241,1010191112280866795431804895236),(1242,58830852235332),(1243,3689767687441614946308),(1244,1556519),(1245,70730204196258027511496836),(1246,563003286044188704),(1248,1819512527466668073),(1249,69822209974304),(1250,981902380337037398),(1251,314468809981099630207420448812),(1252,8486502177488550289568),(1253,127008492937429),(1254,8560329700476840444040),(1255,53332488609824),(1256,3984965149812410654761),(1257,14942434715138039472204),(1258,14610393321811267543116),(1259,1004420928631717972),(1260,563007134804607024),(1261,436895898266763281),(1262,1819524075560099884),(1263,455616642962511951453179519044),(1264,3984965149814424215629),(1265,68726725247067),(1266,14497276111),(1267,9334975842585475711116),(1268,6493974569610130817159),(1269,3837386693622704234528),(1270,1468220762757849127),(1271,468429889603969032),(1272,1148538315999994054),(1273,10773389459995748507652),(1274,454914145603756037),(1275,68727664902197),(1276,230282539526668469289428901894),(1277,9445746397715736682656),(1278,245023909164356917651725326411616967909380),(1279,563007134804508732),(1280,563007134804508725),(1281,125355600715816),(1282,486445940870610961),(1283,53332488167441),(1284,3689691126247949647876),(1285,69826236964912),(1286,140203169423528),(1287,572025878663045180),(1288,756688860038086696),(1289,122106193749526507837579308),(1290,12752191527),(1291,414377900465627161),(1292,572008835561693263),(1293,60480119504913),(1294,59380540940324),(1295,68726255165481),(1296,1076482369484349600),(1297,9445881505702812704928),(1298,120960776315013),(1299,8302034753247350751377),(1300,140203303690447),(1301,140202162692249),(1302,60480052568102),(1303,118757524668561),(1304,828755250437587089),(1305,1819482840182947858),(1306,9445881507353825247377),(1307,37783470230429187420225597),(1308,1153045214564942040),(1309,53332622385169),(1310,972865490711117959),(1311,8302034753247350726816),(1312,69827377815614),(1313,184665178586120209),(1314,1031445275444158612),(1315,1837528577726980174),(1316,8302025743848535875744),(1317,1071984270166909094),(1318,1013431976714764496),(1319,1013431976446263501),(1320,60480119504937),(1321,34087612129297),(1322,972878686729797785),(1323,1062977070777794597),(1324,563003285440184388),(1325,1359935),(1326,6510067729),(1327,14698610903),(1328,8560329682881567031432),(1329,972878685320454279),(1330,1013428675763445908),(1331,4161241129),(1332,2089126),(1333,53330340872209),(1334,8560262142083107987609),(1335,15503655081),(1336,11878776892),(1337,972878685924491417),(1338,123707407409300),(1339,262470492037476330044412796974),(1340,67623992123440),(1341,1787985130246430726),(1342,119687567288492761461465120),(1343,1148475086497136710),(1344,15503769769),(1345,563003283896442905),(1346,981901280825409620),(1347,110016271317446433922424869),(1348,954847243642388564),(1349,4685936918815998386255),(1350,47834460635158),(1351,563007134804648013),(1352,88859885128367218314510342),(1354,1135008822265348120),(1355,563003285440069692),(1356,981897982155882520),(1357,126459138875433),(1358,1053966022494265479),(1359,1013431972284997774),(1360,563017029805056045),(1361,828750302635262097),(1362,127008962560169),(1363,563000534513369133),(1364,1468229559052197894),(1365,94295721447257509439898436353551808658069276392996868),(1366,122604070322279),(1367,572025879535558743),(1368,563007134804705316),(1369,563003285574426644),(1370,101166412406932),(1371,15101313239),(1372,123709958054086),(1373,114906347962472),(1374,9445872497403911995540),(1375,1013402835629580436),(1376,828755250907390100),(1377,15053020599040051159118),(1378,31435871794148946349441060),(1379,454892702778163205),(1380,3837386660635610390535),(1381,1148557009174143198),(1382,9445746396616224669841),(1383,47833453633555),(1384,563010433540989008),(1385,1134976383651840024),(1386,25390246427772384673071110),(1387,423386199231766547),(1388,38085074460002242498510924),(1389,76771438557433324471173196),(1390,121502545084448),(1391,468429893161033796),(1392,8275532635339926829492671884132356),(1393,20771337617170998147547140217255280644),(1394,13503584176538181550119),(1395,1918569481602930360324),(1396,815244452025278612),(1397,10773348927599706152964),(1398,1148544913472209071),(1399,563007134804443172),(1400,981897982155816976),(1401,57179973738535),(1403,307042379040186887255003611212),(1404,108307734503444),(1405,68727664771117),(1406,30226576976614541754556420),(1407,314468810017979606455237853228),(1408,8634089656273022886021),(1410,53332622811168),(1411,117662039179350),(1412,130857387729111),(1413,32038674249289996760563716),(1414,130857387729065),(1415,885524789128048197636),(1416,1475820599486753849348),(1417,247606143699950350403966746630),(1418,32038674249289998237229062),(1419,572017631654699070),(1420,1008926177124515936),(1421,1139532215585275928),(1422,495453140528029734),(1423,454892702778335252),(1424,1067474069577007252),(1425,32040076413534074370113612),(1426,572024230133956687),(1427,32644834507263269157642261),(1428,1013411081966788756),(1430,1918569482702643314692),(1431,14610298741271156154444),(1432,990909029164458132),(1433,9445746397716004733073),(1434,3726656680787848798228),(1435,563003285440184340),(1436,486445940602413104),(1437,572025878663061566),(1438,17282012708760540060583395427690364932),(1439,57179235491845),(1440,727940178971597776978400575511),(1441,32040297760945562395926534),(1442,382835107062530056),(1443,468429893160902701),(1444,68726725271643),(1445,32040223973969267557703701),(1446,8302034753247350358161),(1447,309517956961044677848734318638),(1448,68726724984891),(1449,3468402264857574121497),(1450,3763487110841554223108),(1451,1148556459418321086),(1452,490945691066671136),(1453,549493036447842323),(1454,828750302635163781),(1455,572025878461669447),(1456,3837377684775725506565),(1457,79790579982723954497339396),(1458,37480611550193828399530060),(1459,722994766375841373051123204116),(1460,65289336792998573841121414),(1461,26297162157911442179801092),(1462,123707407409288),(1463,123707407540377),(1464,104464947396761),(1467,8523726907),(1468,274854728576339464525059670060),(1469,1842030525804879918),(1470,262474420123940274566078980100),(1471,21103604058730496046561872340423352358),(1472,15053106172381042032672),(1473,37782842978067640652111918),(1474,12839492374438441771084),(1475,53330475089945),(1476,309521885969958425393552113710),(1477,1842020078028251140),(1478,855741107026599944),(1479,1319612968828518444),(1480,68726725238869),(1482,144296340851476987808024374821573366038548),(1484,37480611550193828399530053),(1485,572025879468318782),(1486,2576173060833581340692399191154764),(1487,563017031013433421),(1489,310765968152494085),(1490,8302034753247149424800),(1491,4685936904520669290535),(1492,32040223960462313543352340),(1493,1843415),(1494,15503704199),(1495,59380607877137),(1496,12752167081),(1497,76776087717974078922162321),(1499,101167150383156),(1500,2150190460839210870385627984412716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ec3d782b90fd1 0x444241836d01be 0x44608680a50416 0x82e16b81990541) (w 0x17742ef84350125 0x82c5c585ff13ba 0x4141c480df0636 0xc144484093820e)) (q (w 0x2bf4012888f0542 0x1d1c0498947023a 0xe243a082b90fd2 0x1ccc06f83f707f2) (w 0x41c08283e7080e 0x44408680a50f7e 0x1ef4124861086db 0xf45b146118fe6))) (q (q (w 0x2e2c2058119022e 0x1fa43a347ad8c1e 0xc6c3d6836f0912 0xfdc1fc83890e82) (w 0xae41b6843707ce 0x29439980df021a 0xb6422c48938222 0x2e2c35180250542)) (q (w 0x1d1c244836f0cba 0xae44498ba90fd2 0xfdc1fc83890e82 0x37c1b6843707ce) (w 0x43405281110e66 0x41c44984de86db 0xdb42bd87bf020a 0x37c1fb83f90712)))) (q (q (q (w 0x29408887330e82 0x270410b40a587ce 0x166426b83390d12 0x10c4c887ff0192) (w 0xf9c21a8369080e 0xc6c1c487bf014a 0x2704198821686db 0x116435186a90cba)) (q (w 0x1efc1fb84070712 0x26441f383f90636 0xeae16d83aa89bf 0x264426f85a90c22) (w 0xfdc1fc8389080e 0x9ec10b44df87ce 0xfdc1b684de842f 0x1be21b6c3e707f2))) (q (q (w 0x9ec51944df903a 0x135c2cc80c90bfe 0x90c16f830a8c23 0x7840e182070402) (w 0x1384160806104f2 0x1664332864b0c1e 0xce406486830d16 0x81e021861116aa)) (q (w 0xda421a844b080e 0xc6c3df80a507ce 0x15bc18085e285bf 0x178e3eb87968adf) (w 0x18461fc8b9907ed 0xacc52a466587ce 0x2942449c42b02e2 0x199449bc3a90742))))) (q (q (q (q (w 0x101c1fb83f905be 0x924461466587ce 0x270418582f30372 0x3242cc85ad0b7a) (w 0xdbc34686710c06 0x24fe02184d70662 0x26fe0ad85730bd1 0xea45684a3385fe)) (q (w 0x24fc5a183a114ab 0xe241b682df0cca 0x1efc203804307ee 0xb7e1f383f90636) (w 0x166406480071329 0xc6c16f85390a6e 0xf9c203804307f2 0x13d42cc42df8f7e))) (q (q (w 0xda421a88c10672 0x1a94332c45906db 0x32433a86790d02 0x10c1c48a09063e) (w 0x1a963df83e7080e 0x112c59f893710ad 0xfe41c4840709be 0x2d0a49fc3e707ee)) (q (w 0x215c00e80251222 0x244622587f30752 0x193c0e1836d1771 0x1a2432686430ca2) (w 0x8f44c8826d1382 0x7401281e703c6 0x10c1c486a50006 0x24443df83e7080e)))) (q (q (q (w 0xf9c20380430712 0x224c2f346a58f7e 0x4222f1c5e70bc6 0x1a2434a48938c02) (w 0xda421a83390b32 0x178e35285e29223 0x90c4cac1a103c1 0x270418582f30402)) (q (w 0x18fc2cc85ad0b7a 0x19fc33e866b09b2 0xc7c19880c90cea 0x10c1c488571412) (w 0x19ae1698b508b7b 0x112c1f38b3f0b79 0x28be2158a2e8b7b 0xfe435285bd0bc5))) (q (q (w 0x1efc1f3840707ee 0xb7e05282df127e 0x18f42dec67d063d 0x1a9613d89268bc7) (w 0x113c40e42df85be 0x130c1838b16927f 0x98c40883a10752 0x6e44084a939322)) (q (w 0x29ec3284af58662 0x2a4e1368a9294f7 0x183c5a38a6b00c1 0xcc45bf8ac315ea) (w 0x85a307c44709ae 0xe244f781e515ea 0x2d0a10bc991080e 0x2a4c10b860f126e)))))) (q (q (q (q (q (w 0x101c02183891322 0xc6c22387bf07ce 0x16d415f8a78842f 0x24dc34682070b6b) (w 0x29418d821704f6 0x1efc1f384070712 0x422103c44f088e 0x2b0c42b86290006)) (q (w 0x24dc10bc4470712 0x101c02180a5040e 0x1eaa103c7bf07ce 0x81c307c7550b3e) (w 0xfdc1fc82df089e 0x23c4420420787ce 0x74c28542df8422 0x24de00c89a68c53))) (q (q (w 0x269e00c802103cd 0x27024f7c2b30e15 0x9ec4d348939126 0x16623cec79d14d7) (w 0x1e7253cc5390a6e 0x2a4e103879d814a 0x2bf61d083a90b09 0x101c581c0430ffd)) (q (w 0x194258bc7bf07ce 0x8c3c9426584ca 0x1efc1fa84070f27 0xb5c1504b2b87ce) (w 0x3840fb4b63831a 0xea42d7836e83ef 0x215a5b9c5df0bba 0x2dd6198855d1182)))) (q (q (q (w 0x177c2d783a916c9 0x15942ef4b7f8bba 0x2e5e07087fe9727 0x2c5e06c80e1162d) (w 0x13a5d0c42b024d 0xea43464bb5812e 0x164444885d90546 0xaec2ee4bb9931e)) (q (w 0x1e1c3d04bbb8b62 0x6443ff4bbd8f1a 0x224c0f34bbf8086 0xa7c1448b03003a) (w 0xfe4449c043177e 0x2c0e3df83e7080e 0x19f43618a870b0d 0x1664488831f09ea))) (q (q (w 0x64c1c483e7086a 0x19ec18f46c384c6 0x1a9e1c484590d4e 0x1b0c3288679063d) (w 0xe2416882d90d4e 0xa7c14e818d0326 0xfe458180030516 0xf9c203804307ee)) (q (w 0x29410386a50f7e 0x9c41338650840f 0x114c22586908d4f 0x99613782648d87) (w 0x99411e8b0f03c5 0x19da132c5f90ca2 0xd945c2426f85aa 0x245c13281e08cef))))) (q (q (q (q (w 0x30c0528b969223 0xf9c2038043040e 0x30c3ff49178f7e 0x245c3ce8206950f) (w 0x19442d98598840f 0x2d541b7897b048e 0x131c2ff85f90c06 0x26dc1fc4247800e)) (q (w 0x19dc49d45b387ee 0xafc35d479d86ca 0x1aac3ce42bf886a 0xe2c2e444358c06) (w 0xc1426c86968d77 0x130c33a867b05a2 0xe841d4831f053a 0x85c001828b0f6a))) (q (q (w 0xf9c20380431126 0xfcc22684470f7e 0x10c0fb467b8d4a 0x1e761f38697880e) (w 0xf9c33d8b1707f1 0x28241c184bc8cf7 0xfdc1fa80c301c2 0xf9c20380430cf6)) (q (w 0x19ee05282070f7e 0x5f41d0838315c1 0xfd433484bd01c2 0x10c33d844f07ee) (w 0x81c1f387bf080e 0x2aa457942079526 0x1954132868b10c6 0xa2430185ff1222)))) (q (q (q (w 0xa8418d82290516 0x25ac1fc86df053e 0x1efc0218b170326 0x81c1f380a5080e) (w 0xf042f442079526 0xf434c426582b6 0x10401c81e28cf7 0x59a33dc67b0816)) (q (w 0x2774185830d04f2 0x2d9234cc18d0532 0xe24498858b096a 0xfdc1fc843716c6) (w 0x1ed613d869b0d4a 0xe0c449c38b0b15 0xe3459c491790ae 0x1e1c386493b96ca))) (q (q (w 0xbe01781ae936f 0x24ea0d7c59b1779 0x133249dc69b0862 0x156c52883c50856) (w 0x2a4e38582ff0bd2 0x132409180511719 0xbfc0bb85e51526 0x6bc3d9870b0f2a)) (q (w 0x6be069827b08f6 0x132648e889306dd 0x12e42c5838b1261 0x19ec0c682990622) (w 0x1a6c35284c902fa 0x11f41f387b504f6 0xc4414c867a8973 0xfd456184b702fa))))))) (q (q (q (q (q (q (w 0x9ec34d86a50972 0xc2a25cc3e70f6a 0x175c1c5893105ae 0x9ec34d8a510b16) (w 0x5f434c867a8993 0xe0c1b7868d0c66 0x6bc1fa84870992 0x1a6c3da84b91276)) (q (w 0x2941f3827b0d4a 0xa2c30141af840e 0x1b7c14f831b148e 0x12e60c983f707f2) (w 0xa2c264c3a716d5 0xfe414f84b90636 0x244225cc19307ce 0x16642a286338512))) (q (q (w 0xdbc26b8a1d0872 0x1ffc20583a716aa 0x364070896b0632 0x64c33d84b902fa) (w 0x2cbc22c469987ce 0x1a641fa898d0862 0x3640be85f90d56 0x25ac33d84b901c2)) (q (w 0x2941f381af0326 0x1a6c1b741af840e 0xe8c1d68a508d33 0x257c0c888570f6b) (w 0x114c2db82d90542 0xf9c1fb83f9086e 0x171c1c58a089127 0x19ec14a859107e6)))) (q (q (q (w 0x36407083e7052e 0x17e426486c28b8f 0x36407083e70cf6 0x171c1fa895f0993) (w 0xf9c2db8297052a 0xe2c34c42959126 0x240c4e086ad0b92 0x17fc1f38a7905b2)) (q (w 0xa5406c80e102fa 0x1a9a14bc89307e6 0x19e426c85990b5a 0x794280831f0cea) (w 0xeb420580390082 0x29e40708ad9074e 0x1f4c35686bb07ce 0xfcc14b867b0532))) (q (q (w 0x6bc44983e7052a 0x215a280c0a5040e 0x120423e85c90716 0xa5c33d82990a02) (w 0x29e444980e107e6 0x29410381af052a 0x424205429787ce 0xdbc3128501874e)) (q (w 0x3841f3817d000e 0x2774246400781b2 0x197c357827b0616 0x114c218844f0d1a) (w 0xa641f38a790f6a 0xa5c1fa84c9031a 0x294449829514f2 0xa561f381af040e))))) (q (q (q (q (w 0x28742cc854f0c65 0x10e42058b5509ae 0x36400387ff06d2 0x25ac33d84b901c2) (w 0xf9c14a8193151e 0x6be0d78207014a 0x4242468ba70815 0xb0432f86af0c42)) (q (w 0xa560f1868d0c92 0x12d420584f915ed 0x78c1608295042e 0x9400e865b0546) (w 0x192433a831f0006 0xe2421b868d0cba 0x78e1f383f707f2 0x9400e86470581))) (q (q (w 0x32408487ff0c4a 0xe9c1d6840b09f6 0xf9c1fc859503c6 0x16f431e898283c7) (w 0x78c00280010cf6 0xf9c1fb83f90712 0x78e0d78207014a 0x78e0f181af0c1d)) (q (w 0x2e743da838915b1 0x81c21b81e314f2 0xf9c1fb83f90712 0x1042f1896e83c7) (w 0x41d3840b0072 0xa5e17f88f6852b 0x11342cf875b15ee 0x11ec1f383f7096a)))) (q (q (q (w 0x120c569847d0902 0x6bc10380a503c6 0x1d642d1879e83c7 0xa8c2cf85e68547) (w 0x12e63eb87008547 0xfd2264c9a7122d 0x13e613d84c91276 0x13e22dec5a30f35)) (q (w 0x122424383e70d4a 0x27bc53a42a38546 0x13e63ac870b0f2a 0x78c0d782a3040d) (w 0x12d426483f48547 0x17a42ad8a5104f6 0xf9c3ad875505fe 0x11f4241848108f6))) (q (q (w 0xa8c2418ad30b3e 0x6bc10380a503c6 0xa8e13d858a83c7 0xb8a10dc0290435) (w 0xa417042e38052 0x132601487cc85c3 0xbda2e3c0291051 0xa448342f78052)) (q (w 0x1886014875e8c1f 0x3a005c0290015 0xa4009400f8052 0x189601487488027) (w 0x26ea319c0291299 0xa454e46998052 0x1d260148b008d77 0x2b9a014c0290469)))))) (q (q (q (q (q (w 0x16dc0f142358046 0x19a43d5475f83ae 0x20a611381a08f9b 0x13642cc82bd0ca5) (w 0x1ab441486350c76 0x19a45a584391692 0x1401183f303c6 0x81c0d782950cf6)) (q (w 0x1662329c3e703ae 0xc7c062867509b2 0xf9c5a5843915c6 0x8c0eb81e3040e) (w 0x16f43aa44d98ca6 0x136454387a48b7b 0x8c2de82070ca6 0xf9c0eb8111035e))) (q (q (w 0x10401c896e89b3 0x2bac2e686538816 0xce420546698cf6 0x18dc3438669150e) (w 0x219c24686af0d66 0x13641b283670716 0x6bc103811107ce 0x8c1f981d703c6)) (q (w 0x18ec1d3865289b3 0x16f430b861b0cba 0x194e002800101c6 0x2a1c20583a71685) (w 0x197c30085008cd3 0x8416086430c92 0x194c33480030032 0x6ec31d8aea8a03)))) (q (q (q (w 0x38c573861b0cf6 0x75c08881af07ce 0xa54543840a8377 0x56a14ac365074e) (w 0x12e43cb461b8ae6 0x2c36a44b98e9e 0x1a1e0dc85cc8cd3 0x1824303864d0d02)) (q (w 0x79c54380610816 0x792303c67b03c2 0x30c030840b0d0e 0x183430e80e3000a) (w 0x18d431e86810bfa 0xb6c18486070342 0xe2c26285c902ca 0x6bc0888b4b0706))) (q (q (w 0x1f34103847d0902 0x75c22789030ebe 0x181e1f38a590046 0x19340d081b903c1) (w 0x18dc4e085c905b6 0x2b6435786b50716 0x6bc10384d9091a 0xfd401189030c0e)) (q (w 0x782340c3e703ae 0x18fc32b882904c6 0x102c2cc89b309ee 0x2d2406180c515f6) (w 0x1a040dd83670872 0x181c0d7820709b2 0x75c1fa80231206 0xfd4011829507ce))))) (q (q (q (q (w 0x6bc103811107ce 0xe9c56c429583ae 0xf9c59684d98816 0x10c43038111035e) (w 0x29ac22981d7040e 0xa5421884530ca6 0x4440d7820707ce 0x75c0d785bd03ae)) (q (w 0x1fe443589dc852b 0x314205859909ea 0x1a3432981bb165a 0x16a443a85010912) (w 0xa541f381af090e 0x29ac0eb82070222 0x6ee0eb81af0b7a 0x81c21b87b515b1))) (q (q (w 0x6ec1fb84531566 0xfe214ac1d707ce 0x13de1f381bb167e 0x13dc14a848910ad) (w 0x114c103843707f2 0x75c1f381bb07ee 0x78c0eb81af0b7a 0xe420541bb83ae)) (q (w 0x23142e441e383ca 0x24ca14ac5411216 0x2042147c867051e 0x2b1227bcaf5158a) (w 0x13dc5a1450195ea 0x19ec596840b074e 0x17242d684e50a9e 0x6bc10386ad0b8a)))) (q (q (q (w 0xc6c54781d70222 0x13de0dd83e707ea 0x19ec2cc80c515cd 0x10e45a484e509ba) (w 0x181e2188ad88b7b 0x1fe226cc0c309b1 0x24b40f082450486 0x135c16046538b52)) (q (w 0x400c802116c2 0x140432a401981c6 0x16e42a78599051a 0x24ca160c4d709d2) (w 0xc403045018b72 0x6e446181e50492 0x38c30f8657000a 0x182c30c89c105b6))) (q (q (w 0x1a34481831b09ee 0x29645598b2f06de 0xf9c240847d089e 0x2a3c08881af040e) (w 0x78a030c1d70376 0x17f44e083a7036e 0x2b9c30b861d0cba 0x24cc43341b781c6)) (q (w 0x6dc06284d90b52 0x13dc18d82db0b7a 0xf9c3e883f51206 0x2a3c0d782070222) (w 0x6de03081d70376 0x78e1d183ad15a1 0x75c54782070c0e 0x1860dd81b700c2)))))))) (q (q (q (q (q (q (q (w 0x135c16089a509cd 0x1864322801889b3 0x1a341608b428033 0x2e0c2e142c1800a) (w 0xb0420580c90a02 0x19ca160c5a90ca6 0x176c14680c9118e 0x63c27089dd0b32)) (q (w 0x1a342d483e70582 0x10c40dd8a8f0912 0xa3600281d7040e 0x31420584d91685) (w 0x1414683f90186 0x2a3c244868d07ce 0x1840db84310376 0x193a146c1d7040e))) (q (q (w 0x13942cc85c305a6 0xc6c2fc867b09c2 0x1a44146801907f2 0x10c403084890b52) (w 0x6bc10383e7036e 0x75c0dd8a8f0222 0x62c16788d480c3 0x1d544b5895f0566)) (q (w 0x6bc08880610e0e 0x1862db81bb03ae 0x2d0c26b85b50b31 0x8d420580c504f6) (w 0x38a0dbc68d150e 0x2cbc30c81b7000a 0xfdc1fa831b0632 0x6ec08881af07ce)))) (q (q (q (w 0x11f4241848100c2 0x2942071c1d7040e 0x1d6c17f85e90ab6 0x2b4c07184b50b3e) (w 0x18423d81af0222 0x38e0eb82070906 0x18408881af15a5 0x6bc2f3859f03ae)) (q (w 0x6de0eb80e300c2 0x34c27c859f0df1 0x18407183e707ee 0x8d60eb8111035e) (w 0xfdc069859f09f1 0x6bc03080e307ce 0x62146c1d70222 0x1b403c86d50182))) (q (q (w 0x1d3c0b8842b0246 0x12243488235051a 0x34c18c81b7090e 0x81c1f383f707ea) (w 0x75c0dd8111035e 0xe34151401981c6 0x6dc2448b650c0a 0x6ec10380190862)) (q (w 0x6607181d700c2 0x2c030c0130d8d 0x38e1ee83d70d76 0x4461ee83d71291) (w 0x2c009800f0d9d 0x663528018835f 0x6de00c80a50ded 0x35c18c896d06dd))))) (q (q (q (q (w 0xf9c4fa83f707ea 0x81e29583588377 0x8d63ad8a170e19 0x2d2456c83a312a1) (w 0x3c334428d8a82 0x1c8a26cc0130583 0xd9c24644f78b46 0x4c347448d86ca)) (q (w 0x1c2438244f98016 0x1be40dd87528a03 0x1d4c06b896c8b6b 0x19522dcc3e70df2) (w 0xd22dec90312e6 0x13940cf460b810e 0x2cbc14d8aa70c72 0x17242e2838b0b22))) (q (q (w 0x185e3a2873305b2 0x16f4188823f0619 0xb642e445bd85b2 0x187625985f08c33) (w 0x46c301803d0815 0xf9c0b180d71716 0x193e2c8829a8c3f 0x194e15982b1036d)) (q (w 0x19a638588730df1 0x1de430f838306dd 0x1f441f383f50046 0x1a060b48ae88ce7) (w 0x194c3f487470e1a 0x19cc3e880d30032 0x1bc2343c48108fa 0x1d6c2de8a3102ca)))) (q (q (q (w 0x34c3f4870d0f66 0x185c240847d0ce6 0xfd43e880230d0e 0x17922dec01907ce) (w 0x11ec38682ff0c3a 0x1876240847d0ce6 0x1d6c346838b0c31 0xad43f485bd0f66)) (q (w 0x8c34386170c3a 0x120423e87d107ea 0x22aa2dec01907ce 0x2041ae461782e2) (w 0x2c00780608c3b 0xb4416b865480c3 0x1f4406982948d0f 0xa543f487a0852b))) (q (q (w 0x1d3a14ac6530b46 0x2b62357c70101be 0xfd42de831903c6 0x14a438241e387ce) (w 0xeb40c584fb09de 0x2b6429f829b074e 0x16442c6861905b2 0x16f433486f90e06)) (q (w 0xa541f383f5062e 0x2822359c1e3036e 0x2b641d3840b020e 0x8c2de86b301ae) (w 0x78c3e883e707ea 0x123635c848c8d67 0x1d7e1978aa50b72 0x1d7c2058b8b0919)))))) (q (q (q (q (q (w 0xe2c30c86f90ea2 0x8c2de81e30d66 0xa543e883e707ea 0x16f414641e3836e) (w 0x2b82146c1e306ce 0xf9c1978aa50b72 0x2e2c570448d8ea2 0x37c146848d0816)) (q (w 0xda41b384390cd2 0xfd401181b703c6 0x78e14a87d107ce 0x1394146c64f0b89) (w 0x1ccc21cc61905b2 0x10e430b874e891b 0x1cfa21cc48d056a 0x62c27d84ef0a4e))) (q (q (w 0x2b6414d83a7075a 0x171435685910b1a 0x186416c853f0716 0x10e418b87330e7a) (w 0xf9c1fa829503c6 0x642de87d101a6 0xad414a8bb6891b 0x67a246c1e3091a)) (q (w 0x2a9c14d86698bc6 0xb641c585c50b22 0x78c21c848d0c32 0x34c1fa8023052a) (w 0x16f400c83e70fa2 0x78c3f487b283c7 0x2a543f442958ca6 0x1d641fb80df0873)))) (q (q (q (w 0x78c3a287b3052a 0x19ca0f1c01907ce 0x78a14ac48108fa 0x20c3ec448d8b3e) (w 0x288a2dec7970fee 0x5b426846738602 0x1d4406f87028d67 0xc061808aec8ebf)) (q (w 0x1b5a339c6730c1d 0x5740b584c507a6 0x86c0488a988f6b 0x52c0a381310266) (w 0xc042b682e31636 0x1ed430d83018dea 0x34c23d82ff0bd2 0x20943f4461b8fa2))) (q (q (w 0x2c04389e68f6b 0xad4388868f05c6 0xf0412e809f1546 0x3c1c08006813f) (w 0x4bc099809f006e 0x56c2f483c101a6 0x11f423d82ff02ae 0x1f4430d87b502d2)) (q (w 0x1b7214ac019052a 0xb8c3a18abd02f2 0x17ac23987150df2 0x5e43b286d68783) (w 0x1bd41718abd02ba 0xbb417e83c101be 0x1abc23985eb0bca 0x20421e0c7d101a6))))) (q (q (q (q (w 0xdf439d461b85ae 0xf043c387b58032 0x12340f1847b052a 0xa5615a8ab483c7) (w 0x1d1c11a83f701a6 0x641f3848d03c6 0x8d606e861e83c7 0x22aa1e0c6530fd1)) (q (w 0x1e4347448d81e6 0x133409186bb0c3f 0x4bc09986bb8856 0xb8440a47cd8052) (w 0x2b6217bc2fd05ee 0xbf6218844f08a6 0x15ea40ac0990169 0x72c2b94829846a))) (q (q (w 0x1be45b8815b10e7 0x9fc36e816b1052 0xbfc2f4855b0b12 0x11ec24084b51586) (w 0xf0400c873303c6 0x22ae029811a9127 0x2512303c60703c5 0x25c36a80730e92)) (q (w 0x55c0ad812f0266 0x98413f82ff0dba 0x11ec0b686070d36 0x224c3a780190e66) (w 0x23161e081e308a6 0x3c436a806b1741 0x23560bb82b501ce 0xf0444988c50bcd)))) (q (q (q (w 0x13ec0e5878e8783 0xb6414e859514d2 0x1abc17e83a7075a 0x6439d83c10522) (w 0x1b4a17ec1e3089e 0xbf2449c0e701e2 0x64227873b06fa 0x156c50d42fd83c6)) (q (w 0xbfc0b586d70bd2 0x231247bc0df118b 0x12d423d88f70af6 0x2bda2bdc3c103c6) (w 0x17a42ad83010a02 0x37c0be870b05fe 0x2b0c25a847b01a6 0x78c218844d0902))) (q (q (w 0x962180c57b0782 0x1374134829f0512 0x2bdc2c2858909ca 0xfe417f85e90ab6) (w 0xc04240847b07ce 0x78c21884b5089a 0xc2449d42598782 0x74012811d0542)) (q (w 0xf9c1fc8301858a 0x78c12c87010d5e 0x96617e83c10522 0x162415d824905e5) (w 0x140613f87650622 0xa2c14e82d11555 0xfe418d84d70bf2 0x22c098821a8af7))))))) (q (q (q (q (q (q (w 0x2316171814b028e 0x10e608684390e89 0x4bc0998757013d 0xa40ad85e90a02) (w 0xdf4388816905fe 0x19c425b84b5088a 0x78c2408ac30872 0x6423d82fd04b2)) (q (w 0x25c28086da813f 0x5a434782ff02b6 0x56c43985e885fb 0xad40b482ff0fce) (w 0x39c07882fd0a03 0x19c425b84b5013e 0x78c2408ac30032 0x140204fc47b04b2))) (q (q (w 0x6439d825908f6 0x1d2405f409f813e 0x1b4454c809100e6 0x4cc04b80990436) (w 0x98436b8131025e 0x1a6c13f815b02ae 0xe7c23d86f505fe 0x89c31a819e8123)) (q (w 0x942e185f309ca 0xa1c14e82a10b22 0x6406f8107020a 0x9640b6809084b3) (w 0x2b641d382d9151a 0x27c25983c10862 0x2460f18453036e 0x92a17ec9b70e15)))) (q (q (q (w 0xb5c32085fd0382 0xa2427d8309060a 0xe9c1d783ad0d46 0x47414f86d90542) (w 0x940008b6508b2 0xfe41628389003a 0xf9c04882fd01be 0xf040f184310032)) (q (w 0x1aea048c09f0966 0x706222847b01a6 0xdc34780f10d75 0x4cc0e083f913f2) (w 0x11ec17f8157025e 0x102c1be810d088a 0x641f38ad9074e 0x2440b884b30862))) (q (q (w 0xb640f18453013e 0x10ac5a641c18782 0x7043c384388497 0x24604f80910032) (w 0x27e00c87870e89 0x70617d82f50435 0x1f6c162c5a30f41 0xe9c1d68a6f0f52)) (q (w 0xdf626b8a9085fb 0x1d6c32982fd15b5 0x114c00c87470862 0xbf604881e3089e) (w 0x1e921d7c7f714e5 0x113c1f3860704b2 0xbf416c81e308a6 0xebe15a83ae85fb))))) (q (q (q (q (w 0x1d1c17e870d02ee 0x78c22787970032 0x5dc24642fd8122 0x12044148ac28783) (w 0x2d941c483f88873 0x12d62cf87b2891b 0xc02280c09105fa 0xfe40f1843905fa)) (q (w 0x14043ad83e701be 0x2042180c0910e1a 0xc3c16882d704d2 0x1b2c40c82ed061a) (w 0x1d6c14a80f101ce 0x120425b844d0b3e 0x1ecc18082b50862 0x24400c874705fa))) (q (q (w 0x5c43cb41e383c6 0xa56048830103c6 0x1d1c18081e3075d 0x24614a80910032) (w 0x8c0218b530ffd 0x30c1fa84070982 0x78e1f387bf0fa2 0x8d45c58ba307f1)) (q (w 0xe84561423587ce 0x58c14ac2350986 0x113c3df840709be 0x78e04883e703c6) (w 0x47426180510161 0x2acc0de81f68163 0x1efc1f384070086 0x10c0fb87d085fb)))) (q (q (q (w 0xc063df83e7080e 0x2d0c1ac857b0fd5 0x2b0c0be881b062e 0x130c53e83c50742) (w 0x12cc1f883ff085a 0x111c1f38407065e 0x7cc534417d889a 0x206c18b808106be)) (q (w 0x59436b87ed03ee 0x10b40db830102fa 0xcbc25983f107fe 0x1efc1f384070086) (w 0x5f604881e305fa 0x5f40b18295142d 0xf9c0f187bf080e 0x2cac1fb417d8122))) (q (q (w 0x15c447f41e387ce 0x4340f14295895e 0x13040ae8ac0875f 0x1662218c7d101a6) (w 0xafe30184e1057e 0xafa21cc1691005 0xfe414f829d158e 0x78e18081e2857f)) (q (w 0x1d6407982f71761 0xbde41287450e5e 0x1f9a180c59f0e65 0x3c407386d50392) (w 0xc042cf81691582 0x13a17bc82505ee 0x1b7204ec1c7013a 0x113c17b41c7812e)))))) (q (q (q (q (q (w 0x5f4048810d03c6 0x59443642f78032 0x86c14a800e89bf 0x22c04680870d1e) (w 0x52c098812f0266 0x3a14ac711028e 0x4dc25780b707be 0x25c400815b094e)) (q (w 0xa5407880e70d1e 0x7dc1fc89f9059e 0x111408682ff02d2 0xcbc26f86db00fe) (w 0x1efc1f384070086 0xbdc00c810d03c6 0xb8a14ac17d0122 0x23405f814b0502))) (q (q (w 0x15ec10b450187be 0xea45a185718d22 0x12ec4fc83090b12 0x113422784470086) (w 0x227c310460787f2 0x14b4373872302ea 0xcbc04182b506ba 0x15ec1e283f9062e)) (q (w 0x130c1d08a7d1686 0x1e7430383e7080e 0x10c226844f088e 0xbdc1f384070f7e) (w 0xa540be810d03c6 0x1e320bec09109be 0x13a214ac74f0b46 0x4bc01442f78316)))) (q (q (q (w 0x152413487b08053 0x2b442c285890d2a 0x214c1b783a10752 0x10c06e8b8b0bfe) (w 0x1efc08283e7080e 0xdbc5548a548af7 0xc6c5c588530d16 0xf9c20387bf0086)) (q (w 0x3b407e86d08c0f 0x19062d5843a8c43 0x194413487c10af5 0x4ac3208b5312e6) (w 0x10c06e85f90c5a 0x4141fb8903080e 0x1872320c3e70f7e 0x57c0e3467187c6))) (q (q (w 0x251c00b811d0daa 0x15ec1fc86070b66 0x5b40ad8157025e 0xbfc32084530896) (w 0x1d3c08285e70942 0x101c02186530df2 0x2441f387e90f7e 0x10e439d41c782fa)) (q (w 0x5a40798b288873 0x3cc25087cc8af7 0x5a42bd82b70e22 0xebc22280190872) (w 0x209446a8616875f 0xebc3a784398e66 0x2440be81c70032 0x96616c8258838f))))) (q (q (q (q (w 0xafc1d7c0250b65 0x7cc15742bf853e 0x4740af86e48af7 0x15ec1af80510102) (w 0xbfc3f483f9062e 0x1c043578407065e 0xf9c1ff83f1085a 0x1cec0e382910122)) (q (w 0x2b022bdc17d0032 0x4340fb46079126 0x170c27285b28c83 0xfe42c8828b004a) (w 0x1a561f3829d0542 0x190602182d90c82 0xafe1fc82bf07ed 0x5f60be87b50af5))) (q (q (w 0xb6412c81f70d29 0x37c0fb457b8086 0x1b6620386a38086 0x71c04887bf07ce) (w 0x7cc0f8835c8e93 0xc5c07187e914d2 0xbfc0ab813307f2 0xf9c197816d0942)) (q (w 0x101c2bd81b70f0e 0x5f43a487bf07ce 0x13e2071c091038e 0x190404f41f1801e) (w 0x2443df83e7080e 0x27e0e3817d01c6 0x20c21582b5024d 0x38c0b4809f038f)))) (q (q (q (w 0x8d4561409f82fa 0x91a071c1630982 0x16ec18c84d712e6 0x17e43d086c313be) (w 0x1ea408780dd0b46 0x5f63a3875b14de 0xb1211ac099016d 0xe2422588530636)) (q (w 0x41c0be83f907ee 0x29bc3d48331020a 0x643a3875b0ca6 0x2443df83e7080e) (w 0x27c3ad84b5013e 0x10b40b180b082fb 0xcbc1ff83f10f2e 0x37c1fc8317080e))) (q (q (w 0x1622058c3e70e1a 0x57c1ea82478ac2 0x19544bd83cf061e 0x16cc2ff86a10416) (w 0x12cc1fc83891716 0xa242ca8a170162 0x41412c80df057e 0xcc40be87bf020e)) (q (w 0xf9c04f870d080e 0x187437842bf8122 0x4743d0815f0a5a 0xafc18b801d0636) (w 0xcbc5b2842f0222 0x1d1c1fc84b30712 0x101c19880df0032 0xf9c50b82590162))))))))) (q (q (q (q (q (q (q (q (w 0x27c38687bf02fa 0xe7c2bb40b18122 0x143417d831b16aa 0x72c29582af0f42) (w 0xfe405887a9154a 0x101c197817d01be 0x1c343df8107020a 0x643a3809107ce)) (q (w 0x2ad43a340b1813e 0x3cc04f80b10032 0x643a380b1056e 0x237410d4111813e) (w 0x4343ce417d85c6 0x4443ad87bf0162 0x15c212cc091013e 0xfe41c480430662))) (q (q (w 0xbf41f383f7088e 0x29bc3d48259021a 0xf9c20380b1056a 0x244088875b0f7e) (w 0x16f404f80190e8e 0x2c400c8747056a 0xe841b74091813e 0x130c49a8b051716)) (q (w 0x27e241810f01ba 0xef2058ca810d9d 0x29d40db41119716 0x6404884830e76) (w 0x28f212cc1b701e6 0x11cc01442bf8856 0x48c03c868f02e2 0x962014c42b057e)))) (q (q (q (w 0x9660db8019104a 0x78c22783010e89 0x29d20f1c019014a 0x78c39d80f3104a) (w 0x78e00c81b704b2 0x1ee417081c10389 0xc6c3d641c58f76 0x96600c83e707e6)) (q (w 0x13ac06e854f0339 0x135c12c83f909ce 0x18fc537878f0376 0x121c00c83e7077a) (w 0x78c14a86530912 0x167c3ca80910906 0x120c38080910906 0x37430142958122))) (q (q (w 0x9645ca42c581ae 0xef424387d104b3 0x2442d4887507ce 0x215c481828e85fb) (w 0xbf406b80dd07e6 0xf9c1de8489090e 0xa3e04885a910ea 0x13742cc80c50cb5)) (q (w 0xfcc42b890310ce 0x31634685a90046 0xc0637a81c50da1 0x25b405880090389) (w 0xf9c18080d701ba 0x844f9435d865e 0x1c1426b84eb09ce 0x23e4170442d8e06))))) (q (q (q (q (w 0x1c94097816d028e 0xb1401b833506ba 0x3141fa8445085a 0x121c23d801907ce) (w 0x16a443a82950912 0x168c04883bd0c7e 0xd760f1865314de 0x180c06088130601)) (q (w 0x1c0c382831b066a 0xfe41478a6f0b46 0x102c1de81e306ba 0xa3e329809107ce) (w 0x29bc180c59f0f4d 0x35c1f3896d06bb 0x13762cf879e896b 0xdbc33384d706b9))) (q (q (w 0x207426e80dd096a 0x244244848707ce 0xdba25ac5a30ca6 0xfe43e8838904b2) (w 0xf9c0488489090e 0x139e10f831084b3 0x207412c84b503c5 0x18fc2164259851e)) (q (w 0x641f383bd018a 0x16a443a8489090e 0x374088428f8122 0x29bc2d18091051e) (w 0xa3e0f1865304b2 0x1c0c382899b06f9 0xa9409881a8885b 0x5b447c82e1028e)))) (q (q (q (w 0x10b4088831b09ee 0xfe422283bd0c96 0x641f3828f0fa2 0x101414a809108f6) (w 0x194c12c8a6f0b46 0xaf432c41a983c6 0x175c2e88599061a 0x2d043ed84d70c86)) (q (w 0xf9c08784dd0602 0xa3e08284050032 0x2074147848d0fa1 0x194c2d18a6f0352) (w 0x120c0f183e704b2 0x6a60488489090e 0x96631086531025 0xa3e1f382fd07f1))) (q (q (w 0xc6c3c68bb30dcd 0x4740ae815f0b46 0x9641478b8b003a 0x120c23d85cf0b6e) (w 0x1f441c4836f088a 0x34c1fc8489090e 0x120c5b2809107ce 0x122424387d10712)) (q (w 0x2441f380d307f2 0x176a0d4c1e30352 0xf9c06242598aca 0x78a062c5a910ea) (w 0xa560d4828f8d02 0x1e6215ec1c116e1 0x3cc14a42fd8b46 0x1b0c42a41a98352)))))) (q (q (q (q (q (w 0x1ef408482f10c46 0x101c02189910b52 0x42604887bf07ce 0x230a14ac8271585) (w 0x10b617885d3037e 0x2e2a147c0f3051d 0x424225836f01ba 0x30c1fa85a910ea)) (q (w 0x2443df83e707f2 0x1c143298a6e8213 0x1fcc1d48108891b 0x42604883e7080e) (w 0x29bc180875d09b9 0x2440f186530b46 0x2152180c1a90212 0x2ee225ac0c307e6))) (q (q (w 0x2d0c27a85990192 0xea425a87d10896 0x1ef43f9887505e2 0x101c02189910b52) (w 0x12d604887bf07ce 0xcc426b86f30375 0xf9c2d1835d09ba 0x10ea1aec043150e)) (q (w 0x194c1ae442d885a 0xf9c203802307e6 0x8c29e80910f7e 0x10c4c881e30186) (w 0x2443df83e7080e 0xd760d48301096a 0x22f217eca6f05f9 0xcc45b284dd8b5e)))) (q (q (q (w 0xbf61c4831b05fa 0x14f434586ab0cc9 0x101c02189910c06 0xbf40f144f587ce) (w 0xe2427a83e7080e 0x1efc25a835d0fa2 0x194c18080910352 0x194c3ae8b7485fb)) (q (w 0xbf40018105091a 0x1efc1f3840703c6 0x1f441c481a9051e 0x78e180809106ba) (w 0xf9c2d98b3d0ffd 0x7425f893e85fb 0x78c49f810505fa 0xa3c180835d0fa2))) (q (q (w 0x1efc1f384070086 0x209430b41a98352 0x14ac197873483c7 0xef408885b90816) (w 0x44637c80dd07ce 0x252c05f82330365 0x2041f18b0d03f2 0x1d8c36e81cb0a56)) (q (w 0x1614130827f0ab6 0x2d941c683851276 0x34c0f1816d0222 0x1ccc1f383f907ea) (w 0x1d3c24484870032 0x4460d480910906 0x6ce55283bb1619 0x120c3a780190871))))) (q (q (q (q (w 0x1b720f1c1a90122 0x5b408e815f1766 0x1f443d68445003a 0xf9c2db83bd018a) (w 0x120c3a7847b0b9e 0x122408881e30df2 0x6a40488019090e 0x8ce33886dc818b)) (q (w 0x14ac01e811b02be 0xc640dd85b51686 0x6ee19786f9062e 0xe0c1c587630b09) (w 0x6ec3a88857154a 0x120c3a7832f080a 0x6439984870912 0x1d8a0ddc0910352))) (q (q (w 0x1d442c2855b161a 0x27f418c83830716 0x8c1f981bb0816 0x121c00c873307ce) (w 0x1be408880910906 0x6ee0d480c503c6 0x3140dd8b990fa1 0x120c24384890222)) (q (w 0x2a2c14a40c58122 0x29bc30b87530e9e 0x64399810d104a 0x30c06984070086) (w 0x2441fa87bf07f2 0x4460d480c507ce 0x214c1c6838512ad 0x1aac33b8b5506da)))) (q (q (q (w 0x374162853d0d16 0x30c08886f9013e 0x6a41fc83f50212 0xf9c20380431322) (w 0x30e04880c50f7e 0xfcc30b84310e9d 0x42600c873301a6 0x1d7446083c515ed)) (q (w 0x20c215876306b6 0x1d4a088ca6f0ea6 0x1ccc4128a6f0eba 0x2440d480c50032) (w 0xe24088874f042e 0x1d4c19881090fa2 0xcbc086882514de 0x12d418b87bf0086))) (q (q (w 0x1ccc04883e7080e 0x31406181a90032 0x57c29682328213 0x7418d811d0ea2) (w 0xc5c197874f09ea 0x41439983e7080e 0xdca088c38907e6 0xf9c20380e302c6)) (q (w 0x2d54216836e81c7 0xaba0ddc5f70c86 0x6ec19887530396 0xb1418c8b7305da) (w 0x8c2fc862d0256 0x38c08883f70086 0x30c3998407096a 0x1be408283e70032))))))) (q (q (q (q (q (q (w 0x26443df81a90212 0x255a095c091018a 0xc7c5aa83830716 0xb1433f812b086a) (w 0x38c08883f70046 0x12d408486f9020a 0x1efc20380430186 0x6a404883e7018a)) (q (w 0x34c40240c38032 0xad41f3808307f2 0x426113829a818b 0x4462ed857d0615) (w 0xb642e188a913ba 0x6a6346812b8b52 0x24406184870912 0x14ac28441bb88a6))) (q (q (w 0x156c2ae87050396 0x2d941c683850b0a 0x30c1f383f901be 0x24424484870906) (w 0xf9c1fa80c50376 0x34c22287cc818b 0x1cec0b883f907ea 0xf9c0628711036e)) (q (w 0x244241847b0032 0x704438821a818b 0x71e0b881c683c7 0x1a5210bc92d0615) (w 0x34c449803705b2 0xad406181691582 0x8ce0488483038e 0x120c24484871731)))) (q (q (q (w 0x34c55a428f8122 0xad4119828f0fa2 0xb645b34233818a 0xbf62b28586852b) (w 0x3844824301925a 0x121c0dd87d110ce 0x30c04880c50912 0x6ec14780c48377)) (q (w 0x1574586870486bb 0xe2c3af85850ab6 0x28821b6c3190706 0x1cd428483bb05f6) (w 0x1c2438281cb0a56 0x121c2e7800710ae 0x5b407080c50912 0xf9c50b87d10e02))) (q (q (w 0x244241823306ba 0x1f441b680c308f6 0xa441f3835d142e 0x8cc06280910186) (w 0xfdc0698028800f 0x5c40dd8745051e 0x1c38881b70e76 0xf9c23d8483018a)) (q (w 0x1b0a003c0910032 0xfd406c80e10bf2 0x18e414a402987f2 0xa42d483f30d86) (w 0x101c02187f30752 0x384585402987ce 0xfdc5508bbb01b2 0x10c12480290fa6))))) (q (q (q (q (w 0x1ef43df84070fe6 0x24400c83e70b52 0xfe2014c0070186 0x30c1f387bf0db2) (w 0xc1415040c5800e 0x251c2d9811d004a 0xfcc1f38093020a 0xce2049c0430712)) (q (w 0x1a2435482110cee 0x27e416b89dd162a 0x26445bf82f10126 0xe2406180910032) (w 0xf9c20380430966 0x31401480070f7e 0x6ee261878e836f 0x8ce4ee88c70bbd))) (q (q (w 0x1a3411982d713f1 0x206430342338712 0x111c5bf82ed02d2 0xcc4119428f856a) (w 0x72c0dd42338086 0xbb414e82a7060a 0xea42ec85df0b22 0xa3c1198b430742)) (q (w 0x4341c483f31322 0x171a0ddc043056a 0x6ec203428f85ea 0x30c04883e70f7e) (w 0x6dc0628029000e 0x1c040498b7e8377 0xc144fc40938712 0xe841d484c30bbe)))) (q (q (q (w 0x38c119c2331686 0xe244c88093088e 0x1efc1f384070086 0x6dc0dd80c30052) (w 0xa60488007018a 0x111c1c489910465 0x1a5c3df40938086 0xf9c1fb8a17000e)) (q (w 0xfda014c0c30052 0x30c0db80e383ee 0xf9c2038043014a 0x6de00380290f7e) (w 0x6ee14e8225033d 0x29404880930189 0x1cec00387bf080e 0xa406183e7036e))) (q (q (w 0x29406180e30032 0x1efc1f384070086 0x1e8a003c0070052 0x191c0df84fd14de) (w 0x14dc29a8209098e 0x71435e40298e82 0x1e8a048c7290182 0xcbc19a879b154a)) (q (w 0x41c0ce840b12d6 0x131c014863b0002 0x1c1c0488741040a 0xbb43c8881916de) (w 0xf9c2ec85db0906 0x643a085350a72 0xa600387550ca6 0x6d40e584fd0f45)))))) (q (q (q (q (q (w 0x1f9c048c5370a6a 0xa43d780190e82 0xa600387550ca6 0x24e29c853313ed) (w 0x1e1c3d78a5b0bb5 0x1eac04885350f22 0xa400c874113ee 0xa600385330a72)) (q (w 0x120c052ca690f5d 0x643a080910052 0x17640524029800e 0x14d429c80910052) (w 0x1e00c80070e82 0x66277839b0069 0xf9c3df809f080d 0x2462b981588053))) (q (q (w 0x232a04fc2f90435 0xb8415240a58aba 0x4b406640c381e6 0x3362a38b4e818b) (w 0x38e23184710025 0x4b62c583a50b0d 0xb020dbc4731471 0x85a0e2c46301c6)) (q (w 0x9a417e41f785e2 0xd8c1d88346840b 0x94489421786be 0x1360268314844b) (w 0x8ce229844b1021 0x213214ac4e107f1 0xbec15742c182be 0xbe60e581b305eb)))) (q (q (q (w 0xfe21a3c3d30b11 0xd7614f85b3004a 0xa7414f82d7033d 0xdb65c7819e86c7) (w 0x182431580c50bed 0xc6c16640c580c6 0xb361f383f907ee 0x11642b186a91425)) (q (w 0x9fc50243739732 0xef623b85008753 0xebe48983af0541 0x10b608383351171) (w 0xfe2218c1611485 0x1e45ae443589c6 0x123629286f68873 0x1cfa25ac5251405))) (q (q (w 0x149438844c78a4a 0x13d628f878c89c3 0x1c0a27bc0831071 0x148c39944f98a46) (w 0x149439945018ea2 0x153e28c80068a7b 0x22f22b8c33d0a19 0xa2c2d9457b8b1a)) (q (w 0x16d629280068b67 0x16e640d8ba31411 0x1e622ddc51f000d 0x145c4bf45bd8a32) (w 0x7840e08a148a2f 0x176417788c68b8f 0x1a7c1ea45d18bba 0xf1c26146078c92))))) (q (q (q (q (w 0x18760e082aa8c2f 0x40a1e4c3c90985 0x52406781330c66 0x5ac2aa822f0472) (w 0x17c0af811c819f 0x8e62ff8686845f 0x46a2aac4a703e1 0xb3c2ab462380ae)) (q (w 0x155c2b782e28c57 0x18b60e882f48adf 0x1a1a319c5d70b11 0x157c199463b84d2) (w 0xf7c046839c8667 0x154e2a9832308ee 0x15da320c18d0535 0x142c0e883b51492))) (q (q (w 0xc1426043b58a0e 0x191e07a8a888a0f 0x104a324c41f1011 0xac45374653883a) (w 0x196e1c489928cb3 0xf02332c5250d49 0x5ec12542b7856e 0x27e170809e82f7)) (q (w 0x132a066c5330199 0x14d4199424b8a66 0xef604083bc8667 0x24ea1e0c3a31431) (w 0x2afc35d44cb924e 0x19de01e89468ce3 0x15da340caf51085 0x2741b0850d076e)))) (q (q (q (w 0x2761a181cd009e 0x78a1dbc2290b0d 0x23fa34ac1c111d2 0x55a34bc4af0ada) (w 0xf6c26846a58266 0x1cf428a873e8d77 0x14743c746c39536 0x147438246d98e76)) (q (w 0x13e437b46f38dee 0x120c4c7802889f3 0x1c26292873a8053 0x29223a4c30510ed) (w 0x166c25a475787ae 0x14543a9475d800e 0xcbc285475f8ea2 0xe84166479d90b6))) (q (q (w 0x216c4c784c30cee 0x1304082844d023a 0xf9c0b1881b022e 0x145439242cd8906) (w 0x144427b43a18e46 0x1eb60e58a688f4b 0xb3600382cd0ed2 0x1ebe06f859f0ecd)) (q (w 0x1c416875d059a 0x16f628f85bc859b 0xb3427a87870ed1 0x22423d8c0070b7a) (w 0xc141b987b5890e 0xebc2dc835d05ae 0x1e6c5d48107020a 0xf9c1fc83f70712)))))))) (q (q (q (q (q (q (w 0xbb43da845886bb 0xdce5c582af0d56 0x2a3401e848916a9 0xa2c1b981190812) (w 0xd74271831b111e 0xb3427885b70f62 0xe243ae85bd0396 0x1c41683f907ee)) (q (w 0x19643b342cd87ce 0x1c2de875d059a 0xb343d7882c859b 0x8ac15e42cd800e) (w 0x20c2888a6103fa 0xad43d285bd0396 0xaf63ae8007059a 0x6ca166c51f0e45))) (q (q (w 0x166c15e435d84b6 0xdce28c8752857b 0x2c4a2dcc5190f1d 0xa7a101c20305a2) (w 0x2774187475d8516 0xa840cd87188f4b 0x10cc20347198416 0x1ebe344868d1552)) (q (w 0x1ebc21981070811 0x70a3d7c3c70d1a 0x193432181c38076 0xc3c16882d70486) (w 0x13323d8c27b108e 0x1a45da47b587b6 0xa823ddc1d30686 0x2e1a3e0c31103ba)))) (q (q (q (w 0x1cda3e6c27b102e 0xae43e687d18b3a 0x167437e47cd857a 0x1f343f6c2bd0fd7) (w 0x1fde13189c28f9b 0x1f043c386870efa 0x1f063bb87710bfe 0x1f023ffc27b061d)) (q (w 0x41415e805d0b3a 0xaf43e8811d020e 0xc3431d830e8f83 0x1f02401c9dd0c77) (w 0x27743ff47c18f9a 0x87408e805d0bfe 0x1ccc3aa85e70c3a 0x41408388450f82))) (q (q (w 0x45c15c87cd0b6e 0x1f0629186de8bcf 0xab2402c59b0f19 0x9ec0f28809836a) (w 0xae42f381130a4a 0x20662128acc8227 0x26c08180331509 0x2dc099812f019e)) (q (w 0xba404581490296 0xcc422861c8067 0x1dc437083e308e6 0x222a067c15d057a) (w 0x3fc0a541039012 0x16740674809810e 0x1442f382b90f9a 0x33e089811900be))))) (q (q (q (q (w 0x52c07f87bb0d1d 0x187441882e90116 0x57c36d846b0e22 0x1f3406787370e76) (w 0x179c0ae82b9057a 0x44e04d815a819f 0x11bc54242e9893e 0xecc05e446f88c2)) (q (w 0x1c0a2f3c09b02b6 0x1be408187cd8b42 0xaf437e82b90dee 0x93c10d40cf819e) (w 0xeee31683ba8207 0xa744ce82f10c35 0x165c2c783ed0f86 0x120c3ce8991160a))) (q (q (w 0x207613a89dc8c37 0x186e241898f0c35 0x120c3ce8a5b0f85 0x186c534877c8f3b) (w 0x1674407877102c6 0x186e06781cb057a 0x13ac274838b15fd 0x1654149889104b2)) (q (w 0xd7458642938b22 0xa7c144829286bb 0x1e1c1dd42938542 0x72c30d85090e6a) (w 0x207418843bb819e 0x14ac1dd461b861a 0x7427540cf819e 0x186c10086868777)))) (q (q (q (w 0x1cd62ff84eb9006 0x18be330862f02cd 0x276295806f0139 0xa72067c0cf0fd9) (w 0x156c28746618512 0x1fb620687f5065e 0x2272401c0ef0da9 0xf6c542481d81de)) (q (w 0xb5c27382a0904b 0x209e2128a4489cf 0x36c08a80570e69 0x18ac188482981aa) (w 0xd2c0af827f154a 0x2ccc0db84d10dc2 0xb0437041b782da 0x166c2ab82cf077a))) (q (q (w 0x6dc24f8495150a 0x6de15e816d0e3a 0x1fb4370847b1665 0x6d4188810f02be) (w 0x20a40f381e50532 0x5b43bb827b0a4a 0x1dc423981b70e6e 0x33c06982bd0b3a)) (q (w 0x263c3d784ea836f 0x13c42418163160a 0x120c0b184c30e1e 0xef60b1830c8697) (w 0x1cd20dbc34b036d 0x35406d8107021e 0xcc0c0817c8697 0x14c370803387c6)))))) (q (q (w 0x14408a84eb0bfe 0x11cc06a80db01a6 0x5f60b6871d0eee 0x57c37080810065) (w 0x11cc069817d0236 0x1ddc1a5816d0e3a 0x161a019c0cf057a 0x175c57f8a51070e)) (q (w 0xc2c3f682f105de 0x79414c818d036a 0x9ec292882903ce 0x1ddc1a580330e6e) (w 0x33c15e85ef0b3a 0x19c1b70b9e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,6980034645),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(12,623991905946860888497117528197),(19,8117540273316546420869),(20,4685909891720541315093),(22,70126110225840185393381574),(23,98967322140813),(24,53330475032593),(25,626467481985997647437422305305),(38,896317491789316228),(48,1135026966690889852),(72,8818579617206003564698),(73,8389484597),(74,5476443726140886613743508215889926),(78,1144041313442013319),(79,1148517422460141730),(82,572024779621326918),(84,8412530502476195242009),(88,7305671841799350550630),(89,11140464672),(97,6789217066326187851929),(98,122515277854998205340307488280559128461316),(102,4612176960270029504558),(103,9335092931777203462164),(113,123709890871443),(114,3099287203109908037636),(124,120960574496901),(129,860289795288826018),(132,490925348289396781),(136,572024230200721468),(137,999912929481719953),(148,238717171012993045),(149,1819524076835520565),(150,59380607868976),(154,122060556427411),(189,1013431976714248337),(191,990910679572062229),(192,7674633757517434462344),(193,9445746396616225054880),(194,218259904036963),(206,10773132750418941878276),(207,10773348923201055662084),(208,10773348927599370608644),(212,38388006936213947444461621),(215,1035947774888738918),(216,554003234286264358),(217,1144041314314469545),(221,722987208043732520057752944644),(222,563003285439946777),(223,1324083581899038726),(224,12819202210),(225,1324114368627269641),(226,8302030241950336450612),(227,15100879001),(234,1035923583082487942),(241,999894786331918496),(244,69827377856572),(245,262470492037476331143924383783),(246,162179173105668),(247,468418345805676589),(248,981897982156013608),(250,14899929241),(251,69827176136751),(257,30225322444884697820577798),(258,69826236973103),(259,8523368653935823323305),(261,55528894341140),(262,4649056922773817245740),(264,572014334193680422),(266,138551150149807),(267,70126184012817578937352326),(268,1013428677709955220),(269,102266259734690),(274,3136216737647807332357),(279,22541666254865),(281,309517049787042102961060036652),(282,7674633752568625463432),(284,32038784961280735921094660),(291,468430991464464431),(293,4021845121114304888878),(300,69827176153135),(303,1071953480082833553),(306,1148539964663251104),(311,68723436593188),(313,32988368936977),(318,468396903651024913),(322,572010485164728400),(323,382843355748802585),(326,563000534983155748),(327,12819243173),(329,21103644626025583317729963198636130324),(330,3726688205987186515988),(331,17114579055),(337,59380607877161),(347,123707206213785),(350,16979255381),(351,1013397887357452423),(352,4026736657),(354,1842018978516606982),(356,1135011022027194523),(358,15302156393),(367,828732157404700766),(368,103915996954786),(369,139100905914530),(372,1013423728363831441),(378,1433766),(379,743153319124181090),(380,139653480751273),(382,572016533283668015),(384,572024230133956655),(393,887298196832829572),(394,896305396087570564),(403,1153060608667295932),(406,1062977070777933988),(409,4095641104608263618604),(419,495453140125351953),(424,140194510970921),(430,1144041314314608809),(433,88255274419400942389723140),(438,262473513614020486333089488900),(439,1837526928123871308),(440,923326993851793540),(441,126455917649972),(442,932334193106534532),(444,563003284902903825),(445,986377388634980484),(446,88859885128368867581952006),(447,119860593524899),(459,139654017630414),(461,16913375373),(464,126459139350633),(468,59380608016401),(469,68727664844845),(471,247613700556279139054196506630),(474,628943666177920021071635464352),(475,495453137709432877),(476,76775054650753708889211022),(477,3837377684772436910085),(478,53330475188249),(480,69824827498575),(484,436900846203306001),(487,468430992672546863),(534,4058752127208035393543),(536,436871705521192977),(538,3874271165776117669908),(539,52232909922324),(540,101165808427141),(557,12839492372788973043793),(567,9335065932723455115348),(582,92369178140696),(583,38085074455495893823635532),(600,968375085693083796),(602,15302197353),(604,1008875592206417944),(607,53327991832584),(611,126455112343654),(612,123708749963454),(613,4575260957424149569584),(620,981897982156111924),(622,69825901346907),(623,6510329873),(624,11275624553),(627,29140078297108),(629,1819524075560017952),(634,125359358812256),(635,1044936279962443929),(636,1026913084218613784),(640,1026919682362122292),(643,436900847075975229),(651,486445391383175204),(664,1148556458478723262),(669,2150185509078721687464053985058853),(670,98967321649204),(679,6912925781),(680,13429788191944442740780),(681,139103590523025),(682,9408843893572164190248),(684,138554371571901),(693,13503584176538181550126),(695,5192928284427944685799716188061844),(696,1071984270166843558),(697,16040902799),(698,972894627433259077),(699,139654017433774),(701,69825901387870),(723,572014334193483838),(729,247613700556247612757293187076),(730,5839167529),(732,126458870440032),(733,6778708053),(734,15436906601),(739,55616934111874615582466084),(741,12752167065),(742,98531291680769657035685929),(744,38387896242240906133602348),(753,1319609671501783044),(755,7637807827212716613768),(761,213856219611140),(762,572010484829167686),(763,216055242866692),(764,218254266122244),(765,414377898519330836),(766,1751958533056086060),(767,222652312633348),(768,3318039),(769,224851335888900),(770,468429892288651341),(771,10884011393588319059984),(773,7231862348606625349765),(774,3318025),(775,9445881505701738938530),(776,307041169819174328701557522452),(777,3318029),(778,3318031),(779,53332622827552),(780,68726725247029),(781,1819524075560075296),(782,12349440162),(783,6198795139782940868648),(784,815235105438089240),(785,184665178586136583),(786,1148541615004549255),(787,139100301197364),(788,127558852591751),(790,1892527),(791,262472305868936625201118117904),(792,3318049),(793,4685941421315644186672),(795,3219749),(796,3252517),(797,1819512527735136288),(799,3350821),(800,270245118056177705),(802,3252519),(803,84122639843412),(804,127008694296791),(805,3350823),(806,1769972931565568044),(807,67623992074276),(808,1783483730447679532),(809,122060220833945),(810,1819512527466643500),(811,1842030525603495980),(812,15503630505),(813,418872699906048006),(814,1751958535203831884),(815,1769972933713313868),(816,32989308690452),(817,37480611392548597437677612),(818,876585),(819,3837377684775725842509),(820,30225949706237499448532996),(821,8389492795),(823,55528894382125),(824,4564091872698032134110991675965480),(825,9445881505701604638880),(827,3689691127350883926025),(828,3252549),(829,3837314625581896466439),(830,3318085),(832,172881056756119169842808993604425834897447),(834,3252551),(835,1819512527668027438),(836,3318087),(838,1824016129241759820),(839,756685010740740136),(840,1783483732595425356),(841,224307217989731),(842,999893686149185681),(843,1148544912465641617),(844,8043748802220791185540),(845,57180980633648),(847,3318097),(849,382845004546236437),(850,122060489080992),(851,1783483730447704105),(852,3318109),(854,68725584339004),(855,8264952076524132671509),(857,1153045214564942032),(858,3318111),(859,130857454854319),(861,77379554490089513927573649),(862,80273342496875),(863,1026900988382969956),(864,954843394345042004),(865,126459139391593),(867,1134987379439861884),(869,1143994578694602878),(870,963850593599782998),(871,1035908187637710950),(872,684627416702812184),(873,1008886589873487968),(874,810728206269186100),(876,1035951070872674400),(879,3984965149811403989012),(886,15089616805076205092868),(889,1035920283473354776),(893,3984965149812410720297),(900,123156577460320),(903,572010485164728345),(905,9445746396616023736480),(907,3837377668281373466665),(908,32040260732335680246677510),(909,53330340872217),(915,4685909891720273322016),(917,262461424171356899304313880582),(918,56631627399206),(929,4160954385),(932,553977392339886100),(939,1013430876934627488),(942,29139474219027),(943,1035953270701236276),(944,7859069664260307075112),(945,1035926878865449012),(946,4161011729),(947,125356406022196),(948,139653278580841),(949,138553766936681),(950,125358553505876),(956,53332488618009),(963,17114833121),(969,2619748435429958017045),(974,8560329672983143260247),(978,14905541226987331616800),(982,17114652841),(984,2150187988282423767324715278041097),(986,68010268698602297288294545),(987,382835107532316694),(988,101167217877125),(989,15503335559),(990,69827377741886),(991,51682885672982),(992,486444288650321940),(993,69825297276990),(994,8523332619641111781512),(995,15101255887),(996,382838957635182617),(997,69827176489022),(998,117108189724696),(999,51682885394454),(1000,139099495890984),(1001,69827377725500),(1002,846776246486589580),(1003,17114243225),(1004,1013428675763445896),(1005,495453140528439366),(1006,114905475432480),(1007,1580821749363753036),(1008,119307280056404),(1009,60480052396080),(1010,119307280056406),(1011,17114267814),(1012,2089144),(1013,139098422149144),(1015,127558852731046),(1016,15503917271),(1017,69827377872990),(1018,572017632124526614),(1019,69822142816288),(1020,69827377872958),(1021,15101255815),(1022,140202833797255),(1023,4161085472),(1024,104463940657294),(1025,7859123705255805616180),(1026,139103254118496),(1027,990910679573176468),(1028,8117526762517664243845),(1029,12348424224),(1030,140202229817542),(1031,16979230772),(1032,32039854985043497118449708),(1033,12349415559),(1034,6494042131851214160008),(1035,1507391),(1036,9445746396616023343249),(1037,47834460618772),(1038,990909028627644563),(1039,17114530007),(1040,118757524668552),(1041,84122639433780),(1042,68010121088617062100770900),(1043,1031448024491663508),(1045,14497276039),(1046,125354526973976),(1047,1212563),(1048,1745043),(1049,1071984270166769833),(1050,9297843613625530097688),(1051,468430992873914404),(1053,123709555400902),(1054,69825498669118),(1055,46733808001044),(1056,69825901346878),(1057,69825901404230),(1058,1507491),(1060,118761551667348),(1061,972865490711117969),(1063,9371954918370892693659),(1064,45633759518740),(1067,32040223973969267557703684),(1068,554002134774620196),(1069,572010484829143110),(1070,53332488618001),(1071,16980336855),(1072,463926291520200745),(1073,3837377660034230853670),(1074,454892702644117542),(1075,69827377856604),(1076,68723033899040),(1077,8389607469),(1078,53332622442513),(1079,114905475416096),(1083,67623992074260),(1084,563000536660877337),(1085,54407860551667615931891737),(1086,68725651185684),(1087,563009333223923732),(1088,4612172464368527114300),(1089,11140562992),(1090,140203706007647),(1091,14899970267),(1092,17114562779),(1093,55528894308390),(1094,936845489248239752),(1095,382835108740366361),(1096,69825297104947),(1098,1013430876867526816),(1099,68727664844892),(1100,17114710238),(1101,238708374114467845),(1104,7674638263316085088398),(1105,68725651243059),(1106,9371909852130196578344),(1107,990912327162527892),(1108,68727664451629),(1109,144128933447737351),(1110,32988100558865),(1111,2576175541549732120287690179051581),(1112,15503909017),(1113,486445941139071012),(1114,454896551270432809),(1115,495453140528291910),(1117,127008962699433),(1118,69827176489054),(1119,8117414164280642797713),(1120,69826371084375),(1121,495453140528439334),(1122,76472675441733133845823633),(1123,38387490413869084560539692),(1124,97318457409577),(1126,9445746396616225038496),(1127,68727664844860),(1128,563007134804508708),(1129,972894630654935133),(1131,121504558719036),(1132,12752224443),(1133,123709958054101),(1135,1035944471051493460),(1136,69827377815646),(1137,1148541614534877382),(1138,12349153415),(1139,15503655047),(1141,936845490254913671),(1142,12148138137),(1143,140202833805527),(1144,12348547111),(1145,563005482785480745),(1146,572016533284118576),(1149,815235655193903188),(1150,118761685901510),(1152,1134986279256465449),(1153,8389361723),(1156,1747442840008957956),(1157,4612172464368527310884),(1158,32039670540121858879045636),(1159,53332018831392),(1161,382843355748802580),(1162,563000534983155732),(1164,752158315597078564),(1165,9334975842585475760268),(1166,1837526928593731665),(1167,123315119569141137683497041),(1168,495453140394049613),(1169,387322213545590788),(1170,4026867744),(1172,14430027871),(1173,1482899),(1174,69827176046639),(1175,69825296998447),(1176,37480722248671019093557292),(1178,572010485097603104),(1179,468396903785209861),(1180,4501460462632102674469),(1182,140202162503791),(1184,37480611536681379847323724),(1185,3837377674879047172133),(1189,936845490254913669),(1191,7181500496),(1193,14899929301),(1194,17114521813),(1196,572025878931578965),(1197,68726255534148),(1198,563003285440167968),(1199,16912310332),(1200,69827377799228),(1201,3984965149810598518789),(1202,127008492945623),(1203,3099395315889445421062),(1204,17181958366),(1205,58830852235300),(1206,123616465476733266517180420),(1208,68726724976693),(1210,4612154448320146350157),(1211,563007134804615245),(1212,468430992672219143),(1214,382828510462550021),(1216,262473817100029646078455365636),(1218,3837386691975785865248),(1219,1837514832556367876),(1220,97927603561242183510564868),(1221,486445941273698372),(1222,468429892825489444),(1223,8523702366),(1224,8523595835),(1226,5922721126019523290836145675747332),(1227,12147720276),(1228,130857454854359),(1229,56631627014151),(1230,572024229395554336),(1231,563007134804353069),(1232,69827377455136),(1233,4501496501875354517541),(1235,468400752277233669),(1236,1026940575633997924),(1237,1148556458478780606),(1238,3837377657284981891077),(1239,15503909077),(1240,752158315597078536),(1242,58830852235332),(1244,1556519),(1246,563003286044188704),(1247,1148544363716395168),(1248,1819512527466668073),(1250,981902380337037398),(1251,314468809981099630207420448812),(1252,8486502177488550289568),(1253,127008492937429),(1254,8560329700476840444040),(1255,53332488609824),(1256,3984965149812410654761),(1257,14942434715138039472204),(1258,14610393321811267543116),(1259,1004420928631717972),(1260,563007134804607024),(1261,436895898266763281),(1262,1819524075560099884),(1264,3984965149814424215629),(1265,68726725247067),(1266,14497276111),(1268,6493974569610130817159),(1269,3837386693622704234528),(1270,1468220762757849127),(1271,1135008823070654488),(1272,1148538315999994054),(1274,454914145603756037),(1275,68727664902197),(1277,9445746397715736682656),(1279,563007134804508732),(1280,563007134804508725),(1282,486445940870610961),(1283,53332488167441),(1285,69826236964912),(1286,140203169423528),(1287,572025878663045180),(1288,756688860038086696),(1294,59380540940324),(1295,68726255165481),(1298,120960776315013),(1299,8302034753247350751377),(1300,140203303690447),(1301,140202162692249),(1302,60480052568102),(1303,123705326993553),(1305,140203169398944),(1306,9445881507353825247377),(1307,37783470230429187420225597),(1308,1153045214564942040),(1309,53332622385169),(1311,8302034753247350726816),(1312,69827377815614),(1315,1837528577726980174),(1317,1071984270166909094),(1318,1013431976714764496),(1319,1013431976446263501),(1320,60480119504937),(1321,34087612129297),(1323,1062977070777794597),(1324,563003285440184388),(1326,6510067729),(1327,14698610903),(1329,972878685320454279),(1330,1013428675763445908),(1331,4161241129),(1332,2089126),(1334,8560262142083107987609),(1335,15503655081),(1336,11878776892),(1338,123707407409300),(1339,262470492037476330044412796974),(1341,32040297616812779986280454),(1343,1148475086497136710),(1345,563003283896442905),(1346,981901280825409620),(1350,47834460635158),(1351,563007134804648013),(1352,88859885128367218314510342),(1355,563003285440069692),(1356,981897982155882520),(1359,1013431972284997774),(1361,828750302635262097),(1366,122604070322279),(1367,572025879535558743),(1368,563007134804705316),(1369,563003285574426644),(1371,15101313239),(1372,123709958054086),(1373,114906347962472),(1375,1013402835629580436),(1377,15053020599040051159118),(1379,454892702778163205),(1380,3837386660635610390535),(1381,1148557009174143198),(1383,47833453633555),(1386,25390246427772384673071110),(1387,423386199231766547),(1390,121502545084448),(1391,468429893161033796),(1394,13503584176538181550119),(1399,563007134804443172),(1400,981897982155816976),(1402,17614360255194815450199064448174727207),(1404,108307734503444),(1405,68727664771117),(1406,59380607868999),(1407,314468810017979606455237853228),(1410,53332622811168),(1411,117662039179350),(1412,130857387729111),(1415,885524789128048197636),(1416,1475820599486753849348),(1417,247606143699950350403966746630),(1418,32038674249289998237229062),(1420,1008926177124515936),(1421,1139532215585275928),(1422,495453140528029734),(1423,454892702778335252),(1424,1067474069577007252),(1425,32040076413534074370113612),(1426,572024230133956687),(1427,32644834507263269157642261),(1431,14610298741271156154444),(1432,990909029164458132),(1433,9445746397716004733073),(1434,3726656680787848798228),(1435,563003285440184340),(1437,572025878663061566),(1441,32040297760945562395926534),(1442,382835107062530056),(1443,468429893160902701),(1444,68726725271643),(1446,8302034753247350358161),(1448,68726724984891),(1451,1148556459418321086),(1452,490945691066671136),(1453,549493036447842323),(1455,572025878461669447),(1456,3837377684775725506565),(1457,29140078370836),(1460,65289336792998573841121414),(1462,123707407409288),(1467,8523726907),(1468,274854728576339464525059670060),(1469,1842030525804879918),(1470,262474420123940274566078980100),(1472,15053106172381042032672),(1473,37782842978067640652111918),(1475,53330475089945),(1476,309521885969958425393552113710),(1477,1842020078028251140),(1480,68726725238869),(1481,69825297104943),(1485,572025879468318782),(1487,563017031013433421),(1490,8302034753247149424800),(1493,1843415),(1494,15503704199),(1495,59380607877137),(1496,12752167081),(1498,891803995416363143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c0bec12f0d81 0x189a0dbc1470296 0x188a019c2bd0066 0x4a40f3434b820e) (w 0xc3417789c08253 0x4d400945578622 0x5b42cd856e8bdf 0x1df43b885eb08e6)) (q (w 0x34c15e859d0e3a 0x8e22b7c0cf0066 0x79c0f080570486 0x4a211cc3110532) (w 0x8e4187412984f6 0x35406d816304f6 0x1ddc3d687370a4a 0xcc2ce82bd0efa))) (q (q (w 0x203a019c56f019e 0x1022019c033057a 0x1faa067c48707da 0x1f32019c2bd0066) (w 0x5ac46242398326 0x188e15a8a6e8adf 0x189e13d827f0db5 0xa82315c097016d)) (q (w 0x5fe0c9871702fe 0x1cd615e842b0ee1 0x34c3d883050525 0x21940f380510246) (w 0xa4e13d82d70326 0x191c1a185270769 0x1cdc29282930ee6 0x1ddc3be84730c46)))) (q (q (q (w 0x5f2149c2bd09e2 0xa4c0138147057e 0x1dc423982cf0e6a 0x26e44324027857a) (w 0xa4e2cd877282fb 0x188c39b827b02fa 0x9ec18582ed057a 0x1d2c01386230e6e)) (q (w 0x5c415e80330b3a 0xaf42ce87710066 0xa841458966804f 0x54c427815a82fb) (w 0x1bea15fc0990bce 0xe2c18e43b5862e 0x145c0ec8a2c8e6b 0x79c0e181e083b3))) (q (q (w 0x1ebe124820c8f5b 0x5ac4a588eb0d1d 0x22d40be87168fdb 0x1745c5417d8326) (w 0x20a602e889a8e2f 0x20e62af83310fb5 0x2742393c7270985 0x120c39348478a8a)) (q (w 0x10a407a83fc8e4f 0xf7c1ec81f0909b 0x214e1928b30909f 0x180a42ac55d1181) (w 0x13ea438c0db01aa 0xeea200c5930802 0x13b21ddc89b0336 0x216a439c01b003a))))) (q (q (q (q (w 0x13ce1f688c109e6 0x250242dc5190e09 0xf3a43ac4c1160a 0x3d438148938b2a) (w 0x227613a8a0a9137 0x227e06a80db0bfd 0x22e608383350819 0x2d32462c3ef15ad)) (q (w 0x152c50548cb82f2 0x2c5432182750cbe 0xa2410148d5837e 0xb5c0848a0a8407) (w 0x1944f4410984ea 0x23a624c8ab891bb 0x23ae19f852b0a15 0x1e6c33288bb0e81))) (q (q (w 0x81a3cdc7850f46 0x253c1e2833f083e 0x81e4da83170f46 0x1bac19f80810f89) (w 0x1e444a783c507a6 0x1d044da8317040e 0x1e8c3cd87850cca 0x81c28f879a840f)) (q (w 0x1bae28e84fa840f 0x6fa3cdc44f0b89 0xcdc345864b0cca 0x146427d84fd008a) (w 0x14dc29a820906d6 0x10642074207840e 0xdae0b288ac8413 0x27da207c85107ed)))) (q (q (q (w 0x127c3da44198a7e 0x150429085868a6b 0x192e2308a388a6f 0x472230c461110d) (w 0xa2c1d747a38072 0x5cc59943af8b2e 0x1d2c15e874c8f6b 0x167415e86c090a3)) (q (w 0x118624a8460910f 0x27ea47bc1b10bb5 0x2a1247cc41f092e 0x222247fc9c5057a) (w 0xb4c57f490588ca 0xe44c0490785b6 0x24464fa8117023a 0xdba320c2dd0c81))) (q (q (w 0x120c3878b050892 0x19b417985a9133a 0xbce0b186570c9a 0xfdc01c801d1219) (w 0x19b608b811d07f6 0x46c01d803d09fd 0xc8c25a490d9336 0x195c3628550922f)) (q (w 0x24861e68920924f 0x13ba456c15f1159 0xa740c585910832 0x1dc220cc2d90542) (w 0x24ee15e89338b3a 0x1c7c19f81890a15 0x12a425184d8927f 0x21462ce88509283)))))) (q (q (q (q (q (w 0x143a4a2c46306fd 0xb6418549478312 0x252e15988449293 0x25124a6c2b51089) (w 0x169438a494588e2 0x4400486c105b2 0x1f7c245494f801a 0x254613d85368fbf)) (q (w 0x149c29586bf0d1e 0x255e00680090022 0x9ec1e28a6d0e21 0x22042c38585062e) (w 0x10a42d086bf0a82 0x24fc00386c1129e 0x34004801112ae 0x25be15a84f692af))) (q (q (w 0x1c944ab851109c2 0x2440686cc89c3 0x221c406c00d0022 0x255e00680090022) (w 0x255c2bb83bf0821 0x221c3668423067e 0x84c2ad84e10e5e 0x1c9400680090022)) (q (w 0x251e19f894689c3 0x255e2d088cf0d7d 0x25ce1fe84450b91 0x287c2a0871511f6) (w 0x1afc34786c1129e 0x14ac1a4834f000e 0x142428785110a4e 0x251c38f88870e5e)))) (q (q (q (w 0x440c4872509c2 0x255a1a4c00d0012 0x3ec36a829d0b22 0x34004801101a6) (w 0x28042ba85c889c3 0x1b542d086bf0a82 0x253c21484e10b4a 0x1cbc28880070d82)) (q (w 0x340048011110e 0x169445a86d489c3 0x111434785c50b22 0xffc10b83fd0106) (w 0x1afc1f8894f0852 0x1cbc1a484f10b42 0x24008800d110e 0x64c4b787108aeb))) (q (q (w 0xc5c2a0898a92af 0x168435f83a10aea 0x221c397834909e2 0x138400680090022) (w 0xe842a7871c8743 0x47c10b43a18692 0xc5c388808309ee 0x34003881b0a3a)) (q (w 0x47e06983ff09e2 0x1b5435f89570541 0x1b044a788fb0b42 0x13841d080d3023e) (w 0x44443872f0692 0x47e37a800d0012 0x85e18b84e512e5 0xe8637a894b0e29))))) (q (q (q (q (w 0xbb4270c2d914cd 0x25343478189055e 0x13de008800d0012 0x177c41e866f118d) (w 0x126c39088911322 0x203423d82ed0e62 0x1cbc2cd86bf0822 0xabc211834909ee)) (q (w 0x3400486cd0312 0x157437545758022 0x15d419782ff0e62 0x135c4a6868f0702) (w 0x13dc397859b0d7e 0x240c482af0692 0xdfa1a4c00d0022 0x108c4f2834914be))) (q (q (w 0x3400880090d9a 0x13de16c8a0e8693 0xe822bac471147d 0x47e37a811f0692) (w 0x23321a4c3eb07ed 0x62415743a188d2 0x166c39146eb85da 0x197c16284368deb)) (q (w 0xe9c19b86830d16 0x1f6c49088c3008a 0xb1637a811f0e52 0x203627e89ed09f5) (w 0x1a1440684d70de9 0xf1c48787290d22 0xb1408f81630986 0x4400688870a32)))) (q (q (q (w 0xb1426084470012 0x221c08f81630a32 0xb1600680110012 0x1bd606f859f0e29) (w 0x139c34387c90665 0x157c3468561023e 0x111c2cf86d50e52 0xb142af86f50cda)) (q (w 0x1ca408f8163121e 0xb1600680110012 0x58c44587b10239 0x1ca437a80a90daa) (w 0x149c35f852b0d1e 0xb143928887127e 0x47c00680090022 0x261a162c59d0e3a))) (q (q (w 0x2d4422784510cae 0x8fc13a80230b92 0x58c1de83111102 0x150428f811f0e52) (w 0x1c42336c2c50e5e 0x1c05486f58562 0xb3c15285a50e3a 0x34c0c387150cda)) (q (w 0x19b628f84db023e 0x2e2c3d8cb2f0811 0x106c33f86790e3e 0xc5c2c983fd063a) (w 0x13b4274844508a2 0x2436087291216 0x1ec2276c00d0022 0xc7438f8679020e))))))) (q (q (q (q (q (q (w 0x163c228865b0836 0x220446785c9042e 0x35436084ed0532 0x150433680df01b6) (w 0xb1439787290a3e 0x34c00680110012 0x11244f144ed823e 0x19b62d086c08cb7)) (q (w 0x34004801101be 0x1ec42d187148f63 0x13b608f84ed0e46 0x1a3c25e86a70d35) (w 0x144429683c70cf2 0x942778857063e 0xfdc1fd83e9062e 0xb5439481870bf6))) (q (q (w 0x21fc2a3853f122a 0x1b542d0871d089e 0x2427687230b46 0xb14397800d0022) (w 0xb6c12482f2830f 0x2494187853705a6 0x1c54054816304f6 0x136c394868f0f82)) (q (w 0x13b40c38541023e 0x4400482c50e5e 0xac44224187801a 0x1b541768a8287d3) (w 0x47c0c483e9055e 0x4400482c50e5e 0x15da0c3c187001a 0x84c4a3833f11d2)))) (q (q (q (w 0x117c26742138f8e 0xb362d182cc858b 0x5b43ab857506fd 0x13b60c48a6887d3) (w 0x126420f888907d1 0x17242d484450e62 0x168c35f8541119e 0x4400481870e42)) (q (w 0x1ae424543e9801a 0x96421b869b0cae 0x13b439885a90f7a 0xffc0c38729060a) (w 0xc3a2fdc2db05a6 0x14dc2fd83a516f2 0x2a3c394827b0546 0x21fc22582db05a6))) (q (q (w 0xdfa2fdc6f50a82 0x1cc42ba89451112 0xfcc433841f13ca 0x1c921bfc16d0936) (w 0x1c841bf898b0426 0x1afc2fd8541030e 0x211400680090022 0x84e38e83e90b46)) (q (w 0x84e109859f0e5d 0x149439288eb0e21 0x84a1bfc1890a32 0x1b02109c37f0b4a) (w 0xb341bfc0070b4a 0x4400482130e3e 0x17b440c4213801a 0x543908173088a))))) (q (q (q (q (w 0x13b439887d30582 0x1cbc08f82d9030e 0x2410986d5110e 0x1fca166c00d0022) (w 0x1ed4003847b0af2 0x170c22282cd0e3a 0x1cc42f685a90fa6 0xb64160801509da)) (q (w 0x1b540c38721023e 0x24443872f0426 0x462166c00d0022 0x290436743e98076) (w 0xabc37582b906ba 0xb644678723108a 0x1cc408681890b52 0x47c10986d509da))) (q (q (w 0x84e00680110012 0xf8c0b984731129 0x61c3908743002a 0x2408f82cd0d9a) (w 0x84c397800d0022 0xf8c44a40098dd6 0x46210883a801b 0x2c640b184231531)) (q (w 0xdec20b84150936 0x241b88375062a 0x84e2568416830f 0x2418a841b0829) (w 0x2418a8212859b 0x2418a892889db 0x13ac2cf86d48af3 0x24d436383c70d1a)))) (q (q (q (w 0x1b044de890f0986 0x105c24d8b19059a 0xc541bd86bd0af2 0x61c004837106ea) (w 0x17fa0c3c4ed0d96 0x225a06bc0d701ba 0x168c4d442cd8b52 0x34c46944ed8a3e)) (q (w 0x15040c987c11216 0x1c360866d0d7e 0x61c4e283130a4a 0x241bd837106ea) (w 0x1b0444386c70852 0x61c4e28525000e 0x241bd837106ea 0x17ee2a087c08af3))) (q (q (w 0x3542c9867b12cd 0x17ec48584e90712 0x1b1c2d086bf11a2 0x271400386c1110e) (w 0x15e43688525030e 0x241b8837506f6 0x17ee2d089a88af3 0x271400386c10326)) (q (w 0xdec1b88375030e 0x17ea336c5250012 0x1b1c33685790a82 0x271400386c1110e) (w 0xdd41bd8525030e 0x2c422bcc00906e2 0x47408b890d020a 0x120440845fb89ae)))))) (q (q (q (q (q (w 0x112413582770cdb 0x281c1bc858b0986 0x19b2135c16107a6 0x130c12084510892) (w 0x9de2c2858b098a 0x2b5458880d50bf5 0x135c4c5890d0776 0xf141e687c50d9e)) (q (w 0x5404083150626 0x1b1c2a0897104d6 0x61c4e2851f110e 0xdc41ba837b0d7a) (w 0x9ae2bc868f0012 0x9ac2c5899f04ed 0x150428f89710d7a 0x61c4e288870d8e))) (q (q (w 0x241bd837106ea 0xb740cc864e84d7 0x58c13542779152 0x10942148b190da2) (w 0x241b8837506f6 0x21dc467426b87e2 0x167436380d305b2 0x168435f826b07fa)) (q (w 0x1862135c0090626 0x167435f86c70a82 0x9ae13584450b42 0xc5400385190161) (w 0x271436085790d1e 0xdc41bd818704d6 0xdfa058c00906ea 0xdd40c389c509da)))) (q (q (q (w 0x1b54004837b06e2 0x2d2420340b18162 0x109c10c418787da 0xc4e2f5864a84d7) (w 0xde634d85630fe5 0x27aa1bdc0d50bed 0x18aa1bfc4d7079e 0x228c45a406980d2)) (q (w 0x15e61bf881089db 0xc722fdc4510989 0x1194005464b8cf2 0x9742bb466d88ea) (w 0x2e40a680be84bb 0x8a411183108173 0xa3452385c2829b 0x36c205896d074e))) (q (q (w 0x16442cb828b0f9e 0x832114c29b0542 0xb240a545c3847e 0x124420942c9828a) (w 0x1af62c68a368d4f 0x2ed2135c0f504d5 0x25c1dc82bf049a 0xafe2368ba4849b)) (q (w 0xee6110821f0541 0x2a365c06d0da9 0x1d9a34cc6990676 0xe4426c46cf8b36) (w 0x2c8a375c43d0766 0x3c409146f58712 0x1ca62b182328e4b 0x1372397c46709b1))))) (q (q (q (q (w 0x1a0c342865f13aa 0x197e46b84d089bb 0x1514505821f1439 0xcfc42187528e63) (w 0xf1c24747b1865e 0x137626e880c891f 0x104a3dac1310285 0x1c3a547c59282)) (q (w 0x108421387cf8e9a 0x1be421184109033 0x1d3c36e8add02c2 0x1bac1e283d707b2) (w 0x21ba41ec3b110a2 0x20f43974843888a 0x210c3a7472f8722 0x20f40b186f8907b))) (q (q (w 0x1e4c3df483d8e9e 0x22c41b94793880e 0x11141e282850e9a 0xdca421c83d0e9e) (w 0x20f421189f1067e 0x1d6c397839108f2 0x1564277486f9086 0x69406983170286)) (q (w 0x183c1fb83f50116 0x17c44d585e104b6 0xf9429e876702ea 0x1d6c437874d07ce) (w 0xddc21f883d1086 0x1bac222871508f2 0x1d2c288872f0722 0x7161eb81c4834b)))) (q (q (q (w 0x1d9a0d2c1a50722 0x7d20d2c1a50b42 0x2442f443e58dd6 0x11141e287788123) (w 0x1d3a1f2c3e50df2 0x7161c883e5038a 0x1b7448283d909b1 0x1d2c1c883c510ba)) (q (w 0x6940e2874d000e 0x11b43a743e5888a 0x1c3a583e5087f 0xf960d281c50e9a) (w 0xf943ad8285087d 0x7143a680070e96 0x69622283c5034a 0x1d4436e8541175d))) (q (q (w 0x14641e285a107c6 0xa1626b895a838b 0xf9625284ab09b1 0xcfc29382570a15) (w 0x26e21cbc3970aee 0x105c428443f85da 0x1d4442887b108f6 0x1ec442845598b36)) (q (w 0x1052307c59b0ea2 0x1bae428860f0846 0x10520f9c1f30571 0x186a307c8510c1e) (w 0xf1c32b868d168e 0x1d3c0b184c3123a 0x1d2c333860f083e 0x26443a88755135e)))))))) (q (q (q (q (q (q (q (w 0x16bc2c7858d05e2 0x166c36785df0bb2 0x1bac37c88510ab2 0x2c540eb82b88c1f) (w 0x1cc40da8045054e 0x183c3a98a2d09f6 0xbb4178858d0dd6 0x1d542ef85d91322)) (q (w 0x15642cd87510d9e 0x26640f9850e8c1f 0x15fc18782ed0556 0x156c3a781630986) (w 0x1d8c37c833f0ab2 0x20ea0f9c8510c1e 0xcfc0f9850f883e 0x22c4428860f0ec6))) (q (q (w 0x7ce428860f0ec6 0x107c2f583e31469 0x58c0af86dd0e9e 0x24f42c3455990a2) (w 0x84a2bfc75b0a8a 0x7cc3ad8213867e 0xdfc331460f90a2 0xaec2bf860f0ea6)) (q (w 0x1d54187831105da 0x166c0f988510ea2 0x7e22bfc5b70d9e 0x1f6c0da857d05ee) (w 0xcfc3a984d709fe 0x1f1420b834f065e 0x166c3a886cf1282 0x98442881f30eb6)))) (q (q (q (w 0x1b7413d87330102 0x23444641f984fe 0x1ccc0fc83df0102 0x98413f827b0dba) (w 0x108c40f41f98afe 0x7e42ac86f905ef 0x7ce42881f30eb6 0x133a0fcc16b0d29)) (q (w 0x1a620d2c4d3034a 0x10544a980d10882 0x106c1fe83210e2a 0x110620d882a869f) (w 0x105421e84750d31 0x1b54075834f0ca6 0x107438a844100f2 0xd3e411882081d7))) (q (q (w 0x3ae20e80eb07e2 0x200a0d2c1710349 0x11d41f2441d81fe 0x134c40383e489a7) (w 0x16a445743e58826 0xf94220841c89a7 0x7cc3ac43e58836 0x15662ae88f68883)) (q (w 0x29c05183d10109 0x28e06d837a810b 0x29e163822d0205 0x40e43585910c81) (w 0xc721bdc3df00d1 0x2241ce457f803a 0xd9c22b40898656 0xd0c314432b88ba))))) (q (q (q (q (w 0x1adc12d82ae88af 0x3f401a445d83a2 0x4cc24a8a9e8c1f 0x3b407e80b08c37) (w 0x1bf415e86fe8c53 0x16a408889f68c83 0x11a40f8411185b2 0x20c430f465388be)) (q (w 0x1d8421481690246 0x1ccc16c88808c3f 0x1cf425a85a50a82 0x1cf2192c317064a) (w 0xf14288852713b2 0x189c192835b06be 0xd0c3dd806d0852 0x1cdc30f859d0e8a))) (q (q (w 0x9ec44143258dee 0xb641a7461f83a6 0x10a4036861f0ccf 0x20c403c86d48c3f) (w 0x199e21482d90cce 0x20c409180790161 0x24940ae842901ea 0xfc42d2861f0cce)) (q (w 0x187c31183248c3f 0x1d62192c10d07e2 0x1fca30fc75112b6 0x562333c7bd0492) (w 0x146426341598262 0x11ae235846e898f 0xc4a237c49b11b5 0x40420e43138926)))) (q (q (q (w 0xba60b982e8883b 0x992006c1730019 0x14cc4934265895e 0x19ce00486728a67) (w 0x6da34ac0d50eb9 0x145448641b782d6 0x134e4c784d28d6f 0x1e9a367c5250e89)) (q (w 0x19dc54646eb8a32 0xf9c1fb83890232 0x96432a46779036 0xc1d388568e2b) (w 0x19de54686770f7e 0x37c397caf90831 0x14f23aec0070a22 0x1b3c3ae87618b46))) (q (q (w 0x1de600384b5057a 0x1d8600387610969 0x1cbe00385110e5d 0x1864146853f14ad) (w 0xfce16c831707e6 0xbc16482310295 0xe6c59082c8805f 0xd4e1a981228737)) (q (w 0x189424980130161 0x135426685ed1452 0x13bc48b832906a6 0xfd4222802f0736) (w 0x5dc39780d307e6 0x123421587610522 0x12d426386cf0ef2 0xaf4003851107ce)))))) (q (q (q (q (q (w 0x1baa1a9cabf005f 0xd0c1b985bd0e5e 0x206c058831706be 0xd4c06980e701e2) (w 0xaf40038511056e 0x5c401780830856 0x72c53482f8856f 0x1c3b586eb05f3)) (q (w 0x6ca1afc2bd06a7 0x14440e5845d14d2 0x216a0d9c02f000e 0xd7c00381b30eba) (w 0x19da0d9c02f056e 0xe2427183af020e 0x257c150829d1036 0xb6406f88790d5a))) (q (q (w 0xaf400381b3105a 0x6ce01782b706be 0x6cc3b386590b79 0xdca15bc007005e) (w 0xbc00382f90b46 0x1aca017c2b70366 0x2c20d9c463092a 0xaf43b942b78016)) (q (w 0x52c118803485f3 0xd61c8838f0592 0x8c623982e70295 0xdea1afc5270fdd) (w 0xf8c578437b811a 0x241425082bf0aea 0xe3e23684250eae 0x1dd20c1c5ed0305)))) (q (q (q (w 0xebe15e839b8b3a 0x1f7a1fac5330b09 0xebc3c1445d886e 0x1042249c49b075f) (w 0x217c26681af0762 0x13561d7847302da 0x135424b8491035d 0x5b42ba41af875e)) (q (w 0xeba0d7c1af0926 0x2d7a0d7c1af083e 0x1f443a24491874e 0x16743c3877c8927) (w 0x13560b486a4892f 0x125416244e3894e 0x1e603c8724858b 0xb61ac83950059))) (q (q (w 0x2892277c51b11e9 0x15d434c462588da 0x4cc23184428cef 0x5860b086ee8887) (w 0x5240aa843d08f1 0x3dc07486c688f3 0x1c1a986ce8d5b 0x246099809086a7)) (q (w 0x182359c4a70bc9 0x56c05e84a70726 0x492030c5e7016a 0x5a408689ef01f6) (w 0xe4e257824c81f7 0x298a07dc42901f5 0x1dec1a987890846 0x179e08689ef01f6))))) (q (q (q (q (w 0x179c35689ef0961 0x1dec1a98789021a 0x108447740fb81f6 0x3ee0b480fa8963) (w 0x4722f3c5151315 0x17ea356c1170e2e 0x120423e836f123a 0x120c333447d9702)) (q (w 0x199e2d4886a8bf7 0x225a363c4ad1395 0xc3c18586bd0976 0x15ac0f282490afe) (w 0x1974364867515ca 0x15043aa865b0d1a 0x11044bb83a504f6 0x197448444bb8a42))) (q (q (w 0x6542d586bd0ad7 0x148448588970b92 0x2e2c34541958a82 0xdc19c8409135a) (w 0x10cc0c38b490df2 0x1d545918823083a 0x9ec22085410a42 0x14ec274441d8e96)) (q (w 0xc2c2c685ab0492 0x14dc1d28b51119e 0x1504151897704f6 0x5743b244338a42) (w 0x1a7415f824907aa 0x1a0c342849d0c9a 0x61c42485cd09b2 0xb6c16983c5083a)))) (q (q (q (w 0x2c8c217874f084a 0x173c25d81950866 0x25dc13d8537074a 0x1d2c363874d0546) (w 0x148422085410ea6 0x107c4b241878eaa 0x14841f887cf0932 0x156c25685e0832b)) (q (w 0x1f3c0ca85f10a6e 0x16dc290818707e2 0x61e13d84410ea6 0x1d2c3a7816d0e25) (w 0x25dc40882330892 0xa8c17e8445078a 0x199c3358b25059a 0x61c3ad85ed0b52))) (q (q (w 0x15042db85210eaa 0x25720c3c27b0882 0x2bf4203419582c6 0x15040ec853685fb) (w 0x1d2c135874e83b3 0x25dc1998b910cb6 0xb4c16d82a303b2 0x1d542f38433062e)) (q (w 0x11040c385410a42 0x204433e898883b3 0xb6c15183830caa 0x14842f3843305a6) (w 0x1d542b0855f0a82 0x76437c827b135a 0x14dc2208521030e 0x26f20ecc27b0882))))))) (q (q (q (q (q (q (w 0x1fc5b4426b82c6 0x7a21a0c4110682 0xbcc22484d3029a 0x26743de84c1160a) (w 0x16a40b189a10bf6 0xcc3ac87550906 0x1d42179c75b021a 0x13c439981870b42)) (q (w 0x61c212809c830f 0xbcc3a7802f0e96 0x27441886d4813b 0x1d2c212846d144a) (w 0x276179874f005e 0x2e443f9844f0fbd 0x15045cf8b25059a 0x1d443b385a90ab6))) (q (q (w 0x22ec29587591066 0x1d2c3aa81f3067e 0x1d6c04e874d07ca 0xbce1df8416830f) (w 0x1d340e885050aee 0x2743a6835f013a 0x1d343a88b090ea2 0x61c39981d9013a)) (q (w 0x126c2f681a4813b 0x7cc04e86f90842 0x16843a541878e9e 0x1d3c0c3874d005e) (w 0x27419286f8830f 0x25920d2c1f30eb2 0x20640d287cf0936 0x1be43a781870a02)))) (q (q (q (w 0x17f20c3c1d7013a 0x141c3de41a585e2 0x274c4ee871483a3 0x1e6c3aa854703a2) (w 0x113c4338afb1206 0x61c3ad85a90e96 0xc943ac41878882 0x1be40c380eb10a2)) (q (w 0x188c37c40eb813a 0x2760758733013a 0x1cca075c1cb14d2 0x14f20c3c0eb03b2) (w 0x16843e740eb81d6 0x3ae0c3875101d6 0x61e20b85050bd1 0x2720e8c41f0e9d))) (q (q (w 0xd0204ec0eb0426 0x107c2f840eb8846 0xbfc25684130bca 0x104c4e981d0864b) (w 0x11ec4358b9f13ba 0x1d8c47085a91482 0x11042db83250eb6 0x1d541f883730f9e)) (q (w 0x13420e8c09d0ea6 0x1d64236816d038a 0x2ab43a583e510a2 0x17b43ac85a90ea6) (w 0x173c3a583e510a2 0xd063b18aae864b 0x1d341a083250e9d 0x1d2c1f288510eb2))))) (q (q (q (q (w 0xd0658a88c2864b 0x1b2a15fc16d057d 0x1d2c214834f00f2 0xc921a7c83102d2) (w 0x1892192c1d1013a 0xd3c3a543a5884a 0xf9637c834f83a2 0x1d6c17f81f31355)) (q (w 0xdec36a4411864a 0x180c36e801702d6 0x1364418847d07a6 0x129c46288b90986) (w 0x1d54208847b095e 0x1d4c0f9875902c6 0x1d3c1f289550e9a 0x1d2c192875b013a))) (q (q (w 0xa5c3ed41f383a2 0x11ec2d087510ebe 0x7443a583250eb6 0x1be214bc09d0ea6) (w 0x5740698083022e 0xc5c26683fd06b6 0x7644ad81c50e66 0x10942d0875109ae)) (q (w 0x8243a6840508da 0x2743a98297065e 0x7cc23d880f0eb2 0x1d2a0ecc1d10e96) (w 0x8260f981d108de 0x101c2c9837314fd 0xe3a14bc09d0ea6 0x8621b9c15d02be)))) (q (q (q (w 0x1441b9811d01a6 0xa5c197842506b6 0xc943ad81d90e9a 0x1d2c0f986f90412) (w 0x135c30f41d983a2 0x7140ec42198ea2 0x1d2c2d08219062e 0x21443ac81f303a2)) (q (w 0xd3c04e87530412 0x12f41c385c0813b 0x100c2cc41c588a2 0x7662368a2683a3) (w 0x19da0f9c4a1057d 0x24dc0724209883e 0x8e011856a81cb 0x160028b43159d))) (q (q (w 0x1afa10cc59d05f1 0x4bc10d89a90726 0x20040ad81310266 0x234045816b0e46) (w 0xafe39181c0852f 0x54c04b80d10d7d 0x241425789a885f3 0x21c09e82f8864b)) (q (w 0x26a209cc13902d6 0x26a209ec495093e 0x4e217cc4ab094a 0x4e604587230382) (w 0x13c057c0af0785 0x56c1a2825304b6 0x51c35f8133001e 0x4e4043816b103a)))))) (q (q (q (q (q (w 0xd1604682f90132 0xd141a7c13b02a9 0x264046816b05f2 0x12602480ae868b) (w 0x12402783b10179 0x56c129825b049e 0x51c35f8133001e 0x2340b5834f103a)) (q (w 0x12604c8139010e 0x2be0b5824f0499 0x97a0a3c465114d 0x2f2056c0ad008e) (w 0xd1404c80ad015e 0xecc1df813d064a 0x5ac09c81471352 0x1afa024c049011a))) (q (q (w 0x12604380491062 0x86c09882bf02a5 0x26c04587230092 0x5ac09c81471352) (w 0x5ac0a94049811a 0x3bc35f8097026e 0x1c8c0e080870092 0x11ec13540498116)) (q (w 0xbe43c082bd0f3e 0x1dcc046813d0f1a 0x19435f40498092 0x5ac0a98297025e) (w 0x1c0c04682f9027a 0x342032c0870092 0x53c35f80ad81ce 0x21c0248703012e)))) (q (q (q (w 0x12415f80648093 0x50446c40498116 0x26a410d86bf026a 0x1c8c04d8099012e) (w 0x124043808d0116 0x704024816b02b6 0x1e7a024c7230116 0x38c032c78d037a)) (q (w 0x274073870308ce 0x17bc077877301da 0x2be0a8809b1352 0x86c11b83550739) (w 0x133405382c7017e 0x4d607183e10292 0x246a09bc1bd0139 0x1e3409b879f05c6))) (q (q (w 0x1dcc38180af026a 0x1c8c07780e701da 0x26c097804902d6 0x1e82057c1510132) (w 0x11143cf87d305fe 0x50c0a282cf05c6 0x5ac3918099015e 0x26a2057c12f0092)) (q (w 0x10f405d83910766 0x1c8c0a18145014e 0x11e415e8780826b 0x554024813d05f2) (w 0x1e7a09cc77302d6 0x11c423b878d026e 0x55409a813f0272 0x4de3b9816b0092))))) (q (q (q (q (w 0x12fc3c683e10279 0x29c05a80bb00a2 0x3b438181370292 0x4d406980ef01ce) (w 0x5ac39180af02aa 0x342053c12f0092 0x1e02057c12f027e 0x6f43c6849b005e)) (q (w 0x3bc07387730e06 0x2743cf80af028a 0x54c04c82e105c6 0x1240b5872302ae) (w 0x19204cc0a7025e 0x1dcc38180e308ee 0x3bc073809b1352 0x55c0a9843d013a))) (q (q (w 0x2640a487d50286 0x1240b5812f014e 0x26605288bc80cb 0x2963c483530ef5) (w 0x29e07f80ef0161 0x110a057c29903bd 0x11b426740b5892a 0x3b622284ec8177)) (q (w 0x11142df83b507f9 0x48c03680b081df 0x128c209413580f2 0x4e62348806826f) (w 0x182a09ec9cf1221 0x131c003413f80ea 0x51e1458b5a8283 0x5263858b450ef5)))) (q (q (q (w 0x54637e802f0dfd 0x54e3c5802f0ef9 0x77e4e2802f1509 0x107c20a86a70d31) (w 0x4e62128138849b 0xa82127c5a50139 0xb740f48253844e 0xa60148ab284b7)) (q (w 0x1dfa07dc0fb0e15 0x8643c0425f9276 0x20dc1c5857e8433 0xb443e44297943a) (w 0x1fdc3438556857f 0xa7406a8b12858f 0xc9625386a485f3 0xb221a2c59113ed))) (q (q (w 0x2074058434f82da 0x274c27543559012 0x1b7c06980ee86b7 0x195a077c1931216) (w 0xd1414e437385b6 0x3b6076817e868b 0x2720bfc6ad08f9 0xb4445a40a98152)) (q (w 0x287c3c4438f8512 0x11c4231800a8723 0xe4e170814a8017 0xe7615e8ab306a5) (w 0x2bba19ec33d0d2d 0x85e2a08881042e 0xc521d8c85913ed 0xada18ac00b01c6))))))))) (q (q (q (q (q (q (q (q (w 0x1514459400f801e 0x38c231800e856f 0x4c00740e388e2 0x4e2d787de801f) (w 0x3a1d9c5630199 0x3a1dac46708ee 0xe0c2c543bf87ba 0xe1419943c38df6)) (q (w 0x2872199c5870b16 0x29621c2c5450332 0x12a40f843dd87ce 0x100e257855487cb) (w 0x12d2208c4af0225 0x108c47e44158b42 0x344347433b8676 0x48c0f8806d0266))) (q (q (w 0x3e442680f50642 0x2c8c166406d8852 0x164c14a888e81a3 0x1ce207cc0df0b2a) (w 0x1bb214ac737000e 0x272190c91d07a6 0x12d4434841d8b46 0x2342217c1630b06)) (q (w 0x21cc08e8ad50042 0x196c34880050bf2 0x193c4fb40058a82 0x168439e443385b2) (w 0x1c39b8005087b 0x58c1e683c7085e 0x150421e40058e82 0x10f6080809c885f)))) (q (q (q (w 0xbc39c444185b2 0x3ce079809c8887 0x1a3a080c1010725 0x8dc4508089012e) (w 0x4bc09882eb045a 0x1c440a2814b0ade 0xbfc3594089811a 0x8de319830e8263)) (q (w 0xbae3d5859d0eed 0xa721c9c51905bd 0x27416b86430146 0xbc41588b15037e) (w 0x84442082df0b22 0x75c45c8519117a 0x167c01941bf9322 0xbac0df83af08cf))) (q (q (w 0x167432082bd0b6e 0x1cc41a0447787fe 0xaf42db89968683 0x2b1c062811888f3) (w 0x15bc2cd80d30ee6 0xf8c04081730302 0x10142c886e108e6 0x1c742d387cb0e86)) (q (w 0x121c2ce81d7057a 0x1574200842d16ee 0xffc241825f0a32 0x14642ae8340818b) (w 0xd061138a0a8303 0x8dc200c3871415 0xbe457f8303060a 0x235427e85950212))))) (q (q (q (q (w 0x27406282f10302 0x1224243847916ee 0x157428c8477085a 0x1dd40eb85b705d6) (w 0x167415e810d08ce 0x10b40c98b14818b 0x42628a88c3143a 0x60658a8b1d05f1)) (q (w 0x10b40c0889f0e55 0x6041818a0a8303 0xbbc08489dd0a32 0x1f8a084c77705e2) (w 0x92c1c381810606 0x2774460848915fe 0x60617882ef0a32 0x60416f81bf0571))) (q (q (w 0xa4408681090a32 0x152c34841098eee 0xcd424b85f91182 0x102c1148149074e) (w 0x36c08781150812 0xa843b885970516 0x53411381630536 0x227416b8777021a)) (q (w 0x27dc10f864e822b 0x52616b814d0622 0x4542a583c10c5d 0x237c44e87e31182) (w 0x1ddc01383110eea 0x9d416b82910b9e 0x45605084b30ede 0x1c7408a849b03f1)))) (q (q (q (w 0x100457a4115843a 0x31439b827b14a2 0x1f842c6815109fa 0x14642d387cb16ee) (w 0x454013877511be 0x1dbc25987770522 0x1a431440c58efa 0xbec0e0856f0116)) (q (w 0x60623981730e3a 0x6da0dfc3e11049 0x186c00741b78c52 0xf8c1bd818105d2) (w 0x27417381b7012e 0x6fa0c0c47302e6 0x42406241b788c2 0x9c3ba88df1182))) (q (q (w 0x107c21581510ede 0x13442f5877d022a 0xa4423981730966 0xb7a062c1b70302) (w 0x154c2de84770572 0x1dbc01387750fc2 0x125424d877d001e 0x31423d84a1093e)) (q (w 0x9e25981810522 0x1dd446f81091081 0x31614886fd0066 0x312084c647145d) (w 0x18a411840c5822a 0x1a408480c5013a 0x14d4007808d08f6 0x126c3b7817308e6)))))) (q (q (q (q (q (w 0x12540df84a10efa 0x11cc0138b4d004e 0xb9404e402782e6 0x4260d6809c818b) (w 0x27208ac1a30139 0xa9404e41818f72 0x6b63ea809c8347 0x27207ec0fd0139)) (q (w 0x3dc04e40e981d2 0x6de2cf809c81ef 0x2720d3c1a70139 0xacc04e41bf8562) (w 0x8a614882b8843f 0x21ea118c2e70139 0xb8404e42a58522 0xace3eb809c8563))) (q (q (w 0x27215cc92b0139 0xa4410a42e1932e 0xb96476809c842b 0x1aba173cbb10139) (w 0x188404e42e98522 0xcd632c809c85f7 0x27204fc09f0139 0x172c04e40c38186)) (q (w 0xce14880328783 0x272164c2910591 0xa4401a44018c1e 0x1016314809c806b) (w 0xd3a07dc0fb0139 0x40404e434f8522 0x2261488088813b 0x40618d883f158d)))) (q (q (q (w 0x6c1fc8597111d 0x1574406401d803a 0xeb43ef429189ae 0xc6e2d485db0f7a) (w 0x89607082250541 0xeb62328475001d 0x15045928b4901a1 0x24b453b40d18b52)) (q (w 0x2c942c38b490576 0x2e7c3f987f903d2 0x20b44ff44618b52 0xf5c1df44658e06) (w 0x8cc4ba8810877f 0x27a119c5411722 0x2da233c2b1117e 0x107c4e6447780ea))) (q (q (w 0x125e241821088f3 0x2c21b9c2d306e5 0x23040f544a3825e 0x84441c89911082) (w 0x1dbc0f5c513070a 0xe04266889508f6 0x1d5c3bb800f077e 0x13c446f81710856)) (q (w 0x1b8413f87e2870b 0x10ac266817b078a 0x129627888df02e2 0x150c2f383830b09) (w 0x1ddc4f2876f03d6 0x144c27888df0856 0xe1424a84a483d7 0x23843bd81eb08d6))))) (q (q (q (q (w 0xb40e3852e83d7 0x11ac1eb87db065e 0x13c446f842b094a 0x1dcc0f5847b0a26) (w 0x111455d84cc838f 0x71c3bd8541059a 0x1dcc28981eb08f6 0x13c446f81710856)) (q (w 0x17e45828690838f 0x1e22087c0db021e 0x7ae3bd879508de 0x2a2197c2bd06a5) (w 0xe5c5844353883a 0x3c40738370870b 0xe5e4ce881081e3 0x1e221ebc05703cd))) (q (q (w 0xc9e16782d9064e 0x21f416c83f3152d 0x99c12343f3889e 0x96e069825a848f) (w 0x134a0b0c1610e15 0x120c470446b838a 0x1ab41a58870894b 0xcc445b8406895f)) (q (w 0x3a198c4810abe 0x15743fa44bb87b2 0x2df414f44bf8906 0x8a415541db83b6) (w 0x2c4047809d09a7 0x56c12a804b03c6 0x1c4441882ff055e 0x4340b6846d0942)))) (q (q (q (w 0x1bdc07a867089b3 0x20c4482816d09b2 0x124a26cc4a108da 0x3342304493865e) (w 0x1fcc4608489098e 0xbc427884930e82 0x124c520855d05de 0xf6c24f81d88913)) (q (w 0x173c0b6818283b3 0x57c434824e8307 0x1332263c4930dee 0x189c2638177077e) (w 0x11b40c18747093a 0x1ce42ce81d90db6 0x93a0c1c37708de 0x209c18b873d1402))) (q (q (w 0x7a20ecc65307fa 0x13643a38377885e 0x60c20a81d90882 0x109423787390926) (w 0x26442248b888307 0x17ec3a084910e1e 0x60c39d8483038a 0x130a0ecc4930b52)) (q (w 0x120c0b18489000a 0x76420681070926 0x160c1873b0906 0x43417f84d3049d) (w 0x2282002c0050e8e 0x104433982ed14e2 0x100c1ec809b02d2 0x124c16c86f7001e))))))) (q (q (q (q (q (q (w 0x1c401a41d98db6 0x23743474035811a 0x8b40978089006a 0x52c0a282c9042a) (w 0x1b6c0ec8475011a 0x1bdc0b480f5049e 0x60c2f88905000a 0x59443440358b3a)) (q (w 0x1cec249803504fe 0x1cf201ac24f0306 0x1d044e383ab10a6 0x11140e280050dee) (w 0x16a416c87d30892 0x60c39d85fb049e 0xe7c03640718926 0xb643e9844500e2))) (q (q (w 0x5a401a8747114a 0x60c39d849307fe 0x1437b80f5049e 0x145158738800b) (w 0x1411487e8800b 0x26841cb40058e8e 0xc4422884490446 0x1f4c4fb816303ee)) (q (w 0x1201ac5a905b2 0x1612782d906ee 0x16002859d0e89 0x1464108843f0bbd) (w 0x89c2c3406d8aba 0x1c616b82750536 0x3aa022c0451629 0x1c440b286db095a)))) (q (q (q (w 0x1cdc27881410e72 0x2260368747000a 0x1c44075813707c9 0x1d1436d85530846) (w 0x1304261844f07a6 0x1ce403687470112 0x1439b84f10282 0x3ae2cd87448113)) (q (w 0x22437b8163137a 0x23ba044c0050e6e 0x22439d8137883e 0x1cec221806d0e8e) (w 0x22600287370112 0x52a0a0c2f11725 0x1cda0c1c08701fa 0x2cda0e2c00504d6))) (q (q (w 0x7141f983dd0f26 0xcbc1f3802f0e76 0x76600287370e72 0xefc1ac83230499) (w 0x149c3888649083e 0x7140754215867e 0x1cec3f884230dee 0x1cfc29381d9042a)) (q (w 0xa9420e40898112 0x1bdc2cd8745089e 0x71623d841281d7 0x766496823d0361) (w 0x1cea044c1c50111 0x22420f842301d6 0x1072044c0050e6e 0xbc288873b07e6))))) (q (q (q (q (w 0x22439c832f052a 0x7c2044c0050e6e 0x3ae23884630f8e 0x48c008834d1129) (w 0x3ac0bb84231422 0x25643a240118ff6 0x1374242806c81d7 0xffc3a0855d1242)) (q (w 0x1b0c39f873d09ae 0x4439d80891162 0x4417b87468023 0x2594297802c8023) (w 0x1c4423884630d32 0x126420f8089000a 0xb624c841f149a 0x1cfc3a2851313b1))) (q (q (w 0xefc31386490626 0x107c01683c507c6 0x92a016c0890e7a 0x162434d82490576) (w 0x130c5c383110b16 0x217c42741c582c6 0x111c3a281c50c4e 0x1cf425a84c5089e)) (q (w 0xb439d81630112 0x4437b80050e6e 0x30458841f1878a 0x984313827f0fda) (w 0xe42238321038a 0x1edc1dd811d027a 0x1cf43a080df01f2 0x58c00287370112)))) (q (q (q (w 0x22425a81b70183 0x1bdc016873b03e2 0x196c247413d8022 0x243c2a08195137a) (w 0x4f43a2419582c6 0x173c016873b032a 0x1cdc044873d0e82 0x4437b83ff000a)) (q (w 0x3041ad87dc805b 0x1439b890f0e82 0x1d1c04484b5036e 0x3ac00886f7005a) (w 0x22439e80050e6e 0x1bdc0b1802d0e8e 0xb343a240c18022 0x22439e844508e6))) (q (q (w 0x4f624d873a81d7 0x1a342b184b508c1 0x1cf42a087410f4a 0x22425a41958112) (w 0x189c0af8194838b 0x114c09e88cb0db6 0x1cdc166886b1722 0x107c00886f7000a)) (q (w 0x1cf42a080c10e76 0xb43a385a90112 0xb43a380eb0e8a 0x8da075c0c10e76) (w 0x1b6c31383c502be 0x5b423d88cb099a 0x6561df8894827b 0x4f4036873f0c92)))))) (q (q (q (q (q (w 0x714075847302da 0x1d1c060873b083e 0x4600886f7005a 0x19ac1028b250465) (w 0xb62a085a910d6 0xa52036c0e10201 0x140448011096a 0x4624f86ba800b)) (q (w 0x261a013c0270dc1 0x17fc16340898c06 0x107441640c19052 0x2ddc1788afe81c3) (w 0x157452088e1173e 0x1bf2075c5a910d6 0x3840038101849e 0x4f60e782f481c3))) (q (q (w 0x20b442d835d0919 0x1c0c0168100838b 0x173c0e28111083a 0x1bd2080c2ed0e0e) (w 0xbfc38641118b56 0xaf43c541018202 0xaf437141c58efa 0x2b2406041cf8dc2)) (q (w 0x42c001806283e3 0x88e28f8780842b 0x120ffc1ff0009 0x7ec002406b80d6) (w 0x8ce0c983b083f7 0xc44177826d0cad 0x8f63fb8b7b061a 0x4a125c2f104b1)))) (q (q (q (w 0x79a009cb87070e 0x70e0c988630386 0x56c107809703a9 0x75617f84ad03f2) (w 0x11d404e825716ad 0x1c37e859d013b 0x2a6404681d50dfe 0x47c15783250822)) (q (w 0x1fa40df86f305fe 0x12cc0b282b30dae 0x2724157420f82ba 0x57425082ff05ce) (w 0x83e159820f0e02 0x93650681bf0fd1 0x234003809d0ee1 0x2c643bf825f0db2))) (q (q (w 0xc9420882e703aa 0x1c8437282ff14d2 0x58c0af815d049a 0x994005409d841e) (w 0x4bc058808f0296 0x55c0f182b1080a 0x18b453484a10312 0x2740ae82ff175a)) (q (w 0x1c29886fe83ab 0x2a6458d84750dfa 0x59436b841108ce 0xc9438082fb09f2) (w 0xe5409f420f82ba 0x1b4c07e81830212 0x10440458b19035a 0x83c0af81630dca))))) (q (q (q (q (w 0xc940c4809f0562 0xbfc5d6862d14d2 0xcd420e815d03aa 0x1b8204ec2b3013a) (w 0x29d204fc6e3005e 0x30a07ec21f01e6 0x3dc090802b05ca 0x43408f821f02ba)) (q (w 0x239441786d28057 0x57410f80f30242 0x2a8a061c02b01fa 0x20bc00a40fd843e) (w 0x3cc09080fd11ca 0x87c0ae80c302ca 0x38437f40158056 0x1b04472862a8057))) (q (q (w 0x604062808b035a 0x1872061c71d0c3a 0x18aa070c71f0302 0x22c15c86cd008e) (w 0x38415582ad0382 0xf8c061802f0e3e 0xac0af815d013e 0x2ae2023c24f002a)) (q (w 0xaac0e08181009a 0x11c24d82b9108a 0x1b5c0b186e4808f 0x57c0b28700809b) (w 0x3860db80fa8187 0x15643c740fd8202 0x1b4c47388130d86 0x107407e81630f2e)))) (q (q (q (w 0x6d417681c10302 0xae442282ad0556 0x11e00a8047013a 0x105a07ec4f5000d) (w 0x23c0a584710992 0xbec36882b103c6 0x126c0ad804b04aa 0x1002047c2af0572)) (q (w 0xe641ca823b0156 0x1b4454c814b0212 0x4cc062808b05f6 0x55c0fc804b0136) (w 0x12e15782b902b6 0x1bf43cd83050f79 0x12c23d824f0b52 0x23c0618701009a))) (q (q (w 0x1c3408f815d0202 0x38404e80150056 0xae0458068802b 0x2dc034807506e9) (w 0x440aa812f0276 0x461f1849f0136 0x4bc0a7847706e1 0x2341bd8405028a)) (q (w 0x44071800f09a2 0x240ae83e30366 0x4604e81b70bda 0x27c007843d0271) (w 0x27a025c49b092a 0x12c267841f084a 0x1074373404b81c6 0x17b40ae804a809b)))))))) (q (q (q (q (q (q (q (w 0x57c008809d036e 0x2e6c433404b802a 0x134432f8445060a 0x132034c15d078a) (w 0x127c03482a30a82 0x1bc437785250096 0x2740db85ed0022 0x57c02381bf000a)) (q (w 0x6dc3ca4011802a 0x10743c685410097 0x13600a81630022 0x25dc18280d10f79) (w 0x1e340258961005a 0x9ec026858b083a 0x1e440df80050e12 0x11c008809d0f2e))) (q (q (w 0xbaa008c01502c6 0x144c41c4015865e 0x11e0b5837a805b 0xc52025c4250741) (w 0x12a44b2404d928a 0x1d628d824680d3 0x762047c16b06a9 0x15941d9409d8482)) (q (w 0x2ae16c8344813f 0x7da048c4a70121 0x147c55840c38b52 0xa6014832e818b) (w 0x72068c5430785 0x144c148401d81ba 0x38626b86b681bb 0x12071c0ef01d9)))) (q (q (q (w 0x45400240ed8506 0x426294800481df 0x1208ac52d0009 0xa04002411f8a56) (w 0x1f603e80048267 0x12040c0810009 0x1dc00240838106 0x1ce039800480ef)) (q (w 0x12033c0670009 0x69c002406f80de 0x4fe15a80048277 0x120a2c1bf0009) (w 0x72c002414b839a 0x5560d58004829f 0x1203dc07b0009 0x7f4002415b8392))) (q (q (w 0x6260eb8228800b 0x19ea0d3c14f0a15 0x6ae14d817d0b2e 0x1b9a0d6c34b0181) (w 0x6c14f406580ca 0x16ca00dc0db0232 0xe2418f41b38b2e 0x168405241bf87f2)) (q (w 0x2c20e4c6eb06be 0x7243b541cb9062 0x266c01d8b448393 0x7564c28578839b) (w 0x18dc2fb828b06c5 0x35c1a485fe83af 0x554194801883b3 0x55624d876e8033))))) (q (q (q (q (w 0x78e3c481e90f15 0xeba0fbc7eb0e15 0x67a0fec3ff0066 0x11a454c40218042) (w 0x1504071419f88be 0x148c4d6808881c7 0xf402181188113 0x10e3368a24807b)) (q (w 0x83e3c684f513fd 0x4d2071c52301c5 0x38c3c64229905e 0xd0c0a5850c8477) (w 0x3dc09d81a28297 0x4ee49d879481ef 0x8740c6826d0b8d 0x1e543c880ea8483))) (q (q (w 0x91e28c83ff04be 0x9360a7813f0559 0x1dc2123c2470f1e 0x1e342918007049e) (w 0x1dc212ac247083a 0x9ae2da82578b42 0x1c0d54281848e 0x27dc1c685230326)) (q (w 0xa0e2d482d90b8a 0x95414182810f19 0xffc12f8795048e 0x1dc420e80fc848f) (w 0x4fc3f440fd849e 0x95e003825684ab 0x90c432826b0f19 0xb6412a82630616)))) (q (q (q (w 0xffc12f879501fa 0x218a07ec2470f2e 0x9161338537048a 0x1982047c3ad011d) (w 0xe9c204426385aa 0x168411d42678816 0x8ee2da87710fc2 0x9ae12387e70f2d)) (q (w 0xa06123810d0971 0xffc12f823b0f29 0x9bc10689488477 0x142a141c4330a92) (w 0x95a148c14f0212 0x1e4421982830b02 0x97c3ca80fd048e 0x4540ff424787fe))) (q (q (w 0x1b9403e8261027e 0x8ec123818b04fe 0x4fc155407d8f1a 0x8ec03e894905da) (w 0x10741ff825f0f2a 0x53c135407d8f1a 0x16ac408802d0f1e 0x27dc13b813f0712)) (q (w 0xa0450f8a010c32 0x147c33580fd0f22 0x97c3ca807d0a82 0x120c45c407d87fe) (w 0xb1424f800e81fb 0x2ee21280ba83ff 0x2c211dc4ad1465 0xab2035c06b00ee)))))) (q (q (q (q (q (w 0x1dfa03bc14502b6 0x12b44b4407d80fa 0x95e0a287e8848f 0x1eaa0f7c22103dd) (w 0x4fc093426b8126 0x6be0d787a684ef 0xa060bb84a11465 0x9da141c1b70149)) (q (w 0xa56211808302d2 0x75a14dc27f068d 0x18c106860906fe 0x474273801d0072) (w 0x1b5c06f82bf0f6e 0x8ec0ae816b0536 0x173c17685e90ab6 0x75e25683ff040e))) (q (q (w 0xa8e36b816b0475 0x183400e803900c5 0x37c3db863b023a 0x81c52e82a302c6) (w 0x5ac37442a387fe 0x17a42ad829b0476 0x12b415182ed03ae 0xa8e2f8824683af)) (q (w 0x20120ebc29503ad 0x1b943a1820d06fe 0x8ec0ae84e702d6 0xba415f82470be2) (w 0x173c0eb878f0e02 0x75e14a83ff040e 0x113401285e306c5 0x1baa012c3f707f2)))) (q (q (q (w 0x216c2de81bd0b36 0x75e14a81d70b72 0x114c11384e50cd1 0x2ac11282a11226) (w 0x89e06f82d910f2 0x28ca0ebc13703ad 0xa6a152c5cf13ae 0x5ac44c86e10ab6)) (q (w 0xa9415ac5cf13ae 0x75c3b887750a32 0x139c2e14137826e 0x37c15f83bd0e36) (w 0x173c12a86ff02c6 0x7520ebc0070f0a 0xd24012844709ae 0x248c145869507d6))) (q (q (w 0x474487801d0072 0x1bfc0b180df0f6e 0x75c16b82d104aa 0x1c3bf87830f0a) (w 0xebc1f987a683ab 0x14442de85190f1e 0x9da0eac13703aa 0x75e21581770106)) (q (w 0x1bfc11387870149 0x4dc0ea802f03ae 0x138c208800e83ab 0x56c323422782de) (w 0xbfc0b48121054e 0x131212ac083027e 0xf4c1d484c3148e 0x75412a427782ca))))) (q (q (q (q (w 0x46c0e8837c84ab 0x190c0e8c2890586 0x354051820d1622 0x1c6c160871904ea) (w 0xeec070837f077a 0x472152c16309ae 0x17fc13b806301aa 0xa943438b7b0c1a)) (q (w 0x26141dd80e106fe 0x173c149816309ae 0x9de3b787770eea 0xb6417c857d0859) (w 0x524106866b0512 0x2a0c0b18869047e 0x524106866b0a82 0x2a0c0b18869047e))) (q (q (w 0x95437e82770ef6 0x1dd43bb85cf0ee2 0x95609b81d50ede 0x224c10642778502) (w 0x77a140c263053a 0x2fc05e808d0136 0x15cc0ac409b82e6 0x3b4099821b1132)) (q (w 0x2040b980910136 0x2416086e107c6 0x1dec17f84a105b2 0x75413b86fd0f0e) (w 0x62048c255026e 0x14640484019822a 0x2a42048c1d50eea 0x26e26b80e1066e)))) (q (q (q (w 0x2b7a048c09104ad 0x118c10440bd8632 0x204465817906c2 0x4de20f800907c6) (w 0x1dfa0acc3df0975 0x920b9c78f0a9e 0x47c0d34179886a 0x53c53441a7867e)) (q (w 0x2c2104c09103ab 0x2fa037c06f00f6 0x22e0b5808b01da 0x82076c5b70545) (w 0x19ac13782630a82 0x524134863f0cae 0xb640b1871b08fa 0x9560b4823a8043))) (q (q (w 0x834199837f1261 0xb5c1688447078e 0x249418784c10986 0x9ec15e82070b6e) (w 0x6243f442578a4a 0x956104825504c7 0x2e405b82510add 0x11c1ef808d01e2)) (q (w 0x95c0b286e300fe 0x11ec00783b50702 0x5a427189bf04ca 0x1e0c17f80090b9e) (w 0x26fa05cc2bd0412 0x1b8c12b816b08f6 0x37c0b18431121e 0x1dfc17f80b90c82))))))) (w 0x173c15e82550f06 0xb98412 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8560118009300832550952),(3,6980034645),(4,163),(5,123709890871429),(6,123709823836305),(7,14631420108),(8,426017),(9,172883881487317051322462194099994940014617),(10,8322375767),(12,9298190418837270208552),(13,238718269719232517),(14,382835107062423557),(16,37782843009597784302354457),(17,32039855012066195602448405),(18,2028481146425487577725284613660692),(19,1139534415010627600),(20,572010484829167641),(21,936843840987472007),(22,56631627538511),(23,15100207189),(24,53330475032593),(25,1139537709519003701),(26,4686036002956273688601),(30,39034340671495),(33,118761551675525),(34,32039153918680209994088487),(35,13758505095),(36,125354057506916),(37,1153045213960839328),(38,1013431426019287174),(48,5172638428141446196029594300121212),(50,125354191388688),(51,79723788034088),(52,1148544913069760719),(53,84122438541352),(54,55531041890309),(55,9799016488),(56,495453137172578349),(57,79723788017704),(58,56630217924649),(59,9060122664),(60,118757994471557),(61,9195003944),(62,123159664861280),(64,9731907624),(65,10268778536),(66,663550369790256805917331881988),(68,2048731366867555096260305450319878),(69,936843839980765224),(71,959379982945230982),(72,140203169316904),(73,8389484597),(74,5476443726140886613743508215889926),(76,572014334193680454),(77,54172004114181457149778607419490041881),(78,572014334193311791),(79,4686036005705858367546),(81,1769943792292634630),(82,138552828133500),(83,14295408774),(84,8412152194057900466201),(85,68726724927508),(86,10336018579),(87,18438074320190232779202568),(88,9798992004),(89,11140464672),(90,1843419),(92,77078356088884980745936949),(93,1153045214564884640),(94,468429893161099341),(96,314468808468245914489305841670),(97,69827377463343),(98,68726255484964),(102,4612176960270029504558),(103,69825095983126),(104,3837377673228705988649),(107,1824004580007124998),(110,12027849149842931236942),(112,463926289104052231),(113,7969952775289411379241),(114,257516917532217056534332588038),(116,84122639949876),(117,4686036002956743860311),(118,140202766688381),(119,95118829191208),(120,923326994321678470),(121,10268876852),(123,6936804518167793008680),(124,454917993894682649),(125,138546787024920),(126,4685936918815997894663),(128,105013562023960),(129,68723033874473),(132,128108608659496),(135,144295842370696156139767130471917680738310),(136,309522188201440358895484256325),(137,999912929481719953),(138,15638241320),(143,15638257704),(148,3837161480653973397512),(149,1819524076835520565),(150,59380607868976),(152,17181958363),(153,97318524297256),(154,972865490711117970),(155,8560302682177610588200),(156,123709353992340),(157,123153624596567),(158,1433735),(159,12416393256),(160,8523595823),(162,12415565864),(163,549493036447866899),(164,68723033874464),(165,1071984270166253608),(166,7315234848),(167,15503515688),(168,1013427578130858008),(169,1144038014773264510),(170,1013432525932642388),(172,14631444625),(173,11208286248),(176,9297843639466133823521),(185,1035951073959608405),(188,2129893194443745929845020870090772),(189,1013431976714248337),(190,257522056647699677509469937670),(191,309517049934625042407281074196),(192,101166680678452),(193,8117414157132810461236),(194,218259904036963),(195,9408879931166014554279),(196,101715026550825),(202,1013430877068910752),(206,10773132750418941878276),(207,8302030245798761136152),(208,10773348927599370608644),(209,846777896022474804),(210,14352138904777051815980),(211,15503908904),(212,38388006936213947444461621),(213,2109620688964945342835172097466404),(214,314468809722678559645355941906),(215,126458937704550),(216,554003234286264358),(217,30226281675577079130800132),(219,2072628),(221,722987208043732520057752944644),(222,563003285439946777),(223,97926681156481205154250756),(224,12819202210),(225,727940178934704265738620092457),(226,1144053407936053374),(227,564568667813595336066816704565),(228,138549606187113),(229,14295285892),(230,31133566480214698580189191),(231,1139528367697166352),(232,220006419373414673425703419377873700335972738389835782),(234,17114652712),(235,15100747816),(236,14942277077601376845828),(237,2150190449655060461316387402489860),(239,8302016735550037934284),(241,9372081014205542219836),(244,69827377856572),(245,1134975282261442644),(246,162179173105668),(247,57179973853229),(248,21103644626026186526166588562144960530),(249,140202833780944),(250,14899929241),(251,83571205898264),(252,122057334734993),(253,8560118003803140194344),(254,1139494275454263349),(255,77379554494590914934702240),(257,3689614556259667820550),(258,69826236973103),(259,876630),(260,17114497064),(261,55528894341140),(262,4649056922773817245740),(263,8412724172654006272060),(264,572014334193680422),(265,17114652887),(266,688374454119786135678038908934),(267,65289853238766847010840636),(268,139103523487844),(269,102266259734690),(271,12416393268),(273,125358687723606),(274,46733271146501),(275,1148530067917447313),(276,118757994471572),(279,22541666254865),(280,16980090932),(281,4612172464368526991401),(282,7674633752568625463432),(283,4685941421315644063776),(284,7858997551683439206424),(285,140203169341600),(286,15090008667724762652704),(288,6789131459442910797865),(290,4612154448317528793129),(291,17181958359),(293,8523825199),(294,15503401000),(295,1744948),(297,490925348289355796),(300,69827176153135),(301,671106171855609901),(302,139654017433743),(303,139103255052384),(305,140197933522985),(307,47834259382294),(309,16912310325),(311,68723436593188),(313,32988368936977),(318,468396903651024913),(320,20937876497287605657161592192580812820),(321,117661972267060),(322,68726389776452),(323,382843355748802585),(326,563000534983155748),(327,12819243173),(328,127008962560040),(330,14429659176),(331,97926828775478587331739657),(333,60480119644177),(337,140204645810391),(344,103915527094324),(345,17114013748),(346,77076954055235943663411284),(347,468429890006655012),(348,1204276),(351,46733204037657),(352,4026736657),(355,14905541226987667136544),(356,76170443977821176980406325),(358,69827377799260),(367,828732157404700766),(368,8322187316),(369,139100905914530),(370,11745304628),(377,131406069620934),(382,3984965145965395329103),(384,572024230133956655),(397,314474552821491685660534865982),(403,77379960331966627763953717),(405,1567320846489067604),(406,1062977070777933988),(407,8322211925),(408,468430992605634639),(413,14430101657),(414,140203236384913),(416,572013780746477605),(418,563009331076177940),(420,50583239294995),(421,391835709717291015),(423,76170628661441293259472949),(424,140194510970921),(425,436896446344929305),(429,38387305919409498479829024),(433,88255274419400942389723140),(437,53330340814865),(438,262473513614020486333089488900),(439,1837526928123871308),(441,1842040974185308206),(444,572025879132758064),(447,468430992873742368),(450,1144041314314805454),(455,55529297059881),(456,9298122839000980299817),(457,101163593424990),(461,139103656788052),(462,53332153114644),(466,15101239429),(468,59380608016401),(469,68727664844845),(470,14832804046),(471,139103657705574),(474,16980353230),(475,495453137709432877),(476,29140346839060),(478,53330475188249),(479,15101280465),(480,12751937588),(484,436900846203306001),(487,468430992672546863),(491,3837138962656105013255),(500,175654130839355399),(505,8560320643241886785589),(506,2515291169097210935354792943665196),(519,414377898989232148),(520,1148531717184946321),(524,8560320682276428357652),(526,1876020),(539,52232909922324),(540,101165808427141),(543,516135),(555,15571148935),(557,12839492372788973043793),(558,262472306053440099686055247892),(560,4686036005156035575912),(562,8412399913478956482584),(565,314474553411792001818159595581),(567,15101255893),(572,8560329705424642769032),(574,15053106172381041975328),(587,4685941425714831745062),(593,10402971780),(594,572025879065796695),(599,15089828494601804316697),(600,140202833797273),(607,572013784035155990),(613,4575260957424149569584),(618,122060489080985),(623,6510329873),(624,68723637919785),(625,140202430939289),(627,29140078297108),(629,1819524075560017952),(630,4612140932571314167849),(631,572016533216559145),(633,4685945929314459148375),(635,572025878663045173),(647,15101255878),(651,486445391383175204),(665,37480722248663321169739820),(679,6912925781),(680,13429788191944442740780),(681,139103590523025),(684,572014334193418278),(693,32039855012066195602448388),(695,9335043388883439091857),(696,1071984270166843558),(698,1013431976446238880),(701,69825901387870),(703,1459212463857246217),(730,5839167529),(733,6778708053),(734,15436906601),(744,38387896242240906133602348),(761,213856219611140),(762,572010484829167686),(764,218254266122244),(766,1751958533056086060),(767,222652312633348),(768,3318039),(770,468429892288651341),(771,10884011393588319059984),(773,7231862348606625349765),(774,3318025),(776,307041169819174328701557522452),(777,3318029),(778,3318031),(779,53332622827552),(780,68726725247029),(792,3318049),(796,3252517),(799,3350821),(802,3252519),(803,84122639843412),(804,127008694296791),(805,1787975236655292420),(806,1769972931565568044),(808,1783483730447679532),(810,1819512527466643500),(811,1842030525603495980),(813,68726725288027),(816,32989308690452),(817,37480611392548597437677612),(818,876585),(821,8389492795),(823,55528894382125),(828,3252549),(830,3318085),(832,172881056756119169842808993604425834897447),(834,3252551),(835,1819512527668027438),(836,3318087),(838,1824016129241759820),(841,224307217989731),(842,29139474259987),(845,57180980633648),(847,3318097),(849,382845004546236437),(851,123709756735703),(852,3318109),(858,3318111),(885,138553901154409),(909,53330340872217),(915,572010484829118496),(916,2576175538225186111841110199746604),(917,262461424171356899304313880582),(918,56631627399206),(920,69825901404205),(922,1459226208289464324),(929,4160954385),(932,553977392339886100),(939,1013430876934627488),(946,4161011729),(948,139653278580841),(950,125358553505876),(963,17114833121),(973,563017030140862524),(974,8560329672983143260247),(977,144128933514870791),(978,14905541226987331616800),(982,88859885123836129285840932),(983,4649079464411789738028),(986,846779545021481100),(987,382835107532316694),(989,15503335559),(990,69827377741886),(991,51682885672982),(992,486444288650321940),(993,69825297276990),(995,15101255887),(996,382838957635182617),(998,117108189724696),(1001,69827377725500),(1004,1013428675763445896),(1008,119307280056404),(1009,60480052396080),(1010,119307280056406),(1016,15503917271),(1019,69822142816288),(1021,15101255815),(1022,140202833797255),(1023,4161085472),(1029,12348424224),(1030,98531513050719486512644174),(1032,32039854985043497118449708),(1034,6494042131851214160008),(1035,1507391),(1041,84122639433780),(1043,1031448024491663508),(1044,238713322386694149),(1045,14497276039),(1046,125354526973976),(1047,1212563),(1048,1745043),(1050,9297843613625530097688),(1051,468430992873914404),(1056,69825901346878),(1059,468429891147505705),(1061,972865490711117969),(1066,69825901322327),(1067,32040223973969267557703684),(1069,126454038601752),(1071,16980336855),(1072,463926291520200745),(1073,3837377660034230853670),(1075,69827377856604),(1076,68723033899040),(1078,53332622442513),(1081,486445941138726917),(1082,307041169856085833996399394848),(1086,68725651185684),(1090,140203706007647),(1093,55528894308390),(1095,382835108740366361),(1096,69825297104947),(1100,17114710238),(1101,1026937823028871192),(1108,68727664451629),(1109,144128933447737351),(1110,32988100501521),(1112,15503909017),(1118,69827176489054),(1122,51682885181459),(1124,97318457409577),(1125,1013431976714764433),(1127,68727664844860),(1128,563007134804508708),(1132,12752224443),(1135,1035944471051493460),(1137,1148541614534877382),(1144,12348547111),(1145,563005482785480745),(1148,1153045214095073440),(1151,9335034403677772824780),(1152,1134986279256465449),(1154,17114554581),(1155,314474552821487180410968842286),(1159,53332018831392),(1161,382843355748802580),(1164,752158315597078564),(1166,1837526928593731665),(1167,123315119569141137683497041),(1168,495453140394188877),(1169,387322213545590788),(1170,4026867744),(1172,14430027871),(1175,69825296998447),(1176,37480722248671019093557292),(1177,139103254085716),(1178,572010485097603104),(1180,4501460462632102674469),(1185,3837377674879047172133),(1188,68723637919792),(1192,68726859538473),(1193,14899929301),(1196,572025878931578965),(1200,69827377799228),(1201,3984965149810598518789),(1205,58830852235300),(1208,68726724976693),(1212,468430992672219143),(1214,382828510462550021),(1218,3837386691975785865248),(1222,468429892825489444),(1224,8523595835),(1226,5922721126019523290836145675747332),(1232,69827377455136),(1233,4501496501875354517541),(1235,468400752277233669),(1237,1148556458478780606),(1239,15503909077),(1240,752158315597078536),(1246,563003286044188704),(1247,1148544363716395168),(1253,127008492937429),(1257,14942434715138039472204),(1259,1004420928631717972),(1261,436895898266763281),(1262,1819524075560099884),(1264,3984965149814424215629),(1266,14497276111),(1275,68727664902197),(1280,563007134804508725),(1282,486445940870610961),(1283,53332488167441),(1295,68726255165481),(1300,140203303690447),(1303,123705326993553),(1305,140203169398944),(1309,53332622385169),(1315,1837528577726980174),(1317,1071984270166909094),(1319,1013431976446263501),(1320,60480119504937),(1321,34087612129297),(1326,6510067729),(1327,14698610903),(1330,1013428675763445908),(1331,4161241129),(1341,32040297616812779986280454),(1345,563003283896442905),(1352,88859885128367218314510342),(1361,828750302635262097),(1366,122604070322279),(1367,572025879535558743),(1371,15101313239),(1377,15053020599040051159118),(1380,3837386660635610390535),(1381,1148557009174143198),(1383,47833453633555),(1410,53332622811168),(1411,117662039179350),(1412,130857387729111),(1415,885524789128048197636),(1416,1475820599486753849348),(1423,454892702778335252),(1426,572024230133956687),(1427,32644834507263269157642261),(1434,3726656680787848798228),(1437,572025878663061566),(1452,490945691066671136),(1456,3837377684775725506565),(1457,29140078370836),(1462,123707407409288),(1467,8523726907),(1473,37782842978067640652111918),(1475,53330475089945),(1487,563017031013433421),(1493,1843415),(1494,15503704199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x13843c183cf0419 0x16342d685250b6a 0xa342e2818d0a72 0xa8c052844f05b2) (w 0x95605c82090b9e 0x17c412a824702e5 0x3641a440b98172 0x2e40b6823a82e7)) (q (w 0x299c29f8326848f 0x17942ad82ed0b0e 0x9562f5827b1596 0x824492815d1465) (w 0x1e1c05282d90942 0xaba05cc2470172 0x3c42b74187830e 0x61a123c3b5044e))) (q (q (w 0x84c05c418785fe 0x166c1a887808427 0x95e10982090b6a 0x287c3c0852707e5) (w 0x29410485b50efe 0x95e10980b904ae 0x952132c59b0f01 0x8242da85250942)) (q (w 0xa26281889884ef 0x149c2ba8a2903bd 0xe443c084d50856 0x5c425080b904ee) (w 0x8242da82ff04ae 0xa2415441df8426 0x244c17683170832 0xe4416c89490f02)))) (q (q (q (w 0x37c2508255014a 0x9ec0ef86ff0312 0x82429285b504ae 0x202a05cc2130172) (w 0x82413d821f0022 0x2e40db41df8172 0x95609683d48427 0x1e5405c83ff06a5)) (q (w 0x8240ef82130e16 0x1a400740ed81da 0x126420f85750c92 0x2492034c23b01da) (w 0x5b403441df8022 0x76431e406981da 0x7842df80570342 0x90c4a8858703ca))) (q (q (w 0x9ec16d820d0492 0x1bfc4be82830576 0x249418782ed0782 0x9ec3c285250b9e) (w 0x2e410485b50022 0xad44df406980d2 0x14942e782ed13ae 0x8ea05cc0690412)) (q (w 0x9ec05c830f02ba 0x275c0c340b98412 0x1a43b885cf0172 0x2e425882628173) (w 0x13446540ed8412 0x1ff43e386e111c6 0x6d40f2805f083e 0xc3c1768499055e))))) (q (q (q (q (w 0x1bf413d80ed0022 0x82405c85250962 0x108c09a404d80d2 0x2e60b480f30572) (w 0xc40a682d10f5d 0x5941d4829b06d6 0x8d412340ed8a4a 0x89c023808d07be)) (q (w 0x1b840b7841100fe 0x1ddc00485cf01da 0x1dec17f87710412 0x182c251413580d2) (w 0x2324116822b0286 0x191c05f80b704a2 0x11c191807f07be 0x1b84208800f011a))) (q (q (w 0x3b43b9816909c6 0x1dc43bb85cf143e 0x4d403482ff0412 0x161c1e6855080ff) (w 0x7f4124837f00ea 0xb443bd86c5041a 0x1c6c43484af05ae 0x1ddc13d8b8702c6)) (q (w 0x173c03f86fd0a4a 0x1a43b782090ee2 0x1fe1598075809a 0x2de034807505c1) (w 0x92412189511329 0xb6c31f8373134e 0x58c38d847d02fe 0x2dc292827b170e)))) (q (q (q (w 0x1dc403a807f0dfa 0x8243bb804d0ede 0x1dec3c3804d80d2 0x115c058407580d2) (w 0x28cc21580790a4e 0x1bf42508157025e 0x287c3b9886902ba 0x1a402684e105da)) (q (w 0xaaa026c20900ea 0x1384176810d0312 0x9ec026820900ea 0x10743b9404d8412) (w 0xb4c106824912a2 0x44492830f05b6 0x1d43bb85cf04f6 0x13602680690412))) (q (q (w 0x1a600089a70e55 0x1d608182db03bd 0xfe458f844d063d 0x2de18f83f880ff) (w 0x2c205fc1930355 0x2aa033c06700e6 0xc5c1fe807381a6 0x1c0c16c854108ca)) (q (w 0x4be1cf800e81db 0x4d625689530099 0x50e2ec87490bbd 0x137c01885d70535) (w 0x12dc11e8ac2829b 0x154c0974157890a 0xf6c1f0800e825f 0x5fe046800e82df)))))) (q (q (q (q (q (w 0x1bf2099c1331029 0x15943944187906a 0x6ae35381948343 0x77e16a82dd0ca1) (w 0x20ac4f280430161 0x3a021c41b1062 0x1a9c007421394be 0x62113c41f0f8e)) (q (w 0x2410d401980f6 0x86e00482e280f7 0x702115c0090561 0x240fc41c18012) (w 0x3c600480f083f3 0x2242004c0090481 0x39c035422d902e 0x1ea092c127024a))) (q (q (w 0x49e099821b0f6a 0x104a099c47f1261 0x1eec047421b955a 0xefc0f9408f867a) (w 0x53c084850883e7 0x8d602c85fe8213 0x27720e5c3a50395 0x48211dc30d04e6)) (q (w 0x4fc0b4883100d6 0x15b42b8406b81ea 0x91e2d7868c8483 0x11442248b250d19) (w 0xb5416685410caa 0x8841db42498b52 0x158c24285d884a3 0x9de1d787a684af)))) (q (q (q (w 0xc1418484cb0f85 0x37c14383f907f6 0xee41a082a08507 0x1f241b682a0850f) (w 0x13ec02284fc8513 0x15741288286851b 0x9a42be828c84a3 0x15242ca82811292)) (q (w 0x29c1a74281853a 0x19c0b78bad0116 0x19448282ff0092 0x284026846d0b3a) (w 0x1960e982a68093 0x19e05585410f99 0x1e0a050c81714cd 0x1e220b7c7a9026a))) (q (q (w 0x1e720e9c7b3026a 0xffc13b8287829e 0x6be0d7878e8527 0xa8e3bf81350f2d) (w 0xa9604e82f1170d 0x7aa154c2d10cc1 0x94c1a242b1804e 0x2c24373425385ba)) (q (w 0x162a159c6e30dd2 0xa7a12ac53304aa 0x1e8c08b42b59346 0xaf608f8a4a8577) (w 0xb0e2a189e10b09 0x8da162c59d0ef9 0x8de13f886d07a6 0x45c08e82bb0429))))) (q (q (q (q (w 0x1e642d088de842b 0x1e040218772859b 0xb362ad82cd0212 0x161216ac5af1239) (w 0x195c299835b123e 0x2d642c242dd96ee 0xb3616682dd079a 0xb8e13b804311bd)) (q (w 0x1dbc173c59d0f11 0x156c171814f057a 0x176416a84c2857b 0x2ddc490865706b6) (w 0x85406f82cd057a 0x13ac3068601046e 0xefc23c42bd82c6 0x1e043c6811f0c92))) (q (q (w 0x10ec34641098212 0x3e42c5832b07a2 0x175c2e98599056a 0x1d0c14580cb018e) (w 0x183410a810b04fe 0xaec08b85630c02 0x6bc08e80510212 0x20415940c78ab6)) (q (w 0x53c28641098212 0x72a159c11f067e 0xb363bf86e30f76 0xa82159c2b30ede) (w 0x177418283071286 0x1a341ea845d0b5e 0xacc14180f9017a 0x158c063815f0212)))) (q (q (q (w 0x91a063c1af0ab6 0xd8c2a182b50796 0xa2c06585870b12 0x854085827f00b2) (w 0x47408b86010c1a 0x1dc2123c6390576 0x272c58342838562 0xe8c1fa42b18506)) (q (w 0xac421b848b06ca 0x272c16642b188f6 0xc2420742b58506 0x10dc34684590d36) (w 0xac415a80f9017a 0x91c0af814308f6 0x1a8435586b9018e 0xaa432b86550ca2))) (q (q (w 0x21205ec2bd035e 0x9fc029811b007e 0x184c2ff82b3007f 0x37c15e81af09d6) (w 0x14e05e80db01aa 0x6bc029815f0565 0x14e05e80df057a 0x7ac042c59d0505)) (q (w 0x31a01fc03f018f 0x184c2ff803f02be 0x14c2ad8b770caa 0x2f406f80db01aa) (w 0x297410a403f857a 0x1954300860d041a 0x4d43c0405382c6 0xaa402940bd8f42))))))) (q (q (q (q (q (q (w 0x8343b2821480a7 0x31e32a86010c1a 0x2140e940f98552 0x11cc0ca408582be) (w 0x8240e2879710be 0x2160ae808507e2 0xfc0e9805301f2 0x3e62ce804c80a7)) (q (w 0x74c02980df058a 0x4c12c403f807e 0x50417885890d36 0x4e13482050aca) (w 0x2e1c176814f055d 0x9a4059405384d2 0x74c0298085029e 0xfe01f801302de))) (q (q (w 0x1a1c40889d30791 0xfe103803e80a7 0x243c346835b0c2d 0x16843ba8085926a) (w 0x5e2059c4eb0b7a 0x248c14586950196 0x2ca0bcc039003a 0x2ce01f81af02c6)) (q (w 0x2140f5c2910ee5 0x472102c51f09d6 0x58c06f87b702f2 0xcfc4d7820482f3) (w 0x816059803f02c6 0x9fc31a81a5061d 0x7403181b306c6 0x45c08e860d0072)))) (q (q (q (w 0x18e15f80df09d6 0x4242ad89290285 0x7ac06f806302be 0x81419f851f135e) (w 0x18e103803f0166 0xcfc01f82910ed1 0x18e031816f026a 0x1e2401f859b0445)) (q (w 0x974027403f80c6 0x1d5c03783430296 0x11b441881cb02da 0xa4c09d8425029e) (w 0x9dc08f80a50b9e 0x24140f9404f87fe 0x1eca059c13b00c7 0x7f413b804f03aa))) (q (q (w 0xe6a01fc03f07fe 0x1c6c0d7404f81be 0x1e9c02783b905ae 0x50e0af80268213) (w 0x4220a5c1c1055d 0x49a084c03f034e 0x20c4058808701fe 0x82c132408782d6)) (q (w 0x1eec043876f01be 0x87413986e30102 0x9dc01f803305ae 0xadc33740878212) (w 0x7242d0879f0332 0x9dc04380a5029e 0x44a01fc03f0212 0x32c03f40878956))))) (q (q (q (q (w 0xe408581d90516 0x4743ba86010cfa 0x16741638829022e 0xfc02781af02c6) (w 0x2ba027c3ff040e 0x2dc22d40418082 0x17542618b050982 0x1a4c5c385990b5e)) (q (w 0x1a540658b1f03ba 0x47401c80c10516 0x19f411e8829022e 0x1fe0b182c70d52) (w 0x30402b85250251 0x2be0b1807f01aa 0x3fe01f83ff040e 0xaea084c3ff0505))) (q (q (w 0x1f0c14e85f9060a 0x122c308859707d6 0x9540c8836506ce 0x1ad432281c30f5a) (w 0x4c32a86510d3e 0x8bc103852504f6 0x8bc08481138552 0x302094c9af07fe)) (q (w 0x9e4456811b0082 0x354084805f02be 0x26bc07f812901be 0xffc103803f009e) (w 0x90c44580bc8083 0xc3c168859b041a 0x81c0b1827b124a 0x143c3cb404f87fe)))) (q (q (q (w 0x1040b7833f009e 0x1061ff8135007e 0x1eb41eb805d03d9 0x804138852503ce) (w 0xfc0c68695031a 0x2d8c08940418082 0x1dec06f807f009f 0x1eac3d381d3135e)) (q (w 0x10601f83ff0082 0x13a03fc785015d 0x1fc2ce876f01be 0x10413b8033007e) (w 0xcc07c878a809f 0xce0208277009e 0x120c0b188c50359 0x1bbc1768a52809f))) (q (q (w 0x4ec0e587bb00ca 0x9dc01f8189009e 0xcc3c480a50f56 0x120452340658082) (w 0x28ec5038a05095e 0x1e2437781611202 0xfc29280410066 0x2494167808e80ff)) (q (w 0x58c03287b300fe 0xfc13b8033014a 0x1943d980b30082 0x1040198789014a) (w 0xfe00a82068067 0xd8c26b89850135 0x85408580590516 0x180434486390c8a)))))) (q (q (q (q (q (w 0xaec32a86510c1a 0xaa42738117023a 0x21c0bf404182c6 0x56404581c1024e) (w 0x34c42f808102d6 0x21411b80410dc2 0x58c27585190026 0x1a1c11d401387fe)) (q (w 0xfc2ce801280b3 0xdfc01240138066 0x10414580cb0d2a 0x7401c81791246) (w 0x1df406f87b7023a 0x4d401f80130b3a 0x4e0b1803307fe 0x963b780df0081))) (q (q (w 0x120c393885510e9 0x58c1528025065e 0x5e43b740258b3a 0x1c9c279887480cb) (w 0x94032832f0906 0x4c01981630b3a 0x543c24025807e 0x19602681c4802b)) (q (w 0x4c012807f8b3a 0xf1c06e82dc8027 0x24943f182d7079a 0x1a2428e827b0aba) (w 0x1a540f84025858e 0x13c01240858a3a 0xcc01f81630fee 0x4bc42b40258026)))) (q (q (q (w 0xfe42268447017a 0x32c0b9885f163e 0xaec49186f10516 0x1df406f87b7045e) (w 0xffc09a82070b3a 0x9403f81631052 0x6ec44740138026 0x6fa012c0df0366)) (q (w 0x17cc33e81d90196 0x37c01286350c7a 0xf40e6872c804b 0x6c4125408781be) (w 0x23e2ae851d0372 0xa345488567066d 0x42c00d85950137 0x1a2430080030002))) (q (q (w 0xaa432686430caa 0xfa427f4003840e 0x17fc00dc03d12f2 0xc1b185950516) (w 0x81c32a85fd0c6a 0x2c4408c40038552 0xa2c0cb801b1246 0x57c14e82a10b2a)) (q (w 0xe00184e705ae 0x190c32a86890135 0x5b40d5401b8c9a 0x26e239803d883e) (w 0x19f441b873509d1 0x2be26b86870532 0x4c059c09b1265 0x122c34286b08183))))) (q (q (q (q (w 0x16bc27d83a7101a 0xbc42ed85df0b1a 0x82c00d40dd8ad2 0xafc00184d7010e) (w 0x37406080df0007 0xcc00983ff040e 0x3062ce876e8037 0x47415d81050469)) (q (w 0x41c45540f9822e 0x3e406d80d50bfe 0x1674013814300b2 0x9e12f80150182) (w 0xbc4187859d0285 0x9e12f8027013a 0xe06f80dd0005 0x5412f8027005e))) (q (q (w 0x5601980130036 0x47400e80390049 0x5200dc0df022e 0x65200ac0330a32) (w 0xe1c12a401d90be 0x9ec2ae84ef0fc6 0x195434f80258a3a 0x37c11782bf16c6)) (q (w 0x9e047803f0166 0x2d8404386950bfd 0x9c01cc19309ae 0x37c15f8b630caa) (w 0x147401f808f0166 0x794478830e804f 0x9402f815f04f2 0x2d8c15486550d3e)))) (q (q (q (w 0x16628e808f007e 0x209c3b781430359 0x86402c80d301aa 0x9c12f803f08e6) (w 0xe2c13d8088804f 0x218456486950a2e 0x9e28e80270326 0x195434f80390049)) (q (w 0x37c15f8b63045e 0x624047803f004e 0xcc00980150a3a 0x1e5c237877c802b) (w 0x72012c07f026a 0x31a00ec47302ba 0x6c273851506fe 0x8240e28797003a))) (q (q (w 0xaa4197820707e2 0x1bc200ec02501be 0x8bc3cb8473001a 0x37c00e804d038a) (w 0x4c00a802507e2 0x10c3bd400d8066 0x9440224013801a 0x15ec08785b1079e)) (q (w 0x215445e88410132 0x1bac24b84bf0662 0x231407e87ab09e2 0x3400987890906) (w 0x1eac02740158066 0x340098789002a 0x5e415280408027 0xa406f800d0f56)))))))) (q (q (q (q (q (q (q (w 0x2da00ac0330026 0x17fc0c9844d0196 0x21415d867d03b2 0x58c3db897d058e) (w 0xcc00980df002a 0x7fa009c00d0f56 0x17b421280bb0096 0x1e542e7801582da)) (q (w 0x7600680130ef6 0x57c377849b026d 0xc28885150036 0x29419787950f56) (w 0x293c113400387e2 0x8bc37783e30936 0x37c052841f0006 0x4c3ca801d07e2))) (q (q (w 0x2c2001c00d0066 0x5c0b58061012e 0x1d0c2ff82610dde 0xbfc1068655170e) (w 0x1eac3d9804d1062 0x41415d84e70552 0x4e0e98163022e 0x5e1bf85a10f3d)) (q (w 0x58c27886eb0026 0x1ecc026883100de 0x17fc10186548027 0x1e7c00c80b1006e) (w 0x2c440e840198f56 0xef416086430caa 0x38405780a30bfe 0x58c197801909ae)))) (q (q (q (w 0x35406d80d30f56 0xb5c13a871a8033 0x6c00b80188037 0x4c0b184f10dd6) (w 0x74c3d9804d1062 0x4e019800d0006 0x13400980630f29 0x4e00680030f66)) (q (w 0x1eca00bc0470161 0x34001801304c6 0x3604980348007 0x82009c04d0ef9) (w 0x241400740198126 0x454196401b9452 0x742a080bc803b 0x9bc4b8818b0a7e))) (q (q (w 0x8fc006820d0026 0x2a0c049871b0292 0xc16c8163037a 0x3a006c0030032) (w 0x109409c8757016a 0x2c9a007c16d08da 0x34c1fe8217062e 0x11b441387a10a82)) (q (w 0xce200cc0d3084a 0xfb40678407020e 0xa22010c369090e 0x8422a80df044a) (w 0x22a42a386890d52 0x1f4c4b081e90256 0x24c16c85a90186 0x1b9c02487a08043))))) (q (q (q (q (w 0x15040c5801d0f32 0x34c05582a10a7e 0x4c16c82c1001e 0x234164401d805e) (w 0x22c1d680a702d6 0xcf43dd81590036 0x47c02681310102 0x1e3c3cb85f10dca)) (q (w 0xb042db8021003a 0x24c075401b85b2 0x18c00c401d8a32 0x2ac15482808033) (w 0x8628c809305b2 0x150446781110c31 0x16843c6820f005a 0x7400980210032))) (q (q (w 0x24c00d85190a9e 0x34c007401985b2 0xc00680188037 0x1dbc0aa8ab68033) (w 0x6406f801b0043 0x1dfc02187708037 0x3406f801b004b 0x30c144401b8032)) (q (w 0x2ac48982a109ca 0xb641128253040e 0x16dc00a8020804f 0x6c00c80270b9e) (w 0x3401380250006 0x5600d80190006 0x8623780630f15 0x1e2c43e84450079)))) (q (q (q (w 0x541518021009a 0xc00680190036 0x23cc1228248801b 0x562d488a90a4a) (w 0x2fa00cc3890c95 0x6e11984ed071a 0x6a010c2d90141 0x8200dc2d90a46)) (q (w 0xe001800d0312 0x360018bab0dfd 0x5042c880710089 0x11ec1088099117a) (w 0x2040ac808b03f2 0x157414d8b770dae 0x217c0d3870510b6 0x10c37e84f70e16))) (q (q (w 0x1bfc09a870d0e0e 0x36001800d0e02 0x1c0c2a082d903d1 0x7dc1ff81510b42) (w 0x86001800d005e 0x341ff85a102a1 0x9040cf80ed0006 0x47c0a780210e1a)) (q (w 0x7dc1ff8151084a 0x860068003005e 0xb642a08073042d 0xffc0a884250f9a) (w 0x34001802f03ee 0x1c04001802110b6 0x11ec17e40218006 0x163c22889ab0046)))))) (q (q (q (q (q (w 0x19c4fb86191402 0x1c1c08082870e1a 0xfc408f85b70966 0x342a0865b105a) (w 0x8400185a10e06 0x134143870c8047 0x84001811f0046 0x156c4424023801a)) (q (w 0x11441e682c3097a 0x13a432d819b0ad6 0x1c1c26b8541050a 0x1c343e680030202) (w 0x8442d8331094a 0x8c382854f0dfa 0x7da010c003001a 0x340108023865e))) (q (q (w 0x86c382400d8006 0x4d438685a90fe2 0x26c38540218006 0x1c04001841f0042) (w 0x38c3e640218006 0x1bfc011800d084a 0xc380802102a2 0x2cd40ab822c8043)) (q (w 0x840018707163e 0xbcc1c24025801a 0x9e09a833f1612 0x157423f8b9f0351) (w 0x95c0138705117a 0x1c1c00a87030b52 0x1c34010800d0a4a 0x2c3a00ac003026a)))) (q (q (q (w 0x79c01d802501b2 0x9ec445814d0312 0x8437e806d0326 0x149400181350e1a) (w 0x54385859d001a 0x9600187030006 0xf1c16f80090265 0x29440c484ef079a)) (q (w 0x34292802104f6 0x1c142ae84db002a 0x4d43868025004e 0x2600186ff0006) (w 0x77c3e089630031 0x15044688245018a 0xc011870711e6 0x3429280090b6a))) (q (q (w 0x16d437e82390f9a 0xe0018009001a 0x3d4001400983ae 0x560a782ac801b) (w 0xa00cc24d0005 0x494001402180d6 0xe7435187be8047 0x84a012c5f50906)) (q (w 0x3a013c4230676 0x153c3d4400d801a 0x6401080910efa 0x9601287748053) (w 0x5a42e8825b0241 0xb643e984510892 0x6424180250106 0x16a4001813f0042))))) (q (q (q (q (w 0x20c5b640258052 0x4fc012807d005b 0xa3c00240258006 0xe4a002c2a703f6) (w 0xa4001813f0906 0xa6012801904ee 0x294014802d04bd 0xc09f8021004a)) (q (w 0x1e6c004877e804b 0x1e2c2d4876f05b2 0x9400c80210122 0x22c52e81ce8013) (w 0x1417681c106ae 0x39c058815b054e 0x8c04184390242 0x4fc01080a502d2))) (q (q (w 0x1f62002c0030012 0x143bf87e50106 0x16001813f004a 0x1600282950005) (w 0x8a2004c2d700a5 0x3c200cc00302d2 0x6400180271056 0xb9c00cc0030846)) (q (w 0xbbc224809e8043 0x2cec55787d303d2 0x226c007402385b2 0x1dba007c10d0b42) (w 0x22010c0190042 0x24d43fb82d113b6 0x1f4002816506d6 0x1e22004c0190006)))) (q (q (q (w 0xa7a012c0190b36 0xec587828b01b2 0x64c036888b03ce 0x9ec00480250432) (w 0x1943c28003021a 0x841f880050f12 0x92c53d40098032 0x2d8c58f81db0b22)) (q (w 0x16c3f2812301a6 0x144032838f02ee 0x9ec0c981e70076 0x9410c80051116) (w 0xfc43c280090966 0xc00c87890042 0x39c00b88fe804b 0x28bc3ab8079092a))) (q (q (w 0x5dc00c842b02f6 0x940e784730006 0x841f880190f12 0x287c58340098012) (w 0x5e00c8009000a 0x1343b784f70f15 0x24001807d002e 0xde406640218032)) (q (w 0x30c18d82ef04f6 0x78c3e9844b08a6 0x5c026876f02a6 0x1401084b305b2) (w 0x242db80190f0a 0x29ec33c82968013 0xb44121803b0ca2 0xc443181e705ae))))))) (q (q (q (q (q (q (w 0x9ac003827906d6 0x5e00281930012 0x5d407a84291095 0x1e7c00b86ef0043) (w 0x642ce807d0b42 0x1b9a006c00d0006 0xdac00385a10036 0x34002800905b2)) (q (w 0x5e001801900fa 0x5e00b80210005 0x24003801b0009 0x109c071800e8037) (w 0x5c00680050006 0x29ec42a8680801b 0x79c01d80bf05ae 0x1dcc0c9888b01a2))) (q (q (w 0x120c0a089910b36 0x1df400c800300fa 0x343bd8777009a 0x1413d8009000e) (w 0x342cd877a801f 0x2c7a00bc009000e 0x29ec069824b0b22 0x1400181c70246)) (q (w 0x1dcc3bb804d0efa 0xb5c0068009000e 0x34425987e102fa 0x79c01d8051071e) (w 0x1dcc445827b0326 0x340b88005002e 0xc0078009000e 0xc011807c801f)))) (q (q (q (w 0x34026877d0032 0x5e0078009000e 0x26c200cc01b001d 0x51c2ff82af00aa) (w 0xbbc0b38651030a 0x2494034863105da 0x4ac00e810309c2 0x5c259801904f6)) (q (w 0x3c2d482d90186 0x1df40028003021a 0x1c0068777009a 0xe00285250012) (w 0xc20e4005849e 0x3600180e48013 0x472007c0030171 0xc0c0401780ba))) (q (q (w 0x6e00181a28033 0x67200ec00301d1 0xc11840218006 0x9600188228047) (w 0x8aa013c003036d 0xc15c40298006 0xce00182e0805b 0x2a201ac0030cc5)) (q (w 0xc1e040378006 0xee00180fa8073 0x3ca01ec003043d 0xc0c1403f8006) (w 0x4600180108083 0x3ba022c0030289 0xc17240478006 0x12e00180f68093))))) (q (q (q (q (w 0x1e2a001c00300ed 0x236403d404f809a 0x70401680b1027a 0x12c05840518046) (w 0x1564458877480a7 0x6d401c82ed0eda 0x156004803d055a 0x6d40a785590ee9)) (q (w 0x11415582ad05da 0x1db402a86fd006e 0x10e00480430ee2 0x10c02ac0050edd) (w 0x16611080348087 0x9c01d81010555 0xa4029405b808a 0x16c024803f105e))) (q (q (w 0x162029c003008a 0xc344c887bd125e 0x4415582ed061e 0xb2c023807a80b3) (w 0x2c400e80ad0036 0x63c48c401d8096 0xdac1768035055e 0x2c2023c2790062)) (q (w 0x5ac02080510056 0x148c01680470dae 0x61c1e287030046 0x130c01e8445089e) (w 0xfc402c89910982 0x8e00480110fee 0x1fdc01882ef008d 0x9c01d402b8022)))) (q (q (q (w 0x3c3814031889e 0xdcc2e240418012 0x8743d240478b52 0xac36b81f904f6) (w 0x274c1b781f5008e 0x131402085230c0a 0x8c23d84850062 0x14c00889350fee)) (q (w 0x2c400c81c08047 0xc022802d0556 0x81c01180370033 0x72011c0090086) (w 0xe401e80030052 0x2a8a001c7010092 0x1b9401e803f02ea 0xbb4001830f04f2))) (q (q (w 0xe00887010072 0x9b40c789190295 0xd4492401d843a 0x24e41fc40298022) (w 0x17e408b83eb0192 0x7940f0805701ae 0xa417787fe8057 0xaa014c0110fee)) (q (w 0x194413d830f087e 0xa42d489a10caa 0x14943c68207003a 0x4400c87f712fa) (w 0x2402180230006 0x9c4ac80a48007 0xfc400187810efe 0xca001c0090086)))))) (q (q (q (q (q (w 0x11aa00ec003065e 0x147c59289610cb6 0x8e2a085a90906 0x120c3b980111379) (w 0x7400280230012 0x99c19c401d8006 0xd2c08283ef159e 0x3600680168047)) (q (w 0x1e3400285bb0ee1 0xe0048003003a 0xfc532401788de 0x114c23786fc803b) (w 0xa6001854d10ce 0x1a2c011800d0bf1 0xd2c32b865114f6 0xc210801c801b))) (q (q (w 0xb6c0d0401d807a 0x78c433846105a6 0x142a0851f0ede 0xec10385cf0f02) (w 0x2e0a011c009004e 0x1bf422585650ac6 0x5c433846103d2 0x1c0c2a0851f0052)) (q (w 0x9c01d8023003a 0xa3200bc009040e 0x135c1bf873116ee 0x2eac001401d8aba) (w 0x7400a87828047 0x8c3c287810a3e 0x5600480450022 0xc443c287310069)))) (q (q (q (w 0x1e0418782ef0fee 0x4400a827b0046 0x1e1401a401d8012 0xc4418782ef0fee) (w 0x54011827b0022 0x4b41c18606804f 0x211c0f7827d0f5a 0x74013818f0a8a)) (q (w 0xc25983110fee 0x148413d8011002e 0x240118781002a 0x219c0d08054802f) (w 0xeac290878508c2 0x1e042a0866b0b52 0x2400b80150046 0x17f431a8020802b))) (q (q (w 0xc0178032802f 0x143b9401d802a 0x2400a8003005e 0x1401286fc8043) (w 0x7c04a40238036 0xf5418e857f0002 0x18543de83030b16 0x1954483867f0d42)) (q (w 0x23444b5898d06e6 0xb4c001802f0966 0x15042d4830105b6 0x628f8015003a) (w 0x1ddc08e8873002d 0x6c011800501a6 0xb6c18080010316 0x7a459282cf05a6))))) (q (q (q (w 0x842a0851f10ce 0x54001802f008a 0x6008801d0b52 0x8c01e80050df9) (w 0x3432287ad0316 0x1fdc33280eb0ca2 0x1d418882cf05a6 0x44000852504f6)) (q (w 0x7400a8003005e 0x4007870c8003 0x400280128007 0x2401b82a2801b) (w 0x13c00180010032 0x343d08523000e 0x2400c8001000a 0x23e400584ce8007))) (q (w 0x1fec04d85ed0162 0xc0b6849b083e 0x148c003804f005a 0x6400680010f42) (w 0x1402680050012 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h33 h44 h56 h58 h59 h60 h64 h75 h78 h79 h91 h96 h100 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1044 21),Z2181,Z3326⟩,⟨(R u100 Z186 100),Z1214,Z2387,Z3642⟩,⟨(R u78 Z504 78),(R u79 Z1599 79),(R (R Z2619 u59 59) u179 179),Z3931⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,(R u56 Z2872 56),Z4125⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1078 21),Z2256,Z3424⟩,⟨Z353,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2418 79),Z3696⟩,⟨(R Z612 u75 75),(R u100 Z1749 100),(R u56 Z2660 56),Z4000⟩,⟨Z908,(R u37 Z1959 37),(R u122 (R u121 Z2980 121) 122),Z4147⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1133 21),(R u101 Z2317 101),Z3498⟩,⟨Z406,(R u21 Z1458 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3774⟩,⟨(R u78 Z717 78),(R u100 Z1800 100),(R u56 Z2764 56),Z4028⟩,⟨(R Z960 u27 27),(R u101 Z2000 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z960 u27 27)⟩⟩,⟨⟨(R Z163 u36 36),Z1182,Z2358,Z3561⟩,⟨Z479,(R u78 Z1532 78),Z2551,Z3907⟩,⟨Z795,(R u100 Z1869 100),(R u56 Z2813 56),Z4086⟩,⟨(R (R Z1011 u28 28) u148 148),Z2052,(R (R Z3258 u123 123) u125 125),(R (R Z1011 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1052 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3352⟩,⟨Z286,(R u57 Z1242 57),Z2399,Z3649⟩,⟨(R (R Z533 u15 15) u27 27),(R u32 Z1620 32),(R (R Z2642 u113 113) u123 123),Z3935⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4131⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1085 21),(R u100 Z2264 100),Z3430⟩,⟨Z382,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2425,Z3747⟩,⟨Z617,(R u100 Z1754 100),Z2677,Z4007⟩,⟨Z924,(R u37 Z1970 37),(R u57 Z3106 57),Z4153⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1144 21),Z2332,Z3505⟩,⟨(R u1 Z420 1),(R u85 Z1481 85),Z2473,Z3824⟩,⟨(R u78 Z721 78),(R u100 Z1847 100),(R u56 Z2768 56),Z4037⟩,⟨(R u91 Z970 91),Z2020,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u91 Z970 91)⟩⟩,⟨⟨(R u100 Z174 100),(R u56 (R u32 Z1191 32) 56),Z2366,Z3604⟩,⟨Z488,(R u78 Z1546 78),(R (R Z2563 u58 58) u178 178),Z3911⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 Z1879 37),Z2824,Z4094⟩,⟨Z1016,(R u57 Z2070 57),(R (R Z3263 u123 123) u125 125),Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1064 85),(R (R Z2218 u75 75) u105 105),Z3375⟩,⟨(R u78 Z293 78),Z1288,Z2409,Z3665⟩,⟨Z567,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2647,Z3982⟩,⟨Z897,(R u101 Z1933 101),(R u57 Z2925 57),Z4135⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1107 85),(R u37 Z2278 37),Z3473⟩,⟨Z395,(R u91 Z1422 91),Z2429,Z3753⟩,⟨(R u79 (R u78 Z647 78) 79),Z1782,Z2700,Z4016⟩,⟨Z931,(R u101 Z1985 101),(R u57 Z3118 57),Z4161⟩⟩,⟨⟨Z141,(R u85 Z1158 85),Z2343,Z3521⟩,⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R u32 Z1501 32),Z2485,Z3870⟩,⟨(R u79 Z770 79),(R u100 Z1855 100),Z2778,Z4042⟩,⟨(R u91 Z980 91),(R u56 Z2027 56),Z3225,(R u91 Z980 91)⟩⟩,⟨⟨Z178,(R u56 Z1195 56),(R u78 Z2370 78),Z3612⟩,⟨(R u78 Z496 78),(R u32 Z1562 32),Z2594,Z3917⟩,⟨(R u79 Z810 79),(R u101 Z1890 101),Z2852,Z4115⟩,⟨Z1023,Z2117,(R (R (R Z3316 u96 96) u120 120) u124 124),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1073 85),Z2250,Z3415⟩,⟨(R u79 Z334 79),Z1305,Z2414,Z3689⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1729,(R u60 (R u56 Z2652 56) 60),Z3992⟩,⟨Z901,(R u101 Z1939 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4141⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1112 85),(R u37 Z2290 37),Z3491⟩,⟨Z402,(R (R Z1446 u96 96) u124 124),Z2444,Z3757⟩,⟨(R u78 Z705 78),(R (R Z1788 u33 33) u36 36),(R u37 (R u21 Z2720 21) 37),Z4024⟩,⟨Z943,(R u101 Z1995 101),Z3166,Z943⟩⟩,⟨⟨Z152,(R u85 Z1169 85),(R Z2353 u14 14),Z3555⟩,⟨Z469,(R u32 Z1513 32),(R Z2511 u33 33),Z3899⟩,⟨(R u79 Z774 79),(R u100 Z1865 100),(R Z2803 u120 120),Z4048⟩,⟨Z990,(R u100 Z2044 100),(R (R (R Z3232 u59 59) u64 64) u191 191),Z990⟩⟩,⟨⟨(R u100 Z182 100),(R u32 Z1199 32),Z2376,Z3635⟩,⟨Z500,(R u79 Z1595 79),Z2613,Z3923⟩,⟨(R u78 Z818 78),(R u101 Z1896 101),(R u56 Z2860 56),Z4119⟩,⟨Z1038,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3321,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1046 21),Z2185,Z3327⟩,⟨(R u100 Z187 100),Z1220,Z2388,Z3644⟩,⟨Z509,(R u32 Z1608 32),Z2627,Z3932⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),(R u56 Z2878 56),Z4126⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1080 21),(R u100 Z2258 100),Z3425⟩,⟨(R Z374 u136 136),(R u122 Z1330 122),Z2420,Z3742⟩,⟨(R Z613 u75 75),(R u100 Z1750 100),(R u60 Z2662 60),Z4002⟩,⟨Z920,(R u37 Z1960 37),(R u122 (R u121 Z2981 121) 122),Z4148⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1140 21),(R (R Z2325 u105 105) u125 125),Z3500⟩,⟨(R u1 Z408 1),(R u21 Z1462 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3816⟩,⟨(R u78 Z718 78),(R u100 Z1801 100),(R u56 Z2765 56),Z4029⟩,⟨(R Z962 u27 27),Z2009,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z962 u27 27)⟩⟩,⟨⟨(R Z164 u36 36),(R u32 Z1187 32),(R u78 Z2359 78),Z3598⟩,⟨(R Z480 u14 14),(R u78 Z1536 78),Z2557,Z3908⟩,⟨(R u32 Z796 32),(R u100 Z1870 100),(R u56 Z2814 56),Z4088⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z2055 100),(R (R Z3259 u123 123) u125 125),(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1057 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3353⟩,⟨(R u78 Z287 78),(R u57 Z1245 57),(R Z2404 u15 15),Z3651⟩,⟨(R (R Z538 u15 15) u27 27),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2644 u113 113) u123 123),Z3938⟩,⟨Z883,(R u37 Z1911 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4132⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1103 85),(R u100 Z2267 100),Z3443⟩,⟨Z385,(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u123 123),(R u79 Z2426 79),Z3749⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1756,(R u100 Z2683 100),Z4008⟩,⟨Z925,(R u37 Z1971 37),(R u57 Z3111 57),Z4158⟩⟩,⟨⟨(R u65 Z126 65),(R Z1154 u151 151),Z2335,Z3506⟩,⟨(R u1 Z421 1),(R u85 Z1487 85),Z2482,Z3854⟩,⟨(R u78 Z723 78),(R u100 Z1849 100),(R u56 Z2769 56),Z4039⟩,⟨(R u91 Z971 91),(R u56 Z2021 56),(R u122 Z3196 122),(R u91 Z971 91)⟩⟩,⟨⟨Z175,(R u56 Z1192 56),Z2367,Z3606⟩,⟨Z489,(R Z1548 u96 96),(R (R Z2565 u58 58) u178 178),Z3912⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1880 37),Z2832,Z4100⟩,⟨Z1020,(R u57 Z2074 57),Z3293,Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1065 85),(R (R (R Z2219 u75 75) u105 105) u123 123),Z3378⟩,⟨(R Z296 u69 69),Z1293,Z2411,Z3666⟩,⟨Z570,(R u101 (R u65 Z1692 65) 101),(R u56 Z2648 56),Z3983⟩,⟨Z898,(R u101 Z1935 101),(R u57 Z2926 57),Z4136⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1108 85),(R u37 Z2281 37),Z3475⟩,⟨Z399,(R u91 Z1423 91),Z2435,Z3754⟩,⟨(R u79 (R u78 Z648 78) 79),Z1784,(R u37 (R u21 Z2710 21) 37),Z4017⟩,⟨Z934,(R u101 Z1986 101),(R u57 Z3124 57),Z4167⟩⟩,⟨⟨Z146,(R u85 Z1166 85),Z2346,Z3522⟩,⟨Z459,(R u32 Z1504 32),Z2486,Z3871⟩,⟨(R u79 (R Z771 u75 75) 79),(R u100 Z1857 100),Z2796,Z4043⟩,⟨(R u91 Z982 91),(R u56 Z2031 56),Z3226,(R u91 Z982 91)⟩⟩,⟨⟨Z179,(R u32 Z1196 32),(R u78 Z2371 78),Z3613⟩,⟨(R u78 Z497 78),(R (R Z1579 u15 15) u27 27),Z2600,Z3920⟩,⟨(R u79 Z812 79),(R u101 Z1892 101),(R Z2853 u120 120),Z4116⟩,⟨Z1024,Z2135,Z3317,Z1024⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 (R Z1075 u69 69) 85),(R u100 Z2251 100),Z3417⟩,⟨(R u79 Z335 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2415 79),Z3690⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1732,(R u56 Z2654 56),Z3995⟩,⟨Z903,(R u101 Z1941 101),(R u122 (R u121 Z2977 121) 122),Z4142⟩⟩,⟨⟨(R u1 Z91 1),Z1128,(R Z2299 u173 173),Z3493⟩,⟨Z403,(R u21 Z1449 21),Z2450,Z3765⟩,⟨(R u78 Z706 78),(R u100 Z1796 100),(R u101 (R u85 Z2736 85) 101),Z4025⟩,⟨Z946,(R u101 Z1996 101),Z3167,Z946⟩⟩,⟨⟨Z153,(R u85 Z1170 85),(R Z2354 u14 14),Z3557⟩,⟨Z473,(R u32 Z1515 32),Z2541,Z3900⟩,⟨(R u79 (R Z775 u75 75) 79),(R u100 Z1866 100),Z2806,Z4049⟩,⟨Z992,Z2046,(R (R (R Z3233 u59 59) u64 64) u191 191),Z992⟩⟩,⟨⟨(R u100 Z183 100),(R u56 (R u32 Z1200 32) 56),Z2382,Z3637⟩,⟨Z501,(R u91 (R u79 Z1596 79) 91),(R (R Z2615 u59 59) u179 179),Z3927⟩,⟨Z821,(R u101 Z1898 101),(R u56 Z2862 56),Z4122⟩,⟨Z1039,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3322,Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1048 21),Z2188,Z3328⟩,⟨(R (R Z272 u5 5) u14 14),(R (R Z1230 u96 96) u120 120),Z2390,Z3645⟩,⟨Z516,(R u32 Z1609 32),Z2639,Z3933⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4127⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1081 21),(R u100 Z2260 100),Z3427⟩,⟨(R Z375 u136 136),(R Z1335 u89 89),(R u79 Z2421 79),Z3745⟩,⟨(R Z614 u75 75),(R u100 Z1752 100),(R u60 (R u56 Z2665 56) 60),Z4004⟩,⟨Z922,(R u37 Z1961 37),(R u122 (R u121 Z2982 121) 122),Z4149⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1142 21),Z2329,Z3501⟩,⟨(R u1 Z414 1),(R u21 Z1464 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3817⟩,⟨(R u78 Z719 78),Z1809,(R u56 Z2766 56),Z4032⟩,⟨(R u91 Z967 91),Z2011,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u91 Z967 91)⟩⟩,⟨⟨Z172,Z1188,(R u78 Z2362 78),Z3599⟩,⟨(R Z484 u14 14),(R u78 Z1543 78),Z2560,Z3909⟩,⟨(R u32 Z797 32),(R u37 Z1873 37),(R u56 Z2815 56),Z4090⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2061 u120 120),(R (R Z3260 u123 123) u125 125),(R (R Z1014 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 (R Z1059 u5 5) 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3357⟩,⟨(R u78 Z288 78),(R u57 Z1254 57),(R Z2406 u15 15),Z3661⟩,⟨Z565,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2645 u123 123),Z3939⟩,⟨Z894,(R u37 Z1913 37),(R u57 Z2923 57),Z4133⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1104 85),(R Z2272 u124 124),Z3445⟩,⟨Z391,(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u123 123),(R u79 Z2427 79),Z3750⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1763,(R u100 Z2689 100),Z4013⟩,⟨Z926,(R u37 Z1972 37),(R u57 Z3112 57),Z4159⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1156 85),Z2340,Z3517⟩,⟨(R Z429 u137 137),(R (R Z1496 u89 89) u125 125),Z2483,Z3866⟩,⟨(R u79 Z759 79),(R u100 Z1851 100),Z2770,Z4040⟩,⟨Z972,(R u56 Z2025 56),(R Z3208 u125 125),Z972⟩⟩,⟨⟨(R u100 Z176 100),(R u32 Z1193 32),(R u78 Z2368 78),Z3608⟩,⟨(R u78 Z491 78),Z1553,(R (R Z2567 u58 58) u178 178),Z3913⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1885 37),Z2849,Z4102⟩,⟨Z1021,(R u57 Z2076 57),(R (R (R Z3312 u96 96) u120 120) u124 124),Z1021⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1066 85),(R (R (R Z2220 u75 75) u105 105) u123 123),Z3388⟩,⟨(R (R Z326 u5 5) u15 15),Z1294,(R u79 Z2412 79),Z3668⟩,⟨Z576,(R u101 (R u65 Z1698 65) 101),(R u60 Z2649 60),Z3984⟩,⟨Z899,(R u101 Z1936 101),(R u57 Z2927 57),Z4139⟩⟩,⟨⟨Z87,(R u85 Z1110 85),(R u37 Z2284 37),Z3488⟩,⟨Z400,(R u91 Z1428 91),Z2437,Z3755⟩,⟨(R u78 Z651 78),Z1785,(R u37 (R u21 Z2716 21) 37),Z4021⟩,⟨Z936,(R u101 Z1987 101),Z3129,Z936⟩⟩,⟨⟨Z147,(R u85 Z1167 85),(R Z2351 u14 14),Z3524⟩,⟨Z462,Z1507,Z2487,Z3872⟩,⟨(R u79 (R Z772 u75 75) 79),(R u100 Z1859 100),Z2799,Z4044⟩,⟨Z985,(R Z2033 u36 36),Z3227,Z985⟩⟩,⟨⟨(R u100 Z180 100),(R u56 (R u32 Z1197 32) 56),(R u78 Z2373 78),Z3632⟩,⟨(R u78 Z498 78),(R u91 (R u79 Z1591 79) 91),Z2606,Z3921⟩,⟨(R u78 Z814 78),(R u101 Z1894 101),(R Z2855 u120 120),Z4117⟩,⟨Z1026,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3318,Z1026⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1076,Z2253,Z3418⟩,⟨(R u79 Z343 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2416,Z3691⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1734 u33 33) u36 36),(R u60 Z2656 60),Z3996⟩,⟨Z904,Z1957,(R u122 (R u121 Z2978 121) 122),Z4143⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1130 21),(R u101 Z2304 101),Z3495⟩,⟨Z404,(R u21 Z1452 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3769⟩,⟨(R u78 Z714 78),(R u100 Z1797 100),(R u101 (R u85 Z2742 85) 101),Z4026⟩,⟨Z955,(R u101 Z1997 101),Z3168,Z955⟩⟩,⟨⟨Z155,(R u85 Z1171 85),(R Z2355 u14 14),Z3559⟩,⟨Z474,Z1518,Z2547,Z3901⟩,⟨Z777,(R u100 Z1867 100),(R u56 Z2811 56),Z4082⟩,⟨Z1001,(R u100 Z2048 100),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1001⟩⟩,⟨⟨Z184,(R u56 Z1201 56),Z2383,Z3639⟩,⟨(R u78 Z502 78),(R u91 Z1597 91),(R (R Z2616 u59 59) u179 179),Z3929⟩,⟨Z830,(R u101 Z1901 101),(R u56 Z2863 56),Z4123⟩,⟨Z1040,(R Z2165 u105 105),Z3323,Z1040⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1050 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3351⟩,⟨(R u78 Z284 78),(R (R Z1232 u96 96) u120 120),Z2394,Z3647⟩,⟨Z521,(R u32 Z1614 32),(R (R Z2641 u113 113) u123 123),Z3934⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1908 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4128⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1083 21),Z2262,Z3428⟩,⟨(R Z378 u136 136),(R u91 (R (R Z1388 u75 75) u89 89) 91),(R u79 Z2424 79),Z3746⟩,⟨(R Z616 u75 75),(R u100 Z1753 100),(R u100 Z2676 100),Z4006⟩,⟨Z923,(R u37 Z1969 37),(R (R u122 Z2998 122) u124 124),Z4152⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1143 21),Z2330,Z3503⟩,⟨(R u1 Z417 1),(R u85 Z1475 85),Z2467,Z3823⟩,⟨(R u78 Z720 78),Z1817,(R u56 Z2767 56),Z4033⟩,⟨Z968,(R u56 Z2019 56),(R (R Z3183 u58 58) u190 190),Z968⟩⟩,⟨⟨Z173,(R u56 Z1189 56),(R u78 Z2365 78),Z3603⟩,⟨(R u78 Z486 78),(R u78 Z1545 78),(R (R Z2562 u58 58) u178 178),Z3910⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 Z1875 37),Z2823,Z4093⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2067 57),(R Z3261 u125 125),(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1060 85),(R (R Z2217 u105 105) u123 123),Z3359⟩,⟨(R u78 Z290 78),(R Z1256 u27 27),(R Z2408 u15 15),Z3663⟩,⟨Z566,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2646 u113 113) u123 123),Z3981⟩,⟨Z896,(R u101 Z1932 101),(R u57 Z2924 57),Z4134⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1106 85),Z2276,Z3472⟩,⟨Z392,(R (R u91 (R (R Z1393 u75 75) u89 89) 91) u123 123),(R u79 Z2428 79),Z3752⟩,⟨(R u79 (R u78 Z645 78) 79),Z1765,(R (R Z2695 u120 120) u124 124),Z4014⟩,⟨Z930,(R u37 Z1973 37),(R u57 Z3117 57),Z4160⟩⟩,⟨⟨(R Z139 u75 75),(R u85 Z1157 85),Z2341,Z3519⟩,⟨(R u65 Z437 65),Z1500,Z2484,Z3868⟩,⟨(R u79 Z765 79),(R u100 Z1852 100),Z2771,Z4041⟩,⟨(R u91 Z979 91),Z2026,Z3211,(R u91 Z979 91)⟩⟩,⟨⟨(R u100 Z177 100),Z1194,Z2369,Z3610⟩,⟨(R u78 Z492 78),(R u32 Z1557 32),(R Z2590 u113 113),Z3916⟩,⟨(R u79 Z808 79),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2850,Z4114⟩,⟨Z1022,(R u57 Z2080 57),(R (R (R Z3315 u96 96) u120 120) u124 124),Z1022⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1068 85),(R (R (R Z2222 u75 75) u105 105) u123 123),Z3412⟩,⟨(R u79 Z331 79),Z1296,Z2413,Z3670⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1712,Z2651,Z3990⟩,⟨Z900,(R u101 Z1938 101),(R u57 Z2928 57),Z4140⟩⟩,⟨⟨Z88,(R u85 Z1111 85),(R u37 Z2287 37),Z3489⟩,⟨Z401,Z1434,Z2439,Z3756⟩,⟨(R u78 Z702 78),(R (R Z1787 u33 33) u36 36),(R u37 (R u21 Z2719 21) 37),Z4023⟩,⟨Z942,(R u101 Z1988 101),Z3158,Z942⟩⟩,⟨⟨Z149,(R u85 Z1168 85),(R Z2352 u14 14),Z3525⟩,⟨Z463,(R u32 Z1511 32),(R u57 Z2490 57),Z3895⟩,⟨(R u79 (R Z773 u75 75) 79),(R u100 Z1861 100),(R Z2802 u120 120),Z4045⟩,⟨Z989,(R u100 Z2042 100),Z3231,Z989⟩⟩,⟨⟨Z181,(R u56 Z1198 56),(R u78 Z2375 78),Z3633⟩,⟨Z499,(R u91 Z1592 91),Z2610,Z3922⟩,⟨(R u78 Z816 78),(R u101 Z1895 101),(R Z2856 u120 120),Z4118⟩,⟨Z1033,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3319,Z1033⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1077 21),(R u100 Z2254 100),Z3420⟩,⟨(R Z349 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3694⟩,⟨Z607,(R (R Z1735 u33 33) u36 36),(R u60 (R u56 Z2658 56) 60),Z3998⟩,⟨Z906,Z1958,(R u122 (R u121 Z2979 121) 122),Z4146⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1131 21),(R u101 Z2311 101),Z3496⟩,⟨Z405,(R u21 Z1456 21),(R (R Z2457 u44 44) u176 176),Z3773⟩,⟨(R u78 Z716 78),(R u100 Z1799 100),Z2753,Z4027⟩,⟨(R Z957 u27 27),(R u101 Z1998 101),Z3178,(R Z957 u27 27)⟩⟩,⟨⟨Z158,Z1180,Z2356,Z3560⟩,⟨Z475,(R Z1525 u14 14),Z2548,Z3905⟩,⟨(R u32 Z794 32),(R u100 Z1868 100),(R u56 Z2812 56),Z4084⟩,⟨(R (R Z1010 u28 28) u148 148),(R u100 Z2050 100),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u100 Z185 100),(R u56 (R u32 Z1202 32) 56),Z2385,Z3641⟩,⟨(R u78 Z503 78),(R u91 (R u79 Z1598 79) 91),(R (R Z2618 u59 59) u179 179),Z3930⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R u56 Z2869 56),Z4124⟩,⟨Z1041,Z2170,Z3325,Z1041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
