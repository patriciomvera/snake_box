import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2691746 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532077) (lf 1794259) (lf 999534)) (node (lf 92919001325701) (lf 3557187603) (lf 6510338135) (lf 3211601)) (node (lf 10256777027746147745798) (lf 491568) (lf 136904835915945) (lf 14362001443)) (node (lf 55528894308389) (lf 6241787981) (lf 62129655382064) (lf 16643981384))) (node (node (lf 4630585349) (lf 15906250925) (lf 51682885550102) (lf 3293443)) (node (lf 11745222791) (lf 103916265447589) (lf 53332622934096) (lf 3178861)) (node (lf 12416393353) (lf 42336097181701) (lf 1941613) (lf 117659019165736)) (node (lf 125906229502117) (lf 5436465223) (lf 811059) (lf 138553498501216))) (node (node (lf 1543577607) (lf 11879702671) (lf 6376104027) (lf 3309861)) (node (lf 1812127763) (lf 136351858458792) (lf 59380406698020) (lf 9664225296)) (node (lf 990895282853150860) (lf 98530627489893313900199942) (lf 132507057823917) (lf 12080472116)) (node (lf 127005338443943) (lf 8781650092566125265038) (lf 16577781975) (lf 16912449643))) (node (node (lf 22541666164743) (lf 62125695639569) (lf 15101305051) (lf 3178821)) (node (lf 12147957909) (lf 68723570860085) (lf 56631426072614) (lf 10201137176)) (node (lf 1843361) (lf 630851) (lf 7449927727) (lf 1925187)) (node (lf 128104984289447) (lf 101553901350691461298454544) (lf 2072701) (lf 128104984289447)))) (node (node (node (lf 1106053) (lf 1925295) (lf 14698569875) (lf 141304224751841)) (node (lf 11611021453) (lf 12148170899) (lf 12913153249393756520526) (lf 3277139)) (node (lf 14429642899) (lf 4026925088) (lf 136905372803241) (lf 15302156388)) (node (lf 55528357404677) (lf 7315628109) (lf 141303419314353) (lf 126458199326806))) (node (node (lf 4630683653) (lf 12684992653) (lf 9076798001593970114710) (lf 3326223)) (node (lf 1187857) (lf 846776247694688404) (lf 17248821471) (lf 3211631)) (node (lf 1269907) (lf 15369609413) (lf 68727060930637) (lf 11275165736)) (node (lf 8412526037914533249156) (lf 7449731143) (lf 2023651) (lf 131956697071716))) (node (node (lf 4764917767) (lf 12819226767) (lf 8255168603) (lf 3309863)) (node (lf 7748434236364146507923) (lf 8254890043) (lf 130307766132933) (lf 123154966773776)) (node (lf 855771900466610318) (lf 118211393151111) (lf 139104127590605) (lf 138550545711156)) (node (lf 1035923583082487970) (lf 62128917192783) (lf 16712016057) (lf 138555109113976))) (node (node (lf 22541666164741) (lf 132503030849705) (lf 16980386013) (lf 3342661)) (node (lf 12147925125) (lf 68723570810925) (lf 131407143297191) (lf 126454038577176)) (node (lf 303139) (lf 12175328519692063703106) (lf 132507191861423) (lf 16107724912)) (node (lf 101716705222793) (lf 132506252353741) (lf 68727664771132) (lf 101716705222793)))) (node (node (node (lf 1335431) (lf 3288703013) (lf 120960373522580) (lf 141304157634784)) (node (lf 13758734477) (lf 33538661720085) (lf 14967070935) (lf 3293533)) (node (lf 13745439023113) (lf 680003) (lf 893035) (lf 16107044899)) (node (lf 88255274414894044026257412) (lf 15906513101) (lf 8892402629997261095088) (lf 136353804124246))) (node (node (lf 11074084997) (lf 1433647) (lf 16711950551) (lf 3227927)) (node (lf 7674566190327676371080) (lf 409622) (lf 9445746397716005126304) (lf 3342703)) (node (lf 12684845197) (lf 1630279) (lf 68726792429613) (lf 138549740404776)) (node (lf 56628003282983) (lf 4058707078566841466894) (lf 2056403) (lf 15772467302))) (node (node (lf 11208351879) (lf 62125695688745) (lf 9224371956933029675162) (lf 3244331)) (node (lf 1243006692703223812) (lf 12685107355) (lf 1044961022799544484) (lf 131951059927056)) (node (lf 1318945) (lf 1035941177349128326) (lf 9298226494919463764140) (lf 14362894422)) (node (lf 26940786647049) (lf 53331750395921) (lf 8389615707) (lf 26940786647049))) (node (node (lf 40133852274697) (lf 132503030833297) (lf 16980353229) (lf 3342663)) (node (lf 1237015) (lf 16980091067) (lf 9076843046387410583718) (lf 136349643374616)) (node (lf 1351843) (lf 1695939) (lf 1974385) (lf 16913031292)) (node (lf 8560118005452542083208) (lf 1080987069898670284) (lf 139104127525053) (lf 8560118005452542083208)))) (node (node (node (lf 873787397950718084) (lf 7315234853) (lf 52232641372183) (lf 3187075)) (node (lf 96216999387271) (lf 32988905898004) (lf 53332690051153) (lf 3318163)) (node (lf 17593863946248) (lf 1728707) (lf 1941739) (lf 98967321215016)) (node (lf 99517145063557) (lf 15906611405) (lf 1007715) (lf 15033262176))) (node (node (lf 11074183301) (lf 7449468967) (lf 1843353) (lf 3244321)) (node (lf 1543675923) (lf 136901614280873) (lf 8634112179769926238370) (lf 83572547584016)) (node (lf 846764701211852940) (lf 47833655336967) (lf 110016824881924623630434348) (lf 117659824472116)) (node (lf 6912598055) (lf 14027448463) (lf 1728691) (lf 16107044971))) (node (node (lf 13356032135) (lf 3288702993) (lf 1567305453124927564) (lf 3178801)) (node (lf 12147925139) (lf 9224227824150620029082) (lf 61029808365607) (lf 92369177608216)) (node (lf 6509830161) (lf 43985364631620) (lf 62129856897071) (lf 15302418532)) (node (lf 26391030824968) (lf 62128917192721) (lf 16980599003) (lf 26391030824968))) (node (node (lf 92918464454791) (lf 1080961229026328720) (lf 1826911) (lf 3260747)) (node (lf 47830433718279) (lf 16980091053) (lf 136904835916005) (lf 548899)) (node (lf 1351717) (lf 1925339) (lf 62129722499121) (lf 15435874376)) (node (lf 483375) (lf 6107619411) (lf 1139548160517701820) (lf 483375))))) (node (node (node (node (lf 155653) (lf 1925293) (lf 1728659) (lf 999518)) (node (lf 92919001391241) (lf 483379) (lf 6510338127) (lf 3293521)) (node (lf 10268893331) (lf 491552) (lf 136905372803301) (lf 14362632278)) (node (lf 55528088969221) (lf 7315529805) (lf 141303419363565) (lf 16912449608))) (node (node (lf 1409392645) (lf 12684992677) (lf 16577650887) (lf 3318163)) (node (lf 13892706439) (lf 846777897163571364) (lf 53332622934048) (lf 3195245)) (node (lf 6789122479188201341064) (lf 55530236715013) (lf 68727060930661) (lf 123156577386536)) (node (lf 125906229436549) (lf 6376005711) (lf 679987) (lf 126459138850916))) (node (node (lf 2617319431) (lf 16040468655) (lf 6241869907) (lf 3326245)) (node (lf 3422740499) (lf 136351858458776) (lf 486444291670442020) (lf 13087408144)) (node (lf 12819062927) (lf 98531217785703672605851654) (lf 139104396091597) (lf 15772057652)) (node (lf 127004935774343) (lf 1712209) (lf 2039929) (lf 16913358972))) (node (node (lf 40133852209159) (lf 7583703057) (lf 16980353243) (lf 3195205)) (node (lf 1253525) (lf 4094074925) (lf 60480052314150) (lf 117657945423896)) (node (lf 10805780625) (lf 745549) (lf 110620845065368920025317422) (lf 1597547)) (node (lf 97318121808009) (lf 132506252353743) (lf 68726792364093) (lf 97318121808009)))) (node (node (node (lf 1335429) (lf 1532067) (lf 1810629) (lf 141304224686305)) (node (lf 13758505101) (lf 12550824083) (lf 15101321435) (lf 3342675)) (node (lf 14429642887) (lf 1597507) (lf 1117020816129425576) (lf 15436374118)) (node (lf 55528894275589) (lf 3984911095072614285324) (lf 132506789224625) (lf 14362173526))) (node (node (lf 4630814725) (lf 15906349229) (lf 1843415) (lf 3178773)) (node (lf 44532435656713) (lf 846777897163456660) (lf 15101305041) (lf 3244399)) (node (lf 1532059) (lf 13758931077) (lf 68727060930605) (lf 15771959336)) (node (lf 8412526040113556504708) (lf 5302181903) (lf 2023635) (lf 136354743648356))) (node (node (lf 4765048839) (lf 16040583343) (lf 6376087579) (lf 3326247)) (node (lf 1220629) (lf 549472143847866394) (lf 130307497435301) (lf 125353990062096)) (node (lf 999887088542466190) (lf 127007486173319) (lf 139104127590573) (lf 589891)) (node (lf 1384489) (lf 53331750395977) (lf 1153058410315186360) (lf 1384489))) (node (node (lf 40133852209157) (lf 132503030849681) (lf 1843421) (lf 3211591)) (node (lf 1220741) (lf 11658900734477227950124) (lf 9076870068535266394310) (lf 10201423896)) (node (lf 319523) (lf 1695949) (lf 131407143362735) (lf 16643981379)) (node (lf 128105521225897) (lf 123709085556881) (lf 68726725247036) (lf 128105521225897)))) (node (node (node (lf 1597575) (lf 4094042157) (lf 1761367) (lf 141304157569248)) (node (lf 918828891648401540) (lf 32988906012708) (lf 14967038159) (lf 3211615)) (node (lf 18143619751945) (lf 811075) (lf 909419) (lf 16107462768)) (node (lf 99517413531813) (lf 14832738501) (lf 9445818464107209818288) (lf 138552827412566))) (node (node (lf 10000375941) (lf 3288719399) (lf 15101255833) (lf 3293463)) (node (lf 7674638256168252850316) (lf 3355754518) (lf 6913040483) (lf 3252619)) (node (lf 14832328845) (lf 47834058006599) (lf 59930162339885) (lf 12080144436)) (node (lf 2751782919) (lf 14027448519) (lf 2056371) (lf 131956831289446))) (node (node (lf 13355835527) (lf 7583703087) (lf 1810525) (lf 3260715)) (node (lf 1243022085866012676) (lf 12819325083) (lf 1062975421309026468) (lf 136349106503696)) (node (lf 2214797329) (lf 40136939708425) (lf 1957999) (lf 15033172035)) (node (lf 26391030841380) (lf 62128917192777) (lf 8389615675) (lf 26391030841380))) (node (node (lf 40134926016521) (lf 132503030800529) (lf 1810637) (lf 3162443)) (node (lf 1677910035) (lf 12685058221) (lf 9076870068535266164902) (lf 138548666662936)) (node (lf 1368227) (lf 1794255) (lf 62129856946257) (lf 14362001480)) (node (lf 8560118009301034123400) (lf 1008921229322190992) (lf 1153060609606910172) (lf 8560118009301034123400)))) (node (node (node (lf 1089541) (lf 7315365933) (lf 51682885648454) (lf 3195139)) (node (lf 11745239183) (lf 103916265447603) (lf 53332690051105) (lf 3342687)) (node (lf 17593863929864) (lf 1859779) (lf 1958123) (lf 11274838056)) (node (lf 125906229469349) (lf 14832738445) (lf 1007699) (lf 15772418144))) (node (node (lf 13221798021) (lf 495422350444249102) (lf 2039961) (lf 3326241)) (node (lf 1812111379) (lf 136901614280857) (lf 1876069) (lf 10939924496)) (node (lf 990879889287708812) (lf 56629748359175) (lf 110016824868412175078228012) (lf 123157382692916)) (node (lf 6912532487) (lf 14966972615) (lf 1126035161941164210) (lf 16108052592))) (node (node (lf 7305658333200028598407) (lf 7583703085) (lf 1567320846489067610) (lf 3211569)) (node (lf 1220755) (lf 1548349) (lf 61029808136231) (lf 98966247473176)) (node (lf 1297089471455625232) (lf 40136872591368) (lf 7584211023) (lf 15435874371)) (node (lf 97318121824421) (lf 101553310987325458780586000) (lf 16980598971) (lf 97318121824421))) (node (node (lf 92919001325703) (lf 1466419) (lf 53332690034775) (lf 3293515)) (node (lf 5838675991) (lf 1135011022429913260) (lf 128108608659625) (lf 1335363)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 62129789829200) (lf 876616)) (node (lf 10994736881380318609442) (lf 5839151123) (lf 1153060608667254972) (lf 10994736881380318609442))))) (node (node (node (node (lf 548869) (lf 1433763) (lf 14698602707) (lf 901214)) (node (lf 756688309476966532) (lf 417811) (lf 6376087639) (lf 3162451)) (node (lf 10268893319) (lf 4026925088) (lf 132506789388457) (lf 15033720928)) (node (lf 29140078338053) (lf 6241755205) (lf 141303419347177) (lf 123159664394326))) (node (node (lf 2483134469) (lf 11611185293) (lf 14430036119) (lf 3326211)) (node (lf 13892968591) (lf 846777897163571348) (lf 53332622835744) (lf 3309933)) (node (lf 155035032051730) (lf 11953832472922519257092) (lf 62129722662989) (lf 125355600674856)) (node (lf 6641602578041397330052) (lf 7449747535) (lf 67076786634802) (lf 15301697636))) (node (node (lf 4764803079) (lf 12819226791) (lf 8255152219) (lf 3211559)) (node (lf 5570224147) (lf 136351858360472) (lf 55531914428452) (lf 9664266256)) (node (lf 14966546575) (lf 98531217821735768159698950) (lf 139104396091565) (lf 131953475846196)) (node (lf 127005338427527) (lf 53331750412361) (lf 17249018089) (lf 136355548954736))) (node (node (lf 40134925950983) (lf 91882494582086001678942224) (lf 1810651) (lf 3227973)) (node (lf 99516071190661) (lf 8389107765) (lf 128108608413863) (lf 123155503644696)) (node (lf 15100813457) (lf 647235) (lf 132507192058063) (lf 1925315)) (node (lf 128104984289445) (lf 123709085573265) (lf 68727664902236) (lf 128104984289445)))) (node (node (node (lf 1597573) (lf 1925307) (lf 1810581) (lf 141303956250849)) (node (lf 11610988677) (lf 837768498751226002) (lf 15101321431) (lf 3178845)) (node (lf 1253401) (lf 565315) (lf 1117024664621465768) (lf 1335403)) (node (lf 88253503491431971867082756) (lf 14027432133) (lf 9445818464107210014928) (lf 15772336214))) (node (node (lf 9463472261) (lf 15906218125) (lf 2040023) (lf 3227925)) (node (lf 2951623176328392572936) (lf 3422871575) (lf 17248821457) (lf 3285391)) (node (lf 1794203) (lf 15369543813) (lf 62129722466349) (lf 131952670539816)) (node (lf 1368103) (lf 7449862223) (lf 2023603) (lf 138553766936676))) (node (node (lf 11208302727) (lf 1450033) (lf 4501428942933745877018) (lf 3162411)) (node (lf 29138736029715) (lf 12819341499) (lf 1062977070778040516) (lf 126453501706256)) (node (lf 999903581619568790) (lf 127008023044231) (lf 8855504637150434525356) (lf 1597512)) (node (lf 26940786663461) (lf 62127843418185) (lf 2056315) (lf 26940786663461))) (node (node (lf 40134925950981) (lf 97318390276241) (lf 15101305037) (lf 3227975)) (node (lf 1482901) (lf 12685107381) (lf 9076870068535266394278) (lf 15771828248)) (node (lf 417827) (lf 1679555) (lf 1080995317913600174) (lf 16644595832)) (node (lf 8560118009301034123428) (lf 132505178579089) (lf 141304224653533) (lf 8560118009301034123428)))) (node (node (node (lf 1335443) (lf 7315267629) (lf 52232641470535) (lf 141303889133792)) (node (lf 1216014783430647814) (lf 32988906012692) (lf 1008928926708973774) (lf 3244383)) (node (lf 17593863946260) (lf 1614019) (lf 876643) (lf 16644333688)) (node (lf 95119098552453) (lf 15906480325) (lf 9445818464106941382832) (lf 125359358771296))) (node (node (lf 11074117765) (lf 7449485359) (lf 16711868569) (lf 3195163)) (node (lf 7674638256168252850312) (lf 311318) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 14832607387) (lf 56630151028807) (lf 110016824881924623630630956) (lf 13087703092)) (node (lf 6912548903) (lf 14966989007) (lf 1859795) (lf 136354877866086))) (node (node (lf 11208417415) (lf 3288703017) (lf 68725987057755) (lf 3309867)) (node (lf 10268876947) (lf 12550824091) (lf 1062977070777794724) (lf 138548129792016)) (node (lf 53328528744465) (lf 44535120453641) (lf 7584211047) (lf 15033983072)) (node (lf 22542538801160) (lf 53331750363153) (lf 1007707) (lf 22542538801160))) (node (node (lf 40134926082057) (lf 797232803100295312) (lf 2072797) (lf 3195211)) (node (lf 47830433718291) (lf 139100905971885) (lf 9076870067985174806694) (lf 11275624488)) (node (lf 1466531) (lf 1925327) (lf 62129856946225) (lf 15033172040)) (node (lf 8560118009301034107016) (lf 1080978823360118928) (lf 1153060609606910140) (lf 8560118009301034107016)))) (node (node (node (lf 1409359877) (lf 11879686309) (lf 51682885648406) (lf 3227907)) (node (lf 13892722831) (lf 103915996995749) (lf 53332689952801) (lf 3309923)) (node (lf 12416393367) (lf 1613893) (lf 1925347) (lf 13087604776)) (node (lf 125905424130181) (lf 15906480269) (lf 1007667) (lf 131956428636256))) (node (node (lf 7231862348606289805445) (lf 11879702695) (lf 16711950489) (lf 3178789)) (node (lf 3422724115) (lf 136901614182553) (lf 59930162274341) (lf 92368640737296)) (node (lf 990895282853200020) (lf 56630687948871) (lf 139104396091621) (lf 125356405981236)) (node (lf 88859811084653856798556166) (lf 16040714439) (lf 16712130791) (lf 16643981419))) (node (node (lf 1122313) (lf 3288670225) (lf 1567320846287716428) (lf 3277117)) (node (lf 12147925139) (lf 4094124085) (lf 60480052543558) (lf 10201096216)) (node (lf 1319065) (lf 43985364631560) (lf 7584210991) (lf 15436636262)) (node (lf 101716168335525) (lf 101553901283135817486237712) (lf 16846119099) (lf 101716168335525))) (node (node (lf 84122371432581) (lf 434227) (lf 6510338139) (lf 3342667)) (node (lf 5838659603) (lf 12819316910) (lf 136905372803303) (lf 1597603)) (node (lf 55528357437477) (lf 1679437) (lf 62129789829168) (lf 1925192)) (node (lf 1433773) (lf 12470404365078690807826) (lf 8255299679) (lf 1433773))))) (node (node (node (node (lf 9518817198302440767492) (lf 1532079) (lf 14430134419) (lf 141304224751857)) (node (lf 9731940485) (lf 12550840499) (lf 6376054863) (lf 3227987)) (node (lf 14429659287) (lf 393248) (lf 136904835899561) (lf 15301640227)) (node (lf 55528894341157) (lf 7315497029) (lf 141303419347121) (lf 125358687682646))) (node (node (lf 2483200005) (lf 15906218149) (lf 16577650839) (lf 3350935)) (node (lf 927837190414786694) (lf 828761849185206420) (lf 53332488618016) (lf 3342701)) (node (lf 155037179535378) (lf 11953940561512599404548) (lf 62129722662957) (lf 126455112319016)) (node (lf 8412490009117514285188) (lf 6375989319) (lf 2056439) (lf 15772450916))) (node (node (lf 2617434119) (lf 16040452263) (lf 6376087635) (lf 3227943)) (node (lf 10403094675) (lf 4094124083) (lf 59380406452260) (lf 117657408552976)) (node (lf 14966841499) (lf 127008023109831) (lf 132507057627309) (lf 136351522422836)) (node (lf 783718705347707014) (lf 62127843434569) (lf 17249018041) (lf 138554572243056))) (node (node (lf 13745036271621) (lf 97318524493969) (lf 16980353243) (lf 3293509)) (node (lf 12147957909) (lf 8389107757) (lf 127008828350631) (lf 125354526933016)) (node (lf 10805780625) (lf 745539) (lf 132507192058031) (lf 16107044931)) (node (lf 128105521160357) (lf 132505178595473) (lf 68727664902204) (lf 128105521160357)))) (node (node (node (lf 1204359) (lf 1053944579064430754) (lf 1613973) (lf 141304157634800)) (node (lf 13758472325) (lf 1482805) (lf 15101321423) (lf 3277149)) (node (lf 18143619768341) (lf 581699) (lf 1925227) (lf 1925283)) (node (lf 88255274378863047984037892) (lf 14832771277) (lf 9445818464107210014896) (lf 131955757547606))) (node (node (lf 10000343173) (lf 8707709976289488437388) (lf 1761433) (lf 3211543)) (node (lf 6493974569610265067656) (lf 409638) (lf 17248821409) (lf 3309935)) (node (lf 14698373275) (lf 1026932878448541828) (lf 68726792429645) (lf 136350717116456)) (node (lf 3154452519) (lf 7449731087) (lf 2056419) (lf 15435915366))) (node (node (lf 13355786375) (lf 3288719401) (lf 14967070875) (lf 3195179)) (node (lf 29138736029701) (lf 12685107379) (lf 1062977070778040484) (lf 15771762704)) (node (lf 999903581619536014) (lf 963883583311200390) (lf 9298240007368015970476) (lf 14362001475)) (node (lf 26940786663433) (lf 62128917192781) (lf 1024123) (lf 26940786663433))) (node (node (lf 22541666230281) (lf 132503030833321) (lf 16980386013) (lf 3293511)) (node (lf 12147925125) (lf 139100906021045) (lf 8781695141208057757862) (lf 131951596797976)) (node (lf 811043) (lf 1925325) (lf 1076488969238724782) (lf 16912449603)) (node (lf 8560081976655523119240) (lf 132506252353681) (lf 141304224653501) (lf 8560081976655523119240)))) (node (node (node (lf 1597587) (lf 4094009381) (lf 52232641470487) (lf 3162371)) (node (lf 9731956871) (lf 29140413874196) (lf 1843297) (lf 3293535)) (node (lf 13745371906056) (lf 1630403) (lf 1007723) (lf 16912769148)) (node (lf 125905692598437) (lf 13758931085) (lf 9445818463007429755056) (lf 126458870415456))) (node (node (lf 13221601413) (lf 3154436111) (lf 2040033) (lf 3293467)) (node (lf 7674638256168252833928) (lf 101716973658265) (lf 15504023779) (lf 3219847)) (node (lf 14832607373) (lf 56630687899719) (lf 110016382146554406048989228) (lf 12080185396)) (node (lf 56627600613383) (lf 16040730831) (lf 1859763) (lf 138553901154406))) (node (node (lf 13355901063) (lf 62125695672361) (lf 68725987057741) (lf 3326251)) (node (lf 99516071190675) (lf 16845856923) (lf 1892455) (lf 10939990040)) (node (lf 6509830169) (lf 44535120437257) (lf 62129856897103) (lf 15301640259)) (node (lf 26391030841352) (lf 62127843385361) (lf 1007675) (lf 26391030841352))) (node (node (lf 84122371432583) (lf 1080961229026328744) (lf 16980353229) (lf 3244363)) (node (lf 1677910023) (lf 16980091061) (lf 132506789404901) (lf 12080930868)) (node (lf 1859747) (lf 1794243) (lf 62129856716849) (lf 15301640264)) (node (lf 483373) (lf 1728595) (lf 1153060609606779068) (lf 483373)))) (node (node (node (lf 2483101701) (lf 12685025453) (lf 47834259308566) (lf 3252619)) (node (lf 113811198713999) (lf 99517816152213) (lf 53332555735073) (lf 3342691)) (node (lf 12416458905) (lf 55530505183301) (lf 2056427) (lf 11274879016)) (node (lf 99517413499013) (lf 1695823) (lf 811091) (lf 136354475212896))) (node (node (lf 1105927) (lf 12819243183) (lf 136354475983000) (lf 3227941)) (node (lf 5570207763) (lf 101716906541208) (lf 59380406698052) (lf 98965710602256)) (node (lf 990895282853200012) (lf 56630687883271) (lf 132507057823949) (lf 126455917625396)) (node (lf 96218610196615) (lf 16040845519) (lf 16712130775) (lf 16644923512))) (node (node (lf 40133315338247) (lf 7583703081) (lf 1567320846489067596) (lf 3350935)) (node (lf 10268876933) (lf 8389107771) (lf 60480052543526) (lf 13087473688)) (node (lf 1319057) (lf 43985364615176) (lf 7449927759) (lf 876611)) (node (lf 101716705222823) (lf 101553901350691461298487312) (lf 1135045110511911098) (lf 101716705222823))) (node (node (lf 92918464454789) (lf 3959857203) (lf 53332690001999) (lf 3178833)) (node (lf 5838659591) (lf 4094042145) (lf 132506789404841) (lf 1335368)) (node (lf 29139809902597) (lf 5436448837) (lf 62129789599792) (lf 16107044936)) (node (lf 1417379) (lf 1761491) (lf 8188182622) (lf 1417379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17e23e5c3370835 0x1f3e16d87cd88ea 0x3a40cf82f30555 0x3a40cc82aa8fa3) (w 0x1f562e786028fa7 0xf023ebc59b0c05 0x90c247814f00ae 0xe5c04947d9847e)) (q (w 0x1f7619b835a8fb7 0x63c0fd81af055d 0x186430f863d0ca2 0x1f7e00386170c3a) (w 0x1f862d685b709d9 0x4623f1c5550c01 0x167415847e580e2 0x1fa62d1841c8fcf))) (q (q (w 0x4e23f5c27d0561 0x623f6c12901b2 0x17ca3f7c103020a 0x12cc26e47f18b4e) (w 0x1fd621d87808fe7 0x1adc33a47f78dc2 0x1fee29e84cc8ff3 0x106c3fec59b0bfd)) (q (w 0x66c3d3820e8fff 0x18d2400c1710326 0x5740a446358d6e 0x20162d682a49007) (w 0x48a403c62f0201 0x8dc157480982ba 0x202e0ae814a846f 0xa5a406c39d0bf1)))) (q (q (q (w 0x39c3a3480f84fa 0x204e29e85fa9023 0x19ea311c6230c65 0x7ec1b486550d32) (w 0x37414482a48c67 0x205e06e8018902b 0xeae1d583af0ffd 0xebe0fd86270cad)) (q (w 0x131232bc7d70835 0xbdc2fb47ff8b42 0x1c8415b87389033 0x18c635986309037) (w 0x1db638a876d0031 0x207623b85430bf5 0x129240fc1290031 0xae42e548218902))) (q (q (w 0x5c40b981f09047 0x209e29085fa904b 0x7ea414c5d50c05 0x155430246558caa) (w 0x20b63eb841c9057 0x41c38187510fdd 0x20be1a387728fdf 0xa5240bc0ef102d)) (q (w 0x97c183483184fa 0x20d62e785e89067 0x125241bc1810525 0x5241dd844f889e) (w 0x5641844839829e 0x20f6240841a9077 0x1aa241fc3d30949 0x158c420c3690ff2))))) (q (q (q (q (w 0x211613e82ae9087 0xabc423c59d0c05 0x53a425c4811093 0x564252484d82be) (w 0x21460d6884a909f 0x1c32886b30c39 0x1344113854e90a7 0xbd41074855899a)) (q (w 0x2166229841090af 0x1b8a177c2ef10ad 0xd6242bc42d10a2 0xb942f3485b8662) (w 0x217e291858090bb 0x1302430c27d0525 0x97c2c048638b32 0x4b4233845090cb))) (q (q (w 0xc1616d830490cf 0x152426748698bf2 0xbc417c820e90d7 0x21b60c084c485e3) (w 0x53c0a582d305f9 0x1896313862490df 0x16ea313c2890191 0xf4c25348718bb2)) (q (w 0x21d607d82b490e7 0x21de0ab82e50605 0x21e611e81df038d 0x1ce243dc2e50611) (w 0x71c15c887d908a 0x75a43fc1ad02e6 0xd72440c07504be 0x1e3c441c07507a6)))) (q (q (q (w 0x8f40e085950e42 0xd3c3b983b310fe 0x13a402c8331062e 0x1d41ae487f89ca) (w 0x221e07d8420910b 0x221a444c27d0565 0x14ac2f3488b8902 0x223e0af86c0911b)) (q (w 0x21fe216885110fd 0x215a43dc25f10f5 0x3c408c487f90fe 0x16f443f85ca9123) (w 0x1874003487f89ca 0x1d41ad461d8c3e 0x224e1c385e48c3f 0x6244ac24d060d))) (q (q (w 0x225e15287d30512 0x7ea44cc1c1041d 0xf54253485390a6 0x22761e983589137) (w 0xaba328c65103f5 0x166425f489f8b42 0x19de33b83689143 0x228e17982ed041d)) (q (w 0xaa2452c2b9112e 0x4b422848a78b66 0x22ae11182a49153 0x502456c1570949) (w 0x152c26748af810e 0x186430b80069163 0x186607d841e8c2f 0x22960b988a5038d)))))) (q (q (q (q (q (w 0x21e2459c0f70231 0xc5c1a7487982e6 0x1c84440878e916b 0xecc1a3882f0b2a) (w 0x22e621688b4916f 0x1c7a45dc0cf0235 0x5cc0e348bd907e 0x21f2460c059117f)) (q (w 0x21f62168481035a 0x1e3c39088810ee5 0x230e0ab883e9103 0x1292462c84b0f19) (w 0x230c3c745778aee 0x21f4216884b0ee6 0x21fc3038857035a 0xae4177889690fb))) (q (q (w 0x220244bc1730382 0x6b445c83471096 0x215c43f80590c0e 0x208444048c78396) (w 0x1c7c45c83d3068e 0x1640d6872d02ae 0x225c21688c49043 0x21f440b88c71042)) (q (w 0x5cc18b887f0c0e 0x208642b8059035a 0x10b41a783751149 0x5cc02c88170382) (w 0x168c159487d862e 0x177a43fc0fb083e 0xc5c1a783731042 0xcb4268489780b2)))) (q (q (q (w 0x16444288880914b 0x100c00c88a50aa2 0xa6c15088970b76 0x13a427281ad0b7a) (w 0x21f40b9885709ce 0x8f410381fd1042 0xc5c1a783b306d6 0x184a440c0590412)) (q (w 0x229444bc5510b22 0x125c15382890032 0xd3c1d9836b102e 0x225a462c5cb062e) (w 0x100c44bc0190346 0xd3c1d9836b0b76 0x231414e85cb062e 0x7f4104823d1102))) (q (q (w 0x13a42738821092e 0x16f40b9805909ca 0x22062d1841e89cf 0x81c41085df09cd) (w 0x82418b834f06e6 0x22da273c42d00b2 0x13940d685c710a2 0x16418b834f09d2)) (q (w 0xa2444b485190ae 0x21442e582a50556 0x205c27484e50b7a 0x125c410887d02e6) (w 0xdac273823d03fa 0xc5c216834f0766 0x4621a7c0590412 0xd3c0e344e580ea))))) (q (q (q (q (w 0x71e02c817310fa 0x21121a7c18103a9 0x16445a44e7835a 0x205e094813c89d3) (w 0x207a410c42d09d1 0x102c0a0813d010e 0x1204250481f881e 0x215e1ea84a490a3)) (q (w 0xc22427c3d5109d 0x1d408d487d84be 0x22de03a834e912f 0x322462c4810e41) (w 0x212c39c48c78252 0xd1c0e381ad09ce 0x22c1f841c79042 0x59c410c0af016a))) (q (q (w 0x232e13d82a69193 0x2d2466c07d0161 0x58c05a48cf8106 0x234e303859491a3) (w 0x179246ac12d0279 0x5740a748d78a46 0xb5c16a85ba91b3 0x236e12e830885ab)) (q (w 0x1a4e1b487f90d25 0xbea3fcc0871199 0x9cc46742d185a2 0x71e21d81c685f7) (w 0x133a466c07503ad 0x168426048cf872a 0x137246fc29711bb 0x2d2470c41f0b3e)))) (q (q (q (w 0x15542ff48e38136 0x13e425b84f091cb 0xc7426948e78b7a 0x23ae25984de91d3) (w 0x15b2331c6b70cc5 0x158431948ed877a 0x167c27048ef8abe 0x23c62aa88ea8b3f)) (q (w 0xa9a479c59909b9 0x173c2ff48f581ce 0x23e629185e691ef 0xa9247dc33109e9) (w 0x167c20f48fd81ce 0x23fe23485fa8b3f 0xbe01780310555 0x17d2480c12b0279))) (q (q (w 0x17d43e149038a7a 0x241e02784f0920b 0xa9a484c5b70545 0x170427a490b8b6e) (w 0x18963128006921b 0x13c2487c5cf0bc9 0x244625b84f70b82 0xa9a489c07306bd)) (q (w 0x15542be48ab9156 0x245e01a8140922b 0x246619b84b309c1 0x23d60b8817511e9) (w 0x180248dc4b709d5 0x16bc269491d8b9e 0x8940d3491f8be6 0xdc3ed4921806a))))))) (q (q (q (q (q (q (w 0x24860b889208fb7 0xa320e4c1730391 0x147c2ef428d82ea 0x15be28d856e8bbf) (w 0x12e21a8c31706a1 0xc5419744b98636 0x15b628d856c865f 0x153a2a6c5190a99)) (q (w 0x14642a8454f8a32 0x69e0b881a68aa3 0x6a20d2c1710349 0x5c40d541a982e2) (w 0x23b628d88ec8357 0x14e229dc5110a75 0x144429b45398a22 0x14d628885348a6f))) (q (q (w 0xff20dec16b0379 0xc3419343fd8622 0xd061878340864f 0xd0a1a2c30f0689) (w 0x5a40c64343861e 0xc961868324831b 0x12d22b1c5130ac5 0x5a40c744b58a2a)) (q (w 0x6460b48190831f 0xeaa3fcc1670ff1 0x144c47743ab890e 0x90612087d891df) (w 0x1f7a3ecc315103d 0x188400347df82d2 0x1e30d80068c43 0x7ea30dc64d03f5)))) (q (q (q (w 0x194c0fd464d8c9e 0x193e339836883f7 0xda2329c67506d1 0x19ec1b446738cf2) (w 0xda633e83688ceb 0xff233cc68707f9 0x1a2c1fe467b8d12 0xff634283fc8cfb)) (q (w 0x12d2342c69f0969 0x1ad430d44b58d3a 0x193e35a864e8c37 0x1a8a1fec6b507f9) (w 0x1adc00346878d6e 0x193635b864c800f 0x18b2329c6b70ca5 0x1acc31f462d8d66))) (q (q (w 0x191e35986468c7f 0x19b2332c6b30cc9 0x1acc33c466d8d66 0x7ee35681fa8cf3) (w 0x18da339c6ad0ce5 0x1a6433346378d32 0x19be34c866e8ccf 0x1a42341c6990d05)) (q (w 0x1a6434b46898d32 0x188634c86208d17 0x18a233ac6990ce9 0x197c32146298cbe) (w 0x192e32f864a8c87 0x6231dc65f0c75 0xdc400c465f8eca 0xc6618c801886e3))))) (q (q (q (q (w 0x6218ac3150031 0xc2c00c46918ec6 0xc5e18b80188617 0x6218dc31b0031) (w 0xddc00c436d86da 0x1a5e38e801886ef 0x6234cc7590031 0x1dc400c469d8e9a)) (q (w 0x1a8e3b480188d3f 0x62356c7510031 0x1b7c00c46b38eba 0x1ade3aa80188d6b) (w 0x6236fc7350031 0x5c1bd40198d86 0x1b0e37e837a802f 0xdea006c00d06f5))) (q (q (w 0x1c3c36140138026 0x197e387865e86f7 0x1a4225cc1770971 0x1bec18546918e1a) (w 0xc6e0bb831a8617 0x12d2342c16f0d09 0x1bd434b44b582de 0x1a6638486988d2f)) (q (w 0x1a7a361c6ff0d39 0x1c4c351469f8e2e 0x1ab638186ac8d47 0x1ad2359c70b0d65) (w 0x1c1435b46b58dae 0x1b7e37b86de8d6f 0x1f6200cc6bb0031 0x60446f46bb82be)))) (q (q (q (w 0x1c7629084d28dfb 0xa4a39ac181098d 0x214a3a6c1810ffe 0x1db23a8c28104fe) (w 0x1efc0068013002e 0x1d6646e82928eab 0x1d762a6822b0bed 0x1cfa3b1c289054d)) (q (w 0x1cfa3b2c737066e 0xc1a3b4c7450aaa 0x664153477184c6 0x1d763ae85f28fb3) (w 0x17da40fc06f03b1 0xc7420848dd88ea 0x21ee0ab887a91bf 0x248e47c859d106d))) (q (q (w 0x13d4492c5530c01 0x21ca493c5af0b9a 0x1984192487382ae 0x130425f864f0306) (w 0x24a649081408cc3 0x214a495c3d306bd 0x1872429c1b1036e 0x11f4414492d81e6)) (q (w 0xf241e78368925f 0x11362ea844c9263 0xaa42a685b30bf1 0x50449080890116) (w 0x24d6292857a9267 0x24de28885130af9 0x24e60b5816903a5 0x1764248840510cd)))))) (q (q (q (q (q (w 0x24ee08480c890cf 0x3640948289080e 0x19d4352853a880f 0x1a403086248a77) (w 0xa0c07982b08d4b 0x6cc0d783af0c4a 0x7640eb818302fa 0x24fe14282b0927b)) (q (w 0x1a9449e494181e6 0x114c41346a59282 0x15fa49ec4a70b02 0x168c15849438aa6) (w 0x251e2ed85f6928b 0xbae17581fb0cb9 0x1044499822d0fb5 0x11d407685f90282))) (q (q (w 0x5442b881cb0b66 0x2484154465d87fe 0x197423a80ed0282 0x24ca32ec1510396) (w 0x1f6e363847501da 0x72c0a881550cba 0x60c192465d8ae2 0x1172192c4bf0982)) (q (w 0xcba499c64f0d1a 0x16cc1ca82a90076 0x3b42fb85fb0822 0x125c30a83ff08ea) (w 0x6d427049498ae2 0xc2a4a6c4b31297 0x254606e894f81de 0xf643ed815f0d8d)))) (q (q (q (w 0x72c24b8615127a 0x197632e89490ae2 0x1f6e24984910ea9 0x24f6259855509b9) (w 0x25260ec84bd0b01 0x254e03a83d306be 0x2da32ec2f70cb9 0x16741574955810e)) (q (w 0x25660d982b292af 0x256e04b8089015d 0x5a40b784c10e0d 0x257e1d6857a92bb) (w 0x2162496c0f71259 0x46c253831d0196 0x216603a83d306be 0x12fa32ec25f0cb9))) (q (q (w 0x1d5c3b789618a46 0x1f024b1c30d0626 0x259628885170bce 0x19824b3c5cf11f1) (w 0xcba330c5990ba2 0xdc19749698116 0x5042088397006f 0x145c2f2496b81da)) (q (w 0x216642c877692db 0x25be3d689530f05 0x19842f284990fa9 0x254c2c083c9079e) (w 0x16921e4c9370a46 0x174c2f446618506 0xf240ab885892a7 0x258c1ff825f12de))))) (q (q (q (q (w 0x26405a48598cba 0xaa42dc896a8133 0xf224b7c1411242 0x21643c3879304be) (w 0x1db21e4c65d12c6 0x180232ec1090216 0xb141554859846a 0x193c350853892c7)) (q (w 0x144410a838312e3 0x25c6288897092e7 0x255c42c4975842a 0x193c33f49778466) (w 0xc924bcc3dd0cff 0x1a0433186530626 0x734157497b87ba 0x25f625f84c70b42))) (q (q (w 0xaba4bfc2150a71 0x186c0e689818506 0xc3418986a1098a 0x14444b885390df2) (w 0x185c31580d29307 0x25ec28a8324930b 0x1a04331868712fe 0x73c159432587ba)) (q (w 0xa408d43dd8232 0xc3c186861e8cc7 0x25cc1bf897c8d0f 0x1302192c74b064a) (w 0x5e41b4897b8a2a 0xb6c19189630c4a 0x3dc4ae830312fa 0x4644b980cb0172)))) (q (q (q (w 0x1d41e586870236 0xf240e5810d064a 0x128c12e847d0746 0x1802192c157094e) (w 0x1684270495d8ac6 0x25fe11982b492fb 0x18ca4b6c51112d9 0x154c2c987670e22)) (q (w 0x93416f86110c02 0x84c2e788590bc2 0x11f42f285210a5e 0xf2424b85cf106a) (w 0x129c1d183c312da 0x25b610985ea8e23 0x187a4c3c2df12a5 0x22842f24989868a))) (q (q (w 0x1c42450c52f06fe 0x258a192c32502ae 0x55c251471182f2 0x1382192c3251317) (w 0x8cc475498d8092 0x12cc260498f846a 0xe9c1d684dc9323 0x198e03486629327)) (q (w 0x46c08c80b90c49 0x26324cac1d10306 0x12cc25f498d808e 0xe141c484c6932f) (w 0xaa42d985f69333 0x25d61c489749337 0x145432986a912b9 0x266426089910b32)))))))) (q (q (q (q (q (q (q (w 0x32c16288ca92bb 0x7440e6811b055e 0x25d44ae88cb82f2 0x72c08684410906) (w 0x93c0ab83250792 0x145c28985fe933b 0x268616d8302933f 0x55c0e5810d1195)) (q (w 0x268e49789749197 0x13044d2c5990c05 0xe9430249a39346 0x267425288cb1346) (w 0x232e0ab83250792 0x12fa4cec5d70c05 0xc4c1b083671306 0x9544658365061a))) (q (q (w 0x12fa1b2c3c9049e 0x12cc4c643678712 0x260e1ff84109197 0x14842f949a3863a) (w 0x12941d285fe934f 0x14444bd49a98906 0x14c410985e692f7 0x2e407b89849357)) (q (w 0x7440c181190236 0x25742f1830283a3 0xa3c0ab89a903a2 0x7462e7885908aa) (w 0x237a4aec6870e95 0x5bc26283ff01da 0xf141ae416982d2 0x25740b481d082df)))) (q (q (q (w 0x2e44c2416988a6 0x26b601d831483a3 0xf24192816906c9 0x49e31a812682d3) (w 0x26aa192c3d506bd 0x7521b2c53110c6 0x9c1a283c9836a 0x19dc02481d10cda)) (q (w 0x127c1e281190236 0x1ddc03a835f06b6 0x11540768983063a 0x1c1c3d2828f08ae) (w 0x127e22981690eae 0xffc17b815f12d5 0x114c12e86cb0c6b 0x26ae03088b290c7))) (q (q (w 0x5a424f88630f59 0xd6c3318326893f 0x1ddc19880750796 0x752331c3ff0852) (w 0x46c0da8863804e 0x18842e080690f46 0x1c1c07880f30cc6 0x1882331c9ab0eae)) (q (w 0xf7408c828500d2 0xebc32a86690cc6 0x26ac3ab87070f4a 0x1eb423a863487bb) (w 0x55c1ee830305be 0x9743658255049e 0x55c25184a708f2 0x5c009869887bb))))) (q (q (q (q (w 0x127c1ee4635801a 0x8544b6416982d2 0x60c03481d887bb 0x5a60b48306893f) (w 0x46408d804703a1 0x762331c93903ae 0x11e43ea466982f2 0x76406587108e0f)) (q (w 0xffc07684108e23 0x5a60ab81689273 0x26b2494c92912c5 0x127c331496d82e2) (w 0x26b624186028cc7 0xf24d7c5d70c01 0xf9c05949b18726 0xd1c1e049b3813a))) (q (q (w 0x124c04e83e70aca 0x26de3588562936b 0x125c4dcc10d087d 0xb7c181416982d2) (w 0x93c12a86549377 0x3b417b8962937b 0x270623a8792937f 0x5c00680130d59)) (q (w 0x3b44b749c38f1a 0x271e24c835e938b 0xc744e4c07506bd 0x271e03a89c69397) (w 0x954319852f0bc9 0x120c23e8307049e 0x10a24e6c9870b9e 0x267431949cf87fe)))) (q (q (q (w 0x274e2ed85f893a3 0xd6a4eac8470561 0x12cc26249d78646 0x13ac123820e93b3) (w 0x15142d785db09e2 0x5a24edc5fb0bee 0x159c27949dd885a 0x278618e835a93bf)) (q (w 0x19d24f1c00d065d 0x27324f2c48308fa 0x26540ea49c7938e 0x19da352c6a51356) (w 0x19da4cac48308fa 0x22b44e6c3c5125e 0xc8c18f892d132a 0xf2c1af49e7856a))) (q (q (w 0xda24f3c9e713d3 0x120c23e89e70d4a 0x24b408c46a59092 0x27ae1e284a493cf) (w 0x279c4ca892f0cee 0x26224f3c323063e 0x27a424189950cda 0x1a940d989e7036a)) (q (w 0x16542a986049313 0x129a4f4c307049a 0x5c415149ed87a2 0x114c48749ef82ea) (w 0x27ce07682a893e3 0xdea4fac2e70611 0xc6c18b817510e2 0x13ac12388be90e3)))))) (q (q (q (q (q (w 0x7342be49f789e2 0x5024fcc4c111d6 0x97c42f49fb8116 0x9ac04d80b290bf) (w 0x3b445182a493fb 0x173c4e3860293ff 0x1d3c38089e702ae 0x1dcc03a81570f16)) (q (w 0x27a24e3c9dd0f0e 0x1c044c484a50786 0x1e1c03a878b0e9e 0x271c3c9860702ae) (w 0x26264ee877302d2 0x13f43c481b50d49 0x1d3c38081691312 0x1dcc03a81570f16))) (q (q (w 0x198a0b4c9dd0f0e 0x1d40b4878f04be 0x1e1c3a7828f0ee6 0x27e20b4c9dd02ae) (w 0xc92331c4b30aaa 0xe9c252432580e2 0xc1a352c3c506b2 0x14bc25f4701931e)) (q (w 0x111c2d24989863e 0x271e1ca832e931f 0x12924eec33506b1 0x12c1a049939326) (w 0x27a60dc82ae93cf 0x24b44fcc1bb0565 0x280632a86510c42 0x280e1d283a109b9)))) (q (q (q (w 0xc4c25f49939326 0xd643a54a05861a 0x2ca503c30f061a 0x1842016c0b5005a) (w 0x8640c64a09892e 0x283607f81bc9417 0x17ca507c4cb0821 0x14f42f94a118c16)) (q (w 0x241e02689069427 0x137250ac521097d 0x13422abc557066a 0x10042084a179216) (w 0x15040d084ce9433 0x28762de85ca9437 0x172a50fc523121d 0x13b2510c5bd09fa))) (q (q (w 0x133a0e3c4eb038e 0x140c2e54a23896e 0x37c03e8122944b 0x13e425b84cc944f) (w 0x28ae3038a249453 0x16f427c84b7038d 0x16f427c85ca945b 0x28c62ad85fe945f)) (q (w 0xccc1d5c3ab0761 0x1fc451543b18ab6 0xf7418447f18a7a 0xc3c30c43dd85ce) (w 0x12dc2dd4a2b8622 0x248e17289229467 0xaac152828912d9 0x28de0ab8114946b))))) (q (q (q (q (w 0x1d3a51aca350821 0x9f42d24a399456 0x173c51dc3130622 0x28fe30c86dc947b) (w 0xc44520c5cf0b49 0x10ac51c4a438626 0xc34187889c948b 0x3ac185489d8e96)) (q (w 0x26842fc4a47818e 0x14f425f87569493 0x292e189830d0a42 0xfbc2584a4d9492) (w 0x148c5024a4f8c16 0x294644e8766940b 0x293644e8a4d0ecd 0x294e15b819b0555))) (q (q (w 0x2956188830f1079 0xc4452bc2c90cc1 0x10bc3a74a598626 0x1d4c52eca5514b7) (w 0x76c2764a5f8872 0xc34187835a94c3 0xc4c187894a94c7 0x25764ae871a9297)) (q (w 0x1d5c189830d0989 0x299e30c874e94cb 0xc4c18885cd0b49 0x16dc28288a494d3) (w 0x21cc15489630ece 0x114c09a87530e96 0x1b7419689830856 0x170c094830b0346)))) (q (q (q (w 0x4d636e8a2b0e9e 0x31e09a80c7129d 0x148438d850509a9 0x21cc2f586870ece) (w 0x10ac22987530e96 0xa4c19681791306 0xb9452381290616 0x1d3c063873304fa)) (q (w 0x2902063c6dd1456 0xc4c188873304fa 0x1741398954826b 0xf541ad86c1111e) (w 0x1c6c503874b0786 0xc3c522875302d2 0x28143b38a2b061a 0x1b7409a80c70eae))) (q (q (w 0xc2a063c76f14be 0x2992063c0c70252 0x1d3a09ac1790336 0x664162488f8856) (w 0x1b724a7c2a50552 0xbaa4aaca5f148a 0x25dc141827d0426 0x173418385a50606)) (q (w 0x1be41888475149a 0x28162f083130ebe 0x28124a7c951129d 0x25543a98a0582ae) (w 0x31e52f86dd018e 0xc44187842d14cd 0x290421d86dc9483 0x31e063876b1483))))))) (q (q (q (q (q (q (w 0x29160b180830245 0x252e3ad894b0e35 0x1372523c25d060d 0x7ba526c75b0aa6) (w 0x10a252fc05d04e6 0x14f42674a658216 0x29ae2e787e294cf 0x2112536c2a1099d)) (q (w 0x9cc2ca4a6f836a 0xf4c2a986c10ece 0xd6426e83c307aa 0x29c6189830d061e) (w 0x1f52539c0fb0231 0x13843ad4a758902 0x9f45348a4894ef 0x296410982eb1496))) (q (q (w 0x1be4183830312ee 0x1be623a85e10ebe 0x18523afc3490851 0x55c24b86110df2) (w 0x295452d86dd1482 0x12e413d85ba8df3 0x1c6c53885051486 0x2274343875b0ece)) (q (w 0x1d84214874b069a 0x12e6515874f07fe 0x1d2c16281e714e1 0xb6c07682a50552) (w 0x16b42e0875b0606 0x28f43998a2b0e9e 0x1be452e86dd02ae 0xb5c2ef46879482)))) (q (q (q (w 0x42c38386870972 0x1dbc0968a2b0e9e 0x1be452e86dd018e 0x297450286dc818f) (w 0x10e43a940c7818e 0xc441878a3f018e 0x31e0638753111e 0x252a16bc46b0961)) (q (w 0x153a25cc4f70a0a 0x12dc26845df845a 0x1be6173888c8d0f 0x1372383c0fb0fd5) (w 0x153a3adc313061e 0x15543ad488d8456 0x227612f857e8eb7 0xa9a4a5c1b51095))) (q (q (w 0x22c05b4a05881e 0xbdc4094a2b87da 0x9ec4d0894e947b 0x25543a98157021a) (w 0xbdc3b74a3f9482 0x28fc086894f1486 0x26843e6494f9482 0x25543a9815714ab)) (q (w 0x1dba525ca4b0b66 0x28fc4a78a4b1486 0xc2c144893a929f 0xffc0638951129e) (w 0x4d609a895c818f 0x165c2c984ff1499 0x1a9c29c85e11412 0x8640c682730c86))))) (q (q (q (q (w 0x131429083c30d82 0x1d5c25f8a07064a 0xc4c1868005061e 0x29044aa875306c2) (w 0x1d2c0e5828f0ae2 0x6b40e18a76800b 0x174360827303de 0x1425c8a63064a)) (q (w 0xc4c186830f0e96 0x4d406389550ea6 0x2952002ca3912ba 0x1dba063c5cd0a7a) (w 0x28ec0ab80c70b9e 0x1439989550ea6 0x11d450a8a48818f 0x31c3ab85cf0ede))) (q (q (w 0x17340ab8313061a 0x1ccc4aa87531476 0x25543a98a51000a 0x31e2b4858e800b) (w 0x16002842f0db9 0x1d3a09ac8bf09d9 0xc3c1888005107a 0x204a002c9550ea6)) (q (w 0x181c2e5430d8c16 0x12e6172874c86c3 0xa9a321c4fd06c1 0x1842360c19b01ae) (w 0x103c26846dd8bc2 0x1fa63f482b2881f 0xa8a49dc2430ad9 0x163a4a7c19b050e)))) (q (q (q (w 0x17ec178856704d2 0x70413481f292a3 0x13bc2e088b492ab 0x11041b4495d89da) (w 0xec0d24a078712 0x28e62668223142b 0x204c2f985af099e 0xa9a51dc6070a7a)) (q (w 0xbc44e94a3f81da 0x5c35a49d3841e 0x2906376800d0026 0x290e20180dd0c4d) (w 0x83a524c0fb1059 0x1d4414a4a4b859a 0xa4c10c85ea8ea3 0x120441645eb85d2))) (q (q (w 0x1f6607787d8949b 0x1aaa528c5210981 0x1ff420e4a598cda 0x29762dc82a694b7) (w 0x17e2531c1a11161 0xe1c1ac4a6985b6 0x29de339867a94e3 0x5ae0b5816d055d)) (q (w 0x189a0b6c4810c05 0x291253cc4030252 0x7044ef4a45856e 0x29ee1de88b493bf) (w 0x3ec3f44a7d89da 0x209e16d882694ff 0x2a061ce822d0a99 0x2372443c337110d)))))) (q (q (q (q (q (w 0x102c5144a8385b6 0x2a1e2d88410950b 0x20c544c26711c5 0x2a361c0845c9517) (w 0x20f24c5c4811315 0x2a3e4d483a10b36 0x15ba548c3c30949 0xede2c78597076e)) (q (w 0x1a1225ac3130969 0xe742ef46858626 0x71e2de81c68bbf 0x1fc2549c5bd1465) (w 0x13fc4aa47f18c0e 0x281e2888a0692ab 0x277a360c2b70d81 0x15e44b949df89fe))) (q (q (w 0x14ee288853a8af3 0xd92493c5a7124d 0x121c1d843658422 0x254627f89508763) (w 0x13be27785a909e5 0x28ea279c2890d81 0xe0445046c18a06 0xec61e383b09143)) (q (w 0x21b24b9c181101d 0x11bc51e486d8966 0x266c2d88a0e9477 0xbdc23a85f70bf6) (w 0xec4e34a0f81da 0x266c2fd85b10822 0x11d407682f71032 0x28f654081409033)))) (q (q (q (w 0x62c14b4a818bf6 0x6dc03081d4952b 0x24840b08140836f 0xd862848360952f) (w 0x246254cc3950bf5 0x6d43f44a9b836a 0xfec07a841e953b 0xaba550c337153f)) (q (w 0x227c26f4aa3858e 0x1372552c235113f 0x2aa62598aa7866e 0x106c1ac83f711bd) (w 0x2ab607d81169557 0x17ea31ac7a70c69 0x23f217ac54505ea 0xcdc20f48fd856e))) (q (q (w 0x3f414282b2955f 0x64610881909563 0x2ace08281030d6d 0x17e255ac02906bd) (w 0x11b42584ab788de 0x8cc11c857e88db 0x28c62cd8a309573 0x15ec2bf82150a75)) (q (w 0x19ee223867a9577 0x292a55ec2e70bd1 0x4ec09e82490452 0x402114c14d1016) (w 0x92615882af008e 0x13041c385270c65 0x17fa405c16b098a 0x1802525c5d5090a))))) (q (q (q (q (w 0x19c41a14abf8fce 0x121424386328ce3 0x16d42084ac182d6 0x12941c084a29587) (w 0x23be0b588ee958b 0x185a429c16b10a5 0x5ac003461782d6 0x18960b58624800f)) (q (w 0x188230ec16b0c39 0x5ac32a462182d6 0xebe0b583ae8cab 0x186a328c16b0ca1) (w 0x5ac326461b82d6 0x7ee0b581fa8c9b 0x18ca4e8c16b13a1 0x5ac4de463382d6))) (q (q (w 0xbae0b582ea937b 0x7424c2c16b1309 0x5ac49641d182d6 0x28060b58a00925b) (w 0x18ca0b5c16b0ea1 0x173446e4751878a 0x1bc4217879091bb 0x10b421d86e2958f)) (q (w 0x6f2563cac71593 0x1a3a565c6210c92 0x1952347ca8d0ce6 0x18743554a8d8c42) (w 0x20f41d483390ac6 0x9643194acd8f96 0x1e1c0c0872084b3 0x1e0c1ea86d4959f)))) (q (q (q (w 0x63c310864095a3 0x2b4e24386048c83 0x181256ac3d30afd 0x4c35b4ad78902) (w 0x2b663cd8017001a 0x290256dc62506d1 0xd62233c47708ce 0x2a6223bc3c50666)) (q (w 0x60414b43938726 0x7cc01881ec9533 0x2b762d985f28063 0x2b7e116822b0281) (w 0x13bc44cc1731131 0x193c346845895c3 0xa54013864095c7 0xe8c2bd46418526))) (q (q (w 0x106a572c55b0bfe 0xa4a573c4870666 0x11ec33b4ae9830e 0x8d42b14aeb88fe) (w 0x2bbe077841095db 0x76247dc1ad11f5 0x147c2fa4af18302 0x23ec4664af38a32)) (q (w 0x23ee28e851b110a 0x298257ac04f1169 0x298628e851b03ca 0x2bde276805909d5) (w 0x2ab257cc51d0a36 0x3843764afb80ea 0x29961a68a6495fb 0x1f0a57fc1b5055d))))))))) (q (q (q (q (q (q (q (q (w 0x23a41af4b0195e6 0x2c160da81d69607 0x7641af817911d1 0xf6a474c51d0a32) (w 0x120424383830cfe 0x245452d857f1496 0x2c1e3b0850f0aaa 0x1df2584c52b0c65)) (q (w 0x23c43dd4b0b95aa 0x2c36234879a91e3 0x29fa587c33109dd 0x6b42e0878d0902) (w 0x147428d84ef09d6 0x19c6312867094ff 0x1f0a474c07511d1 0x1f343e14b118be6))) (q (q (w 0x146428f85f29627 0x133c50a84cc962b 0x2c5e0ed84ce942b 0x48a58cc0bf0b49) (w 0xcb42694b1b81be 0x2c7e07e841c963b 0x2be62768af9117d 0xc1c23c815110dd)) (q (w 0x22fc3ea805500a2 0x182c3e1824d09de 0x146c28c83ef0b1a 0x824101827504ee) (w 0x15c029886e9643 0x8242e088b500af 0x12a42578af906ea 0x146c1f7858d1642)))) (q (q (q (w 0x9d413b851d0a32 0x2132254c2090406 0x22fc24a805500a2 0x13ac27785c105fa) (w 0xde41ba820d0a36 0x80c13a84a90a3a 0x57c02b40518412 0x120452440558412)) (q (w 0x15602a895c895f 0x104c4258495035a 0x14741bc83750a36 0x80c13a84a90f36) (w 0x4d213ac20900a2 0x9d43c685c1069a 0x14428e82090a36 0xb6c1728b0080a3))) (q (q (w 0x9d61268300826b 0x1204376842f0f19 0xb5c3cd84a982ae 0x1f54183847902a2) (w 0x9d416d8af30f86 0x9dc02885890b16 0x14612682090406 0x1e6c12684a9060d)) (q (w 0x162e3e783008953 0x160422985231621 0x1eec1e986150942 0x13ec27f877d0f4e) (w 0x93428c851f0a02 0x1f3e254879b00a2 0x8243d38801099d 0x200628e8519041a))))) (q (q (q (q (w 0x1b3c1ba805509dd 0x146c3e7830702b2 0x1563cd824d0a3a 0x1543e7c1ad1091) (w 0x9ec15140558952 0xc0415782db0953 0x9340d681df03b6 0x251430c484b80a2)) (q (w 0x15c4ae461981f6 0x212c277830702a2 0x14741ba82090a36 0x2adc3e1484b849a) (w 0xc0416d884d85ca 0x1d0c12685190a3e 0x2c4a425c0551096 0xb6c28c851f05ca))) (q (q (w 0xd3430c878c92bb 0x36407083170dda 0xaac198870f0fa6 0x298427a895d0e86) (w 0x7ac0f0851d0a36 0x144425830105b6 0x21343a1470f849a 0x1c3c0f285ad0546)) (q (w 0x212c0f5830105b6 0x14412685190a3e 0x195c3c6405580aa 0xcc402a8479069a) (w 0x191410b864c83cb 0x16642ea81bd1016 0x180c023855b0aba 0x2754180899d0c0a)))) (q (q (q (w 0x9343b0850f1092 0x15423c81cb09ae 0x13fc3dd84fb0f4e 0x11e4424405180a2) (w 0x147427681ad00aa 0x22d402885c10a36 0x13ba0f2c37503ca 0x11e43e7851b00a2)) (q (w 0x2ba2028c1e500aa 0x9cc367405585c6 0x29ac48241e58f76 0x1b3c13987bb0c2a) (w 0x146428f879b02b2 0x195e02887b10b86 0x86c50189e90c65 0x16742cc85d50706))) (q (q (w 0x1f8c48a857f135e 0x9343b0850f0aaa 0x1d0a387c0510f62 0x2adc47e87c305ca) (w 0x9cc36781530dda 0xb6c32b870f0f76 0x146428f8301060e 0x2c1a32bc5ad049a)) (q (w 0x166455384dd0832 0x1eec2aa87e30c0a 0x1ec412686cf04e6 0xb6c47e47cf80a2) (w 0x9344ae83009017 0x213620c82b49097 0x1bb430c83370ef9 0x202e02887b11016)))))) (q (q (q (q (q (w 0x7c247ec0270319 0x1bb415b8123053e 0xac40a880f101f6 0x202c13d824d060e) (w 0x212c3a1878d04ea 0x1ec55686ec853f 0xbc155865f0196 0xa7c02e81e903c6)) (q (w 0x9d416d880b0512 0xa7e42587430f1a 0x202e10b821b0981 0xadc07081070245) (w 0x9cc36781530dda 0xc1c0a8870f0f76 0x9341808743049a 0x1b3a14fc29f1096))) (q (q (w 0x197c376807902a6 0xbc15580d901c2 0x78c180830705b6 0x212c3a1829f03d2) (w 0xb8c1d741e3849a 0x1f5c3e541e985ba 0x212e24088ac853f 0x2c12482c157060d)) (q (w 0x25f41574a4980ea 0x1c403497d836a 0xabc032806d050a 0x29240da8b05056a) (w 0x1cac3be87610826 0x9340f180510f62 0x292619b897c900f 0x1ec43be88070f1a)))) (q (q (q (w 0x78e0f1872b00a2 0x167e19f80ff0b3d 0x2bfa403c95d0611 0x1d0c07082a904f6) (w 0xb6c57987c305ca 0x1443d8824d0602 0x1444a687b094c3 0xcdc28187a70e56)) (q (w 0x82410182770efa 0x253602887b103c6 0x2534574c42d0f19 0x10c456a879a929b) (w 0x1eec2aa877d049a 0x1ec40f1894d0a12 0x2a9c3be443180a2 0x155428387a70966))) (q (q (w 0x78c4a685090f76 0x1e324a6c0510f62 0xc1a218c94d0862 0x8241a8805702a2) (w 0x15e028824d06ea 0x273a4a6c2db0601 0x20ac3dd405780ae 0x22540ac86cf04e6)) (q (w 0x1ec423c848d0f36 0x195c3df49cf80a2 0x15e4e780570862 0xb6c3a181790951) (w 0xc041578a6f03a6 0x15c39581b5049a 0xad202bc0510f62 0x54c0f244a9836a))))) (q (q (q (q (w 0x1cac18083070e1e 0x3c408386ed0952 0x1443d8824d00ae 0x74c0bc8a6080af) (w 0x1cac13b81b50b12 0x80c02b81eb058a 0x1ec40f1824d0412 0x76202bc43100a2)) (q (w 0x1f3c3c641e580ea 0x9e4054827700ae 0x21220f5c2030412 0x9de0da897d109a) (w 0x1e3402887b10e56 0x2b043ea427980ae 0x17d43e182df1312 0x158413a82db1016))) (q (q (w 0x1df43d384b31552 0x143c28f85890a0a 0x1443d887610a32 0x78c13c80570f1a) (w 0x78458b405783d6 0x78e02b851d0a32 0x82448c87a70392 0x1ec43be8057035a)) (q (w 0x10ac3c641eb80a2 0x21a20f5c1eb04f3 0x1634253861108a6 0x1b3c1f983d502b2) (w 0x23ac2aa87bb04e6 0x147c0f081e30f4e 0x14641ba836f0a36 0x170c02b81ad049a)))) (q (q (q (w 0x1ec43be81eb0f36 0x14410481c900a2 0xebc35841e180ae 0x22540ab8afc8863) (w 0xaba0f5c1eb0f36 0xa9c13d84a9835a 0x15c0ed81df03d6 0x78421d87be83b7)) (q (w 0x7ae148830883bf 0x1d0c12681350601 0x55c403413583b6 0x1d0c0ef86ed049a) (w 0x183447841db83b6 0x78c3d381db0f36 0x1efc0d680510f62 0x4d609a805703c2))) (q (q (w 0x14402b82090391 0x16f457c4051826a 0x1ec40e3879a80af 0x1cac3a18a6f08de) (w 0x147428d82bd0576 0x1f0c4d08af2826b 0x1bb40ab8b0c8393 0x1f0c2f981c9026a)) (q (w 0x15a09ac5190a3e 0x15e28e82090a36 0xaf4376870715d1 0x1ec20e4c2b90e86) (w 0x4d40e4805714d6 0x146c028858f0f76 0x173c2f340578a32 0x155407d88e0826b))))))) (q (q (q (q (q (q (w 0x1df43c681c9866e 0x28742e587b10b7e 0x146c028858f0f76 0x10ec37680570a32) (w 0x71c41587b080af 0x181c3dd851d0a36 0x15c304879b0902 0x1f543e141db95d2)) (q (w 0x10d43c6848103b6 0x77c21e879a83bf 0x16442408a9083bf 0x1e6c309878d02ae) (w 0x146428d8437085a 0x1bb40ed805700a2 0xb94430405783be 0x77e0bc829883b7))) (q (q (w 0x21420f0c3371279 0x78457441e387a6 0x1e9c28487bb0efa 0x15c28087b10a0e) (w 0x2a6c3c642918e56 0x13f43d8877d0522 0x1eec02b85030f4e 0xc8c2624057885a)) (q (w 0xf4c42541838306 0x12ec0c0874302d2 0x97c3be807503b2 0x10d458187a6886b) (w 0x146403a81d902f2 0xf4c148825f0a3a 0x1bb202bc0570efa 0x18ca02bc0570876)))) (q (q (q (w 0x1e6a148c5270a4a 0xc1a02bc057086e 0xfbc367825d02a6 0x162612f8300886b) (w 0x24b22c6c0fb04f1 0xe40d2460d80d6 0x19dc22a84a08caf 0x1c3e3b0850f132a)) (q (w 0x187408b82851631 0x1efe1af8323125a 0xa0408b80c50b49 0xd7c191861d019a) (w 0x131450584be8f9f 0x18fc3df806b06a6 0x1d8419d83350e1e 0xd4e25989890b9e))) (q (q (w 0x33417082e910a5 0x75414b82930036 0x143c1018179034a 0x1c3e3a1872b0ec2) (w 0x17fa3dfc27f0525 0x742403c4830abe 0x1784504484b8052 0x12b42c8484d80ae)) (q (w 0x214602885190a36 0x1c408c88cb0f9d 0x1944326865b04ca 0x143c4dd830910b2) (w 0x179c29884b30ec2 0x5aa3e7c5cf05ca 0x158403580630226 0x1e3419b8aa906ba))))) (q (q (q (q (w 0x1d8428787cf0856 0xb942e785e70a62 0x110422187ca8227 0x280c2158ae30f1a) (w 0x143c17288350226 0x12cc4c4879b0ec2 0x110e2c681188227 0x25042b083651519)) (q (w 0x1d84287891d060e 0x110c03580631376 0x18c2428ada86cb 0xd74555855f00d6) (w 0x1e3419b8aa11552 0x143c23580ed0856 0x1d0c25989890ec2 0x1e9c1b2879a8887))) (q (q (w 0xfe4242841a8b1b 0x10ac3c68869866e 0x54c1ef86810ca6 0x44c2218a030b1a) (w 0x1ec43d384b31312 0x72c42884ff0a0a 0x1eec3cd87610a1e 0x110e30d86a08227)) (q (w 0xe2410a853710b2 0x143c41a85e70612 0xd6a2c6c9bb0b9e 0x214c014891d09b6) (w 0x1d0c4b1817903aa 0x163416d82e505ce 0x46408d80b90196 0x15c3b0850f1376)))) (q (q (q (w 0x12ec376872b00ea 0x9fc12a88528b1b 0x1c3c0ea81d90036 0xc742698179034a) (w 0x1e3419b8aa106b6 0x143c101828f0856 0x1d43b0851d0a32 0x136c0ea42038e56)) (q (w 0xc74269891d02f2 0x147428c888506be 0x2b8c41a470f80ea 0x106c17f848510a3) (w 0x5e41fb81d915ce 0xc741bf84d30822 0x10ac3c6833706b6 0x1d0c38780ed08d6))) (q (q (w 0x135c285858d0406 0x15c3b0851d0a1e 0x1cac21a859100ea 0x1eec02886ed0f36) (w 0x26f2101c5190a36 0x22ec18480470c42 0x1d8428782e5069e 0x1d408d81190172)) (q (w 0x12419189848a17 0x1d43b0888506be 0x26f4466458d8172 0xd1427a866f035a) (w 0x143c28d84130b82 0x1c3e19887b10a3a 0x5f60be825503b1 0x1c3c30184190f19)))))) (q (q (q (q (q (w 0x2612387c0490742 0xc8c215878d01f2 0x142c2c6870f0c3e 0x26ec08c811b0172) (w 0x13dc3d385cf0ec2 0x14421a85910f62 0x1d428c851b0f76 0x1f54560878c8a17)) (q (w 0x266413f88590856 0x60441a829303b2 0x173c3b0850f05ca 0x20d22c6c07502fa) (w 0x12144668ae305fe 0xccc27a8603035a 0x10ac208878d0b56 0xc7418f80ed08d6))) (q (q (w 0x143c442835f0662 0x1d42e787610a3a 0x1e9c285858d0e86 0x1442c887b109ee) (w 0x1eec21a85190a36 0x121433f451d8f36 0x1d84287860307be 0xe941d185fe8b1b)) (q (w 0x2284215878d0b1a 0x1e9c28581530a3a 0x164410187b109ee 0x173c089872b086a) (w 0x146428d884d0f36 0x1df437687bb00a2 0x1e6c1f786ce8227 0x164a101c15702a6)))) (q (q (q (w 0x14428c851b086a 0x115c1d38676886b 0x1e6c25384a508aa 0x2e4014861d086a) (w 0xd7c08c811b0092 0x143c3be888500ea 0x164c10183c30ec2 0x10d602885190a36)) (q (w 0x1ec43be820306c9 0x1cac28287a709fe 0x1442c78593086a 0xd963dd85190a36) (w 0x24e418e835306b1 0x1f3c24087430f1a 0x1e6c2538453094a 0x1df43d887a706ca))) (q (q (w 0x10d439584ff0a0a 0x163c2c983c30406 0x14428c851b0226 0x2952089c6ed0f76) (w 0x129a1a9c5190a3e 0xd961e5835f070a 0xd4e376815706a5 0x44c3e1860b0f36)) (q (w 0x291c36744358f76 0x164c101872b07de 0x14428c851b086a 0x2c52285c6ed0f76) (w 0x142c3cd84a708a6 0x10d42c983c30406 0x1eec02885190a36 0x10d608987c30dda))))) (q (q (q (q (w 0x187419180270989 0x46408d88cb0172 0x24b2262c4b30ec2 0xbdc3e6450b8ec2) (w 0x142c08a80cd0e86 0x131403580630c3a 0x1464287851f132a 0xd9c25344c58ec2)) (q (w 0x180a1b3c3cb063e 0x24cc2518445888a 0xd9c262850b8946 0x1d8428784b31326) (w 0xc0a262c1570f86 0x1414400874312ba 0x1c32d451d8f4e 0x1636132806b00c6))) (q (q (w 0xcc44bb821306ba 0x2a418383031282 0x16441e183f314fe 0x147426287b109fe) (w 0xdd41b7851b0efa 0x72c02887610a32 0x1f0c305879b02ae 0xcdc13c436f8f76)) (q (w 0xfbc367807106ba 0x114c2f943f38786 0x1ec41f9879b094e 0x13fc1e182030efa) (w 0x10d41b7858f0b26 0x147c3dd81130f86 0x1bb402885190a36 0xe84518841a80a3)))) (q (q (q (w 0x147c17b8ab68227 0x253455b42038a32 0x97c3cd85190a3e 0x1df21b7c0510e56) (w 0x1e341f9c5c111f6 0x157418082df1582 0x143c2c0857f0a52 0x173c37c825f0ec2)) (q (w 0x247221ac0510dda 0x114c2f284c58ae6 0x11e421a83c30962 0x1440a885cf0faa) (w 0x11e41e182d6886b 0x1ec42aa88e50afe 0x1cac12f8151086a 0x183c18385cf00a2))) (q (q (w 0x15c412f836f0f86 0x15c028872b0f36 0xdbe2208ae285af 0xdba21ac8e90ef9) (w 0x10d43d3436f8702 0x14437685230ae6 0x80e1018742886b 0x146e32881b30c39)) (q (w 0x128c22986151629 0x15c24b80510ae2 0x147637687c302ae 0x15fc2aa83f30f61) (w 0x1df21f9c0510dda 0x12043c683f307a6 0xb5c12f80510a3a 0x2c2a1f9c0510e56)))))))) (q (q (q (q (q (q (q (w 0x247221ac051086a 0x10d602884350aea 0x17943ea849910c9 0xb5c1f985cf086a) (w 0x179216bc72b00a2 0x24c21f9c5d10882 0x10d625184a508aa 0x3d607a80f90c49)) (q (w 0x14762e982e10bcd 0x19422b9c4570c65 0x147c2c5467f8aba 0x6f22c5c7c30a32) (w 0x191442487e7008e 0x18144ce85550c9a 0xb5c0e5850f0c06 0x162c028825304b6))) (q (q (w 0x96c180458b8faa 0x15ea3d3c2e70e1f 0x15ea3d8c57f042a 0x1c1c10147bb8712) (w 0x9e43cd87c30dda 0x80e3e183530f36 0xa0c13cc64d0c89 0x15740258353837a)) (q (w 0x29ac48e82b50562 0x143c2e786f90c32 0x14410182d70396 0x1e3437680fb0dda) (w 0xb5c215879a85af 0x9e613c81bc85af 0x1be443989bb0ae5 0x1bb43b0850f02ae)))) (q (q (q (w 0x11f410185cf00a2 0x1df416b858b0906 0x80c2e786010aba 0x23cc3f1405180a2) (w 0x10e402842038aaa 0x3fc00f861c85af 0xad455881d303ae 0x1aa42b18aed0472)) (q (w 0x1d8428786770ca6 0x48c03d80a68ae7 0xadc1ba8209148a 0x14443780e100a2) (w 0x175c3f140a78412 0xb5e16b879a8b17 0x17d2376c1ad0569 0x1f5418087c305b6))) (q (q (w 0x97c30a85190a3e 0x15c402b82d7092e 0x197a02bc2d70902 0x1b3c00d80970252) (w 0x564003886f029a 0x158c56286a902a2 0x6bc41e83a90ae6 0x21243eb8605125e)) (q (w 0x275407880ff01fa 0x83410482fd04ee 0xdd424b84950ec2 0xb5c240841306f2) (w 0x1b3a02bc72b00ae 0xea4562830704b2 0x8e441e815102c6 0x1f5c302892f014e))))) (q (q (q (q (w 0x26744ea80f11092 0x125402887610a1e 0x104c1bc8375092e 0x29e02b82d70902) (w 0xa4a104c59909bd 0x193400382e3030a 0x8e426d81bd0c8a 0x3fc3eb8605107a)) (q (w 0x9f44ea884501fa 0x12044ce87610a1e 0x1d0c02b81cb05ae 0x20458d4057814e) (w 0x61622b89ec814f 0x342106c0ff0c39 0x167a12cc6170c56 0x73414942d78376))) (q (q (w 0x73613e8301108a 0x15c3c6842f00a1 0x15e0ac8a4680a3 0xdd61d683a30afd) (w 0x107a1bcc1530ee1 0x3d607a8625067e 0x179a19fc3a911ed 0x174c2f344958a62)) (q (w 0x14662bd87b88a1f 0x6460ea819103ad 0x2afc28fc4db0569 0xb8c0c382988a63) (w 0x125617384948ae7 0x24da287c2df0a1d 0x6c4319459f84be 0x7443141b1867a)))) (q (q (q (w 0x7401381d88beb 0x145c28a85a48cbf 0x9f40bd87de8d9f 0x25c02d472b8302) (w 0xcdc33a84b48e87 0x94432844b58666 0xb843df476184ae 0xb6c0ef891e8efb)) (q (w 0xa520efc53d1026 0x1941ad478d94d2 0x16bc266479b8672 0x1f0e27b84cc8f7f) (w 0xd0a3e7c0fd127d 0x12dc3e147df836a 0x83e028820e8f87 0x228a178c05105e1))) (q (q (w 0x14442a480180a2 0xbbe02882ee909b 0x4a006c0510019 0x14400b401380a2) (w 0x214e02889da802f 0x27fa42ac05113c5 0x1444a8486380a2 0x228e02889d2912b)) (q (w 0x2b82114c0510451 0x14444c48e980a2 0x2266081869e80a3 0x1b7a2e9c5d30cc1) (w 0x2b7c2a64661801a 0x1a7a478c5f9073a 0x23c40a048f3802e 0x5c00986b291e3)))))) (q (q (q (q (q (w 0x141450b48fb801a 0x4c330491f8336 0x17c1ae4661802e 0x3400b869680bf) (w 0x24fe043803c926f 0x1a1a4a6c59d0525 0x4c479468789f6 0x84418048f3801a)) (q (w 0x19524a8c2930c82 0x107a4aec2dd05c6 0x5c415349958672 0x22c2a649cf82ea) (w 0x15360a085f90112 0x1a1a4cac0ff1329 0x26c05746878336 0x9a4137820e93a7))) (q (q (w 0x278e095820e93b7 0xbc40a0813d0112 0x16cc0cd854c93db 0x27fe17b82a50556) (w 0x16e0df80a100b5 0x8a2504c2230bf5 0x4c49b4a0b8252 0x285e1298306926f)) (q (w 0x24061788901041d 0x64c04985b31019 0xaac0a082a513fe 0x40c50547d38fa6) (w 0x27fe2ae8600901b 0x1f8a406c0151019 0x8641494a0b8b32 0x18042ba83009463)))) (q (q (q (w 0x173c1728a458bce 0x18045768300948f 0x182c1f184b094ab 0x29a642c830094c3) (w 0x1efa53fc55d0af9 0x1efe50985050a7a 0xa5c14a8217031d 0x2a461c08358831f)) (q (w 0x140453eca7d09e1 0x2b8647684ec95b7 0x7ca574c7650835 0x140450e4af395ea) (w 0x2be60cb88b0943b 0x226a57ec56709d9 0x123c530489b82b2 0x2c061c1835895ff))) (q (q (w 0x284a4adc07912b5 0x14142674b038c16 0x8fc0a74b078a7a 0x2424458820e9617) (w 0x7d411e82ef129e 0x1ec34f41f183e2 0xe542a7494f8102 0x2c462688b0d899e)) (q (w 0x2c4e300855309d9 0x7c60cd882503e1 0x2b2a412c85914fd 0x2c56300806b0aba) (w 0x83a58bc231041d 0xa9415582870326 0x256a58dc8011633 0x6e426f495b84da))))) (q (q (q (q (w 0x14a458445598ab2 0x2c864838ada9613 0x2b2a591cab91595 0x54c3f24b258462) (w 0x20403d831a8fcb 0x13cc28281f1160e 0x14457e4b278336 0x94c53f4b29841e)) (q (w 0x3e4031811694ff 0x226608288989657 0x29a596c55309dd 0xcdc47040a782ba) (w 0x177c0a048e18aaa 0x110e2218536965f 0x2b6a598c12d0275 0xcc45964adb8b7a))) (q (q (w 0x1dc60ac8770965b 0x2cce1368267041d 0x214a59ac2db0281 0x1602429c9df05e2) (w 0x2c1c3894b3785fe 0x5fc3954b3982e2 0x1e5c51787948e57 0x83c2b58a409677)) (q (w 0x29ee53d89f6967b 0x1bf614c88270df9 0x6aa413c921114d 0x166447248a78a7a) (w 0x3400986c29243 0x15141074b3f802e 0x238e13588e29683 0x692097c12f08a1)))) (q (q (q (w 0x6b459644518012 0x288e27b8a229687 0x18ca5a2c62112b9 0x28b43744b478462) (w 0x28525a4c5530aaa 0x211250ac5f30b5e 0x18408c4b4b835e 0x2d360ab889680c3)) (q (w 0x1d762f983910eb9 0x28262a58a091161 0x2572111c22309a5 0x5ec1494b4f84a6) (w 0x37e06f88ae82f7 0x19c2457c1771671 0x273c58d4671861e 0x2c6e15b8b26939f))) (q (q (w 0x12d24f7c9ef1631 0x144458443138626 0xa462888290896b 0x2a92114c15d0451) (w 0xbdc3e94aa58372 0x6c618781b08fa7 0x214a089c3a30225 0xbdc40a430f89fe)) (q (w 0x28d400489c690a7 0x17e42dc84110996 0xaac23a82a50b66 0x20622d9c2f701da) (w 0x57c4ad4819941e 0xc4e28a831292b7 0x190a06ac0d51019 0x29b448145158b7a))))))) (q (q (q (q (q (q (w 0x176c5a046438a7a 0x203617885f70bf6 0x54c481c0710235 0x28d644b872e941f) (w 0x19c62ad85550ce1 0x158a2bec21b0af9 0x17343014a5994b2 0x2c66096814c9613)) (q (w 0x462593c17f052d 0x266a037c06f02a6 0xf94258499b952e 0xbdc237899a952f) (w 0x5044138ab69337 0x182c17b846f147a 0x2c2c43748279336 0x21245a186049337))) (q (q (w 0x288a51ec481107a 0x83a51cc4b71472 0x23a24a3c2ef128e 0x81c2b3895515ea) (w 0x7dc16e864091d3 0x255613d82b08c83 0x1bf2585c1570235 0xa0414b46fd8302)) (q (w 0xa5e20188c68503 0x15cc14c818b02d5 0x97c1e98942918f 0x2a3c2524943945a) (w 0x2d0656a86e09673 0x2d3e1818b4f060d 0x2d4604380eb0281 0x2740a783b50169)))) (q (q (q (w 0x152419484d296a7 0x8fe11f820e96ab 0x2c5a5abc06b1175 0x5044ae812b011a) (w 0x6c0758621027a 0x12dc0ce88a4962f 0x271e4e385f896b3 0x1132463c95d118d)) (q (w 0xc8c3ff444d87f2 0x11323ffc18b152a 0x19d4560845f024a 0x25741e686370d12) (w 0x17e42908a7f0b02 0xb6c17182dd05fe 0x1e43a141258bc2 0x18de13f8294889b))) (q (q (w 0xad43e78b151559 0x1f9c00286190672 0x2c3c30c4b1581f6 0x1bb407d8abf0aa6) (w 0x2c3e27f86ed81f6 0x135c3838b150e8a 0x1c1c39b4b158396 0x2d0c52d4b15962a)) (q (w 0x1b7a3f4c88b0fd2 0x2bec39b488b81b6 0x296e58a87070e32 0xc2240bc0db102d) (w 0x2c5617182990422 0x1fa624080fb0fd1 0x8e4520837d0c65 0x18041a58485090e))))) (q (q (q (q (w 0x17342ec89270c06 0x2d6e0d686eb000a 0x14843778a7f04f1 0x2d6c2fb8ab70c16) (w 0x3f458b872b0d6a 0x205c3f5884501fe 0x1b5c00284d702c2 0xb8c16e82db0dd6)) (q (w 0x17340b64ab788ea 0x1f5c27f8a3c82db 0x17dc5adc4810c2a 0xb6c23a86e502da) (w 0x1bbc1e9886496bb 0x25cc373853d0dc2 0x17e42908b5d0db2 0x11d455b86e502da))) (q (q (w 0x1b6c407883105b6 0x2a545654ab794b6 0x12043eb8a3c96bb 0xacc0258420947b) (w 0x8e45ae442181fe 0x1fac42287cf01fe 0x1b9c13e800509ae 0x18142a98a2d16bb)) (q (w 0x1b9a5afc1cb0902 0x172c27c8a999532 0x9f45af86d9057e 0x2adc21b86e50b7a) (w 0x2d722e5ca5b0db6 0x72c24086051692 0x21125aec6ef0dca 0x2a62506c7eb141a)))) (q (q (q (w 0x1b6413e86051692 0x172c30386ef16ba 0x10dc37284810db6 0x18722e5ca5b156e) (w 0x17345894a5b80da 0x22d254cc5a70b5e 0x13c427683bd0026 0x176420880510652)) (q (w 0x12dc2d385b10bb6 0x21542084ab789f6 0x1d62589c5b10bb2 0x9740ec47598302) (w 0x4c00b83149693 0x2d76196832906f6 0x215400b83190821 0xdee1bd8013001a))) (q (q (w 0xc0a42ac15f1501 0xcbc5434b5f82ae 0x18607c806096c3 0x11d42ec84011151) (w 0x207457f8b1281f3 0xa401384c2903b 0xa0c565873d0522 0x27fc24284fb0b42)) (q (w 0xce415882b50f9e 0x18644ea86ed0762 0x3ec3f3800509ae 0x2612261c7370396) (w 0xad43e7865f0366 0x1d14261871904be 0x1932261c00501f6 0x158c03a86a902fa)))))) (q (q (q (q (q (w 0xa0c0d787370e7a 0xad455f848709ee 0x1c644ea86ed0562 0x1d042618571161e) (w 0x3ec2e584d70e0e 0xcbc00488b88987 0x14f44698ac30766 0x1f9e1348afd0a86)) (q (w 0x1f9a0f5c1eb03b1 0x16f444a830f0382 0x11d4406856709fa 0x2d82187c2bf0c0e) (w 0x5045a8854d0116 0xc3c28a454d88ea 0x97c1298aca861f 0x1fac180884501fe))) (q (q (w 0x56c1eb805e8fcf 0x18b430b86390672 0x17e00280d10c56 0xd6c0928331124d) (w 0xa4013801d0526 0x211407e81ad00be 0x142e5827d0fd6 0xec437284690dd6)) (q (w 0x17e26186db0dde 0x34624283f90839 0x49632886471419 0xb74171825f04a6) (w 0x1bac26b8303060e 0x17c26186ef0db6 0x96202fc4c30dc2 0xc3440e4259800a)))) (q (q (q (w 0xa4c16d8a8302c2 0x3fc07e8259004e 0x172c065827d0fd6 0x182c26186db08d2) (w 0x17e26186e500be 0x16042bf852d0cfd 0xc3633b8761079a 0xfe612c80270525)) (q (w 0x125c315c413087d 0x19fe1fd8b1e8c73 0x27b202fc63900bd 0x2cb441e463982be) (w 0xabc3eb8605035a 0x10dc37285010902 0x2e412c476184fa 0x1fac32f80ff103b))) (q (q (w 0x1d8436c86ef04be 0x17c26186db0b96 0x32c02f86d7061e 0x2c202fc4c30b96) (w 0x17343c6430f812e 0x17a2e5c603108e 0x9c3f347618872 0x3f413e88310526)) (q (w 0x1324208478d8fd6 0x17ec54085b11532 0x11d43c682db0bee 0x18540d680e302ba) (w 0x1e7400284d7108a 0x203c3e7872a8fcf 0x22e607f8958912b 0x104244ac27d112a))))) (q (q (q (q (w 0x1f9c39d48d38806 0x1d623f3c05f0ec2 0x284c2f987950a42 0x1d3406588de8be7) (w 0x804049474d8dfa 0x237e1d789b68403 0x7bc3e68225114d 0x13fc4ed807b1532)) (q (w 0x1b2412e865e914f 0x2254091825900ee 0x1adc45387230582 0x205c0a08b170256) (w 0xb6c16e8475027a 0x1c143cc810d000a 0x3c43e7805f01c6 0x21140d687eb01fe))) (q (q (w 0x9f41fc8830912b 0x229c0ae8894914f 0x4343f587cf01fe 0x14f4511489580be) (w 0x1f9c3b0889492b3 0x1f9c3b0873a8fcf 0x2a023f3c05f0876 0x1e3244ac0e308ea)) (q (w 0x4923c6c00509ae 0xbc4118827d00aa 0x26744cf84d7112a 0x12043c687a90e26) (w 0x28f244ac4970c2a 0x1e3439689b789f6 0x9f441b478d912a 0x14f427b8a38912b)))) (q (q (q (w 0x1b341ea8778941b 0x524227814e9473 0x1e020a4c09b16a6 0x1332227c6d300e2) (w 0x2a0629e87f10816 0x284c3df85d916b9 0x2d742ec8a128f7f 0x28b451485650816)) (q (w 0x16c42f94ac38a7a 0xc7439a45f38e9a 0x2c4e2d885210822 0x17cc16d85f70bf6) (w 0x5aa2f9c6fd0196 0x29445084b1f9656 0x1d3441b85b10b42 0x17da41bc18108d2))) (q (q (w 0x20dc16d88ff1626 0x1bf623486fd0196 0x77e20880cb03bd 0xf8c53083bf0b25) (w 0x134c32b8410877f 0x276c063820e8caf 0x14f42d785db15f2 0x1ffc58f40c78a0a)) (q (w 0x22a20c3c299030e 0x11a42ec84010916 0x191e32386aa8917 0xde20880370275) (w 0x21fa3ffc0c70f7d 0x13d241bc1b5066e 0x21fe2b581c50696 0x204c36085af14d9)))))))))) (q (q (q (w 0x140c29e8a130fe2 0x29862b785928fe3 0x1cea17ac2f5128d 0x231414f49479032) (w 0x29bc39184130e3e 0x2c4e3f3879694db 0x20f41d4823911bd 0x21144ce87d70c0a)) (q (w 0x29b402a8481133e 0x17ca536c57104fa 0x17ce536872308ea 0x10c2536ca6f0e49) (w 0x229c573856305c6 0x19fc45c87d70c0a 0x4344ce827d1696 0x120453687a300be))) (w 0x1e543d287770e4a 0x17ce2b8828f0be6 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(22,7674638256168252850309),(23,846777897163235461),(24,8560118009301034123397),(27,68916889231294377833480340),(40,1040433780048076967),(42,55528894382125),(43,6509895697),(45,7305698876042572267655),(47,1139537711398584407),(48,391835709717291015),(55,22541666271249),(76,62870636662092568298848391),(83,828755250437603461),(99,633901773933556344464017268898),(104,6107619350),(106,999920074293977235),(111,8117414157133347430533),(122,1012666085185398941849200246788),(124,16980361435),(137,62128246104143),(146,262474119146895498066564317224),(147,216060074876946),(151,9224371956933029675195),(154,8389492796),(164,4543789646985258791548578461524104),(180,8412530502476195242009),(181,2150098844208105591415719610859524),(182,16845119575),(183,436892599463755784),(189,270245118056177705),(190,55528357437448),(193,454917443333464069),(194,563003284902903825),(195,17614319682943736301792859883428847636),(198,10773132750418941878276),(199,88255274419400942389723140),(200,88255274414892394825711620),(210,810742502202318980),(211,1026915284316102788),(212,1026919682362613892),(213,1026919682631049348),(216,17614360255194815450199064448174727207),(219,463893304023654407),(222,10847144907794660253702),(227,9187550532977523703905),(228,508963388580765721),(230,4026966057),(232,2435204417556077133828),(237,8389042212),(239,633901773564567414846697013301),(240,508963389520404553),(241,508960090381541449),(242,328789163828871193),(244,1842030525804879918),(245,1955571067137462280200),(248,76473118411300978417803400),(253,1806001728584532012),(256,918837137985609860),(257,7584145478),(260,67627347927078),(262,14647106643978392584196),(263,102266259734690),(273,8707894651363545030829),(276,67103500285672163697148052),(283,3355828239),(287,860289795288826018),(288,68009752131199995640807559),(292,1252047978764632082),(300,108097937136992260),(314,1450044),(315,6912925737),(316,262474118076930293647676858374),(320,29139474219027),(326,102266662445202),(328,279807395833728110513388732462),(331,97866602414227),(335,56631157776457),(360,1135011022027194523),(362,1108009767241474203),(363,6912925703),(373,37480611392548597437677612),(375,1139514621721690274),(376,139100905914530),(378,77380587593326032837787810),(381,72845455238512379174199438),(386,12683968544),(389,80273342496835),(390,8032114009534794968867087099314217),(391,7674566190327542120583),(393,30226798351064124178899015),(394,887298196832829572),(395,896305396087570564),(396,950348591616016516),(397,124804368744580),(402,436889300592959505),(403,1459221259950268420),(407,125358017388676),(415,68725785616455),(416,12027664488512367419398),(417,12027736546106405347334),(418,12027736550504854511622),(423,454892702174330888),(424,126457663250566),(425,262474117818675876615743135750),(432,9335174032860353331369),(434,436891499951816712),(435,3726683708984293662752),(436,15053020595190753755202),(438,923326993851793540),(439,32040076422542922690969666),(440,932334193106534532),(442,62128782958640),(443,986377388634980484),(444,7583506449),(445,8412706209390170570900),(457,1153060606586691772),(469,4058707082415199346758),(471,1842030525603495980),(472,62128246087753),(475,77380144848956866029813934),(479,5192923329041194539364670300881056),(484,56627600588808),(494,68725651120160),(505,68726725271643),(508,18135842874284427750555654),(510,1751949738842415122),(515,14429888659),(519,1044961022799282325),(528,51682885386247),(536,1652879341253935148),(538,1010196855158174857030877593632),(545,277331515939669825596911108140),(546,6308995163),(550,7305671852795540676743),(551,1116971880478351369),(552,810742502202318983),(563,1139532215585275928),(566,9445746397715199795360),(571,436896997912944708),(581,16980386011),(586,68727664844845),(591,454889953395154949),(596,1368114),(599,6510272537),(602,309519165997544756919495245870),(604,563005483322351657),(609,9335092931777203462169),(610,68727060930641),(626,328785314934104086),(627,1368117),(628,117661570228391),(631,1071984270166769830),(633,1031423831812808851),(645,307041169856085827398792658976),(647,8389492795),(650,1139547611097522360),(652,1080924390957080656),(653,2150098843603384418182525842767876),(654,68726724976693),(655,61029808136214),(664,6912794646),(666,13429788193594314358828),(667,13429734148748914294828),(668,13429788193594314162220),(669,307042076661112988414421516332),(678,76473413554704755757056145),(679,1135039063399170220),(680,1135037413527748780),(683,508963389319012425),(684,62129319985199),(689,13503521126143398363182),(694,131957436039342),(695,131407076245678),(697,55528894341140),(699,4169464113549619372064),(700,37480722203630075017445425),(702,508967235126427693),(708,7583793193),(709,7584145467),(710,152458630924802334858062705820768063848457),(719,7584178217),(729,16980050101),(741,9335115471761680277524),(745,68726054076475),(751,138554573168781),(757,563000534513369133),(761,633901773564562913443273433141),(762,22542538678277),(774,14647043593583743655945),(779,1751936540138848260),(780,5839044633),(781,1751958533056086060),(782,1787965337157812228),(783,328801260268757017),(784,1823994134176776196),(785,3318039),(786,1842008532686258180),(787,7748447747163028619411),(788,3350799),(789,136354475475031),(790,3252501),(792,3252503),(793,262470492037476332793191841836),(794,1026940575633997924),(795,32989308690452),(796,9335043388883439091857),(797,3350817),(799,3252517),(800,247607957310054215329660420102),(801,5192923331761462132468469508546741),(803,3006759),(805,3350823),(806,1769972931565568044),(807,14352044320389790793794),(808,1783483730447679532),(809,14499618272979467206722),(810,1819512527466643500),(811,4787215711312213245700121644335272),(814,1117010915222388856),(815,26391030702085),(816,981897982156111924),(817,508966138433806377),(818,3252549),(819,3318085),(820,90712930852872),(822,3252551),(823,3318087),(824,34156249905595844747378692),(825,14794766178158820032578),(826,14942340130748496445506),(827,14610298737421724516418),(828,1787978535861379090),(829,1801492083522560018),(830,1837518131762454546),(831,6308945939),(833,3318097),(834,224307217989731),(835,1040457421158785193),(836,3318109),(837,3318111),(839,307041169708493862060008505410),(840,80273342496875),(841,12950091770787864870978),(843,756685010740740136),(844,1026900988382969956),(846,729663412976517192),(847,1134987379439861884),(849,1080944183911415920),(850,436892599463739424),(854,963850593599782998),(857,1035908187637710950),(858,684627416702812184),(859,1008886589873487968),(861,887312491557822598),(864,76473745654667421699965096),(865,80273342496840),(871,7181320242),(878,141303889002621),(879,810728206269186100),(886,127558851682329),(892,68727664943149),(894,77380587593328776247156777),(896,56631627210784),(899,5838905369),(903,7583793197),(904,5030503101870477696266551345455112),(910,1031448572636463213),(917,262463237744585285533027155974),(922,486444289657053225),(929,7305658333200229924999),(934,633901772789718529926966452265),(936,17614238560735380151456110419145769004),(938,1117012568181407864),(940,486444289120182313),(941,7584145475),(942,77380587633869427754893521),(943,74357129229057803783684231),(944,1139537714418712663),(945,828761848245551251),(946,1035926876180766772),(948,1080990366486618164),(950,1116972980930379896),(952,7584096273),(958,68723436593188),(966,344406966260209338954223793342880573464616),(973,391853304319385607),(979,8389533741),(984,62129789599789),(989,508967237274173517),(991,77380587593330983257620649),(993,1085497268072390852),(997,463922444504809545),(998,139105000063164),(999,712723),(1000,101167217877125),(1001,626470203544975451130223132820),(1002,1024094),(1003,770131),(1004,828761849185247365),(1005,1117015317564457080),(1006,463918595274473480),(1007,98530332314965985013850118),(1008,1071984270166614182),(1009,8188207207),(1010,40133852315665),(1011,1139537711398125655),(1012,1044962113653235737),(1013,434198),(1014,846776246486589580),(1015,84122774044758),(1016,77380587629366377950445736),(1017,60480052568134),(1018,10268639304),(1019,8053653528),(1020,936832844864536709),(1021,9335137996365948010692),(1022,7382745171),(1023,633901773933556344464889684130),(1024,103915996954786),(1025,855768601864618126),(1026,1112492474403037332),(1027,67077122302031),(1028,828746454143238280),(1029,55531914371117),(1030,9445872508950931685538),(1031,3557064724),(1032,1116976830227611700),(1033,9445872508951536042172),(1034,103366442524819),(1035,120958896832659),(1036,17181941941),(1037,7896039713597162946600),(1038,108099036849946628),(1039,216195324518277137),(1040,594278926303732231058777817224),(1041,9445854497302006636713),(1042,67077793480751),(1043,76472970819332340091977876),(1044,770139),(1045,7584145502),(1046,6308945942),(1047,1040445326731427912),(1048,4026966036),(1049,7583637536),(1050,8389361724),(1051,463918595274252313),(1052,67707742001203571661652110),(1053,53330340872209),(1054,53332153090118),(1055,508960090515644448),(1056,13540387581146570522690),(1057,2271904730338006202848682145497134),(1058,434214),(1059,770099),(1060,770086),(1061,2545947948336170573830),(1062,76171182117838041390874820),(1063,53332622778385),(1064,309517049897745085402662322236),(1065,139100570427539),(1066,633901773527669423098173751441),(1067,436900845800652817),(1068,8187682863),(1069,109406776270916),(1070,68727664902197),(1071,563012082606932009),(1072,4026966052),(1073,828761849185288354),(1074,62129655382057),(1075,16980336855),(1076,56630956449865),(1077,9335097462319832735908),(1078,463926291520200745),(1079,999894785526513806),(1080,5132058759699407531524040141357188),(1081,508960090381426713),(1082,5838782489),(1083,68725986730009),(1084,101716705206406),(1085,4612194978515151822873),(1086,62126433837088),(1087,9076838540037728886919),(1088,47833453846550),(1089,4169401049959085973529),(1090,360328107062009881),(1091,463922444504735769),(1092,3557081110),(1093,810729855536627764),(1094,1135039063399170237),(1095,15100198979),(1096,83015275585544),(1097,563017029805252677),(1098,55529364168745),(1099,328785314934104084),(1100,1134991228871409788),(1101,53332488560657),(1102,62129789599785),(1103,7382818854),(1104,68726255394893),(1105,9335115471767049961634),(1106,1044961022799282309),(1107,270245116311126022),(1108,1126021967399051474),(1109,828761849185280148),(1110,53332622835737),(1111,1139536611148849264),(1112,9335097462319832473764),(1113,17593863831559),(1114,117661570228358),(1115,3726571094801937383449),(1116,47832111587335),(1117,238708374114467845),(1118,6198614968856924717088),(1119,95668787273862),(1120,109413085282471),(1121,508960090515644441),(1122,963862685744357416),(1123,1000287592003346619396503273478),(1124,594278926303732227210487120008),(1125,56631627014151),(1126,328789163828887577),(1127,8560320698774472663204),(1128,7674638252319962153096),(1129,120959433605267),(1130,990912327162527892),(1131,563017031214735452),(1132,999903581149773966),(1133,32988100558865),(1134,140754468438139),(1135,277332120402588641210264829996),(1136,508963388580765718),(1137,8892267488468502978696),(1138,67077793439838),(1139,1121523316177813670),(1140,4888635188481643205669913334481065),(1141,60480052568102),(1142,131957435981998),(1143,33551491928950896100589612),(1144,626473226597592430476898074772),(1145,1135026966690889852),(1146,101167217795225),(1147,8389509214),(1148,563017031214735420),(1149,1035947774888738918),(1150,10773132750418941878293),(1151,1153060608667295932),(1152,76472675441738631538278548),(1153,328780366661976081),(1154,6509953049),(1155,9076843046387410083975),(1156,1022420481855627428),(1157,1022418282630906004),(1158,8781690634858913120422),(1159,8389492828),(1160,8892371100950437871782),(1161,360328106927792145),(1162,62129655570480),(1163,8117414159882596286597),(1164,463926292795432998),(1165,9076870068535266418886),(1166,1024110),(1167,72846230123373860933148820),(1168,62129319993438),(1169,563012082606710825),(1170,1958010),(1171,138004213055654),(1172,5030602148861385268364493989281940),(1173,508960089106317320),(1174,1787965337627713540),(1175,794715),(1176,123314603042287727034376258),(1177,37480611536681379444654146),(1178,508967237811044429),(1179,981897982156013608),(1180,120960709066933),(1181,131957436039345),(1182,62129320009798),(1183,7231862348606625349765),(1184,204819),(1185,75264155698159163523276841),(1186,679958),(1187,1153060607860932660),(1188,34155881006742070077235208),(1189,56631359103017),(1190,67623992074276),(1191,9297920205609078169724),(1192,247607957346947703477079523334),(1193,68725651243067),(1194,1466390),(1195,1007654),(1196,1139543212379906212),(1197,95119098388615),(1198,1819512527668027438),(1199,508966137896763471),(1200,563012082607079492),(1201,74960337607122626161082516),(1202,16912310332),(1203,68727060865084),(1204,1026929026667749508),(1205,8412706204990915911840),(1206,108312969494662),(1207,68916889132202542184530068),(1208,307042983687519092713074475052),(1209,55528894308372),(1210,307042983687532610109160570929),(1211,401455),(1212,2271892346101135253292025345753104),(1213,7181475876),(1214,6912786473),(1215,3288719382),(1216,483366),(1217,120960709066900),(1218,2435204416456364179460),(1219,8389361723),(1220,563005485335814217),(1221,53332488675353),(1222,56631425687559),(1223,549493036985049138),(1224,59380540940324),(1225,463924644199129120),(1226,47834259333127),(1227,59380540940356),(1228,55531578957860),(1229,999896434793955470),(1230,770107),(1231,876638),(1232,1548320),(1233,120960708673605),(1234,811102),(1235,1153060609606778989),(1236,67076719501344),(1237,22542136057863),(1238,8188076111),(1239,901179),(1240,66800715437450194964250757),(1241,8892262985418631422092),(1242,1085494518219399313),(1243,1040457419346157655),(1244,136354475982873),(1245,8389091360),(1246,1819512527466668073),(1247,9335169493521698947224),(1248,121510397182038),(1249,981902380337037398),(1250,8412706192895818137760),(1251,76473782489603824617488516),(1252,360328106927792153),(1253,887253111956381721),(1254,119687567288485613897588802),(1255,828761848916811924),(1256,262471701406026817888745537580),(1257,6494042131851214160008),(1258,770070),(1259,454903699236519941),(1260,56631627382820),(1261,1085469776657326242),(1262,463914747386470468),(1263,9076883578782177681577),(1264,108306794856456),(1265,95669055668379),(1266,14942340134597927993410),(1267,12027664488512367419431),(1268,6912622639),(1269,436900846203641888),(1270,76472675441733133845823633),(1271,6936804533563708219540),(1272,14832083052),(1273,103366241173668),(1274,68722698330144),(1275,74357498236005667501834374),(1276,56628204453895),(1277,8117490733720645304465),(1278,8892267488468502978700),(1279,8188207151),(1280,17614360195764927892965315670062546948),(1281,56631426162767),(1282,887310293809905828),(1283,15053034108739421585474),(1284,77380587552798587014054061),(1285,7584145507),(1286,76473450461726243993059496),(1287,40133852299281),(1288,9335178533710866424028),(1289,9445872513900143747292),(1290,5192923327529889708908190853595304),(1291,7583686688),(1292,120960977502356),(1293,8892375604550803300525),(1294,1153058409308160169),(1295,68727060865116),(1296,1153058409979633848),(1297,1085497268072390820),(1298,9445854497302611009720),(1299,6789122479188201316485),(1300,1121526065091354820),(1301,8892253978219376681096),(1302,1121527164602982497),(1303,1153058409308528824),(1304,490925348289396781),(1305,9224480049372071608498),(1306,74959599462587864847687700),(1307,53327991848980),(1308,1035907085978312785),(1309,9445872508951536083125),(1310,127558851764311),(1311,101167217918116),(1312,981897982155882520),(1313,99516138307731),(1314,68727664943164),(1315,8389533749),(1316,56630687899689),(1317,7382720599),(1318,6510272534),(1319,76473450434700800018350225),(1320,130298906689572),(1321,8449455562006065258644),(1322,13503566162689427882044),(1323,53881573187643),(1324,12064675088394053337134),(1325,119988581118646823786979334),(1326,950360688592978068),(1327,72846340682231216505757705),(1328,633898146602645627224366383278),(1329,9335097462319832539309),(1330,9076838537839242788999),(1331,9335137996365948010660),(1332,8187772975),(1333,8389533799),(1335,6912647209),(1336,490936345016475718),(1337,47830903496712),(1338,8389402711),(1339,262470492332655769768214151186),(1340,99515869855891),(1341,609138741206458775317888958598),(1342,74357498236005668575559814),(1343,7584186415),(1344,76473745654669071571763384),(1345,140754468945981),(1346,1121526065091354845),(1347,138003474841748),(1348,7674633757517434462344),(1349,7674633757517434527889),(1350,262463237744553761983627837444),(1351,436896998047211552),(1352,418877101442646084),(1353,9224493560170953719986),(1354,454892702778163205),(1355,77379554490089513927573649),(1356,138004280434854),(1357,463926292795433001),(1358,463922444504473622),(1359,47833453633555),(1360,463918595274121235),(1361,4094124070),(1362,6912614447),(1363,495452590436966473),(1364,495452590638293065),(1365,66496380738436621734060102),(1366,47830433693704),(1367,463918595878494230),(1368,5838782483),(1369,1008890439305035872),(1370,360328103773405189),(1371,5132071145447509560596825059434644),(1372,62127776063527),(1373,2515298598550835422096582739853378),(1374,68727664771117),(1375,901142),(1376,262472003526792244406432153644),(1377,77380587629366378084737121),(1378,53332622811168),(1379,8053768216),(1380,16710811672),(1381,252559716987521837668862312452),(1382,152464945386648437918088218512290643853316),(1383,8412679160296561352741),(1384,1134986279256858705),(1385,7382687823),(1386,508967237542551600),(1387,7382769751),(1388,1008926177124515936),(1389,75264155684703894810968198),(1390,1153060608667254963),(1391,1067474069577007252),(1392,609139043437913678974176051366),(1393,32040076413534073967444034),(1394,67077793480783),(1395,47834259382345),(1396,8486312973522206081076),(1397,119687567288493311217205314),(1398,13503521126143398363185),(1399,990907379897245829),(1400,454892702644117512),(1401,574468863360720706075104714918),(1402,117661570228361),(1403,9076870068535266394247),(1404,9335097462319832473769),(1405,391853302507315220),(1406,74357830281905344559308966),(1407,9335137992517053178016),(1408,490934695480574020),(1409,9335178533710396661980),(1410,56628070391816),(1411,9335137994716478775460),(1412,2056286),(1413,53327991832584),(1414,623994323909329235073576566948),(1415,1085494515131408409),(1416,76171182117838041390612644),(1417,9335061406576456499287),(1418,29140078297108),(1419,299479723034473330175619333574455594205190),(1420,999919526551486614),(1421,9335137994713458876569),(1422,1062975421308764293),(1424,5050929127934815293999836757803145),(1425,2292164849161604518157858751168516),(1426,433309843793433652415088869380),(1427,238718270792957957),(1428,4990069519723467428909853051265186),(1431,76171182140351089174904980),(1432,990912325283381388),(1433,837766848812695697),(1434,990879888884990013),(1435,508966136889974817),(1436,436900846740561952),(1437,77380439942792452984569952),(1438,4848067889464883355353859535077400),(1439,119860593524808),(1440,5608319165645246038040),(1441,1044962114592628775),(1442,262463237855265752722788368388),(1443,433311053604868139712348897324),(1444,22542404427784),(1445,3557154857),(1446,436889298781020180),(1447,1819516378978623520),(1448,990895282853126277),(1450,1139536614974398628),(1451,328791912003870725),(1452,1044962122512277637),(1453,77682634535755154979561559),(1454,125908712800453),(1455,6510051353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691746,get4 s2691746 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691746 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b323d1c8190e6d 0x21242cc82390306 0x180c33f87d70c0a 0xc1a536c7190902) (w 0x20645364acd849e 0x17cc3d180050ae2 0x1934036817c8f47 0x8e42b186a9000e)) (q (w 0x1f5c302884915ce 0x2a6c4ea867f01fe 0x1cc5a4406d933a 0x17cc3d1894694db) (w 0x1e8c40c873c8f47 0x3b436d45f38be6 0xea452c83428f47 0xabc41e84db0472))) (q (q (w 0x3fc3eb8605108e 0x1caa1a1c481149a 0x19fc14988b9133a 0x284a395c99f04fa) (w 0x5b62f9847502da 0x2d410f826b041d 0x1b94364809d02c6 0xf0c02e807500e6)) (q (w 0x1dd419b835906b6 0x1e5c0ef831d16ba 0x1c8c382828f141a 0x17642ed85b102da) (w 0x5b44a385f31426 0x11d4409416d88ea 0x10420b6c5f302da 0x20643a245f381c6)))) (q (q (q (w 0x2c242fb472b8e56 0x1f2a4a3c4750902 0x17a472c8e50b36 0x12043954a599032) (w 0xb6c0b687670e5a 0x2c7e12284ec8e57 0xb6c240887d1179 0x239439348bd8e56)) (q (w 0x1c6438f84810f1a 0x16242e186d91032 0xb6c45e815102ae 0x1cae4a3872b02da) (w 0x2454290850d1429 0x269a3c6c5c309ae 0x1d363a687590b62 0x1e543f3878d0f2d))) (q (q (w 0x206417c873b0e9a 0x5b43ce825f05b6 0xbe623a872b0e46 0x97c29089151625) (w 0x1cac14787230f3a 0x20642fd873b02da 0x5b617c872b08ea 0x2a3c17cc8290d1d)) (q (w 0x1cae251868f894a 0x1ca438d85e1158a 0x2d23a6c413118a 0x22c03b801307ce) (w 0x50440b812d0d2e 0x37e071813d01be 0x2e40c5804904b1 0x1f5c2e58293107a))))) (q (q (q (q (w 0xbdc38c8847105a 0x9ac06f82db0bde 0x56435e86390136 0x231423a86f502a2) (w 0x434209849702da 0x172e392874d01c6 0x1ca40ab8ac50d1d 0x23142f0871b1316)) (q (w 0x18542e586d90826 0x172e24b816d0b86 0x23c22f7c0770245 0x1a445d468f88ea) (w 0x1d6619e87f28e9b 0x1e3617b847512dd 0x12840ac806d12f1 0x172c2f089330946))) (q (q (w 0x24bc036c571000a 0x22f64d284be8fe7 0x22f2478c389070a 0x23c4250838306fe) (w 0xda3f9c99f0fe6 0x2aaa01bc401025a 0x114c1a1833301c6 0x22f63f985710942)) (q (w 0xe841d287fd1079 0x1ee23f9c7f3117a 0x1fcc30a47fd8b3e 0x120424b816d0b86) (w 0x1b64cf806c8fe7 0x1b240fc25d103d 0x22f659c806d925e 0x11d407682f71251)))) (q (q (q (w 0x1ba42af87589253 0x5440ab892900be 0x1fcc2e1806d117a 0xe0c1bf873480db) (w 0x23c449484a10db6 0x1b4562815102ae 0x12043f985cb0b86 0x125c0b685c30c2a)) (q (w 0x1116222893280db 0x1d5c3d285e10e55 0x12822e5c06d0902 0x12043ab87a5088a) (w 0xcbc4698698888b 0x1fe405a808b00ee 0x26c13580e313fa 0x2aac19984448e57))) (q (q (w 0x1ddc4f6872b0786 0x172c0a881590d96 0x11d424087090bc2 0x2ce2222c06d01c6) (w 0x178428545cb8902 0x1b9c0ab85cb0902 0x1b43d28757088a 0x4ec043832e888b)) (q (w 0x18d4200812d0822 0x38c4f6872b07ce 0x55c0ac86e70d96 0x2b1423a870902a2) (w 0x1b4240844506fa 0x125c0b685c30c2a 0x135425b850c80db 0xc74290817909a6)))))) (q (q (q (q (q (w 0x1cc489858103b2 0xf1417c426184c2 0x267c56280050bc2 0xd0c17cc4a50946) (w 0x27446c44458902 0x14362b886148a17 0x125c0b685c3088a 0x283414f8726888b)) (q (w 0x1b413580df05ee 0x18e404d81510e3e 0x1af437a847501c6 0x170c30a844502b2) (w 0x185a06fc49702da 0xd7401083fb00ca 0xccc23b868d0836 0xb0223bc93308ba))) (q (q (w 0x2c2429e87cd05ee 0x1f5c20e80f10246 0xe141af805d01c6 0x170c2f084a108ee) (w 0x37c222800502a2 0x1812222c99f00da 0x28e431c82310ac6 0x7640bc8a230e16)) (q (w 0xcdc1aa899d137a 0x1abc1e2899f0a7a 0x296c1ad435581c6 0xfec208831d0f36) (w 0x38c1aa841b07ee 0xf141e586750cee 0x1b406f8005088a 0xd0c23a8829133e)))) (q (q (q (w 0x125c0b685c30c2a 0x5b42e1850c80db 0x18aa036c06d092e 0x120403684970b86) (w 0x38c54589ec80db 0x181411c812481bf 0x2674453884505c6 0x191c2b14125933e)) (q (w 0x8e43e58ae7037a 0x212430287d701fe 0x15c403681cb13aa 0x18e21aac5710686) (w 0x20c0b18a8901c6 0x20fc1ea87130da2 0x12941e1835500da 0x1b121fbc4a308a6))) (q (q (w 0x57406fc6ff01be 0xd54036877f07b2 0x128c22984a50786 0x8a21fbc3f707b3) (w 0x4c406a8371020a 0x232405783b5010e 0x1534544809b04ce 0x38c36880830c72)) (q (w 0x125c389815908ea 0x72c092444582a2 0x1d7223bc67f00da 0x18e454486151612) (w 0x143637b86bf0106 0x14342e5c2b70fa5 0x2aac19b833908ee 0x54408684970b86))))) (q (q (q (q (w 0x11141e984a108a6 0xfdc0ac806d06aa 0x10841fc444581c6 0xbdc39b827d1062) (w 0x19fc362854d05b6 0xd540ac80e3021a 0xd5622283f702a2 0x108433f829f0249)) (q (w 0x1f5c574412584fa 0x141458d8125147a 0xd54086806d0396 0xfe630a85fa87ef) (w 0x1b408681cb0249 0x1d1423a85ca824b 0x172c4db87648843 0xf4c25084531556))) (q (q (w 0xfdc09280e30842 0xd5403682f902a2 0x4942b88342824b 0x4140df844c85f3) (w 0xecc04380d506e2 0x99c46480af076a 0x1b1404186390136 0x56407186ff01be)) (q (w 0xf640a882f908ea 0x37e092806d092e 0x1462092c0fd0419 0xc9a106c5110a26) (w 0x861ae83590042 0x24ca06fc48101bd 0x189217cc57b0712 0x129a1a1c0cf019a)))) (q (q (q (w 0x2d6c40c42f985f2 0x106c26d86e900be 0x120442487d70c0a 0x37c03684970b86) (w 0x11fc499406d895e 0x17c37440df88f6 0x1c8c537873a86ab 0x2a6c39b43d98f2e)) (q (w 0xfde38c873f0e7a 0x182c36c86fd0dcd 0xfdc20dc4390e0e 0x1dd21ecc06d07b2) (w 0x1b43cb87231492 0x108619b861887ef 0xfdc222c60b1031 0x2bfc5ae43d987b2))) (q (q (w 0xfa40ef866088ef 0x11e41df84b116ba 0x5441808603049a 0x182c47f82db0606) (w 0x28442d885d90b9a 0xfdc1ec84690a7a 0xefe19b861e83bf 0xfdc3058a3b03bd)) (q (w 0x88c32b41df87b2 0xf660b284b08447 0x9dc396893d0e49 0x6c2286c1df066e) (w 0x24f426f8a4b135e 0x155433185270a4a 0x1dfc3bd87770966 0x6c60ef850d0e3e))))))) (q (q (q (q (q (q (w 0x14362aa8a0b154d 0x76228cc2770e5a 0x8641ed83090156 0x194c29d86810436) (w 0x245444e83830226 0x1dec2aa825f1496 0x146438f874b0efe 0x1b42f081b10976)) (q (w 0x10e437440ab83be 0x6c61fb80ab0227 0x5e44df87070e7d 0x6c4086807503b2) (w 0x1c9c3d9877904be 0x2ae0ef85c30156 0xa7c2fe84170b49 0x2aba0d8c4b31552))) (q (q (w 0xab40d841df928a 0x1b43ba891903be 0x2afa156c06d0f2a 0x155449e882b0832) (w 0xfde21c82ac87b7 0x14662cc841909b9 0x9f43f581b10dc1 0x111436d41b18dce)) (q (w 0xf6c37741b18362 0xab41fb86e70362 0xab610889148363 0xf6e07d85310c31) (w 0x6c21fbc06b13ad 0x1d6c3b341b187b6 0x11a43ff8b028a4b 0x24a298c571115e)))) (q (q (q (w 0x28c57c83c305f6 0x2b642d786b706b2 0x2c5c0a0837d0642 0x11d406a80f90f9a) (w 0x25740ae8ac10c42 0x254432082db05c6 0x27a407182d70f9e 0x1e6425d81cb04fa)) (q (w 0x14f428283370e0a 0x3e6036829f08f2 0x3e417dc50d0f39 0x2ac03686e50eea) (w 0x14c207cc0050362 0x146441545318c16 0x14ee2aa85198fc6 0x1faa2a6c43901f1))) (q (q (w 0x153437785550a32 0x6c405580f90a62 0x2c6c17d877481f3 0x6c407c86e50e76) (w 0x10e407cc06d0156 0x1b8428686ee85f7 0x2ac07c853105f6 0x9fc32040f98362)) (q (w 0x3e61ed80f88363 0x3e403681130f2d 0x25aa13fc7070227 0xbee0b0868f0b62) (w 0x11a422282f701da 0x3e43cb827f0e7e 0x255415443db80da 0x66c07d82f701da))))) (q (q (q (q (w 0x44c1ed827f0e7e 0x13b2055c0f90156 0x16ca07cc4eb09d2 0x2aa089c5c3058a) (w 0x1e3213fc06d0fce 0xf6e13f80e702ba 0x57c0bc881f0d91 0x1b9402f8929137e)) (q (w 0x2ac2e1872307b6 0x2c3c30a43db80da 0x16cc40c82b70dca 0x1b405585c304fe) (w 0x1d8405543db87b6 0xf6c22284e987b6 0x82c10382f4888b 0xbdc23482fa8417))) (q (q (w 0x3b422284e907b6 0x132c15442fb89d2 0x71435b43db8bf2 0x24040d18a99102e) (w 0x298c26787cd02ba 0x1c1425b84f70a7a 0x1b417b80ab05f6 0x5b413f85c30c2a)) (q (w 0x3b413f811308ea 0x1ec35b416d84fe 0x71615b84f303e2 0x9fc0e286ed0dc9) (w 0x1b40b684fb16b2 0x44a036c0ab05f6 0x44e036827f0872 0x7ba0b6c1a31639)))) (q (q (q (w 0x241c3f081c58486 0xf6a0f8c051041e 0x7c418a43db85ee 0x7c62d68289050e) (w 0x11a42098ab707b5 0x66c34381f100da 0x13ec5ac8af904fe 0x2ac17d84b70226)) (q (w 0x1b5a0f8c27f01da 0x10e427d81f10dda 0x2ac17d806d0226 0x1cbc54d87b480db) (w 0x10ec03687810f56 0x2314472872c8157 0x44e20987230e4e 0x1de438f8a6f0e6d))) (q (q (w 0x1cdc41b871883e3 0x239213fc73f0db6 0x20dc3ba42fb8902 0x1b64462888687b7) (w 0x1ba2222c4130e4e 0x1116222894b0e0e 0x1e5c39188370dc9 0x9fc05581f1088a)) (q (w 0x186c32c40ab8156 0xbec37741f184ca 0x1f1213fc6f10c0e 0x132e3d5844583c2) (w 0x132a20dc41b0155 0x2ac20d843700da 0x132e21b87b48837 0x106e055806d0836)))))) (q (q (q (q (q (w 0x1b420d84370f01 0x10dc3a3441b8156 0x206403680ab0836 0x1e7c4a5872e8157) (w 0x106e03680ab0c0e 0x13a620d86150155 0x10ec41b827f0dc9 0x2ac20d84e90226)) (q (w 0x12bc374411380da 0x44c3da87970876 0x12bc370411380da 0x44c3c087750876) (w 0x11143da411380da 0x182430587810f56 0x2ae03681130156 0x4a420889690275))) (q (q (w 0x1f403b876d0806 0x58c23a80e30246 0x1b4c16087eb01e2 0x2ac147805f109e) (w 0x44e240806d0f02 0x57c13fc84f0da5 0x11d407682f712de 0x1d1c240806d0f02)) (q (w 0x44e036879f0226 0x24aa20dc15714e5 0x11161e9825f1292 0x10ec274ca590155) (w 0x171c2d9450d8226 0x10ec055805f0a33 0x10dc089c1130a1a 0x44c21c84e88a1b)))) (q (q (q (w 0xc143888a3489d3 0x97c3c086f100ea 0x1f1402f806d0e5e 0x1434274806d0c16) (w 0x24a2182c0ab0226 0x2ac02f830502a2 0x54441343058a1a 0x1f1412f830701ce)) (q (w 0x143439784e90c16 0x1f9c089830500da 0x2ae0558113092e 0x62c32682dd0525) (w 0x1540de8acb0c8a 0x21143e782b101fe 0x120414f411384fa 0x1e940c0897a860b))) (q (q (w 0x8341e9877a89d3 0x145c42e420d8f72 0x159448d454d8a22 0x32c23a89828b97) (w 0x18ae3038ac28bfb 0x146a320c01f03a5 0x9c4107451b835e 0x146c49682b28caf)) (q (w 0x198e13e80cd019e 0x13aa0dcc1b911d5 0xbf233fc4ed1182 0x5dc2dd46818496) (w 0x1b438145bb82ea 0xd3c11981d88d5f 0x24a1a7c18100ea 0xce09f813d0066))))) (q (q (q (q (w 0x181209fc5b509e9 0x452362c4830ab6 0x1302368c119003a 0x9544fa41898312) (w 0xb9c16f8ac08983 0x2804035892a8dfb 0x15ec55d852d070e 0x13aa1c3c47d07a6)) (q (w 0x14b62de84b709f2 0x22920bdc2e902f5 0xda2388c1a31216 0x114270472588aa) (w 0x138646581190086 0x2a32395c97f060d 0x1b4408c82830086 0x250439582b1056a))) (q (q (w 0x12142438ae28087 0x1cf63ea8a750e6b 0x165a3abc4531271 0x9823acc4ff0c22) (w 0xf3c49a43d787ae 0x1d6e27c84d0879f 0x16423aec15311b5 0x5a439047618aa2)) (q (w 0x5cc0bb84f08ecb 0x1e6e03687388f1b 0x1e961a0866d0ca1 0x24323e5c5550d65) (w 0x2c423e9c17702e6 0x1784491870909f2 0x1c4c0bb817103fe 0x16ee1ff85ba83ff)))) (q (q (q (w 0x13b4384c5cf1249 0xaee15d88f48fcf 0x1bfc21e83050e09 0x22d23f9c42f0e06) (w 0x13f427884ed0aca 0x5cc3f9870b0b7a 0x4438a842f02ee 0x1c1418286c28fe7)) (q (w 0x1c542178703086e 0x1ffe00a800b0022 0x1a5a40fc4570bc9 0x1ffc36b482784be) (w 0x5cc0088ada8fff 0x2b84473482982ee 0x7fc38b850d09f2 0x1c2c2de88290d2e))) (q (q (w 0xaec36f87f30ffe 0x5cc38a842f0e06 0x5436b820502ee 0x29f20ffc0110016) (w 0xaee0bb81730022 0xb9437b80e30551 0x14360b8817505b6 0x1cf2385c3851521)) (q (w 0x173c41a85e70712 0x1c0c03687170a1a 0x2b8a286c70d0df6 0x84c4e8473d8712) (w 0x1a4e34984888fe7 0x133a286c42f0a19 0x7fa3ffc17702e2 0x27720ffc6d70a1a)))))))) (q (q (q (q (q (q (q (w 0x14f4269450d9406 0x138a36bc17702e2 0x1b0a271c1bb0676 0x1bda3eec31d0fba) (w 0x281c253482993e6 0x1bec41589af075e 0x15540ff81570e1a 0x155456a857b04b6)) (q (w 0x24842ab488787a6 0x2b5412988870906 0x257c31945578aaa 0x1bec4dd84570bc6) (w 0x11040ab83030e1a 0x7fc482825304b6 0x454306811a8bc7 0x257437b82a90196))) (q (q (w 0x5c40ba86750cee 0xb6c0ff870d0df6 0x154c3e987ca8c1b 0x183438582f90662) (w 0x1c5c03686ad0906 0x110448282530bc6 0x54181883f10e6 0x1c3437d80110016)) (q (w 0xbe60ff815707a6 0x1aca2f1c82715a9 0x4400a800b0aae 0xcc444186968aaf) (w 0x5427684f50a02 0x5dc0b980110016 0x14042f144f583fe 0x178e008800b002a)))) (q (q (q (w 0x154c2f188ed0f19 0x1ab42df855709ea 0x2c00a85710902 0xbe438a82050022) (w 0x7fc0ab83d3094a 0x5c40ba8a3e85f3 0x111603a844489eb 0x137e26f89e709b9)) (q (w 0x155e16d82e51051 0x1bda17cc2f90dfd 0x5d42ab44f589ea 0x10dc382455782e2) (w 0x1a6c24445bf85f2 0xbe421587048bc7 0x18362e78a4485f3 0x1c5c07682a905b6))) (q (q (w 0x5d417c870300da 0x2c2df876d02e2 0x7fa2dfc011002a 0x2c2df86df0e0e) (w 0x1ab22dfc011002a 0x5400585bf05f2 0x10bc52042f98022 0x10ac56c81570b7f)) (q (w 0xbe41b6837106ee 0x18142bb8ad88cef 0xe1a2bbc479091a 0xd04244863306ce) (w 0x1374337868b074e 0x16742cc84490caa 0x20ac53587e3135e 0x10a42e086b30aaa))))) (q (q (q (q (w 0x10c07880f70aee 0xc1c4a0825b04a6 0xc5c1bb830b0d22 0xbe418c836d06e2) (w 0xdb42df86770826 0xd0617c837706e2 0xe1e1e683c70d25 0x15b22bbc2f90d39)) (q (w 0x16fe27884eb048e 0x16fa33bc71d0c69 0xc6c2b885bd0a02 0x1a6e17c8371062e) (w 0x15dc34d88e10d65 0x270c21d86b501f6 0xddc1b683710682 0x1d420d469b85f2))) (q (q (w 0x10ec35a869b0d2e 0x2b641a089c30aee 0xddc1b68371086e 0xd0421f441b85f2) (w 0x19dc42e469b8836 0xa642ce817911f2 0x3b436f82e5052a 0xc6c23584110196)) (q (w 0x1b434f8319062a 0xdb41b883411386 0x106c3b682f906ee 0x10e456c46778d36) (w 0x128234ec4550d37 0x10e456c83d308f6 0x270c036869f0d3a 0xddc1b683710682)))) (q (q (q (w 0x15dc20d876d05f2 0x2ae40e9469d8cee 0xb1c34b84b504a2 0xc4c35985a509f6) (w 0x5e40108337082a 0x2bac42684d30cca 0x18d4290852908fe 0x235c2f485e50942)) (q (w 0xc2c348831b0ae2 0x270c036869f062a 0xddc1b683710682 0x1a7420d876d05f2) (w 0x17ca010c57707a6 0xc6418a802108a6 0x19dc34d867705f2 0xbe41bb836d06e2))) (q (q (w 0x1db4036869f0b9e 0xdc41a089c30836 0x8617c837706da 0x46a128c59b083d) (w 0x23da189c1191096 0x1ab21a0c3750ab6 0x1ab220ac07d00ee 0x1a20dc07b0102)) (q (w 0x173c1754577819a 0xc0c40587010592 0x33405e85a50d9e 0x236a05ec4b3022a) (w 0x115c253459b82b2 0x172a31ac3cb0be7 0x89c1db4665868e 0x2b5210ec1fd043a)))))) (q (q (q (q (q (w 0x32c44b43b784be 0x2dc1dc80ae8cef 0x140c29f84cc8773 0xf2603a83c88d37) (w 0x1a7623984650019 0xc22367c4750821 0x22ca10dc21b042a 0x57406a46fb80c6)) (q (w 0x4ec168814081ab 0xc9e1bf832685a3 0x2d721bfc4b70eb5 0x8f43a1470d8922) (w 0x8f604b88390292 0x1c7621d84af0db5 0x1c7638e842d0e71 0xeda2b7c9b30add))) (q (q (w 0x1c642b887450ed2 0xf8c1f48660876f 0x1c7421b873a87d3 0x245410889908e3b) (w 0x95c2c045278a4e 0x1d6e096866084af 0x13ac276805910f1 0x13ae095813880b3)) (q (w 0x1f0a332c5c10cc9 0x1b7a3c6cb5d0a7e 0x18c30e41098212 0x21cc39d47cb80d6) (w 0x1b6c3a2845308d6 0x114c0f147d38e6e 0x1d14255873b0e6e 0x78c217873883c7)))) (q (q (q (w 0x11841f441e38fa6 0x55c25343e983c6 0xf9c0ac86be88c3 0xf0c25384650cc2) (w 0x1cec0f1838f08a6 0x25c0a541e387d2 0x2b4011811a87d3 0x26344fc402380ce)) (q (w 0x1244249866080cf 0x12ae27b8664815b 0xf142ff83a906b1 0xf1425043a98906) (w 0x2fc53b44a18906 0x26bc31940bf888e 0x12cc2938559079e 0x3ac44543cf8aaa))) (q (q (w 0x42608581088a4f 0x19842acc4651151 0x16c4f1814a8bff 0x57c085809712b6) (w 0x199616d8b5e80b7 0x1b6c37b89830d76 0x149c215873b085e 0x16e37b805b0fa7)) (q (w 0x1afc02d845308c1 0xcc41af805d064a 0x1cec4e4871906b2 0x1cdc21786db0856) (w 0x11862328b3086b3 0x2c40f183b300b5 0x1742308661013a 0x1cdc03886bf02be))))) (q (q (q (q (w 0x16a0f1c42f0db6 0x4a409986df0692 0x57c02e809d0296 0x1c435f80870212) (w 0x4ce21786db0e6e 0x4cc33084651305 0x4ce1ac831d03c6 0x25c1a4875b0295)) (q (w 0x1034293805b0216 0x1c435f815f0266 0x10bc36d873700ba 0x1cec21786db1616) (w 0x2604328405b8856 0xac1088aa5125a 0x1cfc0da83c9160a 0xcc407884290b82))) (q (q (w 0x1c6403a8885022e 0x1d04399835900b6 0x1cdc21786db07fe 0xf04095868080b7) (w 0x109c211814b029e 0x2c2099c09d02be 0x42408b808700ba 0x195a084c15f01e2)) (q (w 0x21c01681e393fa 0x4ac1a486df005b 0x4240a584290252 0xffc37b809d0266) (w 0xd660af842f0db6 0x4260af81090295 0x149c107808908c1 0x177408480970136)))) (q (q (q (w 0xd64330812d0ab2 0x1b6c1ff86f702be 0xf4c3a283c3085e 0x1cec02d83d50d7e) (w 0xc1a02dc7370856 0x10c5af81098426 0x1ccc078835982ae 0x1cec21786db0e82)) (q (w 0x25044c2440d8856 0x1b4408c80630e66 0x10ac39d873702ae 0x108e02d842f0db6) (w 0xc941ae80490625 0x18b44e6442787aa 0x402480d306ba 0x2e408887410e66))) (q (q (w 0x169c09985fe81a7 0xd6c1e183310852 0x1afc069831306be 0x4440878365084e) (w 0x1ccc02d840d0846 0x1cdc21786db07fe 0x260a02dc42b0e76 0x4ec09486df0656)) (q (w 0x10bc08d86da81a7 0x11cc0af80d28267 0xd34069c5270116 0x2ccc1db431380b6) (w 0x52c1f6812b0e8a 0x13c0af830f015e 0x1094189835100a6 0x10ac39d87370dee))))))) (q (q (q (q (q (q (w 0x14e02d808b06d6 0x29ac36283cf1575 0x1ccc3a2876907a6 0xc3e497873f0e82) (w 0xc3c1f681e30165 0x42c04b814b0256 0x57c045837d0dee 0x10ac39d87370fa6)) (q (w 0x34a0f1c05b08e6 0x78c2e084290216 0x14e02d83ff00a6 0x129c22989a30649) (w 0x1c41ea81330196 0x1b6c02986bf02aa 0x10ac39d8737085e 0x181411c87f280a7))) (q (q (w 0x2d7c4248905125e 0x11e436d87410e66 0x1cdc05683c506fa 0x10bc215873b00a6) (w 0x1cec0298479115a 0x14e21786db0856 0x10a02dc32d1305 0x42c3af40438426)) (q (w 0x34e169823e815b 0x2be2099c555113d 0x1bca0f1c4b709f6 0x15da187c731057a) (w 0x87c11f4313819e 0x7c407421f859a 0x1d8211fc8bb019e 0x277c474836b0766)))) (q (q (q (w 0x71c2db886304d2 0x16f415c8509085a 0x186c3508534859b 0x117c1b1845a86a3) (w 0xf16036876e876f 0x1c4a1e7c0dd0551 0x1c5c0b882f912b2 0x13444528314881b)) (q (w 0x109601086a28847 0x1c4a211c4230346 0x11c42fc442785f2 0x117e103856c88b7) (w 0x210a266cb5d0999 0x8d42ba83ad0882 0x259418086030c02 0x173c42e83890bc2))) (q (q (w 0x1bf2293c2e5106a 0x217c47c855d1142 0x73c1a945358b9e 0x106402282b50562) (w 0xe041c2835f0e16 0x29541c48840808b 0x11042e788350bce 0x1f541d685cf0bd2)) (q (w 0x4142f74353923a 0xe062d18994820b 0xf6220cc55716bd 0x43c18143d987de) (w 0x129422a87508ab3 0x16022bacac50946 0x12d41e6890f008a 0x1be430682df0dfa))))) (q (q (q (q (w 0x180c1d684850aba 0x25dc21840458b9e 0x10e436d443195da 0x237c11c82b501f6) (w 0x1141a982df05ce 0x180c1d687330e82 0x1ce453a873b0b9e 0x2c02022c79b0e92)) (q (w 0x1c2c310890f0642 0x15de2b088ef0caa 0xb9c18082150bcd 0x174c26c82ae8bdf) (w 0x12142bb84170506 0x144c3ea87cf03be 0xb5e16b8337000a 0x1c2c487838314e1))) (q (q (w 0xbe617c88ae882f 0x2d622bbc6d7084d 0x3bc38845d389f6 0x172e27b85ca8bff) (w 0xd42063c2f9018d 0x144c46f42f98a22 0x18b60fe88e886a3 0xf5a140c0cd0501)) (q (w 0x2b7c16843d78396 0x148409a46578bbe 0x1a8e00684248cc3 0x243a35fc12d0252) (w 0x193c34684b508b2 0x174422085e888b3 0xb1e16382b08ba3 0x1e141edc3db0f2d)))) (q (q (q (w 0x68c196842d06fe 0x4c1a585ca8c9f 0xd2e2de84b70d36 0x132a2e5c60b11fd) (w 0x132e215878900da 0x23da19fc3a7067d 0x1cc21d2c3a50746 0xc9c1ad468d80da)) (q (w 0x57458c432786ba 0x23c23982d08d37 0xf2047c0a511e6 0x83c04681950656) (w 0xc0c2298b3485a3 0x1b545688159094e 0x23416888f3013a 0x1e82168c717041e))) (q (q (w 0x53c16886d78872 0x4a44a7812b0d36 0x7f404742d1829a 0xadc34d814f05a2) (w 0x534094894f0246 0x1dc423687a0811f 0x2982168c7c70c1e 0x151c4ed86110eb2)) (q (w 0xb4638b820f05a2 0xb441c78b350605 0x1a6c05180130122 0x4ac38b80a1041e) (w 0xaf421c87a102b2 0x25c36a894f0246 0x534094808f0d3e 0x1e4a047c0e3029e)))))) (q (q (q (q (q (w 0x29343d042d18856 0x1e0a236c7930872 0x11b20ecc1d900e6 0x58c09180f1020e) (w 0x9740ec446d81ca 0x5e4398846d0daa 0x29343c941d98e92 0x58c09180f1020e)) (q (w 0xaac16d859b0daa 0x394147873103b2 0x1b5416d859a81cb 0x1cc4072807d005e) (w 0x10240818626805f 0x83c479869f0256 0x1c5c04d809d012e 0x396045808901c2))) (q (q (w 0x1e4c13b8ae70861 0xf9c3c188f30922 0x267412a87c10ae2 0x97c3e388e308f2) (w 0x11e418087d70c0a 0x4c409b808b0452 0x40e16d81630e2e 0x26c0818275015d)) (q (w 0x226438b82db1002 0xf2070c16301c2 0xe340a080e10542 0x266a01ec163071e) (w 0x40e0b188f3076a 0x4b409c821f1005 0x48c160803d0206 0x2bc39885c30e2e)))) (q (q (q (w 0xf607181630162 0x83c479819f1361 0x50434f812b025a 0x1c5c40087ed0272) (w 0x50c0a2808e815f 0x58c239813a811f 0x2c423088f28163 0x48c05782c1011e)) (q (w 0x25c04e809b02c6 0x7343a4408f8b86 0x4a409c82db1002 0x1f4041869f0e62) (w 0x26c0b18717011e 0x22d44fb407d812e 0x3ec2408a9c811f 0x129c1b280de815f))) (q (q (w 0x1b545688159094a 0x2c63c1876f0f82 0x2c403b8a790d3d 0x1f401e407780ba) (w 0x9141d98742807b 0x83c479869f11a2 0xb4c096812901a6 0x224072814b029e)) (q (w 0x1b5401e808b010e 0x474073871700ae 0x1cc436b811f0242 0x1f621d87c9056e) (w 0x23cc0d683bb0e85 0x4f434f84651092 0x2c623c81471486 0x4ac34f823d041d))))) (q (q (q (q (w 0x38405888030252 0x22c043808901ca 0x1c5c02b86d5007a 0x48408e849701ce) (w 0x1cc436b842f023e 0x1f421d87c9056e 0x1de03b8122807b 0x39c017815d1132)) (q (w 0x1b5c01e842f0f26 0x39c0538076805f 0xf421787930dae 0x3c4526403d82ba) (w 0x10bc3c986d7007a 0x58c082402f805e 0x1411f8b44807b 0x1aac12f8aec80ef))) (q (q (w 0x3dc002892d1596 0xd3409f842880fb 0x154c03e801b0d3e 0x26bc4d681ad08f2) (w 0x101c1648aa3133a 0x1f04109894105d6 0x1d2407887b70b82 0x1e4c1ac80f700ee)) (q (w 0x25045af80050f82 0x12bc0ab830712ee 0x5c009887080fb 0x16c42ec8927105e) (w 0x114c38585f70b4e 0x15c44988615094e 0x1ac41be834515da 0x192432586530cde)))) (q (q (q (w 0x2b2c0de801b0c8a 0x2a8c4d789ad035a 0x125c03e82eb0592 0x24bc25782db0b86) (w 0xd6407b80770426 0x25041838977000a 0x29e26b815716be 0x10c431984b5103d)) (q (w 0x173c48e82df135a 0x1426b80a70163 0xc1c109892f12ee 0x2c2053cb5f02ae) (w 0x84c4978977000a 0xd2422686cc8163 0xdf457688fb04c6 0x192c35986530d62))) (q (q (w 0x2b2c0de801b0c8a 0x2a8c4d789ad035a 0x1f417588670592 0x1cfc39384070162) (w 0x84c49784af0f12 0xd6407b807701e2 0x25041838977000a 0x1f6053815716be)) (q (w 0x17ca053c4751271 0x11fc23d83691262 0xe742a840b1886a 0xccc0b740d3845a) (w 0x38644082b081bf 0x39641a873d0269 0x40e24286fd10a1 0x1892083c52b04ad))))))))) (q (q (q (q (q (q (q (q (w 0xb5c022411d8f9e 0x173c2f786010e6e 0x14c39c879b0e92 0x14a459b85e6808b) (w 0x1143a34053879a 0x177416c40458e3a 0x4c61d384dc823f 0x180209bc3851125)) (q (w 0x280209fc1b512ae 0xa0c165414381e6 0x187418641458bae 0x12dc27b8a1a828f) (w 0x5be1c088b8829f 0x67e484840f0555 0x7661f282410169 0x1dca10fc46511a9))) (q (q (w 0x36c212422980da 0x25dc11d40db81d6 0x8ee1708952845b 0x154211ec06d0f8d) (w 0x86414c42418732 0x1bca12bc2e9026a 0x1b43c44263805e 0xb26036878484eb)) (q (w 0xdfa165c06d0f0d 0xb4e27c84b7161a 0xb66566895d0605 0x32c5a6430d8c42) (w 0xe064a187208693 0x1e821c7c59d10b9 0x10dc3c2439d886e 0x2d4440b80208777)))) (q (q (q (w 0x103e17383ae8813 0x1e0a1c7c38f0529 0x10c643d87ad088a 0x17c3b984450f0d) (w 0x10a2218c0450862 0x11221ac3470926 0x20040a0416982d2 0x11362b382cc888b)) (q (w 0x11b63c1805f0ee5 0x13ba23dc67505b1 0x1b1a23fc565068e 0x70457e44dd8eba) (w 0x14ae11585508a53 0x20c21e7c289079d 0x17408c454785ca 0x17ce2c184ce8aa3))) (q (q (w 0x1b8a313c19b033d 0x10dc372842d14ea 0x192428c82628c93 0x8cc0894519943a) (w 0x17c53a86f28227 0x1b8c21b86e50a32 0x29d45644519885a 0xc3c02f8ac68c93)) (q (w 0xae40e585c30c92 0x10dc372405f857a 0x17e15e805f061f 0x17e02f843b0a31) (w 0xa2e2ed828b1525 0x14410781c509d9 0xaf60768044838b 0x732187c43b061d))))) (q (q (q (q (w 0x97c5a044ed85ca 0x1b8c53a830e8a33 0x192e467837e8c93 0x112324c43b0c91) (w 0x10b432440e781ce 0x146628c86ee8c93 0x192437986d90c86 0x28b42a984f9096e)) (q (w 0x17c51782bf061e 0x17642ed8b3c8c87 0xc3c51681ff0c86 0x17c51782bf14c6) (w 0x12dc27c86490de6 0x28a415083928c87 0xafc321854910d6 0x1924379805f145e))) (q (q (w 0x14621c9c4f9096e 0x28b42a983930c0e 0xc3c36c86e70de6 0xc3e21d864900be) (w 0xc3c25d80ab1591 0x10ec32486f300be 0xc3e24f851a80bf 0xd2e2b28b5d0695)) (q (w 0xc3e46682df061d 0x1e121c9c0130d45 0x5c1c9449f8eca 0x127c4a1878e8727) (w 0x21c1fa451980be 0x4ee00486bf0276 0x192a1fac5d50d25 0xd4228dc4f9096e)))) (q (q (q (w 0x5f41418565835e 0x3ec26b82b1056a 0xecc471417d80ea 0x2bdc33f808f010a) (w 0x1e5425b864f0a5a 0x154c539815102fa 0x121c03786c9123a 0x16f439180750faa)) (q (w 0x3ec3ba8045021a 0x13f402f842d0f0a 0x28120bec4370f3a 0x1a1c0cd8b29059e) (w 0xb3e25b814f0c4e 0x1c14296c8010089 0x249457b4627886e 0x20544f780ef0d6e))) (q (q (w 0xae42e785290c4e 0x16f4022843709fa 0xecc295859081df 0x9a42b3862d06d6) (w 0x3b4152862713be 0xae416780ef0b6e 0x1142de85e102fa 0x1e7427e842d0e0a)) (q (w 0x2a143f840ef886e 0x181c15c80ab0a7a 0x1e74077839d0a2a 0x10dc2168785008a) (w 0x5f62e3881881df 0x14a602285b3008a 0x14042de86131045 0x10dc29480ef0ae2)))))) (q (q (q (q (q (w 0x259c59d452b808a 0xe742b884d70c26 0x189e07784370a52 0x189c16d86690555) (w 0x1c8c03a825f01da 0x10dc3ba80450a56 0x17a295c0ef00be 0x1f9a313c25f03ca)) (q (w 0xaa42db88cd035a 0x16f416d862702f2 0x1c8c076825f0b92 0x3bc3ba852b0572) (w 0x10dc294839d00be 0x146c4b54627808a 0x87c1de8ad908e6 0x16e414d87e109e2))) (q (q (w 0xa6e07685bd0b6e 0xbcc16989670f29 0x5e40d6829b0552 0x15c402f81e5119a) (w 0x1c8c12f8775073a 0x21f40a880ed0572 0xae42e487230c4e 0x10dc07785290a56)) (q (w 0x10b439040ef808a 0xb4e539805e8537 0x1cc4002811d0161 0x1ac03187290e5a) (w 0x3bc51082d300ea 0x17243f440b180be 0x3bc02f88190162 0x17143f440b1808a)))) (q (q (q (w 0x2c6077805f0162 0x2c208ec17d0b65 0x2c602f80ef02ae 0x7f430982cf0899) (w 0xae441189cf0576 0x47407685bd0a02 0x11407784970826 0xb5408f40b18162)) (q (w 0x20041078401050e 0x28b453d85670696 0x1c0c3b284b7029e 0x11402f85bd085a) (w 0x47e05884fd01de 0x125c022842d0a31 0x2c408f829b01de 0x7f4102844c8163))) (q (q (w 0x11415c85bd06c2 0x273a08fc0ef0162 0xae408f817d81da 0x28b208fc0b1008a) (w 0x3bc25b819b0be6 0x14042de80451046 0x47e058811f040b 0x109214dc2f70c25)) (q (w 0x2bd4309834d10a6 0x15ac01884f103e6 0x3b44e781c10486 0x90e14d82a48063) (w 0x125c01885b701da 0x16f402288230572 0x3bc08f80b10a02 0x16dc15e82428063))))) (q (q (q (q (w 0x125c0188243838e 0x11441182b901de 0x47c05885010b7a 0x5dc45582cc8063) (w 0x3bc0e382bd0b6e 0xae42de83610a02 0x5f2058c205008a 0x11415c80b10ace)) (q (w 0x90c125817c8163 0x140415c88230162 0x3bc24b80450b7a 0x10b424f40318062) (w 0x125c0228709145a 0xc6077803100be 0x474018842d0f25 0x3bc02f84af008a))) (q (q (w 0x2c62ad84b48063 0xc408ec42d0ee5 0xc6077805f095e 0xb8c4bb81cf04f1) (w 0xc0c16e83070236 0x3be13e8157055e 0xc414784c30239 0xc208fc05f021a)) (q (w 0x2d5c56541778fd6 0xafc0e5880d0462 0x1426b85150c0e 0x17c018828f021a) (w 0x8e456a417d823e 0x10c413c41c78466 0xc0c17182dd038e 0xabc23a817d0f1e)))) (q (q (q (w 0x5dc07980f702ae 0x1c0c08f827d09ae 0xc414784c30f16 0x130c1dd805f021a) (w 0xc402f810d051e 0x77422888be82ef 0x15ac517817d91ce 0x270c2a585ed077a)) (q (w 0x118c2388a2906fe 0x10dc3c28a2d0816 0x434018828f0986 0x5f20e3c17700be) (w 0xc414783bd0ad6 0x242e9808e82fb 0x17645194009896e 0x15244e1408f8802))) (q (q (w 0x81c146808f099a 0x77456d800f0ada 0x28240be8009034a 0xa3c26185bd145e) (w 0x12dc02f810d0062 0x91c579400989f2 0x3e2b6893b0b7e 0x70c1b884030515)) (q (w 0xef42b588e7041e 0x1c840f1819d001e 0x16f400485c71286 0x13e425b8703023e) (w 0x1e14315878f145a 0xa3c2618177086e 0x71c02f810d0062 0xef427388e68013))))))) (q (q (q (q (q (q (w 0x130c21b8785145a 0x17c0868031051e 0x130c1c0400f82ee 0x17c0868031051e) (w 0x14459081c4811f 0x22c4007808f08be 0x28b4315878f0012 0x12dc27c84370f0a)) (q (w 0x130c2de870302ee 0x17c0868031051e 0xc2004c42d023e 0x1e14004879310ee) (w 0x26216805f086e 0x2bea007c0cd0229 0x6bc00286510cc6 0x14613e80fb0566))) (q (q (w 0xc602f87070061 0x17e1748a310bcd 0x14613e817b00a1 0x112004c0310011) (w 0x3743b140318572 0xb9441a408f8572 0x47e16382ea81bb 0x4be2028491025d)) (q (w 0x45e03580cf022d 0x25dc07b80770089 0x25045af83590b66 0x1ca438d82c5060e) (w 0x1de0ab85c3021a 0x16c195846106f5 0x57c34e80871306 0xb944a6885c82ef)))) (q (q (q (w 0x5f617282bc82f7 0x71629e8b5d0f85 0x1c7a0e3c4af0e41 0x10b40e341cf866e) (w 0x71c21d86d8838f 0x7761448044838f 0x17a0f1c4550945 0x3b4222405f8b46)) (q (w 0x8162a185ca81db 0x90e2ae88590afd 0x41a123c06d0f81 0x41e319845907a6) (w 0x2192125c5cf13fd 0x12d42cf8107079a 0x41e00283b10496 0x41e08384850fa9))) (q (q (w 0x1120c9c1930089 0xa9c022424b8546 0xa2e3e880448513 0x112146c2a50089) (w 0xaac022429b8552 0x3a607480448547 0x11206cc0d90089 0xadc02240d781ae)) (q (w 0x6660cc8044854b 0x11214ec29d0089 0xbb40224287850e 0x66e0cd8044854f) (w 0x1120d0c1a10089 0xa3c16141a38346 0xaae14782c08553 0x6a20d2c28f0349))))) (q (q (q (q (w 0xa3c0d541a9851e 0xa8615080448357 0x11215bc2f70089 0xbbc02242b99046) (w 0xafe48580448577 0x112160c4070089 0x258c02242c39272 0xb3e4b58044859b)) (q (w 0x112169c8630089 0x1f6402242d594a6 0xbb614786c085d3 0x112177c4f30089) (w 0x2bbc02242f39032 0xd2e48f804485ef 0x1121a6c8150089 0x16cc0224359900a))) (q (q (w 0xdee531804486c3 0x88a1aac28f06a9 0x27140224223851e 0x5b60b6804486ff) (w 0x112105c20b0089 0x17fc02242f585ea 0xec63ab80448703 0x1121dec4230089)) (q (w 0xa3c32b44059436 0xbe0178044880f 0x112053c0a70089 0x98c022442394ba) (w 0x67e0cf804484c7 0x11b21e7c3cf0089 0x53c022428f851e 0x23e0478044829f)))) (q (q (q (w 0x2da022c0ed0089 0xeb434940ed87da 0x10c62e786010faa 0xd761d2833f06b9) (w 0x24aa222c0cf164d 0x2804319806b0642 0x120c13e8941135e 0x96c2aa860508fa)) (q (w 0x9f42aa89e915aa 0xa1c153829a80d7 0x113615f84d08643 0xa74208839909a5) (w 0x103a14ec3290b72 0x155455f439985be 0x11460bc89d8881f 0x1a8431083f70a6d))) (q (q (w 0x23bc30d865507e6 0x136c0dd8283082e 0x24742b082b50562 0x1cf20ddc7d51282) (w 0xfde41a81350ba2 0x2b0222fc1b510e9 0x118e2e787d50bde 0x111c33c86950911)) (q (w 0xa22236c5a50c06 0xf4401144718b5a 0xb3a011c265012a 0xaf423a868f0b62) (w 0xb8c13c4095856e 0x47a0d8c1b112a2 0x270208fc3030fd6 0x6dc31043d185ca)))))) (q (q (q (q (q (w 0x127e06780cd05b2 0x15d2261c3890a6d 0x26a431944e793ca 0x4ce099878e89e7) (w 0x13e63c8810d1591 0x13f61e985551139 0xa5a280c2391089 0x39c35687ef03ba)) (q (w 0x1dcc53686c6852f 0x5e40d186ad007a 0x145607382a3069a 0x1b1c0b18105052d) (w 0x68c21c87850b36 0x41628a82db01ce 0x97421c883b0f09 0xa5e356803d0d8e))) (q (q (w 0x17c422988350f25 0xa5c196816d05ee 0xafc211828903ba 0x39c28a82db020a) (w 0x8ac2f8854e820b 0xcb40b682f70696 0xafc144829d0846 0x1fbc404422b8336)) (q (w 0xb54177841b0456 0x41607381050e42 0xad402482850201 0x18c40da897d055e) (w 0x130a115c65106a2 0x7dc3be851d0302 0xa1644a878683ef 0xe3a14bc4690591)))) (q (q (q (w 0xaf414d429d85ca 0xbbe27b86ec85ab 0xfdc37e84170e3d 0x73c24084870ac2) (w 0x1c6c39487d5123a 0xbbc1bf41cf8d1a 0x1c9c34682db05ca 0x58423583f7039e)) (q (w 0x121c346871b0e52 0x1b643ea84810e46 0x10ac390868d0872 0x8c413c887485ef) (w 0x4ac34b820f007e 0x205c1668035044a 0x5f41728141027a 0x1bd439482db05be))) (q (q (w 0x73c37c860d0db2 0x58423585c30b9e 0x10ac39084390d1a 0x1a3201ac2f70e5a) (w 0xfe01a872314ea 0x115410a89bb09e5 0x55c534830908ae 0x173c172883510ba)) (q (w 0x73e23e81e282fb 0x1c8c38d872902f9 0x10bc36c4215806a 0x85601f8721042a) (w 0xbde01f842f0e41 0xe621a5c47313f5 0x894181820f0462 0x4f40a083690256))))) (q (q (q (q (w 0x8960e7845308ae 0xe0c31988591209 0x89448784a7157a 0x1ca42e789bb039e) (w 0xb340ab871b0dea 0x1b6401a87230b86 0xe7c10a82bd05ee 0x1b640ab89a1126e)) (q (w 0x89601a872305ee 0x2cc166c3250d79 0xb6c18480a1049a 0xe341678697008a) (w 0xc74194832b072e 0x89423982c30e3e 0x1b640ab83ff0dea 0xb0401a872305ee))) (q (q (w 0x28601f8721042a 0xb0c38f831d0649 0xfc39080350e46 0x129c1ea871e8167) (w 0x57c35e80b308a6 0x1b640ab82150142 0x28601a872305ee 0x1c7c01a82cd0e45)) (q (w 0x1a5c08583e88167 0xc74059815f02ee 0x1194248812d1432 0x1c8416080a106e6) (w 0xaf417b86d9007e 0x1dc39140a1842a 0x1cc421786d9006a 0xd601f87210142)))) (q (q (q (w 0xfe01a84370e5d 0x1cbc01f81c70e45 0xb7431b4035806a 0x1de30387f0807f) (w 0x822050c21110c1 0x2ce2aa82431572 0x137a084c1090605 0x180432685990cd6)) (q (w 0x158448e41c7935e 0x211402387ea8413 0x8962478a96842b 0xa6a111cb5d0445) (w 0x252166c17502e2 0xde4363809582ca 0x1b4a17bc78f0dc6 0x1bc407d87e5012a))) (q (q (w 0x182421c82f700da 0x1bc204ac2f30c16 0xbde21b84390e0e 0x25417b84370f21) (w 0x11b42eb8a0085ef 0x2764286818b1282 0x1e2c02a8497000a 0x62e13e89e90966)) (q (w 0x1884463895d0ab1 0x1e2c00287eb1282 0x27a40c583230657 0x19e13e84b300ce) (w 0x19c0c5c4390dc5 0x19e17b82cb012a 0x1faa1b9c21504f1 0x29fc3c7437f8172)))))))) (q (q (q (q (q (q (w 0x17e42fb85210c16 0x9e428086010b9a 0xb742378845042a 0x1e2c13e805505b6) (w 0x8cc10a832a80ab 0xa5406788450602 0x72c033818b00aa 0x25417b82cb04fa)) (q (w 0xd8202ac2f700da 0x164a033c07515e2 0x18144e185530a86 0x293c2458aff08f2) (w 0x1b1c305816507de 0x93412f825d0f1e 0xb2c371846900ce 0x170c21c82c5006a))) (q (q (w 0x154055805505ee 0x19e04180aa80ab 0x1db204ac74d0619 0x93601a807f00f2) (w 0x982075c0eb02ed 0xeaa0bbc1cb0b86 0x9861d2855f090e 0x1b92195c61505e5)) (q (w 0x3dc30b438d8856 0x4cc3c4438f81e6 0xa140b441338012 0x1b8c28184370f0a) (w 0x17ea142c5c309f2 0x11d414282db14a2 0x1e1c0b484b3159e 0x181c00487890a06)))) (q (q (q (w 0x1b8c0e584370f0a 0x472142c5c309f2 0x1e140ab811b00ea 0x170c27c86e3086e) (w 0x2b3c0db8094872f 0x1e2c066847505da 0x55c00487890e9e 0x72c37184370f0a)) (q (w 0x6de1cb85c309f2 0x1dc29e840b09a9 0x170c27c86e302d2 0x6dc0e584370f0a) (w 0xf243b94077850a 0x243c4807702f2 0x1de2e184f90dc6 0x2a1a0dbc60705e5))) (q (q (w 0x8740d580390076 0xb6c1e888130bee 0xd428486070012 0x6dc43081b700ee) (w 0x31c3df403982f2 0x6fc356403b9426 0x16b44ed82e903da 0xae4047820b05ea)) (q (w 0x142430387030062 0x13e45af86e2811f 0x31e21b87850b86 0x1944310892d001d) (w 0xb8c406823112ba 0x1bec0638b5705ba 0xe423a808f0ee6 0x181c381874f0f16))))) (q (q (q (q (w 0xd421b878502ae 0x170c27c86e300ee 0x1e240da8132801f 0xe601a800f0012) (w 0xe601c803106c1 0x1d3c3c5806b0ee5 0x3c3c780090f12 0x170c27c86e30072)) (q (w 0x1374371400f8776 0x204c16d843902ca 0x1dca01cc60b08d2 0x11e4527406b80aa) (w 0xc0c0a986c70c06 0xb6c01c84390dc6 0x284c40980350b9a 0x182c234806b0076))) (q (q (w 0xbcc11282228077 0x16c42ec81530d8e 0x10e450986e30b5e 0x14f430584690a62) (w 0x32c23b8a8680ef 0x1dcc37185d9112e 0x14c421c8a13006a 0x1de03b860b08d2)) (q (w 0x1dc29880390069 0xc1a01cc53d0b96 0xda4181839910b2 0x173c0ac8185039e) (w 0x23e0fa803480ef 0xd2063c5b70519 0x77414441338336 0xe9455540d781ae)))) (q (q (q (w 0x1ec01a4185890e 0x44e089884480f7 0x66e249849115b1 0x18040d5c3ad06a1) (w 0x7d62ce8847039f 0x854105c0271039 0x88e0048788843b 0xa1635c81570d91)) (q (w 0xae60a981590dc9 0x265a174c3630911 0x40a176c52f026e 0x18043ea85610abe) (w 0x9c411741038b9e 0x36409e42f587f2 0xccc0c243638252 0x114c262890e830b))) (q (q (w 0xcce0a883c30962 0x5a21cbc5050ff5 0x155c09a439f90da 0xc543ff83a58a42) (w 0xbda1d5ca670d3e 0x121c1fb42f780da 0xf4624b85570faa 0x7fc35983bf0069)) (q (w 0xc2c34883d087d3 0xca436182f70d3e 0xbde18a842b0d5a 0xfa21dfc3bf0d65) (w 0xc74212850509ee 0xbdc19743d1862a 0x1ffc1d2869e85ef 0xc6c212850314ce)))))) (q (q (q (q (q (w 0xe9617b831512da 0x155c1e886610ffd 0xc54361806d0d3e 0xf441d2871487a3) (w 0xbdc18a842b0d5a 0x11f44ce861a85ef 0xe9629c89710d42 0xe941c18389094d)) (q (w 0x840ab87011326 0x864259830b0d22 0xc74359899713b2 0xe0e17b86b70d32) (w 0x180449788591085 0x17341d4837d120a 0x17042dd86c3065e 0x1a44010838309ae))) (q (q (w 0x1adc356831d0616 0xd6a1c1c31505ee 0x6430f803514be 0x109427883250662) (w 0x5cc4b6831d0636 0xea617b86b7062a 0x13fc01a84b902d1 0x10942e086c30752)) (q (w 0xe0c34c86ad063a 0x78a1d4c2f70d6e 0x99432d86530ba2 0x55c38085570612) (w 0xc5418586910042 0x265c29789d90432 0x1b0c19284b30a1a 0x1adc34c86b3063a)))) (q (q (q (w 0xea4359839f05ee 0xbdc35b831d0706 0x78e18a81ff0d32 0xefa1c1c1ff0629) (w 0xe0c0f1831d0012 0x12e416284f4873f 0x1a7c1cf81cb021a 0xc740e586c30156)) (q (w 0xe0c0f18699062a 0x1b420c869e873f 0xbdc35b8383062a 0x1c437f43a983c6) (w 0x1740f782730032 0x14241c1817312da 0x1c541cf8035084a 0x1aca1c1c3150752))) (q (q (w 0xea438a80090fba 0x78e0f18383062a 0x155c17b8b5f0d6d 0xeaa1c1c31503fe) (w 0xc6c4b681e30a06 0x55c35b439f884a 0xbde18a81ff05ee 0x2e404a82c50511)) (q (w 0xbdc44b84e50196 0xd4086861f0676 0x103458381ff0d66 0x1a4421283830e2e) (w 0x25b418e830b0636 0x78c18a86c302ea 0x19dc4c14095873e 0x10ac35b815708ea))))) (q (q (q (q (w 0xd437f809503fe 0x15dc05586ac82eb 0x2ae34f8175012a 0x24ca0bac21b0749) (w 0xd5c25384a508fa 0x264c1b38175097e 0x13fc35984b30e02 0x6402e827303de)) (q (w 0x842128a0f0236 0x1adc0ab817302e2 0x2ac34886c30856 0x2542bb86990616) (w 0x2542fe81ff0d3e 0x10dc35b40ab8d3e 0x1c540f1c4af02e7 0x7fc05586ad0d5e))) (q (q (w 0x10ec3aa40ab8d3e 0xdc421786ad00da 0x1a7c055836d06ee 0x1b40f1875483ff) (w 0x2ac1b6837706e2 0x78e0ff86b50d3e 0x1ab434f8095014d 0x127c359421b83c6)) (q (w 0xd43e18179112e 0x10941cb853d09a6 0x254185831b0d22 0xc5606586ce85ef) (w 0x265c4f283570949 0x264c1b3817512ba 0x2d7c07784b30e02 0x1a6408d81150082)))) (q (w 0xc2c348802105ee 0x1ab421586b702ae 0x1ad410d831503c6 0x1a7c055831903fe) (w 0xddc1b88b3f012a 0x20c0ab06da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,1769950938648330244),(4,2040039),(6,119860593524869),(7,139104932773974),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(16,80273342496881),(17,227504470936384110036926869848439179156593069816594437),(22,596749969941091719748711989381),(23,138548733771828),(24,136901614182452),(25,66498447197157976790220944),(26,1376296),(27,8412706209939791806612),(28,9335137994716412035158),(29,1139543211977130070),(30,828746454008995975),(31,3959857172),(32,80273342496892),(33,32038969464751920242696214),(34,8117351107838545592372),(40,309517049565627119885565108249),(41,4612235519709502054433),(42,1139536065151549513),(43,6509895697),(44,74357719601440902302081201),(45,1031445275376517253),(47,563017029201076269),(48,391835709717291015),(51,9335079406134445023319),(53,1139536065151549526),(54,16979533911),(55,22541666271249),(59,4612163453319438155793),(61,84121834545192),(62,4464589503479815667737),(71,8560118009300698333224),(74,108311694327940),(76,62870636662092568298848391),(80,32988906004525),(83,139102650925108),(86,9076798001593970188423),(87,463924093771915289),(88,309519166071417308204323258414),(89,62129319837743),(94,31133566466692353886437395),(95,262472003489930288054682533909),(99,1022420481855356980),(104,6107619350),(105,138554371768461),(106,122060555886739),(107,828752501658509364),(108,10000425012),(109,16107348102),(110,8389361717),(111,436896997912944648),(112,5839044630),(114,37782843005095835620360252),(115,10268876852),(116,10000310324),(117,118211325599877),(118,72845344589573133771571336),(122,1012666085185398941849200246788),(124,74357719601440902302318798),(129,37782843036624332150898754),(130,8449572657244570042420),(131,4612194973018936000553),(132,368672),(137,262474119663534943666920890408),(139,328791911534084101),(142,16710811720),(143,4575269937132190564374),(146,1787976885251268612),(147,216060074876946),(151,1126020867820282043),(152,495452590437032015),(153,125905154768936),(154,8389492796),(155,68727664648261),(157,594277717488728213050944028805),(159,7382818857),(161,17614360195764927892965315670062587908),(162,4027015194),(163,153825243944818340660871594896876508332036),(164,4543789646985258791548578461524104),(167,1085494519158644788),(180,8412152194057900466201),(181,2150098844208105591415719610859524),(182,1062975421308510260),(183,47833655091207),(185,1121476580557750368),(187,594280434324776486052800307217),(189,68726724927524),(190,4612163453318632742937),(193,454917443333464069),(194,8117233993902369398857),(195,17614319682943736301792859883428847636),(196,486444291670253573),(197,123709420126232),(198,10773132750418941878276),(199,88255274419400942389723140),(200,88255274414892394825711620),(201,95119098552372),(204,92919806599220),(205,1008928926507565152),(207,8560320677882342178868),(208,125905692565556),(209,125905155432500),(210,774711505958502453),(211,1026915284316102788),(212,1026913085091250229),(213,33854018585813373099032620),(216,144296673259828550656315061170883338059782),(219,139104932995124),(220,60480052568111),(221,2535578531065593306040900746682390),(222,10847144907794660253702),(226,9335137995816192131278),(227,272378848977420079788844236844),(228,508963388580765721),(230,4026966057),(231,36876370028338093454901292),(232,2435204417556077133828),(236,557135586046667262227242877063),(237,8389042212),(238,12013690932),(239,56630687899670),(240,508963389520404553),(242,328789163828871193),(244,1842030525804879918),(245,1955571067137462280200),(248,277330607474187983474303238160),(250,4132530071562191487020),(251,110016861775403971802210345),(253,1806001728584532012),(256,918837137985609860),(257,7584145478),(258,1139543211977056444),(260,8389451823),(261,166646381895917574),(262,16107004001),(263,102266259734690),(266,434183),(270,238711122826551317),(271,120409141018772),(273,136903559790678),(274,9445746396615620690065),(276,139102583201864),(277,18611443550924110667645999363486195736),(278,60476293955598),(283,3355828239),(285,68725651234869),(286,1080932088410931287),(287,29139205824517),(288,1135037413527888044),(289,67077793251375),(291,68177841971287),(292,1252047978764632082),(293,846777896962129972),(294,9150242665829321605160),(296,67625804152854),(299,68723033874452),(300,108097937136992260),(304,563006584109260870),(305,138546787024920),(314,1139537163924217958),(315,6912925737),(316,262474118076930293647676858374),(319,9150233644883486949449),(320,29139474259987),(322,1008889889078648848),(323,12550823988),(324,828760198978109492),(325,101166680678452),(326,846777896961998900),(327,8523359615945275932725),(328,279807395833728110513388732462),(331,1139532216121892960),(333,846774597487591476),(334,68726724927508),(335,56631157776457),(336,103916265316404),(337,846777896022474804),(338,101716168220724),(339,12685107252),(340,136351858229301),(341,136351858360373),(342,508966138433347621),(347,16980090932),(348,123155503128593),(349,1139514621251829812),(350,1220660),(351,1022418281489924148),(352,14429610036),(353,120960709066804),(355,4094124054),(356,1139533865389334624),(357,1139536064412590180),(358,103365032968244),(359,8412706204990915739700),(360,138553565610070),(361,828760199649312820),(362,103366039732276),(363,4612185974616713928748),(364,1819512527131058208),(372,12913153249393488019533),(373,37480611392548597437677612),(374,563017030543646797),(375,1085494519157940249),(376,139100905914530),(377,17181941812),(378,42041865988655076600860110466766217356),(380,37480832969673354212917292),(381,508963389251969097),(386,56631359103049),(389,80273342496835),(390,262463237560063796651325702148),(391,170158797780117511031084400113588541530130),(393,14499438108649850052614),(395,896305396087570564),(396,950348591616016516),(397,124804368744580),(400,102815344263220),(402,436889300592959505),(403,11953940559863398596612),(405,1139547061274542132),(407,125358017388676),(409,77379554490037280816373793),(415,8389255239),(416,68727060684848),(417,15089733919008555704326),(418,12027736550504854511622),(420,671089675691434009),(421,923341288442593425),(422,103366442246196),(423,3726571094802340061209),(424,33854018585804027250196524),(425,4612190479866615316540),(426,9334737104521325355032),(428,1112492474402766900),(430,68724778934280),(432,16980049972),(433,990895282853142580),(434,436891499951816712),(436,15053020595190753755202),(439,32040076422542922690969666),(440,932334193106534532),(441,262474118076961819944848523303),(442,62128782958640),(443,986377388634980484),(444,7583506449),(445,9335097462319832473652),(447,3556941843),(448,1044961019980455988),(451,2292174757518692216020673917165634),(454,118207701319704),(455,1751936540608749572),(457,131956026753228),(460,1842040974185308206),(462,138555176222816),(471,1842030525603495980),(472,118210654085172),(475,191323345518685),(476,7637744768020833730696),(477,136903559741526),(478,594281345004146868788713799732),(482,68177841807427),(484,463910896545333273),(487,103365100068916),(488,69218271847701783549780055),(491,74962256284648831390654481),(492,9445818456959444811921),(493,8486511133005321674777),(494,68725651120160),(505,68726725271643),(506,304565289740626086699383488578),(507,37782843005098584399429692),(510,1751949738842415122),(514,8892375604550803234868),(515,76171182140351087295758389),(516,8117414157132810469489),(519,7584145430),(522,7895895594564756512854),(523,68724644716614),(528,56630687899673),(529,950360687451996212),(530,131951194325124),(531,1966243),(536,37782843005095836157313090),(538,9076838533990616522902),(545,277331515939669825596911108140),(546,238718270792998917),(550,70126147029240944149037108),(551,1116971880478351369),(552,90716622331972),(556,20771479608896829021816516559608692782),(557,1139548160517578940),(559,56630687637529),(560,120407261872268),(561,37782842964555741587259438),(563,1139532215585275928),(568,1112490274037334068),(573,262470492037476332792856256544),(575,8892375605649576943782),(586,68727664844845),(592,53332488609865),(596,1368114),(597,1085494519158989007),(599,6510272537),(602,309519165997544756919495245870),(608,68722496970784),(613,139103657795686),(614,8707908163813708087502),(624,3800484196624749502471),(625,60480052338695),(626,328785314934104086),(627,551278205749530051448163509318700694339616),(628,125351506649129),(629,846779545021481100),(630,8389042217),(631,1071984270166769830),(634,12349366324),(636,117658012811350),(638,508963389251854377),(640,7449518127),(645,8191286718313780134033),(647,8389492795),(655,61029808136214),(658,16106971203),(659,68726322380853),(660,16980582452),(662,103915527094324),(666,2535581008456939957900914641616937),(669,62129319895063),(675,8389042196),(678,8389484597),(679,1135039063399170220),(680,75318694191126),(684,32987026743317),(689,13503521126143398363182),(690,277332120254906591233475682343),(695,596759340739570269703627743372),(697,55528894341140),(700,37480722203630075017445425),(702,508967235126427693),(708,7583793193),(709,7584145467),(710,152458630924802334858062705820768063848457),(719,7584178217),(744,68725852823612),(751,138554573168781),(753,15052975561944064507982),(757,563000534513369133),(759,8389607469),(762,22542538678277),(774,8389533756),(780,5839044633),(781,1751958533056086060),(782,1787965337157812228),(783,328801260268757017),(784,1823994134176776196),(785,3318039),(786,1842008532686258180),(788,3350799),(793,262470492037476332793191841836),(794,563003284903239712),(795,32989308690452),(796,9335043388883439091857),(797,3350817),(799,3252517),(800,216195324652363781),(803,3006759),(806,1769972931565568044),(808,1783483730447679532),(810,1819512527466643500),(814,1117010915222388856),(815,26391030702085),(818,12684369945),(819,3318085),(822,3252551),(824,34156249905595844747378692),(825,14794766178158820032578),(827,671076479404343321),(829,1801492083522560018),(830,1837518131762454546),(832,16040583354),(833,3318097),(834,224307217989731),(836,3318109),(837,3318111),(839,76473782543651417588236436),(840,80273342496875),(841,262472306053458114634320543810),(844,1026900988382969956),(850,436892599463739424),(854,963850593599782998),(857,1035908187637710950),(858,684627416702812184),(859,1008886589873487968),(861,887312491557822598),(865,80273342496840),(866,7584096335),(872,17593863946245),(878,141303889002621),(886,127558851682329),(892,68727664943149),(893,40134322102279),(894,309517049860838085356178350126),(899,5838905369),(902,1031446924644434117),(903,7583793197),(914,1010196854899879905402200621122),(917,3154378774),(922,32040076422542923093606466),(929,7305658333200229924999),(938,1117012568181407864),(950,1116972980930379896),(952,7584096273),(966,8892371100950639263949),(977,83572883357720),(978,2150148367250544283765036835766278),(979,8389533741),(984,62129789599789),(989,508967237274173517),(993,1085497268072390852),(997,14647043593583743614985),(998,139105000063164),(999,712723),(1002,1024094),(1005,1117015317564457080),(1007,98530332314965985013850118),(1008,1071984270166614182),(1009,8188207207),(1010,40133852315665),(1013,434198),(1015,84122774044758),(1018,10268639304),(1019,8053653528),(1020,936832844864536709),(1022,16107003945),(1025,855768601864618126),(1027,67077122302031),(1031,3557064724),(1032,1116976830227611700),(1035,120958896832659),(1037,7896039713597162946600),(1040,594278926303732231058777817224),(1042,67077793480751),(1045,7584145502),(1046,6308945942),(1048,4026966036),(1049,7583637536),(1050,8389361724),(1051,463918595274252313),(1054,53332153090118),(1055,508960090515644448),(1057,2271904730338006202848682145497134),(1058,434214),(1060,770086),(1063,53332622778385),(1066,633901773527669423098173751441),(1067,436900845800652817),(1068,8187682863),(1069,109406776270916),(1070,68727664902197),(1072,4026966052),(1074,62129655382057),(1075,16980336855),(1076,56630956449865),(1078,463926291520200745),(1079,999894785526513806),(1081,508960090381426713),(1083,68725986730009),(1086,62126433837088),(1087,9076838540037728886919),(1092,3557081110),(1094,1135039063399170237),(1095,15100198979),(1096,83015275585544),(1098,55529364168745),(1099,328785314934104084),(1101,53332488560657),(1104,68726255394893),(1105,9335115471767049961634),(1106,1044961022799282309),(1107,270245116311126022),(1115,3726571094801937383449),(1121,508960090515644441),(1126,328789163828887577),(1134,140754468438139),(1137,8892267488468502978696),(1143,33551491928950896100589612),(1148,563017031214735420),(1150,10773132750418941878293),(1152,76472675441738631538278548),(1153,328780366661976081),(1154,6509953049),(1155,9076843046387410083975),(1159,8389492828),(1160,8892371100950437871782),(1163,8117414159882596286597),(1166,1024110),(1173,508960089106317320),(1175,794715),(1177,37480611536681379444654146),(1183,7231862348606625349765),(1184,204819),(1189,56631359103017),(1192,247607957346947703477079523334),(1196,1139543212379906212),(1198,1819512527668027438),(1200,563012082607079492),(1203,68727060865084),(1206,108312969494662),(1209,55528894308372),(1210,307042983687532610109160570929),(1211,401455),(1214,6912786473),(1217,120960709066900),(1218,2435204416456364179460),(1219,8389361723),(1220,563005485335814217),(1223,549493036985049138),(1225,463924644199129120),(1227,59380540940356),(1228,55531578957860),(1230,770107),(1236,67076719501344),(1237,22542136057863),(1238,8188076111),(1239,901179),(1242,1085494518219399313),(1244,136354475982873),(1245,8389091360),(1251,76473782489603824617488516),(1252,360328106927792153),(1253,887253111956381721),(1256,262471701406026817888745537580),(1257,6494042131851214160008),(1260,56631627382820),(1264,108306794856456),(1265,95669055668379),(1266,14942340134597927993410),(1268,6912622639),(1269,436900846203641888),(1272,14832083052),(1277,8117490733720645304465),(1278,8892267488468502978700),(1279,8188207151),(1280,17614360195764927892965315670062546948),(1287,40133852299281),(1289,9445872513900143747292),(1291,7583686688),(1292,120960977502356),(1295,68727060865116),(1297,1085497268072390820),(1298,9445854497302611009720),(1299,6789122479188201316485),(1301,8892253978219376681096),(1307,53327991848980),(1310,127558851764311),(1312,981897982155882520),(1315,8389533749),(1323,53881573187643),(1330,9076838537839242788999),(1331,9335137996365948010660),(1332,8187772975),(1333,8389533799),(1334,40134926172177),(1335,6912647209),(1338,8389402711),(1344,76473745654669071571763384),(1345,140754468945981),(1350,262463237744553761983627837444),(1354,454892702778163205),(1356,138004280434854),(1359,47833453633555),(1360,463918595274121235),(1361,4094124070),(1362,6912614447),(1366,47830433693704),(1368,5838782483),(1369,1008890439305035872),(1370,360328103773405189),(1372,62127776063527),(1375,901142),(1376,262472003526792244406432153644),(1379,8053768216),(1380,16710811672),(1381,252559716987521837668862312452),(1382,3154452512),(1385,7382687823),(1386,508967237542551600),(1387,7382769751),(1388,1008926177124515936),(1390,1153060608667254963),(1393,32040076413534073967444034),(1394,67077793480783),(1398,13503521126143398363185),(1400,454892702644117512),(1403,9076870068535266394247),(1405,391853302507315220),(1406,74357830281905344559308966),(1410,56628070391816),(1418,29140078297108),(1423,74357719601440902302130351),(1425,2292164849161604518157858751168516),(1426,433309843793433652415088869380),(1431,76171182140351089174904980),(1441,1044962114592628775),(1442,262463237855265752722788368388),(1443,433311053604868139712348897324),(1445,3557154857),(1447,1819516378978623520),(1450,1139536614974398628),(1454,125908712800453),(1455,6510051353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691746 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66a055c5dd025d 0xae414240ef891a 0x5d60b38a26825f 0x8920cdc36b0f19) (w 0x2c01641e382ca 0x7fe2888442805b 0x6e210dc0950761 0x109c1de41b98ac2)) (q (w 0x2fe18880be844b 0x1022142c5131085 0x27c0ec42b982be 0x2c62ae80b0813f) (w 0x9820ecc5cf14d1 0x12cc2704261867a 0x9b6136803485ef 0xd2137c26f0069))) (q (q (w 0x64c01a4195832a 0xc4628380348327 0xd218ac5050069 0x13fc01a433d89f6) (w 0x9ce139803486af 0xd2134c2690069 0x20c01a426784ce 0x20604080348107)) (q (w 0xd203fc07f0069 0x66401a407980f2 0x79e0f380348333 0xd20dfc1bf0069) (w 0x70c01a41c18382 0x65e0cb80348387 0xd20cec19d0069 0xc401a42a5854a)))) (q (q (q (w 0x7b60f680348063 0xd20f9c1f30069 0x72c0d3403583de 0x6960e581a4834f) (w 0xb120d4c1cb0351 0x72c04241ef8396 0x72e0e582aa810b 0x5da155c57107ad)) (q (w 0x10c18141778ae2 0x29bc3594043860e 0xb16212831509ee 0x134c290821b121d) (w 0x10bc35a83c902f2 0x13dc36186b3058a 0x109404a831b062a 0x6941d842c58082))) (q (q (w 0x134429082270bca 0x25418d84cd0b9e 0x104162837106ee 0xd9e09984d0844f) (w 0x1344290817902f5 0x1041b88377099a 0xc6c04a82c506ce 0x1b74020417b844e)) (q (w 0x10e453a86b6844f 0xb16020842f0d5a 0x5f21b5c31506cd 0xdb602086910616) (w 0x1ada1b8c2c50d6a 0x149a1b8c3710856 0x20d409a83890206 0x104348830b05ca))))) (q (q (q (q (w 0x40e1b886ad092e 0x1ad4081836d0d6d 0x12bc35a4103858a 0x5ce3b68173058a) (w 0x1db40b9842d0d59 0x7c642c81f082e7 0xad4141823903e9 0xaf415141f58562)) (q (w 0x7bc27a817a86db 0x40c16286b502d2 0x1adc20981730b86 0x2f413c417b8856) (w 0x1b4415980bf130a 0x10a407881150e56 0x11e420985ad04f6 0x79c1208596817b))) (q (q (w 0x2f414d828d0326 0x1a4418582cd062e 0xf0c1ee89870bc2 0x18d425184a70746) (w 0x86c44d801904e6 0xc6c1b586fb0d32 0x10ac35b8157084a 0xffc04a81030d86)) (q (w 0xb0c02082c50d6a 0xc0c16d82bd02f6 0x1adc0ab8103012a 0x89c16286b50856) (w 0x660b9842b0b86 0x109405ec3570dd9 0xb1435a80190d5a 0x45421086b2822b)))) (q (q (q (w 0x6435682c50d6a 0x12540fa41158d86 0x117c0b9c5cf0c02 0x104010811501f6) (w 0xb1435a80190d5a 0x27c420840218d32 0x148426881710632 0x1acc06587c309ee)) (q (w 0xdac361883715f6 0x40c00c86ad0042 0x25418d82c50d6a 0x2b2a00cc041084a) (w 0x860258337022e 0x3b2020c5411445 0xc542c8409584e6 0x1264121863281db))) (q (q (w 0x4562e784570906 0x45e1378269041d 0x5c629f832909a9 0x1e4a0bdc2db06d9) (w 0x108c20841e7826a 0x86e03686f283eb 0x2292113c2e30e1d 0x67619e84b7033a)) (q (w 0x9e2120c2a50545 0x9bc04742438472 0xb0e10588608567 0x18042f782d70ee9) (w 0x104c16487a10b9e 0x149a162c43b0f3e 0x104c16487a10ea6 0xb36162843b0f3e)))))) (q (q (q (q (q (w 0x35c2388af707a1 0x674152813306ce 0x35e07384b7067a 0x75a185c60d06a5) (w 0x1cc12e82ab0aca 0x1fe4559886e80e7 0x1e741a883e70462 0xd2c56c809d020e)) (q (w 0x57410f80730d92 0x35c18582db05be 0x17bc23c84870aa6 0xb3407386030c02) (w 0x173c3cc87530eea 0xb243d082c50f2e 0x1ce21d879f0826 0x173c2978ac10c05))) (q (q (w 0x1834297828481af 0x18040fc82df0a1e 0x7641a841078b9e 0x173c2f786010c1a) (w 0x14d40bc824083f3 0xd4406b8137098e 0x121c2e785ef08c6 0x640518ad881af)) (q (w 0x4ac107808d0122 0xd8c0a0813d025a 0x11cc56c408d8e0a 0x4a409680190146) (w 0xe6c100409190de 0x2440a6813905fa 0x18940ad801b0152 0x243c29783690c76)))) (q (q (q (w 0x3fc437808d08a6 0x25dc0b9830701e2 0x38c06b82310aba 0x41c0fc82db02ba) (w 0x1f3c23c8485090e 0x1e5416686030c02 0x1d4c2e782c500e6 0xb243d0810d0f32)) (q (w 0x1ce21d879f0826 0x1f3c4f4811312a1 0x9f40e682150602 0xac014880e811b) (w 0x24617086368057 0x28e20f83a70839 0x180206bc38903fd 0x23a083c5cf11de))) (q (q (w 0x6fc026820f0326 0xd5c0e08afc809b 0x44e41b87b6811f 0x62026c04d03d9) (w 0x3600b8013001a 0x133a009c1970081 0x40a00bc54b032e 0x1e12020c07b0102)) (q (w 0x2c540a1407b80e6 0x40e15281048103 0x15209cc09d0019 0x7440740398072) (w 0x76015892b003e 0xfc20a6c1930565 0x2dc1dc822f0722 0x1ec37240b78112))))) (q (q (q (q (w 0x741e98b2282b7 0xa1c1254193800a 0x9a40e081f2832f 0xe5444641f386ae) (w 0x59e0b389fa83f3 0x7fe07489170535 0xe3c088863d0321 0x19040eb41118bea)) (q (w 0x1a432f8aac8323 0x27a40408a3680d3 0x1632040c15704fa 0x1fc21241d780e2) (w 0xb74040420180f2 0x2060ab823f1062 0x8be09983150069 0x5400580110031))) (q (q (w 0x1fc04383b88017 0x560aa89028023 0x225a04ac08b0129 0xc320aac07503d6) (w 0x55c27289ab01e6 0xd820f5c27d088a 0x92e2e1824183de 0x7c212ecb5d1305)) (q (w 0x63a155c9bb00ee 0x2d20c7c61d0172 0x4e60af8a2b0272 0x4e4159c3e70019) (w 0x1802162c2731456 0x1812166c5170a26 0x89c13c42e18a02 0x1f8c060819285fb)))) (q (q (q (w 0x11c2eb82dd028a 0x30613e82b1108a 0x11f41e5849d08f5 0x73410a8b44861b) (w 0xc5e16681cd9696 0x174162c15f0589 0xc66507811b0da6 0xc6e241855f0c09)) (q (w 0x17e445185af002d 0x2c17887ab0a7a 0xdb619286d2802f 0x1d542b480ed07ce) (w 0x14f400b826910ce 0xe244cb87ab062a 0x24bc499837d070a 0x1ef42f087b50636))) (q (q (w 0x10bc37887810ed6 0x120c4f5401788a6 0x224421443719266 0x1d544da8347089e) (w 0xdf42e088670fb6 0x5c497837106ef 0xffc3b587bd0bc2 0x10bc378878102ae)) (q (w 0x1e0442b86d2802f 0x8d611a83508707 0xc4e1a283130cd5 0x1eec22e8689169d) (w 0x55c3de87b50aaa 0x21521a2c78107a6 0xc0c0ce86d305b6 0x10a4078865d0fca))))))) (q (q (q (q (q (q (w 0x29941c980db068e 0xdc41be87db10ce 0x1dac3de85e108a6 0x125c30a815707fe) (w 0x5c3c0842f0de2 0x1bc42f083450b82 0xd1600b87c5085e 0xf4c1a2847d0949)) (q (w 0x10bc37881570f02 0x5e21680170f8a 0x21dc1a2c413158d 0x133a00bc0170f92) (w 0x10b400b4347867a 0x2b3412a84e6802f 0x55c4dd830905b2 0x1e043b587bd05ca))) (q (q (w 0x5c22b842d068a 0xc26249870c85b3 0xfb406589fd0c71 0xe0c08d815f0116) (w 0x1d40ab887d0f8a 0xd2a1b8c00b0f02 0xe0c1c7c15f0cee 0x1e043ed837105b6)) (q (w 0xb643e4847902ae 0x260a1c8c453002e 0x1f1406d83d31396 0xdc416d838e81b7) (w 0x55c1c189b5001a 0xffc532886701b6 0x24ca1b8c7810b82 0xdc423e848306ee)))) (q (q (q (w 0xe443c08a6501b6 0x5c22987b50b82 0xffc0ab876b0f7a 0x21206dc2d90f92) (w 0x15a409c83c1009e 0x16c13580a507ce 0x2c433863904ba 0xc7443687aa809f)) (q (w 0x1f141a48983009e 0x4342298383107e 0x1e041c887c902ae 0x13e00b82d901b6) (w 0x120c49983851391 0x1e04027847d0932 0xb643b587bd002e 0x5c21786f0802f))) (q (q (w 0xfac0064017885a 0x10ac3cf404f87ca 0x25200bc42d002e 0x99c4e940858106) (w 0x29940ce8018812b 0x2992052c3ff0b82 0xcd424440db8b82 0x8dc55c822c8273)) (q (w 0x11cc232800c845b 0x2c4f18032846f 0x5c43987808067 0x976378879f0f8a) (w 0x11f41e58b470c71 0x128c25384a10da6 0x2c3b587bd1136 0x32c5af82e305ba))))) (q (q (q (q (w 0x1f2423a88670632 0x1e7c0ab801701ba 0x376378825d0f02 0x128c25384a10619) (w 0x55c3b587bd002e 0x3743cf86f10f02 0x376005820e802f 0x14b2107c00b05e1)) (q (w 0x2c35d425d8016 0xaee00582ba84d7 0x228a169c00b05a5 0x2c48042d98016) (w 0xc36005863885e3 0x45a022c00b0089 0x2c02641178016 0x5e21580168017))) (q (q (w 0x5e00b810d0689 0xf601e81750ed9 0x25410784eb01b9 0x9b40ca80b6809b) (w 0x21c04a804d041e 0x5e2168016809b 0x2de3da81c90f01 0xd1a0cac1af1199)) (q (w 0x934162420f896e 0x5c3838790849b 0x524186426d8de2 0x1d0c06a84248293) (w 0x2d441083b3076a 0x20c02682670382 0x136186809b02c6 0x16dc56e84c9163d)))) (q (q (q (w 0x19c20888030b5a 0x154c20181290192 0x72c302803d0246 0x38c186809b009a) (w 0x3c4369816308ea 0xbec3f587710f6a 0x1f24240826d0f02 0x18543e280170f22)) (q (w 0x216c277403d892e 0xcbc18a829f0f6a 0xf0c2008411063a 0xb143408245010e) (w 0x524103809511c6 0x9cc18680850106 0xf4240884f0da6 0x38c23a87eb01e2))) (q (q (w 0x125c3c0815d0f92 0x13613680170f22 0x19c0fe81a512b1 0x48c23a830d02ea) (w 0x1ed413f815d01c6 0x3c4026894b0396 0x120413687810fd6 0xf400b87c90f22)) (q (w 0xf600b879114ea 0x372026c4750619 0x20c1624067812a 0x25621c879e8107) (w 0x1eda01ec26d007a 0x1e4c3e3878305f6 0x13e437140b58012 0x3e00787928193)))))) (q (q (q (q (q (w 0x356004843b0dd1 0x1fc04384610589 0xf443b800e8253 0x5c01e83bb002e) (w 0x4a609480188293 0x299a0a4c7070291 0x163a0baca130b5e 0x9c42a080890ade)) (q (w 0x52406a41a583fa 0x16a4540426d807a 0xc140644271944a 0x32613680170292) (w 0x1fda136c94b0dd1 0x56a064c1490192 0xf400b8149086e 0x140411640178192))) (q (q (w 0x25dc1b9403d84fa 0x55c42282cd060e 0x55c18182e305ba 0x5262ac82948193) (w 0x11241ba83cd0d25 0x27fc4bb82e11572 0x89c0a482dd04f2 0xac43838845042a)) (q (w 0x9f4064879d0f32 0x85417e40c9800a 0xf4c0608845007a 0x32437786eb0dca) (w 0x14045528ad48183 0x18844ae8b5e8193 0x55c06780cd0df6 0x83404089e9045b)))) (q (q (q (w 0xab213fc00504fa 0x9c0668a010432 0x1413e8861052a 0xab6109857c8433) (w 0x180430a88dd0f41 0x26bc10c82db14d6 0x1e743cc855513d2 0x30413e85c304fe)) (q (w 0xa440c74219802e 0x18fc158892f0d8a 0x15ec27189af0ca2 0x742aa80c90f62) (w 0x1bbc37586e507a6 0x9f400280c10432 0x12602483128183 0x260c18e861f0d4a))) (q (q (w 0x225c27280cb08ea 0x5c036878f000a 0x3240be87c68193 0x140ab815504be) (w 0x30453780c1041a 0x27241d080488193 0x11d44c1831d0c3e 0x1444b81190196)) (q (w 0x5c164806d00ea 0x1fac07983168093 0x1412f81e502fe 0x326064879d0182) (w 0x2b20aac0050a4d 0x11d400682b90926 0x5dc5aa86b910ce 0x1b9c16d8179096e))))) (q (q (q (q (w 0xf4c4b98831101e 0x5c1ff86e90b82 0x5de37983550dc6 0x24ac032837f04b1) (w 0x32c23a8983063a 0x1bcc1aa86e302ee 0x1bbc06086e5003a 0x13f400285270192)) (q (w 0x32437780c10dca 0x30613a87b680cb 0xe1a064c42b00c9 0x27fc01e82e10baa) (w 0x11c4a081b1007b 0x15415787eb0976 0x1e4c3a7849704fa 0x732023c0650192))) (q (q (w 0x5fc079c7eb01e6 0x11c002825f03ca 0x20aa023ca47059a 0x27fc1e383cd07ea) (w 0x175409c40b38166 0x1a2c2aa86010406 0x15544d786050caa 0x4e4156870e8273)) (q (w 0x149403284970166 0x1e2a023c0470aaa 0x1c1c03280470856 0x2ce06d8018808f) (w 0x83c3d481d9030d 0xa7414c852102f2 0xb943b387b90f66 0x4e600b806d0f8e)))) (q (q (q (w 0x21743d484bd06b5 0x101c1288063041e 0x5e40b080211596 0x3ec0ed8889011a) (w 0x1b43e382e50f66 0x32c3b387b908d6 0x5c09c80cd019e 0x19402380c90f1e)) (q (w 0x8ec35381f68043 0x2bec0b780510686 0x1e3c03687c70042 0x1ee43b380170192) (w 0x10ac3c74021808e 0x18e023806500a3 0x21a420b8257020d 0x41a046c091066e))) (q (q (w 0x2b8c2d1823b0bd6 0x2341b480cf01ea 0xcdc1308869082e 0x18c03687c71542) (w 0x1ee43b38065092e 0x8600b8021008e 0x11e01080c90dc5 0x20c405d844b024d)) (q (w 0xb740a2899d0c8a 0x85401e8279037a 0x125c13e82af044e 0x1bbc375800500ca) (w 0x554379403d8042 0x8401e806386aa 0x1bbc535821a807b 0x11c00b8021007a)))))))) (q (q (q (q (q (q (q (w 0x1bcc52386ee807b 0x29bc010804706aa 0x1f43cb4021807a 0x1f4364403d802e) (w 0x9cc25481ec808f 0x203c0bc8a0f008e 0x1961ab827d002e 0x1bec18389771595)) (q (w 0x9f4054812f055e 0x854592804c811b 0x11c03e82af0f42 0x32c06780cd011a) (w 0x170c01e82a900ca 0x5c13e80050042 0x11e26587b6807b 0xe621580390f25))) (q (q (w 0xf61668021007a 0x374055819b0019 0xf2032c08f046e 0x140f5403d8e0e) (w 0x23e3d7803d011b 0x23c023c0470f2d 0x6b41988910811f 0x5e418e81d50c3e)) (q (w 0x1d429e89590f86 0x2ae274808c8123 0x43c16382131519 0x2bc40d98281019e) (w 0x6044b9834f112a 0x2ac0248795116e 0xf42748075000a 0x23c01e80210122)))) (q (q (q (w 0xb243c5808c8093 0xe401e80170092 0x111407940398042 0xe43e0804984fa) (w 0xe6383803d000a 0x12ac25b801300c9 0x55401c403d8b82 0xf7c17486048073)) (q (w 0xd7c1ad833509b6 0x1a0c34587cb0056 0x257404086511402 0x144a0821705ba) (w 0x27a44078831108a 0x19650782cd04fa 0xe2040caa51209 0x196010857100ca))) (q (q (w 0xc9a040c0810459 0x18843e5833b05ee 0x202046c6510cce 0x522040c005059a) (w 0x27a41588215168a 0x23e06680cf04fa 0x23a046c08d0ca9 0x24601c8065059a)) (q (w 0x204048888f0ea5 0x232032c03900ca 0x50a040c2091376 0x1e82046c27d13d2) (w 0x1084032409180da 0x256437940398072 0x814019406582f2 0x9cc1838151025e))))) (q (q (q (q (w 0x8c44bb846704de 0x5e413c847f03da 0x85416d82dd035a 0x211440782a90de6) (w 0x142e185271062 0x8437483570dd6 0xe437180170072 0x95c03286e68067)) (q (w 0xe401085730532 0xe4374803305c6 0xb6c4e389828067 0x2a64233803d0036) (w 0x6b412c88a708fe 0xd5c422837f042a 0x32c37180210dd2 0x1bca019c0390066))) (q (q (w 0xe400280330a4e 0xb8c05083008067 0xcc01c806280cb 0x16142c381ec8067) (w 0x16942e68a830bf2 0x203c16d84b302f2 0x2e4062816b031e 0x18bc31f82490006)) (q (w 0x27a4010864d0ca2 0x170c15487eb04fa 0x1bac42281ad042a 0x5c0198475000a) (w 0xb0c01f40638072 0x8543f5806305ba 0x18e01c86f30072 0x1fac2a3821d10c1)))) (q (q (q (w 0x126c4dd40a185ca 0x201c22a89d10c66 0x28403140ab8b9e 0x392031c0650072) (w 0x21a441a82090156 0xb9419b8261082e 0xe410d86eb000a 0x2ae00b803300c6)) (q (w 0xcdc2e7805f1079 0xe4019821b0156 0x39202fc01700c6 0x17c172826110d2) (w 0x5c01980630436 0xce01c86eb000a 0x22540bc89590dcd 0xcc01c802110c2))) (q (q (w 0x18e25581c480bf 0x176c17a89fd01b9 0x150c1f6845b0116 0x3ac0af800d0352) (w 0x60453686b9136a 0x11d443380630dce 0x170c24b805f05b6 0x5c01980390042)) (q (w 0xe4379842b0dca 0x8427680328043 0xcc53780390dd2 0x86a010c0390dc6) (w 0xcc010803909da 0x1f400b4021802e 0xe61b988448067 0x17e3b9842b0ee9)))))) (q (q (q (q (q (w 0x843bd80210066 0x104c14780c08067 0xce00b80210066 0xcc3bd80050091) (w 0xb7404640338042 0xb343f580650606 0xcc0ab823f000a 0xc2405680188093)) (q (w 0x16e1ff8b5d00b6 0x1e2a031c229002d 0x263c301408d848e 0xf841c583690baa) (w 0x211413e855f09b2 0x18142cc81308157 0x2b61668601038e 0xbe40558153047d))) (q (q (w 0x941db80ad0aaa 0x1a0c344802b152a 0xfc4ae81e90c42 0x20c44f48941042a) (w 0x9f4032808f101e 0xcc0248413059a 0x1d2c01080630042 0x9601087830042)) (q (w 0x24bc0588115121d 0x5f2015c91d0faa 0x94010854d0e96 0xce22b8724804b) (w 0x1c1c01fc42b0ee5 0x9401087750042 0x9401086e0804b 0x9621c807a8043)))) (q (q (q (w 0x10cc01040498042 0x10bc03d40498092 0x1ca024c0490042 0x82c14a40638872) (w 0x1ce010810d0526 0x8436380e30099 0xc1c0ac842f0f26 0xb7401c82310466)) (q (w 0xabc10a82cd00e6 0x12401087eb00ca 0x14293827d09ae 0x64c3e3403989ae) (w 0x3fc3c1884906ae 0x29d42408a3d01fa 0x12401c806d0fd6 0x1cd201cc01709ae))) (q (q (w 0x20d43ea85110712 0x29d41728005026a 0xa7c240802480f7 0x8403d80c10f06) (w 0x1ee00b806d0072 0xe24220849b0861 0xc0c09a88350faa 0x1ec172878b000a)) (q (w 0x45c2c28034811f 0x173434785f70f9a 0x12ec25981790b4a 0x1040c7880f0256) (w 0xc05c80c5027a 0x14080815d102e 0x9f401c8789021a 0x21140d682150fd6))))) (q (q (q (q (w 0x1e4c23a802101c6 0x188c31f807b011e 0xb6c16e895d0ca2 0x1943f5821500e6) (w 0x1e2413e89e90f16 0x282001c03900f6 0x8201cc021021a 0xe0018041885e)) (q (w 0x1e0c56b80df06a1 0x105203dc0410f26 0x1b423a86c7102e 0x23e0208021002e) (w 0x1e0c03d801d0249 0x194402e808f0f26 0x38c16d82dd0246 0x6cc078807302ba))) (q (q (w 0x19442287eb00ae 0x840028b4b14de 0x5c13e808d0006 0xc2e181cb0082) (w 0xe01c8049002e 0x3610f834b0019 0xc5415282bf14cd 0x1a00bc0030266)) (q (w 0x8ac31782550322 0xcec14180c30202 0x25f42b082af056a 0x1409f855f036a) (w 0x11e4122850a803b 0x2a6430184cd01ba 0x17e42e685d90bb6 0x5b415087ef0816)))) (q (q (q (w 0x12dc0a789590f86 0x1b1c00e80c109ee 0x15c4046810d00ae 0x8a4082853d004a) (w 0x10bc017806d0206 0x125c19540218006 0x1f32020c0030073 0x102024c003056e)) (q (w 0xbc01080250b86 0x1f82010c003085e 0x1ed42a9833d0382 0xaec24082fb0c0a) (w 0x10ec3e280950006 0x5c14482a30fea 0xc0738133054a 0x159c57b896c802f))) (q (q (w 0xb640ae83630b4e 0xc0248475056e 0x12dc0a789590f86 0x252c29e87b509ee) (w 0xe421d8003002e 0x9427c843b0006 0xc017842f0042 0x26bc26d89e0802f)) (q (w 0xbac157836b03ae 0x250413d85b712ee 0xb6c14d83070212 0x55c3e0876f0606) (w 0x15c43c180170de6 0x1edc15e80030266 0x860018793007a 0x57c006887f0f6d))))))) (q (q (q (q (q (q (w 0x1b541e4801901ba 0x5e40d081a3050e 0xa341ac80c700ae 0xc0c16d82c10546) (w 0x8444b81ef0196 0x5c37981570b86 0x8600187830f26 0x2d7c03e858b05d5)) (q (w 0x96c12980258006 0x843e3830704be 0x5c37981570f82 0x5c25786f28043) (w 0xb443d040218042 0x1bb406040218042 0x104c18a87830842 0xbe00b86f30042))) (q (q (w 0x103c060833d0dd9 0x3ec209802f0f8e 0xbe00b86f30042 0x843c182ef0225) (w 0xe601780170de6 0xb1c02581470ce1 0x18644a082b50ab6 0x3ec55f830101a2)) (q (w 0x1f1c020c25f00d2 0x1f043b7802f0072 0x8600b86f30042 0xc5453385af0091) (w 0xbe00181330a7a 0xe600185c30655 0x1b4371805d8856 0x19600b8021005e)))) (q (q (q (w 0x172034c0030655 0x8ba017c021005e 0xc13481bf00f2 0x5c01d843e80bb) (w 0x8403685c3005e 0x170c24b843e80e7 0x12b4133809880f7 0x58440b82b90402)) (q (w 0xaf415b82f3009a 0x1b43c783790d8e 0x1ec3c282970006 0x8400b807300da) (w 0x92a017c02f00ca 0x16b402d404d8006 0x11d415e80a70536 0x16e00183cf10ce))) (q (q (w 0xffc19683090165 0x8400b804c80cb 0x10b43e44021805e 0x4cc02d402f8042) (w 0xbc15b802f0006 0x5c120405b8006 0x10b4001805b005e 0x16e2e08434805f)) (q (w 0x4cc305831502e9 0x2dc3e240738006 0x27a03dc46900e6 0x9ac00682f10402) (w 0x59423482b7102e 0xd9c23480730006 0xc25b833d06f6 0x1e043f286d3057a))))) (q (q (q (q (w 0x1e7c03d80fb0006 0x1e4400b86f1095e 0x1ce01087c9005e 0x1cc00b82410f91) (w 0x3a010c0030042 0x1bcc1ce802f095e 0x9c2039c021002e 0xc18880310c0e)) (q (w 0x1bbc17d86e080f7 0x1ba421b815b00f6 0x252c0ad407b8012 0x243748437011b) (w 0x8400b800f00f6 0xd8200bc02f00e6 0xc03980210062 0x23e257877480f7))) (q (q (w 0x1de204ac003036d 0x10dc3ba8009015e 0x20dc46187b28133 0x1e5a04fc0090902) (w 0x25404c809f106e 0x3c00b800900f6 0x1cc0108437005e 0x4d416d800c802f)) (q (w 0x16540af852107ce 0x1dc08b86b90b1e 0x154c2af82bd0642 0xc37586e9123a) (w 0x5c01e8315085e 0x292010c0030266 0x1f5437484790582 0xc00b86ef14d6)))) (q (q (q (w 0x860028021085e 0xbe00181030dc5 0x178424b86110041 0xbc217838d002e) (w 0xbe53a80168043 0xc8406e40738042 0x143c1a88231057a 0x1ba410780130a42)) (q (w 0x17bc3ea82d7090e 0x173c2b886e1123a 0x4e00180170266 0x7f422981610089) (w 0xe542a785df121e 0xcf410783670a42 0x1bbc53586e9096e 0x1cc0ad84390026))) (q (q (w 0x104c09980170bc2 0x21ba009c0030042 0xf9c11887f90fde 0xb7c006822b013a) (w 0x15c400e835305b6 0x17bc0ae80e7000a 0x1622006c0030b9e 0x343c7802b05be)) (q (w 0x11e424186c70bde 0x1dcc48e87d500ae 0x173c002842f0f16 0x1e5a010c0170026) (w 0x10e43c240738856 0xa6a010c021085e 0xabc0e9827b02f2 0xb7c11a8351035e)))))) (q (q (q (q (q (w 0x9dc1a985ef05b6 0x173c002891d0a26 0xbc031407b8006 0x3ac00c40218042) (w 0x1ae416089b501b6 0x1bac00e80570dd2 0x11e42b886e307fe 0xe3400ec0030faa)) (q (w 0x18e37180170dc2 0x195421589e50dc9 0xc1c37082df00a6 0x24742ae85ef0b12) (w 0x18c377825f0faa 0x1bac2e780050dc6 0x1e8c03d4063802e 0x5c2b887d5090e))) (q (q (w 0x1b8204ac00300c6 0x162418386fd00a6 0x97c3ea891d0aba 0x1bac03180950dde) (w 0x5c2e780050042 0x7e426840138026 0x5c2f0833d041e 0xaaa010c0030266)) (q (w 0x14e48281570bde 0x14a031c5cf000a 0xf42e78779100e 0x143b9877b0eea) (w 0x5a029c77f002e 0x1f43ba409594d6 0x14e02980950ef6 0x64196807f127d)))) (q (q (q (w 0x57c0d280dd00ba 0x4cc15e82c10642 0x5a02ec003062a 0x25600982cd00c6) (w 0x2660ee80d90511 0x5c2e788070129 0x2041e18ab4812b 0x4bc2ca8071141e)) (q (w 0xc8402e81170d92 0x17bc4a08553057a 0x142f086110c02 0x173c0098133021a) (w 0xc543cc84d7002e 0x14c04a879d0006 0x201c03140538026 0x4c029878b0f0a))) (q (q (w 0x1f2029c0170b9e 0x14c009803d0f5e 0x18c3dc807c80c7 0x1e72031c0530026) (w 0x14c0318797007a 0x1e2c03e878480c7 0x14e009805300c6 0x17bc4d682ab1209)) (q (w 0x18e2e7800502ae 0x83404aca6b00f9 0x29204ec571002e 0xd9c1ca83cf01de) (w 0x12dc19e820f0042 0x4cc04e8a6b0f2e 0x2760018571002e 0x2743c580950f09))))) (q (q (q (q (w 0x14e0098053002e 0x26e204ec3990605 0x14e00980530826 0xa6c04985b70809) (w 0xb6c00d80a90282 0xc1c181808103e2 0xc540b880051376 0x25042e785ef0266)) (q (w 0x20600182bd002e 0x79c1f983990bc5 0x1b1c1f780ed0a42 0x45c0b0808102a6) (w 0x10ac15e846b0642 0xb3424b81330bc2 0x157c2a982090faa 0x5c01f85cf0c02))) (q (q (w 0x9ec16a403f8006 0xd4411c82af0103 0xfc1a982db05be 0x17bc00282cd0266) (w 0x1f542e78601075a 0x14c0288003002e 0x136c3bc403f8026 0x180437680e1056a)) (q (w 0xc54028c0fb0b9e 0x90a029c77f002e 0xad428982830672 0x180415880e10bde) (w 0x24e07d85cf0842 0x4c01f801700a6 0x19ec04085a4807f 0xb7c1cc81fb0d0a)))) (q (q (q (w 0x29ac4a089ff05b6 0xb3430687d50df2 0x5c09984bb0b9e 0xcf43bc40538006) (w 0x3ec049840f00a2 0x83c0108b2e8103 0x4cc00b85e1096e 0x5a04fc003057a)) (q (w 0x4c01f80530102 0x7440148324807f 0x3dc02e86d3002a 0x4c3c0803d000a) (w 0x113a00ac003007e 0xf400a811900ba 0x184401f801302ae 0xfc3cf80170bc2))) (q (q (w 0x1ed200ac03f0f8a 0xd9a01ec5cf0fc6 0xf425b833d00ca 0xfc00a80170582) (w 0xfc3c8842b0006 0xfc3cf802f002b 0xf60018098805f 0xaf41e7821f0499)) (q (w 0x77c3c040538006 0x4c00a805d81f6 0x13c2040c03f00cb 0xaf40e1829b0b5a) (w 0xcc416d83cf0eda 0x26600186190606 0x704277833101c1 0xf64029858304ba))))))))) (q (q (q (q (q (q (q (w 0x5440a986d308d6 0x6743ea84790132 0x2043da84b7041e 0x3ec0998017062a) (w 0xbc009803f002a 0x1943da40538006 0x154401a4065807e 0xf3c11082250386)) (q (w 0x841b383950a9e 0x19425b833d041e 0x3ec09980170bc2 0xc02980150026) (w 0x27c0e487b48043 0x1f14010815108d6 0xfc00a878100a6 0x1e9200ac02f0026))) (q (q (w 0x25f456689bb067e 0xd42010c77b0ef2 0x6bc48e89bb06ba 0x225c08c8111036a) (w 0x26ac260802100ea 0x1f52010c003000a 0x173c56689bb039e 0x12ec01084d70982)) (q (w 0x55c02f4021802e 0x17a406b85e6805f 0xbfc157859d0506 0xf245828211049e) (w 0x1e2201ac075036a 0x55c017803500e6 0xbfc0ca8350806b 0x18041ae85ef05be)))) (q (q (q (w 0x1d42e782cd0616 0x12ec01a84d7005e 0x860108017000a 0x5ec180402f9066) (w 0x17c0f281790006 0x8412f802f02ae 0x4c086801503de 0x2a7c05187de8043)) (q (w 0x19b430e83fb1562 0x1942017c0fb000a 0x130403a802f0ef6 0x1cac4dd86d100c2) (w 0xbe00b80fb0232 0x117c02884f70ef1 0x1ff40204035802e 0xd600280350efe))) (q (q (w 0xfe235818500f5 0x2bec06588370f2e 0xd4017815705de 0xfc3ce4051802e) (w 0x32c017815700a2 0xbe00b803515f6 0x84017859f0081 0x4e00a8013000a)) (q (w 0x6d415a81110235 0xc0ab8075000a 0x8625a8864802b 0x4a017cac90025) (w 0x22342674035885a 0x178422682bf0652 0xfe15e8003002e 0xc41888665033d))))) (q (q (q (q (w 0x4c21b87850266 0x54001802f006a 0x1e2408e84370f0a 0x4c00484bb006a) (w 0x9a40054015805e 0x67c001825d054e 0xe04099803d0032 0xc00980310622)) (q (w 0xc4188819f007e 0x2e00180130266 0xbe209808d0dd1 0x10dc0178a7507b5) (w 0x4c00480170876 0x238a005c00b002a 0x58c18681670566 0x4e00182b701c6))) (q (q (w 0x65a00aca750435 0xa2a00bc003054e 0xc146402f8006 0xf6001829a806b) (w 0xaf201fc0030545 0xc07440518006 0x17e001818c80a7 0xada030c003050d)) (q (w 0xc40840658006 0x1d6001881a80e7 0xb02040c00304b9 0xc167408d8006) (w 0x27e00182ea8133 0x5a2050c00303a1 0xc16940a38006 0x2a600182f2814b)))) (q (q (q (w 0xd32055c00306b1 0xc29440ad8006 0x29e00180a6815f 0xd82058c00304c5) (w 0xc07340b38006 0x1160018044816f 0xa92018c0030061 0xc06340b98006)) (q (w 0x30e00181988177 0x7d2062c0030299 0xc47e40c78006 0xe00181fe8193) (w 0x247416f82e70355 0x180a065c3530faa 0x372066c5d50882 0x10f43c0406180c2))) (q (q (w 0xe743e440cf8dc2 0x366111879081af 0x1e40a5812d0589 0x1e60af810b012e) (w 0x1e400c801101d5 0x1dc35c827302be 0x2343ea89ad08f2 0x173c05c86eb0dde)) (q (w 0x10bc0f740118162 0x1ba2008c0050022 0xdf44cb8a4100b6 0x47c499897501e2) (w 0xc1c35c89771136 0x5440af86a50212 0x219c0538099063a 0x1b84497847500ca)))))) (q (q (q (q (q (w 0x178421786e70dd6 0x2c1ff80050022 0x21c00b80668023 0x64061802f00fe) (w 0x1dc35c815f00f2 0x1f5400e84790906 0x2cc058808d0dc2 0x4421786eb0dde)) (q (w 0x11e40064011800a 0x173c3ea891d135a 0x87c0908012801b 0x34058806508ea) (w 0x15c36381630ee6 0x2dc3c5878f00ea 0x119401b40138dc6 0x1dc3638083010a))) (q (q (w 0x5743c985cf135a 0x2c05b878b0166 0x2cc0068792802f 0x5c02b86c70ee6) (w 0x1b8c3c7878b0026 0x295a006c0050022 0x12cc4c9899d017e 0x1f404f811b06ca)) (q (w 0x18c3d6878303ae 0x25044bb82cd0426 0x55c05189050606 0xc9436540118016) (w 0x129a009c00b0eee 0x4c25f89750af2 0x26b40ab807d09b2 0x27c2eb8aa3135e)))) (q (q (q (w 0x25dc166892f0426 0x55c05183070606 0x2640af800b063a 0xffc23a8065014e) (w 0x8d2009c00b0bc2 0x4c0084017935a 0xc7c1af4011800a 0x9944f283d500e2)) (q (w 0x195401986590946 0xc6c0dc83af0c36 0x173c00b891c8027 0x18d42738654802f) (w 0x84c0098016803b 0x55c18383031376 0x2c3d587810f7a 0xc740af836c8027))) (q (q (w 0xffc23a80a70132 0x4c00587c90f02 0x440ab830305b6 0x2c00680a3000a) (w 0x189401186728023 0x19f433d86590c52 0x2c0ab80a307fa 0x6f43238aec8027)) (q (w 0x26a40098a570966 0x175c55189af133a 0x24bc07b8213013e 0x10c181894112ee) (w 0x1e1c3c58063120a 0x1405181570022 0x262006c00b001a 0x36c023401188ea))))) (q (q (q (q (w 0x11e400d89d90032 0x267405080270052 0x75c04f811b011a 0xffc3d08775009a) (w 0xc0c10989771282 0x1e6402180f7060e 0x2c21786e50f2a 0x46c01389d88027)) (q (w 0x1dd40c181d70646 0xeb431083510966 0x26ec3ea891d0caa 0x25dc10980f70026) (w 0x1e6418383030086 0x1e5421786e51282 0x19400840138016 0x1e409440118016))) (q (q (w 0xc3a00bc08d00a2 0xeb400b83f705fe 0x12543ea891d08f2 0x1dd400887a10b9e) (w 0x25040098151025e 0x1e641ff842f0dca 0x1e543cf87850f3a 0x360058005001a)) (q (w 0x148c3d3850f0055 0x4c01c80b08027 0x142b886eb0dce 0x5e006842f0016) (w 0xb3400dc0950049 0x55c183825b04a6 0x2c00680170146 0xb7c173801c802f)))) (q (q (q (w 0x1f242e7830313fe 0x2b1c0ab87810152 0x15c430a80170f7a 0x6a00bc00d000a) (w 0x2c200dc109142e 0x1e2c009801d8152 0x6a009c00b0f0e 0x1e2c00980a302ae)) (q (w 0x15c430a80170f22 0x4e005800d000a 0x26200bc42f0dc9 0x287c47c845305b6) (w 0x1a43d0815f0b9e 0xffc00b83790d92 0x15c400987950f0a 0xfa006c00b001a))) (q (q (w 0x2b400c80530186 0x6e404e83688027 0x10b400640179312 0x6e3ea800e8033) (w 0x11f424180170239 0x55c3c5874f0036 0x1e1c06c84b3001e 0x2c2e184f90dc6)) (q (w 0x1e12007c019001a 0x36006800f085a 0x3e05c80150de1 0x2ca00aca750019) (w 0x3e058800d001e 0x7cc06280610149 0x29d4007401786ae 0x3e00684af001a))))))) (q (q (q (q (q (q (w 0x2c200cc06d0161 0x3e00780310166 0x3a00dc4af0019 0x3e00a800d095e) (w 0xf40018545034d 0x442d885b90092 0x574005806508ea 0x3403680730f8a)) (q (w 0x3c058806d0de2 0x5400684af001a 0x3421d826c8007 0xe0018009001e) (w 0x3407d84e5011d 0xe007800302ae 0x72004c23d0f89 0xc2b886150036))) (q (q (w 0x1eac16587ac801f 0x5400740118016 0x104c05780b4801f 0x3c0018571001a) (w 0x2bc3d04003802a 0xc00680910f3e 0x38428f8172801f 0x1e5400ac0fb157e)) (q (w 0x34001841302b6 0xac200dc00f0016 0x116409b89610b42 0x56c07d80d1058e) (w 0x2b943cc87530826 0x34291882512ce 0x173c00187950036 0x10ac001c00b001e)))) (q (q (q (w 0x3e0058787001b 0x3c20984370021 0x10e4001401b8006 0x8e00586e7003b) (w 0x9603d84870fa9 0x8e426d828306a1 0x17bc15a82b1090e 0x3ec3ea86190c02)) (q (w 0x6c00780230b9e 0xc215818a801f 0xc01d87928037 0xc8c2284027801a) (w 0x195413d8621007a 0x3dc4c382db0b4a 0x6ec06685d1088e 0x12cc10482ed0862))) (q (q (w 0x1443ea8003092e 0x6c4a0878b0e9e 0xa600785cf0bde 0x4ac363808901b9) (w 0x114183813d02a6 0xd4c118885905b6 0x11ac2e7801b0196 0x1d3c001816100a2)) (q (w 0x9c3b980290f16 0x343c74027801a 0xf8c2c84027804e 0x34c1ab80f900b2) (w 0x50437485ab0b6a 0x1b8416d82d70132 0x11ac028816101ca 0x1bac0028413092e))))) (q (q (q (q (w 0x2e410d85e10006 0x12142f7800b0aa6 0x173c48e87d5090e 0xa601380b90436) (w 0x4c05580bb120d 0x1ba416d8357002e 0x180424282d701ca 0x11ac37081850faa)) (q (w 0x1bac002849700a2 0x125410d80030b9e 0xa400e821b0b9e 0x1bc2009c027001e) (w 0x4e0098017803a 0x186426d80bd0181 0x104c07d8abf056a 0x3c00a80268053))) (q (q (w 0x4c0138029002b 0xae02a87808053 0x174013402f8016 0xad45a1891c8067) (w 0xcc3da835701c2 0x104c01787c901f6 0x4c0148003004e 0xb6c02880348027)) (q (w 0xbe00c80268053 0x1aa42998189000d 0xa0c142856306a2 0xe9c02582390b42) (w 0x20b415880d1056a 0x9dc4a08619157e 0x3c1e2802f01f6 0x940134007804e)))) (q (q (q (w 0x1e009800700a2 0x5a007c5b90131 0x3c0524025800e 0x31a007c00b0102) (w 0xb4045832f034e 0x7f4103809b13fa 0x1bc36983ef001e 0x2c0b0846b00a2)) (q (w 0x434009800303de 0x9c012800701f6 0x1bba003c003086e 0x9c004801d002a) (w 0x1e0018437000e 0x1aa004c4370005 0xc3c9800f8016 0xbfc08d4013801a))) (q (q (w 0x160402f801f0192 0x186c45089990c7a 0x156c16f82e70c66 0x243c09a84410aba) (w 0x1d3c00d87d5123a 0x1c00985230f16 0x4e005800d0f0e 0x2192007c00f0005)) (q (w 0x1f541a08a1f06de 0x97c00787930a46 0x1c00184970026 0x343c587870e9e) (w 0x18f402f400d8016 0x14ec55f400f8c36 0x4e0038555001a 0x2b4a00ac0190019)))))) (q (q (q (q (w 0x6600680070ab6 0x9e456582910311 0x12c2ae85a10506 0x34455f82b1056a) (w 0xf1400a80fb0c32 0x643e78013048e 0x342098011000e 0x10400a40118b86)) (q (w 0x3412383c50022 0x9e41574011800e 0x12fc00785a10002 0x157456081371332) (w 0x1f5416f82e70a26 0x148c4878135123a 0x1c53585cf001a 0x24c3bb40018022))) (q (q (w 0x4400680010046 0xccc01040018016 0x12142c4830705be 0x1f541a0855d08f2) (w 0xc000825f123a 0x1c2b8860f001a 0x142e180110bc2 0xc21b87aa8003)) (q (w 0xaa002c00b0002 0x400684130062 0x3e059800b0006 0x3400381e1019d) (w 0x460008003000a 0x352009c001002d 0xcba008c0130022 0x13c1f58a190276)))) (q (q (q (w 0x1b4c23c81e30962 0x5843c087e50faa 0x15c4001846b00a2 0x3407d80070002) (w 0x35c2b8860f0016 0xc24b8001001e 0x360048011000e 0x2cc001843703dd)) (q (w 0x3e008810d001a 0x16e423581610131 0x7bc4b382db0052 0x43400780d70012) (w 0x125c002800d0022 0x2c00080070006 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h32 h44 h52 h58 h59 h63 h64 h78 h79 h91 h96 h100 h106 h108 h122 h127 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u140 := (R Z3437 u213 213)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2691746 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1062 85),(R u121 (R u106 Z2096 106) 121),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z181,(R u57 Z1245 57),(R u63 Z2388 63),Z3690⟩,⟨(R Z534 u15 15),(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),Z2682,Z3997⟩,⟨Z898,(R u37 Z1907 37),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4111 u100 100)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1106 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u79 Z343 79),Z1325,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3810⟩,⟨(R u108 Z611 108),Z1725,Z2753,Z4024⟩,⟨Z927,(R u37 Z1959 37),(R u57 Z2927 57),Z4139⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1158 85),(R u37 Z2278 37),Z3495⟩,⟨(R u1 Z417 1),(R (R Z1442 u91 91) u96 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3904⟩,⟨(R u78 Z723 78),Z1787,Z2792,Z4044⟩,⟨Z969,Z2009,(R u121 Z3039 121),Z4158⟩⟩,⟨⟨Z149,Z1201,(R u106 Z2356 106),Z3632⟩,⟨(R u78 Z497 78),Z1507,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3928 u100 100)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1874 37),(R u63 Z2824 63),Z4092⟩,⟨Z1022,Z2036,Z3158,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1068 85),(R u121 Z2109 121),Z3302⟩,⟨(R u78 Z287 78),(R u121 Z1271 121),(R Z2404 u15 15),Z3703⟩,⟨(R u79 Z551 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2691,Z4002⟩,⟨Z902,(R u37 Z1913 37),Z2903,Z4126⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1110 85),Z2222,Z3390⟩,⟨Z353,(R Z1339 u122 122),(R u108 Z2467 108),Z3820⟩,⟨(R u79 (R u78 Z645 78) 79),(R u106 Z1755 106),Z2767,Z4028⟩,⟨Z933,(R u37 Z1970 37),(R u121 Z2936 121),Z4144⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1169 85),(R u37 Z2290 37),Z3505⟩,⟨Z455,(R u21 Z1456 21),Z2579,Z3909⟩,⟨(R u79 Z771 79),Z1809,Z2796,Z4048⟩,⟨(R Z984 u91 91),Z2019,(R u108 Z3098 108),Z4165⟩⟩,⟨⟨Z155,Z1215,(R u106 Z2367 106),Z3641⟩,⟨(R u78 Z502 78),Z1518,Z2639,Z3933⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),Z2842,Z4096⟩,⟨Z1032,Z2051,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1077 21),(R (R u106 Z2168 106) u122 122),(R (R Z3313 u96 96) u127 127)⟩,⟨(R u78 Z293 78),Z1305,(R u79 Z2421 79),Z3747⟩,⟨Z567,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z4009⟩,⟨Z908,(R u101 Z1934 101),Z2908,Z4130⟩⟩,⟨⟨(R u65 Z64 65),Z1129,(R u108 Z2255 108),Z3425⟩,⟨Z401,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2485,Z3825⟩,⟨(R u78 Z705 78),Z1765,Z2771,Z4032⟩,⟨Z943,(R Z1983 u167 167),(R u121 Z2940 121),Z4149⟩⟩,⟨⟨(R u65 Z126 65),Z1189,Z2325,Z3521⟩,⟨(R (R Z481 u14 14) u42 42),(R u85 Z1481 85),(R Z2591 u122 122),Z3914⟩,⟨Z777,(R Z1814 u100 100),Z2804,Z4084⟩,⟨Z1001,Z2026,(R u57 Z3111 57),Z1001⟩⟩,⟨⟨Z159,Z1224,(R u106 Z2372 106),Z3651⟩,⟨Z512,(R u78 Z1536 78),Z2644,Z3937⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),Z2859,Z4100⟩,⟨Z1039,(R Z2058 u100 100),Z3204,Z1039⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1083 21),Z2188,Z3318⟩,⟨Z332,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2437,Z3756⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z4017⟩,⟨Z923,(R u101 Z1939 101),(R u57 Z2923 57),Z4135⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1142 21),(R u108 (R u106 Z2262 106) 108),Z3471⟩,⟨(R u1 Z408 1),Z1435,Z2537,Z3895⟩,⟨(R u78 Z718 78),Z1774,Z2777,Z4040⟩,⟨(R u27 Z954 27),(R u101 Z1988 101),(R u121 Z2944 121),Z4154⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1196 32),(R (R Z2351 u14 14) u42 42),Z3545⟩,⟨(R u78 Z491 78),Z1496,Z2607,Z3922⟩,⟨(R u32 Z797 32),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2813,Z4088⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2031,(R u121 Z3137 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z173,(R Z1232 u96 96),Z2382,Z3666⟩,⟨Z521,(R u78 Z1546 78),Z2675,Z3989⟩,⟨Z883,(R u101 Z1901 101),Z2875,(R Z4107 u100 100)⟩,⟨(R u21 Z1050 21),(R u57 Z2076 57),(R Z3209 u122 122),(R u21 Z1050 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1064 85),(R u121 (R u106 Z2100 106) 121),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z184,(R u57 (R u27 Z1248 27) 57),(R u63 Z2390 63),Z3694⟩,⟨(R u79 Z539 79),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z2684,Z3998⟩,⟨Z899,(R u37 Z1908 37),Z2887,(R Z4112 u100 100)⟩⟩,⟨⟨(R u1 Z40 1),(R u85 Z1107 85),(R u108 Z2204 108),Z3326⟩,⟨(R u79 Z344 79),(R Z1336 u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3811⟩,⟨Z612,Z1728,Z2764,Z4025⟩,⟨Z929,(R u37 Z1960 37),(R u57 Z2928 57),Z4141⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1159 85),(R u37 Z2281 37),Z3496⟩,⟨(R u1 Z420 1),(R (R Z1443 u91 91) u96 96),(R (R Z2564 u52 52) u178 178),Z3905⟩,⟨(R u79 Z764 79),Z1788,Z2793,Z4045⟩,⟨Z972,Z2011,Z3052,Z4159⟩⟩,⟨⟨Z150,(R u32 Z1202 32),(R u106 Z2361 106),Z3633⟩,⟨(R u106 (R u78 Z498 78) 106),(R u32 Z1511 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3930⟩,⟨(R u79 Z808 79),(R u37 Z1875 37),Z2829,Z4093⟩,⟨Z1027,Z2045,Z3178,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1069 85),(R u108 (R u106 Z2154 106) 108),Z3304⟩,⟨(R u78 Z288 78),(R u121 Z1280 121),(R u79 Z2412 79),Z3706⟩,⟨(R u79 Z556 79),Z1659,(R Z2697 u100 100),Z4004⟩,⟨Z903,(R Z1931 u166 166),Z2904,Z4127⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1111 85),(R u108 (R u106 Z2250 106) 108),Z3412⟩,⟨Z371,(R Z1340 u122 122),(R u108 Z2472 108),Z3821⟩,⟨(R u79 (R u78 Z647 78) 79),(R u106 Z1756 106),Z2768,Z4029⟩,⟨Z934,(R u37 Z1971 37),(R u121 Z2937 121),Z4145⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1170 85),(R u37 Z2291 37),Z3506⟩,⟨Z459,(R (R Z1470 u31 31) u157 157),Z2586,Z3910⟩,⟨(R u79 Z772 79),Z1810,Z2797,(R Z4079 u100 100)⟩,⟨Z989,Z2022,(R Z3100 u122 122),Z989⟩⟩,⟨⟨Z156,Z1218,(R u106 (R u78 Z2368 78) 106),Z3644⟩,⟨(R u106 (R u78 Z503 78) 106),(R Z1525 u14 14),Z2641,Z3934⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),Z2851,Z4097⟩,⟨Z1033,Z2052,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1033⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1078 21),Z2170,(R (R Z3314 u96 96) u127 127)⟩,⟨(R Z296 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2426 79),Z3752⟩,⟨Z576,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z4010⟩,⟨Z920,(R u101 Z1936 101),Z2909,Z4131⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1130 21),(R u108 Z2256 108),Z3428⟩,⟨Z403,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u57 Z2490 57),Z3854⟩,⟨(R u78 Z706 78),Z1770,Z2772,Z4036⟩,⟨(R u27 Z944 27),(R u101 Z1985 101),(R u121 Z2941 121),Z4150⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1191 32),Z2329,Z3522⟩,⟨(R (R Z484 u14 14) u42 42),(R u85 Z1487 85),(R Z2592 u122 122),Z3915⟩,⟨(R u32 Z794 32),Z1822,Z2806,Z4085⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2028,(R u57 Z3112 57),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z160,Z1227,(R u106 (R u78 Z2373 78) 106),Z3661⟩,⟨(R u27 Z515 27),(R u78 Z1543 78),Z2645,Z3938⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),Z2862,(R Z4104 u100 100)⟩,⟨Z1040,(R Z2059 u100 100),(R Z3205 u122 122),Z1040⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1085 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3319⟩,⟨(R u79 Z334 79),Z1315,Z2439,Z3757⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z4020⟩,⟨Z924,(R u101 Z1940 101),(R u57 Z2924 57),Z4136⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1154 u31 31) u151 151),(R u108 (R u106 Z2265 106) 108),Z3475⟩,⟨(R u1 Z411 1),Z1436,Z2541,Z3899⟩,⟨(R u78 Z719 78),Z1775,Z2778,Z4041⟩,⟨(R u27 Z956 27),(R u101 Z1995 101),(R (R u121 Z2945 121) u122 122),Z4155⟩⟩,⟨⟨Z139,(R u32 Z1197 32),(R (R Z2352 u14 14) u42 42),Z3546⟩,⟨(R u106 (R u78 Z492 78) 106),Z1500,Z2613,Z3923⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u63 Z2814 63),Z4089⟩,⟨Z1016,Z2033,(R u121 Z3138 121),Z1016⟩⟩,⟨⟨Z175,Z1235,Z2383,Z3668⟩,⟨(R u27 Z522 27),(R Z1548 u96 96),Z2677,Z3991⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4108 u100 100)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),(R Z3210 u122 122),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1065 85),(R u121 Z2102 121),(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R Z191 u100 100),(R u57 (R u27 Z1251 27) 57),(R u63 Z2394 63),Z3697⟩,⟨(R u79 Z543 79),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2686,Z4000⟩,⟨Z900,(R u37 Z1910 37),Z2896,Z4124⟩⟩,⟨⟨(R u1 Z41 1),(R u85 Z1108 85),(R u108 Z2205 108),Z3327⟩,⟨(R u79 Z346 79),(R Z1337 u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3816⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1734 u42 42),Z2765,Z4026⟩,⟨Z930,(R u37 Z1961 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4142⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1166 85),(R u37 Z2284 37),Z3500⟩,⟨(R u1 Z421 1),(R (R Z1445 u91 91) u96 96),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3906 u100 100)⟩,⟨(R u79 Z765 79),Z1791,Z2794,Z4046⟩,⟨Z981,Z2016,(R u108 Z3095 108),Z4162⟩⟩,⟨⟨Z151,Z1205,(R u106 (R u78 Z2362 78) 106),Z3635⟩,⟨Z499,(R u32 Z1513 32),Z2630,Z3931⟩,⟨(R u79 Z812 79),(R u37 Z1878 37),Z2838,Z4094⟩,⟨Z1028,Z2046,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1073 85),(R u108 (R u106 Z2156 106) 108),Z3307⟩,⟨(R u78 Z290 78),(R Z1282 u91 91),(R u79 Z2415 79),Z3742⟩,⟨Z565,(R u37 (R u1 Z1666 1) 37),(R Z2698 u100 100),Z4007⟩,⟨Z904,(R u101 Z1932 101),Z2906,Z4128⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1112 85),(R u108 (R u106 Z2252 106) 108),Z3415⟩,⟨(R Z375 u136 136),(R u27 Z1355 27),(R u108 Z2478 108),Z3823⟩,⟨(R u79 (R u78 Z648 78) 79),(R u106 Z1758 106),Z2769,Z4030⟩,⟨Z936,(R u37 Z1972 37),(R u121 Z2938 121),Z4146⟩⟩,⟨⟨(R u65 Z117 65),Z1182,(R Z2299 u173 173),Z3517⟩,⟨Z462,(R u85 Z1475 85),(R Z2588 u122 122),Z3911⟩,⟨(R u79 Z773 79),Z1811,Z2802,(R Z4080 u100 100)⟩,⟨Z990,Z2023,Z3105,Z990⟩⟩,⟨⟨Z157,Z1220,(R u78 Z2370 78),Z3645⟩,⟨(R u106 (R u78 Z504 78) 106),(R u78 Z1532 78),Z2642,Z3935⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),(R Z2856 u127 127),Z4098⟩,⟨Z1037,Z2053,Z3198,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1080 21),Z2181,(R (R Z3315 u96 96) u127 127)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2429 u127 127),Z3753⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z4012⟩,⟨Z921,(R u101 Z1937 101),Z2910,Z4133⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1133 21),(R u108 Z2259 108),Z3443⟩,⟨Z404,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2511,Z3866⟩,⟨(R u78 Z707 78),Z1771,Z2775,Z4037⟩,⟨(R u27 Z945 27),(R u101 Z1986 101),(R u121 Z2942 121),Z4151⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1193 32),Z2332,Z3524⟩,⟨(R u78 Z486 78),(R u85 Z1490 85),(R Z2593 u122 122),Z3916⟩,⟨Z795,Z1825,(R u63 Z2811 63),Z4086⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2029,(R u63 (R u57 Z3117 57) 63),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z161,(R Z1229 u96 96),(R u106 (R u78 Z2374 78) 106),Z3663⟩,⟨Z516,Z1544,Z2646,Z3982⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1896 101),Z2863,(R Z4105 u100 100)⟩,⟨Z1041,(R Z2060 u100 100),(R Z3206 u122 122),Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1103 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3321⟩,⟨(R u79 Z335 79),Z1319,Z2444,Z3773⟩,⟨(R u108 Z601 108),Z1712,(R u101 (R u85 Z2745 85) 101),Z4021⟩,⟨Z925,(R u101 Z1941 101),(R u57 Z2925 57),Z4137⟩⟩,⟨⟨Z87,(R u85 Z1156 85),(R u108 Z2268 108),Z3488⟩,⟨(R u1 Z414 1),Z1440,Z2560,Z3900⟩,⟨(R u78 Z720 78),Z1782,Z2790,Z4042⟩,⟨Z959,(R u101 Z1996 101),(R u121 Z3027 121),Z4156⟩⟩,⟨⟨Z141,(R u32 Z1199 32),(R (R Z2354 u14 14) u42 42),Z3602⟩,⟨(R u106 Z495 106),(R u32 Z1501 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3926⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u63 Z2815 63),Z4090⟩,⟨Z1017,Z2034,(R u121 Z3150 121),Z1017⟩⟩,⟨⟨Z178,(R u57 (R u27 Z1239 27) 57),(R u63 Z2385 63),Z3670⟩,⟨(R u27 Z528 27),(R (R (R Z1601 u91 91) u96 96) u127 127),Z2678,Z3992⟩,⟨Z896,Z1905,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4109 u100 100)⟩,⟨(R u85 Z1060 85),(R Z2086 u42 42),(R u63 Z3225 63),(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1066 85),(R u121 Z2106 121),Z3301⟩,⟨(R u78 Z284 78),(R u121 Z1268 121),(R u63 Z2399 63),Z3701⟩,⟨(R u79 Z545 79),(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),Z2688,Z4001⟩,⟨Z901,(R u37 Z1911 37),Z2900,Z4125⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1109 85),(R u108 Z2206 108),Z3328⟩,⟨(R Z349 u69 69),(R Z1338 u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3817⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1737 u42 42),Z2766,Z4027⟩,⟨Z932,(R u37 Z1969 37),(R u121 Z2935 121),Z4143⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),(R u37 Z2287 37),Z3501⟩,⟨(R u65 Z437 65),(R u21 Z1452 21),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3908⟩,⟨(R u79 Z766 79),Z1808,Z2795,Z4047⟩,⟨(R Z983 u91 91),Z2017,(R u108 Z3097 108),Z4163⟩⟩,⟨⟨Z152,Z1214,(R u78 Z2365 78),Z3639⟩,⟨(R u106 Z501 106),(R u32 Z1515 32),Z2636,Z3932⟩,⟨(R u78 Z814 78),(R u37 Z1882 37),Z2839,Z4095⟩,⟨Z1030,Z2047,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1030⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 (R Z1075 u69 69) 85),(R u108 (R u106 Z2158 106) 108),(R (R Z3312 u96 96) u127 127)⟩,⟨(R u78 Z291 78),Z1288,(R u79 Z2417 79),Z3746⟩,⟨Z566,(R u37 (R u1 Z1672 1) 37),Z2700,Z4008⟩,⟨Z906,(R u101 Z1933 101),Z2907,Z4129⟩⟩,⟨⟨(R u65 Z63 65),Z1128,(R u108 (R u106 Z2253 106) 108),Z3424⟩,⟨Z400,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R u108 Z2480 108),Z3824⟩,⟨(R u78 Z654 78),(R Z1761 u100 100),Z2770,Z4031⟩,⟨(R u27 Z941 27),(R u37 Z1974 37),(R u121 Z2939 121),Z4148⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1187 32),(R u101 Z2317 101),Z3519⟩,⟨Z473,(R u85 Z1478 85),(R Z2589 u122 122),Z3913⟩,⟨(R u79 Z775 79),(R Z1813 u100 100),Z2803,Z4083⟩,⟨Z995,Z2025,(R u63 (R u57 Z3106 57) 63),Z995⟩⟩,⟨⟨Z158,Z1221,(R u78 Z2371 78),Z3649⟩,⟨(R u106 Z505 106),Z1533,Z2643,Z3936⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1892 101),(R Z2858 u127 127),Z4099⟩,⟨Z1038,Z2057,Z3199,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1081 21),Z2183,Z3317⟩,⟨(R u79 Z331 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2435,Z3755⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z4014⟩,⟨Z922,(R u101 Z1938 101),Z2911,Z4134⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1141 21),(R u108 (R u106 Z2261 106) 108),Z3447⟩,⟨Z405,Z1434,(R u121 Z2516 121),Z3868⟩,⟨(R u78 Z717 78),Z1773,Z2776,(R Z4038 u100 100)⟩,⟨Z946,(R u101 Z1987 101),(R u121 Z2943 121),Z4152⟩⟩,⟨⟨(R u65 Z129 65),Z1195,Z2343,Z3525⟩,⟨Z488,(R u85 Z1493 85),Z2594,Z3921⟩,⟨(R u32 Z796 32),Z1831,Z2812,Z4087⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2030,(R u63 (R u57 Z3118 57) 63),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z172,(R Z1230 u96 96),(R u78 Z2375 78),Z3665⟩,⟨(R u27 Z520 27),(R u78 Z1545 78),Z2674,Z3984⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1898 101),Z2869,(R Z4106 u100 100)⟩,⟨(R u21 Z1046 21),Z2064,(R Z3207 u122 122),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1104 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3322⟩,⟨Z336,Z1322,Z2450,Z3774⟩,⟨(R u108 Z610 108),Z1724,(R u101 (R u85 Z2746 85) 101),(R Z4022 u100 100)⟩,⟨Z926,Z1958,(R u57 Z2926 57),Z4138⟩⟩,⟨⟨Z88,(R u85 Z1157 85),(R u108 (R Z2274 u100 100) 108),Z3491⟩,⟨(R u1 Z415 1),(R (R Z1441 u91 91) u96 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3901⟩,⟨(R u78 Z721 78),Z1785,Z2791,Z4043⟩,⟨Z968,(R u101 Z1998 101),(R u121 Z3028 121),Z4157⟩⟩,⟨⟨Z148,(R u32 Z1200 32),(R (R Z2355 u14 14) u42 42),Z3613⟩,⟨(R u78 Z496 78),(R u32 Z1504 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3927⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u63 Z2823 63),Z4091⟩,⟨Z1020,Z2035,(R Z3155 u127 127),Z1020⟩⟩,⟨⟨Z179,(R u57 Z1242 57),Z2387,Z3689⟩,⟨(R u27 Z532 27),(R u32 Z1620 32),Z2680,(R Z3994 u100 100)⟩,⟨Z897,(R u37 Z1906 37),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4110 u100 100)⟩,⟨(R u85 Z1061 85),(R u121 (R u106 Z2093 106) 121),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u85 Z1061 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
