import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155503644696) (lf 57349) (lf 57349)) (lf 15503581351) (lf 14430101703) (lf 1007723)) (node (node (lf 92919001325701) (lf 1925315) (lf 92919001325701) (lf 92919001325701)) (lf 4228243495) (lf 7449862223) (lf 9224480056518695862450)) (node (lf 117110136283283) (lf 9002839869819446395028) (lf 1108004270019068102) (lf 3178773)) (node (lf 53330676293649) (lf 140200686117051) (lf 1153045214564909216) (lf 3342663))) (node (node (node (lf 2483101701) (lf 1925155) (lf 2483101701) (lf 2483101701)) (lf 92919941079177) (lf 15638143175) (lf 69826438291503)) (node (node (lf 918828891648401540) (lf 125359358771296) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941189333009) (lf 1513262256791076940) (lf 17114816699)) (node (lf 18143619768341) (lf 12953526441) (lf 1007707) (lf 3178789)) (node (lf 15100813465) (lf 35738356260897) (lf 486445941139456036) (lf 3244383))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385059) (lf 745551) (lf 17248919785)) (node (lf 114908697043081) (lf 12953460909) (lf 1712273) (lf 9445881521099734106334)) (node (lf 155037179535378) (lf 12685107355) (lf 53332690001999) (lf 3326251)) (node (lf 55528894341157) (lf 9445602264933595480224) (lf 495453140528414790) (lf 3162479))) (node (node (node (lf 13745036271623) (lf 12885778496) (lf 13745036271623) (lf 13745036271623)) (lf 7315234853) (lf 630853) (lf 8188084274)) (node (lf 1220629) (lf 1482805) (lf 1098997070630109332) (lf 3260675)) (node (lf 103364428988556) (lf 12953559227) (lf 17114603743) (lf 3211583)) (node (lf 1026919682631073957) (lf 14295867589) (lf 7047258153) (lf 116557896908816)))) (node (node (node (node (lf 155655) (lf 15771828248) (lf 155655) (lf 155655)) (lf 26940786663461) (lf 14430036103) (lf 2056427)) (node (node (lf 10268844169) (lf 123159530176596) (lf 10268844169) (lf 10268844169)) (lf 11879702695) (lf 14966989007) (lf 17114783975)) (node (lf 99516071190661) (lf 12819308711) (lf 14564384981) (lf 3326229)) (node (lf 1319065) (lf 12953575599) (lf 1859683) (lf 3260747))) (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 128105521160359) (lf 14564335753) (lf 17114718439)) (node (node (lf 13892722831) (lf 139653010145376) (lf 13892722831) (lf 13892722831)) (lf 35737416605713) (lf 14027448465) (lf 892989)) (node (lf 13745371906056) (lf 106115288703129) (lf 1126021967331868826) (lf 3326245)) (node (lf 106113677861009) (lf 35738289143840) (lf 9003074085041039229124) (lf 3342687))) (node (node (node (lf 4764803079) (lf 125356405981236) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 1695949) (lf 15906513073)) (node (lf 7674638256168252850316) (lf 12953460881) (lf 14295916691) (lf 9445881518900173848766)) (node (lf 14698111123) (lf 16845856923) (lf 69825364418639) (lf 3326257)) (node (lf 88255274414894044026257412) (lf 565315) (lf 495452590436827174) (lf 3309935))) (node (node (node (lf 22541666164741) (lf 14228676692) (lf 22541666164741) (lf 22541666164741)) (lf 11879686285) (lf 15906513101) (lf 2007251)) (node (lf 29138736029701) (lf 33538661720085) (lf 1761367) (lf 3350935)) (node (lf 14966546575) (lf 12953559213) (lf 14967038159) (lf 3326271)) (node (lf 1368103) (lf 14295801989) (lf 128108608659625) (lf 126453501706256)))) (node (node (node (node (lf 9518817198302440767492) (lf 12885426211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727649128485) (lf 127008023044231) (lf 13429720636300764741676)) (node (node (lf 1207006484530044932) (lf 15772319828) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 11745419407) (lf 16040714439) (lf 2023655)) (node (lf 14295408773) (lf 1107989974287270054) (lf 14564384921) (lf 3293463)) (node (lf 10805780625) (lf 17114325179) (lf 1876069) (lf 3211601))) (node (node (node (lf 11074084997) (lf 123156577386536) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123428) (lf 1044949476048404616) (lf 17114718383)) (node (node (lf 1187857) (lf 139653278580836) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 15101206733) (lf 69827243663423)) (node (lf 119309428007061) (lf 1531963) (lf 6510256205) (lf 3260711)) (node (lf 417827) (lf 106115691421857) (lf 9003074083391570215076) (lf 3309923))) (node (node (node (lf 4765048839) (lf 139650057355316) (lf 4765048839) (lf 4765048839)) (lf 1925295) (lf 1695939) (lf 1153052362330144944)) (node (lf 1543675923) (lf 3557187603) (lf 8043744303020015894674) (lf 141304358772929)) (node (lf 14698373275) (lf 4362575931) (lf 123710025195735) (lf 3277107)) (node (lf 99517145063557) (lf 1630403) (lf 9076870068535266394278) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 15033983072) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 1062963875027648652) (lf 2023635)) (node (lf 10182836929063844724740) (lf 32988905898004) (lf 5839044630) (lf 3326217)) (node (lf 122058542678170) (lf 69823350956091) (lf 1843297) (lf 3227973)) (node (lf 10846892702916925472774) (lf 125907840311429) (lf 1908965) (lf 10200834072)))) (node (node (node (node (lf 1597587) (lf 14362001443) (lf 1597587) (lf 1597587)) (lf 468400752277372936) (lf 15637995717) (lf 130307497500845)) (node (node (lf 13758505101) (lf 126458199326806) (lf 13758505101) (lf 13758505101)) (lf 16040452239) (lf 16040714383) (lf 1007675)) (node (lf 47830433718279) (lf 135252682358950) (lf 15101272217) (lf 3326235)) (node (lf 15100813457) (lf 2089151) (lf 55531981545509) (lf 3293533))) (node (node (node (lf 13221601413) (lf 15771959336) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034107016) (lf 647245) (lf 9372022478413690945710)) (node (node (lf 2951695242168969052172) (lf 17046683755) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 11879702673) (lf 123709085556881) (lf 69827176415294)) (node (lf 972878685320454292) (lf 8254906427) (lf 1567305452923551820) (lf 3195179)) (node (lf 55528357437477) (lf 141300197695649) (lf 61029808365639) (lf 3195245))) (node (node (node (lf 13355835527) (lf 117660629778496) (lf 13355835527) (lf 13355835527)) (lf 3288703013) (lf 1925339) (lf 1153051262549885104)) (node (lf 10403094675) (lf 12550840499) (lf 119311307530389) (lf 3187075)) (node (lf 846764701211852940) (lf 4362575917) (lf 140202833862871) (lf 3244349)) (node (lf 125906229502117) (lf 55531042086981) (lf 1908841) (lf 98965710602256))) (node (node (node (lf 10268778631) (lf 15436636262) (lf 10268778631) (lf 10268778631)) (lf 1433647) (lf 7449747535) (lf 2056371)) (node (lf 99516071190675) (lf 103915996881045) (lf 135804250415303) (lf 3293453)) (node (lf 1318945) (lf 1432213955031851054) (lf 141302345490649) (lf 3162439)) (node (lf 11342766215) (lf 56630687948871) (lf 1925227) (lf 10201096216))))) (node (node (node (node (node (lf 155653) (lf 125354526933016) (lf 155653) (lf 155653)) (lf 15503515783) (lf 15503843527) (lf 1941739)) (node (node (lf 10268778629) (lf 17046683715) (lf 10268778629) (lf 10268778629)) (lf 7449468967) (lf 6375989263) (lf 16443547861)) (node (lf 10268876933) (lf 9002857884217955877012) (lf 1108007568621101254) (lf 3227925)) (node (lf 1297089471455625232) (lf 12953575599) (lf 1153045214564843680) (lf 3162443))) (node (node (node (lf 4630585349) (lf 17046683683) (lf 4630585349) (lf 4630585349)) (lf 101716705222823) (lf 14564253833) (lf 69826438094895)) (node (node (lf 1216014783430647814) (lf 126458870415456) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 35737416622097) (lf 1513254010252525584) (lf 16846119099)) (node (lf 13745439023113) (lf 12953526425) (lf 8255168603) (lf 3227941)) (node (lf 12953329809) (lf 35738356162593) (lf 468429893160960036) (lf 3277151))) (node (node (node (lf 1105927) (lf 116560312827956) (lf 1105927) (lf 1105927)) (lf 483375) (lf 876623) (lf 15906709713)) (node (lf 6493974569610265067656) (lf 11879686289) (lf 15101206673) (lf 9445881521099734106302)) (node (lf 1269907) (lf 12819325083) (lf 69825498701911) (lf 3178801)) (node (lf 55528894275589) (lf 9445602264933327044768) (lf 495453140528414758) (lf 3211631))) (node (node (node (lf 22541129293831) (lf 15772155968) (lf 22541129293831) (lf 22541129293831)) (lf 7315365933) (lf 7315497029) (lf 2023669)) (node (lf 29138736029715) (lf 33538661834789) (lf 9002984002601856041108) (lf 3293443)) (node (lf 103364831641740) (lf 12685107381) (lf 140202699612375) (lf 3244351)) (node (lf 1026915284316102788) (lf 15369609413) (lf 1621353597059760168) (lf 117657408552976)))) (node (node (node (node (lf 286727) (lf 139648178307096) (lf 286727) (lf 286727)) (lf 22542605918217) (lf 15503777927) (lf 1941613)) (node (node (lf 11342585993) (lf 125358553464916) (lf 11342585993) (lf 11342585993)) (lf 12819243183) (lf 16040730831) (lf 17114783959)) (node (lf 117108257235077) (lf 16577454265) (lf 119311441764505) (lf 3211543)) (node (lf 1319057) (lf 140200686117039) (lf 6913040483) (lf 3293515))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 101716168319113) (lf 15638143113) (lf 16040911055)) (node (node (lf 11745222791) (lf 126459138850916) (lf 11745222791) (lf 11745222791)) (lf 35737416572945) (lf 15101206735) (lf 8188166204)) (node (lf 17593863946248) (lf 101716973658265) (lf 6510305365) (lf 3162407)) (node (lf 123708011454617) (lf 292768064666468384) (lf 9003074085041039229092) (lf 3162467))) (node (node (node (lf 1543626759) (lf 126455917625396) (lf 1543626759) (lf 1543626759)) (lf 1433773) (lf 1679555) (lf 17248886961)) (node (lf 7674638256168252850312) (lf 7084346957107568115856) (lf 14698602707) (lf 9408965512754617893054)) (node (lf 14698373275) (lf 9224227824150620029082) (lf 12913153249393756520526) (lf 3162419)) (node (lf 99517413531813) (lf 581699) (lf 131407277777063) (lf 3342703))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (lf 15906250925) (lf 15906480325) (lf 2007219)) (node (lf 46730922074117) (lf 32988906012708) (lf 52232641372183) (lf 3178761)) (node (lf 14966841487) (lf 12685058221) (lf 17114587351) (lf 3350935)) (node (lf 25841275035655) (lf 15369543813) (lf 1908967) (lf 9664552976)))) (node (node (node (node (lf 1106053) (lf 548899) (lf 1106053) (lf 1106053)) (lf 216195324652584968) (lf 8486466157489704943750) (lf 15906676941)) (node (node (lf 9731940485) (lf 139652204838996) (lf 9731940485) (lf 9731940485)) (lf 16040452263) (lf 13893165199) (lf 2023639)) (node (lf 14295670933) (lf 135252682408114) (lf 15101272277) (lf 3326231)) (node (lf 12953329817) (lf 17114325179) (lf 57731139264581) (lf 3260753))) (node (node (node (lf 13221568645) (lf 125355600674856) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 1044953874094915720) (lf 16040714415)) (node (node (lf 44533509398537) (lf 15435915366) (lf 44533509398537) (lf 44533509398537)) (lf 97318524493969) (lf 1712333) (lf 69826438225983)) (node (lf 119309428007049) (lf 4228358203) (lf 794709) (lf 3309863)) (node (lf 811043) (lf 106115557171377) (lf 9003074085041038983332) (lf 3178857))) (node (node (node (lf 11208302727) (lf 12885450816) (lf 11208302727) (lf 11208302727)) (lf 1925307) (lf 1794255) (lf 1071986469257216176)) (node (lf 3422724115) (lf 3959840787) (lf 1744981) (lf 17248821441)) (node (lf 10403094669) (lf 4094124085) (lf 140202833862875) (lf 3309875)) (node (lf 125906229469349) (lf 1728707) (lf 9076843046387410583718) (lf 83572547584016))) (node (node (node (lf 92918464454791) (lf 15301640259) (lf 92918464454791) (lf 92918464454791)) (lf 12684992653) (lf 1695823) (lf 2023603)) (node (lf 10182981044251920580612) (lf 103916265447589) (lf 51682885550102) (lf 3178765)) (node (lf 999903581619568782) (lf 69823350956079) (lf 6510338129) (lf 3260741)) (node (lf 10847144907794593103878) (lf 125908377182341) (lf 15638241449) (lf 92369177608216)))) (node (node (node (node (lf 106662426886276) (lf 15033172003) (lf 106662426886276) (lf 106662426886276)) (lf 468400752277356552) (lf 13356277897) (lf 1067481769849749676)) (node (node (lf 11610988677) (lf 14362173526) (lf 11610988677) (lf 11610988677)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 8523833435)) (node (lf 1252013892092182534) (lf 12953526453) (lf 1008925627905638552) (lf 3244321)) (node (lf 15101075617) (lf 17114325167) (lf 57731139018789) (lf 3342685))) (node (node (node (lf 11074183301) (lf 139649252048936) (lf 11074183301) (lf 11074183301)) (lf 385069) (lf 630851) (lf 17248936173)) (node (node (lf 97316511015053) (lf 17047576702) (lf 97316511015053) (lf 97316511015053)) (lf 106114751766697) (lf 14027432081) (lf 69826371108926)) (node (lf 972878684850651272) (lf 4501284810151336230938) (lf 1826911) (lf 3244331)) (node (lf 29139809902597) (lf 7121298999747529801888) (lf 61029808365607) (lf 3244397))) (node (node (node (lf 13356032135) (lf 123158187999296) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 1053962173398220994) (lf 1007715)) (node (lf 14161191059) (lf 12148170899) (lf 117112149942421) (lf 3195139)) (node (lf 87971266199692) (lf 4094074925) (lf 15101321431) (lf 3309885)) (node (lf 125905692565637) (lf 55531042021381) (lf 7047274597) (lf 105562780467216))) (node (node (node (lf 11342520455) (lf 876611) (lf 11342520455) (lf 11342520455)) (lf 3288719399) (lf 6375989319) (lf 1859795)) (node (lf 117108257235091) (lf 6936804533563976614036) (lf 9076798002144061571270) (lf 3326221)) (node (lf 35736342700049) (lf 1432213954964701230) (lf 141302345490593) (lf 3211591)) (node (lf 15503532199) (lf 56630687883271) (lf 893035) (lf 13087473688))))) (node (node (node (node (node (lf 286725) (lf 126454038577176) (lf 286725) (lf 286725)) (lf 1035923583082487942) (lf 13893165191) (lf 1958123)) (node (node (lf 11342520453) (lf 17047249022) (lf 11342520453) (lf 11342520453)) (lf 4228243471) (lf 4058707078566841466894) (lf 16443547829)) (node (lf 12147957909) (lf 9002857885867424645268) (lf 1108007568553951430) (lf 3277077)) (node (lf 1297089473536073752) (lf 1581247) (lf 9445746397715736690848) (lf 3195211))) (node (node (node (lf 1409392645) (lf 98967321215016) (lf 1409392645) (lf 1409392645)) (lf 97318121824393) (lf 14564237449) (lf 13503516619794991923246)) (node (node (lf 9731956871) (lf 15033262176) (lf 9731956871) (lf 9731956871)) (lf 35737416605737) (lf 15101206735) (lf 1007725)) (node (lf 18143619768329) (lf 12416524441) (lf 14967070875) (lf 3260709)) (node (lf 15100813457) (lf 35738221944865) (lf 486445941139210276) (lf 3293535))) (node (node (node (lf 1543577607) (lf 117659824472116) (lf 1543577607) (lf 1543577607)) (lf 876591) (lf 745539) (lf 15906709681)) (node (lf 7674566190327676371080) (lf 12953460905) (lf 14430150867) (lf 9445881521099733975230)) (node (lf 1532059) (lf 16845889723) (lf 69825498701903) (lf 3211569)) (node (lf 88253503491431971867082756) (lf 9445602263833815416992) (lf 468430992672604198) (lf 3244399))) (node (node (node (lf 22541666164743) (lf 139650862661696) (lf 22541666164743) (lf 22541666164743)) (lf 11879686309) (lf 893005) (lf 2056437)) (node (lf 46730922074131) (lf 33538661834773) (lf 1098995421161226388) (lf 3318163)) (node (lf 14966595739) (lf 106115557138605) (lf 14967070935) (lf 3277119)) (node (lf 1026919682362613892) (lf 13758931077) (lf 15638257893) (lf 123154966773776)))) (node (node (node (node (lf 548871) (lf 11274616867) (lf 548871) (lf 548871)) (lf 26940786663433) (lf 127008023109831) (lf 7315693645)) (node (node (lf 11342651529) (lf 126458065109076) (lf 11342651529) (lf 11342651529)) (lf 16040468655) (lf 14027448463) (lf 2089207)) (node (lf 117110136316053) (lf 16577454247) (lf 15101272279) (lf 3227927)) (node (lf 1581217) (lf 17114341567) (lf 106993846205060452603936802) (lf 3342667))) (node (node (node (lf 9463472261) (lf 116559507521576) (lf 9463472261) (lf 9463472261)) (lf 128105521225897) (lf 1044953874766020804) (lf 16040911023)) (node (node (lf 13892968591) (lf 15301697636) (lf 13892968591) (lf 13892968591)) (lf 11215841098488869093392) (lf 123709085573265) (lf 2089087)) (node (lf 17593863929864) (lf 106115288604825) (lf 794715) (lf 3211559)) (node (lf 303139) (lf 35738289045536) (lf 8707908163813707907236) (lf 3195235))) (node (node (node (lf 2617434119) (lf 12080472116) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 1794253) (lf 15638077617)) (node (lf 7674638256168252833928) (lf 1466419) (lf 14430134419) (lf 17249067233)) (node (lf 12550627475) (lf 1548349) (lf 12913288357932669026382) (lf 3195187)) (node (lf 95119098552453) (lf 811075) (lf 131407143297191) (lf 3252619))) (node (node (node (lf 9739988966106397196292) (lf 14362894422) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12684992677) (lf 13758931085) (lf 2056439)) (node (lf 46732801155093) (lf 32988906012692) (lf 6308945990) (lf 3227913)) (node (lf 104464343318670) (lf 864795044787683500) (lf 17114587343) (lf 3178821)) (node (lf 56628003282983) (lf 125908377247941) (lf 15638257833) (lf 15771762704)))) (node (node (node (node (lf 1597573) (lf 1597475) (lf 1597573) (lf 1597573)) (lf 468400752277372964) (lf 14027382981) (lf 15906676909)) (node (node (lf 112709673787525) (lf 123159664394326) (lf 112709673787525) (lf 112709673787525)) (lf 12819226767) (lf 16040845519) (lf 2056315)) (node (lf 117110136283269) (lf 135252279705766) (lf 123709622493337) (lf 3162395)) (node (lf 15100813465) (lf 1564847) (lf 59930162520133) (lf 3293521))) (node (node (node (lf 10000375941) (lf 126455112319016) (lf 10000375941) (lf 10000375941)) (lf 8560118005452542083208) (lf 1044953874766020744) (lf 140203773452495)) (node (node (lf 1771031555610981269512) (lf 15772467302) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 11879702697) (lf 14027432081) (lf 69827176546398)) (node (lf 828750302635262088) (lf 4094124083) (lf 794701) (lf 3326247)) (node (lf 1351717) (lf 141300197728441) (lf 1892455) (lf 3211625))) (node (node (node (lf 13355786375) (lf 13087801408) (lf 13355786375) (lf 13355786375)) (lf 128655344124076) (lf 1925327) (lf 1153052362329948336)) (node (lf 1812127763) (lf 11289668610479358230546) (lf 5704818709) (lf 141304291655872)) (node (lf 12684845197) (lf 35738221977645) (lf 15101321435) (lf 3326259)) (node (lf 125905424130181) (lf 1859779) (lf 9076870068535266164902) (lf 9663963152))) (node (node (node (lf 9731907719) (lf 15302418532) (lf 9731907719) (lf 9731907719)) (lf 15906349229) (lf 5436465223) (lf 2056419)) (node (lf 10182981059645083369476) (lf 101716973625493) (lf 119311441748167) (lf 3244301)) (node (lf 122058542678158) (lf 1432179870104240174) (lf 6510338081) (lf 3293509)) (node (lf 11745435815) (lf 8412670172895966150788) (lf 15638241449) (lf 98966247473176)))) (node (node (node (node (lf 1089541) (lf 15301640227) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 14564335815) (lf 1957999)) (node (node (lf 13758472325) (lf 15772336214) (lf 13758472325) (lf 13758472325)) (lf 1450033) (lf 1712209) (lf 8523833403)) (node (lf 1252047976952643590) (lf 12416622761) (lf 1794139) (lf 3293473)) (node (lf 10805780625) (lf 1581121) (lf 59930162274341) (lf 3162463))) (node (node (node (lf 13221666949) (lf 105565196386356) (lf 13221666949) (lf 13221666949)) (lf 483373) (lf 745549) (lf 16040960209)) (node (lf 97316511015049) (lf 97318390276241) (lf 1843409) (lf 141304358887615)) (node (lf 972878685320454280) (lf 12819341499) (lf 53332690034775) (lf 3260715)) (node (lf 55528894308389) (lf 9445602264933595545776) (lf 56631493189671) (lf 3309933))) (node (node (node (lf 891803995215036551) (lf 125357211287616) (lf 891803995215036551) (lf 891803995215036551)) (lf 7315267629) (lf 1679437) (lf 1007667)) (node (lf 14161240211) (lf 1532083) (lf 1098997070630109380) (lf 3227907)) (node (lf 103364831690900) (lf 11658630518499585720364) (lf 140202833862863) (lf 3326269)) (node (lf 125906229436549) (lf 11953868503918561476612) (lf 57731273498665) (lf 9664225296))) (node (node (node (lf 84122371432581) (lf 1925187) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 7449731143) (lf 1859763)) (node (lf 12147925139) (lf 9002857885867424759972) (lf 999917878962176198) (lf 3293455)) (node (lf 53328528744465) (lf 12953575611) (lf 1153045214564909264) (lf 3227975)) (node (lf 127004935774343) (lf 12027664488512300269574) (lf 909419) (lf 116558433779736))))) (node (node (node (node (node (lf 548869) (lf 10201423896) (lf 548869) (lf 548869)) (lf 1384489) (lf 15503909063) (lf 1925347)) (node (node (lf 92919001391241) (lf 117661971955796) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 14027448519) (lf 16443416757)) (node (lf 14295441557) (lf 12416606375) (lf 123709622509781) (lf 3293461)) (node (lf 1297089473536073744) (lf 17114341567) (lf 1153045214162190496) (lf 3244363))) (node (node (node (lf 2483200005) (lf 105564391079976) (lf 2483200005) (lf 2483200005)) (lf 128104984289447) (lf 15638143185) (lf 13503584176538449985582)) (node (node (lf 11745239183) (lf 15772418144) (lf 11745239183) (lf 11745239183)) (lf 26941055115281) (lf 1712335) (lf 1007677)) (node (lf 17593863946260) (lf 106115288703145) (lf 14698569883) (lf 3309861)) (node (lf 15101075617) (lf 35738289143856) (lf 130307497435301) (lf 3318163))) (node (node (node (lf 2617319431) (lf 123157382692916) (lf 2617319431) (lf 2617319431)) (lf 876603) (lf 12175328519692063703106) (lf 17248919761)) (node (lf 7674638247921714299016) (lf 11879653521) (lf 14698586323) (lf 9445881521099197104318)) (node (lf 1794203) (lf 12550824091) (lf 69825364451415) (lf 3260721)) (node (lf 88255274378863047984037892) (lf 1597507) (lf 495453140528185382) (lf 3285391))) (node (node (node (lf 13745036271621) (lf 14227767363) (lf 13745036271621) (lf 13745036271621)) (lf 12685025453) (lf 14027432133) (lf 2007267)) (node (lf 46732801122323) (lf 29140480991253) (lf 1098997070629994644) (lf 3326211)) (node (lf 12819062927) (lf 12953559221) (lf 17114587355) (lf 3309887)) (node (lf 1026919682631049348) (lf 15369674949) (lf 15638257893) (lf 125353990062096)))) (node (node (node (node (lf 548883) (lf 12080021539) (lf 548883) (lf 548883)) (lf 26940786647049) (lf 118211393151111) (lf 7315693613)) (node (node (lf 6198790635083801870468) (lf 14227955796) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 14966972615) (lf 16577781975)) (node (lf 12147925125) (lf 104465954128038) (lf 123709622509721) (lf 3277079)) (node (lf 1843361) (lf 1564859) (lf 15504023779) (lf 3178833))) (node (node (node (lf 10000343173) (lf 117659019165736) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 972891882010476680) (lf 17114718415)) (node (node (lf 927837190414786694) (lf 15772450916) (lf 927837190414786694) (lf 927837190414786694)) (lf 11215908654132681342992) (lf 14027448465) (lf 69827243663455)) (node (lf 101715094446217) (lf 864792845361676440) (lf 745557) (lf 3227943)) (node (lf 319523) (lf 35738154827808) (lf 9003056068993060733092) (lf 3228003))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 1925293) (lf 1925325) (lf 1153052362330144976)) (node (lf 1204243) (lf 3959857203) (lf 14698569875) (lf 17249067201)) (node (lf 14698111123) (lf 35738222026805) (lf 12913288357382577635406) (lf 3227955)) (node (lf 125905692598437) (lf 1614019) (lf 9076870068535266394310) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 15033172035) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11611185293) (lf 15906480269) (lf 2023651)) (node (lf 46732801122309) (lf 29140413874196) (lf 6308945942) (lf 3293449)) (node (lf 122056529363086) (lf 1564735) (lf 9371954918371161194702) (lf 3195205)) (node (lf 56627600613383) (lf 117111747289221) (lf 15638257833) (lf 139647641436176)))) (node (node (node (node (lf 1597575) (lf 14227767331) (lf 1597575) (lf 1597575)) (lf 468396903785332744) (lf 14564253893) (lf 15906480301)) (node (node (lf 11611021453) (lf 125358687682646) (lf 11611021453) (lf 11611021453)) (lf 16040583343) (lf 14966972559) (lf 1040507)) (node (lf 47830433718291) (lf 135252682408102) (lf 14564368537) (lf 3195163)) (node (lf 12953329809) (lf 17114325167) (lf 59930162520101) (lf 3178845))) (node (node (node (lf 11074117765) (lf 11275165736) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123400) (lf 1044953874766004360) (lf 140203773452463)) (node (node (lf 2951623176328392572936) (lf 139653412798566) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12953460911) (lf 15101206733) (lf 69827176546366)) (node (lf 972865490711117960) (lf 4228341811) (lf 696397) (lf 3162411)) (node (lf 29140078370853) (lf 141300197695665) (lf 61029942616135) (lf 3178861))) (node (node (node (lf 11208351879) (lf 116561118134336) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 1794243) (lf 1153052362061512880)) (node (lf 3422740499) (lf 1482931) (lf 5704810516) (lf 3162371)) (node (lf 12684796045) (lf 4362575925) (lf 123710025162959) (lf 3178813)) (node (lf 99517413499013) (lf 1613893) (lf 9076870067985174806694) (lf 92368640737296))) (node (node (node (lf 92919001325703) (lf 15435874371) (lf 92919001325703) (lf 92919001325703)) (lf 15906218125) (lf 6376005711) (lf 2056403)) (node (lf 10268876947) (lf 134702591025317) (lf 122610110881991) (lf 3260685)) (node (lf 122058542629006) (lf 1432213955031851066) (lf 53332622835744) (lf 3342661)) (node (lf 127005338443943) (lf 1630279) (lf 1908905) (lf 105563317338136)))) (node (node (node (node (lf 1409359877) (lf 15435874339) (lf 1409359877) (lf 1409359877)) (lf 101716168335525) (lf 15638077639) (lf 69826438291535)) (node (node (lf 13758734477) (lf 139652339056726) (lf 13758734477) (lf 13758734477)) (lf 35737416622121) (lf 53331750412305) (lf 17114816731)) (node (lf 1253401) (lf 12416622745) (lf 778331) (lf 3326241)) (node (lf 12953329817) (lf 35738356260913) (lf 486445941139456068) (lf 3211615))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (lf 876589) (lf 647235) (lf 17248936169)) (node (lf 97316510998665) (lf 11879686313) (lf 15101206673) (lf 140203773386943)) (node (lf 7969822190145161560200) (lf 12685107379) (lf 69825498701915) (lf 3309867)) (node (lf 55528088969221) (lf 9445602264933595545760) (lf 61029808136231) (lf 3342701))) (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 663629) (lf 811059)) (node (lf 945853788618653843) (lf 1466515) (lf 972894631594852500) (lf 3252619)) (node (lf 103364831690892) (lf 106115557187765) (lf 15101321423) (lf 3162431)) (node (lf 810742502202318980) (lf 11953940561512599404548) (lf 7047274537) (lf 13087408144))) (node (node (node (lf 9731907717) (lf 1597547) (lf 9731907717) (lf 9731907717)) (lf 7449485359) (lf 5302181903) (lf 1728691)) (node (lf 14295408787) (lf 9002857885867424759956) (lf 1108007568621101266) (lf 3326223)) (node (lf 53330676293657) (lf 12953575611) (lf 1013431976446263456) (lf 3293511)) (node (lf 11745419399) (lf 12027736546106338197510) (lf 876643) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f61fc854109d9 0xc3e1878673062d 0xbee17d866b0609 0xc1608781d706d6) (w 0xbea18bc2d70625 0x1ae245fc10f03a2 0x9bc0ac48c18d2e 0xe2c12a48c384da)) (q (w 0x1a1c1fa43818702 0x3b417648c58d0a 0xd9c19482fe918f 0x16b433385b29193) (w 0xa6614c80ae8b5b 0x16ce339867d0ba1 0x232e2af855508b5 0x137e273866909bd))) (q (q (w 0x13fa273c67709c1 0x3f40ac48cd8d16 0x19c428148cf8286 0x140e20084fd89fa) (w 0xfa427148d18aae 0x1f1c39848d3822a 0x23560ca813c8e63 0x235e1958329104d)) (q (w 0xdfe1bf838904a9 0x170246cc1930279 0xcb446c48db8b16 0x237e28b884291bb) (w 0x1e12470c10d09c1 0x1b442c048e38fa2 0x65409b48e58ac2 0x23a61cd825491cf)))) (q (q (q (w 0x23ae28c85171111 0x23b628c85111129 0x65441888dd10b5 0xe6418748dd827a) (w 0xc4a478c1fb11df 0x215a479c68d0732 0xc9441348f58a2e 0xc843fb48f78646)) (q (w 0x219247cc8f70fe6 0x101c28048fb91e6 0x23fe34b86b491fb 0x1372480c55b09fd) (w 0x146442d490387c2 0x241e28c88a8920b 0x2382484c6970d6d 0x22bc12a48e18d0e))) (q (q (w 0x13f2485c1cb03a6 0x176c450490d8812 0x1c5e3e88716921f 0x5b2488c70b0235) (w 0x19cc17f49138312 0x245e0828134922b 0x95248cc1890269 0xf8426f491b8576)) (q (w 0x247e16283c4923b 0x5ba490c19f0269 0x12f42c349238312 0x249e1b783ac924b) (w 0x2092372c6e50e21 0x1c4646b883d065a 0x111c39f87a70f15 0x18c412a48d78492))))) (q (q (q (q (w 0x7e418a49298c0a 0x40416d82fe9257 0x24be23f84ec925b 0xc4a498c4090035) (w 0xe341e1493386de 0x1ba43a049358326 0x131427047418492 0x24e63468312926f)) (q (w 0xe1449dc1f9061d 0x24fe1c68174927b 0x168a4a0c2df0625 0x15ac46649438cbe) (w 0x251e0c48136928b 0x252608281071085 0x252e34382d705fd 0x253618f83251049))) (q (q (w 0x253e21984670869 0x1e824a8c53b0aed 0x1c4a386c70d0f9a 0x952389c11b0dd2) (w 0x102428047a184ca 0x25560a180de92a7 0x256607f895785be 0x17524adc2df0035)) (q (w 0x7d4187495d8d22 0xe461c8825492bf 0x20f24b0c3850625 0x24c24b1c8470356) (w 0x162c2d1493187a2 0x6840cf885a92cb 0x25a62ad84fc92cf 0xc524b5c69b0d71)))) (q (q (q (w 0x5b24b6c6710cfe 0x1a3418a496f81b2 0x1cfe39f824892e3 0x25ce2f781fd046d) (w 0x1a44205895b0629 0x524294495b83f6 0xb141e14975899e 0x66c2b0893e92ef)) (q (w 0x25e61cc8174927f 0x8da4bdc6930629 0x4da4bec5f7058a 0x22409e497f8112) (w 0x260e081813e9303 0x15ba4c2c2ab0fc1 0x5b424789878a4a 0xf9c2d7498982ea))) (q (q (w 0x263635186809317 0x263e22388e30f85 0x6d410a49918c4a 0x26563e686dc9327) (w 0x1e1a4cbc0110e76 0x26562238011132a 0x1b2a4ccc60b0d55 0x1f343c3499b8cf2)) (q (w 0x267e32d85a0933b 0x13b24d0c34d0d55 0x1ba437349a38a86 0x1ba616d80de8dcf) (w 0xbfc1c7826d04a9 0x269616b83170602 0x10da4d3c2dd0d01 0x6f410a49a980fe)))))) (q (q (q (q (q (w 0x26b616e82549357 0xbba4d7c10f02c5 0xdf41df49b1836a 0x121c30b845a9367) (w 0x26d61e886570ca2 0x9ae32b826b0c9d 0x9524dbc64f0c36 0xd5c1d749b98d42)) (q (w 0x26f60c587dc9377 0xf141e1836906fd 0x1b7c36e8010937f 0x195c234861a8dbb) (w 0x5140b846df8ca2 0x270e035812a9383 0x1f2a4c6c4cb1319 0x182c32949c58e82))) (q (q (w 0x8044d68312938f 0x272e16b82fc9393 0x9524e6c2d7109d 0xdbc35b49cf83ee) (w 0x265e4cb824893a3 0x9224e9c1d91395 0x196c2cf473b8e76 0x1e1e3c3844693ab)) (q (w 0x9521afc35f04a9 0x218c1b1c36b06c6 0x27660a3852893af 0xbfa4edc69f0ace) (w 0x3b417749dd84da 0x27861eb84d693bf 0x424f1c65d0d71 0x5c236bc6d90dae)))) (q (q (q (w 0xe141dd46d98286 0x279e1c386c293cb 0x277a4dcc6091371 0x1b2a4f4c1ad0362) (w 0x27b634f89eb8ace 0xd2a4f7c14708b5 0xdc44e249f185ba 0x1ad435c82870c4a)) (q (w 0x27ce1f985ae938b 0x58a4fac36705fd 0xe6436549f7831a 0x27ee074812c93f3) (w 0x3224fec14302b9 0x1f3c38a49ff812e 0x271e14e89c68e2b 0x137a500c2c30191))) (q (q (w 0x150c41d4a0387e6 0x13244ac4a05905e 0x281e1c986ca92b3 0x4e2504c14702b9) (w 0x3640b74a0b8312 0x283e26284fe941b 0xd1e1a483470d01 0x238e22388e30f3d)) (q (w 0xd041b64a118a9e 0x281e3508a068683 0x4fa509c291015d 0xaac1d74a15811a) (w 0xe644cd88f2942f 0xd7e1b2835e9433 0x124c4f74a1b85fe 0xf44465817502e2))))) (q (q (q (q (w 0x28762ad857e93df 0x15fa50fc3d709bd 0x13142714a21890e 0xbbc32f85a09447) (w 0x195c2348650944b 0x289e05380ca88d3 0x952514c09702c5 0x154427d4a2b8c6e)) (q (w 0x13342804a2d8996 0x172c32c4a2f8d26 0x15643624a318caa 0x952519c693070e) (w 0x1b1251ac36106d2 0x162c2e14a378ac2 0x1dbe3e8876e9473 0x235a51dc05b0629))) (q (q (w 0x174251ec61f0c42 0xa3c1024a3f8b1e 0x19fc4b683131483 0x2916029813c9487) (w 0xc541898a3b1481 0x28d44d94a418a02 0x26fc16082b704aa 0x26fe25885869367)) (q (w 0x232e420884f1195 0xefc1e282c106fd 0x29262ad8584948f 0x175a4c1c0831305) (w 0xc522ebc61d07ee 0x41417d4a4b83d2 0x293e14483c2949b 0xc4214dc0a70535)))) (q (q (q (w 0x5141a54a518402 0x1a341c3831094a7 0x283e2838a0e94ab 0x28ca52bc61d0b9d) (w 0x5140ae4a338da2 0x1e8614587a094b3 0x138a52dc0550ba5 0x1a1c2628a5d821a)) (q (w 0xf0c14686c294bf 0x1b9c0084a618702 0x298e2ac84fc8dcf 0x163c2f2868f0ba5) (w 0x299e15b835e94cb 0x293e1c18a4f0621 0xc52534c0530629 0xe0c1af4a6b8406))) (q (q (w 0x5d2536c3c50786 0x2940654a6f814e 0xe461cb839094e3 0x29ce34281dd0601) (w 0xc4253ac61d0d85 0xa3c18a4a778526 0x195253cc2d7062e 0x1a4418b4a7b8c16)) (q (w 0x27764ee830094fb 0xc3a466c5591199 0xa440ba4a7f86de 0xc3a540c395061e) (w 0xe4418b4a838512 0x2a1e01b8162950b 0x2692544c58b0b89 0x1a3454249a594f2))))))) (q (q (q (q (q (q (w 0x2a2e3698a46950b 0x2a361c3868d062d 0x1b0a547c0a90935 0x17ac21a4a919372) (w 0x15c0614a93897a 0xdfc1e14a9580a6 0xf8c2d44a978336 0xfdc52b4a998c26)) (q (w 0x2a6e33c86c294af 0x2a0e1c18a830785 0x2a4a54ec385061d 0x18c44dc4a938816) (w 0x1dc254fc6c90d8a 0xf7c4cec447133a 0x2a8e16b88f29543 0x18a450388e9153d))) (q (q (w 0x299c52348e98d12 0xb041e24a4794da 0x19d42d84a6786ca 0x1b1c33686c894db) (w 0xdc13781e28d8f 0xa6624c82988d93 0x18e2509c0571425 0xf4420946398c0a)) (q (w 0x13461e984d08827 0x23121fac3cf07e9 0x143446848c5879e 0x186e301861a91a3) (w 0x2a8a546c31b1519 0x142c52f4aa5863e 0x232608288c894bf 0x7c2308c5fb0c21)))) (q (q (q (w 0x6bc0f941f1835e 0xb560d882d483e7 0xff21efc3c907bd 0xf2c1ff43fd8796) (w 0x7160d681c487ff 0xf72313c5fd0c4d 0x17f431243dd8792 0x16362ff858c8c4b)) (q (w 0x7220e3c1ad038d 0x1ec4b941c9835a 0x262e341898a92e7 0x29724f9c68313e5) (w 0x1a444e44a5d8d0e 0x26d612789b49393 0x290a4f7c18f13dd 0xf444ad4a438ce2))) (q (q (w 0x24be2a4892e92b7 0x4251ec5fd1479 0x1b6c00846e38dc6 0x4637080108db7) (w 0x922370c7370491 0x1cf412447378e72 0x1ce63a782d48493 0xb5239ec75105a9)) (q (w 0x1d4c16a474d8e9a 0x1d2e3a582d48e9f 0x111a16ac75505a9 0x1e1422347518f06) (w 0x1d563c484468ea7 0x111a3c1c78b088d 0x1ebc2c644478f1a 0x1e263d6858c8f0b))))) (q (q (q (q (w 0x16323c5c7b10b19 0x1f3c3af458d8f56 0x1cae3e7872a8ebf 0x1e723bcc7cf0ef1) (w 0x1f3c3e0478d8f9e 0x1b863e786e08f3b 0x1d423a5c7cf0e95 0x1f3c2c647518f9e)) (q (w 0x1eae3e887b88b1b 0x1cda36dc7d10db5 0x1f443a647378fa2 0x1d4e3e887528e9b) (w 0x1bb23c4c7d10f11 0x1f3438146ed8f9a 0x1c8e3e687228e07 0x1dc2397c7cd0e5d))) (q (q (w 0x1f343be47718f9a 0x1ce63e687388efb 0x1c923c2c7cd0f09 0x1f1c3b947258f8e) (w 0x1bde3e386f68ee7 0x1e4a3a3c7c70e8d 0x1f1c00847938f8e 0x9263e382488023)) (q (w 0x1bba3aac7c70ea9 0x1e9c37c46ef8f4e 0x1bf63d386fc8df3 0x1c72383c7a70e0d) (w 0x1e9c3ba471d8f4e 0x1dfe3d3877e8eeb 0x1e623cac7a70f29 0x1e9c3d247998f4e)))) (q (q (q (w 0x1b8e3d386e28f4b 0x1da23c1c7a70f05 0x1dac37f47698ed6 0x1ca63b587288dff) (w 0x1cd238cc76b0e31 0x1dac37847358ed6 0x1c263b587088de3 0x1bea3aec76b0eb9)) (q (w 0x1dac38f46fb8ed6 0x1d263b587488e3f 0x6a16ac76b05a9 0x114400d476b9102) (w 0xf4e1e9801a88a3 0x6a1e7c3cf0035 0x21fc00d47a7902a 0xf1e1e3801a8f5b))) (q (q (w 0x6a1e8c3d10035 0x112c00d43d587aa 0x115e22b801a8897 0x6a3d7c82b0035) (w 0x21a400d47b190ea 0x1f0642a801a8f73 0x6a3e3c8850035 0x21e400d47cd90da)) (q (w 0x1f463fd801a8f9f 0x6a3fdc8710035 0x1f7c00d48159082 0x6600c845a8037) (w 0x116a00ac01508b5 0xc8449e4017802e 0x1e2e0d9878a88b7 0x1e222c6c1b30b19)))))) (q (q (q (q (q (w 0x6cc3c247898366 0x1f7e4e4830e8f0b 0x2892415c6931481 0x6f42d24841837a) (w 0x6f44a182ea90ab 0x21b603c8a9290d3 0x21c616882cf132d 0x21d617882ed0376)) (q (w 0x12f42f883e7086d 0x277401881e290f3 0xfac21b487f8602 0x174a440c5f1097a) (w 0x24f60fd88858d22 0x250e30984b70c9d 0x1eba4e4c3911271 0x10d2512c0fb0216))) (q (q (w 0x235a520c4bd0bee 0x168c2fd825d08c6 0x7441804aa78b42 0x1574255857c9553) (w 0x18a42f685b29557 0x2abe1eb859e955b 0x18a4558c1fb0ba1 0x1a342f9858f1567)) (q (w 0x2ade0de82ea956b 0xc5255cc3d709c9 0xbf254ac693152a 0x1db41ee4abb8076) (w 0xbec3648162957b 0x7b40f78996957f 0x2b060f48214932f 0xdbc1dd4ac3836a)))) (q (q (q (w 0x19dc2038504958b 0x25ae29f896a958f 0x502564c0fd0f71 0x1c3c08e40d581aa) (w 0x62c3f04acb8022 0x2b3e16c8a52959b 0x2b460d781ad0429 0xb6c569c4cd01bd)) (q (w 0x2b5e07e814315ab 0x258256cc0e5024d 0x258634982d70636 0x135a56dc5950cc1) (w 0x50419d4add81c2 0x2b860bc89e495bf 0xdde1bb824306f1 0x1fba1bcc5990cc1))) (q (q (w 0xc6c4e54ae38346 0x2b9e2b586ca95cb 0x13822e5c5cb0861 0xf72574c1130a12) (w 0x2bae2cf85a1037e 0xf1a576c18b0fb5 0x1f02577c101022a 0x2bc600a80170032)) (q (w 0x22ec00a80170f8d 0x2bd60b480c895e7 0x2bde049807f0199 0xf02538c07514e1) (w 0xc6c1dd4af9871a 0x29404b80c295f7 0x2bfe18d831295fb 0x2bea570c31b15c1))))) (q (q (q (q (w 0x168440e4b01870a 0x2bb2581c1ad0366 0x142427f4b05831a 0x1a4c2b58b07898a) (w 0x17ec30086aa9613 0x2c361c283c29617 0x1023abc75706b9 0x1a1c5744b0f83ae)) (q (w 0x1a41ee4ae9898a 0x2c4e2b484fc9623 0x1ada469c68711a5 0x2c0258ac27d04fe) (w 0x3840964b17831a 0x2c6e16b83029633 0x194095804d042d 0x1b3c0c68af8963b))) (q (q (w 0x2c7e31286b495f3 0x2c8615786e10e85 0x1e3a591c0290b49 0x2baa592c4a30ea2) (w 0x1e443b78753079a 0x1b9c3bb47918946 0x2bae1e4802907ba 0x2c9e16b831b05fd)) (q (w 0x2ca636b870101e9 0x80414dc3950535 0x223412a862d1657 0x1a4c58387e11122) (w 0x2cbe3498b06965b 0x2c1a598c0290259 0x17fc2d04b338d16 0x2cde39c873a966b)))) (q (q (q (w 0x189435b4b39866e 0xef41b28a9e9677 0xd96367831b070e 0x111a59ec20106c5) (w 0xd9c57d47498e92 0x1f0259fc38515f7 0x5d42608af7014a 0x1f6c432839915ae)) (q (w 0x5f40bf8179167e 0x2d0e0df82169683 0x19825a2c7390cc1 0x6b410b4b478b16) (w 0x1e542514b49835e 0x2d362f586529697 0x22dc5a7c68f160d 0x2cfc2b5886496a3))) (q (q (w 0xa740bf81791682 0x2d4e02785c49683 0x2d5613f827b1471 0x2d5e03480eb0259) (w 0x17025acc58b0b41 0x2d7623d8b5b8902 0x2cc25afc77707b9 0x2d444494b3180d2)) (q (w 0x2d4e0268b5296a3 0x2d860df80290b45 0x167a5b1c6290cad 0x6fc5914b658b16) (w 0x2d9e1c383bc9647 0x2da623084650b49 0x2cea5b5c6930631 0x235c3a983710f86)))))))) (q (q (q (q (q (q (q (w 0x16845ac865b0bfe 0x17f435a4b3b96d2 0x1a7435c4b6d8c02 0x2ba442b4b6f86e2) (w 0x2dce1b382fa96e3 0x11942cf4b758636 0x2de631486c696ef 0x18a42f584c10ca5)) (q (w 0x2df620385ce96f7 0x2d4a5bfc6290bd6 0x13142724b818b16 0x2e1626084309707) (w 0x1aac5c3c5970cc1 0x2c8419b8b898666 0x5f42ba88c116da 0x2e2e12c8697162a))) (q (q (w 0x2dc2b9849f163d 0x1bdc3a38091055e 0x2e0438087050f3a 0x34459480f50096) (w 0x6fc5c5812b025a 0x14d42998259041e 0x2dc258fc697162a 0x15d4460836f15f6)) (q (w 0x2bee299829d02f2 0x7cc39986e50239 0x2cc408ec5a30b16 0x4ac09680d11652) (w 0x2c7434b8b15042e 0x15dc23c86b49717 0x17ec59a4b8d8a8a 0x183c12d86aa966b)))) (q (q (q (w 0xabc0358b8a971f 0x2bec5c687510e86 0x14cc1708b1f166a 0x2e3c58a852d0a6a) (w 0x1d2c3304afb8d2e 0x1c043a882470bfe 0x4ac09680d101ea 0xea258fc20f037e)) (q (w 0x235c3548b8b86e2 0x2e3458f8b351676 0x14cc1708afb02fe 0x2e3c58a852d0a6a) (w 0x2ba44334afb8d2e 0x13140898ab8963f 0x205c2d18ab98d0e 0x2d0259dc1ad0366))) (q (q (w 0x14cc58f8b3b15f6 0x2dc454688b89683 0x2e4605b849f0ea2 0x1aaa5c3c6a5170d) (w 0xb5c57f49d593aa 0xf745c389d495ff 0xabc121874b06ba 0x1d1c3ac80911722)) (q (w 0x1c0c02587730dee 0x3d459487010e0a 0x2d04095812d01a2 0x2bec296853505c2) (w 0x9642998b1f1676 0x15da025c1bf041e 0x2cb22a7c54f0946 0x1734446475986d6))))) (q (q (q (q (w 0x19a434386cb0a0a 0xc643ac8b1b0cca 0x2e1a596cb5105ae 0xd441d489d5066e) (w 0xf742a784430dc2 0x14cc59d852d0a6a 0x1c143b987930f1a 0x4b406880f50e02)) (q (w 0x5fc155829f0256 0x96410781bf0096 0x2c7c59d8afb05c2 0x344594404b8a66) (w 0x58c5c18acc8887 0xc4c59686c905ee 0x2d4434582d70eb2 0x13f4284888c85ef))) (q (q (w 0xf3a2a7c05b0406 0x2cb417b8759807e 0x1a2c16b83190a9e 0x43c3dc42f796a2) (w 0xc642a782f70226 0xcc41a883a906de 0xbde5a8868b05ae 0xf741d486a90b49)) (q (w 0x1b843b0876d06f6 0xc623b9cb350e6e 0x22dc36a849d1462 0x15ac2bb869305ae) (w 0xe742b882f70a76 0x2d1c1a883a906de 0xd4434c86ab0c16 0x33c06b82f78ee6)))) (q (q (q (w 0x2c7c29a82071596 0x5fc58e85331676 0x2cc408e82168ee7 0x2c743b9800300d2) (w 0x34c17b411d82fe 0x49c0348b29019e 0x81c170811d0256 0x14cc59d8b1f0a6a)) (q (w 0xa7c152817f163a 0x2cec57d829d0556 0x12e0258533163e 0x2e3a08ec96116e1) (w 0x47217bc60f133e 0x222a025c5330096 0x12c3b9c53315d2 0x1e3610083188097))) (q (q (w 0x138420481010f61 0x1314284850111a6 0x28c601382168f27 0x5400c80170f61) (w 0x1d845c6837a959b 0xccc56888d70e6e 0x2b1a57dc3af075a 0x18a43654ac78d16)) (q (w 0x153c1028ac7163b 0x1a2c2a7c2d70632 0x284423d8a8916a2 0x15ac2a74a118a76) (w 0x44c58d454f8d16 0x2a242a788930d0e 0x28442bb879108ea 0x85410c81b500d6)))))) (q (q (q (q (q (w 0x2bec13c83730502 0xdbc1d7834d040e 0x153e1d78359075a 0x17fc4478ab90b3d) (w 0x14b435486a70a9e 0x86a2a7c3af0a6a 0x153a3c8c1bf00d2 0x142447e454f963e)) (q (w 0x14cc2a74a11898a 0x1a4c57f404b8096 0xc640f482188a9f 0x12e025811c9573) (w 0x47634586290ba9 0x12a563c6cf0781 0xadc12a404b8a66 0x2c7e0bf8b7095f7))) (q (q (w 0x1314596c11309c9 0x12c4b08b1e9663 0x218c578404b8a66 0x2bc634a86ca92c3) (w 0x2c7e2fd85ff0b3d 0x32259dc69d0d6d 0x1e4a5a0c0a9095e 0x14cc44547938d0e)) (q (w 0x7a418c47938f26 0x2dc600c83d096a3 0x63454f82c10781 0x18425c1c6cf071a) (w 0x18925c7c7830f7a 0x1df43c34b918f96 0x2bdc53887b09727 0x12c3b94b958982)))) (q (q (q (w 0x22ac34787928097 0x12e02585e10bbe 0x1b0a3b9c18b1729 0x2abc27247938702) (w 0x1b82557c67b0b12 0x196c3b686ab06a2 0x83c2d285a107ba 0x2e56152829f00d2)) (q (w 0x85c0da8b3d1635 0x2abc2e881e9172a 0x17ac31486530c16 0x134c44d8819113a) (w 0x130414e81130d0e 0x2cf642c82ab0fc6 0x2bac5cac1bf0b45 0x4b45a980d10886))) (q (q (w 0x26725cbc58b0256 0x2a2451c83dd08fa 0x1a4107820d0b46 0x2cf444c858b172e) (w 0x226c435881905c2 0x1742106c4d30bc2 0x7a44cec5eb0c52 0x6d45ac82151132)) (q (w 0xd343548b1b155e 0x14b4089820d075e 0x1a1c2f088590a6a 0xd445c5420d8d1a) (w 0xa7c152873e955f 0xd641b988d6967b 0x2abc59e83af075a 0x14d42968b8d0f06))))) (q (q (q (q (w 0x226c43588190d2e 0xdcc1d64b8b90b2 0x18b410085d0972f 0x8345c5889e9733) (w 0x221a106c04b112e 0x12c1068b8b8a66 0x2e6e14e8af8841b 0xe1c1b282c1153d)) (q (w 0x1f321b2c6cf0d1a 0x227400c8015002e 0xd9c0898b26973b 0x14cc4438b9f8d0e) (w 0x2b82106c04b041a 0x5f43f182c906ce 0x12c106817f10b2 0x8363b2837a8097))) (q (q (w 0x18a4282867b0b9d 0x1b2a570c5eb080e 0x1a3c5704ba18cea 0x254e349895295c3) (w 0x2a7a5d1cb6f11ad 0x2a425d2c6cf0702 0x1b3c16082b70702 0xb240cb83c08703)) (q (w 0x17ac31484689523 0x2e9e36786290702 0x2ea62f584070869 0x173a5d5c62d0ba9) (w 0x1e1a5d6c6c10cea 0x2bca29fc5450a7e 0x168a579c8bb0032 0x15ac4494baf8412)))) (q (q (q (w 0x2bee1608afa9763 0x2dc6200840916e1 0xf425d9c2b90191 0x13144694bb58202) (w 0x2ede1f2843691a7 0x13f25dcc359075d 0x1fc21a4bbb880e 0xa7457b4bbd8982)) (q (w 0x1d42608434977f 0x10d4019842c9783 0x2f0e08084e28067 0xf4255dcabb05fd) (w 0x131420484191786 0x187451c4bc591a6 0x2f2626683d2978f 0x1b0a5e5c3f5085d))) (q (q (w 0xae44dc82550726 0x18bc4db4bcd8586 0x2f4604c8162979f 0x3225e9c6310d85) (w 0x29425eac2b9014e 0xd8c17f4a51872a 0x2f3432b4bd78226 0x1d263a482ac979b)) (q (w 0x15da5eccb550759 0x1dd43de4b5d96ba 0x17025edc61107be 0x2d745eec47908ea) (w 0x2f7e166866096bb 0x2f862f686290ca5 0xc425f1c2a9075d 0x7ec08e4be583ea))))))) (q (q (q (q (q (q (w 0x71208ec5f7080e 0x17ac2e74be784c2 0x1a2c5bf4be98c52 0x2ace2f68ab296ff) (w 0x18425f5c3570d55 0x2fbe3708bed8f6e 0xbfa5f8c3e703c5 0x12942c24bf3820a)) (q (w 0x123c2094bf58abe 0x3e403c87ae97ef 0x4fa5fcc139027a 0x13b25fdc0830212) (w 0x50c3d74bfd8a76 0x29ae3488a6a97ff 0x300634486290701 0x296a480c50f1201))) (q (q (w 0x184c32c4a5b80a6 0x6400a87ae9807 0x301e0ff830e980b 0x16c14985cd0409) (w 0x302e08181629813 0x25b42804c0d8136 0xda45308a34981f 0x304603c83d294c3)) (q (w 0xf7a5f8c3e917e1 0x1b2a609c6d70eda 0x27740f14c158532 0x306604b80cc982f) (w 0x305260dc4c709c9 0x1a1c17f4c158cf2 0x18540ec85aa983b 0x30862c785aa983f)))) (q (q (q (w 0x308e081807d0269 0x140253bc29714ed 0x3f43d74c25898a 0x30a65f884de984f) (w 0x1212615c1e9061d 0x131426e4485925e 0x1b1453b89b8925f 0x137253bc3910d8e)) (q (w 0x30a2616c51307ce 0x141c49b4c298a26 0x30c66148300985f 0x5d2619c4bd0cb1) (w 0x274a61ac30f00ae 0x43c53949d386d6 0x309e0878c26986f 0x143461cc4bd0b09))) (q (q (w 0x30f629b87529877 0x291a61fc36f1211 0x14cc43786d3034e 0x135a620c31b10fa) (w 0x31161e48c4381da 0x31066228c41107d 0xf141df83430f41 0x69c2ad8c3a988f)) (q (w 0x1a5c3304c498da6 0x313631886c69897 0x2382627c9a31105 0x14342be48e18a2a) (w 0xfa426f4c51897a 0xf9c4394c538222 0x315e261858298ab 0xc0a58ec6891639))))) (q (q (q (q (w 0x100c2e74c5983ba 0x3176344863518b7 0x168a62fc0ad02e9 0x18a43604c618bc2) (w 0xf2c4d146c18d12 0x319628b813698c7 0x33405484bb0029 0x1f7403e80930186)) (q (w 0x62414e887d0556 0x31a60e9823098cf 0x2516262850b1289 0x2df2510c5571441) (w 0xf2c2784c6b8d1e 0x18bc2ae86c698db 0x6400a83c698df 0x1236246817498e3))) (q (q (w 0x3182639c5170271 0x31861e683c9037a 0x31d634183e709c5 0x21da63bc27103bd) (w 0x23409d4c798b82 0x23f634788fc98f7 0x317a623cc4705f5 0x2a2443b4c5f8abe)) (q (w 0x31fe2b086c698fb 0x1b1a640c4d710cd 0x15fa641c62f0ada 0xf9c2d64c85897a) (w 0x58c0168136990f 0x6444bf402d8206 0x64404381349913 0x323615583ac9917)))) (q (q (q (w 0x1612647c1a70b05 0xf9c2d44c918332 0x325616386569927 0x325e1e48add026d) (w 0xee609b83b90275 0x21ca64cc4a7086d 0x31d264dc8770bb6 0x14344864c9d81c2)) (q (w 0x41c4334c9f8ab6 0x15fa650c0e109ae 0x156461d4ca38962 0x329625e85829877) (w 0x137a653c06b0259 0x3e456a4ca987ce 0x32ae26484e095ab 0x31c643e801718e1))) (q (q (w 0x2202656c5eb0c9d 0x132463a4caf8106 0x32ce2af857e9963 0x14ec276855b10d5) (w 0x122424586c6996b 0x32d61e58cb4996f 0x175265cc3cd1895 0x15fa65dc68f080e)) (q (w 0x15846484cbd831e 0x32fe26584fe9923 0xbaa660c0fb078d 0x133447e4cc386ae) (w 0x33060858cc0998b 0x332663c08d10fd 0x10b2664c4bb0132 0x100425385f107ce)))))) (q (q (q (q (q (w 0x333603c84509997 0x167a667c40b0b9d 0x33461e683c90bb6 0x24de086850b126d) (w 0x10ca497c3e7125d 0x2dc46388a2f199a 0x3dc06f4ccd90fa 0x254c29283c705be)) (q (w 0x1a4c66684cb09fe 0x334e2598436999b 0xdbc55c4ccd999a 0x2ae61558181075a) (w 0x214c55c890110dd 0x21dc41585df0646 0xf1c16f84cd11fa 0x22403c88290fba))) (q (q (w 0x1a4c666805f011a 0x132c2b284fe9057 0x31c255cc6931203 0x10cc2438ab90966) (w 0x20ae4158083086e 0x138a55cc10d1901 0xf1a640c683020e 0xb7c02985af0062)) (q (w 0xc4c187866b0cfa 0x335616f8314999b 0x19ec2d78c770b51 0xb7c4aa8c778cd2) (w 0x4bc0418079078e 0x10da097c31f064a 0x3844a34955897a 0x219a66bc3c909ae)))) (q (q (q (w 0x32060978cd71902 0x320463b810b128d 0xc940978cd710ce 0x3844d8412f863e) (w 0x19ac33e813b0b5e 0xe644798ccd059a 0xf2c4d188830d1a 0x3206415886b025e)) (q (w 0x13b42a18aa51105 0x21ac1e58c81107e 0x4e2415c86f1056 0x20ac1e481951942) (w 0x38455c412f825e 0x3ec658482b8792 0x320603c813c9573 0x4ba650c1a10271))) (q (q (w 0xe6418c412f8be2 0x21f41c887de9963 0x1534386811a999b 0x1114007800d087e) (w 0x219a21fc4f109da 0x4bc28b870d8a66 0x336628c886e99af 0x2daa097c12f19ae)) (q (w 0x13b4330886b059a 0xf2c1b786b30d62 0xa0c31346b1879a 0x336e34689f899af) (w 0x31f60f481fb18f9 0x150c44186291431 0x21dc27686910a76 0x7a44774a198796))))) (q (q (q (q (w 0xf2c4d18a891106 0x286650c8cdd8bb6 0x20a266fc12f10e6 0xc9441f8ce198c2) (w 0x21cc66f8ce3863e 0x142c26f4cdf825e 0x1372672ccdf10d6 0x33946608a3b0cd6)) (q (w 0x1a4c28584c50a02 0x21cc66f886b19c6 0xe1c1874cdf825e 0x339e0468ce099cb) (w 0x178443b81fb1051 0x337c3864ce98bb6 0x12f404684368e1b 0x4bc43985e11052))) (q (q (w 0x21ca66fc70d10de 0x3362673c12f19ce 0x339c46a4cd98e1a 0x336666c870d10de) (w 0x21cc66c832519c1 0x176466f4cd9825e 0x33860fd831499bf 0x339e08686870601)) (q (w 0x1c34437851919bd 0x198c53c83628e1b 0x168c0da82fb0602 0xf341e4887d1056) (w 0xc7c16b812f10e6 0x4be3868cd9107e 0x1a1c4d2867111c1 0x303a386c87d021a)))) (q (q (q (w 0x20ae349805300aa 0xe9a470c3cb18f9 0xc3c118836f053a 0xf242d181b511c2) (w 0x19f418a48e1879a 0xfa44ad8691127a 0x238467485db10ee 0x4bc63088290bee)) (q (w 0x1c3443748e199c6 0x2694349886b1432 0x238441f810d0d0e 0x1c36671887d10a6) (w 0x4e409e80771981 0x3302470c5150356 0x21ac2858c7b08b6 0x338c470886f1432))) (q (q (w 0x1c360cf870c91c3 0x4e409e80791981 0x21aa386cce30e1a 0x1454285886f1432) (w 0x1c36671870d18fb 0x20fa660c41b0275 0x20a4660810d18c2 0x1a4c280812f11c2)) (q (w 0x23866718c7d098a 0xd5c41f89491295 0x2a2a4a5c34d09a6 0x21aa545c87d0356) (w 0x2a2c4378a1911c2 0x1c341a6894b10a6 0x1c360978c5519c6 0x238616b86850601))))))))) (q (q (q (q (q (q (q (q (w 0x252e09c84250269 0x4f250cc189025e 0x315628c8a8b811a 0x328263eccc70275) (w 0x2b7450c4cc18a32 0x286638688670792 0x119c6384add99c6 0x2334510857f0996)) (q (w 0x4bc2878a630ab2 0x288421f886a9443 0x68408f83cb1106 0x1cbc0f9443f90de) (w 0x1ac43488c789443 0xb341e683cb0632 0xf1a63cc36f1972 0x7a402b821518ce))) (q (q (w 0x5d40a3814318f2 0x214c1b78cb502e2 0x68419288290646 0x21bc26b8cb905ce) (w 0x286418f883f0792 0x2fba633c70d10ce 0x319c1d3829f054a 0x32e434b82cf0d56)) (q (w 0x20a421d887b1026 0x20fc1ab8add064a 0x28641918853063e 0x1c344338533087e) (w 0x10fe13781de8877 0x526267814901bd 0x106c2e7862b18e2 0x80c1e380f7026e)))) (q (q (q (w 0x1a441f185d9060e 0xfac2ef88770b1e 0x20a421d85e110e6 0xc1e0978a19064a) (w 0x219c2e9841b192d 0x163c34885d90e1a 0x178443985df10ee 0x286419288290876)) (q (w 0xc1e0c48307025e 0x21ac2e78629189d 0x1464288841710de 0x21dc348858f060e) (w 0x17642f085df10e6 0x286419288290876 0xf1a097c3cb025e 0x75418c840b05be))) (q (q (w 0x3334197821f127a 0x179c2d785a904e2 0xc1e346812f0b1e 0xcba21dc2cd1985) (w 0x10ec49c8319043e 0xe7409785af036a 0x10ee441868d05c2 0xc6430e81e90b91)) (q (w 0xf2c33a867d0d96 0x30aa386c68d079a 0x17642fa85c5065e 0xc1c43b870d0876) (w 0x268c44183e70732 0x14ec170839d079a 0x21ac09783cb09da 0x144c43743078d06))))) (q (q (q (q (w 0x311443383070877 0xc62183c12f0ff2 0x220c1cc8a19955a 0x7ec289886f1346) (w 0xf2c62288670d22 0x3184414812f0ff2 0x48419c83a8955b 0xd3c16782ed0cc2)) (q (w 0x7040f8872d0e6e 0x2a242e085a30506 0x318455688770bb6 0xf2c278830710e6) (w 0xf24006887b1026 0x21ac09787f9079a 0x1abc66d8882860f 0xce630e853b0d2a))) (q (q (w 0x2ce41d48335166d 0x1abe007887b1026 0xa941d686b106f5 0x1d34398876103e2) (w 0x34357823d0e7a 0x3e14181e9001e 0x21bc26b851310cd 0x1984007817f0242)) (q (w 0xf2c2e085c50672 0x4bc3fc83cd0792 0x150c21d8866801f 0x23cc070888309ae) (w 0x21cc18e81d311c2 0x3c2ef85db1052 0xf241e584f109da 0xc1c41f82d710d6)))) (q (q (q (w 0xce63468cb0801f 0xaac0b180970fb9 0x38409083ad06d6 0x144c43384d7031e) (w 0x20a4631825510de 0xc741b78395071e 0xf2443e83150632 0xb5c435812f0ff2)) (q (w 0x21dc3488307107e 0x26c12a443b801e 0x58c0a18145078e 0x63c070836302ba) (w 0x21f4433851b09ae 0x21ba357c12f0792 0x80c35785131346 0x21ac1e5843b0402))) (q (q (w 0x3c43b8307107e 0xf1c0a6834a8877 0x77417982551372 0x163c2f3898b03b2) (w 0x5361cc82d710fa 0xa741558b7b0fb9 0x182c58d834d075e 0x17842d1859f036a)) (q (w 0x21bc0bf814d10e6 0x1abc343851315de 0xc7410082031052 0x220c1cc89390672) (w 0x1fe41e683c90876 0xc1c41f82d7025e 0xf2c278800f10ee 0xc7417f400f90d6)))))) (q (q (q (q (q (w 0xc1e284800e829b 0x10ee18e81d311c1 0x3c286853310dd 0x21da007c30710ce) (w 0x2e92183c58f0e1a 0x21f44c585a904e2 0x1abe34683e70d06 0x7a430e899b0671)) (q (w 0x179c43b85c50b82 0x1a3418386af0bb2 0x268c29d8883070a 0x144c435886f09da) (w 0x214c1e683cb0a12 0x3844fa4307801e 0x135c357c31b05ae 0x219c622883f0d0a))) (q (q (w 0x4bc3fc83c9060e 0x1fe2183c00f10a6 0x168a358c12f1882 0x286a386c3cd0792) (w 0x1ec1888aef0706 0x21dc414897d0d22 0x21f42ed85e119d2 0x1d3618d868705ae)) (q (w 0xd7c5778383180d 0x1c340da89cb0602 0xb5c343831b0e9a 0x1ac4433887310fa) (w 0x21dc47888828e1b 0x21ac4378cdd1346 0x20a419085090a26 0x219c386883f18c2)))) (q (q (q (w 0x214c18388730d62 0x24f2007c3cb001e 0xd5c1d443078bde 0x1c3603f842e8d63) (w 0x10b4019846b07e9 0x11242558bce8e9b 0x643dc48138d9a 0x23c64488017002a)) (q (w 0xd8c4cdc393159d 0xb0c15c82551372 0x13fc2088bc89437 0x1ee2556c68f09fa) (w 0x56a567c0f70206 0xac448d4add8132 0x2bbe34883109237 0x10dc24880550825))) (q (q (w 0x1a242e74b37885a 0x2f2628f844696f7 0x1a3c5084bcf88ca 0x269e34889a69423) (w 0x175631486890ba9 0x7c2620c03f03bd 0x313e2e085c50506 0x2a3a633c58f1279)) (q (w 0x3bc3734a8f8952 0x643e84c7181ce 0x31e64048015002e 0x325e26481010dd1) (w 0x32c625284b1002d 0x2f3a65ac33d04a9 0xbb435580270dce 0xc8c1874cb985d6))))) (q (q (q (q (w 0x21c41764cc79426 0x24be341892e90e3 0x4fe0468517027d 0x13f2666c0890269) (w 0x17a46334cd98a1e 0x2e1c1308bee98cf 0x293a5f7c6ab08ca 0xefc51a8a610cf2)) (q (w 0x1a3419183870da2 0x298623a83fe949f 0x33760d681b11985 0x4e44c180f70f4d) (w 0x337666e880e99bf 0x176c406843b1039 0xe0c5f24ce38bbe 0x6c40d98c4a99d3))) (q (q (w 0x6cc0d8866099d7 0x1a1c08a8aa899db 0x33c64ee8a8499df 0xfe43b6879d0c4d) (w 0x18345448a3907ba 0x2074581881f0b46 0x140d785f10bd6 0x176412081b3035a)) (q (w 0x14245e28a2e99e7 0x254c3d34bc58d0e 0x20642628509178a 0x2f1640b8ceb19e6) (w 0x2062469c50911a5 0x205c5e288d319e6 0x13a402548d399d6 0x1954366881b0a36)))) (q (q (q (w 0xf5c30e83f7085e 0x168c30585c30b8a 0x130440e8b03103e 0x17c3ea85f10bd6) (w 0x2b4410b829d0556 0x6cc0d681af023e 0x1baa5e2c4d30bb2 0x11f403686270f3a)) (q (w 0x85c2e185c50556 0x6bc2f5881f15a2 0x6cc0d6800b000a 0x208c5e285d90482) (w 0x20323cec8d319d6 0x20423cec79d0bee 0x2a3440848d386ce 0x1e7667588230f3a))) (q (q (w 0x2942493c9271271 0x19a406f4a518d22 0x3e408487a6978b 0x33d61c2881099e7) (w 0xc3a67bc17d0aed 0x33ee0fa8cf9872a 0xb5c67588f31045 0x198c4fa4cfd863a)) (q (w 0xa6c3ea49f585ae 0x170c14e82ab0c3a 0x6bc4fa881115a2 0x338c67e880d0366) (w 0x1b224fac691103e 0x31c32984310b4e 0x17c1fb87d50982 0x2b4410b85c50556))))))) (q (q (q (q (q (q (w 0x20340d981ad035e 0x338c67e879d11a6 0xbfc14982910512 0x207c16b86630602) (w 0x31e53c89f50d22 0x28fa469c4bd0ca5 0xb5c52849f58402 0xfdc5c287d4947f)) (q (w 0x17c0358cff87ae 0x6bc10b84d70b8a 0x34062ef81b3035a 0x205c08a81010f4d) (w 0x7fc67987f11a02 0x38451f881f19f2 0x33f4406879d018e 0xaac02f8cfe818f))) (q (q (w 0x2b4410b84d70b8a 0x6bc2ef8113102e 0x20343ce81b3035a 0x38418d881119fa) (w 0x182c2d04a3f818e 0x13044fa8653103a 0xa7415587d50c5a 0x1a440d981ad15a2)) (q (w 0x207431689f499e7 0x207c3488cf30bc2 0x20343ce8a3f19ff 0x31c18d881119fa) (w 0x20742038a64947f 0x1e741008cf30bc2 0xc6c4088cfd101a 0x1f12532c819018e)))) (q (q (q (w 0x11f431383fd0efa 0x6bc35685c50b86 0x177c12081b30016 0x299440f8cfd101a) (w 0x33ce28686d48483 0x1f542608657086a 0xaac02f83f70c3a 0x85c2e285c3053a)) (q (w 0x6cc0d681af15a2 0x28fc67182411022 0xc6c40c8a65103e 0x1e7467e880d018e) (w 0x198434b88228483 0xf9c28d86cd14cb 0x10d43058b59103a 0x130432b86530862))) (q (q (w 0x17c1fb861d0faa 0x17142e1829d0556 0x6c40d78ad1042e 0x340627481b3035a) (w 0x33f4406879d19c6 0x204418f8241147e 0x204467f80c70636 0x20343ce80c70636)) (q (w 0x2dfc53240c799fa 0x20742c781b30362 0x9062ef881f0bc2 0x6c451fc62914c9) (w 0x1a543304a658366 0x208a671c1b30362 0x13b434b853b13f2 0x173c1fb8ce30cc2))))) (q (q (q (q (w 0x1a440d981b114ca 0x20642ef881f0b1e 0x20342f0881d0482 0x33d2120c79d19fa) (w 0x4d40ce87d50556 0x17c5688317020a 0x9040d681af042e 0x338e18f8cfd101a)) (q (w 0x338c33182d71191 0x10d428c86d499eb 0xaac3ea84c10cae 0xfdc30e8cf51022) (w 0x1a4440f85c50b86 0x1e740d98ce30d1a 0x85c02f8ad1053a 0x203412081ad035e))) (q (q (w 0x28fc3294ce399fa 0x2044680881f0982 0xa743ce81b30362 0x1fc403587d515a2) (w 0x6b40d7821719c6 0x28fe67e880d0482 0x33d65468ceb1045 0x281c4114a3f947e)) (q (w 0x198427686970a76 0x95453285cf07ee 0x1a4458186150b1e 0x33d44088d01103e) (w 0x20840d88a3f0c16 0x338c063879d0366 0x28fe67e880d0482 0x2bfa532c58f16fd)))) (q (q (q (w 0x2dc267ac25506fa 0x220421a857f0aa2 0x14cc40d850d034a 0x2c0c3098ae9102e) (w 0x1e74410860b0982 0x1fc403587d500be 0x6b40d7821719c6 0x206467e880d0482)) (q (w 0x2dfc6794cff947e 0x207a5d4c58f1752 0x194c30e8ba90b86 0x6cc0d784c10cb2) (w 0x76467a4ba9853a 0x1a145d4835f15ca 0x904063879d1042 0x143421b40c78d26))) (q (q (w 0x168c40d83d7097e 0x33fc063881d0096 0x1ac3ea8a3f1032 0x85c02f8ce30fe2) (w 0x6cc0d681af15a2 0x90467e880d0f3a 0x13142848c74818f 0x1e762c78b7c8483)) (q (w 0x141240dcad11019 0x1ad251fc6cb0cee 0x1aaa5bec6970a86 0x177c2e14ba98c22) (w 0x33ce28684fe99c7 0x5a67ac50d09f9 0x7dc5d54cfd892a 0x168430683dc83ef)))))) (q (q (q (q (q (w 0x6cc0d680050b46 0x25de1c38976800b 0x33725d5c0770269 0x4842794cdd818e) (w 0x1a0c1f384e499ff 0xbac1a68af89a03 0x203c0d681b1058a 0x204434b8823018e)) (q (w 0x1b3c3c94d0399ba 0xf9c2c785a90c2a 0x207434486290d06 0x20442ef85e1103e) (w 0x2084681880d19ba 0x176434b88230d2a 0x1f540d18ac68f27 0x2b4410b829d00d6))) (q (q (w 0x6bc1c38321101a 0xc8c3f84ac7835a 0x6c4175834d158e 0x208c063880f035a) (w 0x337440887930d2e 0x206a563c81719da 0xe1c1dd829d027e 0x1a5c41187f1033e)) (q (w 0xbbc0708cdd1022 0x6c40d682eb069a 0x33b43c980c7101e 0x1b3c362481b902e) (w 0xe1c34684ef0a76 0x203448d83ba95a3 0x24e45a482dd031a 0x206c1c38ad10246)))) (q (q (q (w 0x6c417782eb069a 0x31c40781ad1042 0x1e4c34b88230d2a 0x205c6768cdd1022) (w 0xb741884793958e 0x208c36783be9037 0x67c6768697070a 0xbac408834d0646)) (q (w 0x203c0d681b119ba 0x27a43f84ac7818e 0x31c4078793158e 0x31c4f4880e8f27) (w 0x68428c8924958f 0x285628c8a14924b 0xbba568c08d0269 0x31c40781ad0362))) (q (q (w 0x287e0708a1e99db 0x340e1e0834d05d5 0x4da159c2b3144d 0xe540ba4d05811a) (w 0x342628985869a0f 0xc844064d0b897a 0x343e23a89a29a1b 0x294a4fac69113e9)) (q (w 0x5fc1d74d1185ba 0x34562ed8a889a27 0x345e1f580830865 0x13f44a784cb19f9) (w 0x33143d38a5b11fa 0x163c20385cf1a2e 0x1e4c40c88210d1e 0x205a3d3c5e1103a))))) (q (q (q (q (w 0x144447e494f93d2 0xb1419083c493d3 0x1a8457d8d0299fb 0x203c0d688210362) (w 0x33744088387018e 0x3432681cceb1046 0x207c2e189b30bbe 0x340c361861d0c52)) (q (w 0x6cc41081af070e 0x208c3458cdd1022 0x6343c9881919d6 0x1fc20d9ccdd1022) (w 0x20642888509129e 0x2086063880f0f26 0x64c09e882b19bd 0xc843c988191042))) (q (q (w 0xff43bc876c9047 0x28e4544800508fa 0x1e4c00581af0bb6 0x14508881e800b) (w 0x13144108c75103a 0x3b43c98819102e 0x208c3f88ced01c2 0x2042002c0c7101e)) (q (w 0x2bda002c00519ba 0x1e9c40f400b897e 0x203441085d90bbe 0x6743ea47a7800a) (w 0xee409b88110556 0x17c0d782151042 0x6cc17780e11692 0x203c0d88005101a)))) (q (q (q (w 0x2c0a0d7c1ad018e 0x205c2628c750d52 0x3840d787f1158e 0x6b40d882eb05de) (w 0x203c41087931032 0x131464e40c7818e 0x1fc4563881719da 0x31c2f087a7103a)) (q (w 0x20644108005101a 0x4bc3fc40058f26 0x4be1e6878a818f 0x16320d6c3cd0f09) (w 0xf343c441af879a 0x6ce62280c68363 0x2ae21dcc509125d 0x1a1c49b458d8a2e))) (q (q (w 0x1e262888cc48f0b 0x21b23c5c51310f1 0x1b3455547938a32 0x1f563438b308f4f) (w 0x2e023f8c5db1471 0x1a2455947f98bb6 0x203e34289d2901b 0x3092408c6831859)) (q (w 0x146465748178d26 0x2076349892a9033 0x332a40fc1a515b9 0x17ec5e748218a12) (w 0x7de2f681f69047 0x2d62436c3251755 0x1a4c60748798bb6 0x204e22a8812925f)))))))) (q (q (q (q (q (q (q (w 0x2e9a49bc31b148d 0x1a1c5eb494f8d12 0x291e0cf8a4e93a7 0xbda527c5dd12c9) (w 0x1a3453b42f784b2 0x2a264ee8c3094ef 0x2a224a7c44f129d 0x17844554a898d0e)) (q (w 0x1d43eb48ab8bbe 0x176c3f44aab984e 0x14c42234ab38fce 0x6f42d145318a56) (w 0x2b1e2ed8ab98b16 0x85a56ecb550429 0x304a581c1ef00ca 0x1b3462b4b31800a))) (q (q (w 0x2e0608b84f09693 0x15f2566c8af1599 0x2fca5d3c4bd0a26 0x3445754bab8656) (w 0x2f3e002812d0256 0x161a5ebc11709dd 0x1b4c25e8513034e 0x1dc0fc8234981f)) (q (w 0x30962f0883a9827 0x13b408b83f91329 0x15324cac00509de 0x22e4616c7530f3e) (w 0x4545da4c319106 0x105e20b84e0976b 0x111a5dacbb509ca 0x311600286e70a5e)))) (q (q (q (w 0x1436b870101e1 0x32be1958ad0993b 0x339a662c2590391 0x305e0868687182e) (w 0x6a515c6051455 0x1fb400b80150032 0x337625b85829997 0x337e1c28321061d)) (q (w 0x1576252855d0b05 0x532675c0ed1081 0x5ec5f1414d85ae 0xa541398cb497c7) (w 0x5c4491815b02ba 0x1a3c2038a2c84e7 0x1c361f4870c852b 0x248e00980751795))) (q (q (w 0x28b634d85470d69 0xffa5e5c19902dd 0x2dbc51e4cb58f02 0x183c2bf853b0d6a) (w 0x1434b86ab0a5e 0x151c2a488d699db 0xb3c4634d03800a 0x173c14c8978918f)) (q (w 0x19ec27249798d12 0x117c2bb4d0d8cce 0x271600289c49a2f 0x21d251ec0051479) (w 0x144cb4875800a 0x2a9e0028aa6932f 0x4236bc0050dad 0x1436d4011800a))))) (q (q (q (q (w 0x1b9e00286e68db7 0x1b8a36ec0050db9 0x1439f46e3800a 0x1d0600287408e7f) (w 0x1b8239dc0050e75 0x1439b46e1800a 0x92600282488e6f 0x2e8a565c0051595)) (q (w 0x1446b4ba3800a 0x2ce60028b3891af 0x2c8259ec0051679 0x145944b21800a) (w 0x110e00284429653 0x21c2575c00515d5 0x1465c4871800a 0x2fbe0028bee9973))) (q (q (w 0x1e72002c00518e1 0x1b8c39f479d8bce 0x2c9415488d698e3 0x7ec2f485d08553) (w 0x6f441745e98b1e 0x18e43294d19912e 0x9c413286529a37 0x1bae36b86ea9a3b)) (q (w 0x347e39d872f03e1 0x6400a80170ff5 0x1b9c2234d21914e 0xdc45f782ea9a47) (w 0x349632d865f06ae 0x1334693c69309fd 0x5840b281629a53 0x9dc13a816282c3)))) (q (q (q (w 0x34ae18f8a7882cb 0x19c4696c3230625 0x1e5c29c4d2f8cfe 0x76c2d647978ea2) (w 0x244636d89109a63 0x272a106c2490419 0x14444bf4d33863a 0x34de0688c9c9a6b)) (q (w 0x34e62a0853d0f0d 0x26b269dc27f0c49 0x26b618789c903ea 0x338269ec3910d95) (w 0x145c26f4ce18d22 0x35061f4810b1a7f 0x20e2677c31d19dd 0x20226a1c5e1058a))) (q (q (w 0x351607080ed0272 0x180c30284bd0c9d 0x17a634885e89a8f 0x180c34185e71925) (w 0x150c4604c938c0e 0x352e16487ec9a93 0x353608880ff0ed5 0x22ba6a7c1070271)) (q (w 0x1b843b64d519926 0x35562f285d09aa7 0x333a6abc5eb0b65 0x2022667c6070c0a) (w 0x1df41ff4d59820a 0x19cc55d4d5b8f0e 0x3dc09c4d5d8cc6 0x352e0358d4a9abf)))))) (q (q (q (q (q (w 0x180c1f386830b51 0x14cc4484d618c0e 0x351c6b08d211ac7 0x17c4227845908aa) (w 0x16a41f38d629acb 0x3594369864b1a42 0x116422a86070c06 0x17c42d44d65889e)) (q (w 0x35a62998d209acf 0x115422785f11a8e 0x7a41884d6b88b2 0x35ac3698d689adb) (w 0x113c6b286831122 0x3596457845908aa 0x161263fc60518fd 0x38c5754d698a26))) (q (q (w 0x35be6a588389ad7 0x78a6b8c36705f9 0xd9c6ae4d739aba 0x35d40f18d709aeb) (w 0x93c16b8aff0cc6 0x35c66b28591070a 0xa746bacc2b0429 0x35940de85dd070a)) (q (w 0x35c66b8884f1072 0x86c1918d6f18f1 0x1154227829d037a 0x35c441c85dd08b2) (w 0xc6c4274d659aca 0x1a026b2cd711aca 0x181c30484c50d26 0x35926b7c68705ae)))) (q (q (q (w 0x27345774d65858a 0x86410d81e9037a 0x35c634486c2939b 0x35de2e783f71345) (w 0xe146b888bb0d22 0x181c635889d0c12 0x34846b288b50c0a 0x113c22a84591a8e)) (q (w 0x35942f588b49af3 0x32d26bccd791af7 0x1a4418c4d7d8dce 0x360634885d09aff) (w 0x360e6b286911169 0x19ac4ef81b50b55 0x2bfc189884f059a 0x181c3018c931122))) (q (q (w 0x350c6a589cc9927 0x20e46c18c93159a 0xe146bc83b7053a 0x31e46b288b51af6) (w 0x2736227845508b2 0x2ac630286071561 0x35ec4e68c938d22 0x16a24e6cd65116a)) (q (w 0x180c12785ab1882 0x181c6c04d4b8c0e 0x35e66b288b50c0a 0x34b6331866b1a59) (w 0x6d40de88af0b56 0xa746bc81e9042a 0xb1441c83850c06 0x352a6bcc607139a))))) (q (q (q (q (w 0x35e46a188af1a5a 0x27341708385058a 0x40c09a49cd9af6 0x25064a0876a9a5b) (w 0xe146a1c69115fd 0x27344278d65116a 0x3e4084876a939b 0x35e6276889c9acb)) (q (w 0x35ee276853b0afd 0xb2c26183f7034a 0x3606128824f139a 0x36046c1c4071139) (w 0x361634885ce9b03 0x84a6c3c6050c0e 0x3ac03484d70056 0x15242a384470dce))) (q (q (w 0x14dc27681170232 0x144c404889109e2 0xfdc43e85f90a32 0x1a442e881e91b06) (w 0x1b3445d8d871b02 0x180c30284c30c9e 0xb2c41c829d0c0e 0x36064e68251049e)) (q (w 0x360e1fb89a31139 0x360445388bb080e 0x182429d89f89b13 0x31ac6bc49f98c0a) (w 0x36244fc86050c0e 0x360c45d4d7987ee 0x229c6bc86890d1e 0x62c0ba4d799b02)))) (q (q (q (w 0x40c07b83d09b03 0x361a6c1c19d026e 0xc7c60b4d799af2 0x24442784c1785ae) (w 0x35e62f58d789b0f 0x944457890b0b55 0x3626303860304a6 0x13fa6c5c357109d)) (q (w 0x17ac6494d8d92da 0x146446a4c939af2 0x23026c7c08d1af3 0xb1c3f64d918a76) (w 0x20245d58d8a9b27 0xd34339866302f6 0x2734431829d075a 0x218c14e8d93074e))) (q (q (w 0xc941874bab939a 0x365e0bd8d929b2b 0x27344318d951012 0x218c14e83af06de) (w 0xc741874d99939a 0xdbc6cc8357109e 0x2eae4e688631756 0x365e4e68d9710c5)) (q (w 0xeba48bc08d122d 0x146409b4d979b2e 0x366e288813a9b33 0x365a6cec36f0631) (w 0xa746ca880906ae 0x36561b789cd10c6 0xa746ca8357074d 0xc426cac9cd10c6))))))) (q (q (q (q (q (q (w 0x1a146c44d9785ae 0xcac48b4d89915e 0xc7416b8314922f 0x2eae6ca884f1756) (w 0x365612f82630b41 0x367e2ed8d61115d 0xd60af803502b9 0x35ea6d0c0890869)) (q (w 0xb2c40481910986 0x35ee128824f139a 0x2ef45178bc1079d 0x156c6944bbd885a) (w 0xd343348b1a9b47 0x6642ad8ced09fe 0x167c55c860d109e 0xfa445788910b16))) (q (q (w 0x106c3ac8881007a 0x93c16584c307ae 0x1a4c28685df04a2 0x218c64988b51072) (w 0x10243b5887d139a 0x10246d1876b1352 0xb2c261850d177a 0x2eac4538251049e)) (q (w 0xdcc59c403d939a 0x198407286a9074e 0x167c2d184d704c2 0x224456388090b16) (w 0xfac1f48519115e 0x104c218843507ae 0x17e422a801300fe 0x324c45a85df0d2e)))) (q (q (q (w 0x106e14e89cd10c6 0x50c5e580bb02b5 0x144c44884d701c2 0x213a4d4c1990af2) (w 0x135c2d580ed118a 0x180c227889107ea 0x325a5dec3d70c0e 0x22bc55c884f0286)) (q (w 0x20240da8bbd1ac2 0x10d402f80890436 0x177c14e83d71352 0x5ba4d4cc93116a) (w 0x10b405e85790286 0x104c3b589a90862 0x106c649819908aa 0xd441ac88d69353))) (q (q (w 0x15242a386211797 0x14dc46086b7074e 0x144c0ba889106de 0xa7443e85f90af2) (w 0x218c34b8c93116a 0x15246224579939a 0x35ec276811701d6 0x224429b84f109ae)) (q (w 0x325e1eb887d0bf2 0x2c6c676c15502d9 0x1ae4462811306de 0x15fc55c853b109e) (w 0x325c6b08bf1115e 0xfdc2bc895507ae 0x1d4052805d018a 0x66420d89a90086))))) (q (q (q (q (w 0x193c34b803d113a 0x113c30288a70986 0x94412782cb0c06 0x22d45d588390bbe) (w 0x17201ec9cd1926 0x15e603a841b814a 0x193a462c6210e75 0x93c16584c10daa)) (q (w 0x15c4302860304a2 0x273401e8bab0d5a 0x26a61b78d80807b 0x22ba55cc5111b41) (w 0x19ac4278d4b037a 0x20e41878319063e 0x130c366864e992f 0x1b26a5c6030c0a))) (q (q (w 0x162c45746eb8dd6 0x14b45928d6117ba 0x14cc2bb8d171122 0x22d443e85f902fe) (w 0x2f764e688631926 0xc7c1668cc3109d 0x202464b830f0632 0xe64365853b17ba)) (q (w 0x181430485df0d1a 0x20e464988b510c6 0x22ec6a588a70162 0x27345d582cb007a) (w 0xeb201ec251049e 0xe643614bab82fe 0x325e30286090d1a 0x325a6a5c0f70ed5)))) (q (q (q (w 0x1cea6bdc03d0c96 0xe6451b4d818e46 0xe6463f4da18d1a 0x198c33982fc98ff) (w 0x229c0bf88089b47 0xa741d6850d0a22 0x362a6d2c9cd10c6 0x36443498d8d063e)) (q (w 0x2924453817f1012 0xf4326864b1b4a 0xa741d383ad02f2 0x35ec45d89cd10c6) (w 0xbb40708d349493 0x213c19783571b1b 0x62c18c82cd05ae 0xb2c524836f14fe))) (q (q (w 0x27344318251049e 0xb5c6c54a498d26 0xe9c18a89cd10c6 0xa74524822d14fe) (w 0x1a4c4e68863007a 0xe9c1a68bf29493 0x2fce4e68863053a 0x272c55d85f103c5)) (q (w 0xe9c0bd834d1b26 0x198c5f98809075a 0x93c187831506de 0x2734431803d053a) (w 0x35a429b88909397 0x242429d8547147a 0x229c460835906a2 0xeb41d3817902fe)))))) (q (q (q (q (q (w 0xa7443e831906de 0x19343258c93116a 0x22744e5831f1012 0x2734431803d1492) (w 0x160a55dcd7b1176 0x66401e864d0c96 0x94412789cd0596 0x86c09283ae97e7)) (q (w 0x1b7439d81b91b2a 0x17c4457858b0f22 0x13b41b98117009e 0x14ec6c884ef16de) (w 0xa7443e85f917e6 0x202441c8c93116a 0xf42ec8a49113a 0x35ec45d89cd10c6))) (q (q (w 0xd344d7876a97e7 0xebc0a180a50176 0x15bc0bf817102ea 0xc2c5f9818b114e) (w 0xc7c16588091576 0x94412789cb045a 0xf414e845908aa 0x29246bd89cd10c6)) (q (w 0xb1c197830e8177 0xebc1b7817b0fda 0x213c14e8357074e 0x2ec40489cd10c6) (w 0x2f40838c64935f 0x116422a856f02ea 0x2f60bc8d7b1492 0xdbc05e85150b0d)))) (q (q (q (w 0xa741d78179074e 0x244205ec9cd10c6 0x14642c349cb81ce 0x292601e864d0c96) (w 0x22445248533114d 0xc3c11682cb017a 0xe9c1d7836f02f2 0x192c32689af06ae)) (q (w 0x213c14e8251049e 0x2734431803d0176 0x6f42f888ae8177 0xb5c427835705d6) (w 0x2734431803d1072 0xf42fb80bb059a 0x14c1128204807b 0x81402d88168177))) (q (q (w 0x89c10e85aa817b 0x1a0c01e86070c06 0x8b628480bc844b 0x5fc326c6a9075d) (w 0x205e4e68863053a 0x205c45381991a15 0x167c4278c171012 0x192c457858b158e)) (q (w 0x10bc21a83d707ce 0x93c16584c10176 0x944102805b0026 0x20e42ef89cd007a) (w 0xeb240bcc93116a 0x15bc404817f1352 0x205c2898517114e 0xa7422c84550d5a))))) (q (q (q (q (w 0x2734431824f0596 0xf4116820500ae 0x2f72116cc9304a2 0x27e41cc86c30c96) (w 0x116634686050c12 0x2f0240bc6cd18fd 0x1b0c404864b0a2e 0x205c453839908b2)) (q (w 0x182411688bb0d1a 0x22d441c85df0c0a 0x93c4e682cb0162 0x324c01e820500b6) (w 0xfdc520422d84a2 0x2ec0f485131a2a 0x324c45a803d04a2 0x11661168225115e))) (q (q (w 0xa1c31387410f95 0xebc1d683331b2a 0xa742fc87ed0302 0x345451c847d0b16) (w 0x27344318459114e 0x89445782271b3e 0x7a464988b5045a 0x1a1c6994459807a)) (q (w 0xebc1a68357109e 0xa7428b880902fe 0x8b44e68863043a 0xb1c22c464b807a) (w 0xd441d54459845a 0x147c23286b3147a 0x168c2cf857704c2 0x10cc21a83d7093a)))) (q (q (q (w 0xa7443e864b0302 0xfdc2c582510176 0x28e416387ed1a2a 0x89c6cf89cd10c6) (w 0x894457803d03d2 0x8b464988b508b2 0x229c2898a4088b3 0x22bc68a83f708b2)) (q (w 0x2ec0f4822d044a 0x324c45a8251007a 0xb2c4918204844b 0x164468a83f71482) (w 0x22d44e6844f049e 0x324c01e80bb03d2 0x8b625e822504a2 0x135c427857b1a89))) (q (q (w 0x1dac1118d891a52 0xf5c02d82050826 0x22046a38955086a 0x12f411688af0be2) (w 0x94401e80bb08aa 0x2ee11288911926 0x8b6113821d0b59 0x14641f58bbd1011)) (w 0x20e4457821d045a 0x180c2ec85df0bb6 0x89401e8c93116a 0x22d8176)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(5,1013406683920212101),(7,1777731),(8,1805979735667294212),(10,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(22,972880884343709829),(25,1044953874766020741),(26,103364831690885),(30,15772033190),(37,8412530502476195242009),(93,129207717527729),(94,69521204589672049623236775),(99,548888),(106,155037179535383),(142,140203236450473),(151,222108194734179),(159,7859141730651176378516),(164,120408469831827),(166,1098981675319500948),(176,122608164176012),(178,130303739035796),(214,218259904036963),(215,213861857525859),(216,216060880781411),(217,5704802357),(226,10773132750418941878276),(227,10773348923201055662084),(228,10773348927599370608644),(248,1324083581899038726),(249,1324114368627269638),(251,1108012515215138985),(262,4649056922773817245740),(274,15772328113),(278,129207717208169),(288,125908511531156),(292,1806001728584532012),(309,1153052362061512877),(313,8634076113584612647060),(330,1040455223679320279),(332,131401304367238),(333,1071953480082833553),(340,17614096561584327188230061121174118446),(345,7674633757517434462344),(362,1842004136921817106),(379,57181383041069),(381,846777897163456660),(386,101167217877125),(387,127008761233577),(391,12752191654),(395,135252682408117),(412,17114218662),(416,864795044384964763),(419,9076897086833086128283),(431,1053948428361834670),(433,128655545508014),(434,140202632290485),(443,174830805057599),(444,549494684507324453),(447,128655814025388),(448,9408947493957793226929),(456,140203437580460),(476,15369691349),(483,80273342496835),(487,108311694327940),(488,109411205955716),(489,116008275722372),(490,124804368744580),(494,1459212463857246212),(495,1459221259950268420),(506,1026937276964839556),(510,1468220762757849094),(511,1468229558850871302),(521,1035945575865442438),(523,9002970490152968298644),(525,891803995416363143),(541,125906229469332),(543,810740302977540228),(545,25389877416324768745963524),(547,15053020595190753755202),(549,112709740839044),(552,113809252466820),(555,120406322233476),(557,12953395335),(564,1153052362061488304),(578,38387453479846891496267846),(582,999914030134444192),(616,981902380739747986),(623,118761551593620),(627,1130537661385842836),(638,122060287959238),(641,122060287959247),(664,15053020599039514230850),(671,119688342092277903713206338),(679,118210453553333),(686,1153061707440578720),(700,108862792409223),(710,125908376821907),(726,1062977070777794724),(729,1071984270166614182),(741,72241841054593734300459144),(746,1148545463832068262),(747,9076838540034976899143),(756,130857387729065),(776,1639370194458083372),(781,130307430383788),(786,1648378493358686254),(787,1648386740299874350),(796,1144045712428351662),(806,59927746183200),(855,134153372082197),(856,35738289086496),(864,1153061709118496990),(867,1153061708313116862),(868,125355601207437),(875,1751936540138848260),(876,122058542678163),(877,1769950938648330244),(878,1787965337157812228),(879,77380034159485224383545516),(880,1751958533056086060),(881,1823994134176776196),(882,3318039),(883,1842008532686258180),(884,945855437886095507),(885,19948161548430509430849540),(886,3252489),(887,3318025),(888,3350793),(891,3285261),(892,3318029),(893,3350797),(894,3318031),(895,3350799),(897,3252501),(899,3318037),(900,3350805),(902,7969952820925654245509),(904,833250047998459944),(905,1841985443277717510),(906,3186971),(907,3219739),(908,3350811),(910,3318049),(911,3350817),(913,3252517),(914,3285285),(916,3350821),(917,3186983),(919,3252519),(920,3285287),(922,3350823),(923,1769972931565568044),(924,1787960941393371154),(925,1783483730447679532),(926,1801471740275482642),(927,1819512527466643500),(928,1842030525603495980),(931,3285297),(932,17614096554156082120596519043035627536),(933,1751932144374407186),(934,71637415128356456358346950),(935,1819486138784964626),(936,14352044320389790793794),(937,14499618272979467206722),(938,14794766178158820032578),(939,14314961665113761153068),(940,108312969494662),(942,3350845),(943,3187007),(948,3350847),(949,129202415255684),(951,3219781),(952,3252549),(953,1026917481862799460),(954,3318085),(956,3187015),(958,3252551),(959,3318087),(961,14942340130748496445506),(962,118211795656857),(963,14610298737421724516418),(964,127008022667411),(965,125909182619784),(966,1108012514678292655),(968,3837377657284981891077),(969,127008693756039),(970,3318097),(971,32040076400019976550449218),(972,3318109),(974,1108016365720871127),(976,1053947328648847525),(978,3318111),(979,140202833805519),(981,3219821),(982,80273342496875),(983,756685010740740136),(984,1026900988382969956),(988,954843394345042004),(992,864771401797632064),(995,1143994578694602878),(998,963850593599782998),(999,1035908187637710950),(1000,684627416702812184),(1002,118211795779765),(1007,1053969319149895852),(1016,60480052568102),(1020,56631627014151),(1021,1008886589873487968),(1030,140203236540585),(1031,125906430894253),(1032,125909182619858),(1033,1148545463630962895),(1034,810728206269186100),(1035,17114685665),(1036,125909182128261),(1037,1107989974488645798),(1038,968375086901174407),(1039,1013422626436186257),(1040,125908511531215),(1041,1837528577726857282),(1045,972895729361166471),(1056,3984965149811403989012),(1066,3984965149812410720297),(1076,3837377668281373466665),(1078,761196308224704647),(1080,2150098844208105591415719610859524),(1082,2150098844208105591415721020260358),(1084,59380540940324),(1087,604183654732200676539210301577),(1090,1044962122311188646),(1109,126459138875433),(1118,56631359103055),(1119,846777897163497605),(1120,8523595838),(1121,779213455983067284),(1122,119688342114800850189107244),(1123,382838957635182617),(1124,1098984424098644121),(1125,1013432525396541492),(1126,1148541614534877394),(1127,846776246486589580),(1128,15101255887),(1129,1071986469257355440),(1130,1013428675763445896),(1131,262470492037476332793191841836),(1132,972883634733392008),(1133,495453140528439366),(1134,65288783350134616770478120),(1135,977380085454241844),(1136,1031425481885646996),(1137,12950091770787864870978),(1138,1148541614534697120),(1139,1013428673683030152),(1140,9445881512302634320044),(1141,119307280056404),(1142,119307280056406),(1143,17114267814),(1144,981901280825409620),(1145,17114267826),(1146,977386682524008512),(1147,101715093749800),(1148,101709120864280),(1149,864792295471300672),(1150,127008090284242),(1151,8523726942),(1152,135254628827351),(1153,1098997070630109389),(1154,977386682524106816),(1155,1144033612632408160),(1156,8523726910),(1157,6863004042621361627236),(1158,122060287959175),(1159,1026943867390058592),(1160,2435078316766309433348),(1161,104463940657294),(1162,9113790554088039424148),(1163,99517145022617),(1164,101165338624136),(1165,1053948428160475305),(1166,118761551667348),(1167,9445602263833815359648),(1168,869295893421129864),(1170,17181712537),(1171,9408668237784204836896),(1172,140203773083820),(1173,1107986675349659783),(1174,9002970478057333629075),(1175,972895730301075622),(1176,118210855846020),(1177,135252279705663),(1178,9445881489759491457177),(1179,1153050160420790432),(1180,140200484733106),(1181,104465954054279),(1182,1044962122311188649),(1183,140202833617038),(1184,9076856534643485229188),(1185,9445804950009323200717),(1186,140202162692249),(1187,118757524668552),(1188,84122639433780),(1189,887310292400414868),(1190,101715093651496),(1191,140203236368577),(1192,122602056712224),(1193,118761685926023),(1194,1044958823105200264),(1195,14094074003),(1196,1745043),(1197,1040440927678963844),(1198,1071984270166769830),(1199,104465954103465),(1200,981897982156210240),(1201,6641553030194527731764),(1202,468430992873914404),(1203,88520954478656),(1204,123709555400902),(1205,69825498669118),(1206,14161477798),(1207,855771900131041422),(1208,140200082030758),(1209,1040432680804884615),(1210,137453853434003),(1211,9445881489759491399840),(1212,5172588922933209385528233494184070),(1213,118209849475238),(1214,869295894495019144),(1215,972865490711117969),(1216,972878685320454289),(1217,972878685320454277),(1218,7822068051783042080809),(1219,9371954918370892693659),(1220,76775054650753708889211022),(1221,1044961022799683748),(1222,74357940935341591244529842),(1223,13540387581146570522690),(1224,274854729019115366590001463342),(1225,743151116342337574),(1226,17614360265099242864697709635766894596),(1227,2150190453584585897409895756611588),(1228,15905800252),(1229,1148555356550946997),(1230,1148553160413692070),(1231,554002134774620196),(1232,12684574828),(1233,69825498636358),(1234,9076897091229387759764),(1235,9224471042172615540923),(1237,3837377660034230853670),(1238,9408893424370630099113),(1240,90713266470932),(1241,1153050160420815008),(1242,77380034150470326601253037),(1243,77380034159485224383807692),(1244,140204578291884),(1245,35737685065760),(1246,10805075984),(1247,1153045214162165920),(1248,122058542899360),(1249,184665178586136593),(1250,314473646127153998484904353836),(1251,1071984268622536753),(1252,1148546560189415596),(1253,210469755910001258964296187908),(1254,15772164273),(1255,8634116660276118233255),(1256,105011884277870),(1257,8634035594383917990062),(1258,486445941139210300),(1259,864795044452089920),(1260,137453853434066),(1261,17114554578),(1262,9002839869819446468756),(1263,382835108740366361),(1264,13221142548),(1265,69825297104947),(1266,869298094524989600),(1267,9445881521099734106305),(1268,127008023134361),(1269,9408965512754617868478),(1270,1148553160883396798),(1271,1053966021554659518),(1272,1126004373065261210),(1273,8560320698775009263749),(1274,1071984270167023791),(1275,106115489759372),(1276,140204243247199),(1277,238708374114467845),(1278,103364831641747),(1279,7674638263316085088398),(1280,7674624745369370738828),(1281,1031443076219043973),(1282,9371909852130196578344),(1283,1148553160883421371),(1284,120409141018772),(1285,118759605084308),(1286,999887088206897294),(1287,1108009218291196117),(1288,15503909077),(1289,113260906021007),(1290,8301863588420205617300),(1291,292766963879641105),(1292,9408947490106549543078),(1293,1148546559988080785),(1294,1013428677844271264),(1295,118761550553109),(1296,1787985130246430726),(1297,9002984003701568995476),(1298,7859069664260307075112),(1299,7674638264415596716168),(1300,846771848440086673),(1301,1148549312122667180),(1302,69826371084375),(1303,118761685827731),(1304,3837107435808439205893),(1305,1148555359034204353),(1306,128655814009006),(1307,9445881521099733999806),(1308,495453140528439334),(1309,1107994922089595015),(1310,314470321470415540720478142508),(1311,77078097870495646521802942),(1312,1013428676703101064),(1313,1035943925121351814),(1314,7969822193993922060423),(1315,1148546562941001881),(1317,135252279705639),(1318,846777897163456665),(1319,463926291520102436),(1320,127005942497455),(1321,1126004373065261234),(1322,1148524020201046182),(1323,9076843046387409870919),(1324,103366643679380),(1325,9076843046387410083975),(1326,7969952822025031950489),(1327,968391031027835033),(1328,1468229559052197894),(1329,1148541614534877382),(1330,140203236565207),(1331,9445602261634590810272),(1332,1107986675349397639),(1333,127005942497415),(1334,9261364533069014925476),(1335,999903582626250897),(1336,936845490254913671),(1337,8449437547608159715461),(1338,9445881521099733713007),(1339,77380661348778229997387948),(1340,135252279730351),(1341,1153052360450637933),(1342,127006345199797),(1343,12349390911),(1344,122058140147872),(1345,1153027619828392096),(1346,1148546560189440172),(1347,846767450393575557),(1348,68009936495060140531450004),(1349,972878685924491417),(1350,17114341557),(1351,1071978770998018193),(1352,1153027620231151761),(1353,1040455223477338247),(1354,532369834048249402894339637383),(1355,77379886544978794631266476),(1356,1099005867797004493),(1357,9445881518900173586611),(1358,12953518246),(1359,9445881518899099844780),(1360,262473514794756239832709087236),(1361,17114267829),(1362,17114243225),(1363,17282012711237326575327518455906025508),(1364,73751264213560905203613829),(1365,6678478041343066439696),(1366,1040453574210543748),(1367,69823350923296),(1368,1108014716520554665),(1369,1035953268285317136),(1370,140203236565161),(1371,454896551270432809),(1372,8560257638483614703761),(1374,1747442840008957956),(1375,68915708522567426263744660),(1376,752158315597078564),(1377,752191854459879465),(1378,7121289990348714803263),(1379,463926291520200745),(1380,7822234720708013883476),(1381,3173137230899041058820),(1382,1026940575633997924),(1383,954847243642388564),(1384,828755250907390100),(1385,968371786755506323),(1386,968373436022988947),(1387,14429888659),(1388,382823562190438419),(1389,549499084701474866),(1390,31435871794148946349441060),(1391,698235057715145910666859528210),(1392,140203236507863),(1393,1144020419029745680),(1394,1098984424568430756),(1395,9408965512754617835710),(1396,14430150837),(1397,3099395315889445421062),(1398,105563921317904),(1399,1040435979876712614),(1400,9408947493956987895931),(1401,1144034165945630846),(1402,67405289081771745413832844),(1403,936845490254913669),(1404,140200686092464),(1405,128655813984433),(1406,6494033124651959386247),(1407,135252883783861),(1408,869298094323663008),(1409,3837386660635610390535),(1410,10805051408),(1411,135254830145749),(1412,17114521813),(1413,876604),(1414,1153027619828400288),(1415,59244043661675621210194053),(1416,97926090784100853938855945),(1417,118761685901510),(1418,69827176046639),(1419,106115490029744),(1420,81915763957768),(1421,1098981675319459988),(1422,1148555359436914878),(1423,58830852235332),(1424,32038895664264827462058000),(1425,3984965149810598518789),(1426,32039854998555396720312336),(1427,1098984424568430740),(1428,25389877416323669033009156),(1429,1071983716719779985),(1430,1098995421161226421),(1431,14899929301),(1432,30225949706249592599789572),(1433,140202632470741),(1434,58830852235300),(1435,72241878047170970334658756),(1436,32038858743756181790359570),(1437,69826370846779),(1438,14905446628855839596585),(1439,106115020226720),(1440,932341890627543180),(1441,3837377653436489728005),(1442,14647264287559885684754),(1443,67077122334770),(1444,1148541614937079953),(1445,1824002384541089808),(1446,1071986469190107312),(1447,127008492937429),(1448,135252682358823),(1449,468430992672219143),(1450,468430992873758767),(1451,382828510462550021),(1452,486445941273698340),(1453,3837386691975651647558),(1454,3837386691975785865248),(1455,1837514832556367876),(1456,3837377684772772552709),(1457,9445881511203122577584),(1458,486445941273698372),(1459,9445881489759759958192),(1460,57181383270436),(1461,118210252128422),(1462,8523702366),(1463,69825297129531),(1464,8634058129426028748932),(1465,869295895300309140),(1466,106115020128404),(1467,468429893161033796),(1468,1153061707843354814),(1469,9408911461862038323398),(1470,69826371133527),(1471,140203236540631),(1472,47833453633555),(1473,1148553159809441980),(1474,1044943978355630216),(1475,59930162118693),(1476,4501460452186071121957),(1477,117661972045910),(1478,572024229395554336),(1479,269902968788186869195566759980),(1480,1837529677708247086),(1481,12064648055249806393410),(1482,3837377684774584655877),(1483,571992890025566240),(1484,1108013067185963183),(1485,140200686092337),(1486,981902380337037398),(1487,14295769269),(1488,9408947493957323702462),(1489,21103644601263457654040081686669410348),(1490,9408947491757964665004),(1491,140752589668565),(1492,13429779179795774930988),(1493,436884902143983641),(1494,633902378211985201893505482950),(1495,31435797993673398038110247),(1496,1004420928631717972),(1497,7674633752568625479820),(1498,9002970490152968167558),(1499,8560262142083711697029),(1500,35737349496864),(1501,127008492945623),(1502,71032952146481099150753817),(1503,936836693155160113),(1505,73752444949314404689027219),(1506,1103479775576621203),(1507,1076417492459233318),(1508,15053020597939532824642),(1509,262470492037476332793661726766),(1510,633902378211985202993084104849),(1511,25390246427772384673071110),(1512,923341288442593425),(1513,9445881521099733713071),(1514,936844940499099788),(1515,51682885181459),(1516,31435871794158843363450912),(1517,4021840609817492029444),(1519,12013486178),(1520,9408902454111483855017),(1521,292766964148019217),(1522,9076653869361316356265),(1523,10773389459995748507652),(1524,1148553160413692102),(1525,67077457584181),(1526,1747456585514975276),(1527,36876148478237683088736293),(1528,959375034069352613),(1530,1153045214162182304),(1531,1035950524204638342),(1532,534845714237464599089913036840),(1533,7969822201690503454853),(1534,14965989446),(1535,756689958543065128),(1536,1148546563343655089),(1537,9445777926760882086064),(1538,70730204155725628784558120),(1539,104465954103431),(1540,131404995559591),(1541,846764701144678533),(1542,846771848440127621),(1543,15101239489),(1544,950343643813716100),(1545,8560118005452407775367),(1546,631423777164660390964994629766),(1548,7674638263316085088392),(1549,1098998719897436308),(1550,7859159753297432559764),(1551,9003056068993060610221),(1552,9003074085041173471396),(1553,828750302635237509),(1554,1144006672785416293),(1555,815243901531111464),(1556,8301994194459203772564),(1557,12752191527),(1558,311992929976338370547801489474),(1559,1099002018566676628),(1560,76771438557433324471173196),(1561,1153051262550024368),(1562,999903583230230663),(1563,1031425481885761669),(1564,1153045214564909216),(1565,1153061707440644256),(1566,14499618272979936985154),(1567,12818833518),(1568,887308094182588581),(1569,46733808017433),(1570,262468980880201814504038776836),(1571,5192876272810820787438569567510676),(1572,15101255873),(1573,8523628594),(1574,1153061707239112879),(1575,88859885128367218314510342),(1576,140752589668567),(1577,14497259653),(1578,1013411082570825881),(1579,1153045214564450449),(1580,73752924452054386326274181),(1581,9076870068535266394319),(1582,1148545463832297679),(1583,1013423728363954336),(1584,55529833930793),(1585,69825498636355),(1586,959354691829006472),(1587,127008962560169),(1588,70126146975196100158628006),(1589,1071984270166999255),(1590,5839020054),(1591,1153061707440578750),(1592,262463237744553761983627837444),(1593,959367886438342804),(1594,1031443076219551892),(1595,70126147096801536703266948),(1596,981897982155882520),(1597,972878685924434068),(1598,604183655912805809705442287764),(1600,972878685320454279),(1601,140754602811582),(1602,123709958062240),(1603,1062977070777933988),(1604,118757524668561),(1605,828755250437587089),(1606,292768063391268881),(1607,1153045214564843713),(1608,9445881507353825247377),(1609,15772475569),(1610,9445804950007913455761),(1611,17181958379),(1612,1044953874698895496),(1613,126459138875459),(1614,19949194593122984313012228),(1615,15101255815),(1616,1013428675763445908),(1617,1013431976446238880),(1618,140752589668512),(1619,184665178586120209),(1620,125908578640020),(1621,1098997070629601427),(1622,1153052362330136784),(1623,815244452025278612),(1624,1053966022494265479),(1625,1013428677374501024),(1626,1837524728295251974),(1627,1153061706366836926),(1628,20272877106370138091793196425368715270),(1629,1071984270166909094),(1630,123709958062288),(1631,1108007568822436055),(1632,123707407409300),(1633,35737685082148),(1634,10773348927599706152964),(1635,7600927857560291246223),(1636,923334691372802184),(1637,981897982155816976),(1638,828750302635262097),(1639,1108014716520554631),(1640,59380540940355),(1641,1044953874564677768),(1642,135252279607443),(1643,1648386740299874343),(1644,1013431976379072665),(1645,140204511707358),(1646,1153045214564819104),(1647,12953395366),(1648,127005942497449),(1649,495452590436589606),(1650,140200686059686),(1651,7859141737249454194841),(1652,9076667380160198467753),(1653,32644834507272614469509145),(1654,855787843787800717),(1655,959366238378991749),(1656,77078024065484060171321492),(1657,1108009218291196114),(1658,123709958054086),(1659,436900846270357521),(1660,12349464742),(1661,12349464745),(1662,1153027620096778400),(1663,3468379737510098706453),(1664,125908377288852),(1665,2576128491667288936085707345477676),(1666,972870438983245972),(1667,122057536045198),(1668,1153045213960863904),(1669,140752589594784),(1670,124808865546388),(1671,572010484829134927),(1672,137451705696443),(1673,436884902009765913),(1674,56631627399206),(1675,53332622811168),(1676,8412679160296561352741),(1677,628944875140655635248625090734),(1678,1071984268623061157),(1679,32038674249289998237229062),(1680,1008926177124515936),(1681,262470492037476332790507159556),(1682,38387305928400204187738158),(1683,122060287959250),(1684,122060287959187),(1685,135252078354585),(1686,828750302635163781),(1687,116011430297753),(1688,8707908163811694452869),(1689,1098981675319500964),(1690,968361891083747473),(1691,19949194593124084025966596),(1692,119687567288493311217205314),(1693,1648378493358686257),(1694,77078245480485830585467052),(1695,117111142949012),(1696,14295441541),(1697,127006546575541),(1700,69825498636350),(1701,1058430035071910020),(1702,129206911672454),(1703,972894629849727129),(1704,129208120156260),(1705,1463728156904374316),(1706,9076870067985376362662),(1707,130857387319462),(1708,129204764188696),(1709,262474119257666047147430658054),(1710,1112492474403037317),(1711,972878685320454291),(1712,129208187396309),(1713,15772319841),(1714,1058445428503257222),(1715,1099008066820260036),(1716,9445746397715535364256),(1717,25390246427783929545269254),(1718,1107989974287269927),(1719,129207046414517),(1720,9445881521099197178046),(1721,611611295115500423226699612325),(1722,7010591467518891991076),(1723,609138438975003871654756229207),(1724,123707407409288),(1726,30830486412040401280090116),(1727,127006345150630),(1728,1319612968828518444),(1729,7969889740290744451206),(1730,1071984270166999238),(1731,26296719418039274641080324),(1734,64985666451520366804639794),(1735,123707407540377),(1738,468429893160902701),(1739,1107989974287294630),(1740,1013397887357452424),(1741,968375085223280776),(1742,135251876954175),(1743,1058473470075936871),(1744,140754603163873),(1745,1112492474403037348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2734431829d1375 0x213c6d183168597 0xeb4165834d06de 0x874111829d075e) (w 0x2ec28c880902f6 0x218c01e82c70fda 0x2f5c37142cb939a 0x21f42fc873f1a06)) (q (w 0xd441b883a688b3 0x6e4310853708b2 0x89444888b51472 0x227410a80210086) (w 0x7a441c82190a1a 0x218c05d822d053a 0x9441658205139a 0x16b222ccc93007a))) (q (q (w 0x116445785f1177a 0x81400982250c06 0x8540da8c9304a2 0xa7401e81e91072) (w 0x202201ec22d0596 0xf605d803d0a32 0xf405dc8171175 0x8946b1403d914e)) (q (w 0x308c4a0403d807a 0x8b60bf8d58844b 0x28f2165c6970d55 0x3b46b544598a5a) (w 0x182434689e68af7 0x2272325c6cf0c0a 0x15dc29d854309fa 0x109c26087ed02fa)))) (q (q (q (w 0x195424e8651083e 0x107e01e86030c0a 0x218c32588bb114e 0x180c3028655097a) (w 0x1e1a213c809007a 0x205e43e85f90a5a 0x150c4488b2f1139 0x5f42bb85330a76)) (q (w 0x194c24e84c10fda 0x22ec3018605007a 0x218c36988a70c96 0x33c052876a9103) (w 0x26a616782ea9247 0x26be2a2861f0d69 0x277c17780e907b9 0x5f458a8b20939b))) (q (q (w 0x1b7403489fb0f22 0x1dc44e682cf05a2 0x192c45d887d0bf2 0x183c40b81bd10c6) (w 0x2b1c43c8b030c1a 0x22ec34b89af037a 0x368a40bc8630c96 0xdbc18d8aff1ae6)) (q (w 0xd9c02585431182 0x20e445a8817109e 0x17c42fb85eb115e 0x1b4c45388810bb2) (w 0x218c32588bb084e 0x110a213c809049e 0xb3c106464b8052 0x7a45a18b28902f))))) (q (q (q (q (w 0x141c2bf48818a66 0x1b843db49e78ab6 0x2aee2df82169493 0x86a597c6e31679) (w 0x1ac25a1c1b9054a 0x2ba4365884f06de 0x2ef630286090d16 0x162c3fc84eb189d)) (q (w 0x167c0718be69783 0x1841ee86e70b46 0x2f040958127003e 0x1ccc3b88bbd113a) (w 0x1e0c22387870e4e 0x3584457858b16ba 0x14d429d88911b3e 0x17e42bb852d0a66))) (q (q (w 0x2ac25eec17f10fa 0x1fb45ee88b50d12 0x12f426088a70daa 0x81c2fb8653093a) (w 0xe7401e86030c0a 0xd440f6837a9563 0x1ac1d78219075a 0x1b9a5eec5df0556)) (q (w 0x3443fc8aeb172a 0x177c43e812b025a 0x248c3734b958b16 0x17c03480650196) (w 0x22ba491c03d10fa 0x2bdc49185f1172a 0x1fb4260818b0ca6 0x1e0c223876717ba)))) (q (q (q (w 0x22445de889d0a82 0x14b429985350a76 0x180c2fc86050aee 0x1ab40bf803d10fa) (w 0x14cc5e78ac6972b 0x2ef60bf812b0ff2 0x213c16b88810671 0x4b43fc80d1177a)) (q (w 0x177c0bf887d0256 0x14b45924881915e 0x2d74440806b177b 0x17c4457858b08be) (w 0x177c5ca849d0ca6 0x21f430185f90c0a 0x15da22fc17f007a 0x17ac329849d13f2))) (q (q (w 0x1b5422f88b50d12 0x180c302857102fe 0x2ac441c839d007a 0x265c59e821888bf) (w 0x2d8443e85f90dc6 0x4b45a187f901a2 0xea2440c58b0256 0x213c197835714fe)) (q (w 0xe7412880bd1ade 0x2d8607682f0817b 0xc625eec357037a 0x9441b78c9f040a) (w 0x2bdc3b54bf38d26 0x14ec694890d034a 0x213c16b8bf31182 0x143405e889117ba)))))) (q (q (q (q (q (w 0x220403587ed007a 0x202445a8839155e 0x1c344ac876a817b 0x14bc4ca470d8a26) (w 0x2b625f9c87d0bf2 0x15243c1874f022e 0x2f743308bf30a8e 0x104c38688910a6e)) (q (w 0x22740cc80cb014a 0x19403587ed017a 0x2abc440805f00d2 0xf443e85f908aa) (w 0x22d42c586971072 0x2b5c42740bd9012 0x327c448876b17ba 0x5e401e8af713ce))) (q (q (w 0x862386c17b0fda 0x13bc27681250b7e 0x14ec46086b50746 0x1a5c44885130afe) (w 0x229c386889d02f2 0xdcc08b8b389103 0x279e2fc88c109de 0x2b6608b80e50251)) (q (w 0x305e0df83db0b45 0x308e0f783fb1a29 0x1b742a385490f0d 0x17e45a18ad913ce) (w 0x279e5ee853710fa 0x2fcc28f8549088d 0x305c61189e71246 0x227444085370cc2)))) (q (q (q (w 0x5ec3f68af70e1a 0x21f42fc80bd02f2 0x1a5c4538839007a 0x22bc40488b50b16) (w 0x22ec2ec85f10bd6 0x229c25e86cd0ca6 0x180c3028ab108be 0x2f62138809007a)) (q (w 0x229c5ca841f1175 0x19442f584bd116a 0x180c3028655093a 0x17dc41c441f807a) (w 0x181405e8651083e 0x2024213803d0c06 0x107e25e8654817b 0x2cea213c0270b45))) (q (q (w 0x143450e445f86e2 0x1e76347879c8e1b 0x61a404c0d3024d 0x2422440c4470e3e) (w 0x46437349238666 0xd4c35549e7822e 0xc7418b4a1d8d32 0x2e5664b88ba9563)) (q (w 0x15fa358c17f0d61 0xc845864bdd8a26 0x22ec34689f897e7 0x1a4c50749f98a86) (w 0xdcc1b8873e941f 0x32046b2813898ff 0x65405e831f0a32 0x1fe42784c93817a))))) (q (q (q (q (w 0x351628c8138992f 0x180c30286d3083d 0x146405e441f807a 0x356607b80bc9a8f) (w 0x8640dd81b7132d 0x358643e85f90436 0x58a6b2cd47114d 0x35fc45a4d6b8142)) (q (w 0xdc410c8d6103d2 0x1fb26b0c3a706de 0x17c6b082ab1912 0x33c16f8d59026e) (w 0x213c0ca83570ed6 0x358641c80bd1926 0x17e417881b710e9 0x1c46b54d6f90fa))) (q (q (w 0xdcc6b780e1026e 0x2f4227824f074e 0x1c409b444f8086 0xaac43a87ed01c2) (w 0x10c22782a5162a 0x1a5c43e85f91ac2 0x324c427819506ae 0x2f419288391a8e)) (q (w 0x2f40ca8d47005a 0x113c58a8d6e805b 0x4e46b080e10086 0x1a5c41c8d651306) (w 0xd5c05e802d032a 0x93c129836d109e 0x113e45388631926 0x1dc6a3cd590ed5)))) (q (q (q (w 0x359409e89830272 0x2f40ca802d089e 0x93c129836d10c6 0x111a016c8a71926) (w 0x29146a3424f88fa 0x2f418789830272 0x113e0888a0284a7 0xb6453841f0059)) (q (w 0x2ea20fc6cd0ca9 0x234a016c8a7005a 0x229c01e86030c0a 0x1fb2016c02d0bb2) (w 0x127426085770302 0x229e32a80bb805a 0x229a469c0bb0ca5 0xf430186050daa))) (q (q (w 0xb445d85430ae2 0x62405e48a7873a 0x291632d85c29407 0x180c30285f711a5) (w 0x1a4411248d3807a 0xc3c6638057040a 0x944191838502ea 0x89605e819308aa)) (q (w 0x14cc448851704a5 0xe1405e8323005a 0x229c43180bd0326 0x13bc014891084a7) (w 0x2b1c17582f105a2 0x22d44578c23037a 0x2ec32985eb0be2 0xf443e86030c0a))))))) (q (q (q (q (q (q (w 0xb44fc80bd023e 0x2a94427883906ae 0x234c4318253017a 0x1b3c431802d13f2) (w 0x94e12986ad172a 0x180c30280bb1699 0xa1c2e140bb807a 0x2b5c3b5487d8502)) (q (w 0x4d43f6805300fa 0x2f40bc8181045a 0xc541b783a9005a 0x2f416b831f062e) (w 0x8b6129889d0d26 0xbac10a82cd16a1 0x3840408d9a914f 0xb7c0fc82ed0ed6))) (q (q (w 0xc94189830f059a 0x27e6085813a91a7 0x180c30286d50ca1 0x17c40168571007a) (w 0x8b442781bd115e 0x2d2a5a6c8631072 0x2cf45c685771a2e 0x229c32e83a30556)) (q (w 0x22ec5b78b4d05d6 0x94c44e86930bf2 0x8b4427802d06de 0x1824573883910c6) (w 0x94c44e86930c0a 0x1a4c05e88d306de 0x8b44278253113a 0x2b9a2fcc86306de)))) (q (q (q (w 0x3632304c6050c12 0x1824453c8bb13c6 0x94c44e8693017a 0xea40c087ed02f2) (w 0x8b442785f9005a 0xe64453460990c6 0x5e40c087ed0c12 0x227405e802d0752)) (q (w 0x218c116884f04a6 0x1064280422d8bf2 0x22bc2d885ab0a22 0x180c17581b5037a) (w 0x94c44e80bd0c0e 0xc4c42782cd0cd6 0x1a4c69783230a9e 0x8b4129889d017a))) (q (q (w 0x1e146b144199072 0x10622a7c02d017a 0x153c44e45f986de 0x384490460984a6) (w 0xb344a0808105da 0x1a4c187831303f2 0xcb4129889d06de 0x213c11680bd0bf2)) (q (w 0x144463d45f98c12 0xe1c46088ba8c13 0x10662fc822d0832 0xc3c0fc81031281) (w 0xe1434980bd065a 0x250404089208bf3 0xcb4349830f03f2 0x22742fc8385017a))))) (q (q (q (q (w 0x8b6116841904a6 0x5e40c08d350fd9 0x213a20cc02d017a 0x153e129889d0a9e) (w 0x218c2a783570459 0x8bc16689b08a9f 0xf419281f9103a 0x255a117c0bd00ee)) (q (w 0x6344f245f9899a 0x2f401e8323114f 0x8b62a7822d069a 0x32222a7c19f1a9d) (w 0x24343b580af0206 0x2f422a82510a22 0x8b429d8253113a 0x280c0b881750286))) (q (q (w 0x946116853b06de 0x360c20c8c8d0fd9 0x13f43b580830206 0x2f42888d29121a) (w 0x8b429d8253113a 0x2f40818d4a8833 0x1dae0c08c8c88ab 0x218c41c82510831)) (q (w 0x94429d822484a3 0x4143044225845a 0x94c44e80bd0656 0x8bc22a422d844a) (w 0x2f4192860901c2 0x213c1128253113a 0x1a246674225845a 0x3112116c2250bb2)))) (q (q (q (w 0x14cc016422f88fa 0x22d42f08d5084a3 0x176412888911b3e 0x353426f4253844a) (w 0x22ec5bd822d082a 0x145c32980bb0a86 0xf430386030c0a 0x22446cf88b5017a)) (q (w 0xb411285d904a2 0x64c09f402d913a 0x22d401e89731a9a 0xcb411285d91b3e) (w 0x94c41c802d10c6 0x31ac05e82511122 0x9444488d9f116a 0x181430382250bb2))) (q (q (w 0x19408c8128805b 0x2ee0288218807b 0x13c405ec3ff0092 0x1d4c223877b13ce) (w 0x43c07e87b0827f 0x13b40278d36844b 0x86a116c0c709de 0xd2a128c01f037e)) (q (w 0x640a186a3071e 0x2a43d7836304aa 0xb416b80a5014e 0x10566ad84f084a7) (w 0x13bc20cc47b09e1 0xccc12f873e88ab 0x86410d86e30502 0x48c08c83ad075e)))))) (q (q (q (q (q (w 0xfec27846038242 0x13c2302c9e70dce 0xfec303c219008a 0xa44102460983de) (w 0xe643f6c17500ae 0xe9a41cc18f0672 0x213e3a78337066a 0x1e1c1ec88230b3d)) (q (w 0x13bc278847b0a46 0x180407280eb0c06 0x1b8c36e884f0cc2 0x182407280eb0c0a) (w 0x48432648638b16 0x19364318c6d19a2 0x19821ecc3d916ed 0x218e30082470e7a))) (q (q (w 0x265410484811471 0x135429785a30f0e 0x39407586dd0b16 0x394075801110c6) (w 0x2ebc68a42098b16 0xf6410483cb0792 0x2246170858b1846 0x1e1c1d4812108a9)) (q (w 0xd44330852f066e 0x1b8c36e873f0d32 0x198244ec0e501d6 0x82c51c48af8a42) (w 0x2d6a45ac5fd166a 0x111c45dc99507f2 0x1b8c42786610c02 0x183c43c48d38c0a)))) (q (q (q (w 0x24860f6820b11ae 0x28e410a81b91479 0x82c59a89209283 0x1a5c33082d31282) (w 0x22d43a9420b8b16 0x11ec105854d0f3e 0x45c56c84ef09e2 0x308c2c5852f11a6)) (q (w 0x11841e482e10417 0x20e2490c4d707b6 0x11f447f48398ac2 0x25ce2a484ed1283) (w 0x14bc09f8839116e 0x325a4d8c2d71166 0x5ec03749e587f6 0x111c09386f11407))) (q (q (w 0x234c2a4811715b2 0x20ec29789e5132a 0x11841e482e11072 0xb5c41b84d707b6) (w 0x1e1a469c8350b16 0x4436e88631176 0x1a9416986609177 0x83c23d8879154e)) (q (w 0x45c56c84ef09e2 0x162c611852f1176 0x135c1ed84610792 0xf244d84aa7853e) (w 0x248445184d708c2 0x2cba490c4d707b6 0x22dc08b811916de 0x22cc29d856109de))))) (q (q (q (q (w 0x53c07e80de9363 0x2643e78019099e 0x32c06680a50126 0x18fc2158421151e) (w 0x294209414f805a 0x108621880cb0926 0xe8c22385490d71 0x17c094812d13ce)) (q (w 0x14bc34b814f0842 0x32942bf8b49116e 0x12f40cc82d71362 0x2a9c3f488b31146) (w 0x13a4490829d0556 0x11841e483d705c2 0x146a0a7c4d707b6 0x10ae2198431097a))) (q (q (w 0x198414086a7074d 0x1b8c396884f03e6 0x86c08c85990db6 0xf2456c81290432) (w 0xa0410a463f87b6 0x19842ff85990e7e 0x213c19986a706b2 0x49437183ad075e)) (q (w 0x10ac1fb84f1022e 0x17ac31f805f00ca 0xf5c08f84e909a6 0x16d426b83db0792) (w 0x1aaa490c2e10c7f 0x7cc34c82170b3a 0x1b8c585872d0e7e 0x4b408c83a50db6)))) (q (q (q (w 0xf6c1e48ad90252 0x19824d8c29f054a 0x1aac1d48595066e 0x1b8c39f869906a2) (w 0xfdc2788117024a 0x194107842b166a 0x134c2f589b100be 0xf241eb811f09d2)) (q (w 0xa942da84d707b6 0x53e0a78921053e 0x16562bb8a6109d9 0x82c09f863f1165) (w 0x135c1ed84610792 0x4fe23d851f0a66 0x83c1ff8b351725 0x11841e4813f154e))) (q (q (w 0x19423d851f09ae 0x53a09fc4f10252 0x16d4469414f8a66 0x82e0a78831029e) (w 0x20ea31fc5611691 0x111c3eb863f12e6 0x4a409689e702f6 0x1b3441d48d3906e)) (q (w 0x14ec2238ca50a92 0xfdc27884ed13ce 0x63c469805f0856 0x13a426985eb0a5e) (w 0x11841e483d7023e 0x20d4418883709ae 0x135c1ed820b0857 0x5ec3a4420b829e)))))))) (q (q (q (q (q (q (q (w 0x45c278812707f2 0x14bc17b89e51176 0xb84215858b16aa 0x135c1ed84610792) (w 0x82e105814f106e 0x111c69c88bd0b29 0x4644f386dd0f02 0x5fc2958127022e)) (q (w 0xf6c0a788370416 0x53e26b83c908c2 0x53c44882e10c9a 0x13c403280ba8417) (w 0x2f205dc9e70dce 0x13bc05ec4f108f6 0x7cc12286028857 0x46410c86db0e5a))) (q (q (w 0x2ec3c0842b0246 0x15fa215c0e501d6 0x19360c78595801e 0x21bc27684bd0a76) (w 0x1b1a215c42b0796 0x15843a4c3990d9a 0x34ec59d48918c52 0x218a469cc7f0a92)) (q (w 0x196c35b49218bfe 0x1f2c2238d3b07b2 0x197c1ec87528f97 0x1a74312833b0f86) (w 0x1c643a081411676 0xd4435541418f96 0x1cec10b865b0b2e 0x1cb449081f3113a)))) (q (q (q (w 0x46436e86db0022 0xa9407280eb0246 0x14bc3c34597853e 0x2c2c0a08c2c8e33) (w 0x4ac1d183a50a5e 0x13c423d8d7d00ca 0xb8429b859709de 0xa7c15280e501d6)) (q (w 0x14ec2ca41418856 0x1f7427684bd034a 0xaac0a083cb10de 0x248430141418856) (w 0x3ac08c85970022 0x502215c53701ca 0x1e1a0a0c14f0416 0x13b468b84750a56))) (q (q (w 0x1504298420b8aee 0x44490820b8416 0x5fc08c89e70dba 0x50629981408a57) (w 0x2dbc34d874f0cc1 0x1cb441c8bc11076 0x46436d86e31176 0x162c1ec85b51052)) (q (w 0xfe41fd8c448b2b 0x162c1ec859509e2 0x58a2cac8371052 0x5c40a187af0126) (w 0x20ec05a85610fae 0x24463f8203050a 0xccc1ac83190e7e 0xeb41d7836f069a))))) (q (q (q (q (w 0x2d60c78691106e 0x17ac31486cd1799 0x2ffa2cbc02d097a 0x5c410184bf15ee) (w 0x158434dc3990672 0x23fc05b883b0fae 0x32d423a847d08fe 0x1f2e0c7883509da)) (q (w 0x227641b88291791 0x2dc41d869b0fad 0x227423b84830a92 0xbdc04887cb0a76) (w 0x63c29b80b5053a 0x279c36e86e30dea 0x38409081230232 0xb5c2ca88351052))) (q (q (w 0xb840a780eb01ca 0x183c355469b8282 0x24241d08c7f0deb 0x19842c485cf0c3a) (w 0x151c34b8783109e 0x20a42cb85eb1076 0x1f5c3488831106e 0x2a426780188f97)) (q (w 0x50c40f816f01be 0x1f2c14e8af70f5e 0x5e40bd87d7097e 0x35f402180490256) (w 0x14ec1fb847b0a6e 0x20d434d84ef09e2 0x38417088310b2a 0x53c41480e501d6)))) (q (q (q (w 0x1656016814105ae 0x150434dc6e70a61 0x4ac27784f10092 0x20dc2ca817f0a56) (w 0x3ac07281411052 0x35f20a0c2e1029e 0x53e07280eb08f6 0x22ea295c6b910c9)) (q (w 0x305c1ec85958a5e 0x46408b82e10b16 0x350c45b47cb89de 0x227619b874e903f) (w 0x80c1008597015d 0x15841cc833902ea 0x216c0c788ff10ca 0x217c16b85330d22))) (q (q (w 0x165e546881e815f 0x51c25f8cb10531 0x24fc0b885830d8e 0xb40cd85610da2) (w 0x165e1c28596903f 0x11cc23e88ff015e 0x50426b83db1afa 0x13bc08c811709da)) (q (w 0x9ec0f940af8f96 0x258249fc2170436 0x19a40b189db0132 0xce410083631636) (w 0x1f6c43282d715da 0x23fc2cb802d10be 0x11d423e847f016e 0x14dc6be809108e6)))))) (q (q (q (q (q (w 0x1bcc49f81b50372 0x48c36d86d70e5a 0x2bc07080eb0242 0x13b408b81190f96) (w 0x160a057c14109de 0x220223fc4bf0da6 0x1ac23d8575116a 0x45c56c84f1024e)) (q (w 0x504170851f1176 0xf6460b8c23015e 0x1b441df47cb8b16 0x1f2c07285949103) (w 0x162c6118c1707b2 0x279c29847cb85c2 0x22d62ba8541024e 0x279c37380650251))) (q (q (w 0x13c400483fe9177 0x1d4c4f388bb0ef6 0x1fc587477b888e 0x1f0412a8093021e) (w 0xa445098143028a 0x5d40b8831900ae 0x15244328399031e 0xb5c348885b08e6)) (q (w 0x218442f88b50ef6 0x11841eb851f0a76 0x165a4d8c02d09ae 0x30fc45c45978a92) (w 0x1eb41018a5515de 0xd9c17d810f01fa 0x22cc0da82d70636 0x1dea530c5fd166a)))) (q (q (q (w 0xf6c4d88a610b2e 0x165e26b851f08c2 0x13c43bdc051042d 0x24fa4d8c11900ca) (w 0x1b6c278872d0246 0x39407589b1029e 0x2cec44e8b88829f 0x1a5c58a873f0c4a)) (q (w 0x1f0c2a68a618372 0x1d4c3c180bb0f46 0x218407584470eaa 0x3940a7851f0a6e) (w 0x1f02547c2e10b2e 0x50c10c84bf177e 0x5c40f482031426 0x63c1cc831902ea))) (q (q (w 0x152427888650246 0x216c547847308f6 0x1a4416b85970a76 0x1f2c0a0853310be) (w 0x1f0c5304a8f815e 0x111c3a987830176 0x135458f85470a92 0x14dc0a780e501d6)) (q (w 0x6d45ba8a8e94c3 0x1f2c2cb80e1029e 0x2dca057c141015e 0x135c2d180e1036a) (w 0xf241e688530636 0x1652057c141015e 0x20a417084d707b6 0x20d42c58119022e))))) (q (q (q (q (w 0x53e1c28aff0d22 0x53a2cac367164d 0x20d42c583d90d5e 0xe1457f86630d22) (w 0x2bc0a0882709de 0x309c1c28c34829f 0x16441b381a7157e 0x14ec0a088270636)) (q (w 0x135c1ed88b51062 0x2bc414814f106e 0x5643698c4687b3 0xd9c17d86c9034e) (w 0x28122cbc02d0b22 0x3842cb883106ca 0xc6c0a7853b07b2 0x2bc0a0882709d2))) (q (q (w 0x50608b8b30815f 0x13b40a7c3cb0232 0x7a42e9436588c2 0x8c01582170bce) (w 0x217c348858f06ca 0xf6642e84ed07ee 0x16fc19c88ff10c9 0x8c015821703d2)) (q (w 0x45c16b83d91662 0x13b41e584ef0232 0x2ea21ecc4d708c2 0x1abe3db85978d32) (w 0x1f2e297875111ae 0x1f2a547c2d70671 0xe940f682a51616 0xac5ab82170436)))) (q (q (q (w 0xf2c1fc8b310046 0x1a643554aa788c2 0x2b9e308873715b3 0x1cc415287ab1242) (w 0x86c1d2827b0e5a 0xac5ab8217127e 0xf6455383650046 0x13b417084d708c2)) (q (w 0xf662778119022e 0xfe4553c5371889 0x2c3e27683cb15db 0x72410c823b03e5) (w 0x2c3a597c93f198a 0x1c9c59780111242 0xf2c36d872d0dc6 0x180a587c2e109da))) (q (q (w 0x4643718b6f167a 0x48c5874b4b822e 0x45c05783d901d6 0x2a721ecc4ef0232) (w 0x1cd449f4b0f8636 0x2d362df847d088e 0x2c3e10b81e9161d 0x135c1b280230056)) (q (w 0xc6c17d4b5189de 0xa7458b4b5b836a 0x2c5e1b38b5b0436 0xf645a880e10246) (w 0x2cc21ecc0af09de 0x19825a8c1170792 0xccc19a8b3b0b76 0xa9c3e58d030b77))))))) (q (q (q (q (q (q (w 0x1a5c223871f030e 0xb5c41c88650a92 0x9ec2ba886110b6 0x35419d4b3b8b6a) (w 0x18443db87150dc2 0x170432f865b0d56 0xe8c58587cb0902 0x13ac59d83a5054a)) (q (w 0x86c10b83c904f6 0x2d445ab80230056 0x135c28f803d08c2 0x219206ac3d9015e) (w 0xa94573433b951e 0x1d4c2a4833b074a 0x1cb439887ab1242 0x45c1e480d5127e))) (q (q (w 0x85c13d81e916ae 0x2d44011802b0436 0xf6428f803d08c2 0x35626b82e1015e) (w 0x1a5c46b85bb0f95 0x24fc0c3854d054e 0x1d5439a871f0f46 0x85c13d8575088e)) (q (w 0x2c3c06a41878436 0x2bc5a880230056 0x35626b8461007a 0x1fac25f85f10861) (w 0x15d455088ad114a 0x11ec02f806900d6 0x13c4094812707ee 0xf5c1e4846101aa)))) (q (q (q (w 0xf6405784d70a3e 0x165e1a8859681ab 0xcec3018b3d054a 0x12042a485c703d2) (w 0x24843de86e71792 0x1b8c3938b2f0022 0x3ac07286db0e5a 0x13ac09182e10232)) (q (w 0x2bc06a83d90a6e 0x219416b88388b77 0x2c5c2dd471590b6 0x16ee06a812301c2) (w 0x2b9e0c7800f1909 0x16ec299853b10de 0x33144d845bb87b2 0x2c3e39480bb0dce))) (q (q (w 0x26c258bc537088d 0x248439280110392 0x10f45e449b1847e 0x2cbe3428b26887b) (w 0xb8458789b1162d 0x31b4278847b0a3e 0x2cba4d8c0eb01ca 0xe1c4404b3b86ce)) (q (w 0x22c41b3831b034e 0x331410c48819142 0x16ec4d84b5b842e 0x35605783d901aa) (w 0x3121ecc4611661 0x2aac052816f02a6 0x341a2ddc7d7184e 0x51404c825504a6))))) (q (q (q (q (w 0xc0c0ae816303b2 0x19842dc862484a7 0x30f422387c305aa 0x23fc460847d050e) (w 0xb845b786970a5e 0x135c23088371052 0x354277811709da 0xd8c62c87ae9363)) (q (w 0x80c1008143184e 0xce42b0883902e2 0x63c4d8883b0732 0xb5c05788330d0a) (w 0x26c601680d51062 0x26c2555c0231661 0x464555812d02fe 0x20a405784ef022e))) (q (q (w 0x26c606a84d708c2 0x118441480af1661 0x35408c811709ae 0xb5c342825296e7) (w 0xe545374253805a 0x12fc2dd825306c6 0x8c096817b0fae 0x2bc4198b73003a)) (q (w 0x63c4d8853b09ae 0x2a82129c02d01aa 0x13c4094847b0046 0x2dce011812c8b77) (w 0x22d626b88b50aea 0x16ec45a82531061 0x20a405789b10a3e 0x35426b8461106e)))) (q (q (q (w 0x9540a2816c84a7 0x203c613828900ae 0x2c9c1c28b01061e 0xb41b386850636) (w 0x13bc28f85ba916b 0x22d24d8c4d708c2 0x94c41388b5831a 0x94e06a80af1066)) (q (w 0x20dc414822f11fd 0xa7400587ae845f 0x2d40a189790017 0x80c0b8858f0bce) (w 0xe6419c85611072 0x1b8c419822f1076 0x20a436b86f305ae 0x13b41fb8831031e))) (q (q (w 0x284a117c0e10a6e 0x80c05a81430016 0xce441c817102ea 0x11cc2a4883b0732) (w 0x63c41b88291792 0x8bc29b853b1062 0x1bcc16b86e301c2 0x209c10588290dae)) (q (w 0x48c45a89e70dba 0x20dc41481190242 0x39407580af1066 0x234a005c0d504a6) (w 0x198439c884f047a 0x18140d6854d0d2e 0x111c3c387a30f86 0x20a43aa87530f06)))))) (q (q (q (q (q (w 0x209c278847b106e 0x2bc17085370a3e 0x13bc12980e501d6 0x1a6a05ac0d50016) (w 0x2d40bf812b0092 0x3ac41b8829104e 0x13c423d825301ca 0x165406a800b09de)) (q (w 0x20cc342825301c2 0x2142005c0af01aa 0x1aa417840af91e6 0x35667581bd016b) (w 0x82e36685611949 0x63c23e88ff10a2 0x3544268847088e 0x22ec26b84610a5e))) (q (q (w 0x13bc08b84ed0796 0x1a4434688b6845f 0x8bc1b24253862a 0x1aea117c4d709de) (w 0xdbc29543658b7e 0x277c18788ef0cba 0x18fc3ec452b907a 0x23041788851108e)) (q (w 0x14ac0bd83a3074a 0x85c10d817903d2 0x8bc011802b16ae 0x1b3451b422f89ae) (w 0x214433986790732 0x20f44238b4b015e 0x8bc07680eb109a 0x13b41e584ef065e)))) (q (q (q (w 0x2142117c11f0016 0x14ae23e881f11fe 0x21344238447070a 0x14bc23083cb01aa) (w 0x45c26b84611662 0xf2c27789e70232 0x207c428459589da 0x14bc29584468c7f)) (q (w 0x14dc295c84d0796 0x16540768847070a 0x13b41e584ef13ce 0x23fc2df893e8b2b) (w 0x207c29588510e6a 0x85c2768847070a 0x2db423e88d68d37 0x235a379c3cb11fe))) (q (q (w 0x1a3445c88b707f2 0x1bcc1c283190d22 0xbc416682cf06b6 0x9ec297869b13be) (w 0xac10b821b03d2 0x3ac03484d708c2 0x4641e5822f0b2a 0x8be00584ef09da)) (q (w 0xf44268b510b75 0xb4433045958792 0x2aac30085ff0d37 0x172a45ac1291362) (w 0x205410284bf00fe 0xa4c02b8a131812 0x19e416f86cb02ea 0x2bc346839911de))))) (q (q (q (q (w 0x111c239854910a2 0xa4e426853b13ce 0x20f4423818f027e 0xf241eb851f01aa) (w 0x8bc19784d708c2 0x50209fc11f0016 0x165445a83c9007a 0x11841e4851f007a)) (q (w 0x152431f414189ae 0x279c22383850b2b 0x11fc3ec45cb909a 0x69c2e5812900d6) (w 0x50409f80d5108e 0x135c28f83c908c2 0x356117853b0016 0x46421582090c05))) (q (q (w 0x4fe29b80e501da 0x15320a0c6e30e9d 0x1f0c1528b3d11a6 0x1e0c30280bb0f46) (w 0x147c22387550ea6 0x14dc09f84f108f6 0x3b4426883f01ca 0xe142a3863e8177)) (q (w 0x8262ca8446827f 0x20fc4f38385027e 0xda454f442b909a 0x29842a6447f9706) (w 0x111c3aa86050f46 0x10ac278847b027e 0x39405d883d0a6e 0x3b4423884d107e)))) (q (q (q (w 0x151c2a48b168177 0x15c1f583ce827f 0x23bc0ba829305be 0x10e423d84f1015e) (w 0x63c1cc851f0a9a 0x1ea442488470a76 0x2c3c09f8851065e 0x20fc42680e50176)) (q (w 0x3b4005811f045e 0x110421e429381aa 0x822215c84d107e 0x1532104c84d107e) (w 0x211c21582090872 0x4fc428838d0f52 0x213405d8b0f0526 0x35407680e5107e))) (q (q (w 0x1f2a05dc22f0016 0xa941d288510a92 0x47c197883d11de 0x16540c340d5909a) (w 0x211c06a839d070a 0x147c0008007109a 0xf6c230822f16ae 0x85c10d827b03d2)) (q (w 0x2c07584d70056 0x340a06ac0bb00d2 0x47c19788fb10c2 0x1cb42e0893e830f) (w 0x9ec46b87370902 0x22ca104c2170436 0x17f42e083851afe 0xe9412d81870412))))))))) (q (q (q (q (q (q (q (q (w 0xbc4166865f059e 0x7a413d80d513be 0xac27582170436 0x135c28f812908c2) (w 0x4075806916ae 0x2c11780bb000e 0x70417840078a66 0x148412740bb86aa)) (q (w 0x35663f86b90d76 0x23cc166835705d9 0x279c37180d4830f 0x118407683db0176) (w 0x53a06ac119022e 0xe844f1414f88c2 0x53c01589df05e2 0x20ec06a8aab025a))) (q (q (w 0x20a4413832f030e 0x3b426b8461106e 0x46408b84ed104a 0x1c08f800b09de) (w 0x14bc4a0844681ab 0x279c2768461106e 0x209407684d707b6 0x1c414800b09de)) (q (w 0x93e40f883a845f 0x20c406a8385045e 0xa1c379422f800e 0x93c149c8ff1182) (w 0xbc4167852f06b6 0x8bc0a7802b13be 0x13bc27680d5070a 0x209407684d708c2)))) (q (q (q (w 0x35600388310016 0x4a409380491405 0x53e37889e709e2 0x111c2a481871075) (w 0x20dc41483db029e 0x35428f84d708c2 0x3b408f8827065e 0x8be003800b104a)) (q (w 0x279c015835705e1 0x61c41d8549088e 0x209c197822f1362 0x135c23088371052) (w 0x209407680d50a3e 0x61e08f800b000e 0xffc168858b1895 0x13c409480490dce))) (q (q (w 0x111c3c389e70efa 0xf6c28f84610a92 0x3012117c0ed09ae 0x15742c184b11962) (w 0xe1c362869f034e 0x8bc41d86d10d1a 0x2c41288371052 0x35429d80071062)) (q (w 0xc62127c02d030e 0x50c34887af00ae 0xb3432f8c4f106a 0x279c00e802b13be) (w 0x10ae08c88290e6a 0x152441d86d11949 0x5c40ba842b088e 0x26c4275819b070a))))) (q (q (q (q (w 0x14ec28f8187049e 0x20dc414883101aa 0x209407684d708c2 0xdd2005c00b000e) (w 0x35614384470ed2 0x35fa005c5330015 0xd6437a41878406 0x260c64087ce849f)) (q (w 0xc4c34881950a32 0x29f2215c31f05ae 0x2d1c1ff4439863e 0x1e1c373877d01ae) (w 0x23fc34b847d088e 0x31c297843d809e 0x13bc27684610016 0x3292290c4d707b6))) (q (q (w 0x63c10545958d9a 0x2c400880b0417 0x12f421645cb8a42 0x28e231fc5eb0c07) (w 0xe9c1bd81ed050e 0x1c5434c86a7167a 0x1da437380d70cc2 0x162c1fc84470f06)) (q (w 0x22da379c04f0b6a 0x1bd61eb89070c7e 0x1bd438ac6cd1249 0x118400580c70de6) (w 0x13bc27683db07ee 0x1da636685808deb 0x14bc37a871510a1 0x10b4099887e8deb)))) (q (q (q (w 0x276c69084b30862 0x173c333867d0cf6 0x11cc34485eb0c52 0x4143798d5b1146) (w 0x172c37a88471152 0x2c06385210a5e 0x13c1fb846107ae 0xf6c2c884ef09da)) (q (w 0xe3440f413389ae 0x172e40085219016 0x1bce0828367157d 0x259c37946f58652) (w 0x2392379c39d0652 0x258c42887158a32 0x10f42e586f3108e 0x31c099839d0a5e))) (q (q (w 0x118427684ef0016 0x4ce26b83db0b22 0x198406b801110c5 0xf6c09986010bfe) (w 0x13c26b800b018e 0x7ca099c4ef09da 0x98439a82150b7e 0xd6423e86ab088e)) (q (w 0x23fc34b823b054a 0x31c5b7852f0526 0x13bc276804f08c2 0x19843148af0887b) (w 0x201434685610732 0x35c3b683f9035e 0x31c59883df1542 0x154c63c45bf809e)))))) (q (q (q (q (q (w 0x15745a486130f47 0x69436685f10cb2 0xa7415587d3097e 0x16fc011802b0436) (w 0x13bc21e880b0a5e 0x200426b846109da 0x2aec6ad443d9006 0x11f455080230056)) (q (w 0x1184063852f11fe 0x157627784ed009e 0x200421e87f70a42 0xd9442f443d89ae) (w 0xc3c18a836f0d22 0x20f40f4831f05ae 0xc7c4b8436589da 0x16fe372811a8a43))) (q (q (w 0x41418f82d719e1 0x20f442e88650d0a 0x72410a47a9805a 0xe9c1bd823b0502) (w 0x198434c86a7167a 0x1dd43af81af0e52 0xfe406b876d0eee 0x11845508b3107be)) (q (w 0xd443e5475f809e 0x2b6240fc52f11ae 0x165c39b486386a2 0x24fc39685978f56) (w 0x9ec152881f07f2 0x8c015821b042e 0x1ea43af88b588c2 0x32223afc52f009e)))) (q (q (q (w 0x15743af48bb8a32 0x13bc27684d7018e 0x15760058133087a 0x33923afc32311b1) (w 0x1dd41ef48d38646 0x2aec1ff48d98e4e 0x1e1c550877d0056 0x13b402788ff08fa)) (q (w 0x41459d48e589de 0x2142440c88111f7 0xb44408847148e 0x118406388e51103) (w 0x2202472c00b0a5e 0x8c550847d11fe 0x10f42ae852f11ca 0x135c230800b018e))) (q (q (w 0xbfa21ec13309da 0x4142aec34d063e 0xb3434285fb0d56 0x22b430085ff0cc2) (w 0x10f4472c807109a 0x235a099c00b0266 0x1cea21ec3f903da 0x67c37a49719442)) (q (w 0xc8c1c383128deb 0x280e47d86f492f3 0x174a099c5330265 0xdfc1894a218406) (w 0xd9410b4a37805a 0x31c69b801f004e 0x1fdc27784ed009e 0x28c21b2c00b0266))))) (q (q (q (q (w 0x9c10d4a31803e 0x16fc59e4a61803e 0x244402780d114c2 0xd945b68b6f0b7f) (w 0x4cc068800b018e 0xd9627784ed009e 0x1b3442d89050b01 0x1fdc43281950ac2)) (q (w 0x59432a490590b6 0x1b3418c86bf0722 0x1a3426181a51692 0x200440587d305ae) (w 0x305c40f4165805a 0x14841fc85bd1172 0x7a418f82d704a6 0xa940f481650a6e))) (q (q (w 0x85c14e829f0556 0x8b400f802714c2 0x59627680e1018e 0x94e30085ff0cc1) (w 0x2412290c5eb0ba9 0x4cc005836502ca 0x14bc5a688fe86cb 0x13c06388070a6e)) (q (w 0x2cbc37a46bf842e 0x9c35f80e106ce 0xb84099822d003e 0xd9400584ef09da) (w 0x13c488422d85c2 0xd9606384ef09da 0xbc235fc2a10e75 0x272a555c1b706aa)))) (q (q (q (w 0x2aee06389cb81de 0x34402780c70b7d 0x4cc426883d16de 0x13bc276822d0016) (w 0x6dc12d82f08b7f 0x2bc612e821a957f 0x2cc2587c0c71221 0x17c42164b17837a)) (q (w 0x2442597c519097a 0xc8c6a24b4781de 0x211c2df81ab01c2 0x8b400581330fea) (w 0x14bc1a98292845b 0x6dc1b282d105da 0x135c23084ed0376 0x14bc1ad829286cb))) (q (q (w 0xd9417782f1059e 0x272c26b846109da 0x13bc276804f018e 0x1e0a116c00b045a) (w 0x278c35a889d08fa 0x24fa149cb6d0cba 0x1cec21e83658e5e 0xccc35c45bf842e)) (q (w 0x14cc116469d8d3a 0x18a42c78b7a845b 0x1a344bc49cb8bca 0x31c0dd8b1693c7) (w 0x1aa44204b1788c2 0x13c26b84611662 0x2d2e17884ef09da 0x2afc13d852f0b7d))))))) (q (q (q (q (q (q (w 0x2d2c01182170436 0x31c58b82ef059e 0x13b402784d708c2 0x1dc41ef4abf89de) (w 0x1e0c0974b178e76 0x1db41fc81ae9697 0x1a9c33083df1542 0x31c2978b4d88c2)) (q (w 0xb4417782ed037a 0x13b426b8abf0006 0x21841ab8b0a957f 0x1a34166897916a3) (w 0x2afc40388b904a6 0x4ce116800b0266 0x4e24bcc68d0631 0x241c0d58abf8646))) (q (q (w 0x2dd640588651152 0x1c621c8c02d0721 0xa9c35f47198a6e 0x22e45238860854f) (w 0x1afe0168807114a 0x22844018a4710b9 0x1bac10b4b77805a 0x1b7439d82a704f6)) (q (w 0xd4c4d446eb818e 0x2e0e05b82ae9353 0x31c4cb86eb0429 0x2c0638b468dd7) (w 0x13b4027813301a2 0x3445874b4789de 0x13bc276804f1713 0x1fd445d87d89727)))) (q (q (q (w 0x29841558165108e 0x384116800b1726 0x2e0a0b2cb470266 0x258c38a420f841e) (w 0x22042c886f3108e 0x2c4828b750b96 0x2d1c09980e1045a 0xf6426b413382ca)) (q (w 0x28e14280a282cb 0x4ca116c32905f5 0x15c10241338a66 0x19e4318862912f2) (w 0xa1634686c50d8e 0x5d21ecc5191871 0x1dea142c399050a 0x11410b45cb8092))) (q (q (w 0x172e2e584f1009a 0x22c221fc037087d 0xb4437346f396ee 0x210417783db1046) (w 0x361a38ac1bd09ae 0xf6c168877b88f6 0x31c26b82ef0e2a 0xb3c3754715837a)) (q (w 0x22ee3148d709103 0x6ec55586d717d9 0x241617682d105e2 0x8643db829f0dc1) (w 0x13c4022804d0c22 0x1aac4828aa108f6 0x2c2c0dd865d059e 0xd5c55582f105da))))) (q (q (q (q (w 0x31c1688b30920b 0x153451e85c69663 0x235c0d6879f03da 0xf7a5a3c7870ea6) (w 0x7b42e34b778eee 0xf7c3b681af1727 0x2d1c2408b770e82 0xd4c3538b4d0cc2)) (q (w 0x94c17782ed036e 0x147c29b85331662 0x2ea20d7c0c709ae 0x2cc61ef87750f7a) (w 0x172c0db865d05c6 0xf7c3ba812e85c7 0x120402685c7168f 0x2d34550866109e2))) (q (q (w 0xb8c12982ed0d4e 0x135c28f8537035e 0xc8c56241af818e 0x218435f81ab1212) (w 0xb8e2fe8807114a 0x9ec17185bf0411 0xb3c1a6835b053a 0xbc410b821b0cbe)) (q (w 0x40dd802305de 0x14cc29b8905035e 0x6be06384d70a3e 0x172c36e877b0e31) (w 0x82606380e701de 0x6bc17382e51616 0x216c4b383d885c7 0x18a46aa45bf8fee)))) (q (q (q (w 0x1b1235fc6890b1e 0x16fc3bdc68d070e 0x11ec08d84f08b7f 0x44223870f120b) (w 0x39c07780c7000a 0x14dc14f87ca8023 0xe9c63f854c8f97 0x1e0c3a9879f0f96)) (q (w 0x1f2e29b851f0a66 0x1d940c1837b0751 0x92639f82490e3a 0x1c7630881ad0f75) (w 0x1a6456c8ac58cc2 0x171c155829f0492 0x13c4022804d0432 0x1f2c23d84810a92))) (q (q (w 0x14dc2998253018e 0x153434b8ba88f97 0x1e0c3a987bd0f3e 0x147c2998253018e) (w 0x1c74355454d8a6e 0x1b3c3bd471d8cc2 0x1b342df479f90b6 0x16fe38e86950f3e)) (q (w 0x16fa1bbc37715bd 0x13c40268b750b8e 0x153423d84810a92 0x6dc17480110f96) (w 0x14cc28f85370412 0x6bc07082e304a6 0x6be099853b0016 0x21e4330860f1101)))))) (q (q (q (q (q (w 0x148c2788d7d0b16 0x39c00889110882 0x2cd42e5871501de 0x31c0d781bd0a6e) (w 0x20020d7c1330016 0x1cc449f4209994a 0x13446c8b5a85c7 0x423d84f1008a)) (q (w 0x2002291c0011542 0x6d42e5454d954a 0xc7c069814111c2 0x91c4038253115a) (w 0x21922dfc0e1018e 0x16a238ac7f7154a 0x98410a479f8bca 0x1e7e2c7879e8f97))) (q (q (w 0xdfa12ac02d04a9 0xb43ef437f805a 0x220601689a48fbf 0xd8a36fc02d0dbd) (w 0xb41af4363805a 0x26960168a3486bf 0x26da4f7c02d13dd 0xb447449b7805a)) (q (w 0x24de016893691d3 0x2a5a3d0c02d0f41 0xb45424a35805a 0x272601689c8950b) (w 0x5a00ac02d0029 0xb400c4017805a 0xe0601683808033 0x274a54bc02d1749)))) (q (q (q (w 0xb457d49d3805a 0x2bee0168c0095bf 0x2dc24d9c02d1365 0xb453b4b71805a) (w 0x291e0168a4694ef 0x286a48dc02d1235 0xb46584a1b805a 0x9ce016827296eb)) (q (w 0x273a5bbc02d1a79 0xb44d649cf805a 0x16fe2df884c805b 0x13c4026804516b5) (w 0x1c143a8872508f6 0x407885bf0e02 0x356a4d6c0c70012 0x31c5c484f108f6))) (q (q (w 0x1d4c3728904972b 0x9c49f872d0e66 0x31c5ca8003003e 0x1ea43fb46e5935a) (w 0x18243928cc48f53 0x3c464e87050b96 0x81c00380c7035e 0x64c0cd88008c13)) (q (w 0x1bcc59d87a8920b 0x24de36989369677 0x81c0d780070f51 0xe5461582168f53) (w 0x4d40da89d700be 0x65408288e105fe 0xc7c3d4854310b6 0x1c3fb813305ae))))) (q (q (q (q (w 0x6bc41e885d0d0a 0x153445447a9840e 0x23ec423454d908e 0x6bc00388011142) (w 0x23ee29987a9040e 0x1b4416b880f14ed 0xc6c59d81051016 0x291c42846f38de6)) (q (w 0x1c47d86f30fea 0x81c099853b035e 0x2052379c5330f52 0x6d46ba48fb802a) (w 0xe145808ae5053a 0x280c401868506ce 0x280e48282070636 0x20541dd82691815))) (q (q (w 0x50c02b89a504aa 0x5c40ba8291028a 0x1fd41918385061e 0x6bc00389051406) (w 0x1bcc2a187a90a76 0x30b2134c2070266 0x34dc379c4f108f6 0x14cc00380c7035e)) (q (w 0x14dc10381330a3e 0x46c2cb870a8f53 0x207c23d84f10b2f 0xc530829f054a) (w 0x147c29b89ad0f52 0x1c06381af0266 0x1572385c269040e 0x22b45858685059a)))) (q (q (q (w 0x1c2c403884d04a6 0x38410381af000e 0xd645f782148abb 0xdcc1b88c7f0556) (w 0x16e45ad890900da 0x34c27886610b7a 0x1e0c4d686091a6e 0x1a5c29b86e50a92)) (q (w 0x1bc439481af0a8e 0x1c063855d027e 0x16f610382690266 0x298414f82a5103d) (w 0x152400380c70b7a 0x9a42ae85370266 0xe7c53045bd840e 0x17f42df8b0b1212))) (q (q (w 0x81c0d780070b7a 0x19822aec55d04d2 0x2c5a2dec6a7168e 0x35c2de85c703da) (w 0x11ec24084f11222 0xd440638523185a 0xaac12445bd86b2 0x23640e44249853e)) (q (w 0xa044b845bf842a 0x1a6412483a70b7e 0x196c59845bf8e3a 0xf7a2dfc5bf0b82) (w 0xe9c1bd87610ede 0x16fc11e823b054a 0x1204278891101ae 0x31c2918c2d08f6)))))))) (q (q (q (q (q (w 0x135c00381af0b7a 0x14dc29981330a3e 0x16f610382690aba 0x13c414f82a50b2d) (w 0xac01188b50436 0x14dc26b85230006 0x6bc134855d0a3e 0x81c00380c70266)) (q (w 0x16f42a48aa084d3 0x135c00380c704d2 0x157429b81330a3e 0x6bc00388e5040e) (w 0x258c1ec4269840e 0x36541ae43d98fea 0x10f621e8adc8a47 0x19822aec0c71859))) (q (q (w 0x1bd442d459781a6 0x15722dec801108e 0x90c5c1455d8a3e 0x1c6c3a58091030a) (w 0x1c0c5c386f70e8e 0x172c10c87010e0a 0x2e24026804501e2 0x11dc24184f101a2)) (q (w 0x16fe307855d08f6 0x1c5c39b876306ed 0x9ec49f872d0e5e 0x305c518865f0b16) (w 0x400f802704a2 0x1a9430785bf0006 0x14dc099851f13aa 0x1c0d782690a66)))) (q (q (q (w 0x1bca128c4d5040e 0x147c063837781a2 0x1c29985370266 0x11410c45bf840e) (w 0x13c4121820f009a 0x120c048835d030a 0x1d6c38d847b08ee 0x1c0c3a886f70e8e)) (q (w 0x327438087050e0e 0x16940dc85bf01e2 0x31c12886a91646 0x14cc29b81330a3e) (w 0x81c00381af04d2 0xa04484418589aa 0x2c5410a820f8506 0x162c6ad42518d2e))) (q (q (w 0x34406984f10cc2 0x24fa1aec6970012 0x7c0138c170b16 0xd742dfc0f10002) (w 0x152409f87350e12 0x4cc28f80c7030a 0x1c0d782690a6e 0x10f439f4185840e)) (q (w 0x1a94307866105a6 0x2b6a1aec58b0b42 0x1b843ab443d8d4a 0x20f436983d88c13) (w 0x24141b383be87b3 0x1c5418d86d3070a 0x16f4099853b07b2 0x1c0d785910a66))))) (q (q (w 0xd721dfc269040e 0x148c27886ab0b3a 0x162c33082d301ae 0x34ec491873e87b3) (w 0x9440f9821505ee 0x10f433086ab0b32 0xf646ad84f101ae 0x1e0c3e486970012)) (q (w 0xcd416a43d9818e 0x16642ce86610d56 0x1d741ec86e70b96 0x152434b813f0e6a) (w 0x61426b83db077e 0x6bc099851f0a6e 0x9a41038007018e 0x30b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,6198574430962116272153),(5,756661917842055193),(7,1777731),(8,17614197995917986568899581444951810054),(10,119860593524869),(11,119860593524871),(12,119860593524883),(13,657604719426961424),(22,1148522370933555369),(25,1044953874766020741),(26,103364831690885),(30,391835709247488007),(37,8412530502476195242009),(81,1216014784571498502),(87,828761299429081140),(90,59926940778516),(93,454899300049461268),(94,807168341448941600426097451030),(99,548888),(106,2251609936497372893390938487382074),(142,140203236450473),(151,222108194734179),(153,6198574434810541547561),(159,123315119551120691188899906),(160,19949416080169151068422148),(164,120408469831827),(166,1098981675319500948),(167,1012661248707280656749383811076),(176,122608164176012),(178,30226281734106831722168324),(194,3911178165822132060201),(195,127006345150599),(214,218259904036963),(215,6198574430962116370473),(216,216060880781411),(217,5704802357),(226,10773132750418941878276),(227,10773348923201055662084),(228,10773348927599370608644),(248,1324083581899038726),(249,1324114368627269638),(251,1108012515215138985),(260,9445732852827698233368),(261,2089185),(262,4649056922773817245740),(263,8523210791),(274,1026920230843105380),(278,7121289988698641997972),(279,2576128493480972862962872258830361),(288,125908511531156),(292,20937491106734546876532174677294260248),(295,67076987822125),(296,572014330435149860),(297,876594),(298,12483674284),(308,468429342667087913),(309,1153052362061512877),(313,999887088542490772),(322,1153061707238932640),(329,2576098779594782961553203148513298),(330,1040455223679320279),(332,131401304367238),(333,1071953480082833553),(339,14610298719827592028177),(340,17614096561584327188230061121174118446),(345,7674633757517434462344),(357,8523710524),(362,1842004136921817106),(369,121198650798523610747174918),(379,57181383041069),(381,846777897163456660),(386,101167217877125),(387,127008761233577),(391,12752191654),(395,135252682408117),(412,17114218662),(413,864790645398552640),(416,864795044384964763),(419,9076897086833086128283),(430,36904098423675401305971900484612952594391601807379),(431,106115557138606),(433,12685058222),(434,119989724978908981572468742),(443,20937491106743614927114548052754604051),(444,549494684507324453),(447,12953575596),(448,1148553160883183793),(456,17114325164),(476,15369691349),(483,80273342496835),(487,108311694327940),(488,109411205955716),(489,116008275722372),(490,124804368744580),(494,1459212463857246212),(495,1459221259950268420),(506,1026937276964839556),(510,1468220762757849094),(511,1468229558850871302),(521,1035945575865442438),(522,2150187984959132308635026756648966),(523,9002970490152968298644),(524,52232641437718),(525,891803995416363143),(527,9408911464060658778288),(528,4706088545150464891001834642219144),(531,3837377684774584492037),(533,8301890616614569787494),(540,127006345175193),(541,125906229469332),(542,59930162274354),(543,98967322140813),(545,25389877416324768745963524),(547,15053020595190753755202),(549,112709740839044),(551,125908578640005),(552,113809252466820),(554,5839118358),(555,120406322233476),(556,314470321470447065917869735980),(557,12953395335),(559,69826370871355),(564,1153052362061488304),(575,9445881518899099869374),(578,38387453479846891496267846),(582,999914030134444192),(616,981902380739747986),(623,118761551593620),(627,1130537661385842836),(638,122060287959238),(641,122060287959247),(656,140203236311206),(661,67795191805093816925779280837453865012),(664,15053020599039514230850),(671,119688342092277903713206338),(678,1008875592206417944),(679,972894630453903513),(686,38085074460002241693188120),(700,108862792409223),(701,2804215876716876439558),(710,125908376821907),(714,140202833854624),(715,67076786135059),(726,1062977070777794724),(729,1071984270166614182),(733,144296340851476987807802982365842192384020),(735,48854727047668322874736987725182967826),(741,468422192754098183),(746,1148545463832068262),(747,9076838540034976899143),(756,130857387729065),(764,14429618323),(769,1044958823105216708),(770,123616465476724470424158212),(771,31435281358727548951117831),(772,32038895677780574549164076),(776,1639370194458083372),(781,130307430383788),(786,1648378493358686254),(787,1648386740299874350),(796,1144045712428351662),(799,1040455223477846212),(805,25389988159855548839403526),(806,123709957996611),(845,67076786397203),(846,69825297096763),(855,14315123802946817974316),(856,436884902144024601),(863,140203236565158),(864,1153061709118496990),(867,1153061708313116862),(868,125355601207437),(875,1751936540138848260),(876,122058542678163),(877,1769950938648330244),(878,1787965337157812228),(879,9445804950009255690412),(880,1751958533056086060),(881,1823994134176776196),(883,1842008532686258180),(884,945855437886095507),(885,144297005627654915935194551739055584886788),(886,3252489),(887,3318025),(892,3318029),(893,3350797),(894,3318031),(895,3350799),(897,3252501),(899,3318037),(902,123709488234656),(904,833250047998459944),(905,1841985443277717510),(908,1783483732259881026),(911,3350817),(913,3252517),(914,3285285),(916,3350821),(917,3186983),(919,3252519),(920,3285287),(922,3350823),(923,1769972931565568044),(924,1787960941393371154),(925,1783483730447679532),(926,1801471740275482642),(927,1819512527466643500),(928,1842030525603495980),(932,140203706294494),(934,71637415128356456358346950),(935,1819486138784964626),(936,14352044320389790793794),(937,14499618272979467206722),(938,14794766178158820032578),(940,108312969494662),(943,118760209064072),(948,1148541614937538720),(949,436884902143926289),(952,3252549),(953,1026917481862799460),(954,3318085),(956,3187015),(957,1153061709118423233),(958,3252551),(959,3318087),(961,14942340130748496445506),(962,118211795656857),(963,14610298737421724516418),(964,127008022667411),(965,125909182619784),(966,1108012514678292655),(968,3837377657284981891077),(969,127008693756039),(970,3318097),(971,32040076400019976550449218),(972,3318109),(974,130857387729111),(975,1099008066954502340),(976,105015844151461),(977,77077323039681759478480920),(978,3318111),(979,140202833805519),(981,3219821),(982,80273342496875),(983,756685010740740136),(984,1026900988382969956),(988,954843394345042004),(992,864771401797632064),(995,1143994578694602878),(997,4021858608821228085286),(998,963850593599782998),(999,1035908187637710950),(1000,684627416702812184),(1002,118211795779765),(1007,127006345199788),(1014,8486502177488550289568),(1016,60480052568102),(1020,56631627014151),(1021,1008886589873487968),(1028,229701174859841555),(1030,140203236540585),(1031,125906430894253),(1032,125909182619858),(1033,1148545463630962895),(1034,810728206269186100),(1035,38085074311360362433593388),(1036,125909182128261),(1037,1107989974488645798),(1038,968375086901174407),(1040,125908511531215),(1041,1837528577726857282),(1045,972895729361166471),(1052,1148544363917623464),(1056,3984965149811403989012),(1063,14905261974123822055442),(1066,3984965149812410720297),(1073,7248289851),(1076,3837377668281373466665),(1078,761196308224704647),(1080,2150098844208105591415719610859524),(1082,2150098844208105591415721020260358),(1084,59380540940324),(1086,468430992672546863),(1087,604183654732200676539210301577),(1088,1108019661101244564),(1090,1044962122311188646),(1096,17114652897),(1102,1819488887564034066),(1107,106115490054320),(1109,126459138875433),(1111,6577414194),(1117,1153061709118496958),(1118,56631359103055),(1119,846777897163497605),(1120,8523595838),(1121,779213455983067284),(1122,119688342114800850189107244),(1123,382838957635182617),(1124,1098984424098644121),(1125,1013432525396541492),(1126,1148541614534877394),(1127,846776246486589580),(1128,15101255887),(1129,140200685912217),(1130,1013428675763445896),(1131,262470492037476332793191841836),(1132,1319609671501783044),(1133,495453140528439366),(1134,65288783350134616770478120),(1135,977380085454241844),(1136,1031425481885646996),(1137,12950091770787864870978),(1139,1013428673683030152),(1140,1153061707843354796),(1141,119307280056404),(1142,119307280056406),(1143,17114267814),(1144,981901280825409620),(1145,17114267826),(1146,977386682524008512),(1147,101715093749800),(1148,101709120864280),(1149,65894058146388948185825332),(1150,127008090284242),(1151,8523726942),(1152,135254628827351),(1153,1098997070630109389),(1154,106113677393944),(1155,1144033612632408160),(1156,8523726910),(1157,6863004042621361627236),(1158,122060287959175),(1159,1026943867390058592),(1160,2435078316766309433348),(1161,104463940657294),(1162,9113790554088039424148),(1163,99517145022617),(1164,101165338624136),(1165,106115355779241),(1166,118761551667348),(1167,9445602263833815359648),(1168,219909506629650),(1170,17181712537),(1171,9408668237784204836896),(1172,140203773083820),(1173,1107986675349659783),(1174,9002970478057333629075),(1175,972895730301075622),(1176,118210855846020),(1177,135252279705663),(1178,9445881489759491457177),(1179,123708011618464),(1180,140200484733106),(1181,104465954054279),(1182,1044962122311188649),(1183,88859885123832280323784710),(1184,69825297244231),(1185,9445804950009323200717),(1186,140202162692249),(1187,118757524668552),(1188,84122639433780),(1189,887310292400414868),(1190,101715093651496),(1191,140203236368577),(1192,122602056712224),(1193,118761685926023),(1194,1044958823105200264),(1195,14094074003),(1196,1745043),(1197,1040440927678963844),(1198,1071984270166769830),(1199,104465954103465),(1200,981897982156210240),(1201,6641553030194527731764),(1202,468430992873914404),(1203,88520954478656),(1204,123709555400902),(1205,69825498669118),(1206,14161477798),(1207,855771900131041422),(1208,32040297616812779986280454),(1209,8523538511),(1210,137453853434003),(1211,9445881489759491399840),(1212,140200484683942),(1213,118209849475238),(1214,869295894495019144),(1215,972865490711117969),(1216,972878685320454289),(1217,972878685320454277),(1218,7822068051783042080809),(1219,9371954918370892693659),(1220,76775054650753708889211022),(1221,1044961022799683748),(1222,74357940935341591244529842),(1223,13540387581146570522690),(1224,274854729019115366590001463342),(1225,743151116342337574),(1226,17614360265099242864697709635766894596),(1227,2150190453584585897409895756611588),(1228,15905800252),(1229,1148555356550946997),(1230,1148553160413692070),(1231,554002134774620196),(1232,12684574828),(1233,69825498636358),(1234,12953559214),(1235,9224471042172615540923),(1236,3959857188),(1237,3837377660034230853670),(1239,572024229798355023),(1240,262473514684107295087332081684),(1241,140750441873568),(1242,77380034150470326601253037),(1243,9445804950009255952588),(1244,140204578291884),(1245,35737685065760),(1246,10805075984),(1247,1153045214162165920),(1248,122058542899360),(1249,184665178586136593),(1250,314473646127153998484904353836),(1251,1071984268622536753),(1252,140200082030764),(1253,140203236565190),(1254,97925795604661681705484313),(1255,1040433780048076967),(1256,105011884277870),(1257,959367887847833774),(1258,486445941139210300),(1259,864795044452089920),(1260,137453853434066),(1261,17114554578),(1262,9002839869819446468756),(1263,382835108740366361),(1264,13221142548),(1265,140200686010521),(1266,56631627538439),(1267,15089828501747556081668),(1268,127008023134361),(1269,9408965512754617868478),(1270,1148553160883396798),(1271,123708749963454),(1272,1126004373065261210),(1273,8560320698775009263749),(1274,1071984270167023791),(1275,106115489759372),(1276,7969952807728494739589),(1277,238708374114467845),(1278,103364831641747),(1279,7674638263316085088398),(1280,7674624745369370738828),(1282,9371909852130196578344),(1283,1148553160883421371),(1284,120409141018772),(1285,118759605084308),(1286,999887088206897294),(1287,123709958054101),(1288,15503909077),(1289,113260906021007),(1290,8301863588420205617300),(1291,292766963879641105),(1292,9408947490106549543078),(1293,140199880695953),(1294,7248240693),(1295,118761550553109),(1296,9076843046387410583687),(1297,9002984003701568995476),(1298,7859069664260307075112),(1299,7674638264415596716168),(1300,846771848440086673),(1301,1148549312122667180),(1302,69826371084375),(1303,118761685827731),(1304,468396903785209861),(1305,1148555359034204353),(1306,9445746381770670342316),(1307,1107991623554711724),(1308,495453140528439334),(1309,1107994922089595015),(1310,314470321470415540720478142508),(1311,77078097870495646521802942),(1312,1013428676703101064),(1313,1035943925121351814),(1314,554003234286264358),(1316,1643872141999194156),(1317,135252279705639),(1318,846777897163456665),(1319,463926291520102436),(1320,127005942497455),(1321,1126004373065261234),(1322,1148524020201046182),(1323,9076843046387409870919),(1324,103366643679380),(1325,9076843046387410083975),(1326,7969952822025031950489),(1327,968391031027835033),(1328,468400752277233669),(1329,1148541614534877382),(1330,140203236565207),(1331,9445602261634590810272),(1332,1107986675349397639),(1333,127005942497415),(1334,9261364533069014925476),(1335,999903582626250897),(1336,936845490254913671),(1337,8449437547608159715461),(1338,9445881521099733713007),(1340,135252279730351),(1341,1153052360450637933),(1342,127006345199797),(1343,12349390911),(1344,122058140147872),(1345,1153027619828392096),(1346,140200082055340),(1347,846767450393575557),(1348,68009936495060140531450004),(1349,972878685924491417),(1350,17114341557),(1351,17114243238),(1352,1153027620231151761),(1353,1040455223477338247),(1354,532369834048249402894339637383),(1355,1148553159809441964),(1356,1099005867797004493),(1357,9445881518900173586611),(1358,12953518246),(1359,9445881518899099844780),(1360,262473514794756239832709087236),(1361,17114267829),(1362,17114243225),(1363,32039670517597259780112388),(1364,73751264213560905203613829),(1365,292763115857453076),(1366,1040453574210543748),(1367,69823350923296),(1368,135252682383529),(1369,1035953268285317136),(1370,140203236565161),(1371,454896551270432809),(1372,8560257638483614703761),(1373,3136185196506557620230),(1374,1747442840008957956),(1375,972883633122779284),(1376,752158315597078564),(1377,752191854459879465),(1378,36876259347876401184653356),(1379,463926291520200745),(1380,7822234720708013883476),(1381,3173137230899041058820),(1382,1026940575633997924),(1383,954847243642388564),(1384,828755250907390100),(1385,968371786755506323),(1386,968373436022988947),(1387,14429888659),(1388,7248248891),(1391,12953534641),(1392,140203236507863),(1393,1144020419029745680),(1395,15101313091),(1396,14430150837),(1397,3099395315889445421062),(1398,2150190459932442696177611664572420),(1399,1040435979876712614),(1400,4021858607171692167176),(1401,1144034165945630846),(1402,67405289081771745413832844),(1403,936845490254913669),(1404,140200686092464),(1405,140203236270257),(1406,6494033124651959386247),(1407,135252883783861),(1408,869298094323663008),(1409,3837386660635610390535),(1410,10805051408),(1411,135254830145749),(1412,17114521813),(1413,876604),(1414,1153027619828400288),(1415,108099036648620036),(1416,97926090784100853938855945),(1417,118761685901510),(1418,69827176046639),(1420,81915763957768),(1421,1098981675319459988),(1422,1148555359436914878),(1423,58830852235332),(1424,32038895664264827462058000),(1426,32039854998555396720312336),(1427,1098984424568430740),(1428,25389877416323669033009156),(1429,1071983716719779985),(1430,1098995421161226421),(1431,1031448023015129241),(1433,140202632470741),(1434,58830852235300),(1435,72241878047170970334658756),(1436,32038858743756181790359570),(1438,14905446628855839596585),(1439,106115020226720),(1440,932341890627543180),(1441,3837377666631099293704),(1442,14647264287559885684754),(1444,1148541614937079953),(1445,262474119626695511910847709250),(1446,17614299407966004310711349069258047492),(1447,127008492937429),(1448,12885778485),(1449,468430992672219143),(1450,468430992873758767),(1451,382828510462550021),(1452,486445941273698340),(1454,3837386691975785865248),(1455,1837514832556367876),(1456,382838957232390169),(1457,9445881511203122577584),(1458,486445941273698372),(1459,9445881489759759958192),(1460,57181383270436),(1461,118210252128422),(1462,8523702366),(1463,69825297129531),(1464,981902929958592644),(1465,310765968152494085),(1466,123709689569415),(1467,9408965512754617893036),(1468,1153061707843354814),(1469,9408911461862038323398),(1470,69826371133527),(1471,140203236540631),(1472,47833453633555),(1474,1044943978355630216),(1475,59930162118693),(1477,117661972045910),(1478,572024229395554336),(1479,269902968788186869195566759980),(1480,1837529677708247086),(1481,4058752127206894723113),(1483,571992890025566240),(1484,1108013067185963183),(1485,140200686092337),(1486,981902380337037398),(1487,14295769269),(1488,9408947493957323702462),(1489,21103644601263457654040081686669410348),(1491,140752589668565),(1492,13429779179795774930988),(1493,436884902143983641),(1494,633902378211985201893505482950),(1496,1004420928631717972),(1497,7674633752568625479820),(1498,9002970490152968167558),(1499,8560262142083711697029),(1500,35737349496864),(1501,127008492945623),(1502,32040113252972428654034960),(1505,73752444949314404689027219),(1506,1103479775576621203),(1507,1076417492459233318),(1509,262470492037476332793661726766),(1511,25390246427772384673071110),(1512,923341288442593425),(1513,9445881521099733713071),(1514,936844940499099788),(1515,51682885181459),(1516,31435871794158843363450912),(1517,4021840609817492029444),(1518,1013431976244936864),(1519,12013486178),(1520,9408902454111483855017),(1521,292766964148019217),(1522,9076653869361316356265),(1523,10773389459995748507652),(1524,1148553160413692102),(1525,67077457584181),(1528,959375034069352613),(1529,1153027619291472032),(1530,1153045214162182304),(1531,1035950524204638342),(1532,534845714237464599089913036840),(1533,7969822201690503454853),(1534,14965989446),(1537,9445777926760882086064),(1539,104465954103431),(1540,131404995559591),(1542,846771848440127621),(1543,15101239489),(1544,950343643813716100),(1545,8560118005452407775367),(1546,631423777164660390964994629766),(1548,7674638263316085088392),(1549,1098998719897436308),(1550,7859159753297432559764),(1551,9003056068993060610221),(1552,9003074085041173471396),(1553,463926292795170823),(1554,1144006672785416293),(1555,815243901531111464),(1556,8301994194459203772564),(1557,12752191527),(1558,311992929976338370547801489474),(1559,1099002018566676628),(1560,76771438557433324471173196),(1561,1153051262550024368),(1563,1031425481885761669),(1564,1153045214564909216),(1565,1153061707440644256),(1568,887308094182588581),(1569,46733808017433),(1572,15101255873),(1574,1153061707239112879),(1575,88859885128367218314510342),(1576,140752589668567),(1577,14497259653),(1578,1013411082570825881),(1579,1153045214564450449),(1581,9076870068535266394319),(1582,1148545463832297679),(1583,1013423728363954336),(1584,55529833930793),(1585,69825498636355),(1586,959354691829006472),(1587,127008962560169),(1588,70126146975196100158628006),(1591,1153061707440578750),(1592,262463237744553761983627837444),(1593,959367886438342804),(1594,1031443076219551892),(1595,70126147096801536703266948),(1596,981897982155882520),(1597,972878685924434068),(1598,604183655912805809705442287764),(1599,14905541226988472623148),(1600,972878685320454279),(1601,140754602811582),(1603,1062977070777933988),(1604,118757524668561),(1605,828755250437587089),(1607,1153045214564843713),(1608,9445881507353825247377),(1610,9445804950007913455761),(1612,1044953874698895496),(1613,126459138875459),(1614,19949194593122984313012228),(1615,15101255815),(1616,1013428675763445908),(1617,1013431976446238880),(1618,140752589668512),(1619,184665178586120209),(1620,125908578640020),(1621,1098997070629601427),(1622,1153052362330136784),(1623,815244452025278612),(1625,1013428677374501024),(1627,1153061706366836926),(1628,20272877106370138091793196425368715270),(1629,1071984270166909094),(1630,123709958062288),(1631,1108007568822436055),(1632,123707407409300),(1633,35737685082148),(1635,7600927857560291246223),(1636,923334691372802184),(1637,981897982155816976),(1638,828750302635262097),(1641,1044953874564677768),(1642,135252279607443),(1643,1648386740299874343),(1644,1013431976379072665),(1645,140204511707358),(1646,1153045214564819104),(1647,12953395366),(1648,127005942497449),(1649,495452590436589606),(1651,7859141737249454194841),(1652,9076667380160198467753),(1654,855787843787800717),(1655,959366238378991749),(1657,1108009218291196114),(1658,123709958054086),(1659,436900846270357521),(1660,12349464742),(1661,12349464745),(1662,1153027620096778400),(1663,3468379737510098706453),(1664,125908377288852),(1665,2576128491667288936085707345477676),(1666,972870438983245972),(1668,1153045213960863904),(1669,140752589594784),(1670,124808865546388),(1671,572010484829134927),(1672,137451705696443),(1673,436884902009765913),(1674,56631627399206),(1675,53332622811168),(1676,8412679160296561352741),(1677,628944875140655635248625090734),(1678,1071984268623061157),(1679,32038674249289998237229062),(1680,1008926177124515936),(1681,262470492037476332790507159556),(1682,38387305928400204187738158),(1683,122060287959250),(1684,122060287959187),(1685,135252078354585),(1686,828750302635163781),(1688,8707908163811694452869),(1689,1098981675319500964),(1692,119687567288493311217205314),(1693,1648378493358686257),(1695,117111142949012),(1696,14295441541),(1700,69825498636350),(1703,972894629849727129),(1705,1463728156904374316),(1707,130857387319462),(1709,262474119257666047147430658054),(1710,1112492474403037317),(1711,972878685320454291),(1715,1099008066820260036),(1716,9445746397715535364256),(1718,1107989974287269927),(1720,9445881521099197178046),(1723,609138438975003871654756229207),(1724,123707407409288),(1726,30830486412040401280090116),(1728,1319612968828518444),(1729,7969889740290744451206),(1730,1071984270166999238),(1735,123707407540377),(1738,468429893160902701),(1739,1107989974287294630),(1740,1013397887357452424),(1742,135251876954175),(1744,140754603163873),(1745,1112492474403037348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c17d81b51669 0x21344308323020a 0x6bc0038185100e 0x181a0c2c269040e) (w 0x1b8459e847b03d6 0x327438087070ea2 0x202a078c0c701e2 0x4146cc41eb951e)) (q (w 0x18a46ab41eb83d6 0x7ac428884b0672 0xa041d681eb82f2 0x24fc10a805f03d2) (w 0xefe3998b3d0e7e 0x17c03681eb0171 0x7ae10a821b03d2 0xaac39d806d06c9))) (q (q (w 0x1be404881eb053e 0xd441ac83bf0dde 0xf6c2d0865b0d56 0x202c366820880db) (w 0x2144366828483d7 0xdbc0bc81eb0856 0x1a9c12483a7075e 0x6e42cc86610d32)) (q (w 0x35c21e88db00da 0x120c24084f10a9a 0x242ae847b08ee 0x14ec0d78007019e) (w 0x14cc10385370266 0x922036c269030a 0x2d1439d41eb95b2 0xa7c0f583510d4e)))) (q (q (q (w 0x2d0c10c85990b3a 0x244402680450b96 0x1b4616847b09e2 0x1c06381af07b6) (w 0x147c29982690a6e 0x1b61038133030a 0x162c1ae8b870b3d 0x82628f837683d7)) (q (w 0x926381872f0b7d 0x46c00f82e30e1d 0x46e06385cb193a 0x2e1c0c18b390751) (w 0xd4410c89d50556 0x3c402680450486 0x46c01381b9193a 0x11ec24084f111b6))) (q (q (w 0x824124871b0e32 0x31c0d7806d09ae 0x14cc1348537000e 0x81c09981850a3e) (w 0x1e0c1ae8d5a80db 0x2f2c35540f18012 0x3c427880d7087a 0x1052078c69704a2)) (q (w 0x1adc16980d7147a 0x6e42cc8c7f0cc2 0x15243c1869701e2 0x4cc28f82690a6e) (w 0x241038007018e 0x13c40f58d5a81e3 0x3c426b80d101a6 0x14dc2a487830012))))) (q (q (q (q (w 0x31c036851f04d2 0x81c0c28133000e 0x1aac1a8873881e3 0x172c2cc859d0cc2) (w 0x92426b83db0dba 0x152434b878701e2 0x6bc099851f00da 0x9a429b8007018e)) (q (w 0x2932036c207030a 0x2c2c18f81b5069a 0x1b4403884d166a 0x9a410381af000e) (w 0x1b632e86aa800f 0x1f3a078c3910d89 0x46e00a8019002e 0x2e003800b0fe5))) (q (q (w 0x2fca099c39915dd 0x66c49b4185858a 0xb145338a34835f 0x1b3c4bb41eb8da6) (w 0x2342fb89548413 0x94628c8c7a8493 0x1b1c57c86311349 0x9a61c686cf058a)) (q (w 0xa1600c801711f5 0x73c171c6150b55 0x18542d6435d8be6 0xb21b2c5f3039e) (w 0xe4454f43778732 0x30540ba43bf8d1a 0x21b41cc88f31916 0x285442d43d98d1a)))) (q (q (q (w 0x246c1dd441592ce 0x1eba241c37f0857 0xf62291c0150032 0x198c48a43d98312) (w 0x212c07286048abb 0xc7400545998fea 0x16fe2ce81c68b7b 0x4ac373804909e1)) (q (w 0x181e0bf80e513ce 0x16f2372c65d05d5 0x62465745bd863e 0x1bc628c8d048ddf) (w 0x1bce1a783550e7d 0x1bd640080ed108d 0x71a37bc1fb1431 0x23452046f991b2))) (q (q (w 0x23446a47018a32 0x922382c8a9120e 0x63c2c142498a32 0x212407688028e0f) (w 0xf6619283d88e13 0x2a8a303c0eb0c0d 0x17d42d6470b8b7a 0x16560c785948e1f)) (q (w 0x20c3d747158a76 0x15fc09b8b750e2f 0x50c0a3871b8a32 0x17dc11b471d84e6) (w 0x4146604733858e 0x14cc29b8c2c8e8f 0x1bc4412474b8a3e 0x4c609887688eaf)))))) (q (q (q (q (q (w 0x4aa3adc51f1859 0x1c54423406180c2 0x21c2385c70b0a66 0xd5c1d78be30546) (w 0x6340c5885b0fca 0x49c09681190046 0x8223aec86f02f2 0x7ec45142098642)) (q (w 0xb3432f83390b82 0x82442d835705da 0x1d743a5847b0902 0xb8440086f509ae) (w 0x1c418886f0e16 0x40c3fd470b8a66 0xafc12a475d81ee 0x17dc1198763856a))) (q (q (w 0xe6449d875c8ed3 0x20c4385832507b2 0xf6629d80070a66 0xf62385c14504a9) (w 0x1c840e343d98e2a 0x1aac36b859d04c2 0xbb4178865d0056 0x3b408c81171886)) (q (w 0x74c6994715800e 0xe3c12a47218d0a 0xc3c407876f872a 0x171c46d81e91162) (w 0x11ec2408ce1116e 0x162c62747a985ae 0x16f43d48c30903f 0x1c41d851f10a2)))) (q (q (q (w 0x1ea61ec85330a6e 0x7a40fd85c7116d 0x11ec2408385061e 0x20ec19088830e96) (w 0x2a2a2e3c00707b2 0x1c5420c474b920e 0x14dc29988830eb6 0xf642e3886506ae)) (q (w 0xc943a544198f52 0x20ec20c880b0342 0xf6429988a9000e 0x10660a2842a87b3) (w 0x10ae2de83211079 0x181c4f38b7309ad 0xef415d802c8b8f 0x62448b402d870e))) (q (q (w 0x1d2e31886548c0f 0x1d6e423843b1141 0xeaa3d4c14304e5 0x43c3e843ab96aa) (w 0x74576486d81fa 0x7e40fd88151096 0x2bc27682df11de 0x1fd42778119022e)) (q (w 0x2c1ec8aa3107e 0x16f41058846916b 0x20c245ac533116a 0x158438e48d58c0e) (w 0x6243a3832b020a 0x2052195c00711aa 0x9cc04080770286 0x1dc6bc4273826a))))) (q (q (q (q (w 0x9cc07b8103102a 0x1c3ab42738342 0x158413981310342 0xcac41288470342) (w 0x15b46904131800e 0x4c445a42738ace 0x17dc32b41318a66 0xac553432b897a)) (q (w 0xb3445182ef07f2 0xc8466f88f303f6 0x1c418886f10b6 0xd5c38a474789ae) (w 0x45c27687470e2b 0x200437a84ef0232 0x21bc09882e107b2 0x1d7456847478a66))) (q (q (w 0xe1c49d832d033e 0x1c418885b065a 0x22d608f8aba8eaf 0xac355859d02c9) (w 0xbc426b865d05a2 0xd5c45a88d585da 0x13bc276804f10de 0x4c429987470eae)) (q (w 0x1a9c1bc413187b2 0x2d32353c2ed05de 0xbb417786a70056 0x82c09846a78796) (w 0x82e16f8ce08263 0x22a2291c0170a45 0x1d5e09887478a66 0xd7c17e821d1601)))) (q (q (q (w 0x66c55881f50cc6 0x214416b838519be 0xbf6003883b0642 0x19bc113821d0b5d) (w 0xc4c1dd88b10cc6 0x265416689a507b6 0xc84441852f0d4e 0xf5c1c284ed0232)) (q (w 0x66c07684d708c2 0x337c0fd88b703ea 0x202c3ab82fd09de 0x4c4003883b07b2) (w 0x2192113c13110ca 0x116c3e342fd833e 0xbf4568810301ee 0x2194003883b065a))) (q (q (w 0x14c2113c2270262 0x2a9a17ec17f0b8e 0x171e441853181d6 0x12fc04580a70189) (w 0x1c843f7815706c6 0x4b4458817b0876 0x14bc4ca802307b6 0x63c2e384d708c2)) (q (w 0xbf445481170232 0xb5c67088b707f2 0x1c41d88510b7a 0x220c11384ef09da) (w 0x13bc38a813107b2 0x4c444183d91016 0xb5c6704227844e 0xf6652c825485fb))))))) (q (q (q (q (q (q (w 0x17bc670867d1279 0xc9429987048b8f 0x4c411380071076 0x14645fd8bf88263) (w 0x2c29988310356 0x209c3888007104a 0x7aa0d5c0070016 0x1f3a0f5c801120a)) (q (w 0x72c51b4227860e 0xb5c1b382fb0aba 0x4fa183c1ab01c2 0xbf442f46a793ce) (w 0x4fc07280eb0c0a 0x6ac18388530fee 0x10640ae43078262 0xd9c1628b008833))) (q (q (w 0x120a382c18d0356 0x29e412a4483828a 0x15740ae81cb028a 0xb4c302471585f6) (w 0x10f43078d0310be 0x275c355827914a2 0x21741ed8715069a 0xb5c1e486970876)) (q (w 0x1d5e0e58da28e2b 0xe541c789d704aa 0x1f040fc8315061e 0xb5c38a80fd021e) (w 0x1c1442d87f7031e 0xc1c26b83c9027e 0x4c429b85330356 0xac43698a34860f)))) (q (q (q (w 0x5c21c7c9a506d2 0x120e1dd82bb0906 0x20f40cd8385071e 0x14cc0d58307108e) (w 0xc1e0d5842b0a76 0x344193853103d5 0x11f4277804f0796 0x4c427686970d6a)) (q (w 0x7ae0d583070a66 0x10f433085b9025d 0x1ad434e8ad9066e 0xf2406a43278d2e) (w 0xc9c27686b508fa 0x1ad41e4847d0f06 0x14dc29784d709da 0x35609886971182))) (q (q (w 0x15720f5c30703d6 0xc3c55881f513ae 0x35407088c106de 0x6ac09881eb0856) (w 0x14ac27641eb860e 0x13bc1b789e70a6e 0x3ac41e883f1182 0x7ac42380d50fea)) (q (w 0x7ae0988533060e 0x41409885430829 0x1c38881ab0e0a 0x1c4450a430783d6) (w 0x258c0d58847000e 0xc1c098854303d6 0x1dc28c88dc871f 0xe3c08180f7102a))))) (q (q (q (q (w 0x4c42a18307108e 0x7ac00387110356 0x7ac30381aa860f 0x10560cf883c871f) (w 0x1054003871115a1 0x6ae1c781ab03d6 0xc1c0d580e101a9 0x4144a68cc081ab)) (q (w 0x1c00585331062 0x1dbc3318be48357 0x22fc182830106c6 0x53a0f5c2d703a2) (w 0xc1e00384d507b6 0x168c075860f0389 0x162c18384d70b3e 0x4fc39482fd1146))) (q (q (w 0x16f443780d5000e 0x4c42a181ab0eb6 0xe3e09885431002 0x105607280eb0dcd) (w 0x4fc2a383070b75 0x4c429b84f10796 0x10f606a84d50857 0x89a295c1eb0fa1)) (q (w 0x3ac30281eb07aa 0xfdc1e5852b01ca 0x167c0138be6844f 0x200c402858b0b46) (w 0x57454083628a63 0x10c1138143031e 0x1c26a8531082a 0x4fc394838f0a76)))) (q (q (q (w 0xbf421d81310796 0x24aa113c1ab0b7a 0x33c1b1852b0aba 0x63c1fd86e71502) (w 0xf2c401880507b6 0x10f417e843b05ae 0x14ec0d5822709ae 0x13c41e5813f071e)) (q (w 0x14c2113c5bd0262 0x31c09f84d50e52 0x1a9a21ec131000e 0x14ec21e80eb15ce) (w 0xbf421d838f0262 0x10f60d585bd044e 0x200c40287f9103d 0xbec0a2890a8a57))) (q (q (w 0x63c540836302ba 0x1cd429586a707b6 0x10f426b83c9027e 0xe3c098853b000e) (w 0x89c17e843b09d6 0x1d5a113c1ab0b7a 0x2a043b7831506c6 0x16f449d81f9031e)) (q (w 0xe3e400886d05ae 0x1cca215c42b09ad 0x1f9c112808b03f2 0x182c387422587b6) (w 0x74c390834d0d56 0x8c096817b044a 0xe3c21589e70b7a 0xf5c2a1853b0d2e)))))) (q (q (q (q (q (w 0x15242a38461088e 0x4c407084d70792 0x8960d580d5044e 0x41411286ef0355) (w 0x35c14941ab844a 0x14bc6ad85b90cc2 0x1a5c47f853708fa 0x13bc276804f0796)) (q (w 0x6ae0d582258262 0x942113c17f0259 0x22744844251929a 0x25742c4861d0cc2) (w 0x7ec2f783f7127a 0x1a9c3c1859909e2 0x20fc34b8537027e 0x3ac07285490a8e))) (q (q (w 0x135c07082510fea 0x150c4238007104a 0x363a128c1ab0262 0x211c0038825129a) (w 0xa4e0d581310a86 0x1dbc066809913dd 0x12fc2188365058e 0x17d40bd87d90116)) (q (w 0x8c0c78849025a 0x4fc26a814f060e 0xf5c2a18847107e 0x209412882930fea) (w 0x6ac09880d5000e 0x38448c40d5844a 0x53e192808d09ae 0x184432f826105d5)))) (q (q (q (w 0x24220d5c9e516a6 0x1874307822598fe 0x7ec633895d0e12 0x9461fb83fb100a) (w 0xa4e35b8d3b074d 0xdcc18c8d2517bd 0x1a440fd829306de 0x6ac1ab8697100a)) (q (w 0x1aac2fb825109e2 0x1d4c3e1869706ae 0x151c2a487830f7a 0x35417080ed0366) (w 0x257c4d241ab8262 0x23e43fb83850832 0x3b4008818f0356 0x1c29b84d701c2))) (q (q (w 0x53c098854701aa 0xb8437a84d68023 0x150c06a814f0022 0x38438e40118262) (w 0x2c418819509ae 0x150c29d80070022 0x1b4c4d940118262 0xb34670885f029f)) (q (w 0x952097c12f0cc2 0x120a0d5c76f1382 0xc1e1c28251934a 0x6541c7c32518a9) (w 0x10ae58a83a68833 0x235221ec76f02e1 0x10c22d885b06ae 0x62456880e10eba))))) (q (q (q (q (w 0xc9400883c901aa 0x120e09885430832 0x16fa128ca8104a1 0x1aac17882610056) (w 0xc1c3fb452b86ae 0x313c09743079502 0xac27589cd0cbe 0x8bc1ef89b10002)) (q (w 0x1cd43c1853b060e 0x152429b87510eda 0x1ca426a852b0a8e 0x120c34b83c9027e) (w 0x1c09880d50022 0x634128412f831e 0x14ac097885b070a 0x150c29d800709aa))) (q (q (w 0x4fc39480d50d2e 0x4be00883c90262 0x1dba0a7c18f029d 0x1a440fd831906ca) (w 0xb3432f8c4f10be 0x1a9c08c802b139a 0x8bc4d8885d09d6 0x354003852b11f2)) (q (w 0x4fc39a872907ae 0x1a5c29b87510eda 0xf2409885470a92 0x135409783210022) (w 0x303412a412f8022 0x15c0a281430f5e 0x2694187817502e2 0x23dc4138a81070a)))) (q (q (q (w 0x4fc39484d50a56 0xf2429d80d50d2e 0x20c400581950022 0x1c09781310a86) (w 0x39c0778aa68017 0x14ac1ba401189ae 0x1e0c3918761064e 0x135429787190ea6)) (q (w 0x4414386970a6e 0x13b402788ff08fa 0x1c46084ef0366 0x2e00580d50262) (w 0x4639b876106e9 0x71a06ac95b0b8d 0x22ca097c2ed04be 0x1cc40f885c305fa))) (q (q (w 0x17fc2fe82451242 0x7aa098c84d106e 0x33e06787ad021e 0xfec4568c671165) (w 0x7142788b3507ee 0x4c439280010232 0x33c41b823f1242 0x229449d8d8f100e)) (q (w 0x1ad435b854306de 0x1c41b85fd0c02 0x6005884d0b7a 0x7a40fd85c31165) (w 0xc42067c5ff0bfa 0x1c41b80cf0732 0xb5c00088b90d1a 0x6005884d0b7a)))))))) (q (q (q (q (q (q (q (w 0x14cc430814f1149 0x18042fd86ab06ae 0x2182098c00b0002 0x716190813f97d6) (w 0x400388370262 0x600585fb0c02 0x247c58682b11349 0x12c41f2842e800f)) (q (w 0x4c61bf895e8017 0x266a0f5c62d0ba1 0xbfa117c2551372 0xb6c07e8143178a) (w 0x1ce0398afc847f 0x946082836305f5 0xbec16c81cb04a9 0x1ca16cc36305fe))) (q (q (w 0x50c0b94073857a 0x1e0d38006857b 0xc1e30983e30b59 0x2572193c3730855) (w 0xac26b442b8c3a 0x198c33785ae88fb 0x14ae51d83d08907 0x14c629b852f11ad)) (q (w 0x27022ccca490c21 0xe5418c43938726 0x16e625986588b3f 0x56a003c321000d) (w 0x185432c45bb828e 0x67c4d283c48b7b 0xfec1fc8d228b7f 0x10ae1fb842a8b8f)))) (q (q (q (w 0x2bbc16e8a2b0b65 0x1a9e05480ca8c0f 0x279a377cd81038d 0x7ac12a470580ce) (w 0x1dbc18c867d05ba 0x22c21047098d22 0x1c460c6891e8e1f 0x270a38ac29d0435)) (q (w 0x5f4653471d82fa 0x1ca61bf83c08e4b 0xaca399ca5304a9 0x20c69642b38116) (w 0x1d6e03c81348eaf 0x207e1f581dd0b5d 0x22d641885e11141 0x174245fcc251161))) (q (q (w 0x178440148d58c6e 0x21242f0882491b3 0x23961bf87de91bb 0x2a0a47bc0e113c1) (w 0x80439948fb8326 0x592399c6910632 0x23520b2c1b305a2 0x23563448255139e)) (q (w 0x2bca17ec31d05f9 0x1cca482c6290c56 0xae451347338ede 0x242e3158c5a920f) (w 0x30aa2eec5dd16b1 0x28f2488c2150ede 0x245635c86b506e2 0x1f7a48bc5e51841))))) (q (q (q (q (w 0x127c2bb47df8ede 0x1ac0bd812c9237 0x24862b38522923f 0x167a491c0650255) (w 0x18dc4fa459f8402 0x24ae0db82ea8c6f 0x13422cfc6910b3d 0x269c1a580dd0a4e)) (q (w 0x41c56740dd85ba 0xa5628682948697 0xc1a268c2d719dd 0xc9460943078be2) (w 0x207e342881e8a4f 0x242a49bc6911731 0x1a345bb490b8bd6 0x258e1e58d7c92b7))) (q (q (w 0x2ed2117c363045d 0xf2455049678d0e 0x25de1e58d5a8793 0x11fa2e3c3cb0b8d) (w 0x2db44e2447f871a 0x1c6e378871a932b 0x2392039c18b00e5 0x3dc3d4499b8646)) (q (w 0x11fe367847e8f53 0xc624d6c1890279 0x57a4d8c66d0cf2 0x1e421a49c18142) (w 0x1dbc53781aa9387 0x27360a38170938b 0x10c201cc03907e9 0x5ec09543f580a6)))) (q (q (q (w 0x17c21849cf80d6 0xaca4f2c12b13ab 0xfec2e442b38982 0x20d2026cb0f009a) (w 0x27be45588330bb6 0x280e41885df1145 0x28563f985df1009 0x22da46cc8d90fe5)) (q (w 0x32ca50cc83b0bbe 0x19f41894a27894a 0x7ec3844a2b8cde 0x1d8c4da88d4946b) (w 0x42ec8a349483 0x22c42ed88b6946b 0x21242ed884a948f 0x243e48788a29493))) (q (q (w 0x187418c836f0d75 0xfdc2e9895d0cfa 0x29362a186911346 0x2012528c5b709d9) (w 0xf5252cc8030bb6 0x299e00b8019002a 0x235633e82dd11a9 0xbba378c1890de1)) (q (w 0x70c4384a6f85a2 0x13ba05dc0bb05e2 0x31fc1d44a778232 0x80c20585789507) (w 0x68e0d18b0c8af3 0xc62545c03b09bd 0xa7c5cb4a8f859a 0x2a862f08840953f)))))) (q (q (q (q (q (w 0x2a9e049811102c5 0x157c55dc0a902e9 0x163c2f3898a959f 0x5d424480ca95a3) (w 0xa2c12a4adb8152 0xf541e8893c95bb 0x2b9e01185a295cb 0x2bb60fd85ef1499)) (q (w 0x205257ec2cf05d9 0x3fc4fe4b0d81fe 0x1a9e04586a693fb 0x3432587c5131951) (w 0xf3a20bc67b082e 0xfcc1f680170032 0x2c5e0fd8a4c87e7 0x248a591c17f0751))) (q (q (w 0xdc459e49238232 0x62598c3af0752 0x151c2774b3b92ea 0x2d160c78a269687) (w 0x82a2ebc5d709d9 0x175c35d420b864a 0x3ec08587fa8baf 0x31605280c48d77)) (q (w 0x122e233848b002d 0x13925a3c1950afd 0x287c178446d88da 0x2e4250fc1bd10d2) (w 0xaac5304b4d8e82 0x2d6638f818296a7 0x2d6e17882d115d5 0x1fc25b9c5db1159)))) (q (q (q (w 0x261c0ba4a4b9496 0x261e0538adb02da 0x2c8256dc7c90c4d 0xf5c42a4b2184f6) (w 0x2dde2a986c090ab 0xf4a5c1c38d1905 0xc845b34b89802e 0x2e4629d84f296cf)) (q (w 0x138409b84c91821 0x270a5cac5171a82 0xae412a49c38a2e 0x23ee19188fa9733) (w 0x4345d2c31f1101 0x2bdc53887ae975f 0x2d6c4344bb58316 0x4d25adc1bd156e))) (q (q (w 0x1a44f34bbf80e2 0x2f1603489fa9783 0x22e25e4cd0f0aed 0x150c5e44bcb96da) (w 0x1ad414386249793 0x13bc02789768c4b 0x41c26f4bcd89da 0x12a42914bdf8a2e)) (q (w 0x80c02e44a9896a 0xfdc27589e497cb 0x2f9e15c898693cb 0x1b9a5f6c3e71a7d) (w 0x10c25f7c0e901c6 0x2e225f9c5f507ce 0x7c43f84b89802a 0x27ec0e18ae697f3))))) (q (q (q (q (w 0x2fee05287c695cf 0x262a210c3e70841 0x1dbc49d4bff8bea 0x217c2ed885c9803) (w 0x302e00a83d2980b 0x19bc515821f0631 0x66c4134c0d8cfa 0x305632f887c9827)) (q (w 0x200a60bc4c713b5 0x1542164c21820e 0x12cc00a4c25886e 0xfec2794c2b894e) (w 0x30043e34c2d8232 0xdf61be89f09803 0x365a4f8c1790afd 0x30d60fd831d0d22))) (q (q (w 0x226a61ec56d0d95 0x20dc45c88b3023a 0x156428684fa823b 0x173c4da8254987f) (w 0x19d434f86a1126e 0x1b3c3148afb1ae2 0xee44474c45870e 0x2ba444743b98a66)) (q (w 0x17ec5f58533109a 0x311e430889b0c02 0x1b34360867516fd 0x2dfe45c85591166) (w 0x2292625c31d0461 0x2a345bfcb7f188e 0x226a623c89b1172 0x6f459a4b7f96fe)))) (q (q (q (w 0x2dfc62285e5115a 0x226c45c88b30d26 0x22cc53288ac966b 0x31125bfc89b1172) (w 0x226c45c86930bda 0x2cd441b813f1166 0x47259ac6010bf6 0x213208ecb7f0bc2)) (q (w 0x47608e8b35188e 0x17024fcc08313f1 0x19fc4794b358bbe 0x23ba466c50d119a) (w 0x21e40de8837019e 0x292a067c5db0bf6 0x22b4067884d05ae 0x229434985fd0772))) (q (q (w 0x226c45c811d119a 0x21841908836819f 0x1f544268beb037a 0x176c43c8b1f07ae) (w 0x22b2466c6010bf6 0x223c4668a4b8772 0x47444d80cf0a66 0x17041fb8c3e919b)) (q (w 0x28cc41b86770bbe 0x1a4c2ff85fd0642 0x2c7e28688a49467 0x17f418e8b35106d) (w 0x2fac4264b358bfe 0x2c7c53183f7166a 0x28cc43086010bf6 0x226c06788cd114a))))))) (q (q (q (q (q (q (w 0x2132067c11d1172 0xc7c191811d827e 0x218209fc6010bf6 0x1e142a7884d06ae) (w 0x2c2c299888f0a16 0x20ac3d6454f827e 0x2afc4c1813d01ee 0x17ec5f588610342)) (q (w 0xc5a3c2c50f0c02 0x18043c2884d13a2 0x229409f86930bfa 0x60450b413f8a9e) (w 0x1e1629d8b6c8a9f 0x20ae2ff85fd19c5 0x22ca466c6d3191d 0xc640f485c9080e))) (q (q (w 0x13f427f83f70cfe 0x17fc2fe890906de 0x226c067850d0d26 0x1ada3c2c0cf0f0a) (w 0x1a4c2fe86011266 0x20dc1dc804a93a3 0xb5c44d89d1063a 0x292a1dcc8a5100e)) (q (w 0x3b42fd88371542 0x14ec3498b07111e 0x201c42686ad1796 0x18042fd81c49467) (w 0x22941dc8a33109a 0x226c067813f0f0a 0x22cc1fb85c8838b 0x19fc0f481fb0a0a)))) (q (q (q (w 0x28cc0e289d1061e 0x1adc1b786930bfe 0x2f2c29d85fd0c02 0x33c09f86ad0772) (w 0x4fe44d8785114a 0x15fa0e2c60b17d5 0x12342bf43b98aaa 0x11dc276448d8abe)) (q (w 0x61636981848b93 0x1e16336867314a5 0x257a4e8c66309fd 0x66462b4a338642) (w 0x2c7e02d83189497 0x1e361bf878d04a9 0x18fa3bdc5530ef5 0x5408d83cf16e2))) (q (q (w 0x2cd628680170032 0x13b25bfc6930a01 0x49a215c8ff0856 0x340a61fc12b003e) (w 0x332623c35906a2 0x1afa62ac4c10586 0x137202dc9cb00b6 0xd6c4954c5787e6)) (q (w 0x316629684469257 0x1a5c5c685431a2e 0x1d0439b876106f6 0x1242e2437b82fe) (w 0x11e3fc812b008e 0x30ba3fcc2a31649 0x1ee2617c6870226 0x6a3eac5330faa))))) (q (q (q (q (w 0x442c4a17942e 0xd344a482fe98b7 0xb7456f4c6b85c2 0x6160cd818498db) (w 0x6d432e81c50b59 0x31ee1ab82f105da 0x119e22484671a35 0x8d4293808115c9)) (q (w 0x82e105832503f6 0x152a293c4650f2d 0xc7c67348e391c6 0x321623d88d69907) (w 0x1a2c2498499147d 0x63c386449982ea 0x1b8c2a38a76947f 0x3a407680e30a72))) (q (q (w 0xe1418c4c8b8f32 0x12fc3864c8d8d26 0x323e28789688e1b 0x1b8a649c34d0e41) (w 0x137264bc0e501d6 0x25c0ac4c9d8d0e 0x2cb63438b2c82b3 0x1a7c3508a4116f5)) (q (w 0x1b0431485ed0cea 0x192c0964a418d9a 0x1a1c60d464b8256 0x3e408487cc9837) (w 0x30760868c1c994f 0xeaa654c0e30db5 0x2f621d5c58b10fa 0x3125ecc58b10fa)))) (q (q (q (w 0x12e45794caf80ea 0xfcc65984ad895a 0x58c0ae86c9028e 0x5ec3f7811309be) (w 0x31dc40843f382f2 0xfc54546c987ce 0x2a2e4ac87c69023 0x28de51b82dd04a9)) (q (w 0x13144a980ff0f8d 0x44c4284cb18a12 0x90401d8cb09967 0x259445b42419126) (w 0x142c52f83d711fa 0x6d40f2804b1016 0x20ec45884c509d2 0x297e4498241117e))) (q (q (w 0x224c52f85091021 0x2046283881094bf 0x13144088c9d03c9 0x293c45b48118a0e) (w 0x22c40da855b155a 0xfc1eb85071076 0x90452f88a91022 0x291c4b2403f9126)) (q (w 0x13140da88fd116e 0x90428483d71162 0x1a1c5e142419126 0xc8440e87c68a0f) (w 0xd5c166886501fe 0x32cc07082f105de 0x224c01f81b50076 0x1424449824109be)))))) (q (q (q (q (q (w 0x9741d7403f9126 0x7e43e3424184c6 0x163c4424263925a 0x11ec41186aa9023) (w 0x13bc07484f10c0a 0xbac178865d05a2 0xc8416288a6903b 0x9b409889a49047)) (q (w 0x2072098c3211046 0x7a445b82170246 0x16a418c878d0bb2 0x1aac272860b0ce2) (w 0x197407086831a1a 0xdfc0f08c41059a 0x9b41b082eb05e2 0x6d44288883069a))) (q (q (w 0xec0b141239076 0xf020f0c43f03be 0x1c9445483850da6 0x12b42b743619076) (w 0x5b406485250912 0x1fbc1c280a502ea 0xec07f87c706c2 0x78413289f701c2)) (q (w 0x4c421f8123031a 0x261c3f74123913e 0x2fc4271851300d6 0x2c0413682f906be) (w 0x85410b829d00be 0xc3c50c867103d2 0x6d41c28a7d15fe 0x20ec091831b0d0e)))) (q (q (q (w 0x22fc0ec88e48263 0x2b8a0f0c31b1432 0x5e409682f980d6 0x7a417c821686c3) (w 0x38459383b1061e 0x20ec09881e106c2 0x48c18d8687036a 0xc3c1af82628263)) (q (w 0x72c0e8837f12be 0x48c343831b0262 0x141a091c03f1126 0x9b41f941318992) (w 0x30020f0c5131852 0x2202131c31d0202 0x168c1eb84e50ce2 0x1a1c131831d0cbe))) (q (q (w 0x338452342f990a2 0xc740e581d105f2 0x164416681b510a2 0x46403082ac85f3) (w 0x1cfc39b86e30e8a 0xc6e1d783a904fa 0x13c423d851f1861 0xd7e0bf812109de)) (q (w 0xb3c17880e90636 0x20ec17c835705a2 0x227c0da88831172 0xd5c5ad42f990ca) (w 0xcdc6a943618bc2 0xe9c3c883dd0502 0xb4c36b43b1842a 0xb4e1ee876d0dc2))))) (q (q (q (q (w 0x22a41f9c51307e5 0x2ce4096826d1646 0xc034802903c6 0x220c45c82d3003a) (w 0x227c44985cb040e 0x48c43281b5007e 0x22e41d8829f10a2 0xd8432f85a30b22)) (q (w 0x48c43285e10b96 0x78e0da803f113e 0x2cf432587751621 0x1de405e426d874a) (w 0x1db40f6811717ae 0x1e441ee82d30282 0x78c1a8826d042a 0x17842d185cb06c2))) (q (q (w 0x22e4307860d05f2 0x227c44981b51106 0x197c0918865007e 0x22a41f98850817b) (w 0x2eac1d6834d06ae 0xa0410641e3874e 0x22e410a81e3066e 0x1e7a136c207036a)) (q (w 0x81c3418a1907ce 0x2b3c04c8af285a7 0x130c1ca851d17aa 0x5e445482550a72) (w 0x21441d48b2303b2 0xcc41678351066e 0x1edc3de86e10f32 0x48c43288b90c22)))) (q (q (q (w 0x1fbc23280bd1162 0x219413682ab053e 0x2f445882d30246 0x22a217cc8930c16) (w 0x86c0bf805f0f16 0xb4c17c82a50482 0x48c4328893036a 0xbe605e88b10c16)) (q (w 0xebc1d4827d0419 0xbc4232835f0482 0x74c4288357059e 0x2f445882f91076) (w 0xfc44f81b51172 0x202205ec12310ca 0xe9439d8739022e 0x306c57942f9853e))) (q (q (w 0xf9c19bc90b0c26 0x22fc348858f05a6 0x20ec17c826d1432 0x21443438113029a) (w 0x2fac1a6835906a2 0x22e432e80bd0d56 0x219401f889f1126 0x169c19b40bd8246)) (q (w 0x286416986910b1e 0xdec454426d9076 0x8540f18c290502 0x220c45c81d904da) (w 0x53441d835106b2 0x2144343834d0226 0x1b82136c1b51986 0xf740f1876d0502))))))))) (q (q (q (q (q (q (q (q (w 0x1e445b482150b4a 0x22e413688b1117e 0x53441d835106b2 0x2144343834d0226) (w 0x21940da80bd1986 0x224c01f889f0246 0x22c445f85a084db 0x274a17cc1b5161e)) (q (w 0xbe419bc31d19f6 0x196c0bf88a90226 0xb5c13686ab075e 0x6d405e8cc310a2) (w 0x9b609188651126 0xe9c1b7893b1515 0x744131814d069a 0x98e343831d0396))) (q (q (w 0x7860bf81e11151 0x1ac3f7818b18a9 0x9bc45f821b00be 0x9be0da883b03b2) (w 0xb4e41d82d3117d 0xebc454835106f5 0x22e40f08c290482 0xb4c10a82811106)) (q (w 0x6d441d81e30c16 0x227c131826f04c6 0x330c428826d0226 0x219444981b5017a) (w 0x32a01fc03f0246 0x62c4ac8af717f6 0x78e16b833683c3 0x2bdc3e3807503c1)))) (q (q (q (w 0x224c14e89590982 0x20ec15587ef0316 0x78c0918865007e 0x6d405e8cc310a2) (w 0xfe09188651126 0x163405ec0790f8d 0x20ec155821b117e 0x2243f7808d00be)) (q (w 0x1ea2091c1b50062 0x145c4a341e18312 0xfc4058123020e 0xd040b141239126) (w 0x88466f41e382b6 0xcb4083819f026a 0x219401f880b1126 0x50c05e42218246))) (q (q (w 0x2f617081df1186 0x2f4428832918e5 0xfc405886518ca 0x2f644982210246) (w 0x2f401883230269 0x48c432803f1016 0x202c0838892817b 0x64c05e803f0443)) (q (w 0x48c432803f1016 0x2f62a88cbe807f 0xbc463d859b1161 0x426b85d907ae) (w 0x106a091c35701da 0x2944c489870512 0x9b63668b6284c7 0x2052137c6170b71))))) (q (q (q (q (w 0x100400a42d380f2 0xfb426f42f996e2 0xcde08181368653 0xd0625584b70509) (w 0x69c2c085870aa2 0xce019881486bf 0xd8630e84bd136d 0xd8447f853b1871)) (q (w 0x44218513137e 0xd8642588250bbe 0x210c47f853b1ad1 0x177c327861d0002) (w 0x232c2c143b1904a 0xd8425e83b10c26 0xf021b0c84b0336 0x1a5c484836f1342))) (q (q (w 0x196432b860b0c3a 0xd8625e8361058a 0xd821d8c61d11fd 0xd7a1b0c6d30336) (w 0xd8436988450a1a 0xd862b5847e86bf 0x1b7a1f6cc6d0779 0xfce4d283690c5a)) (q (w 0x106e47f8a5709d9 0x150c423818d1949 0x3114428841b0a76 0x212c2c785d90d22) (w 0x81c00088dd0bbe 0xd8634583608957 0x12ae255884510a2 0x315a256c4b31805)))) (q (q (q (w 0x184c3cf44e38d06 0x15460be812c8a0f 0x210a2b7c6930a09 0x14542c3c8450002) (w 0x7545ff458d8a1e 0x168e0c681708b37 0xa122d3c5111a4d 0x2a5a14ac4a5052a)) (q (w 0x9409644a58d1a 0x1e7a012c067016e 0xa5c18c40b78c2a 0x15942b482848b73) (w 0x196e0c6883c8c97 0x3042370c67f0a09 0x274238476d8106 0x17dc64a477987ca))) (q (q (w 0x13342b7478b8982 0x189631286b88f1b 0x2712038c0710189 0x1b3c31c47a98316) (w 0x33523dec6530cb2 0x10145f948098d26 0x1a745d4481d80f6 0xbe2411c697047a)) (q (w 0x140458380df0a4a 0x19ac33184df07c2 0x1496262850909c2 0x13f433189030c95) (w 0x131428484090a02 0x205407d852489fb 0x239a292c4fd0106 0x25244a348a7820e)))))) (q (q (q (q (q (w 0x142c29284d31187 0x23960888b0c8a4b 0x1382325c91d0c95 0x192e32584c513a2) (w 0xdd2473c87d0d6d 0xa1c34e88d706b2 0x1d9c34b86b911fe 0x1b4c4df469d8f06)) (q (w 0x192c27e88e48ecf 0x192e4d283ba89fb 0x13f247ec0a50191 0x1b3c5bc44fd8a12) (w 0x24a6494895a925b 0x13de27b84f90d95 0x13e603c840b17c9 0x162c5aa804718e1))) (q (q (w 0x25260748ca8928f 0x2b7223ac4750b91 0x26722e4c33d04ce 0x32ba4cec6670cc6) (w 0x284c0b644b5896a 0x268616e81450632 0x11c21eec02307b9 0x288204ac3ef012a)) (q (w 0x307a4dbc6910816 0x27d24dfc6850b1e 0x16e634882010b72 0x22142488a990031) (w 0x221626786850b1e 0xb5c19e830905fd 0x11ac48580188613 0xbcc4e2c5af0b56)))) (q (q (q (w 0x163c34880dd14fa 0x133426486770d0a 0x22142e840dd899e 0x1a4406d80dd0612) (w 0x271206ec6850b1e 0xd143748a7d05ea 0x37434083470d46 0x1a1416b858f0d22)) (q (w 0x9d407e830281bb 0x80412a81d90b56 0x37434282d70b1e 0x95417a82e285e7) (w 0x1a1416b85b9062a 0x1a442c782f301ba 0x16ac13a830285c7 0x952179c68503b2))) (q (q (w 0x37417182f30b72 0x26da06ec2d70b1e 0x2df43fd42e38b1e 0x26dc40f87fa85e7) (w 0xbd606e858f16fa 0x221c184c5331129 0x1f1a17ac2f5068f 0x163c17a89b7103e)) (q (w 0x207c1e842f581ba 0x1a442e885cf0406 0x18a4267c0dd0b1e 0x23c29d8a4a8b73) (w 0xbd459784310d6a 0x16a434b863b0c7a 0x2b941e883cf0f8e 0x374342858f05c6))))) (q (q (q (q (w 0x207c2dc84cf0c3a 0x1a1460f408f8b1e 0x16bc4f983ce85c7 0x173c10183d103ba) (w 0x374342858f0ba2 0xbca17ac691011e 0x16a431e842d0a26 0x2b4401f83d10f9a)) (q (w 0x18a44db881f07ce 0x23c26982f50c3a 0x23e06e86850b1e 0xbce34884111441) (w 0xf3c1f8862b0029 0x2cd43ea87fa85eb 0x16bc0ee844b08a2 0x26fc12a898d05ea))) (q (q (w 0x16d42e985cf0402 0x37434282d70d22 0x101c2c7808f05e6 0x832047c5e7011e) (w 0x10fc23840dd853e 0x111c5ac824085eb 0xcba208c0c711ae 0x10fe18c830f05ae)) (q (w 0x16dc40281fb0855 0x42ec84ed11fe 0x133e12e83a68857 0x1d4435b84810d71) (w 0x133c2dcc6110f6e 0x201c0d983570d2e 0xd5c16585370a5e 0x120428f8990899f)))) (q (q (q (w 0xe9c35c86b704fe 0x1a5c5f584651616 0x256438b45d386ae 0x289428b8189026e) (w 0x20c4526883a8d03 0x102c2f587930a42 0x20b43408a11105e 0xb743d046e98fe6)) (q (w 0x338418782370e2f 0x17bc1058325011a 0x1e863438bae8f27 0x27e23eac5171a9d) (w 0x5ac29448858a2e 0x19ec245818702ce 0x257421986750cfa 0x102c28b89b71386))) (q (q (w 0x13e42f580790406 0x122e1ab88c282cf 0x2de34183e7016d 0x4dc64480830035) (w 0x13e628b810712b2 0x122c4ac80831029 0x18fa245c51706ae 0x20c1e887fb079e)) (q (w 0x256427c81370302 0x18fe0bc8517020e 0x285a4c6c3e119a5 0x122c31f89591a82) (w 0x1a4426987a102ce 0x2c40c884f88917 0x1e4a058c1670916 0x80c340416783f6))))))) (q (q (q (q (q (q (w 0x134c05881670dd2 0x248c36e40b1823e 0xa4c232898e8917 0x120428f86970d56) (w 0x236a27cc9091182 0x2d2231fcd1519ae 0xa2c4dc41a5834a 0x33a2340c26d0d82)) (q (w 0x97435546e98642 0x23fa3c9c359074e 0x2e0a4c7c8c1050e 0x158413949bf8d9e) (w 0x270e2ad8a0e84e7 0x28ca472c11311c9 0x66456743838706 0x240e2898902938b))) (q (q (w 0x1c323bdc69f0ef5 0x17c425641998332 0x1c3628a88a6895b 0x3112453c4c713b1) (w 0x15b424c49d18d1a 0x168e1c285a28933 0x2d3214ac4b10529 0x11ac23344b18bfa)) (q (w 0x11ae0718a6e88cf 0x91615482450ff1 0x1a72023c5db008d 0x176c4a342a996da) (w 0x1fe607f891c8d3b 0x31ea4a3c4bd04d9 0x176407689e193c2 0x17644f049f38002)))) (q (q (q (w 0x38437849e18002 0x1bc612483d709ae 0x14744fac5490ea5 0x100c63c842b0a6e) (w 0x1ed41058c67100e 0x16d42c882070bc6 0xc1c00085d9018e 0x290462e87a293f3)) (q (w 0xc1c4fc820b1016 0x82e00085d90b1e 0x201c215853713e9 0x10aa3d1c0c71016) (w 0x1bc440587a30a8e 0x9b410e86be8f47 0x12f42ec820b0f46 0x410385e30f6a))) (q (q (w 0x28d2105c5b50b22 0xc84118421d839e 0x21440918865058a 0x42ec8ab503f6) (w 0x82e10e820b011e 0x24241b78a8f0cc1 0x17a430e821d8d2e 0x6c410581fb0d22)) (q (w 0x410385e30f6a 0x2d2a0d8c5b50b22 0x87429b85ff079a 0x16442768549145a) (w 0x187440883f70b6a 0x42ec858f0ba2 0xbd4183420b8d22 0xb042de421d8c26))))) (q (q (q (q (w 0x26940a5837c85eb 0x24cc484414b8d46 0x198410982cd1a76 0x1f0c01580230bc6) (w 0x1d4c1e487b3035a 0x14dc00087510f0e 0x17ec08e402b8d2e 0x84c0318410823b)) (q (w 0x133c1658b3d06e6 0x1417282e70fee 0x111c2b880ed059e 0x34ec22f42e58f06) (w 0xb9441e873d109e 0x135c2f1866101a6 0xac3d981ad0f86 0x1d543c387530f06))) (q (q (w 0x1464197811d0ea2 0x23340c7857f001e 0x106c29d85470a92 0x82c0f486970a6e) (w 0x42ec808f0d22 0x163c2da8591097a 0x14ec466402b8362 0x18ac2018d848417)) (q (w 0xdf61f1850685cb 0x135a208c5550e0d 0xe00180d30792 0xcd644e83350525) (w 0x1f0c33080030e7a 0x1d543a98783035a 0x2f2c5e6445f8f0e 0x178e28c8b468a0f)))) (q (q (q (w 0x5c00a83d11395 0x17641728af30032 0xb96015858f0002 0xf8c1be86850439) (w 0x6c60d884bd05ca 0xb96366869f16ed 0x1f1c0a4c2df0291 0x278440580e11032)) (q (w 0x26dc36988650246 0x21442c780010bb2 0x23c01581b105ca 0x95456f85bc8bd3) (w 0x202c09188650296 0x24dc25e85e9124a 0x214400085d90b1e 0x23c01581b105ca))) (q (q (w 0x52e0d083b88057 0x160a0d8c53b0bc5 0x209a2dec3ad02f2 0x16f42f4c85f0bbe) (w 0x1854619829d057e 0x154c362836f0722 0x1b34346877b0d3e 0x17fe25e85d90b7b)) (q (w 0x14021814908ad 0x10ec4b987f5088e 0x201c26b853701c2 0xe3c063851d1016) (w 0x17fc0c783d707d6 0x6aa1c7c0010056 0x2732383c55519f6 0x133c215836f0a76)))))) (q (q (q (q (q (w 0x1c1c18e88f90fea 0xd9440580010bbe 0x16440c7838f0492 0x926000802b0bfe) (w 0x9243f985190295 0x52e00084bd0bbe 0x14dc4b981b10a0d 0x17fc0a58805116e)) (q (w 0x147401584bd0002 0xc19a82d48297 0x1f0c42f866113e6 0x1d4c3c1820b035a) (w 0x25cc28384470f0e 0x21dc45b86970a6e 0xac2c884bd1166 0x1aba124c14b0a3a))) (q (q (w 0x17f43a88a3d188e 0x324c58542d58c42 0x89219ac837109a 0x16b2112c78305aa) (w 0xb560e9843b11ee 0x1f6416382b31a35 0x1ea43eb438f85aa 0x9040bc838f0857)) (q (w 0xd645f182cb0c16 0x27cc19a822504ae 0x42ef85910bb2 0xcd629d89730a6e) (w 0xe3e1a6860b0595 0x10f216ac72105aa 0x3b426b83d706ca 0x209c0a382d5107a)))) (q (q (q (w 0x82c3268335031e 0xac25e85d90a76 0x412485df08a6 0x23fa21dc51d0296) (w 0x421d843d94a2 0xc7440742498492 0x5c4091876f10a2 0x15540c7814710ca)) (q (w 0x450c814b030a 0x17642de82490056 0x52e01584bd0002 0x1a9a124c3911035) (w 0xd645f1443b858e 0xefc17a885e8b7b 0x18bc183811a85eb 0x212c1df826b03b2))) (q (q (w 0x1b342b082f513e6 0x42ec8805116e 0xbd60a5802b097a 0xafc13283070a45) (w 0x18541358c330c5e 0x177c2ec83bf097a 0xebc64988508bff 0x1fbc432817b0246)) (q (w 0xcac3c5829d058a 0x21441b187208d4f 0x1c43246af8246 0x12b457947078d5e) (w 0x30ca319c2b50c66 0x1a9a39ec615057e 0x20ec40587070c66 0x417a85df0296))))) (q (q (q (q (w 0x18cc2b085fe8c67 0x17fe00082f50296 0xad40fa831d18d1 0x219409186af10a2) (w 0x1b34369883b1016 0x176417a85df0bfe 0x2f8c3ec42f58002 0xcd4112843b06b2)) (q (w 0x12f44f9883f031e 0x14dc4b986ad0056 0x176416a85910a5e 0xcd600082f5087a) (w 0x2ac0a1844b12c1 0x5d40b881ab015a 0xf241b2801d0ede 0x63c07684d707ae))) (q (q (w 0x25cc0a58335107a 0x4742c8852f0a6e 0x14ec34b85d905aa 0x2ae17a8001087a) (w 0x330c278865f0099 0x3bc073826107f6 0x27845f586b3000a 0x1fdc3fa8225099e)) (q (w 0x14ec32684470156 0x14dc4b984bd087a 0xb5408e85910a5e 0xbd434b80010bb2) (w 0x217c4f9884a800b 0x176416a8005100a 0x1617a802b0002 0x201443b89f308bd)))) (q (q (q (w 0x14dc2c8852f1166 0x10aa026c9730d2e 0x89412b835917c6 0x1fcc41b88290a76) (w 0x17a402685df087a 0x25cc0158001000a 0x164417a852f0a6e 0x82c21e8506800b)) (q (w 0x14bc29b8973000a 0x12f400082f50d5a 0xf8c3d38522800b 0xfdc3808b2f1432) (w 0x52c01584ed087a 0x42ef80050a32 0x1425e85e2809b 0x13602680ab8a76))) (q (q (w 0x46c29b84731799 0x13b41fb8b2f07c6 0x140a5852f0156 0x16015804d1166) (w 0x14000818513dd 0x4a41eb89d48057 0xfdc00085d909ae 0x22c559404d89e2)) (q (w 0x17644f2843102f6 0x4aa055c3f713de 0x39e02f842513e2 0xacc06684670071) (w 0x160c55986cd058e 0x12f42ec817902f6 0x2dcc223403993de 0x4ac024841512c6)))))))) (q (q (q (q (q (q (w 0x14bc29b80e70072 0x13407580e50156 0x13bc1e5847b0a76 0x301425e84d309e2) (w 0xe600080050056 0x279c0a08253088d 0x91c5f58119022e 0x279c22385fb0c02)) (q (w 0x2acc163870e8093 0x8c096818f02f6 0x13a407584d707ae 0x30144f784bd0bb2) (w 0x2ae00080050056 0x1a5452481c50cb1 0xefc6d08ab1057e 0x1b341cc868d0ac2))) (q (q (w 0x14dc0248973148e 0x12f42ec80390156 0x30142978c9b13de 0xae00080050056) (w 0x1c041fb81b109d9 0x27bc25e802b14b2 0x31fa015c001000a 0x1a5c2e98beb0c1e)) (q (w 0xe417e87f48073 0x1e0c29d88cd0fee 0x16d425e8973179a 0x14bc40380c70056) (w 0x1bc400288030a6e 0x3962b08a408157 0xac07280ab1015 0x14ec5a340ab8de2)))) (q (q (q (w 0x14bc4b985370a0e 0x146401585b5097a 0x2ff42be40e58d5a 0x1b34327874d07ee) (w 0x146407288bf0c52 0x176426980ab11b2 0xac00284bd0002 0x39620889048157)) (q (w 0xfcc0af83430781 0x185c2378255034e 0x1964195862d01ca 0x12f400085d9058a) (w 0x1ca2072c02b000a 0x196430b81a707e6 0x46e13a8cfc81cf 0x1408d80e70c35))) (q (q (w 0x12f400085d90cb2 0x1b4c162818d0056 0x14dc105850681cf 0x16d425e852f12e6) (w 0x1d3a08dc6ad0056 0x1a5c1658beb06a2 0x9845b0884e8253 0x4a4354861104ba)) (q (w 0x6b43db86610006 0x22b438c87510f06 0x25cc34b853710ba 0x35c02640038a5e) (w 0xf42094c84f01a6 0x5742e780930286 0x1984613858902c6 0x5ec3eb81290af2))))) (q (q (q (q (w 0x187469d834d075a 0x93c63f89090526 0x1f0c01c88250d22 0x209c3a98783031e) (w 0x193400185e1106e 0x25cc29b85070a76 0x42ec852f0d2e 0xac2da8005097a)) (q (w 0x50608d86ad0156 0x12427883f71279 0x16242c984d701d6 0x176429b89730cc2) (w 0x2422024c6970002 0xe463f81291a76 0x14bc3a987830f86 0x1a5c127853712e6))) (q (q (w 0x24241b78c348073 0x12401c85fd023a 0xe629785b50d2e 0x279c20a83db09ad) (w 0xc7416c40498232 0x1a4449e81f70cce 0xfdc07080ed107a 0x111c02484f1009a)) (q (w 0x14ec326803910c2 0x14bc4b985370a0e 0x16d425e80010bb2 0x46c35680ab0056) (w 0x21cc00140398282 0x16d4002811b0072 0x1742001c0ab0056 0x1a2433a89b90512)))) (q (q (q (w 0xe42b086c08073 0x176431486cd04da 0x12601584bd0002 0x48c43286d301c9) (w 0x22fc3b78c3510a2 0xac00280010092 0x312a024c0030156 0x219409188510396)) (q (w 0x22fc15f81fb01ce 0xac00280010bb2 0xe02480030156 0xc31486cd04d5) (w 0x176425e802b0092 0x2d2c33040038002 0xf4c5bf400584a6 0x2b1c451402b87a2))) (q (q (w 0x185c23840499142 0xc42c404d813e 0xfac2d740e590ae 0x26425a40e78bce) (w 0x269404b815e823b 0x32aa091c38906fe 0xfc43cf412981fe 0x52e2618bb28283)) (q (w 0x23fa0d6c47b1281 0x9520d8c47908ee 0x71633e82dd06ba 0x7de2b381891399) (w 0xcda105c5550b01 0x28ec52142258106 0xb5c18e8aa8848f 0xa4e65182f884db)))))) (q (q (q (q (q (w 0x315216ac63b0d95 0x75411c42d9812e 0x1a7c2b386c485eb 0x30241fa8204866b) (w 0xd762f58412866f 0x2efa1c4c6cf16c5 0xb5c4bd43cb8322 0x10562ed8b6487b7)) (q (w 0x210a215cc0909ed 0x2f04096443b89fa 0xa945dc445f824e 0x11de34686f688cf) (w 0x20540e281f90671 0x1b9c424801d0d06 0x11dc4258c2d0fe2 0xdbc140828712b2))) (q (q (w 0x91446b8bab04f2 0x7165eb883f109a 0x2f8408c8bf91095 0x2cc3058b8f0256) (w 0x1d8c31383af15b2 0x714198824306a2 0x5fc2b98b250b7a 0x1f2435688250e6a)) (q (w 0x14d441f852d0f06 0x1cc49441c5909a 0xce44d887d905ba 0x7440a81f9004a) (w 0x20fc08c89e70146 0x26b2121c3990dfe 0x91619288df011a 0x15d429d82430fea)))) (q (q (q (w 0x21342968541088e 0x21144ac8535107e 0x2e3a121c84309fa 0x189c0f88ad90fe2) (w 0x2e41cf82a30e82 0x28c03785bd0122 0x49c61f80f50012 0x15d435682430256)) (q (w 0x34e439787030dda 0x1f2422386fb0dfe 0x20fc29685410f06 0x9143fa884d0a6a) (w 0x209429d8269107a 0x2642184fd108a 0x13040c584211091 0x9ec3ec87f10116))) (q (q (w 0xd4446b82a304fe 0xeb41d4829d06b2 0x17dc41f884d0012 0x15042ba85350a5a) (w 0x13f44228269107a 0x16d4412853b1086 0x203433a8b1c8013 0x14ec00483991096)) (q (w 0x7142234009904a 0x14d4296883f109a 0x11d424e84fd108a 0x209412287f50aee) (w 0x1be42184fd108a 0xc8c048c1930fa9 0x9dc237861a8173 0x16043b388ca81eb))))) (q (q (q (q (w 0x31242c3819b0a26 0xb2a095c5d90da6 0x263a0e2c60f1b2a 0xe3449641f18a86) (w 0x1f2431f8b8e8487 0x9ac34042458f06 0x18a417286c70682 0x1b345d342698d9a)) (q (w 0x144c62986c88663 0x6a60d489808843 0xf72237c7511579 0x2bac5e7845f0eee) (w 0x7fc12a44779246 0x11ee3b783191342 0x10da25ac2c31731 0x2eda1f5c3eb010a))) (q (q (w 0x2246c14437810a 0x34a440a44cf8812 0x31dc018898a89e3 0x90416544f78cf6) (w 0xdec29682a90af3 0x7c45c688c11a2e 0x150c34b817f155e 0x150c34b862486f7)) (q (w 0x21345c687830f92 0x14b434b85b5107e 0x84c412457d8a6a 0x116c398812503e6) (w 0x97c3b284f30086 0xdd40d6881504b6 0xccc1548aa70c12 0x20f441f884d069a)))) (q (q (q (w 0x96e4ac88c102f2 0x98412e81f30425 0x1d843b287370e62 0x1a0c48b41f386ea) (w 0x84c10c81b511ba 0x178449f425f904a 0x1b6c3958611037e 0x16063a287430f56)) (q (w 0x97c0f485eb1499 0x7cc11e8581055e 0x6b42798119024a 0x96c165860b17ae) (w 0x14b429a85331086 0x5f43ec81f11182 0xdec2be85b50a86 0x2bb4412884d107e))) (w 0x7c429685351322 0x16d441f884d16fa 0x12590a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,15100207189),(2,302088200883787141713769283634),(3,140752589430953),(4,631403825276522836960525844520),(5,8302007723402040770693),(7,1777731),(8,3910998008641085620268),(10,119860593524869),(11,119860593524871),(12,119860593524883),(13,657604719426961424),(18,2951623180726640427013),(21,972895726811005060),(22,9445881489759759958185),(25,574469467897412983883866095668),(26,103364831690885),(28,77078282337941882249027756),(30,391835709247488007),(31,139649050722388),(35,3800484196624749502471),(36,69521647351997886754103337),(37,8412530502476195242009),(38,114362968211629),(45,140203236565127),(48,144128933447737351),(54,7248248883),(55,5172460136665238186884233961996320),(56,7674566194725924208775),(57,95119098388615),(71,15504023733),(72,117110941876377),(74,8707822583874506072197),(81,1216014784571498502),(85,123700897292312),(87,828761299429081140),(88,127007888449601),(90,59926940778516),(91,127008962683053),(92,14295769241),(93,2150185501824687082370019671310342),(94,1108009218089877719),(98,7674566190327542120583),(99,548888),(103,8456593494),(106,127005942423684),(110,311992928832496105195600969769),(114,1013427578131185728),(115,9003051565393433100421),(120,9445881521099733975212),(122,15906668685),(141,1013416027553980501),(142,112710680453255),(145,869299742181638289),(146,76775312751992271486222361),(148,134154915848339),(149,1049462421188935732),(151,722987208043732520057752944644),(152,972894630655205523),(153,1148544910921973926),(159,876630),(160,9003074084491283243141),(164,14698053779),(165,8301823051074750234764),(166,1098981675319500948),(167,15101075640),(172,6936754982421592703121),(176,122608164176012),(178,30226281675577079130800132),(179,15503532185),(194,15101075625),(195,127006345150599),(204,15101255825),(209,1153027619828400273),(210,140202833854609),(212,972883634733392017),(213,122057469034656),(214,8523472967),(215,15101075637),(216,8523489359),(217,5704802357),(226,572014334059495469),(227,10773348923201055662084),(228,10773348927599370608644),(240,14899421331),(241,7084360466806133129356),(245,9076843046387410395302),(248,69825498636335),(251,140202430939289),(260,140200685936800),(261,1153045214363582624),(262,4649056922773817245740),(263,8523210791),(270,8449545647194564362408),(272,1143996227424780312),(274,118757994471557),(275,436884899660726280),(278,7121289988698641997972),(279,140199880671404),(287,103366442524819),(288,59927746158624),(289,140203236507841),(290,171520425809788495712718160884921195315244),(291,74357424358942535769800872),(292,9408947465916891103398),(295,67076987822125),(296,828761848916770969),(297,876594),(298,12483674284),(305,5152286701149666038394332562653319),(308,77077581330138034999820340),(309,1153052362061512877),(310,1098977826223325317),(311,1153049061714428077),(313,140202699489376),(322,981897982156111924),(329,68010268689595098570743968),(330,8523409190181498421300),(332,131401304367238),(333,1071953480082833553),(339,14610298719827592028177),(340,38386863166017186210267197),(345,96218610139281),(350,999903581619511438),(357,8523710524),(361,6641516997551970091060),(362,77682892875752679025655998),(364,95118494408840),(369,1044961022799421613),(370,140203236532443),(377,1044962122311327879),(378,70126146975193350909526149),(379,57181383041069),(380,119861197504711),(381,846777897163456660),(382,15503630505),(386,101167217877125),(387,15369609380),(388,123159664312405),(391,12752191654),(395,135252682408117),(397,1182057924753260983506807394971399410128404484),(403,572024227247915055),(404,1031443076219510932),(405,1153052361591488681),(408,140202833854677),(410,1153061708849963198),(411,591805464962388550286618984615),(412,17114218662),(413,864790645398552640),(416,1013429776953016372),(419,123159665344598),(421,84122639843412),(430,1049456374747553926),(431,70126184053338429637779508),(432,17114521793),(433,12685058222),(434,125907236135081),(443,140200081981609),(444,549494684507324453),(445,38387305919405099762327577),(446,134155922612429),(447,12953575596),(448,1148553160883183793),(449,12953444521),(452,9408884439712974512304),(455,15906349183),(456,17114325164),(457,140202632241312),(469,31435871794158843229233184),(472,16040058974),(476,1013430327178821792),(479,140754602934444),(483,80273342496835),(484,32040223973969267557703684),(485,828746454008995975),(487,108311694327940),(488,109411205955716),(489,116008275722372),(490,124804368744580),(492,846772399001305236),(493,118209849499814),(494,1459212463857246217),(495,1459221259950268420),(501,8560320693277115621509),(502,9445602264933595545779),(505,77379812785043339614855344),(506,8560226107788530868359),(510,1468220762757849094),(511,1468229558850871302),(520,140752589643984),(521,1035945575865442438),(522,59380540940356),(523,1099003117943971988),(524,15100879001),(525,74357498236005662736498775),(527,9408911464060658778288),(528,8560320698225253580968),(531,3837377684774584492037),(533,631424985906125165845961572519),(539,8560262142083711967365),(540,127006345175193),(541,118209580269620),(542,572014883949494359),(543,9076662879858434818200),(545,25389877416324768745963524),(547,15053020595190753755202),(549,112709740839044),(551,125908578640005),(552,113809252466820),(554,5839118358),(555,120406322233476),(556,314470321470447065917869735980),(557,12953395335),(559,123615875086324776118198292),(563,35737148137504),(564,1153052362061488304),(565,29139474259987),(566,9002970490153370550413),(567,262470492258846274375257702404),(570,5839134799),(571,1764777632416431791389837694803986),(573,74356538766593364990230663),(574,46731727372293),(575,140204243140801),(577,1112516666678870180),(578,38387453479846891496267846),(581,982950687764323439362701410308),(582,1013428677307252896),(588,1148536116372553888),(594,140202632290476),(596,981899629007347752),(597,77378373709265926932037673),(598,140752857964720),(600,4095636594410358423596),(602,12483698833),(615,972895730367930513),(616,117110136447109),(623,118761551593620),(625,8449590689239293116622),(627,1130537661385842836),(632,67103352950424646647316532),(635,574473397090852727759310225545),(636,38387305941911552959955004),(638,118211795648564),(641,122060287959247),(643,76770553104707838177558604),(656,140203236311206),(657,981897982156013608),(658,968391029953863732),(659,32947139726637319324287042),(661,9076694401757962453124),(664,32039670517597262464794668),(671,119688342092277903713206338),(678,1008875592206417944),(679,436884902009708561),(680,436862909092601864),(686,1112492474403037332),(695,122060220809414),(700,571992890830856224),(701,2804215876716876439558),(707,963886880570277940),(710,8302012213254752632884),(714,17114603742),(715,67076786135059),(716,32947139744644019507281964),(717,1031448573777354885),(719,15503605935),(721,14899749018),(723,122060220809369),(726,1062977070777794724),(729,1071984270166614182),(732,21103969156960153774326526741991374892),(733,120407261872268),(734,35737148006417),(735,9445602261634255274137),(739,262474421489161483201370275844),(740,12819341489),(741,468422192754098183),(745,4685932398172464201781),(746,1148545463832068262),(747,609136323133165828765366542398),(750,486445391383175204),(753,123709957996697),(764,14429618323),(769,1044958823105216708),(770,123616465476724470424158212),(771,77077581330118790996132006),(776,1639370194458083372),(786,13503588686185123004494),(787,1648386740299874350),(795,1148545463832322223),(796,1144045712428351662),(805,7121298997547969659040),(813,98966851551284),(845,67076786397203),(846,144296839433610434885571216589253932892164),(856,436884902144024601),(861,8265100695865148883040),(863,140203236565158),(875,1751936540138848260),(876,122058542678163),(878,1787965337157812228),(879,9445804950009255690412),(880,1108007568553853107),(881,1823994134176776196),(882,67623992074276),(883,1842008532686258180),(884,1107991623152033961),(885,144297005627654915935194551739055584886788),(887,262473513614020486333089488900),(889,14905446628856040955950),(890,8264952076524132671509),(892,30225949706237499448532996),(894,3318031),(897,3252501),(898,123615875086315979421130761),(900,127558852378790),(901,11678351515),(902,123709353566344),(904,1153027620096901289),(905,1841985443277717510),(906,797194311400980488),(907,105015374389413),(909,557140121104910811824118710312),(910,436871705521209361),(911,3350817),(912,125906699329705),(913,3252517),(914,436871705521192977),(921,1126026913053556908),(922,3350823),(923,1769972931565568044),(924,1787960941393371154),(925,1783483730447679532),(926,9445777926762022674601),(927,1819512527466643500),(928,1842030525603495980),(931,139653010145365),(932,140203706294494),(933,9445881513400602067119),(936,14352044320389790793794),(937,14499618272979467206722),(939,101165808427141),(940,108312969494662),(941,828750302635262087),(942,1008890439170834528),(943,118760209064072),(947,1013428677173059744),(948,837762450564874376),(949,436884902143926289),(950,116008745582729),(951,1564844),(952,3252549),(953,1026917481862799460),(954,3318085),(956,129756332400773),(958,3252551),(959,3318087),(961,14942340130748496445506),(962,135802438254779),(963,14610298737421724516418),(964,127008022667411),(965,140753461649553),(966,122060220711059),(968,3837377657284981891077),(969,67074571878445),(970,3318097),(971,32040076400019976550449218),(972,3318109),(974,130857387729111),(975,1099008066954502340),(976,135254225887385),(978,3318111),(979,140202833805519),(980,14899576977),(982,80273342496875),(983,756685010740740136),(984,1026900988382969956),(988,954843394345042004),(990,584377824726676274136057512110),(992,864771401797632064),(995,1143994578694602878),(997,4021858608821228085286),(998,963850593599782998),(999,1035908187637710950),(1000,684627416702812184),(1007,15503655084),(1014,8486502177488550289568),(1016,60480052568102),(1020,118761551667347),(1021,1008886589873487968),(1028,118209849376915),(1033,1148545463630962895),(1034,810728206269186100),(1035,38085074311360362433593388),(1036,125909182128261),(1038,8449568166842706763911),(1039,1044961022799421573),(1040,125908511531215),(1041,13429801697795119874107),(1045,58830784634918),(1052,1148544363917623464),(1056,3984965149811403989012),(1066,7268503610982702424105),(1073,7248289851),(1076,3837377668281373466665),(1078,815235105438089240),(1080,2150098844208105591415719610859524),(1082,2150098844208105591415721020260358),(1084,59380540940324),(1086,468430992672546863),(1087,604183654732200676539210301577),(1088,1108019661101244564),(1090,117110337642629),(1096,17114652897),(1107,137453853434069),(1109,126459138875433),(1111,6577414194),(1114,1026943871617933408),(1117,1153061709118496958),(1118,56631359103055),(1120,8523595838),(1121,972861641279045684),(1122,119688342114800850189107244),(1123,382838957635182617),(1124,1098984424098644121),(1125,1013432525396541492),(1126,123709957996737),(1127,846776246486589580),(1128,15101255887),(1129,140200685912217),(1130,9408884439711028183209),(1131,262470492037476332793191841836),(1132,1026913084218613784),(1133,495453140528439366),(1134,1026919682362122292),(1136,1031425481885646996),(1137,262472306053458114634320543810),(1138,117107988676660),(1139,38387896273771601955930159),(1140,1153061707843354796),(1141,119307280056404),(1142,119307280056406),(1143,17114267814),(1144,981901280825409620),(1145,17114267826),(1146,977386682524008512),(1148,101709120864280),(1149,140750441799833),(1150,7674638256168252833927),(1151,8523726942),(1152,135254628827351),(1153,1099002018432434381),(1155,936844940499099784),(1156,8523726910),(1157,135255434215631),(1158,122060287959175),(1159,1035953273654026336),(1160,6789176495438848925732),(1161,104463940657294),(1162,2576168108166656024956687278940204),(1164,101165338624136),(1165,436900846203306001),(1166,118761551667348),(1167,292756517445337105),(1168,9408843893572164190248),(1169,391835709717291015),(1170,17181712537),(1171,9408668237784204836896),(1172,1148555358832640172),(1173,29140413947945),(1175,972895730301075622),(1176,118210855846020),(1178,9445881489759491457177),(1179,127558852821167),(1180,140200484733106),(1181,104465954054279),(1185,9445804950009323200717),(1186,140202162692249),(1187,1148545463832289456),(1188,14499438108649850052614),(1189,887310292400414868),(1190,101715093651496),(1191,140203236368577),(1192,122602056712224),(1193,118761685926023),(1194,1044958823105200264),(1195,14094074003),(1196,1745043),(1197,1148555359906676908),(1198,1071984270166769830),(1199,104465954103465),(1200,981897982156210240),(1202,468430992873914404),(1203,959382182706978950),(1204,123709555400902),(1205,69825498669118),(1206,14161477798),(1207,855771900131041422),(1208,32040297616812779986280454),(1209,8523538511),(1210,137453853434003),(1211,32040297760945562395926534),(1212,140200484683942),(1214,869295894495019144),(1215,972865490711117969),(1217,972878685320454277),(1218,7822068051783042080809),(1219,5152286701149666042906179533938824),(1220,76775054650753708889211022),(1221,1044961022799683748),(1222,1044953875101622408),(1223,8523595823),(1224,274854729019115366590001463342),(1225,743151116342337574),(1226,38387896237737305700835372),(1227,2150190453584585897409895756611588),(1228,15905800252),(1229,127006546428057),(1230,140204176105638),(1231,554002134774620196),(1232,9076725930254493024400),(1233,69825498636358),(1234,12953559214),(1235,9224471042172615540923),(1236,3959857188),(1237,3837377660034230853670),(1239,572024229798355023),(1240,16845881510),(1241,140750441873568),(1242,77380034150470326601253037),(1243,127558852821127),(1244,140204578291884),(1245,35737685065760),(1246,10805075984),(1247,17114456257),(1248,61662153550824909875314820),(1249,15101255893),(1250,123708951216273),(1251,1071984268622536753),(1252,140200082030764),(1253,140203236565190),(1254,122060489080992),(1255,292756517445353489),(1256,140203303690433),(1257,959367887847833774),(1259,864795044452089920),(1260,137453853434066),(1261,17114554578),(1262,9002839869819446468756),(1263,382835108740366361),(1265,140200686010521),(1267,15089828501747556081668),(1268,127008023134361),(1269,9408965512754617868478),(1270,1148553160883396798),(1271,126459139391593),(1275,106115489759372),(1277,238708374114467845),(1278,117110606135443),(1279,7674638263316085088398),(1280,7674624745369370738828),(1281,1035951070872674400),(1282,9371909852130196578344),(1283,1148553160883421371),(1284,120409141018772),(1285,118759605084308),(1286,999887088206897294),(1288,15503909077),(1289,113260906021007),(1290,1035920283473354776),(1293,140199880695953),(1294,7248240693),(1295,65289853040595266313822249),(1297,9002984003701568995476),(1299,123709555335328),(1300,846771848440086673),(1301,15235268792),(1302,69826371084375),(1303,118761685827731),(1304,468396903785209861),(1307,1107991623554678956),(1308,495453140528439334),(1310,314470321470415540720478142508),(1311,15101255888),(1313,1035943925121351814),(1314,554003234286264358),(1315,1144040764491153513),(1316,1035953270701236276),(1321,1126004373065261234),(1322,1148524020201046182),(1324,1035953268822188056),(1325,9076843046387410083975),(1326,7969952822025031950489),(1328,468400752277233669),(1329,1148541614534877382),(1330,140203236565207),(1331,124809201172684),(1332,1107986675349397639),(1333,127005942497415),(1334,9261364533069014925476),(1336,936845490254913671),(1337,8449437547608159715461),(1338,9445881521099733713007),(1339,51682885181447),(1340,135252279730351),(1341,1153052360450637933),(1343,12349390911),(1344,122058140147872),(1345,122106193731489567527501856),(1346,140200082055340),(1347,846767450393575557),(1348,68009936495060140531450004),(1350,17114341557),(1352,1153027620231151761),(1353,1040455223477338247),(1354,532369834048249402894339637383),(1357,9445881518900173586611),(1358,12953518246),(1359,571992889958408224),(1360,486444288650321940),(1361,17114267829),(1362,17114243225),(1365,292763115857453076),(1366,1040453574210543748),(1367,69823350923296),(1368,135252682383529),(1370,140203236565161),(1371,454896551270432809),(1372,8560257638483614703761),(1373,999912929481719953),(1375,972883633122779284),(1376,752158315597078564),(1377,752191854459879465),(1378,36876259347876401184653356),(1379,463926291520200745),(1380,7822234720708013883476),(1381,3173137230899041058820),(1382,1026940575633997924),(1384,127008962683044),(1385,968371786755506323),(1386,968373436022988947),(1387,14429888659),(1388,7248248891),(1389,1819523526139953198),(1391,12953534641),(1392,140203236507863),(1395,31435797993665150559920133),(1396,14430150837),(1397,3099395315889445421062),(1399,1040435979876712614),(1400,4021858607171692167176),(1402,67405289081771745413832844),(1403,936845490254913669),(1404,140200686092464),(1405,140203236270257),(1406,32989308690452),(1407,135252883783861),(1409,3837386660635610390535),(1410,10805051408),(1411,135254830145749),(1412,17114521813),(1413,876604),(1417,118761685901510),(1418,69827176046639),(1419,8560329674632410701911),(1420,81915763957768),(1421,1098981675319459988),(1422,1148555359436914878),(1423,1107994922492248199),(1424,32038895664264827327799312),(1425,436884902144081945),(1426,32039854998555396720312336),(1428,25389877416323669033009156),(1429,1071983716719779985),(1430,117112082825397),(1432,122106193731489567527477280),(1433,140202632470741),(1435,72241878047170970334658756),(1437,1126021966459404435),(1438,14905446628855839596585),(1439,106115020226720),(1440,932341890627543180),(1441,69825095983126),(1442,15101264079),(1447,127008492937429),(1448,12885778485),(1449,3837215523848763613189),(1451,382828510462550021),(1453,257522056647699677509469937670),(1454,3837386691975785865248),(1455,1837514832556367876),(1458,486445941273698372),(1459,9445881489759759892649),(1460,57181383270436),(1461,118210252128422),(1463,69825297129531),(1466,123709689569415),(1469,9408911461862038323398),(1470,69826371133527),(1472,47833453633555),(1474,1044943978355630216),(1475,59930162118693),(1476,981900731069595794),(1477,117661972045910),(1478,572024229395554336),(1479,269902968788186869195566759980),(1480,122601385541654),(1481,4058752127206894723113),(1482,1098995417805430932),(1483,571992890025566240),(1485,140200686092337),(1486,981902380337037398),(1487,14295769269),(1488,9408947493957323702462),(1489,21103644601263457654040081686669410348),(1490,1108019660899688596),(1494,633902378211985201893505482950),(1496,1004420928631717972),(1498,7674638260566366494760),(1501,127008492945623),(1502,32040113252972428654034960),(1506,238713322386694149),(1507,1076417492459233318),(1508,572010484829118496),(1510,32040297778966558713430092),(1511,25390246427772384673071110),(1512,923341288442593425),(1513,9445881521099733713071),(1514,936844940499099788),(1515,51682885181459),(1516,3837386693622905561120),(1517,4021840609817492029444),(1518,1013431976244936864),(1519,14295793817),(1523,628941247698933842577433174152),(1524,1148553160413692102),(1525,67077457584181),(1526,125908376821908),(1527,15089733919008555704326),(1529,8449568166842102784136),(1530,1153045214162182304),(1531,1035950524204638342),(1534,14965989446),(1535,1031448573777354916),(1538,1035953271506542656),(1539,104465954103431),(1541,8043730788922128744582),(1542,124807321821349),(1543,15101239489),(1545,1013402285940146216),(1546,468430990323638319),(1547,17114554581),(1548,7674638263316085088392),(1549,986405429537317012),(1550,7859159753297432559769),(1552,1026937823028871192),(1553,463926292795170823),(1554,1044953874766004359),(1557,14631444613),(1558,463922444504342535),(1559,123709488275637),(1563,1031425481885761669),(1565,1153061707440644256),(1566,9408965512754617770174),(1567,17593863946245),(1569,46733808017433),(1571,2576128491667288936085707815362606),(1572,15101255873),(1574,1153061707239112879),(1575,88859885128367218314510342),(1576,140752589668567),(1577,14497259653),(1578,779210706197250184),(1580,15053020599039044452418),(1581,963875880353570880),(1582,1148545463832297679),(1583,1013423728363954336),(1584,55529833930793),(1585,69825498636355),(1587,127008962560169),(1589,73751264213560904129347645),(1590,12953477297),(1591,1153061707440578750),(1594,1031443076219551892),(1595,70126147096801536703266948),(1596,981897982155882520),(1597,8560320682272401825812),(1598,604183655912805809705442287764),(1599,14905541226988472623148),(1600,972878685320454279),(1601,959366238378950809),(1602,2150170653798176453410861072367660),(1603,1062977070777933988),(1605,8214690355266334754818245924167701),(1606,118210453455014),(1607,123709488152729),(1608,9445881507353825247377),(1611,14942245541958624911366),(1612,1044953874698895496),(1615,15101255815),(1616,1013428675763445908),(1617,1013431976446238880),(1619,7896021699202881994838),(1622,1153052362330136784),(1623,936836693155217543),(1627,1153061706366836926),(1628,20272877106370138091793196425368715270),(1629,1071984270166909094),(1630,123709958062288),(1631,1108007568822436055),(1632,123707407409300),(1633,35737685082148),(1635,7600927857560291246223),(1636,923334691372802184),(1637,981897982155816976),(1638,828750302635262097),(1642,135252279607443),(1644,1013431976379072665),(1645,140204511707358),(1646,1153045214564819104),(1654,855787843787800717),(1657,1108009218291196114),(1658,123709958054086),(1659,436900846270357521),(1660,12349464742),(1661,12349464745),(1663,3468379737510098706453),(1664,125908377288852),(1665,2576128491667288936085707345477676),(1668,1153045213960863904),(1669,140752589594784),(1670,124808865546388),(1672,137451705696443),(1673,436884902009765913),(1674,56631627399206),(1675,53332622811168),(1676,8412679160296561352741),(1678,1071984268623061157),(1679,32038674249289998237229062),(1680,1008926177124515936),(1681,262470492037476332790507159556),(1683,122060287959250),(1685,135252078354585),(1688,8707908163811694452869),(1692,119687567288493311217205314),(1696,14295441541),(1700,69825498636350),(1710,1112492474403037317),(1711,972878685320454291),(1715,1099008066820260036),(1718,1107989974287269927),(1720,9445881521099197178046),(1723,609138438975003871654756229207),(1724,123707407409288),(1742,135251876954175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0c22e88a70509 0x14ec0c2883d18fe 0x23fc51686b704ae 0x7ac30e862b04aa) (w 0x19e433e82dd0b66 0x1a5c348883f109a 0x210c0fd85ed12e6 0x367435b41eb8006)) (q (w 0x17b434885d10c3a 0xd045ee41f383f6 0x19d433d818f13b2 0x265429d81eb03e6) (w 0x210c4b98849049e 0x1a5c2da883d0006 0x96c2c781f284b7 0x6160c281eb0d2e))) (q (q (w 0x7ae0018c0f1085 0x25c50041f3908e 0x14ec127899484b7 0x63c210857f1092) (w 0x17ac25e85130d2e 0x16d40c281f3107a 0x211c4b980031086 0x211a092c851024a)) (q (w 0x14cc42141858a66 0xca12fc4fd03e7 0x143414a8a2f121a 0xca157c25f108e) (w 0x6142868295145e 0x23fc30e895d0406 0x101c2f582af0a76 0x49442284fd1086)))) (q (q (q (w 0x155c66c403390a2 0x19a40a04125881a 0x156c3098d27155a 0x143c05e8125050a) (w 0x211c34880330fea 0x113c52d8814824b 0x14542c788c303c2 0x1fd434885e51086)) (q (w 0x61c40a41418066 0xdbc08580fb0cfe 0x1554460832909c6 0x50429d88cb0abe) (w 0xc421851510a2 0x2052085c0330fea 0x260c18780fb0406 0xc8c28a83851942))) (q (q (w 0x49408588448283 0x2c441e410b908e 0x1fd40ca8141024b 0x2eea0a0c8470066) (w 0x16340a085870ab6 0x1fd4423810b11ba 0x2052085c2070066 0x1e24112867b05e6)) (q (w 0x1fd40c489e90bd6 0x106a0a0c5870066 0x1e2414ac8450a86 0x163c11289b7102a) (w 0x6240a085d911ba 0x81c01987f50d22 0xa520a0c10b10a2 0x1a442c785e70a22))))) (q (q (q (q (w 0x42c42880330fea 0x14442c342958282 0x1fd40a0829511ba 0x20520a0c2070066) (w 0xc3c16f8203110a 0x1a44460836f0626 0x149408588450a86 0x1fd419188510282)) (q (w 0x1fd40a081250066 0x59c3fa410b8066 0xce08588250066 0x7ec01982df0671) (w 0x26dc33e83388217 0x49601981fb0bde 0x20540e680850ed1 0x7ec126810b024a))) (q (q (w 0x17bc46a89788217 0xcc085839103f6 0x2dec33e80ae8217 0xe7419786290d5a) (w 0x49608580330bd6 0x5fc29d8269108d 0x50608c892309e6 0x24c03f8c5503c5)) (q (w 0x1f644ac818b102a 0x20fc59488e5123e 0x17841ce80010b0e 0x59e0858825108a) (w 0x205410b82df1ad9 0x59c00e8069037e 0xfdc2058b810282 0x1fd419785eb024a)))) (q (q (q (w 0x17841ce80330d22 0x4960858845104a 0x20942f080b10b0d 0x1b2a085c1250216) (w 0x2742092c67717fa 0x42c41e81418bd6 0x250c142410b8066 0x59e31482e50d9a)) (q (w 0x6fe12a89b9134d 0x18dc2c780b70d06 0x211c09281f30bce 0x18a44e5816707ee) (w 0xcc34885e718ba 0x42c424858f108a 0x2b842ac81848217 0x1b2a0b3c8430066))) (q (q (w 0x42a0f1c5050b9a 0x42c21d84d302ce 0xa4a019c0330732 0x143c0ca8c8f017a) (w 0x134c2c38693030a 0x42c2ad81848217 0x612085c4d30b0e 0x42c2ef88250832)) (q (w 0x211a085c0331096 0x20fc426800306f6 0x327c1f584f082cf 0x211c2ad84bd0a1a) (w 0x1fd40b388450a66 0x209452485d90216 0x59e019884b0bbe 0x1b342b0873d077d)))))) (q (q (q (q (q (w 0x20940b38851030a 0x212c2ec85df1492 0x33cc2c341678066 0x91a0c2c84709a6) (w 0x7ce33f8693065e 0xbe42fb84371029 0xcc27a81f3193e 0x161c2658341099a)) (q (w 0x156c0c28cf509a6 0x1a4c085839d108e 0x14cc26981670b0e 0x59e0c78bdc8217) (w 0x11ea0c2c8c10a76 0xf8408e866b009a 0x123440a88cb1206 0x25640c78c5317ba))) (q (q (w 0x144c25e818506de 0xb4a0f9c10b1086 0x210c28b88c3044a 0x1fd4123c9590312) (w 0x2114426883f06f6 0x9a6085884309fa 0x12f448188cb17b9 0x211c0f98663031e)) (q (w 0x7ce085884304d2 0x210a149c51318a5 0x1fd40858247848e 0x21245e38cda852b) (w 0x2bc0f48d010cf2 0x117c197843f01c2 0x47c346883f040e 0xe641ce884b02fe)))) (q (q (q (w 0xcc14a8b09108a 0x42c42181f310a2 0x15cc2238009055f 0x150441f884d0a6a) (w 0x214458488450a7a 0x211c085884303e6 0x177c2b9800885a7 0x42c019884b05a6)) (q (w 0x2642381f310a2 0x177c1578475088d 0x345c2bb852d00de 0x5fc41f884d0012) (w 0xa5458488451096 0x7cc4288033108e 0x28e2004c10b1086 0x21243c18bd915b6))) (q (q (w 0x10fc10e847503d2 0x213403782070bbe 0xe64346839d107e 0x345c4288b09108a) (w 0x212c2bb849d0a5a 0x42c42183e10066 0x14ec2b68567050a 0xa540bf811f0012)) (q (w 0x260f98851108e 0x214408583311085 0x21442b0800903e6 0x1c32004c00903e6) (w 0x210c00484c90eda 0xcbc521406f8216 0x25b20f9c013010a 0x205403d8053065e))))) (q (q (q (q (w 0x13241ce803303e6 0x1bc08588430012 0x21443d3828483e7 0xdbc217818507c2) (w 0xe7419783130a56 0x144c037867f0ce2 0x132440a8b7503e6 0x42c4218009098e)) (q (w 0x6141cc885080df 0x1bc0fc831906de 0x19fc338881516ea 0x210c00484c70992) (w 0x210c2898c530216 0x12cc142406f8216 0x336c114856d0862 0x131c33f867711e6))) (q (q (w 0x7e440a808507d2 0x42c42180090992 0x1bc423826910a2 0x345451c83f70c3a) (w 0x20542cd88491492 0xcc42581e903f2 0x210c00484c90cf6 0xce442841858216)) (q (w 0x211c004867f04d2 0x2ba0c2c18500de 0xe741238269065e 0x61408580090cfe) (w 0x2fca004c06f108e 0x10aa037c4c10116 0x2432d40af8cf2 0xb242608a708217)))) (q (q (q (w 0xf9c63b8d00830b 0x9c4b288490be2 0x5f4392847701c2 0x20942ef81850fb2) (w 0x20fc00e881508b6 0x2441e80331096 0x1fd442189590a6a 0x13b20f9c533048e)) (q (w 0x21345eb81f30b8e 0x14d408580331096 0x14cc12387f50a5a 0x2144346847e8217) (w 0x20f4085853b0a86 0x97c422410b8012 0x26e466d410b8216 0x8a604282f483e7))) (q (q (w 0x211c00481eb1079 0xcc1af41eb8216 0x2441e810b108e 0x211c004883d0256) (w 0x1c41240338216 0x2441e86d30956 0x7ac42280330876 0xc4a003c10b108e)) (q (w 0x2619183c318da 0x2ca2019c4751649 0xa4237410b9462 0x4ae31487488053) (w 0x7ae33486711749 0x1ec4263833f01bd 0x29c0528acd04aa 0x2b32123c16d0152))))))) (q (q (q (q (q (q (w 0x91a12fcc170ada 0x62c04b809302ae 0x2b320aac09902aa 0x2b320abc5550abe) (w 0x552123c5690aca 0x126a0aac0970ede 0xa5c02e80c18182 0x5c0ba840f051e)) (q (w 0x27f40ae87b1028e 0x29c0aa80930316 0x302123c099048e 0x121c065405580aa) (w 0xa5c145805500ba 0x51c00b8175051e 0x62c4fe815d0f62 0x29c0aa80930132))) (q (q (w 0x62c145826280ab 0x2fc029829a80bb 0x2fc02e80ca817f 0x55c12f8247014e) (w 0x28245668489092a 0x15404c818b02aa 0x1544ac87b080ab 0x1dbc0b640558126)) (q (w 0x25c02a8255028a 0x5545048acd0152 0x5b202ac0990316 0x1ec405281530316) (w 0x1dbc049805501fe 0x14cc4504055812e 0x154445815700bb 0x1a8c4ba40558132)))) (q (q (q (w 0x29456682550f62 0x26404b80a9014e 0x62c0ba80550126 0x15604b876f00aa) (w 0x29c12a834513b1 0x16e45f540bf82d6 0x217429b8873115a 0x2cec09188b10d2a)) (q (w 0x147405f825713b6 0xdbc0a1818b159a 0x222c06d816b0152 0x2fe07e800701fe) (w 0x95413a842508e1 0x15fc2e4833d019a 0x2fc02e84b902be 0x1540c580ff1116))) (q (q (w 0x56c0b580a70286 0x1760a180550316 0x89c45084b902ad 0x217406180c900be) (w 0x200c0af81230b92 0x5bc0ad80e101ee 0x50c02a818b00ba 0x156c001889680bb)) (q (w 0x3fc44585331142 0x1540c5817102b6 0x320a02ac05d0286 0xecc1f9405d85ae) (w 0x3062aa89d8817f 0x50c583867315a5 0x118c5ed40c381fe 0x1aa442a84de81b7))))) (q (q (q (q (w 0x1a2c2b18cbe8247 0x55e202842c82ab 0x89e2238d391235 0x91e0b8849702d9) (w 0x9ba12fc3ed0625 0x17ac05f42638582 0x21e4070888d02c6 0x20b444581bd1542)) (q (w 0x20bc5508896817f 0x1b4c05f800301da 0x87430580bf834e 0x12f4190809d0ef2) (w 0x53c1708c4907ca 0x1ff405587fe84d3 0x25541ae800a8157 0x112400985190106))) (q (q (w 0x6bc003400b87ca 0x312400580ab04d2 0xc449400b981e 0x157c46641af913e) (w 0x1b4c208801504d3 0x23c2005c4bd0016 0xa16369841104d2 0xa1400182691739)) (q (w 0x9a625e86d30822 0xa165ce800311e1 0x9a2145c053061d 0x2472134cc49181e) (w 0xc446428f8a26 0xc844be42959132 0x98c1bb8638852f 0x17dc06a83830656)))) (q (q (q (w 0x11243698321058a 0x182c07a80be81ab 0xf044d286310caa 0x2a3400381a7029e) (w 0x1b4c25684bd070e 0xb044cd8204817f 0x320447d83c3061e 0x35436985190646)) (q (w 0x195207ac19b070a 0x160c305853b0762 0xf040d7834d0596 0x2fe25e86d3017e) (w 0x2b7c4d287851341 0x2ac05f82b70592 0x3541c2819b01ea 0x9a46248c0f0892))) (q (q (w 0x1e84003400b8016 0x151431188fe817f 0x3d613082f081ab 0x2bfa0d3c35b0596) (w 0x2cfa131cadf0f0a 0xe141b38263031a 0x208c1ba4263800e 0x1c94231857a84d3)) (q (w 0x1f8c5638b030bba 0x20bc44b8d190ffe 0xabe29a84588537 0xb4e54f86f31661) (w 0x2faa17ac5671399 0x384091432b8cba 0x10c05d41239082 0xcfe1ac8740867b)))))) (q (q (q (q (q (w 0x1a195c32b05d9 0xd8c0b1404b8096 0xd1608988808683 0x13ba1aec10f1591) (w 0x131c270435f8a7a 0x1c60c8807086ef 0x5ca1bdc99f17d5 0x5620b9c0a70736)) (q (w 0x50c0b9822f06c6 0xacc31c415981fa 0x5e40be87db0f16 0xace1b3800682e7) (w 0x82c3b38bf50a45 0x1fe21b3c39d1826 0x2cb400343838a12 0x1ebc0a182468737))) (q (q (w 0x247411280790a46 0xec60838517026e 0x1b0c30586950d55 0xd344d286310caa) (w 0xf9616486cf1522 0x5f45738b5d1a45 0x20cc4f78c2d0b16 0x87441a8bd70fae)) (q (w 0x253c1f088f907ca 0x305c29189b30966 0x20dc41489bf031a 0x14b41c3868d073a) (w 0x20b45cf80070a6a 0x11fa1f2c6cf0a66 0xf9634683e50a76 0x28bc1c1815505f1)))) (q (q (q (w 0x14244a98c530f5e 0x20b41f2882f098a 0x15b449041558a66 0xe0e56f8af885f3) (w 0x20ea1f2c56d1575 0x30ec417415582aa 0x12f4684882d0006 0xfae30a87bc87d3)) (q (w 0x20c43688c1307d1 0x5561ce883b02aa 0x46c416851306cd 0x31243698155105e) (w 0xfa6299882c8237 0x27ba1f6c11b1062 0xfb61f68821169e 0x176c3b087b704d1))) (q (q (w 0x14b44c887530ea2 0x23040f88b7d1a2e 0x2a415e8bb484d3 0x5e40be87d70592) (w 0x2814460836f04d2 0x20a43f983ed105e 0x20c4356839d106e 0x129c23981550236)) (q (w 0xdbc0c983b0857b 0xaf4229882d1182 0x20c40aa86ad140a 0x46c41885330236) (w 0xfb4288850287db 0xfb62b482bd857a 0x91c16481431769 0xdbc0bc817d0fae))))) (q (q (q (q (w 0x20dc41488c104d2 0x14ec2538473073a 0x5541f6882f057a 0xec2134c11b1062) (w 0xfb646083b186de 0x14cc0c98155105a 0xaf429d82690fe6 0x9a6229811b1062)) (q (w 0xaf620085111625 0x9a61348001105e 0xfb21f9c4011625 0x145c0c983f3140a) (w 0x20c43568269105a 0x9a622981550236 0x98c41181c31351 0x1edc61683750dce))) (q (q (w 0x1d4422389910ec2 0xe7441b88290ea6 0x150c29a88c117ae 0x14b40aa81f116fa) (w 0x314c48687ae87db 0x15a41f485090186 0x9a43f983ed105e 0x30e08d883108e6)) (q (w 0x20c2134c5eb1975 0x100608d83f38a66 0x5f43eb82c91769 0x12cc1f08bdf0fe6) (w 0x1004416811b1062 0x5f40c287d6881b 0x41c08887f30f5e 0x27f420685231412)))) (q (q (q (w 0x20b4061811b1062 0x1fca207c18d0802 0x13043eb817d0122 0x182c3288653076a) (w 0xd344d286ab056e 0x20d430e85eb081e 0x15144d78b8d11fe 0x55434b8401105a)) (q (w 0x1eba048c11b1062 0x19ac03c814701be 0x2e5409b85230cd2 0x35045ef810707c2) (w 0x19ac06f43b58a2e 0x28206fc0ff0252 0x63450485bb06d2 0x254c41740a1889a))) (q (q (w 0x4b4093806713ce 0x1f5c0be80a101c2 0x51c06f87af030a 0x14b40488447098e) (w 0x1fcc41b85351052 0x46c418818d076a 0x2860618401105a 0x10bc02c84091311)) (q (w 0x3841bf812d00be 0x2474026840d0f5e 0x148c25983e10ff2 0x1fcc0aa86ad0142) (w 0x20b408d818d076a 0x20ba02cc0c30802 0x314c02c40a187da 0xed43f980a10a12)))))))) (q (q (q (q (q (q (q (w 0x46c418818d0122 0x166200882d0186 0x2464168001105d 0x2faa050c57918fd) (w 0x1fca061c3570dca 0x16428b882702fe 0x20c425e841e81bf 0x11e430e84810aee)) (q (w 0x20dc414824511b6 0x1a6a08dc60b0d5a 0xfe42e388d70d32 0xa744b281c30236) (w 0xebc307860d0756 0x20d44f7858b082a 0xd5c41988371052 0x9162f589468237))) (q (q (w 0x1a1b4cc2f000d 0x209c1ab83ed8226 0x1026001882e8803 0x19c3eb84a91769) (w 0x312033c8290dba 0x2cc3eb80990316 0x19c69c8577093a 0x117441b8829053a)) (q (w 0x17c08b8043089a 0x2ce082800680cf 0xd02082c2db000d 0x2943d741138226) (w 0x99c13a89ff012a 0x50c0a289a506da 0x25604c815b02c6 0x44407f8caf0f5d)))) (q (q (q (w 0x25604c8bd5012a 0xcd2133c66514d9 0x96437242db8732 0xd5412083af17d6) (w 0x96605289fe8483 0x1a1a0c36b000d 0x72c00341d783ae 0xd5646480068397)) (q (w 0x1a180c301000d 0xc5c0034305860a 0xbfe17f8006862f 0x1a086c10d000d) (w 0xbec00343038606 0xdae467800685f7 0x1a087c10f000d 0x3e400340fd81fa))) (q (q (w 0x406080800681f3 0x1a084c109000d 0x1a1c0034115822a 0x1036342800686db) (w 0x1a0e8c1d1000d 0xc7c003431d863a 0xb5e16b8006863f 0x1a0e9c1d3000d)) (q (w 0x77400341d983b2 0xcbe170832e83bb 0x7920efc2e103bd 0xb840f341e585c2) (w 0x103e440800683cf 0x1a208c9d7000d 0x2a34003436386c6 0x106e55280068833))))) (q (q (q (q (w 0x1a20fca5d000d 0x2a14003442193ba 0x10ae53c8006884b 0x1a217ca73000d) (w 0x21fc003443795ae 0x112658d80068877 0x1a226c9d3000d 0x2ba400344539546)) (q (w 0x11be544800688b3 0x1a23bcad5000d 0x31f40034479986e 0x121e1708c7688f7) (w 0x1a244c8e1000d 0x259c00344959436 0x5360a68006892f 0x1a254c4d1000d))) (q (q (w 0x34ac00344ab9aba 0x134655880068997 0x1bd219dc33b000d 0x21b400344e385c2) (w 0xbf617e800689e3 0x1a117c22f000d 0x1c84003423f847e 0x13f62ae800689eb)) (q (w 0x1a128c251000d 0x31ac0034503903e 0x10e621c80068a0b 0x1a116c22d000d) (w 0x4c40034525983a 0x14f660d80068263 0x1a10ec2e10439 0x23c00342e385c6)))) (q (q (q (w 0xf6e1ed8006811f 0x1a27bc2e109ed 0x174003426d84da 0x155e653800680bb) (w 0x1a1a2c345000d 0xd7400341eb83d6 0x5660ac800686bb 0x252003c113000d)) (q (w 0x8c26b409585c2 0x39e2c780e68047 0x1adc460848111c5 0x11f417841138d2e) (w 0xecc3a540ef81de 0x29ec16542e1934a 0x22521d9c34d0766 0x28a4117447d8016))) (q (q (w 0xd4419f455d86c6 0x158e18f8316867f 0x149a2b9c6cd1921 0x33722bcc2cb0a3e) (w 0x1e4c681457b831e 0x11fa2bec6971182 0x2e3a2c0c8931762 0x1aac4d785350a5a)) (q (w 0x97416545838d2e 0x161e0db835b042a 0xc022c6c08f0095 0x2bc22c9c6630ce6) (w 0x184c6b345b3836e 0x144409b45b987c6 0x3dc22545bb80f2 0x1b3c5b345cd8206)))))) (q (q (q (q (q (w 0x9c40ef45e7858a 0x17be23286108bd3 0x2e3446b45ff97d6 0x1826032821a8c03) (w 0x17d62fa81d30b59 0xef2308c53308f9 0x246230bc6cf056e 0x77408287cd00f2)) (q (w 0x103405982fb05fe 0x2cc244461b869a 0x2942ab462383a6 0x130404480cb026a) (w 0xa7415587e30322 0x188c417861b075e 0xf2e05983ca8c57 0x155a319c1791999))) (q (q (w 0xf2e31586330796 0x153c05988ed0271 0x18ac0bc83cb0fc6 0xf2e311882f0c36) (w 0x8b40ee875b0f99 0x2cc1aa82b3020a 0x64c1e58859081a 0x17ba082c3cb10b2)) (q (w 0x8f44d48a1d037a 0xe343468008845b 0x97a004c6cf0326 0x2442c425f8646) (w 0x6344d283c08013 0x33da159c6cf071a 0x1e2c32b87e3093a 0x159c5ce43558bee)))) (q (q (q (w 0x294a1e5c4bb196e 0x2b7c16e86a1134a 0x221a159c3870566 0x14cc070829b1a02) (w 0x20bc2ef87e30e4a 0x2664170429b8ffe 0x2a441e581a3069a 0x98a0d1c3870d9e)) (q (w 0xadc44a81a30536 0x1b0c34a8677189a 0x1b3c00582b30c62 0x22620d1c68d070e) (w 0x216400481a30282 0x18c454d86e88013 0x1a3400485e7134a 0x2642c86cf070e))) (q (q (w 0x76c2d882770081 0x5061f38bde8083 0x16e403d8c99002d 0x19ec263848707a6) (w 0x1a0c26e844f0252 0x2072094c5f107ce 0x2e2424383d3094e 0x68e2f883e70992)) (q (w 0x55e00b84a702ad 0x2e240ab850308a1 0x247463a83770cf6 0x4c42f8868307da) (w 0x3402094c3e70252 0x31e4263813187da 0xfb429e41578282 0x55c0be8ccb04ef))))) (q (q (q (q (w 0xaa443a415787ce 0x1a5c4d781f1034e 0x305c68087ef01c2 0x30b428e84c70a6a) (w 0x1fac3f187e91996 0x55c007857502fa 0xaa42c1429b8a12 0x202c34b89af034e)) (q (w 0x131c68080e1182e 0x31e440285350a5a 0x3c0ab829b100e 0x5042c880df0aea) (w 0x4a426084b3094e 0x150c60b880a81bf 0x55e3ff8c790aee 0x1c943f185430fdd))) (q (q (w 0x3842bb8c17140a 0x37c0ab84c71a02 0x127425984a70982 0x37e0a081290a12) (w 0x299c4c585e90b51 0xf9c34180df1856 0x37e25384b30be2 0x640abc3d30735)) (q (w 0x129c2598c2b002e 0x37e1f380df04ee 0x340401d81df07d9 0x2dc31e85cf0ce2) (w 0x37c2c78ad10f3e 0x10742f883e70d06 0x107463340df8252 0x216213bc0df0252)))) (q (q (q (w 0x1fda14dc5430e22 0x15dc0bc83c502e6 0x1ab4253849d0536 0x1a5c5f586470c92) (w 0xa6e30582cb069a 0xaa61aa89730551 0xaa42a1832110b1 0x14d4296829b11f2)) (q (w 0x81c0a082cb17d6 0x4a4007850904ee 0x182c34b80df03a6 0xa6e323863d0c92) (w 0x3843f481a7055d 0x2df42bb8d0d02fa 0x254445342a98a86 0x26a415487e302fa))) (q (q (w 0x3840d342a98cea 0x2df41578d0d0567 0x26a415487ff100a 0x1a0c14d85a914ce) (w 0x127428485f10282 0xf9c25384b30982 0x6d4094800f04ee 0x258214dc0df03a6)) (q (w 0x3402154c321182e 0xb8663d82b781c2 0x129c25985f10552 0xfc06f81d307ce) (w 0xb82154c4d30536 0xadc17842e187ce 0xf164ed896086ab 0xd341e286cf0059))))))) (q (q (q (q (q (q (w 0x12cc2f882e106aa 0x37c0e981b5094e 0xaa4269829b007e 0xa6e1c886c2805b) (w 0x23e2154c53b114d 0x31ec2bb832102e6 0x4c468080e10552 0x18f432382390536)) (q (w 0x16b433a8a670c92 0x17c401684831316 0x10a425384b3093a 0xf9c06f8365040e) (w 0x2e22016c12904ee 0x1fea06fc4c9098e 0xb144be822903f2 0x5ce2f88c7b10b6))) (q (q (w 0x31ec0b9832110b5 0x10a42f883e7056e 0x12cc25380df005a 0x8e2114c1290a26) (w 0x74c2fa8649063a 0x10a42f883e70452 0x37c09842298252 0x4213bc4b3094e)) (q (w 0x69c4c7887506a6 0x5c4454853b1182 0x216c1c28c17028e 0x4b401e8c7b02f2) (w 0x20c40358277056e 0x229443785f107ce 0x1f9469081411002 0xb428488950982)))) (q (q (q (w 0x144c25984a701be 0x3fc680402d8252 0x37c016822904ef 0x5ca016c4b3094e) (w 0x4443fd807b0642 0x31ec42d82771a02 0x144c1f385f1056e 0xd520b9c1310252)) (q (w 0x68c0e9422986ae 0x131c4c585b90b36 0x17c434181730cf6 0xd344fb832e82e7) (w 0x256c45482cb1486 0x182c485848f0922 0x4c02080370862 0x262c2d485b91712))) (q (q (w 0x131c26c848709ee 0x19c433b867b0992 0xb42f883e70d06 0x504094851302e6) (w 0x77c01d8d00806f 0xdc0b986150083 0x7a41db83108537 0x12442e286530c9e)) (q (w 0xc41bf843107ee 0x162433e866f1a62 0x1a0c2f883e70b52 0x7b400889088553) (w 0x187431785c31152 0xaa40ef82571a3a 0x16244518a031352 0x1a0c14d85a90f3e))))) (q (q (q (q (w 0x229401685f107ce 0x6d4114885b1062 0x4a4289803702e6 0x92c16083ea8537) (w 0x17c4680811103be 0x5cc114885b005a 0x4a428981b5006e 0x2dc020429b8536)) (q (w 0x10601b81730536 0x6340a381851381 0x9dc68081110ff6 0x8a4178885b069a) (w 0xf9c2d68615060e 0xdc15b80410be2 0x27aa05bc1290a26 0xe4413bc3350c76))) (q (q (w 0x1b7446285c28537 0x1a5c50e869b132e 0x6dc0dd829b1152 0x21bc15b803d016e) (w 0x280c2418037114a 0x182c4c585890cea 0x17c41f385ad0c2a 0x10456888a3112a)) (q (w 0x50440081731062 0x2de09485130a12 0x6ee21880530631 0x44407f87fb080a) (w 0x2fac42d8d0106fe 0x120c01b802d0d2e 0x1854305898b0cfa 0x34842f883e70b5a)))) (q (q (q (w 0xc1c0948513016e 0xe4461e40378082 0x348401b88a90c5e 0x16b433a8615016e) (w 0x10424183071316 0x4a428985f107ce 0x281c0568254806f 0x106317856d0936)) (q (w 0x19d434f85b91a41 0x6d438a8652815b 0x1b2c13983070c26 0x18c411740b78be2) (w 0x108c02080ad016e 0x144c418868300be 0x125a056c3910252 0x2c7c209862f024a))) (q (q (w 0x280c056843107ee 0xf9c04782d70722 0x142444a802d0be2 0xdc094851302e6) (w 0x18540ec85ac815b 0x2dc34680ac816f 0x2b61f385f1006e 0x49601b86710261)) (q (w 0xf4c20283f5087d 0x112468081dd01be 0x1aac1a683ed12b2 0xb4341860b0c26) (w 0x1dbc09281730d2e 0x50405688a904c6 0xdc05b81290a26 0x10fa098c3e70be2)))))) (q (q (q (q (q (w 0x193c32c828d066e 0x98c36a876f0262 0x5cc0a0802d011e 0xf9c2f88037016e) (w 0x4940948513015a 0xe4416a80f0806f 0x2e82056c83b05f2 0x4962b680f18cde)) (q (w 0xc4a098c4c70345 0x5ce36786bd065e 0x68e202845b0789 0x2fdc24980d902ed) (w 0x2ad40d1841307a2 0x2c1450640d98732 0x1c941e88bf70926 0x9dc0568b1f14ce))) (q (q (w 0x262c2d686750cfa 0x31ec06c81df15a2 0xdc28485f107ce 0x1ab409484d901c2) (w 0x5a056c3990d1a 0x305c3fb87d1137e 0xf9c0568c7b12b2 0x2b607085f10282)) (q (w 0x262a06ccc1718f1 0x8242b381df14ce 0x31ec0bc83c5094a 0x10c402f84d9025a) (w 0x10406c85f107ce 0x384016868d015a 0x24a2020c1410252 0x1a7c2b3852902a2)))) (q (q (q (w 0xc1c606821c815b 0xf9c34180410b72 0x3c2020c399005a 0x10c400a8bf70c5e) (w 0xbc56883071316 0x2b402080130076 0xb428485f107ce 0xbe1cc812909b2)) (q (w 0x99468e81730cb1 0x18542d485ad0cfa 0x5041f3868306ca 0xbc346802d0be2) (w 0x10658f81ba805f 0x6a056c6cf17a5 0x1bc02f87d10aa2 0x50407f83d10862))) (q (q (w 0x77c01b80e1005a 0x1a0c1f385a90c2a 0x1be2f8898b0076 0x268c170829710b1) (w 0x7e403d843107ee 0xfc30a81df00de 0x134c4c585a90076 0xb42f883e70d06)) (q (w 0x142401784d9006e 0xe14020406f8252 0x3fc11487cd10b2 0x19bc26c802d0be2) (w 0x4a4284803b0cfa 0x36603783e7036a 0xdbc68e8c0d03bd 0x150c35a86b90c3a))))) (q (q (q (q (w 0x17c4177865d01b2 0x6d403780e1005a 0x134c017803f0076 0x1dbc020402f806e) (w 0x19bc07f83d50077 0x16b430a81110cfa 0x17c41f3806f005e 0x2e4c3a0402f805a)) (q (w 0x14d41ad8447055e 0x287416585df0a5a 0x268c44d8899105e 0x12444ad803f001e) (w 0xc421883f717ee 0x1854239890b0026 0x37c09881d50c16 0x16a42dc86710cee))) (q (q (w 0xbc6868d011316 0x17c41f3868309a6 0xdc01681290a12 0x132401d83d28027) (w 0x343468085030ce2 0xf9c2f880b7005a 0x4c1f6801305ae 0x15dc29a8d38805b)) (q (w 0x117c4918bee805f 0xcbc10f8bfe8077 0x343433f83390626 0x1a340a083e71a02) (w 0xa745da40418732 0x812037c8271376 0x5d414880570256 0x5543468399087e)))) (q (q (q (w 0x47c0c785610d5a 0x1fcc083871a816f 0x256460b818f016e 0x75c22440b78ac2) (w 0x444479832f06c6 0x26e43d786650cf2 0x25641008203163a 0x5543468399087e)) (q (w 0x14b43a940d98d5a 0x2d7431387c30a6a 0x20d42c587f117b2 0x5fc414883701b2) (w 0x209c05b88310fe6 0x1a341cc843f03d2 0x1eba094c6ad02aa 0x4b409389bb00ce))) (q (q (w 0x5fc07083ed0222 0x127c01480ba80cf 0x9f43eb88330236 0x1ac44dd806f0082) (w 0x1174414883706ae 0x15dc24e84d30a5a 0xbe44ac806702fe 0x30b43568155104e)) (q (w 0x15ac417853b106a 0x582014c0b71062 0x7fc1b1822f013e 0x13b42e3801d0f5e) (w 0xe6421f88370052 0x14b45eb845d0d1a 0x20bc4ac80670a76 0x20c43f982f90ad6))))))))) (q (q (q (q (q (q (q (q (w 0x1ab40aa8827016e 0xcbc3ef4029906a 0x584238836304ea 0x80c3d7809d07de) (w 0x127403380290402 0xbe441789590aee 0xe6421f853b0ad6 0x20c43f9817f0d1a)) (q (w 0x1ab40aa8827016e 0x20d42ed81288053 0x59c048404181b2 0x150c2db8831097a) (w 0x13a446089090a76 0x12840bd802480cf 0x148c08e845d0fae 0x25641dc848d0f5e))) (q (q (w 0x12f4289801d031e 0x1b8c05182af1062 0x93c63f86fd0f2a 0x2f5c048802d1066) (w 0x20a441b86b30b6e 0xfec1fc869709d2 0x96033837106de 0x63c033c4bd17b9)) (q (w 0x20b447f853b00df 0x2465be88310006 0x244359802509d9 0xc037882c804b) (w 0x230429d85431062 0x2841d44025804a 0xf0c1d983c080df 0x27636983668123)))) (q (q (q (w 0xfb2050c6cd18dd 0x1ebc0708401067a 0xb4629828f1066 0x32f429d898f12b2) (w 0x20a441b8523096e 0x27604e8827168a 0x63c04e855500cd 0x28e2b08330813b)) (q (w 0x20ca04ec09d1076 0x144c04e40b78d06 0x942968990813b 0x20dc0d68059104e) (w 0x14d40f88b7d1052 0x209a012c09d1062 0x944d1405980b2 0x102012c09d1062))) (q (q (w 0x47c01688330052 0xc0a012c0251076 0x252a014c34103ae 0x4340f5839b0312) (w 0x10601287f3129a 0x20c40c083b10751 0x943f98189013a 0x5544138357182e)) (q (w 0x25206cc0410d5a 0x12d44ff40958976 0x12bc1f283930722 0x25429182f90152) (w 0x62402080d90fae 0x10660b80250fe6 0x2e8c1278bed1065 0x14d401287f3106e))))) (q (q (q (q (w 0x20c40f886970a5a 0xed204ac829013a 0x281402c809508e6 0x13a40c480411076) (w 0x1fcc083809d1062 0x25144174025804a 0x2bc21f4041804a 0x15ac479856f09fe)) (q (w 0xcbc358836f0d16 0x55441380410fe6 0x131404e88311076 0x1802020c025105e) (w 0x14d4296825d155e 0x2fac0bf8327075e 0x16404ac69706ae 0x20a404e88310082))) (q (q (w 0x2e1c05b40af906e 0x2b6416789a909c2 0x20bc28584c506a6 0x2bc3f98107004a) (w 0x28f44f48834816f 0x183c693853b11fe 0x14d405b88290596 0x138434188330a5a)) (q (w 0x20c40208107098a 0x2bc3f9850b013a 0x162020c025105e 0xd12020c04106ae) (w 0x1661b68693063e 0x1040128459105d 0x1060288d1e804b 0x3142028c02507d1)))) (q (q (q (w 0x58a04ec6cd0ab2 0x2d2049c093021e 0x9ec52240af81da 0x12f451f40b5962a) (w 0x10240288831016f 0x20b41f98025105a 0x1461968025804a 0x43416b831f08f5)) (q (w 0x4363738b5e81b3 0x15f41cf83dd0435 0x43548b690b4a 0x9419f877706a2) (w 0xd34181814d036a 0x14e208dc36d05ae 0x265422081ad1346 0xdc463f8d030f32))) (q (q (w 0x46c16584f90c1a 0x16d440380c707da 0x200c12780010ffa 0x46e3fb8697011e) (w 0x144c14783b918f1 0xeb40bc8066823b 0x263c58a88010a76 0x1ff408d837303e2)) (q (w 0x46e34b87f70002 0x46c094c2fd11b1 0xe7c2be411b811e 0x1dda095c351053e) (w 0x8541ee81ed067e 0x2594230812b0436 0xc0c0a681b5004a 0x201c063834d07da)))))) (q (q (q (q (q (w 0x4ae1b684d305ae 0x12f41f68a270239 0x23fc15788010a26 0xe9c0bc83711a06) (w 0xc9c40380c7075e 0x1f4208ec6970fee 0x25640c58af714e2 0xe5449d41318982)) (q (w 0x12a44ac844d0fa2 0x1f4c1558025063a 0x183408e829d0262 0x162c0e2812b0596) (w 0x1fdc016880314b2 0x121208ec80505ae 0x4ae0d8861f0a92 0x200208dc11b0239))) (q (q (w 0x46c3fe80030a66 0xb452c411b9016 0x4740478128823b 0x200400181128253) (w 0x31c29985370a5e 0x472098c36f100e 0xda4400411d8b6a 0xd4408d82af0ffe)) (q (w 0x1ab43fb80c706ae 0x11942ba8796829b 0x147c0a683a90596 0x230448487930c3e) (w 0x1fdc1b78807018e 0x4c43fe8697070a 0x11244c98024829b 0xfb458a828305fa)))) (q (q (q (w 0xd441ac836d0962 0x13e424085d3069a 0x201c06388c11212 0x55640286970fee) (w 0x5340aa85d30251 0xdbc06381310ffa 0x14e2094c3850fee 0x13d401241318f36)) (q (w 0x4a41cc880a829b 0x91c50989128253 0xc7c08241558312 0xcfc58a8b96820b) (w 0x14b43c1844700de 0x1be34b81810a6a 0x920b0c009113d 0x74c01241738472))) (q (q (w 0x125460c822e82ef 0x177c00041a3920e 0x1de03b80248363 0x90a0ddc2350049) (w 0x32dc69041d38ad6 0x1a7c57d84690712 0x18a4344838d0d86 0xdea0eac5eb0d9e)) (q (w 0xc7c21241d7837a 0x15a42b28d2083bb 0x82624084b083ff 0xb5c18881f506c5) (w 0x294102421d863a 0x15ac3d481750496 0x12ec064421f8732 0x1e00380a70512))))) (q (q (q (q (w 0x87c3ff80010ffa 0xbd41f28c790132 0xe6434682d70632 0x1f4c229831d142a) (w 0x3260bc81810836 0xe6426887ed0631 0x1a340bc82d70ac2 0x32620d80c91002)) (q (w 0x23ca114c2d71071 0x8a616b8229063a 0x26400080071111 0x87c69088951406) (w 0xce417a83e509a2 0xb5c11487e50732 0x5fc0bd868d02f2 0x32644880078192))) (q (q (w 0x13c40c0855d0fa5 0x1fea10fc1791002 0x1f9404b836b0126 0xd8c10f817b02fe) (w 0xe640c3859f045e 0x1c0bc82d70192 0xc3f040c98836 0x2cc660421f8fc6)) (q (w 0x198c2104229863e 0xa2c029876f062a 0x132c128423585ae 0x42409a80310b26) (w 0x1fea11cc31f02f2 0x4d40f5823512ae 0x8a40bc831f0166 0xc7c66642298472)))) (q (q (q (w 0x8d44ab801a8487 0x2cc09a81eb0486 0xc7c0bc82290302 0x301c3ac41eb8472) (w 0x25642728593072a 0x198c16b83ed089a 0xe8c10a42298ce2 0x14ec0f485df1182)) (q (w 0x257c540830f004a 0xd8c0da876f02f2 0xb5c27e85930842 0x6bc34882950cc6) (w 0x8d634980c90452 0x8e61ae80030f99 0x31208dc11b0ffd 0x5b400b81530972))) (q (q (w 0x3041868053138a 0x90e05286710cda 0x1dbc04b84bf195d 0x5ec10f8243061e) (w 0x43c07e82390236 0xe743498229046a 0x8a60f580c902f2 0xdac3dc8a690189)) (q (w 0xb5c1828341012e 0x90e3b78316846b 0xc141214235846a 0x1f3402980c48487) (w 0x1dbc1b18097047e 0x90c18b83150856 0x12fc16b82350006 0x5ec1148179043e))))))) (q (q (q (q (q (q (w 0xe7406481eb0236 0xe5410e846e80a7 0xdb41f6844d05fe 0x14e11482d700a6) (w 0x1dbc182852b19e9 0x14c2ad8437062e 0x1f92029c2d70452 0x2002062c7d302fe)) (q (w 0x2a520c0c17b0302 0xb5c3e8821d8586 0x5fc10e87fa8453 0x1dbc18280970452) (w 0xb5c3498437062e 0x14c0c080c502f2 0x29ac501421d83d6 0x8fc3fd800100e6))) (q (q (w 0x11341b183051112 0xb5c18b842b0ede 0xc3c144898680e7 0x9b43b783630876) (w 0x43c21783050956 0x261a114c66305ae 0xae41ca87fb0516 0x4444844d12b2)) (q (w 0x2254039822905ae 0x8741ce811b02fe 0x14c0f58181018a 0x13d2114c1790192) (w 0x243c5018cfb06c6 0x225403986910452 0x31410e811b02fe 0x3241ce80530302)))) (q (q (q (w 0x118420a405383d6 0x311c2bc40738c1a 0x1adc46086210c3e 0x2f5c36e421d8d2e) (w 0xdc4681873b0f22 0x1cc10e83730746 0x177c34b8c23049e 0x8a604d8162843b)) (q (w 0x13c43e883630356 0x156c0ba80570522 0x8d616b8b6b086e 0x116411fc5330ff9) (w 0x5e409482351002 0xe7406481eb0236 0x240460584fe8237 0x327c468850d1946))) (q (q (w 0x5e434984370ab6 0x50c07e815c846b 0x8e4052816c8487 0x90c049815d07da) (w 0x8e40a988fc848f 0x271400b415387da 0x1ee41b684e48473 0x1f341e783d30006)) (q (w 0x54c0b180990472 0x91c0a38145096a 0x8e612180930986 0xb0c0b1815302bd) (w 0x90c11c876f012e 0x52a0a9c4c30126 0xd8c3b780a719da 0x8d40bc81530682))))) (q (q (q (q (w 0x54e2af80668297 0xc640ad867108d9 0x15540b581691996 0xdb416b8a1300ce) (w 0xe541b1406787da 0x332a0b4c15d02da 0x5e40b48147051e 0x19c08d817b07da)) (q (w 0x5e40a5821f02a6 0x19e11a811b02f6 0x187c2608cad1145 0xe8416585310c16) (w 0x23fc460861d06e6 0xe7436a8697049e 0x21bc0f5817b018a 0x3244548b6f114a))) (q (q (w 0x52e08d817f00ce 0x12c410e84591129 0xb2c23285390882 0x31fc1b983a10f32) (w 0x1a5c12788ff1182 0x2294437831d004a 0x14c06488a916de 0x5fc033814b1112)) (q (w 0x1f2c298414b8236 0xe845b582cb03d2 0x2304310861f06de 0x444a8b6f11fe) (w 0x23c45180371112 0x9416b814b1142 0x22a4452886f063a 0x5fc02980670192)))) (q (q (q (w 0xe8c46040378236 0x19c06488a9006e 0x96a01bc11b02fe 0x51c05280170976) (w 0x2d04049815f0ff6 0x1ea41a080970586 0x31401b853b086e 0x19c0bc81eb02f6)) (q (w 0x1c2a049c11b02fe 0x17c12d816f120e 0x348410d84af0152 0x11245e88a09036a) (w 0xdb41f6834d074a 0x42a488890af2 0xdc29d8093112a 0x31418e802502f2))) (q (q (w 0x229443781eb02f6 0x14c03380c91152 0x280a01bc11b02fe 0x19c01b88b5011e) (w 0x14c18e811b02fe 0x14e28f854a806f 0x2e8a033c1e916d5 0x92049cb8d0a5a)) (q (w 0x17dc01240c9962e 0x52e1f6835c8237 0x7fa0a9c68d05b5 0x604062415f8ab6) (w 0x5a633986e0818b 0x185a0b5c1970309 0xe2c056416d8716 0x5be2fd8598815b)))))) (q (q (q (q (q (w 0x14120c0c0550ee5 0x17f44c8418586ae 0x7fe2fd8b8e83d7 0x2d210ec511099d) (w 0xd5c19540b584fe 0x78e34481e2846b 0x157211cc697064d 0xfe409542478316)) (q (w 0x8e07580228257 0x287a023c58b008d 0xaec01240eb8246 0x92e15f80248247) (w 0x920e6c1cd0049 0xac401241cb8396 0x9b6162802484bb 0x92139c5f30049))) (q (q (w 0xc8401242778bda 0xa2616380248507 0x92146c2b50049 0x21c01242238446) (w 0x22e0458024810f 0x92046c08d0049 0x1ec01240818102 0x7460e8802480f7)) (q (w 0x9214bc3250049 0x7d4012429b863a 0x7f60fe802483eb 0x920fdc1fb0049) (w 0x21401241cf839e 0x8ae1158024810b 0x920fcc1f90049 0x8dc01242318462)))) (q (q (q (w 0x961198024846f 0x77a102c2070409 0x81c0f241df840e 0x81e103832e83cb) (w 0x8ce1ad85b30595 0xf442b7853302bd 0x180a0afc44b07a6 0x57c3dc42a98a1a)) (q (w 0x9c40ef415f805a 0x8da138c5af0b52 0x23421942b184da 0x2c6451142b58a22) (w 0xadc3318500856f 0xf441e785330f72 0x22c5c242b787a6 0x17c15b42bb8236))) (q (q (w 0x14cc3dc85090866 0x1f4415d801b02fa 0x46c1548d21056a 0x115c22583d1079e) (w 0x188447342a988a2 0x21740a08856856b 0x23408d8432856f 0x9cc34185ae857f)) (q (w 0xb1629987fa8587 0x55a163c68917d1 0xa8c40b4157879e 0x6c6618d131646) (w 0x79c0f282570576 0xf3c3d68c79005a 0x115c22583d1036a 0xd5c35687fb08a2))))) (q (q (q (q (w 0xe1c367825e8037 0xd341ab87c10d1a 0x107c15f85db143e 0x1ee40a085170f62) (w 0xf3c16387cf0a66 0x7961e883d307aa 0xc4212fc38704bd 0x2f7a15dc68d1536)) (q (w 0xb43d842bf879e 0x149216ac5e1058f 0xa1216dc2d7063e 0x1ee2170c7fb191e) (w 0x114417082bf0a66 0xafc1e8844b08ae 0xb860af87b0857f 0x3b40de80af1541))) (q (q (w 0xb8415f87d105f3 0x18a41e885ce85c3 0x310a17ec7c707aa 0xaa2186c0af0b3a) (w 0x1aa407542e185c2 0xb428487b1143e 0xaa417087b905aa 0x197c35485a0862f)) (q (w 0x2c8218ec2ef05e2 0xbde10d821705ee 0xeec190c1f51349 0xc961418385061e) (w 0x265217ec27705f9 0x340c0b780bb185a 0x1b343e3823912e6 0x1194167818f1a16)))) (q (q (q (w 0xbb417882610d4a 0xd5c26f80e1046a 0x1eb41e38c0f0f82 0x1f3415f87d1079e) (w 0xa0c1e14327862e 0x6f41c2832b84da 0x19142d8432d85e2 0x9b4160827103be)) (q (w 0x5ec2de8a82865f 0xc9e289832682f7 0xcaa19bc6830b61 0x1b3c1c2818d037a) (w 0x9b457c42c7858e 0xcb418e834d0bc2 0xcaa196c18d0d9e 0x2d6a195c18d0d9e))) (q (q (w 0x1824575433d8b96 0x1aa457c85a5053a 0xcac16a833d069a 0xb43d8832d01c6) (w 0x134c29a8385058e 0xc5c3e682bf0fa2 0x2522163c3270ff6 0x7c41ba876114ee)) (q (w 0x4216ac5431182 0x26a416a832d834e 0x1f1c2a188c103e2 0xc9c3fd87c1058e) (w 0xafc3e883170f9a 0x21c216ac3c70f5a 0x10a40b9433f94ee 0x38426f811b0ca6)))))))) (q (q (q (q (q (q (w 0xd34165860b067e 0x7040e182830776 0xf3c13682c30f62 0x2df430e81f107aa) (w 0x150c0c688c106de 0xc5c3e682c70f8e 0xc9c3fd83c70f5a 0xcfe0da82bf0fa2)) (q (w 0xcbc32186410121 0x1ec43418271066e 0xb540da833f037a 0x230430e836f031a) (w 0xb1c3e3854316fa 0xc9c3fd83d5079e 0x2463e083170f9a 0x38c371822d1679))) (q (q (w 0x248c5e287bf10ea 0x89a01dc3570076 0x1b9c3a282ad0a6a 0x3a407189490dba) (w 0x5fc1ab852d0176 0xbf2113c6b104fa 0x11c3e7822d8d12 0xec16187b1044e)) (q (w 0x6c358824104fa 0x5fc04a89bb0f8e 0xf3c3d683c70122 0x1f4419387fb07aa) (w 0x6e18b87cd057e 0x2463e680030589 0x6e00d87b9062e 0x9c628683d112d1)))) (q (q (q (w 0x13a4154815f0095 0x1f4413887fb0036 0x246048815f857e 0x55a116c22d0f8d) (w 0x55e04887b90036 0x2daa02ac0550fcd 0x73c01242718ede 0x20240af42a98496)) (q (w 0xac2018c0310456 0x11841ef415f8506 0x23411b422b89ae 0xac64ac8156855b) (w 0xafe14b808d0375 0x6ec57781cd06fd 0x1a8c29441cd8506 0x43c014415182a2))) (q (q (w 0x952014c6790cca 0x24ba161c24b051a 0xa0c52a42c583f2 0x156c44342c783f6) (w 0x3ee07d8abe85ab 0xbf609e828b02ad 0xc541b7867d0bad 0xc5e34881fb061e)) (q (w 0xc9e08880ff02ad 0x4362f087910219 0xcbe2f08357143d 0x202449c83970409) (w 0x1e40ab878905be 0x20e09d8083011a 0x1fc2031c0630305 0x278c0f4867914ea))))) (q (q (q (q (w 0x60e1c3868d11a6 0x7f620581fd12b9 0x79c12a82dd0399 0x8dc0dd812304ba) (w 0x4ea0e6c27703f6 0xb1209dc1f90d76 0x74417d41e79262 0x1dc35d41098212)) (q (w 0x8da09cc139027a 0xb1618783150e2e 0xb7418781f504a9 0x8c219bc9c90722) (w 0xa94488433f8496 0x3621a0c257036e 0x504450832f06da 0x366000888911d6))) (q (q (w 0x222447581890271 0x36409cc001052e 0x4ee09d823681b3 0xd16475808d0ebd) (w 0x7464080fb02ad 0x1a6c4d486eb033e 0x162c61181bd038a 0x229447581411142)) (q (w 0x44448697023e 0x216c19182630272 0x50445040d981b2 0x6ac0fc82a881f7) (w 0x1d5c0f08a810ff6 0x176421e853b0312 0xa5c2da890f011a 0x122206cc0d90bbe)))) (q (q (q (w 0x29fc2e9413982ee 0x228c0fd829710de 0x1a4416b831483c3 0x36445181fb052e) (w 0x7ec14b8a9c8553 0xaa40f0885b1146 0x33540ab41e181b2 0x216a154c0770102)) (q (w 0xb5c1aac5d3070a 0x21bc187831506de 0x22221aec8a30d22 0x22842f08001017e) (w 0x228c0f08691011e 0x17c48c40bf81b2 0x7a410182170d76 0x6f406c88a306ba))) (q (q (w 0x17840008889017e 0x76c073436583c2 0x228433582df0ff6 0xd7410187df06ca) (w 0xd52073c0d91146 0x21bc073831306de 0x2fc06c88a30d22 0x164412b816e81cf)) (q (w 0x141c29d81aa8407 0x222429789730312 0xdc435682030282 0xd5c5f584650472) (w 0x216c2e9859f0d2e 0x21bc05f80e70646 0xcf2101c0d91146 0x11942f081bd0002)))))) (q (q (q (w 0xd5634b835717d6 0x5ba079c69b01e5 0x228410182cd1256 0xdc411c846506aa) (w 0x216c1ab85d317d6 0x78405f80e70646 0x2fe06c869710de 0x267206cc1411111)) (q (w 0x228448785e103f6 0xbfc444840d0002 0x22a418f82d705b6 0x9e40598363017e) (w 0x7ec13b823681cf 0x5cc0e7833683c3 0x1fc4450827302e7 0x1f9404381e11146))) (q (q (w 0xa7413f827b0546 0x20409a4087852e 0x7e416f875d02ae 0x5e41b7830f11e6) (w 0xa5c04389bb074e 0x27b4690408786ae 0x163c314830718ba 0x6d445081cf9146)) (w 0x84c2ec85e10bbe 0x177c0e741e18432 0x36600080d8839f 0x73e05f88a9039e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,15100207189),(2,302088200883787141713769283634),(3,1148544353179172897),(4,140202094542912),(5,1843393),(7,1777731),(8,3910998008641085620268),(9,15369674805),(10,119860593524869),(11,119860593524871),(12,119860593524883),(13,80273342496821),(17,46730921975813),(18,8560081975006121230376),(20,138000320208948),(21,972895726811005060),(22,1876181),(23,119687567288488912700850208),(24,7932847639952155000872),(25,32039855025578643751976976),(26,103364831690885),(27,4362502177),(28,77078282337941882249027756),(29,144294180267732051534781107871940708925465),(30,391835709247488007),(31,139649050722388),(32,32039153918680209994088487),(35,463926289104052231),(36,69521647351997886754103337),(37,8412152194057900466201),(38,114362968211629),(40,106115288473640),(41,1576312652513853518),(42,125354191388688),(44,118211795427380),(45,140203236565127),(46,117108995465268),(48,144128933447737351),(49,87046200971781181087490055),(51,118210252128295),(54,7248248883),(55,38387305919400151960002577),(56,936832844864520327),(57,6913040461),(59,84121834545192),(61,9195020328),(64,84121834528808),(65,9408812373321232621716),(66,9195003944),(67,631417125526578427289372319784),(69,9731907624),(70,10268778536),(71,15504023604),(72,80273342496853),(73,172883715272948066173715475661048672256032),(74,38387305919393554823028761),(78,17114603735),(80,140202833731774),(81,17114603733),(85,1013427578130858008),(86,1148555360443310255),(87,490939092184629273),(88,127007888449601),(89,10268876852),(90,572014334193311791),(91,1843415),(92,14295769241),(93,2150185501824687082370019671310342),(94,1108009218089877719),(95,1008890437694128215),(96,137454054760658),(97,59377990410276),(98,1008889889078911009),(99,548888),(100,8560329651540653170728),(103,8456593494),(106,69825498570799),(108,8449617676195125264471),(109,490947339595644932),(110,311992928832496105195600969769),(111,117112150016204),(114,1013427578131185728),(115,8264830448547263840303),(117,65289853058611316842209321),(119,46733271146501),(120,1148548762098712766),(121,683379777538968327888585269252),(122,490925348289355796),(124,84122639949876),(125,1008923424787824736),(126,10000425012),(128,117107988783156),(130,1031441972680376372),(132,6936804518167793008680),(133,2109578592655568337670221215186950),(134,16783207357379012012678742896518774790),(135,10000310324),(137,314468810054886610900305330238),(138,117107988668468),(141,1908776),(142,959350290560901144),(145,106114751766568),(146,1148548762098589886),(148,12819038232),(149,69825901289551),(151,722987208043732520057752944644),(152,1837521430565781580),(153,1148544910921973926),(156,1031425479670136872),(157,38552155672368257348758663473692147752),(159,876630),(160,15369674905),(164,14698053779),(165,81922609545268),(166,125906698272808),(167,15101075640),(168,122060489244859),(169,17181958363),(170,855775748757332112),(171,9798992004),(172,9408839364679943987252),(175,1044941227563221032),(176,117656200593472),(178,30226281675577079130800132),(179,123709958037712),(180,122060220711091),(181,12953198727),(182,1148524020469530799),(183,4021840609816753848364),(185,77077581321108292669341736),(187,125905154768936),(189,122106193731489567527346193),(192,125356137914468),(193,9445881489757410484325),(194,73751264200036356721221693),(195,127006345150599),(204,15101255825),(209,9408776314285026508852),(210,140202833854609),(211,69822545502228),(212,972883634733392017),(213,122057469034656),(214,8523472967),(215,1144038014773264510),(216,56630687997993),(217,5704802357),(221,8560118003803140194344),(223,77078024051996352979517612),(226,572014334059495469),(227,10773348923201055662084),(228,10773348927599370608644),(229,95118829191208),(230,69823878667338338674319400),(231,40878466956458455128434430471102455849),(232,90718635196456),(233,140203236450497),(234,1148544913606451296),(235,3984965149812209393705),(236,125905692565556),(238,140199276519476),(239,774709854475821097),(240,5172623583137360458740998118621192),(241,631424986422665533904655990951),(242,9408528608608201506913),(243,65289927187884275387105320),(245,33551455035463848864268334),(248,69825498636335),(249,1148548761762775212),(250,11745419304),(251,140202430939289),(252,11208286248),(253,15503515688),(254,1071984270166253608),(255,32946918338680239438708780),(258,1035923583015108649),(259,864792843481686057),(260,4095636603756207259692),(261,1153045214363582624),(262,4649056922773817245740),(263,8523210791),(270,118210855903377),(271,1013427578130792464),(272,1143996227424780312),(273,101716705206312),(274,118757994471557),(275,1182076985717013267595987111891816008602820614),(276,846771848440086661),(277,1459221260553846788),(278,8523053361275547402280),(279,140199410892852),(280,8560118009300832780328),(281,4685941398223551012872),(282,59377990410260),(283,8560118009300832550952),(284,69823350931503),(287,116558433886232),(288,35737685041184),(289,103364831633460),(290,140203236532400),(291,1148513572424392756),(292,9408947465916891103398),(293,11879686184),(295,67076987822125),(296,828757999954894900),(297,876594),(298,12483674284),(300,7674638263316085088391),(301,936843840987472014),(302,106114751782952),(303,9445881518897153671321),(305,1581108),(307,1130533264211607716),(308,130857387614374),(309,1153052362061512877),(310,12953460776),(311,1153049061714428077),(312,118209446772902),(313,15638241320),(315,15638257704),(321,12953526312),(322,8302016735550037934284),(324,11879456808),(325,104465953792135),(326,11879702568),(327,123709353992340),(329,15101239429),(330,1035951623716372582),(331,12416393256),(332,131401304367238),(333,12415565864),(339,14610298719827592028177),(340,9076626837866269450280),(342,8560118009300832690216),(343,38387490413872932180148268),(344,14295285892),(345,81922139529261),(346,4686022491058282971183),(347,864775247806234688),(349,9445881514498905800870),(350,14430101657),(351,1044926384022167592),(353,12483698728),(354,74357498024303497451733032),(355,1148544911525953576),(357,8523710524),(361,122106193731489567057715232),(362,1013432525932642388),(363,1466420),(364,95118494408840),(368,7932757550916841414709),(369,1044961022799355956),(370,140203236532443),(377,1044962122311327879),(378,140202430939296),(379,2150192940042986813777729930002440),(380,454910295165706265),(381,846777896022474804),(382,65289004850688287698993284),(384,9002839868169239298100),(385,9002857882567748780084),(386,101166680678452),(387,15369609380),(388,123159664312405),(390,490947890425274393),(391,12752191654),(395,8523224494210546327592),(397,1182057924753260983506807394971399410128404484),(398,468429890140798996),(399,12416393268),(400,106115557023784),(402,106114684551208),(403,14295408774),(404,1031443076219510932),(405,140200686108712),(406,314468808874173377598248566804),(407,7969952762092855926825),(408,140202833854677),(410,1153061708849963198),(411,140200081981480),(412,17114218662),(413,864782396376481844),(414,2109620688964945342835172097466404),(415,8560118007651565338664),(416,6788870229224046567465),(418,869278847165169704),(419,123159665344598),(421,84122639843412),(431,53332421566486),(432,17114521793),(433,12685000756),(438,16443416628),(443,1098998720098902164),(444,549494684507324453),(446,134155922612429),(448,1148553160883183793),(449,140200686092474),(455,15906349183),(456,17114325164),(457,140202632241312),(469,31435871794158843229233184),(476,1013430327178821792),(479,140754602934444),(484,32040223973969267557703684),(492,846772399001305236),(493,118209849376820),(498,1148531717184946321),(502,14295408692),(510,1468220762757849094),(511,1468229558850871302),(518,16443547700),(519,1108019661100974132),(520,864795043981426740),(521,1035945575865442438),(523,1099003117943971988),(524,17114341428),(525,17114013748),(528,9002839868169843277876),(531,3837377684774584492037),(533,135252279681076),(539,14429610036),(540,127006344945716),(542,572014883949494359),(545,25389877416324768745963524),(547,15053020595190753755202),(550,959367887646474292),(553,17114267700),(554,5839118358),(559,123615875086324776118198292),(563,35737148137504),(565,29139474259987),(570,5839134799),(571,968358592548855860),(572,1031425481684066356),(574,117660696969302),(575,140204243140801),(581,982950687764323439362701410308),(586,140199611998260),(588,1148536116372553888),(598,140752857964720),(602,12483698833),(613,135251675521076),(625,8264825944947502260245),(627,1130537661385842836),(636,38387305941911552959955004),(643,76770553104707838177558604),(656,140203236311206),(659,32947139726637319324287042),(671,119688342092277903713206338),(678,1008875592206417944),(679,436884902009708561),(689,135252682154036),(697,1148541614534819985),(701,140752589668557),(704,9076766474746169638996),(707,4685941398223551012902),(710,8522832658500157775897),(714,17114603742),(715,67076786135059),(719,15503605935),(721,14899749018),(723,122060220809369),(732,134155788370125),(733,968361891083747463),(735,9445602261634255274137),(739,262474421489161483201370275844),(740,12819341489),(742,112710210723974),(745,4685932398172464201781),(746,1148545463832068262),(750,486445391383175204),(753,123709957996697),(764,14429618323),(767,13429779179795036676140),(770,123616465476724470424158212),(771,77077581330118790996132006),(776,117660696887381),(786,13503588686185123004494),(795,1148545463832322223),(805,7121298997547969659040),(846,144296839433610434885571216589253932892164),(856,436884902144024601),(863,140203236565158),(875,1751936540138848260),(876,122058542678163),(878,1787965337157812228),(879,9445804950009255690412),(881,1823994134176776196),(883,1842008532686258180),(887,262473513614020486333089488900),(892,30225949706237499448532996),(897,3252501),(898,123615875086315979421130761),(900,127558852378790),(901,11678351515),(905,1841985443277717510),(910,436871705521209361),(911,3350817),(913,3252517),(914,436871705521192977),(921,1126026913053556908),(922,3350823),(923,1769972931565568044),(924,1787960941393371154),(925,1783483730447679532),(927,1819512527466643500),(928,1842030525603495980),(931,139653010145365),(936,14352044320389790793794),(939,101165808427141),(941,828750302635262087),(942,1008890439170834528),(947,1013428677173059744),(949,436884902143926289),(951,1564844),(952,3252549),(954,3318085),(956,129756332400773),(958,3252551),(959,3318087),(962,135802438254779),(963,14610298737421724516418),(966,122060220711059),(968,3837377657284981891077),(974,130857387729111),(978,3318111),(980,14899576977),(1016,60480052568102),(1033,1148545463630962895),(1036,125909182128261),(1045,58830784634918),(1056,3984965149811403989012),(1073,7248289851),(1076,3837377668281373466665),(1080,2150098844208105591415719610859524),(1082,2150098844208105591415721020260358),(1086,468430992672546863),(1109,126459138875433),(1111,6577414194),(1117,1153061709118496958),(1118,56631359103055),(1120,8523595838),(1123,382838957635182617),(1128,15101255887),(1129,140200685912217),(1131,262470492037476332793191841836),(1133,495453140528439366),(1137,262472306053458114634320543810),(1140,1153061707843354796),(1141,119307280056404),(1142,119307280056406),(1143,17114267814),(1144,981901280825409620),(1145,17114267826),(1146,977386682524008512),(1151,8523726942),(1152,135254628827351),(1155,936844940499099784),(1156,8523726910),(1157,135255434215631),(1159,1035953273654026336),(1162,2576168108166656024956687278940204),(1166,118761551667348),(1167,292756517445337105),(1169,391835709717291015),(1170,17181712537),(1171,9408668237784204836896),(1173,29140413947945),(1176,118210855846020),(1178,9445881489759491457177),(1179,127558852821167),(1185,9445804950009323200717),(1191,140203236368577),(1193,118761685926023),(1194,1044958823105200264),(1195,14094074003),(1196,1745043),(1205,69825498669118),(1207,855771900131041422),(1208,32040297616812779986280454),(1209,8523538511),(1211,32040297760945562395926534),(1215,972865490711117969),(1217,972878685320454277),(1218,7822068051783042080809),(1222,1044953875101622408),(1223,8523595823),(1225,743151116342337574),(1226,38387896237737305700835372),(1230,140204176105638),(1233,69825498636358),(1234,12953559214),(1236,3959857188),(1237,3837377660034230853670),(1239,572024229798355023),(1240,16845881510),(1242,77380034150470326601253037),(1243,127558852821127),(1244,140204578291884),(1245,35737685065760),(1246,10805075984),(1247,17114456257),(1249,15101255893),(1251,1071984268622536753),(1253,140203236565190),(1255,292756517445353489),(1256,140203303690433),(1263,382835108740366361),(1265,140200686010521),(1267,15089828501747556081668),(1277,238708374114467845),(1283,1148553160883421371),(1285,118759605084308),(1288,15503909077),(1294,7248240693),(1299,123709555335328),(1300,846771848440086673),(1301,15235268792),(1307,1107991623554678956),(1310,314470321470415540720478142508),(1314,554003234286264358),(1315,1144040764491153513),(1324,1035953268822188056),(1328,468400752277233669),(1329,1148541614534877382),(1330,140203236565207),(1333,127005942497415),(1347,846767450393575557),(1353,1040455223477338247),(1358,12953518246),(1359,571992889958408224),(1365,292763115857453076),(1367,69823350923296),(1371,454896551270432809),(1372,8560257638483614703761),(1375,972883633122779284),(1376,752158315597078564),(1377,752191854459879465),(1378,36876259347876401184653356),(1379,463926291520200745),(1381,3173137230899041058820),(1392,140203236507863),(1399,1040435979876712614),(1402,67405289081771745413832844),(1403,936845490254913669),(1406,32989308690452),(1409,3837386660635610390535),(1413,876604),(1418,69827176046639),(1422,1148555359436914878),(1426,32039854998555396720312336),(1428,25389877416323669033009156),(1429,1071983716719779985),(1433,140202632470741),(1435,72241878047170970334658756),(1441,69825095983126),(1448,12885778485),(1449,3837215523848763613189),(1451,382828510462550021),(1454,3837386691975785865248),(1458,486445941273698372),(1460,57181383270436),(1461,118210252128422),(1463,69825297129531),(1470,69826371133527),(1472,47833453633555),(1475,59930162118693),(1477,117661972045910),(1478,572024229395554336),(1480,122601385541654),(1485,140200686092337),(1486,981902380337037398),(1489,21103644601263457654040081686669410348),(1494,633902378211985201893505482950),(1496,1004420928631717972),(1502,32040113252972428654034960),(1508,572010484829118496),(1510,32040297778966558713430092),(1511,25390246427772384673071110),(1514,936844940499099788),(1515,51682885181459),(1516,3837386693622905561120),(1523,628941247698933842577433174152),(1525,67077457584181),(1527,15089733919008555704326),(1534,14965989446),(1538,1035953271506542656),(1543,15101239489),(1546,468430990323638319),(1547,17114554581),(1552,1026937823028871192),(1553,463926292795170823),(1554,1044953874766004359),(1558,463922444504342535),(1567,17593863946245),(1569,46733808017433),(1572,15101255873),(1575,88859885128367218314510342),(1577,14497259653),(1580,15053020599039044452418),(1581,963875880353570880),(1582,1148545463832297679),(1583,1013423728363954336),(1584,55529833930793),(1585,69825498636355),(1597,8560320682272401825812),(1599,14905541226988472623148),(1600,972878685320454279),(1602,2150170653798176453410861072367660),(1603,1062977070777933988),(1605,8214690355266334754818245924167701),(1606,118210453455014),(1611,14942245541958624911366),(1615,15101255815),(1616,1013428675763445908),(1617,1013431976446238880),(1628,20272877106370138091793196425368715270),(1635,7600927857560291246223),(1636,923334691372802184),(1638,828750302635262097),(1645,140204511707358),(1660,12349464742),(1663,3468379737510098706453),(1665,2576128491667288936085707345477676),(1672,137451705696443),(1673,436884902009765913),(1675,53332622811168),(1700,69825498636350),(1711,972878685320454291),(1720,9445881521099197178046),(1723,609138438975003871654756229207),(1724,123707407409288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efc36b871f00c5 0xb4400f85ff0f6e 0x6d417582f10cba 0x47c43788a1039e) (w 0xe9c1b781e11376 0x2fc454885b06ae 0x18e2f089aa803f 0x228400f85d901b1)) (q (w 0xa7c1d3828100c6 0x39c1ab868d010e 0x8ec05f88a910b6 0x22243f880fa803f) (w 0x9b42df40878002 0x2fc0ea88a881b3 0x278a0e7c01f01cf 0x187436786c30cf2))) (q (q (w 0x177c3468387010e 0x22a40e788a303da 0x3620e7c01f017e 0x22a402882790d9e) (w 0x7e0e7801f017e 0x1b0a06cc35315f9 0x7a4043861d0d9e 0xe1c4f188d30cf2)) (q (w 0x177c05f88a90d1a 0x24d2043c0e71146 0x2fc45486cf04da 0x4ea043c08700a2) (w 0x2224475808d0236 0x5ca073c2970002 0xa5c0fd890f011a 0xaa411b413b8bb2)))) (q (q (q (w 0xa5c07385d90276 0x39e05f88a90d1a 0xcda09dc11b0559 0x5ce05f88a90446) (w 0x2fc454868d0491 0x39c12582c302e6 0x23ac19740e7852e 0x3ec444808710b6)) (q (w 0x2b1207dc88901ce 0x7ca0b9c1b705ce 0x26a40b7820104ae 0x5ce45186a502e6) (w 0x6dc108820d074d 0x14ec0b980c310c6 0x272c1fb853709da 0x228445186290d7e))) (q (q (w 0x3ec00085e10bbe 0x2fc45488a506ae 0x21c42d80e7003e 0x228404788a281f7) (w 0x15320b9c5e10bbe 0x3ec05fc0bf023e 0x6de232816e81f7 0x2aac11a80d9037a)) (q (w 0x3ec05f835705e2 0x21c42d801f01ce 0x21e16281ba803f 0x2fe1b986211211) (w 0x236c47f887d1909 0x1a5c2c58a3d0d6e 0x183c0e085a081cf 0x7062a18c2c81f7))))) (q (q (q (q (w 0x22a442d81d31145 0x74e016890e839f 0xef40b682c1146d 0x7f20b6c283070e) (w 0xaea0f0c11b0c52 0x250a0f9c63103ea 0x9ac01c41fd8bca 0x76c1f882668073)) (q (w 0x540ab41db8c32 0x53a00ac019002e 0x157c00a40178506 0x663b385850416) (w 0x1de03b80810035 0x7e41ed408185be 0x316c42b414f8536 0x82e00f88948407))) (q (q (w 0x1eea109c29b08a5 0x520e3c1c70e46 0x4f2111c49905ea 0x71c2ff413d852e) (w 0x28419a8014838f 0x2a400a423b8d9a 0x5b40f989a48153 0x40c0f381e482db)) (q (w 0x144414b808301ee 0x2340c4813c8107 0x92c13741e58a22 0xc3413080da83cf) (w 0x8d40778c4305e2 0x216c40084e306ae 0x1be206dc1e50a66 0x135c29b82610b3a)))) (q (q (q (w 0xd5c11a80ef05e2 0x27406d41f381da 0x92606c820c81b7 0x218c4d48b87038d) (w 0x3a41068699059e 0x26ec120827d0492 0x223c0bf86ad0d62 0x20e42b80830ffa)) (q (w 0x92606c816f0469 0x83434c81c71351 0x9f429a824901d2 0x5fc1208d130752) (w 0x20c44441c786ae 0x2002041c09d01b6 0x20c299820b03e6 0x684046813c81b7))) (q (q (w 0x7cc3ff413d8a32 0x36c00186cd124a 0x14cc42d40db8106 0x20c06d80e503e7) (w 0x7dc1f2801481b7 0x7e41a541f78322 0xe640c48135061e 0x92e06d808d052e)) (q (w 0x9040e38047044d 0x92c3fe817f1376 0x219c44786ad1112 0x36c42b8887111a) (w 0x305410640838106 0xefa125c0d905da 0x46c366823b03ce 0x20c34685610732)))))) (q (q (q (q (q (w 0x1c1409640838426 0xa0c0b641e7824e 0x5b6367868d070e 0x82c40040838106) (w 0x9941c886068427 0x23414b82bf046e 0x298a130c1fb04ee 0x9a2132c50d080e)) (q (w 0x99e041862903f6 0x36c041853303a9 0x8b206dc0db0016 0x2eb2116c07b010a) (w 0x7ec09942698d12 0x20c099c2d70536 0x4645c840db81b6 0x9041b7822701e2))) (q (q (w 0x5fc4dd83570752 0x17443fe888b07ee 0x98442b86bf0baa 0x223c34489d103f6) (w 0x9dc314888910ce 0x36c13388870106 0x9a416189b481b7 0x1a242b08a0711d2)) (q (w 0x1b3417282770c52 0x4cc04180db04c3 0x19fc0f140db8106 0x4ce479867911de) (w 0xb5c18f8037124d 0x43c543830283c7 0x9a64c182fc84cf 0xce431880570409)))) (q (q (q (w 0x1a2c33b867f0d96 0x2994450426b8b4e 0x26e40ed82e084df 0x2c7402d85e50c6e) (w 0x76e2b5826a80b7 0x26c445081e91355 0x92a02dcb1d00b6 0x76c10384e30682)) (q (w 0x88c0a1805b1146 0xebc0bc817502e2 0xd5c1ce836f0d5a 0x14cc2b580db114a) (w 0x177c57088a280b7 0x14cc06d856b00b6 0x22841eb8c7a80b7 0x3b42ec85e109ae))) (q (q (w 0x16c44a82130002 0x5202dc0db0a66 0x62c12c426b8b72 0x1f9410284c1096a) (w 0x15ac10c806b15c2 0x9e4117824d03d2 0x22542a6820d0672 0xd641a881730002)) (q (w 0x229416b8037075e 0x36c356805b0a66 0x41b0889480b7 0x216c0ea88a30bbe) (w 0x16e06d805b0a66 0x936355853702dd 0x1b1434f857b0029 0x284366868b0ab2))))) (q (q (q (q (w 0x15842bd823a84b3 0x1a3402d86cd06de 0x9142f5803880b7 0x12f436686291176) (w 0x19d434f826a8073 0x99436288ab0cca 0x1b3406d868b0ab2 0xe414a40a18142)) (q (w 0xe606d85df0142 0xeb41d38357006d 0x7cc11dc05b0143 0x1f4664424586c2) (w 0x9ae1b0885a84cb 0x16c12280a10011 0x964004405b8002 0xe6402d823b0002))) (q (q (w 0x177c29988a280b7 0x27440f940a181b6 0x16c11d80a10bb2 0x16c1cc80388477) (w 0x87455c40398476 0x6740ed817480b7 0x14dc12441db8ad6 0x17c4260805b09c6)) (q (w 0xaac2c885330fca 0x36c01c82a5053e 0x2bdc052809080b7 0x10dc0c587a904b6) (w 0x1f9414e856b0982 0x36c15585330123 0x9aa02dc05b0072 0x16e02d821d8a66)))) (q (q (q (w 0x6f411dc4d505e1 0x12645083570092 0x36c048c2ab0121 0x36c29980490072) (w 0x4184821d00b6 0x164413740498142 0x6f411d886880b7 0xd8c51440a186ae)) (q (w 0x132c0ee80b3033a 0x2284050809083bb 0x73c06d803900b6 0x225402485b50d5a) (w 0x30a02dc0010a66 0x216c1098173015e 0x84429981d504de 0x36c024805b0bc2))) (q (q (w 0x16e04e80498072 0xaac02d81a5043d 0x1584024803901b6 0x27400440398092) (w 0x2602480390006 0xd5c2a781db0fc1 0x2406d868b0ac6 0xe600488890732)) (q (w 0xb7c0b48af71261 0x1f8426088f30316 0x81c4dd854f053a 0x5fc06d839d06ae) (w 0x2b2a024c0090ffa 0x86453080d103de 0xaac48f806b0e3a 0x88c0ec830680b7))))))) (q (q (q (q (q (q (w 0x16c3f087a90316 0x13a4025800910ce 0x243fe804901b6 0x223444480390732) (w 0x243568bb10012 0x33403e801a8073 0x12ec25a80a50286 0x5d43d48171013e)) (q (w 0x1260c581f70726 0x344c233829f0075 0x1f63fe805b82fe 0xd5c2a787e10092) (w 0x22244438867111e 0x24600480db0072 0x162444585f105c5 0x9e443e8bd9045e))) (q (q (w 0x27e03a8156813b 0x13040ac81a315ee 0x1f84052c29d0316 0x8341a8854f075e) (w 0x2440038467013a 0x223444786ad06de 0x27600480db1112 0xeb2048c3990121)) (q (w 0x1f840488007014a 0x36c444809d0ed6 0x14b401940918012 0x12d413240338aee) (w 0xce416f82dd0036 0x5fc3fe8071040a 0x12ec04c8bd50066 0x1f8400a818b08ba)))) (q (q (q (w 0xd5c2a785670ada 0x24429d8867111e 0x2406d8889110e 0x2d4c592401b8072) (w 0x248c5eb845f0dce 0x1ff2019c475088e 0x14b401980718836 0x6c00385771a2e)) (q (w 0x219c44780910a76 0xe400488871112 0x124103400781b6 0xe741d4836f0266) (w 0x1c1ab854f0fc2 0x6e00480db1112 0x5fc3fe83990091 0x153c3f0801b0067))) (q (q (w 0x2406d888906ae 0x6c2c680708037 0x36c4448007110e 0x6f419e401b8012) (w 0xdbc02487fc8073 0x26ec1d4829f0076 0x6c433888f0482 0x22241ab854f0fc2)) (q (w 0x1f84019800901b6 0x36c44483570a9e 0x17ac49b401b8012 0x255c0ab8029037e) (w 0x3c433286770296 0xb5c1cc8cdb030e 0x2400386290036 0x38457a815a8037))))) (q (q (q (q (w 0x8340fb80d90132 0xa7c01d87fd033a 0xebc24e836f053a 0x1ab412085770752) (w 0x1f8429d8867111e 0x2406d83570a9e 0x1afc56183068053 0x117444380391116)) (q (w 0xa740448cc88067 0x1ff41cc81f70066 0x221c014817902fe 0xd5c2a787e10ad6) (w 0x6c06d8889000e 0x7744c240298012 0x242c687fd03c6 0x2ca2019c68901b6))) (q (q (w 0xee155891f0f22 0x1f8412384951655 0x52c4918bd70076 0xe6421c81870ffa) (w 0xb5c01b888b0066 0x6c29d8029011e 0x18a444480db10ce 0x1654003c009000e)) (q (w 0x122003c0070ac2 0x272c1fb839917fa 0x23c1ab854f0fc2 0x17844458a65110e) (w 0x36c00385df111a 0x23c1ab807d0012 0x29944438867111e 0x177c44685e11116)))) (q (q (q (w 0x6e00480db000e 0x1b3417281fd0029 0x6c44440298c52 0x222c4e584030052) (w 0x1c2ef85e1111a 0x77a003c00901b6 0x1ab42c0401b8ef2 0x1a34004800710ae)) (q (w 0x9d42f885aa8053 0xbac0568255036a 0xb3433c866b05ba 0x60c4f18a2b1116) (w 0x98c19183870d9e 0x1a340038857069a 0x215c367825f0012 0x24346888d000e))) (q (q (w 0x17c459b83808067 0x12cc36784ad07c6 0x4341a68b9a8077 0xec4458ac70072) (w 0x11fc29d8bd7185a 0x215c44685df10ce 0x2444380db000e 0x54c00a841908ba)) (q (w 0xcc3fe851b137e 0x215c367868d0052 0x52014c009000e 0x35c434f89bf129e) (w 0x1c42b86cf071a 0xa600480290c52 0xa4019c00b10ad 0x2ccc003c009000e)))))) (q (q (q (q (q (w 0x8f40ff8a1c8013 0x262b580088053 0x62c66480a90195 0xec25780148077) (w 0x28da024c2891992 0xeea038c12304ba 0x5ba028c19f00a2 0xcb203ec92b156e)) (q (w 0x7a4646408981b2 0x2464958587059a 0xc4a024c18b0091 0x2663b7825505ba) (w 0xf8c183804d0035 0x16ec11281568037 0x2960f98856813b 0x1a4c038818d0649))) (q (q (w 0x314c0ab40718506 0x1424262895912a6 0x2b648080148153 0x143446880bd0029) (w 0x7b405a8218815f 0x2f623188d6816b 0x42061cb030dc5 0x151c06dc8c1131e)) (q (w 0x43633284e681e3 0xb7c141822d0399 0x192a099c6ad058e 0x144c00c4153831a) (w 0x18200cc6d3097a 0xe5462f406182fa 0x1a5c29386aa82b3 0x5a614982b082b7)))) (q (q (q (w 0x14844ce84170ba1 0x46c346862903f6 0x69609182548307 0xc5a03bc0770269) (w 0x20404341bf852e 0x1a4413b81fb062a 0x256403b4081852e 0x1de08382970312)) (q (w 0x9a2043c39517cd 0xe1455f8cc712de 0x7e454e41cd8646 0x55a0e7c95902ae) (w 0x5203dc08500f6 0x1d1c44940858772 0x15d45eb85c683ab 0x27c06541d98a6a))) (q (q (w 0x21d204fc18b15ee 0xb7425a40cb8472 0x776016880283b7 0x77e2168c250825) (w 0xbc20f1c1b310cd 0x170a0f7c8c70dde 0xc42020c5c10082 0x9740d241f383ea)) (q (w 0xe1418883bb05ba 0x1b417641a58506 0x2304104890880db 0x2444c41f78022) (w 0x19f453541fd916e 0x57c118803105e6 0x7ec13b826d0506 0xd6c30782ca8063))))) (q (q (q (q (w 0x1f1429f862482bf 0x2264038885e83ff 0x69c06c81f6840b 0x84613c8152834f) (w 0x229210ec3850506 0x1c2210fc5fd16fa 0x31fc13b81fb04ae 0x25464588a30447)) (q (w 0x11941ce8b510ba6 0x21ba116c69717d6 0x2442c423b98c6 0x24454423d90ca) (w 0x28c14a4245912a 0x2e1c0144247916e 0xb3c4d48a1d0a5a 0x1e9430f80528053))) (q (q (w 0x4439f89091182 0x9661a78afc80a7 0x96e43580091105 0x1b61ad80f500d9) (w 0x2e8c46b8575155d 0x3d634b89af0a5a 0x18a12ec58b01f5 0x83e34b8b15041e)) (q (w 0x1ea12fc371036d 0x156c27d8435099a 0x9dc347850d097a 0x2444b4265880e) (w 0x22c02442699162 0x217c62488a28093 0x994018885a8117 0x6cc50888668063)))) (q (q (q (w 0x2a4a0d9c87710d6 0x144c4ac816900f6 0x317431a812484cb 0x7841938182824b) (w 0x78601688968307 0x3b40b2812f13bd 0x1c9c3ba822a825f 0xff2097c0ed025e)) (q (w 0x1dfc0208c4f0c3e 0x10639b872d0e7e 0x4b40118045025d 0x8da011c0ed024e) (w 0x25640a9807b03ea 0x55a022c283070a 0x291435a412f95ee 0x73a0a9c62103da))) (q (q (w 0x5ac09741658506 0x112097c1970592 0x65e42c816b84da 0x73e10282771422) (w 0x14cc42b8071110d 0x2f220e7c1cf040b 0x6b62a181ad19fe 0x2240d6852d03d5)) (q (w 0x7c45be88c10a6a 0x73c631821f0a86 0x318c0d941cf8ae2 0x73c1ce8b51012a) (w 0x2450888928367 0x1c0168132839f 0xd1c0c1889e8267 0x7f42998571039e)))))))) (q (q (q (q (q (q (q (w 0x5b445b41cf8366 0xa0c0dd41fd90be 0x1ec0c18865007e 0x9dc29981fb12b2) (w 0x224a0fec1b303fa 0x14cc0fe8237800e 0x1843f441fd8366 0x71c11380490232)) (q (w 0x8dc43b88b7182e 0x344c1ce8b510a66 0x71e0bf824106ae 0x7ec4ac807b0049) (w 0x305c00a422784ee 0x89c0e34125824a 0xa7410689a9036a 0x2d44689824104fa))) (q (q (w 0xe741ab817f0d62 0x73c299823703fa 0x130409741b38366 0x217402a87e7025f) (w 0x71e1398c8680ab 0x65e08d80a9032d 0xa20e7c11b02d5 0x65c10241fd8a6a)) (q (w 0x78c054886a832f 0x8161ce8b51012a 0x176c2c58b5d0051 0x6d430581c704d2) (w 0x96c4d48a1d0a6a 0x9f4102820d046e 0x1ac45a88d130482 0xe741ab817f0a66)))) (q (q (q (w 0x3162014c1b3032e 0x230429a808917de 0x87c0f88543012a 0x1a5c0e08c63135e) (w 0x14d462c41978ae2 0x15d40ec84f28383 0x11d42bb41c786be 0x197c62741d98a82)) (q (w 0x842bb82ef09d6 0x79c4f3878f0946 0x14b40e087510e6a 0x49c08c812d0a6a) (w 0xb402a402183b2 0x176c0e081e7044f 0x14cc0cb82370042 0x70c18e4021917a))) (q (q (w 0x22f40e086e7044e 0x8dc2ba8c2d17ae 0x840be8533032e 0x79c2ed822683cf) (w 0x65c11b802102fa 0x279c03040218a66 0x1860e080e917de 0x38c07486050381)) (q (w 0x89e01081e783b2 0x3a41138121038d 0x73c42940218042 0x14cc0cb82370042) (w 0x1c2a010c1b30052 0xeec0fa80350246 0x1a340c681a502ca 0x22e41c28283069a))))) (q (q (q (q (w 0x8dc0108b511616 0x6cc0148533032e 0x2d440bf81e68043 0xf343304035873a) (w 0xb3c06c8699006a 0x344c120827d041a 0xd5c0bf86b116a2 0xa40cb8021073a)) (q (w 0x303c42c40218366 0xd604588988053 0x2254045c00b10b1 0x8401a80310247) (w 0xd662488568063 0x43406f80c10029 0x63c289828f144e 0xd64e18034821b))) (q (q (w 0xd40b2c07110b5 0x12f4286857e806b 0x1fc4011817902ca 0x242447f82810a76) (w 0x36401a80530c42 0x22a2011c12300da 0x8c004823d1892 0xd409140238246)) (q (w 0x84018802301da 0x216c09988a88047 0x28c43240319146 0x216c136821c806b) (w 0x2c0b380e480a7 0x263c29d8053097a 0x2192029c4e9034e 0xc4005885f04c2)))) (q (q (q (w 0x9dc0b5403180a6 0x14e451885b1112 0x43400bc01710ad 0x384076805301cb) (w 0xc601180210062 0x9b408d80451111 0x10f41088d02808b 0xa0c02280010a6e)) (q (w 0x21bc42d826d070a 0x2172029c06d01b2 0x2c602885301ce 0x2d92091c5b5005a) (w 0x301442e84610c1a 0xcc016800b0246 0x36407880530006 0x216a029c5b500da))) (q (q (w 0x38407680e5008a 0x5b4454404580a6 0x2c01a405390b6 0x14c01ac0030066) (w 0x840118031008a 0x2184624889a8047 0xc00c888e8063 0x2184452819b0062)) (q (w 0x5200cc0210046 0x8e0ef855307c2 0x2d0c276811907fd 0x432018c4410a8e) (w 0x322c111404581c2 0x1140f1888d0ba6 0xb2c232839d16a2 0x14e2029c00306ae)))))) (q (q (q (q (q (w 0x1d043c0879b0062 0xc029825900da 0x119411c839d16a2 0x2652029c3570596) (w 0x8b40368d0312e6 0x2d4443785d306e2 0x119411c8697073a 0x14e02983570596)) (q (w 0x1ec0ab8a93048d 0x144c086811101fe 0x3962748003046e 0x1a088c0490189) (w 0x228c45481238306 0x8400c805301ca 0x5ec02487e080a7 0x78c0ad8c8b0a3a))) (q (q (w 0x4ac1ce8b51008a 0xc1ab82cb08ca 0x151c616887081cb 0x346274133888a) (w 0x176c09988d70b8e 0x197c16881c30e5a 0xbb4178873702de 0xe745a8825900da)) (q (w 0xb2c232812b017e 0x1243f2400d86ae 0x56c645851d02f6 0x3407680e510de) (w 0xd5c165812b08ca 0x8da006c39d16a2 0x4ae00180e5808a 0x54161853b02a1)))) (q (q (q (w 0xfdc202802509da 0x255421a81f909b6 0x12f403d8157131a 0x144c14980ff0236) (w 0x4ac17881b5021a 0x961ab8003046e 0x2fbc45784650261 0xc6c02382cf143a)) (q (w 0x38c60b8049018a 0x2d44437835701d2 0x162c07d84d3073a 0x1c0e9802d1142) (w 0x3401285b51152 0x4ae00c802100a6 0x92c1d48c170221 0x22842c580fb0256))) (q (q (w 0x22a4003802d03a6 0x14c2da800d004a 0xd5c1ce802116a2 0x328c057400d8032) (w 0xb542868693031e 0x3b40228025910e 0x2a44444053801a 0x3b402980af912a)) (q (w 0x212029c00d0042 0x1ec08d84bd131a 0x4340c780ff144e 0x8e40f740858a26) (w 0x8d426b82f10b3a 0xd5c077806d027e 0x3bc042802481df 0x2bc00c8053001a))))) (q (q (q (q (w 0x3400c802101de 0x28c44f401980a6 0x2dc44f40539386 0x641228053000e) (w 0x782006c021001a 0xa428989c3065e 0x92200cc9c3001a 0x1b41788239037a)) (q (w 0x861ab80ed0a6e 0x2dc0454029804a 0x6600680190052 0xa610280a91129) (w 0x1c944ac812f0fc5 0xa4054889510b2 0x1cfc06181f680a7 0x1784107815f1352))) (q (q (w 0x4fc4358897037a 0x3a4014802d0152 0x132014c05301c6 0x51c00a84b307c6) (w 0x238c2d181ab08e6 0x9e414388ff0a76 0x14bc29b81130022 0x3640368021027e)) (q (w 0xbe4450818d01da 0x78c444802110b6 0x25ac05e40218052 0x444d78ac70bba) (w 0x83c0af89a903ee 0x36a029c697037a 0x4bc0a185a30a76 0x1b406c87250fc2)))) (q (q (q (w 0x2160f1809510ae 0x23fc008854503f9 0x4609f86970d6e 0x22344d781fd055d) (w 0x1a5c008861d0f3a 0x254029888b110e 0x572008c1e3027e 0x269412a87330692)) (q (w 0x177c5b5888d0402 0x95c4958091059a 0xa62045c385031a 0x14ec0ba878d025e) (w 0x1e744db861d11fe 0xe140c684070b1e 0xba465c40918be2 0x2d410a865f00ca))) (q (q (w 0x177c0a981ed056a 0x35458a8091111a 0x384071808b0022 0x221c42b888b010a) (w 0x25434b80530a66 0xa4010813f03c6 0x39a008c019001a 0x26a40fb80f10c1a)) (q (w 0xcbc107815f01d6 0x32a00cc1bd0bc2 0x2c42e402186ae 0x1b41244029805a) (w 0x8e42328045010b 0x64014835717d6 0x21ca00cc5130d2e 0x6600c8c61005a))))))) (q (q (q (q (q (q (w 0x6600c8c0f16a1 0xa601e806d0041 0x4845a1897302b5 0xa401ecc8b05a6) (w 0xcc1ab8beb08ca 0x223c0f185710d2e 0xf200cc0190006 0x1a5c1ab8beb08ca)) (q (w 0x3400c80108067 0x183407381f68033 0x1b42f0820f1082 0x1b640ab403d81b2) (w 0xb3429d801d030e 0x145e683c91146 0x14dc0c685df12e6 0xb4444800109ae))) (q (q (w 0x1a5c42d83851142 0xa403680d901e2 0x65c0d34005843e 0x3c401e800503e2) (w 0x87c03680d90052 0x1cec61186dc800b 0x83c0af89a903ee 0x222401688a1037a)) (q (w 0x3a4076821f0066 0x1df4018401d81c6 0x6b429a81ff03d6 0x1a5c0f88b7d032e) (w 0x8ec10f8005003a 0x1600680110032 0x144c44f85730fc5 0x1fba008c4bd1386)))) (q (q (q (w 0x4400381af0332 0x3b40724011923e 0x31240b04019800a 0x3400c8011047a) (w 0x90406e4011800a 0xd5c0bf86b11a26 0x58200cc1bd1352 0xb413480190152)) (q (w 0x14cc4494019819e 0x91400c8007003b 0x46002800d0022 0x8dc289832f0069) (w 0x28c45840198006 0xc11b8019005a 0x75c23280388033 0x1400c80108053))) (q (q (w 0x17840144019801a 0x21cc02d402986ae 0xa401683571142 0x134c00c8011001a) (w 0x178429a80388063 0xa8434e89708067 0x27ec10d82171246 0x4bc3f7806b02fa)) (q (w 0x2194019835b12b2 0x178463084d31152 0xce0de89a908d6 0x17840de8b690071) (w 0x17c260803a806b 0x122a01cc2f70fb6 0x1ac0be82a713f6 0x1784630829d0072))))) (q (q (q (q (w 0xee0de89a908d6 0xc443ed81db0071 0x18c10d81e900d6 0x81c60b83990076) (w 0xcc34685e110b6 0xc40de89a9000a 0xe600680110032 0xee1c186a11a21)) (q (w 0xd41a68039070a 0x44002800d0066 0xce01884d30032 0x248c36e849f005d) (w 0x5f44fd80e300c2 0x21cc02a806b0e4a 0xc401680331142 0x3600c8011001a))) (q (q (w 0x22e41c6834d0075 0x140068b511616 0x3400381d4801b 0x3d2002c0050032) (w 0x162c12e8535056a 0xb4508880514b2 0x31c29987fd03ba 0x244058697100e)) (q (w 0x3600280b71002 0x1400680710fed 0x2aa006c0050ffe 0x200400684e904ca) (w 0x3408d80c9000a 0x44091880a8023 0x38405d4011800a 0x8e40b4810d0086)))) (q (q (q (w 0x31c00587f706ae 0x1427480ab100e 0x13a440080ab03ba 0x204c0114019800a) (w 0xb400c880b0662 0x200405584bd0a26 0x4408d800d09d2 0x31c07a4019800a)) (q (w 0x1fda011c005100e 0x7c429a802302d6 0x77408e858b038a 0x1400888050236) (w 0x2011c019001a 0x8c3fe402f887a 0x444028543005e 0x8e0068019000a))) (q (q (w 0x1a64381802701e5 0x92c10687871352 0xea429683ab0a6a 0x305c02480c503b2) (w 0x162c07d8571100e 0x44402811d03ba 0x134c06387f706ae 0x14011880b000e)) (q (w 0x4a4195800d0032 0x3600280231016 0x2002008c5e10141 0x1fda00cc005016e) (w 0x340ee832f181e 0x200400c80ab0a26 0x2a411f4019800a 0x143ff80050032)))))) (q (q (q (q (q (w 0x201c06380528047 0x642f080010052 0x9e0028023001a 0x4a4013803b1015) (w 0xd401487f7069a 0x8c00685e10002 0x14dc2834027800a 0x42a185df12e6)) (q (w 0x1c3fe880b0a5e 0x14011802703ba 0x4f4002c019001a 0x660408004801b) (w 0x2b2011c0770009 0xc3a013c511057a 0xbe14b80510642 0x6bc018c5330415))) (q (q (w 0x6401180831126 0x14cc4464033800a 0x150c21e8202806b 0x245415981348073) (w 0xe429a852d0312 0x31c2a18035011a 0xa5c0118019023e 0x660198697000a)) (q (w 0x64105808d1af1 0xba00cc005052e 0x141368d4906de 0x62017c0190066) (w 0xbc1058003068a 0x3444a4019800a 0x6401188870a66 0x340f28004801b)))) (q (q (q (w 0x16ec2fc802a801b 0x1400cc189044a 0x8602180208047 0x4fc08f80c70b9a) (w 0x14349802709d2 0x8c00680e11556 0x9c2998856804f 0x843ae40278152)) (q (w 0x13a409f811f018e 0x340708aab000a 0x86013885b0046 0x1400481070039) (w 0x2401088a90046 0x761b780668013 0x2600285110011 0x14004850f0031))) (q (q (w 0x40c64f81568033 0x14004801901ee 0xc8c0d481cc8013 0x142888193057a) (w 0x1c4c0e040098012 0x13bc4d18973009e 0x14d41b8807d05a2 0x7c46a485430596)) (q (w 0x34002811f018e 0x3084086401986ae 0x32010c11f0282 0x25fa011c3570a9e) (w 0x9e0ce81070a2e 0x2400280230fc6 0x225a011c0091716 0x47c063801300a6))))) (q (q (q (q (w 0x8c00281611136 0x221a015c00d0012 0x8c42c802b0c22 0x14004820b0047) (w 0x138451380de8057 0x41c0d086830652 0x32017c0050a2a 0xbc44b4033865e)) (q (w 0x11f442c85150066 0x24002802b0ae2 0x17c4768136805f 0x934042823301c2) (w 0xdc434b80110342 0x14bc29b82390226 0x47c063888706ae 0x11f442c889b001a))) (q (q (w 0xac0d780050ae2 0x46004802f000e 0x140a080290fcd 0x441ab854f0002) (w 0x14004820b001a 0xac01380048057 0x4014800c804f 0xcbc01040298022)) (q (w 0x9c00680050a2a 0x4dc03c81568043 0x41c47a8959044a 0x1405c80278312) (w 0x8601080110002 0x2400280190415 0x8444780071126 0xa1200cc0110002)))) (q (q (q (w 0x289c2f1801b0aaa 0x2fac30588eb097a 0x224c0ca85710d2e 0x44000800d000e) (w 0x640048021000a 0x401080291116 0xe3c32940198022 0x224c16484c10776)) (q (w 0xc8c0088001000e 0x2401080190406 0x1d6c0ab4029800a 0x55407087570286) (w 0x67c0148089153a 0x35245be836f0c3a 0x2c2f8820b03e2 0xc8c44780071126))) (q (q (w 0x1400480190406 0xa600880010042 0xa410580531115 0x3408f80c70016) (w 0x444780071126 0x8400c82030022 0xada008c0050012 0x178426980b90162)) (q (w 0x3400988ab000a 0x12cc00d40138022 0x2401140198c26 0x1a4430e8d768037) (w 0x224c4468b7d0b1e 0x3400885df0bb2 0x14cc00d8013000e 0x19a41be8b9c8037))))))))) (q (q (q (q (q (q (q (w 0x242c07b89570292 0x26dc40c81570d22 0x6c10582950b1e 0x342ef8013000a) (w 0x8600480110bb2 0xd2c0a480190509 0x20640ab86911216 0x163c4db80210006)) (q (w 0x1400d820b052a 0x342ef80090026 0xc200cc0110bb2 0x222c44b801b8006) (w 0x442f080130032 0x16002800d0012 0x4143ff40098216 0x1402c400d800a))) (q (q (w 0x6ec2e4828a8023 0x140fc829b0462 0x660f480088027 0x272010c1b70595) (w 0x14440598189086e 0x2cc5054023800a 0x4b2014c0050a22 0x62c0d1402b80d2)) (q (w 0x1fc0ab402f800a 0x14180403180ea 0xe600283048067 0xbea01dc0050605) (w 0x141f6403d800a 0x11600280f88087 0x452024c0050201 0x141b6404f800a)))) (q (q (q (w 0x14e002840c80a3 0x72202ac00505ad 0x142074059800a 0x17e002841080b7) (w 0x106a030c00506c5 0x142104063800a 0x1b6002842a80cf 0x1ce2038c005086d)) (q (w 0x145944075800a 0x1e6002844280ef 0x1132025c0050095 0x1423b407d800a) (w 0x206002847880ff 0x132a041c0050929 0x1419d4085800a 0x22e002822e8113))) (q (q (w 0xb8a046c00504a1 0x140474091800a 0x176002805c811f 0x52a04ac00504c5) (w 0x1407e409d800a 0x2ae002831e8143 0x43a056c0050165 0x140bb40b1800a)) (q (w 0x2d600281d08167 0xda05cc0050485 0x1414d4037800a 0x2f600281ca8177) (w 0x4e2061c0050299 0x1408440c5800a 0x32e002814e8193 0x99a067c00502e5))))) (q (q (q (q (w 0x142b140d5800a 0x260c6af8156800b 0xd6410440d99902 0x13e4460890906a2) (w 0x2c6058815681b7 0x91206ec007113d 0x33200fc801003e 0x55a04bc0970062)) (q (w 0x31402a80810142 0x30c13980130176 0x1d040e040138166 0x22244d784670103) (w 0x2abc54f869710ce 0xdc047802d111a 0x4fc01280b38026 0x96016823709d2))) (q (q (w 0x200405580ad00b5 0x9434980530a66 0x31664b822a8187 0x21bc45180cf1606) (w 0x14cc009808f0b22 0x1dc40618b5700b2 0x2a7c39d873f0e46 0xdc2c88467155e)) (q (w 0x4c01284e9027e 0x164406240c3816e 0x962998024818b 0x13a401280b70489) (w 0x223c05940258186 0x2c0c06240b3805a 0x1cfc391877100b2 0x2d5c2338aaf0e76)))) (q (q (q (w 0x164406e85df153e 0x4fc0168887006e 0x34047889910d6 0x97a006c013004a) (w 0xb2c1d4829f054a 0x8dc0558185075e 0xb402985910ffa 0x30e01b801300aa)) (q (w 0x4c04781b11009 0x314012801a818b 0x95200dc00d0186 0x16e404888f102b2) (w 0x19c418587850182 0xb4029866d0cde 0x1ea2012c18f0be2 0x14ec30e86530c2a))) (q (q (w 0xe7c3f088c11212 0x17c4009829d0556 0x162029c02d097a 0x164410c821500d2) (w 0x15418c40598026 0x1a4012830e80d3 0xeb41b7805903d2 0x1cec1a6872300a6)) (q (w 0x2cc55784670042 0x223411b85df153e 0xdc0168591111e 0x6e009801b011e) (w 0x4c0008533019d 0x6c001800d0036 0x177c101400d801a 0xb4052401b90be)))))) (q (q (q (q (q (w 0x3442c80b7001a 0xb400d4021812a 0x13a40068013011e 0x362006c0950042) (w 0x232009c5170312 0x1a4c04280ab017a 0x64428880d88037 0x1dbc00d876b0fc2)) (q (w 0x1a4c055800506de 0xd3404e803c8037 0x2641b783a9017a 0x2ec065806d0626) (w 0x2a400d87fd0096 0x34349803700aa 0x13c05a80328037 0x2ac009402180a2))) (q (q (w 0x1ec0c580868027 0x1bc4ac807d0fc6 0x12c05d8697171a 0x221c43580130ffe) (w 0x4fc02a86ad0036 0x16a00dc00d006e 0x32c01081570092 0x1a4c02880550176)) (q (w 0x6e00d80ae8043 0x44010804b0fed 0x6c42b885b10b2 0x2f412a4011801a) (w 0x11403f803d0686 0x1dba00dc0c902ae 0x1c418981570072 0x32c05d869300aa)))) (q (q (q (w 0x42012c04b0043 0x18400d402d8a66 0x21400280ab0196 0x333200dc6931002) (w 0x1f9405580ad033a 0xdbc00d83ad0556 0xdc3498801000a 0x6e45608270800b)) (q (w 0x6e02a8257054a 0x49c06b837909ad 0x8540328c970dba 0x130432a40338432) (w 0xe7c3f282cb0c16 0x7a4019829d0556 0x1b541b7861d16d6 0x1cec34b88c111fe))) (q (q (w 0x1545b7801b0e7e 0x2d5c067886f1142 0x1ab40028037153e 0x25c3d44039801a) (w 0xaac3f284c10316 0xca01ec071053a 0x1cec01e83ad003a 0x6c34b8aaf0e7e)) (q (w 0x4fc02a80390a76 0x2d5c067886f1142 0x1401b8021153e 0x160068011005a) (w 0x1fdc05580290fed 0x34002885b004a 0x1604a80110612 0x4ea008c0a10161))))) (q (q (q (q (w 0x15403e81f5051a 0x714157401b852e 0x162c46088ff06e2 0x222a00ec5430bb6) (w 0x7429988030036 0xd200ec00d018e 0x6e00d8543037e 0x15405d81290621)) (q (w 0x6c40281fb0d22 0x9c101401b803a 0x217427485db0002 0x6fc42f401d801a) (w 0x150c00d87f7003a 0x7d467c401b800a 0x2ec02a807d0176 0x15dc0378bbc803b))) (q (q (w 0x14d411d821f171a 0x1a5c002854302fe 0x19c14686de804b 0x46c30e804300fa) (w 0x2ec02a854311fe 0x9e002800d00a2 0x2bbc3b780bd067d 0x80c2ec8c0503f6)) (q (w 0x15405d8025004e 0x1b54002801b09d2 0x24a00dc00d0d5a 0x1a5c29a81f108ce) (w 0x87c01b80258a86 0x1fda013c0c7000a 0x4e00d80270026 0x1411d821f0049)))) (q (q (q (w 0x109a013c17f004b 0x1c94373858b179e 0x2c9422381eb00d6 0x2f5c49185771792) (w 0x17c1ec40298a86 0x1304018890705b2 0xa40bc817d0fb6 0x34430885310ba)) (q (w 0x14d4143804312b2 0x178446088ff0a5a 0x134c009802710ba 0x34002801b0a86) (w 0x9601b80248027 0x3442e85e10405 0x13a40098025004f 0x4e04a801b000a))) (q (q (w 0x49a00dc0750cc1 0x162c00d81170b2e 0x2a7c39d84e90426 0x22944508697049e) (w 0x4c42d8037155e 0xffa012c00d000a 0x248c08b8b8108aa 0xae004802a8053)) (q (w 0x944b880290dc6 0x2a7c491873f0efe 0xdc557801d019e 0x13a410988a1049e) (w 0x1a5c26988a510de 0x34002801310b6 0x1a4418a4025812a 0xce05d802d83f6))))))) (q (q (q (q (q (q (w 0x222400080cf121e 0x4c02a8005004a 0x4e05b8005801a 0x432012c00d112e) (w 0xc44580358086 0x960068025000a 0x15c40ca88ed01b1 0x55a01cc0ab000a)) (q (w 0x95403080110452 0x5d40a2829100ae 0x63c038817116d6 0x1ffc02a81290ab6) (w 0x328201cc0050072 0x14bc073403d815a 0x11c02040458a6e 0x93c557858b017e))) (q (q (w 0xb444c40418d2e 0xdc02a889b0082 0x199c49b402d8176 0x51406a809b04aa) (w 0x2e40ae816302ae 0x271a008c01100aa 0x18416583af0c5a 0xdbc0c38011069a)) (q (w 0x11444c80db0bd6 0x21ac01a818f110e 0x2a7c00284bd00aa 0x1a5c1278039005a) (w 0xdc0128aaf1136 0x4600988590026 0x2264016c0550065 0x9400885db0bc2)))) (q (q (q (w 0x46002800b0026 0x1400180350ff9 0x4c09e80048027 0xd400240138022) (w 0x6e5eb801a8067 0x1cc05f8d030e76 0xb455782950b16 0xcc4478867006e)) (q (w 0xc2748697049e 0xe60128011000a 0xc01c8033002d 0x4e0098011000a) (w 0xc2b888eb0079 0x1ff40558011000a 0x4400280030066 0x1cc681801a802f))) (q (q (w 0x4434b80250b16 0xac36e401b8e76 0x1cec4b887810052 0x2abc00d89230e82) (w 0x223c4338037153e 0x1a5c12780170066 0x4c2f080050006 0x9a001c011004a)) (q (w 0x1400180330016 0xe009801109d2 0x2ec02a839703e5 0x8444f40058d1a) (w 0x8dc0038a470002 0x3400185b5003a 0x2ec02a807c8017 0xc45b8007000a))))) (q (q (q (q (w 0x172002c00b005a 0xc4058893007e 0x4600182368017 0x264a009c0630015) (w 0xd34106803b0502 0xaac3b5854f0666 0xba00bc003000a 0x1f4c00dc4c10062)) (q (w 0x119c0218959002e 0x2542f087f7006e 0x7c0098803100e 0x2c02a801100a2) (w 0x2e001800d000a 0xc00582210219 0x2e008800b0146 0x29c15c84c1013d))) (q (q (w 0xec00b80610fde 0x5fc23389590086 0x1442f0809510ca 0xc02a88b11172) (w 0xfc005800d000a 0xd445440118006 0x1e2008c0030022 0x1c9438e82ab14c2)) (q (w 0x273c0024013800a 0x2422f81c0803b 0x248c2ef882b03b2 0x14025811702fe) (w 0x12cc0264009801a 0x167c092808b07c2 0x7e1cc80550bd6 0x22ac009801b0fd1)))) (q (q (q (w 0xce40f48009003e 0x5fc491805512b2 0x1400580110096 0x1a640404009801a) (w 0x119c2c58bd90cc2 0x4e00285e104a6 0x94c009853512ed 0x1f9c04181808027)) (q (w 0x34c5c084550026 0x49c38e8c3f00ee 0x248c00880090a5a 0x34005804b02fe) (w 0xf943ee4009800a 0x5c00a8399137a 0x17841bb891d08ce 0x2443d8873001e))) (q (q (w 0x15400880510086 0x34002800b02fe 0x46400c80888013 0x1f6c392871d01a2) (w 0x1442989590036 0x2442e85e10006 0x2c02580950022 0x1e2004c00d000a)) (q (w 0x247c155801d0f22 0x444ac801b0fca 0x2284067892310de 0x91404a885b006e) (w 0xc002800b0012 0x8dc00880a3001a 0x12c12240098006 0x2e0018005001a)))))) (q (q (w 0x202a007c4d30011 0x37400580030046 0x2445885e10002 0x340028003001e) (w 0x178400080dd016e 0x3c00480051162 0x3c003800d0006 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h14 h15 h28 h41 h44 h46 h58 h59 h60 h62 h64 h75 h78 h79 h81 h91 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3931,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z980 91),(R u100 Z1796 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z181,Z4094,Z181,Z181⟩,(R u21 Z1140 21),(R u37 Z1972 37),(R u121 Z2945 121)⟩,⟨Z495,Z1338,(R Z2220 u75 75),Z3412⟩,⟨Z797,Z1583,(R Z2484 u110 110),Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4006,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1018,(R u100 Z1852 100),Z2824⟩,⟨⟨(R Z296 u69 69),Z4133,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1188,(R (R Z2032 u36 36) u56 56),(R u121 Z3144 121)⟩,⟨Z566,(R u91 Z1425 91),(R u46 (R u37 Z2284 37) 46),Z3488⟩,⟨(R u78 Z816 78),Z1609,(R (R Z2563 u58 58) u178 178),Z3753⟩⟩,⟨⟨⟨Z87,Z4037,Z87,Z87⟩,(R u21 Z1049 21),(R u37 Z1879 37),(R u120 Z2896 120)⟩,⟨Z392,(R u120 Z1223 120),(R u120 (R u100 Z2056 100) 120),Z3258⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u85 Z1481 85),Z2387,Z3525⟩,⟨Z901,Z1656,(R (R Z2615 u59 59) u179 179),Z3818⟩⟩,⟨⟨⟨Z146,Z4073,Z146,Z146⟩,(R u21 Z1083 21),(R u46 (R u37 Z1910 37) 46),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨Z459,Z1288,(R Z2166 u110 110),Z3323⟩,⟨(R (R u78 Z722 78) u110 110),(R u78 Z1529 78),(R u79 Z2418 79),Z3608⟩,⟨(R Z931 u81 81),(R u100 Z1749 100),(R u60 Z2662 60),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3935,(R u1 Z9 1),(R u1 Z9 1)⟩,Z990,(R u100 Z1800 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u100 Z185 100),Z4115,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1156 85),(R u101 Z1986 101),(R u121 Z3036 121)⟩,⟨Z499,(R u91 Z1372 91),(R u100 Z2251 100),Z3420⟩,⟨(R u79 (R u78 Z804 78) 79),(R u79 Z1587 79),Z2488,Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1024,(R u100 Z1862 100),(R u120 Z2837 120)⟩,⟨⟨(R u79 Z335 79),Z4140,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1196,(R u100 Z2044 100),(R u62 (R u46 Z3178 46) 62)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1432,(R Z2325 u110 110),Z3496⟩,⟨Z820,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2588,Z3757⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4042,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),(R u120 Z2901 120)⟩,⟨Z403,(R u120 Z1228 120),(R u121 Z2100 121),Z3262⟩,⟨(R u78 Z651 78),(R u85 Z1493 85),Z2399,Z3551⟩,⟨Z908,(R u37 (R u1 Z1666 1) 37),(R (R Z2620 u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨Z155,Z4082,Z155,Z155⟩,(R u85 Z1105 85),(R u101 Z1934 101),(R u121 Z2933 121)⟩,⟨Z473,Z1305,Z2170,Z3328⟩,⟨(R u79 Z765 79),(R u78 Z1540 78),(R u79 Z2426 79),Z3612⟩,⟨Z936,(R u100 Z1753 100),Z2677,Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3987,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1002,Z1811,(R Z2776 u56 56)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4119,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1167 85),(R u101 Z1996 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u78 Z503 78),(R u91 Z1389 91),(R u100 Z2258 100),Z3428⟩,⟨(R u79 Z808 79),(R u91 Z1592 91),Z2541,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4025,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1037,(R u100 Z1867 100),(R u120 Z2841 120)⟩,⟨⟨Z353,Z4147,Z353,Z353⟩,Z1213,(R u100 Z2048 100),Z3226⟩,⟨Z607,Z1447,(R u46 Z2340 46),Z3503⟩,⟨(R u21 (R u1 Z847 1) 21),Z1635,Z2592,Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1068 85),(R u101 Z1894 101),(R u120 Z2907 120)⟩,⟨(R u1 Z408 1),(R u57 Z1245 57),Z2112,Z3300⟩,⟨(R u79 Z660 79),(R u62 Z1504 62),Z2409,Z3559⟩,⟨Z923,(R u101 (R u65 Z1698 65) 101),Z2642,Z3868⟩⟩,⟨⟨⟨Z172,Z4086,Z172,Z172⟩,(R u85 Z1109 85),(R Z1957 u110 110),(R u121 Z2937 121)⟩,⟨(R Z480 u14 14),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3359⟩,⟨(R u79 (R Z773 u75 75) 79),Z1557,Z2435,Z3635⟩,⟨(R Z957 u27 27),Z1757,(R u120 (R u100 Z2685 100) 120),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3997,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1014 u28 28) u148 148),(R u100 Z1847 100),Z2798⟩,⟨⟨(R u78 Z288 78),Z4126,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1171 85),(R u101 Z2000 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z521,(R u91 (R Z1393 u75 75) 91),(R u100 Z2267 100),Z3449⟩,⟨(R u79 Z812 79),(R u91 (R u79 Z1598 79) 91),Z2551,Z3747⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4029,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1041,(R u37 Z1873 37),Z2858⟩,⟨⟨(R Z377 u136 136),Z4160,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u120 Z1218 120),Z2052,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z614 u75 75),(R u21 Z1462 21),(R u46 (R Z2351 u14 14) 46),Z3519⟩,⟨Z896,Z1651,Z2606,Z3811⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4069,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1077 21),(R u101 Z1901 101),(R u120 Z2911 120)⟩,⟨(R u65 Z437 65),(R u121 Z1268 121),Z2147,Z3318⟩,⟨(R u78 Z718 78),(R u62 Z1515 62),Z2414,Z3601⟩,⟨Z927,Z1729,Z2647,Z3901⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4090,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1129,(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨Z488,Z1331,Z2204,Z3378⟩,⟨Z777,(R (R Z1578 u15 15) u27 27),Z2467,Z3642⟩,⟨(R u91 Z970 91),Z1782,Z2700,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3932,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z982 91),(R u100 Z1797 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u100 Z182 100),Z4101,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1142 21),(R u37 Z1973 37),(R u121 Z2980 121)⟩,⟨(R u78 Z496 78),Z1339,(R Z2221 u75 75),Z3415⟩,⟨(R (R Z799 u14 14) u15 15),(R u91 Z1584 91),(R Z2485 u110 110),Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4015,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1020,(R u100 Z1853 100),Z2826⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4134,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1190,(R (R Z2034 u36 36) u56 56),(R u121 Z3150 121)⟩,⟨Z567,(R u91 Z1426 91),(R u37 Z2290 37),Z3491⟩,⟨(R u78 Z817 78),Z1614,(R (R Z2565 u58 58) u178 178),Z3754⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,(R u21 Z1050 21),(R u37 Z1880 37),(R u120 Z2897 120)⟩,⟨Z400,(R u120 Z1224 120),(R u120 Z2057 120),Z3259⟩,⟨(R u79 (R u78 Z645 78) 79),(R u85 Z1487 85),Z2388,Z3545⟩,⟨Z903,Z1657,(R (R Z2616 u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨Z147,Z4074,Z147,Z147⟩,(R u21 Z1085 21),(R u37 Z1911 37),(R u121 Z2930 121)⟩,⟨Z462,Z1293,Z2167,Z3325⟩,⟨(R (R u78 Z723 78) u110 110),(R u78 Z1532 78),Z2420,Z3609⟩,⟨(R Z932 u81 81),(R u100 Z1750 100),(R (R Z2670 u36 36) u56 56),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3939,(R u1 Z10 1),(R u1 Z10 1)⟩,Z992,(R u100 Z1801 100),Z2753⟩,⟨⟨(R u100 Z186 100),Z4116,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R u121 Z3037 121)⟩,⟨Z500,(R u91 Z1374 91),Z2253,Z3424⟩,⟨(R u79 (R u78 Z805 78) 79),Z1588,(R u57 Z2490 57),Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4021,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1029,(R u100 Z1864 100),(R u120 Z2838 120)⟩,⟨⟨(R u79 Z343 79),Z4141,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1199,(R u120 Z2045 120),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1434,(R u46 Z2330 46),Z3498⟩,⟨Z822,(R (R Z1630 u64 64) u160 160),Z2589,Z3765⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4043,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1060 85),(R u101 Z1890 101),(R u120 Z2903 120)⟩,⟨Z404,Z1229,(R u121 Z2102 121),Z3263⟩,⟨(R u78 Z654 78),Z1496,(R Z2404 u15 15),Z3553⟩,⟨Z920,(R u37 (R u1 Z1672 1) 37),Z2627,Z3825⟩⟩,⟨⟨⟨Z158,Z4083,Z158,Z158⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R u121 Z2934 121)⟩,⟨Z474,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2188,Z3351⟩,⟨(R u79 Z770 79),(R u78 Z1543 78),(R u79 Z2427 79),Z3613⟩,⟨Z942,(R u100 Z1754 100),(R u120 (R u100 Z2679 100) 120),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3989,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1010 u28 28) u148 148),Z1817,(R u120 Z2791 120)⟩,⟨⟨(R u78 Z284 78),Z4123,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1168 85),(R u101 Z1997 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u78 Z504 78),(R u91 (R Z1390 u75 75) 91),(R u100 Z2260 100),Z3430⟩,⟨(R u79 Z809 79),(R u79 Z1595 79),Z2544,Z3692⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4026,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1038,(R u100 Z1868 100),(R u120 Z2842 120)⟩,⟨⟨Z372,Z4148,Z372,Z372⟩,Z1214,(R u120 (R u100 Z2049 100) 120),Z3231⟩,⟨Z611,(R u21 Z1449 21),(R u62 (R u46 Z2341 46) 62),Z3505⟩,⟨(R u21 (R u1 Z849 1) 21),Z1643,Z2593,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4065,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1073 85),(R u101 Z1895 101),(R u120 Z2908 120)⟩,⟨(R u1 Z414 1),(R u57 Z1254 57),Z2117,(R u120 Z3310 120)⟩,⟨(R u78 Z702 78),(R u62 Z1507 62),Z2411,Z3560⟩,⟨Z924,(R u101 (R u65 Z1703 65) 101),Z2644,Z3895⟩⟩,⟨⟨⟨Z173,Z4087,Z173,Z173⟩,(R u85 Z1110 85),Z1958,(R u121 Z2938 121)⟩,⟨(R Z481 u14 14),Z1325,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3372⟩,⟨(R u79 Z774 79),Z1562,(R u46 Z2437 46),Z3637⟩,⟨(R Z962 u27 27),Z1758,(R u120 Z2686 120),Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3999,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R (R Z1015 u28 28) u148 148),(R u100 Z1848 100),(R Z2804 u126 126)⟩,⟨⟨(R u78 Z290 78),Z4127,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1180,Z2009,(R u57 Z3117 57)⟩,⟨(R (R Z533 u15 15) u27 27),(R u91 Z1421 91),(R Z2272 u124 124),Z3471⟩,⟨(R u79 Z813 79),(R u79 Z1599 79),Z2557,Z3749⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4033,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1044 21),(R u37 Z1874 37),(R u120 Z2887 120)⟩,⟨⟨Z382,Z4161,Z382,Z382⟩,Z1219,(R u120 Z2053 120),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z615 u75 75),(R Z1470 u157 157),Z2382,Z3521⟩,⟨Z897,Z1653,Z2607,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4070,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57)⟩,⟨(R u65 Z441 65),(R u121 Z1271 121),Z2152,Z3319⟩,⟨(R (R u78 Z719 78) u110 110),(R u62 Z1518 62),(R u79 Z2415 79),Z3603⟩,⟨Z928,Z1732,(R u60 Z2649 60),Z3903⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4091,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1130 21),(R u37 Z1969 37),(R u121 Z2942 121)⟩,⟨Z489,Z1335,Z2217,Z3380⟩,⟨Z794,(R (R Z1579 u15 15) u27 27),Z2471,Z3644⟩,⟨(R u91 Z971 91),Z1785,(R u37 (R u21 Z2710 21) 37),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3933,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z985 u81 81),(R u100 Z1798 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u100 Z183 100),Z4102,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1143 21),(R Z1983 u167 167),(R u121 Z2981 121)⟩,⟨(R u78 Z497 78),Z1340,(R Z2222 u75 75),Z3417⟩,⟨(R (R Z800 u14 14) u15 15),(R u91 (R u79 Z1585 79) 91),Z2486,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4017,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1021,(R u100 Z1859 100),(R Z2829 u56 56)⟩,⟨⟨(R u79 Z331 79),Z4135,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1193,(R u100 Z2042 100),(R u62 (R u46 Z3166 46) 62)⟩,⟨Z570,(R u91 Z1428 91),(R u101 Z2317 101),Z3493⟩,⟨(R u78 Z818 78),Z1620,(R (R Z2567 u58 58) u178 178),Z3755⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4040,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1052 21),(R u37 Z1882 37),(R u120 Z2898 120)⟩,⟨Z401,(R u120 Z1226 120),(R u121 Z2093 121),Z3260⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1488 85),Z2390,Z3546⟩,⟨Z904,Z1658,(R (R Z2618 u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨Z149,Z4078,Z149,Z149⟩,(R u85 Z1103 85),(R u46 (R u37 Z1913 37) 46),(R u121 Z2931 121)⟩,⟨Z463,Z1294,(R Z2168 u110 110),Z3326⟩,⟨(R u79 Z754 79),Z1537,(R u79 Z2421 79),Z3610⟩,⟨(R Z933 u81 81),(R u100 Z1751 100),(R u120 Z2674 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3981,(R u1 Z11 1),(R u1 Z11 1)⟩,Z995,Z1808,(R u62 Z2770 62)⟩,⟨⟨(R u100 Z187 100),Z4117,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1159 85),(R u101 Z1988 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z501,(R u91 Z1385 91),(R u100 Z2254 100),Z3425⟩,⟨(R u79 (R u78 Z806 78) 79),(R u79 Z1589 79),Z2511,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4023,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1033,(R u100 Z1865 100),(R u120 Z2839 120)⟩,⟨⟨(R u79 Z346 79),Z4142,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1205 u56 56),Z2046,Z3211⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1437,(R u62 (R u46 Z2332 46) 62),Z3500⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2590,Z3767⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),(R u101 Z1891 101),(R u120 Z2904 120)⟩,⟨Z405,Z1235,(R u121 Z2106 121),(R u120 Z3298 120)⟩,⟨(R u79 Z656 79),Z1500,(R Z2406 u15 15),Z3555⟩,⟨Z921,(R u37 (R u1 Z1678 1) 37),Z2639,Z3854⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4084,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨Z475,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3353⟩,⟨(R u79 (R Z771 u75 75) 79),(R Z1548 u126 126),(R u79 Z2428 79),Z3632⟩,⟨Z943,Z1755,(R u120 Z2680 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1011 u28 28) u148 148),(R u100 Z1845 100),(R u120 Z2792 120)⟩,⟨⟨Z286,Z4124,Z286,Z286⟩,(R u85 Z1169 85),(R u101 Z1998 101),Z3105⟩,⟨Z505,(R u91 (R Z1391 u75 75) 91),Z2262,Z3441⟩,⟨(R u79 Z810 79),(R u91 (R u79 Z1596 79) 91),Z2547,Z3694⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4027,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1039,(R u100 Z1869 100),Z2849⟩,⟨⟨(R Z374 u136 136),Z4149,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u120 Z1215 120),(R u100 Z2050 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z612 u75 75),(R u21 Z1452 21),(R u62 (R u46 Z2343 46) 62),Z3506⟩,⟨Z883,Z1645,Z2594,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4066,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1896 101),(R u120 Z2909 120)⟩,⟨(R u1 Z417 1),(R Z1256 u27 27),(R u46 Z2135 46),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u78 Z705 78),Z1511,(R u79 Z2412 79),Z3561⟩,⟨Z925,(R u101 (R u65 Z1704 65) 101),Z2645,Z3898⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4088,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1111 85),(R u37 Z1959 37),(R u121 Z2939 121)⟩,⟨(R Z484 u14 14),Z1328,Z2198,Z3375⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R Z1574 u15 15) u27 27),(R u46 Z2439 46),Z3639⟩,⟨(R u91 Z967 91),Z1763,(R u100 Z2689 100),Z3923⟩⟩⟩,⟨⟨⟨⟨Z35,Z4001,Z35,Z35⟩,Z1016,(R u100 Z1849 100),Z2806⟩,⟨⟨(R u78 Z291 78),Z4128,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1182,Z2011,(R u57 Z3118 57)⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 Z1422 91),Z2276,Z3473⟩,⟨(R u78 Z814 78),Z1606,Z2560,Z3750⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4035,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1046 21),(R u37 Z1875 37),(R u120 Z2888 120)⟩,⟨Z385,Z1220,(R u120 (R u100 Z2054 100) 120),Z3246⟩,⟨(R Z616 u75 75),(R u85 Z1475 85),Z2383,Z3522⟩,⟨Z898,Z1654,Z2610,Z3816⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4071,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1080 21),Z1905,(R u57 Z2925 57)⟩,⟨(R u65 Z450 65),(R u121 (R u91 Z1274 91) 121),(R Z2164 u110 110),Z3321⟩,⟨(R (R u78 Z720 78) u110 110),(R Z1521 u14 14),Z2416,Z3604⟩,⟨Z929,(R Z1734 u36 36),Z2651,Z3904⟩⟩,⟨⟨⟨Z178,Z4092,Z178,Z178⟩,(R u21 Z1131 21),(R u37 Z1970 37),(R u121 Z2943 121)⟩,⟨(R u78 Z491 78),Z1336,(R Z2218 u75 75),Z3388⟩,⟨Z795,(R u91 Z1580 91),(R Z2482 u110 110),Z3645⟩,⟨Z972,(R Z1787 u36 36),(R u37 (R u21 Z2716 21) 37),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3934,(R u1 Z7 1),(R u1 Z7 1)⟩,Z989,(R u100 Z1799 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z184,Z4114,Z184,Z184⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R u121 Z2982 121)⟩,⟨(R u78 Z498 78),(R u91 Z1369 91),Z2250,Z3418⟩,⟨(R (R Z801 u14 14) u15 15),(R u91 Z1586 91),(R Z2487 u110 110),Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4019,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1022,(R u100 Z1861 100),(R Z2830 u56 56)⟩,⟨⟨(R u79 Z334 79),Z4136,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1194,(R u120 (R u100 Z2043 100) 120),(R u62 (R u46 Z3168 46) 62)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1431,(R u101 Z2320 101),Z3495⟩,⟨(R u78 Z819 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2586,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4041,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1057 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2899 120)⟩,⟨Z402,(R u120 Z1227 120),(R u121 Z2096 121),Z3261⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1490 85),Z2394,Z3548⟩,⟨Z906,Z1659,(R (R Z2619 u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨Z152,Z4081,Z152,Z152⟩,(R u85 Z1104 85),(R u101 Z1932 101),(R u121 Z2932 121)⟩,⟨Z469,Z1296,(R Z2169 u110 110),Z3327⟩,⟨(R u79 Z764 79),(R u78 Z1538 78),(R u79 Z2424 79),Z3611⟩,⟨(R Z934 u81 81),(R u100 Z1752 100),(R u100 Z2676 100),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3983,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1001,Z1809,(R u62 Z2771 62)⟩,⟨⟨Z188,Z4118,Z188,Z188⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R u121 Z3039 121)⟩,⟨(R u78 Z502 78),(R u91 (R Z1388 u75 75) 91),Z2256,Z3427⟩,⟨(R u79 (R u78 Z807 78) 79),(R u91 (R u79 Z1591 79) 91),(R u121 Z2516 121),Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4024,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1036,(R u100 Z1866 100),(R u120 Z2840 120)⟩,⟨⟨(R Z349 u69 69),Z4143,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1206 u56 56),(R u120 Z2047 120),Z3225⟩,⟨Z605,(R Z1446 u124 124),(R u62 (R u46 Z2335 46) 62),Z3501⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2591,Z3769⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1064 85),(R u101 Z1892 101),(R u120 Z2906 120)⟩,⟨Z406,(R u57 Z1242 57),(R u121 Z2109 121),(R u120 Z3299 120)⟩,⟨(R u79 Z657 79),Z1501,(R Z2408 u15 15),Z3557⟩,⟨Z922,(R u101 (R u65 Z1692 65) 101),Z2641,Z3866⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4085,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1108 85),(R u101 Z1941 101),(R u121 Z2936 121)⟩,⟨Z479,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3357⟩,⟨(R u79 (R Z772 u75 75) 79),Z1553,Z2429,Z3633⟩,⟨Z946,Z1756,(R u100 Z2683 100),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3995,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1013 u28 28) u148 148),(R u100 Z1846 100),(R u120 Z2795 120)⟩,⟨⟨(R u78 Z287 78),Z4125,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1170 85),(R u101 Z1999 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z516,(R u91 (R Z1392 u75 75) 91),(R u100 Z2264 100),Z3443⟩,⟨(R u79 Z811 79),(R u91 Z1597 91),Z2548,Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4028,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1040,(R u100 Z1870 100),Z2850⟩,⟨⟨(R Z375 u136 136),Z4153,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u120 Z1217 120),(R u120 Z2051 120),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z613 u75 75),(R u21 Z1458 21),(R u62 (R u46 Z2346 46) 62),Z3517⟩,⟨Z894,Z1650,Z2600,Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4068,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R u101 Z1898 101),(R u120 Z2910 120)⟩,⟨(R u1 Z420 1),(R u121 (R u91 Z1265 91) 121),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3317⟩,⟨(R u78 Z714 78),(R u62 Z1513 62),Z2413,Z3598⟩,⟨Z926,Z1712,Z2646,Z3900⟩⟩,⟨⟨⟨Z175,Z4089,Z175,Z175⟩,(R u85 Z1112 85),(R u37 Z1960 37),(R u121 Z2940 121)⟩,⟨(R u78 Z486 78),Z1329,Z2201,Z3376⟩,⟨(R u79 (R Z776 u75 75) 79),(R (R Z1576 u15 15) u27 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩,⟨Z969,Z1765,(R u120 (R u100 Z2692 100) 120),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4003,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1017,(R u100 Z1850 100),Z2823⟩,⟨⟨(R u78 Z293 78),Z4132,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1187,Z2020,(R u121 Z3143 121)⟩,⟨Z565,(R u91 Z1423 91),(R u46 (R u37 Z2278 37) 46),Z3475⟩,⟨(R u78 Z815 78),Z1608,(R (R Z2562 u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1048 21),(R u37 Z1878 37),(R u120 Z2890 120)⟩,⟨Z391,(R u120 Z1221 120),(R u100 Z2055 100),Z3257⟩,⟨Z617,(R u85 Z1478 85),Z2385,Z3524⟩,⟨Z899,Z1655,Z2613,Z3817⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,(R u21 Z1081 21),(R u46 (R u37 Z1907 37) 46),(R u57 Z2927 57)⟩,⟨(R Z455 u75 75),(R u121 (R u91 Z1277 91) 121),(R Z2165 u110 110),Z3322⟩,⟨(R (R u78 Z721 78) u110 110),Z1527,(R u79 Z2417 79),Z3606⟩,⟨(R Z930 u81 81),(R Z1735 u36 36),(R u60 Z2656 60),Z3905⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4093,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1133 21),(R u37 Z1971 37),(R u121 Z2944 121)⟩,⟨(R u78 Z492 78),Z1337,(R Z2219 u75 75),Z3390⟩,⟨Z796,(R u79 Z1582 79),(R Z2483 u110 110),Z3649⟩,⟨(R u91 Z979 91),(R Z1788 u36 36),(R u37 (R u21 Z2719 21) 37),Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
