import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2603530 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12550824091) (lf 1153045214564942040) (lf 83572547584016)) (node (lf 936828446616682632) (lf 118211393167559) (lf 2056419) (lf 16107462768)) (node (lf 119859250946194) (lf 123709085573321) (lf 3293443) (lf 13422649416)) (node (lf 12684992677) (lf 6376104027) (lf 3293515) (lf 12684992677))) (node (node (lf 9463472261) (lf 139100905971885) (lf 2039977) (lf 10201096216)) (node (lf 29139004465157) (lf 1477224663142137864) (lf 17114833147) (lf 15771959336)) (node (lf 794649) (lf 5839151123) (lf 3293467) (lf 138552827412566)) (node (lf 3288703017) (lf 68725987057693) (lf 3440987) (lf 3288703017))) (node (node (lf 11208351879) (lf 17114325175) (lf 16980517101) (lf 12214255644)) (node (lf 47830433718291) (lf 14832771277) (lf 1139548160517701820) (lf 138550545711156)) (node (lf 12148121765) (lf 972894631594852500) (lf 3309867) (lf 16644964464)) (node (lf 1482805) (lf 1135028616763703500) (lf 3178861) (lf 1482805))) (node (node (lf 84122371432581) (lf 11953832472922519257092) (lf 140203907735727) (lf 12080930868)) (node (lf 14429642899) (lf 14966989007) (lf 141304359002337) (lf 14228676692)) (node (lf 10920688686960707141640) (lf 136903762043093) (lf 3440961) (lf 10920688686960707141640)) (node (lf 12282405017) (lf 140202833862863) (lf 3187075) (lf 12282405017)))) (node (node (node (lf 1597573) (lf 68723570860061) (lf 1859781) (lf 98965710602256)) (node (lf 1812111379) (lf 963883583378350274) (lf 1859763) (lf 16912769148)) (node (lf 6241361941) (lf 123709085556937) (lf 3449251) (lf 139651399532616)) (node (lf 15906218125) (lf 14832853147) (lf 3391829) (lf 15906218125))) (node (node (lf 10000375941) (lf 4228341815) (lf 893035) (lf 117657945423896)) (node (lf 83418980732527781374738436) (lf 1679555) (lf 17114816699) (lf 139649252048936)) (node (lf 417827) (lf 14698602707) (lf 3178789) (lf 131956428636256)) (node (lf 7583703057) (lf 68725718491165) (lf 3211615) (lf 7583703057))) (node (node (lf 13356032135) (lf 175926021685296) (lf 15906480301) (lf 14227767324)) (node (lf 47832446984211) (lf 15906611405) (lf 1720444884832075870) (lf 109963377180726)) (node (lf 1368103) (lf 52232641372183) (lf 3473717) (lf 17047683198)) (node (lf 1387137825643986964) (lf 53332690001999) (lf 3375473) (lf 1387137825643986964))) (node (node (lf 110511187435657) (lf 13490495621) (lf 1657386792662171728) (lf 1597603)) (node (lf 14429905047) (lf 16040714439) (lf 141304224751857) (lf 15033983072)) (node (lf 1333091880732491784) (lf 123709622509721) (lf 3178821) (lf 1333091880732491784)) (node (lf 12148088985) (lf 14967070935) (lf 3416479) (lf 12148088985)))) (node (node (node (lf 1335443) (lf 4094009373) (lf 196819964149798) (lf 131951059927056)) (node (lf 1220629) (lf 1646665) (lf 17249018073) (lf 100066832859176)) (node (lf 122056126677134) (lf 123709085524113) (lf 3383707) (lf 131955623329876)) (node (lf 11745419407) (lf 53332555817045) (lf 3539285) (lf 11745419407))) (node (node (lf 1543577607) (lf 8523341871) (lf 1941739) (lf 131951596797976)) (node (lf 99516071190661) (lf 1053962173398220994) (lf 1711436586065559612) (lf 109963242962996)) (node (lf 1466531) (lf 1531274456545771588) (lf 3408169) (lf 16107044971)) (node (lf 1080961229026328744) (lf 139103322218715) (lf 3490145) (lf 1080961229026328744))) (node (node (lf 22541666164743) (lf 811075) (lf 8523751535) (lf 1925148)) (node (lf 10268893331) (lf 1695823) (lf 14093884496544365527102) (lf 12214689846)) (node (lf 3691323431) (lf 1540282755446259734) (lf 3408183) (lf 3691323431)) (node (lf 34638307581975) (lf 69825364418639) (lf 3482023) (lf 34638307581975))) (node (node (lf 112161729912964) (lf 1630279) (lf 17248952497) (lf 14228414548)) (node (lf 1677910025) (lf 8781650092566125265038) (lf 1157564759124410608) (lf 2031683)) (node (lf 1433763) (lf 136904298930389) (lf 3424585) (lf 1433763)) (node (lf 100067639099544) (lf 17114587351) (lf 3539325) (lf 100067639099544)))) (node (node (node (lf 2483101701) (lf 68723570810925) (lf 2040049) (lf 10939990040)) (node (lf 46732801122323) (lf 1477224663142154308) (lf 8389615707) (lf 116559507521576)) (node (lf 6509797401) (lf 5839167571) (lf 3375385) (lf 123159664394326)) (node (lf 16040452239) (lf 53332555767885) (lf 3473751) (lf 16040452239))) (node (node (lf 4765048839) (lf 140200551866551) (lf 68727060930637) (lf 286748)) (node (lf 810731505810817156) (lf 6241755205) (lf 139104127525053) (lf 12080472116)) (node (lf 29139809902597) (lf 1531274456545656852) (lf 3522857) (lf 16912449643)) (node (lf 3691405331) (lf 139103322218701) (lf 3424615) (lf 3691405331))) (node (node (lf 40134926016521) (lf 1859779) (lf 8523735119) (lf 17046683676)) (node (lf 14429659287) (lf 7449862223) (lf 1153061708313116862) (lf 138550679928886)) (node (lf 819750800968704162) (lf 999917878962077846) (lf 3522871) (lf 819750800968704162)) (node (lf 1396149973036613654) (lf 15101321435) (lf 3391859) (lf 1396149973036613654))) (node (node (lf 13892706439) (lf 47833655336967) (lf 811091) (lf 15033720928)) (node (lf 10268876937) (lf 62127843418185) (lf 3195139) (lf 17046683715)) (node (lf 3288703013) (lf 136904298930377) (lf 3162443) (lf 3288703013)) (node (lf 12819341499) (lf 1585320401457348688) (lf 3441023) (lf 12819341499))))) (node (node (node (node (lf 1106053) (lf 1548349) (lf 1153045214564942032) (lf 9663905808)) (node (lf 936845489248256140) (lf 113812943986823) (lf 2056403) (lf 2031651)) (node (lf 33537051025429) (lf 114912858284177) (lf 3326211) (lf 131954818023496)) (node (lf 11611185293) (lf 6376087635) (lf 3342667) (lf 11611185293))) (node (node (lf 10000343173) (lf 103916332548268) (lf 1646761) (lf 13087473688)) (node (lf 46731190509573) (lf 7969930299079227113608) (lf 16980599003) (lf 131952670539816)) (node (lf 1297089471120080912) (lf 14430150867) (lf 3211553) (lf 139652339056726)) (node (lf 7583703085) (lf 68725718556749) (lf 3178845) (lf 7583703085))) (node (node (lf 13355835527) (lf 17114325167) (lf 139104396091597) (lf 548892)) (node (lf 30238247673863) (lf 15906513101) (lf 1153060608667254972) (lf 139650057355316)) (node (lf 11611185285) (lf 990909030104334484) (lf 3375413) (lf 138554572243056)) (node (lf 33538661720085) (lf 1826911) (lf 3309933) (lf 33538661720085))) (node (node (lf 92919001325701) (lf 11953868503918561476612) (lf 1080995317913600174) (lf 12214255651)) (node (lf 118209782145171) (lf 16040730831) (lf 141304358969585) (lf 14362001475)) (node (lf 1333091880732508196) (lf 119311441764505) (lf 3473729) (lf 1333091880732508196)) (node (lf 16711606453) (lf 15101321423) (lf 3219847) (lf 16711606453)))) (node (node (node (lf 1204359) (lf 4094074925) (lf 1941701) (lf 100065222246416)) (node (lf 5570224147) (lf 927851487757353094) (lf 1728691) (lf 17046683683)) (node (lf 6241624093) (lf 132506252353741) (lf 3482023) (lf 117661971955796)) (node (lf 4228259887) (lf 14967070875) (lf 3424597) (lf 4228259887))) (node (node (lf 11074117765) (lf 8523341883) (lf 909419) (lf 123155503644696)) (node (lf 99516071190675) (lf 1695939) (lf 2072701) (lf 100067638165556)) (node (lf 811043) (lf 14430134419) (lf 3227941) (lf 16644833376)) (node (lf 132503030849681) (lf 105180088500219139439820828) (lf 3318163) (lf 132503030849681))) (node (node (lf 7305658333200028598407) (lf 565315) (lf 139104127393965) (lf 14362001436)) (node (lf 47832446984199) (lf 14832738445) (lf 1720444884832075838) (lf 116560447045686)) (node (lf 30239724216359) (lf 1540282755446358086) (lf 3506485) (lf 139654889193596)) (node (lf 1387141674136010772) (lf 69825498701911) (lf 3408241) (lf 1387141674136010772))) (node (node (lf 7379454313395251101828) (lf 14295867589) (lf 1657386792662171696) (lf 13422362659)) (node (lf 118209782145159) (lf 13893165199) (lf 141304224751841) (lf 1597547)) (node (lf 10994736881380318609442) (lf 119311441666201) (lf 3260741) (lf 10994736881380318609442)) (node (lf 16711590057) (lf 17114587355) (lf 3441021) (lf 16711590057)))) (node (node (node (lf 1597587) (lf 8389107757) (lf 196819158614054) (lf 16644177936)) (node (lf 46730922074131) (lf 44535120453701) (lf 2040025) (lf 11274838056)) (node (lf 122058542629014) (lf 132506252353681) (lf 3178773) (lf 16644735060)) (node (lf 16040452263) (lf 68725718605909) (lf 3359063) (lf 16040452263))) (node (node (lf 4764803079) (lf 69823216705591) (lf 1958123) (lf 16644243480)) (node (lf 117108257235077) (lf 5436448837) (lf 14020088513050138345532) (lf 116560312827956)) (node (lf 1859747) (lf 1531274456545771540) (lf 3424553) (lf 16108052592)) (node (lf 3691421747) (lf 139103053766869) (lf 3514795) (lf 3691421747))) (node (node (lf 40134925950983) (lf 1614019) (lf 7584211023) (lf 16107044892)) (node (lf 118207768879251) (lf 6376005711) (lf 1153061709118554334) (lf 15772074038)) (node (lf 2751782919) (lf 999917878962176198) (lf 3424567) (lf 2751782919)) (node (lf 1396149973036711974) (lf 12913288357932669026382) (lf 3506545) (lf 1396149973036711974))) (node (node (lf 9731956871) (lf 47834058006599) (lf 1007715) (lf 14362001443)) (node (lf 1261021641035644936) (lf 1712209) (lf 1157564758855909600) (lf 2031811)) (node (lf 1532079) (lf 123709622493337) (lf 3457353) (lf 1532079)) (node (lf 136351657132200) (lf 17114587343) (lf 3359103) (lf 136351657132200)))) (node (node (node (lf 4630585349) (lf 68723570810909) (lf 1974473) (lf 92369177608216)) (node (lf 29139004497941) (lf 12101424440460528091144) (lf 8389615675) (lf 117659019165736)) (node (lf 237585) (lf 6107603027) (lf 3408153) (lf 15772336214)) (node (lf 1450033) (lf 68725987057749) (lf 3490135) (lf 1450033))) (node (node (lf 10134560903) (lf 17114325179) (lf 68727060930605) (lf 1335324)) (node (lf 954862087049461892) (lf 7315497029) (lf 1153060609606910172) (lf 15772057652)) (node (lf 10773096719422698307588) (lf 121510330785941) (lf 3162411) (lf 16913358972)) (node (lf 12550840499) (lf 139103053717709) (lf 3457383) (lf 12550840499))) (node (node (lf 40134926082057) (lf 1613893) (lf 8523735087) (lf 11274616867)) (node (lf 118207768879239) (lf 7449731087) (lf 1148555359906676926) (lf 139650191573046)) (node (lf 783718705347707014) (lf 999917328870719638) (lf 3359035) (lf 783718705347707014)) (node (lf 11437260579116744491030) (lf 123710025162959) (lf 3424627) (lf 11437260579116744491030))) (node (node (lf 927837190414786694) (lf 4899528711) (lf 811059) (lf 1335403)) (node (lf 972861642219094152) (lf 44535388905489) (lf 3227907) (lf 17047249022)) (node (lf 7315267629) (lf 123709622395033) (lf 3195211) (lf 7315267629)) (node (lf 12685107379) (lf 123710025212113) (lf 3473791) (lf 12685107379))))) (node (node (node (node (lf 1204357) (lf 4094124085) (lf 1153045214564909264) (lf 9663963152)) (node (lf 936845489248256136) (lf 118210990497927) (lf 2056371) (lf 2031779)) (node (lf 51129237069845) (lf 132506252353743) (lf 3350935) (lf 16644636744)) (node (lf 12684992653) (lf 104576584825608357357961242) (lf 3359055) (lf 12684992653))) (node (node (lf 11074084997) (lf 138551150198956) (lf 16712081609) (lf 109961363914776)) (node (lf 46732801187861) (lf 12175328519692063703106) (lf 16980598971) (lf 16644374568)) (node (lf 303139) (lf 14698586323) (lf 3244321) (lf 15033262176)) (node (lf 3288670225) (lf 51132995575837) (lf 3277149) (lf 3288670225))) (node (node (lf 11208417415) (lf 1144019321196298414) (lf 16980484301) (lf 1597468)) (node (lf 47830433718279) (lf 14027432077) (lf 2089087) (lf 12214362166)) (node (lf 12148056197) (lf 990910679573102740) (lf 3391797) (lf 139654083887216)) (node (lf 1387141674136125476) (lf 53332690034775) (lf 3244399) (lf 1387141674136125476))) (node (node (lf 110511187370117) (lf 14295834821) (lf 1974385) (lf 12215148598)) (node (lf 12282159239) (lf 14027448463) (lf 141304358969569) (lf 14362894422)) (node (lf 1333088032240467976) (lf 123709622509769) (lf 3522881) (lf 1333088032240467976)) (node (lf 12282306713) (lf 17114603743) (lf 3375485) (lf 12282306713)))) (node (node (node (lf 1335431) (lf 4094074909) (lf 129757540286628) (lf 109960827043856)) (node (lf 10134659219) (lf 963880284776317062) (lf 137454121795762) (lf 17046986878)) (node (lf 14966513807) (lf 123709085556881) (lf 3514795) (lf 123159530176596)) (node (lf 7449485359) (lf 9224371956933029675162) (lf 3473749) (lf 7449485359))) (node (node (lf 13221666949) (lf 4228309039) (lf 876643) (lf 10201423896)) (node (lf 117108257235091) (lf 1794255) (lf 1711436586065690716) (lf 12080144436)) (node (lf 1351843) (lf 1744981) (lf 3309861) (lf 138553498501216)) (node (lf 132503030833297) (lf 105181121531399715726917660) (lf 3375457) (lf 132503030833297))) (node (node (lf 1122313) (lf 581699) (lf 9298240007368015970476) (lf 15033171996)) (node (lf 10256632912558071889926) (lf 15906480269) (lf 1720444884831944766) (lf 117659958689846)) (node (lf 3154452519) (lf 1540282755446358038) (lf 3522869) (lf 3154452519)) (node (lf 846776247694688404) (lf 69825498701903) (lf 3441009) (lf 846776247694688404))) (node (node (lf 95117487743109) (lf 13758931077) (lf 1657386792661942320) (lf 13423108168)) (node (lf 1253401) (lf 16040845519) (lf 141304224686305) (lf 16107044931)) (node (lf 1433773) (lf 136903762043033) (lf 3375433) (lf 1433773)) (node (lf 16711590041) (lf 140202699579599) (lf 3473789) (lf 16711590041)))) (node (node (node (lf 873787397950718084) (lf 8389107741) (lf 196819963920422) (lf 10200776728)) (node (lf 29139004465171) (lf 44535120453641) (lf 2056315) (lf 13087604776)) (node (lf 122058542596238) (lf 8855378520966094717072) (lf 3211543) (lf 138552693194836)) (node (lf 12819226767) (lf 51133398294557) (lf 3408215) (lf 12819226767))) (node (node (lf 2617434119) (lf 69823216672815) (lf 2056427) (lf 138548666662936)) (node (lf 117110136316053) (lf 6241787981) (lf 1711436585126035516) (lf 117659824472116)) (node (lf 1351717) (lf 1531270608053633044) (lf 3457321) (lf 2031723)) (node (lf 3959857203) (lf 123709890928845) (lf 3359079) (lf 3959857203))) (node (node (lf 40133852209157) (lf 1630403) (lf 7584210991) (lf 2031644)) (node (lf 10268893319) (lf 6375989319) (lf 1153061709118554302) (lf 131953610063926)) (node (lf 3691372583) (lf 999917878962176150) (lf 3473719) (lf 3691372583)) (node (lf 1396149973036711958) (lf 123710025195735) (lf 3539313) (lf 1396149973036711958))) (node (node (lf 11745239183) (lf 5302198343) (lf 1007699) (lf 14362632278)) (node (lf 10268893333) (lf 53331750412361) (lf 3162371) (lf 16912449603)) (node (lf 1053944579064430754) (lf 119311307448473) (lf 3490121) (lf 1053944579064430754)) (node (lf 4228358203) (lf 1843297) (lf 3383707) (lf 4228358203)))) (node (node (node (lf 2483200005) (lf 68723570745373) (lf 1974441) (lf 98966247473176)) (node (lf 46731190542357) (lf 1477220814650114056) (lf 8523833435) (lf 123156577386536)) (node (lf 794653) (lf 5704933395) (lf 3473689) (lf 131955757547606)) (node (lf 3288719401) (lf 53332555767837) (lf 3539287) (lf 3288719401))) (node (node (lf 11208302727) (lf 12819292335) (lf 13429734148749316948012) (lf 11274616860)) (node (lf 1237015) (lf 7315628109) (lf 1153060609606910140) (lf 131953475846196)) (node (lf 10773132750418740527108) (lf 990910679573217476) (lf 3195179) (lf 17046683755)) (node (lf 12148170899) (lf 1008927827197329612) (lf 3506535) (lf 12148170899))) (node (node (lf 84122371432583) (lf 46734412161093) (lf 110621361578709332567638062) (lf 11275624488)) (node (lf 118209782161559) (lf 100949364644900102929432590) (lf 141304359002361) (lf 13422362691)) (node (lf 1384489) (lf 123709622509781) (lf 3375425) (lf 1384489)) (node (lf 12819292311) (lf 140202833862871) (lf 3252619) (lf 12819292311))) (node (node (lf 3288473609) (lf 5839118407) (lf 679987) (lf 1925283)) (node (lf 1270046982634954770) (lf 62128917192777) (lf 3252619) (lf 116561655005256)) (node (lf 7315365933) (lf 136904298930329) (lf 3244363) (lf 7315365933)) (node (lf 12685107355) (lf 9445746397716005191888) (lf 3506559) (lf 12685107355))))) (node (node (node (node (lf 1335429) (lf 68723570860085) (lf 1153045214430691536) (lf 92368640737296)) (node (lf 1543675923) (lf 118211393151111) (lf 1859795) (lf 16912449571)) (node (lf 4093878293) (lf 123709085573265) (lf 3416479) (lf 138551887888456)) (node (lf 15906349229) (lf 14967087323) (lf 3375445) (lf 15906349229))) (node (node (lf 13221568645) (lf 1564735) (lf 136355549610152) (lf 116558433779736)) (node (lf 46732801122309) (lf 1695949) (lf 17114816731) (lf 138549740404776)) (node (lf 319523) (lf 14295916691) (lf 3293473) (lf 15772418144)) (node (lf 7583703081) (lf 68725718556701) (lf 3293533) (lf 7583703081))) (node (node (lf 13355901063) (lf 516157) (lf 16980484269) (lf 13422362652)) (node (lf 47832447000599) (lf 14832738501) (lf 69826438225983) (lf 13087719478)) (node (lf 6641602578041397330052) (lf 1761367) (lf 3424565) (lf 16913465468)) (node (lf 1387141674136125460) (lf 69825498701915) (lf 3285391) (lf 1387141674136125460))) (node (node (lf 92919001391241) (lf 117111478853765) (lf 62129856946225) (lf 1335363)) (node (lf 14429642887) (lf 14966972615) (lf 141304358904033) (lf 15033172035)) (node (lf 1333091880732508168) (lf 136904298930391) (lf 3547567) (lf 1333091880732508168)) (node (lf 16711606425) (lf 140202699612375) (lf 3391869) (lf 16711606425)))) (node (node (node (lf 1597575) (lf 8389107765) (lf 196819964149830) (lf 117657408552976)) (node (lf 12013756563) (lf 963883583311200390) (lf 2105593) (lf 98967321215016)) (node (lf 104463940632718) (lf 132506252353737) (lf 3547567) (lf 15772319828)) (node (lf 12819243183) (lf 1810525) (lf 3490133) (lf 12819243183))) (node (node (lf 7231862348606289805445) (lf 8523341879) (lf 1007723) (lf 15771828248)) (node (lf 117110136283283) (lf 1794243) (lf 1711436586065690684) (lf 13087703092)) (node (lf 1368227) (lf 51132995510293) (lf 3375401) (lf 139653010145376)) (node (lf 132503030800529) (lf 123709890978005) (lf 3408225) (lf 132503030800529))) (node (node (lf 22541129293831) (lf 680003) (lf 1957999) (lf 876572)) (node (lf 10256777027746147745798) (lf 8707854109071898083468) (lf 1720444884026638398) (lf 123157516910646)) (node (lf 30239321546759) (lf 1540278906820018198) (lf 3359031) (lf 30239321546759)) (node (lf 1499191) (lf 69825364451415) (lf 3457393) (lf 1499191))) (node (node (lf 112161729937549) (lf 14295801989) (lf 1657386792527724592) (lf 14227767331)) (node (lf 1677910037) (lf 16040714383) (lf 141303956250849) (lf 16107724912)) (node (lf 1532077) (lf 123709622493385) (lf 3408201) (lf 1532077)) (node (lf 16711491737) (lf 14967038159) (lf 3506557) (lf 16711491737)))) (node (node (node (lf 1409359877) (lf 33538661785629) (lf 1612349146315407398) (lf 10200834072)) (node (lf 46731190509587) (lf 44535120437257) (lf 8523849851) (lf 109962437656616)) (node (lf 237593) (lf 1728595) (lf 3277079) (lf 139652204838996)) (node (lf 16040583343) (lf 68725718605853) (lf 3424599) (lf 16040583343))) (node (node (lf 4764917767) (lf 12819325111) (lf 1941613) (lf 139648178307096)) (node (lf 117110136283269) (lf 7315529805) (lf 139105067049149) (lf 123157382692916)) (node (lf 29140078370853) (lf 12544200348022960848916) (lf 3506473) (lf 2031851)) (node (lf 3557187603) (lf 139103322218709) (lf 3408231) (lf 3557187603))) (node (node (lf 40134925950981) (lf 1728707) (lf 69826572574799) (lf 16912449564)) (node (lf 12282175639) (lf 5302181903) (lf 1153061709118423230) (lf 16644489270)) (node (lf 3691307015) (lf 972895731106496662) (lf 3506487) (lf 3691307015)) (node (lf 1396146124410372118) (lf 140202833862875) (lf 3359091) (lf 1396146124410372118))) (node (node (lf 13892722831) (lf 5839069255) (lf 1007667) (lf 15033172003)) (node (lf 14563877015) (lf 62127843434569) (lf 3187075) (lf 16913031292)) (node (lf 1417261) (lf 136903762026649) (lf 3539273) (lf 1417261)) (node (lf 94905178124558541550665754) (lf 6510338141) (lf 3408255) (lf 94905178124558541550665754)))) (node (node (node (lf 4630814725) (lf 139100906021045) (lf 2040009) (lf 100065759117336)) (node (lf 46732801155093) (lf 1477224663142154248) (lf 8523833403) (lf 11275165736)) (node (lf 204817) (lf 6107619411) (lf 3522841) (lf 16644751446)) (node (lf 62125695688745) (lf 68725987057741) (lf 3391835) (lf 62125695688745))) (node (node (lf 13355786375) (lf 140200551833775) (lf 13429788191944845393964) (lf 12080021532)) (node (lf 30238247673875) (lf 14027432133) (lf 1153060609606779068) (lf 16644472884)) (node (lf 11342749829) (lf 990910679573217428) (lf 3244331) (lf 17047576702)) (node (lf 6863008549520194945170) (lf 1135030266232520908) (lf 3539303) (lf 6863008549520194945170))) (node (node (lf 110511187370119) (lf 46734143692805) (lf 140203907735759) (lf 12080021539)) (node (lf 12282159251) (lf 14027448519) (lf 141304359002353) (lf 13423370312)) (node (lf 26940786663461) (lf 119311441764553) (lf 3408193) (lf 26940786663461)) (node (lf 855784546461073558) (lf 15101321431) (lf 3449251) (lf 855784546461073558))) (node (node (lf 792713258540826760) (lf 5839052807) (lf 1666398938913718322) (lf 16107044899)) (node (lf 14698373275) (lf 62127843385361) (lf 3260675) (lf 123158724870216)) (node (lf 11879686285) (lf 136903761928345) (lf 3260747) (lf 11879686285)) (node (lf 12819325083) (lf 1013431976714764496) (lf 3539327) (lf 12819325083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd2a3a6c2770695 0x19523a7c27d0792 0x125c2664751841a 0x1d5618c834c8ea7) (w 0x1d5e25684750661 0x71a3acc4750999 0xd4a3adc1b3013e 0x17d42c9475d87da)) (q (w 0x75a3b0c56d0ebf 0x16ec2ab841308f6 0x16642cd850b0a1a 0xd4613b815106a2) (w 0x179a285c5f50a9d 0x52c0e9454f8bd2 0x14fc09d816b046a 0x13ec27b84fd0a52))) (q (q (w 0x132a294c00109ea 0x120c269476388a2 0x1d9e22084ba8ecb 0x1d7c28c47698946) (w 0x1dae23b81d48a33 0x14342fc8557099a 0x1db62cb859b0a12 0x1dbe1f183d90561)) (q (w 0x1dc625d8483067d 0xcca3b9c4a10975 0x3641aa47758632 0x1de62fa85f28eef) (w 0x1dee06880d50029 0x1df61ed828106b1 0x71a3bfc54f0b95 0x13743b947818136)))) (q (q (q (w 0x1afc36086c30f07 0xdfc1be86fe8f0b 0x1cac1bd870486ff 0xde4315437f86fe) (w 0x1e1e1bf86330c4a 0x161a3c4c0b5067d 0x157a3c5c5930bea 0x128425f478d8bd2)) (q (w 0x16b62fa85ac8f1f 0x144628885d708fd 0x7a60f481ed0d49 0x12a2ebc5df0a8d) (w 0x17442cc4791850a 0x142c2a147938b76 0x1e5e2f485888f2b 0x16c22c9c5ad0b25))) (q (q (w 0x1e342a245ad8b66 0x1e362ef858a8b63 0x13223ccc3df06a9 0x1afa3cdc34b08ea) (w 0x7a60f4868f03de 0x13323cec4a10979 0x17d42ae479f845e 0x1e8e270878e8f43)) (q (w 0x1572066c5150199 0x6cc0e445158a16 0x1e9e2fa85c88f4b 0x2d438947a98b6a) (w 0x110426147ab8d7e 0x15042d585808f5b 0x5d23d7c16b054a 0x1e6a3d8c43308c2))))) (q (q (q (q (w 0xcfa16bc2d705b6 0x1d641a542db8646 0x1dde1f887768f37 0x523d9c5e90a89) (w 0x1b5a379c6850de6 0x152a3dac1e503de 0x7243dbc58f0b66 0x6cc3ddc3350f73)) (q (w 0x8e611c81748f7b 0x163a3d0c7a10be5 0xf7c1ac47bf8b66 0x1f0e2fa85b48f83) (w 0xcd23e2c3b907f9 0x15040b547c788fa 0x1f261f284048a83 0x10022f9c7a70be5))) (q (q (w 0x1d641a643898712 0x19d4372877a8eb3 0x175c2f5477b81b2 0x72c3d3c4b10baf) (w 0x1f3613283408f97 0x17923e7c06901f5 0x8bc25881d30a16 0x78c30f47d1892e)) (q (w 0x7b435547d38c3a 0x1b2a3e9c7d303ce 0x8bc0e947d583ce 0x15142f485308faf) (w 0x1f6e23e81c68fb3 0x14342fc859b0f35 0x74c2a985570a12 0x165a3cdc22f0796)))) (q (q (q (w 0x1f762fc85978bbe 0x11f43cf87df8696 0x1e6e1e5879b08ee 0x134a2b8c5df0ae1) (w 0x177c2a947e18942 0x154e26681d30bf2 0x14fc3f1c5dd09f5 0x8840ba47e58002)) (q (w 0x14ce2ef85328443 0x15f210fc21f0441 0x88615280010fc6 0x12c23f1c48509b5) (w 0x7123f3c5070bce 0xf2c1a547e98366 0x16242f4856e8fd7 0x1fb60d981d28b13))) (q (q (w 0x45408881ff0489 0x140e2828502848b 0x155c282c5b30b35 0x13dc2b482608fdf) (w 0x1fce15285790fe3 0x17e425882470ea5 0x8bc3f647f58bca 0xe7405283328fef)) (q (w 0x1fee24b84b08ff3 0x18fa3fec3190695 0xe8432447ff842a 0x12a625481748743) (w 0x12ba400c7ef03ad 0x16cc2ba48038876 0x14de0b3829f0a6e 0x12ba402c1a705fa)))))) (q (q (q (q (q (w 0x26c32c480788ce 0x147e287851e9013 0x17aa405c09d0c7d 0x11d4199478d8f1a) (w 0x14342f5858f0962 0x14362a3854b0a12 0x13ee27e84fb0001 0x11f4284858b0665)) (q (w 0x143425881c70bd6 0x14263c587ea89fb 0x13f22a3c3190666 0x12b22c5c09f041e) (w 0x274320458f8576 0x14e62878538901b 0x74c2acc50f0ab1 0x204617e829e901f))) (q (q (w 0x15323d2c09f0f49 0x1f940b5454d8a1e 0x143628681c68fcb 0x83c04f881388ee) (w 0x14fc0b5458b8b16 0x205623d81d28a7f 0x205e0e9822709b5 0xa9240cc05b0539)) (q (w 0x17442e7457d8afa 0x206e10686468b9f 0x175240ec09d0c8d 0x143e2b2846f0a1e) (w 0x202a2b9c5d10ae5 0x23c0df480b813e 0x207e2c48334811f 0xcc2410c4770999)))) (q (q (q (w 0x13d400048238732 0xe7432b44f789ee 0x209e08c8656904b 0x14d2414c75f0a85) (w 0x1fc427a45358ba2 0x20041a744f58002 0x12a621a84a88fe3 0x1352415c20d0cb1)) (q (w 0x6cc0eb482d8942 0x2441c7833e905f 0x20ce19183549063 0x12c241ac24109b5) (w 0x179c41bc1c708ee 0x1faa283c5070a8a 0x9bc1a245458b26 0x1fae132833c8bcf))) (q (q (w 0x20da41cc477038d 0x14ba2f7c5ef0a96 0x294286483b8bea 0x864257450d8436) (w 0x164c1fc483d8876 0x20fe0c8807a8b27 0x76e0ed87ef069d 0x8923f7c11d0c7d)) (q (w 0x11aa420c16d02e6 0x211626488438be6 0xd02423c1170c99 0xe9c28648498646) (w 0x1dd43c684b08a1b 0x212e10d80a5074e 0x1342426c05b02cd 0x103a268c40f08e6))))) (q (q (q (q (w 0x1dd2427c34f08f2 0x1d40424851874e 0x215622884c890a7 0x11b242bc3a70665) (w 0x216e26488598be6 0xa8242ec5df0bf1 0xf541a9485f8b12 0x1e2c19948618652)) (q (w 0x16cc2de48638eaa 0x219e2cd841510cb 0xd3a434c3e509ad 0x15d2435c4150f26) (w 0xf041fe457590ca 0x116422d87ae90cb 0x21be23c841290db 0xd3a438c5c908d9))) (q (q (w 0xc6413b87750f16 0x16cc2de841290e7 0xd2a2cdc59b08f6 0x103a2d9c45110ce) (w 0xe9c25845bd88e6 0xd3c2cd81da90cf 0x166e20f870683b7 0x43e08783d90201)) (q (w 0x21d61dc8309080d 0x11b243bc41f0d61 0x107c3844295852a 0x217642e85b890f3) (w 0x216a43dc3c30809 0x1aec3b7485b892e 0x17442dd476f8d5e 0x174618284048b77)))) (q (q (q (w 0x101243ec3df0809 0x16d243fc30507b6 0x21bc1a745b59076 0x22061ae88329077) (w 0x12f2441c4370819 0x12f439d48858882 0x24442b86548e77 0x222605a8340910f)) (q (w 0x1dfe256877f08dd 0x1c2444c3231111 0x140c000488b859a 0x22361ee83588a07) (w 0x1052447c27703b5 0x8fc11c489184ee 0x8fe1ee83548473 0x11aa40fc81f0539))) (q (q (w 0x159c2b2489388a2 0x114413b886a8acb 0x21ae42e84ce8acf 0xcfa2dcc5df0b71) (w 0xf0c2004895876e 0x22660528856912f 0x12ea431c31910c5 0x125c265489b8816)) (q (w 0x227e240840c913b 0x8ec26b48a18976 0x20fa254c4a902ea 0x4bc0ac483f8082) (w 0x6fe09881be82b3 0x118a147c255051d 0x95414444638866 0xa2e12a828a8513))))))) (q (q (q (q (q (q (w 0x56a3bec3650ef9 0x954146412f825e 0xa36218844c82b7 0x23a096c12d028d) (w 0xd8c444408f8402 0x806214843e828f 0x98a21ec4290879 0x92c13042638496)) (q (w 0x10fe215845c84c3 0x4f209dc1250275 0xf4416b413d824a 0x1136215886c85af) (w 0x222ec1250a51 0x13e400045018a02 0x627f800089f3 0x5aa27fc53b02d5))) (q (q (w 0x156c0fb416b8a7a 0x14a62bc82a483ef 0xa9229dc57b0549 0x1604152453d8afe) (w 0xa962c182a48ab7 0xe1216ec58505b9 0x16841c245798b3e 0x15ee2ec847e870b)) (q (w 0x7da23fc5db08fd 0x17d416e41f78bea 0x15e62f4857885bb 0x11fa2bdc5e90af5) (w 0x178427f447f8bbe 0x14a62f0852889ff 0x5aa27cc5e309f1 0x178c29d416b8bc6)))) (q (q (q (w 0x14ae2ee852a8a77 0x22b5c5c70ad5 0x171c29e40018b8e 0x14862d585208a7b) (w 0x169a293c5ab0a4d 0x16ac280457f8b56 0x156e2d5855a8a03 0x52155c2ab0029)) (q (w 0x94c00a425784ae 0x1606375801484a7 0x5212ac2550029 0xaa400a425984b2) (w 0xabe15780148553 0x522c1c6950029 0x1b8400a45858dbe 0x168637b80148b3f))) (q (q (w 0x522d3c6fb0029 0x1b9400a45ab8dde 0x176636380148b8f 0x522edc6230029) (w 0x1abc00a45dd8dd2 0x5632280148bbf 0xac2009c0130561 0x2415845e18cd2)) (q (w 0x3e00782b08013 0x23a158c67d0bc1 0x19ec2c0408f8262 0x4ce09982588b03) (w 0x161212cc65d0b05 0x19c42cf45838cda 0x167e34485a08b0b 0x16aa2d0c68d0b4d))))) (q (q (q (q (w 0x19d42e345a78d02 0x171e33285d88b57 0x17722ecc6190bb5 0x19842ef45db8cf2) (w 0x5631d80148bbb 0xe3c24388830969 0x95a2efc3450682 0xcfc1a2832704ce)) (q (w 0x6d43f245e1876e 0x71c09c85e3836e 0x4c37945e98396 0x17d639b8009001e) (w 0x3a311c55903a9 0x1ac2322c3d707c2 0x114435e466184ee 0x19c610787fe8cd3))) (q (q (w 0x94a33ec30507f9 0x1a561a28789064e 0x882357c76d0ea9 0x71a110c31d0636) (w 0x1b1e3d987970f8e 0x1f9227ec81309f9 0x135a36fc14d02a6 0x2fc27d46e18942)) (q (w 0x10a4215846a817f 0x49c09281628dcb 0x156c2e182008dd3 0x1bbe0dc81d48dd7) (w 0x104a37bc3e70be9 0xa0c15146fb82a2 0xb2616484be8f8f 0x103a3ffc14f03ad)))) (q (q (q (w 0x30c05f481388a2 0x30e21784ac817f 0x132a436c49b0961 0x1f820c5c18b031a) (w 0x904370418d89be 0x222623d84129107 0x104a061c4290185 0x1d2a451c035006e)) (q (w 0x16c0b248a587e2 0x10bc21584c8914f 0x22ae02d829e9153 0x22e049808b0665) (w 0x22b613883c306b1 0xefa24fc49f0995 0x1f82457c341058e 0x4c12a48b188be))) (q (q (w 0x6740d085409167 0x2400785aa833b 0x136a38dc71b0026 0x16d40b348b58902) (w 0x22e60a88164916f 0x15f245dc2350a81 0xcd21e3c3cd078e 0xd8419f48bd8f2e)) (q (w 0xfc438448bf8646 0x230e26e879c9183 0x22ca462c4dd0dc1 0x118a459c281050a) (w 0x1b843f088c7832e 0xb2616488c29193 0x1dca465c4970991 0x74a3b9c4430776)))))) (q (q (q (q (q (w 0x75a0aac22d02aa 0xa6436e48cd82ae 0x20a467c24d0496 0xd4a468c0850042) (w 0x83c25748d387ce 0x235e174828a91ab 0x20c042802100e1 0x20e18084048043)) (q (w 0x65403d48d987c6 0xab41ec81130222 0x114424b884480f7 0xa41658070832b) (w 0xa6040808502fe 0xd12422c3c30695 0x17f426748db876e 0xda406c879891bb))) (q (q (w 0x237e06e83548f33 0x238624b87e70bed 0xa2a471c05f04ad 0xd5c472c35505ce) (w 0x103a474c32b11cf 0x133a475c45304ea 0x1ea420a48ed88a2 0x21be437874c91df)) (q (w 0x1d34228850511b9 0x37c072825891bb 0x396191835681bf 0x115c13982d705b9) (w 0x103a16bc7790ebe 0x1e4c20942dd8f26 0x23ce191833c91e3 0x213a3f5c36f0fd5)))) (q (q (q (w 0xa7a427c75f0f86 0xedc26148f58ada 0xe041c1833291ef 0x49c09481d28707) (w 0x23ee063834e91f3 0xcfa47ec1b3038d 0x104a016c33d005a 0x1db247fc5550b76)) (q (w 0x132a3b6c3cb045e 0x17dc2f28249100e 0x83c2bd85110abe 0x125c128824f0366) (w 0x1edc0e34807845e 0x118623084d89203 0x240e26c81990229 0x1e22482c0a50c85))) (q (q (w 0xd941fe478986e6 0xc4c2014907861e 0xc8c1b187769213 0x243617983fe9217) (w 0xa8a487c4e70f91 0xb9408a491184d2 0x2940e34913880a 0x93c4828334922b)) (q (w 0x93437d49058496 0xf9426c491784a2 0x188e311859c9233 0x21a248dc4190dd9) (w 0x247627584a10486 0xd5e1aa82e706ad 0x1a4a48fc36106a9 0xb1c1a049218842))))) (q (q (q (q (w 0x22bc19f4923867e 0x249624b879e915f 0x1002112c1fd0449 0x21742074927871e) (w 0x94412684510ec6 0x24a640c869290bb 0x22da495c3b50689 0x11c1aa48b780b6)) (q (w 0xa1c1ac492d86a6 0x24b2073c0e7050f 0x2172497c32306c2 0x1bd43768497045e) (w 0x139427584ef0df2 0x1dc420588da9263 0x134c46384d68ee3 0x16fc2ac87d69267))) (q (q (w 0x217420b8477126b 0x544128824d08a2 0x5443cd4417845e 0x217610d81c68f37) (w 0x24b2422c8450801 0xa143e049378906 0x2172142c37b01b6 0xe2c1c4485d8366)) (q (w 0xe2e1f284028713 0x3ea143c0db050d 0x62414649398122 0x24f619387cc9277) (w 0x1362480c9010669 0x12ea49fc2e105c6 0xb0c19e89418906 0x84c40142c3857e)))) (q (q (q (w 0x1f0c48b86c49007 0x6cc11781d4922f 0x105e20b86929287 0x1be24a2c4a110d1) (w 0x108437849478f92 0x1b144a384171293 0x6a417f846c882f 0x1bc420b891a928f)) (q (w 0x105e37886c51262 0x233a498c3291259 0xbcc467c9170ada 0x105e378841f082e) (w 0x105e20b89490d25 0x16642b984211251 0x1b8c31086dd11f6 0x105c1b3837d06f2))) (q (q (w 0x92c127824d0de2 0xbf446743798d8a 0xde4373841f0dba 0x69c23643799242) (w 0x1b1610781c4882f 0x246a36ec2270225 0x17c07d437986f2 0x245e1458352919f)) (q (w 0xb6a1bcc3790de1 0x23ca16dc0b506c6 0xfa41aa48f384ca 0xca41aa491b8652) (w 0x24a60f386f09243 0x77a49ec0ad1279 0xbcc20149498482 0x25361db833c9297)))))))) (q (q (q (q (q (q (q (w 0x204a458c3e11161 0x4b2409c251049a 0x24a41bc41838306 0x113c3f189489253) (w 0x1f8e209840f0292 0x3c00480130b09 0x21c3f2470f8e1e 0x74c0aa81d70452)) (q (w 0xaf41c082a48fcb 0x26405385029293 0x3c00985d8929f 0x4024a8c62f0012) (w 0xc24007495383fe 0x7e40ba49558602 0x255e25f84bb030e 0x234a2f1c5e3038d))) (q (q (w 0x254c08848d38652 0x3741b4835892b3 0x32c3ff813a92b7 0x150429f85010a56) (w 0x66417784628a57 0x8bc1e587588333 0x104c2da86e88eb3 0x106433f8277034e)) (q (w 0x1b122dac12b024e 0x15ea362c1250252 0xf2c3398355062e 0x8bc2a885530786) (w 0x49c0f386630fae 0x15ee24b812b0252 0xc64288847f0fe9 0x19cc33783cb0736)))) (q (q (q (w 0x125c2bd836d06ee 0x1d3223fc12b0252 0x13407d457b8ebe 0x1f5c2aa853502c2) (w 0x79c32d8663034e 0x494094812703de 0x1814033865a8cdf 0x19ba0d4c1a9034e)) (q (w 0x13a433f84910122 0x196a23fc47f0d0e 0x1f6436244e98842 0x7bc32f865b02c2) (w 0x6a4092812703da 0x1a1c271867f009a 0x58623f868b09ba 0x2440b0849101f5))) (q (q (w 0x19fc337868a82c3 0x19dc1be84ef09ca 0x197a0b0c09102c2 0x6a634386c503da) (w 0x1ecc3ac868b09ba 0x17fc2ab85050aa2 0x4a409381d70ab2 0x19dc27581a888ff)) (q (w 0x75c2a887b308fe 0x35c06c86630ce6 0x58405e8129024e 0x6a620f866a82c3) (w 0x1a0a23fc1e70c2d 0x49c453449183c6 0x3a41ad44e3824a 0x19be18980848c0b))))) (q (q (q (q (w 0x19fa3acc1a70dd1 0xd32212c66b084a 0x20b4345434d9002 0x23e42278451044e) (w 0xd7c3e647f58822 0x1d6432d48018646 0x21ae43584108eb3 0x2f434582711119)) (q (w 0x1f0c0eb87d70826 0x4ac09481270a16 0x16c0d384248d17 0x1a2c29781650dd2) (w 0x198c092812706ce 0x185c0f5865b0922 0x48433b442583da 0x10960f68617084a))) (q (q (w 0xd6e26d848306b5 0x19aa248c3c310a9 0x1094339841f0b6a 0x18e2212c68309d2) (w 0x197a2dac1c90136 0x19ae3d984250d8a 0x197c09281290b69 0xb842034129884a)) (q (w 0x16d63db833285c3 0x19ce24b85f10961 0x152429a84e30351 0x11fc094c4e90252) (w 0x5843fa86628353 0x1f0c2a481cb0352 0x1ba429785350a16 0x108432d81a7041a)))) (q (q (q (w 0x4ac09281270c72 0x106433f84250cbe 0x1d62092c1290c2e 0x19fc33585310842) (w 0x49609286870832 0x2252093c3130809 0x1a0a094c32306ba 0x24a43104125824a)) (q (w 0x586166893a8257 0x23ca0d4c323123d 0xdd449e42cd86be 0xb0e16082c286bf) (w 0x1da2212c4291291 0xdbc2f0447f8766 0x138e00588e886df 0x1a52164c4a10591))) (q (q (w 0x10a437544e9816a 0xb5e1e882d68bc3 0xb5a164c4dd0591 0xe6415242d785ee) (w 0x7d422646178722 0x12b43a984c902fa 0x14142a785790bfa 0x32404487550b2a)) (q (w 0x49418c81cf06f2 0x5f40fa88ba8113 0x17f406184ad0ea6 0x4942ca85050a9e) (w 0x32c280874d089b 0x15e609281cf06f2 0x156c1c2810301f9 0x13fc2e0843d08ae)))))) (q (q (q (q (q (w 0x13240be81f5046a 0x148406184ad0ea6 0x165c226854f0bfa 0x15e43aa85950a0a) (w 0xc640e783790112 0xccc092825d04be 0x15ec2f285870962 0x15ec2c340898632)) (q (w 0x22618c80890662 0x1f82061c12509e9 0x139c48440fd89c2 0xccc3db81ca8207) (w 0x12ec25e838f0406 0x3cc28c88fa83eb 0xe16063805b04ee 0x9dc19080c1069d))) (q (q (w 0x12c43c688568643 0x1042226c47708fa 0x9dc20744ad902a 0xf741b48126897b) (w 0x2c00180ba89eb 0x14ec2d483d28177 0x146613b834e87a7 0x6e606481b903ad)) (q (w 0x1e5c1d1858f0661 0x5e409e45218a9e 0xb86170840082f3 0x253229dc4dd0fc1) (w 0x5ec2f0457986ba 0x33a2c7c46908da 0x33e0ea81d3006a 0x116022804906b1)))) (q (q (q (w 0xee01d803f06b1 0x132201fc859099d 0x1eba2d4c49d079e 0x188609283cf07a2) (w 0x12ea31cc4e11105 0x4942f4465b888e 0x197e09286de8bd3 0x227bc12509ed)) (q (w 0x49427c4001824a 0x886092822089f3 0x13ea281c1250a05 0x49428044fb824a) (w 0x150609285408a03 0x13fa29fc1250a7d 0x4940b544ff824a 0x198e09287ae82d7))) (q (q (w 0x2fa0cec1250339 0x4943f240bf824a 0x178e09285e28cd7 0x14aa33bc125129d) (w 0xd8c38f4125824a 0xddc314452b8c66 0x189a295c52b06c2 0x150233fc70b06da)) (q (w 0x9ec20946838a02 0x19fe295867e8d0f 0x14b2345c6770549 0x11b234ac13b0a02) (w 0x3c2ed46c585fa 0x176e39380130012 0xa6236fc5030549 0x1042374c2f504e6))))) (q (q (q (q (w 0x1f0c0eb86eb88f6 0x38c1aa47538ab2 0x26c32447598656 0x11dc2864769813e) (w 0xec3c8478d9096 0x20ca022c0db008a 0x168c1d5479181ba 0x7434a43ab8a52)) (q (w 0x33200ec1c5038e 0x5cc11140cd89f2 0xf142be44f982da 0x29441b46958792) (w 0x1ebe2a787b3074e 0x245211cc23909b5 0x97436f47e5841a 0x20561ba83448feb))) (q (q (w 0x22624b83cb0111 0x1d8a419c1510fd9 0x10643994837892e 0x216604f80f290af) (w 0x198a446c51f01e5 0x11ec25e48a78876 0x15343e181c71177 0x23ce3c9874c91d3)) (q (w 0x5a247cc2770531 0xc8c3cc47d98fb2 0x15e619185789213 0x247e1db83230059) (w 0x134a328c1170ca1 0x1144362492987ca 0x16c62d882489277 0x55c22c86770849)))) (q (q (q (w 0x1e7c0e384af0ff6 0x1ecc2a787ed0996 0x15742af850b0ef2 0x125c11781b30492) (w 0x9dc4374425841e 0x9fc065883a90df 0x222644481d29077 0xd6249ec5590f86)) (q (w 0x83c39d494981b2 0x10c621884350406 0x1cee3af87c310dd 0x24a2331c4550cc5) (w 0x72494c433086a 0x20cc0e381d5010e 0x1fdc40181570366 0x15342ac8497041e))) (q (q (w 0x20dc2fb854f0bfe 0x11e425e401d845e 0xf2c1fc40878e9a 0x1ea425e480385fa) (w 0x25761df833c929f 0x2152494c4e51251 0x16e425e47df8fbe 0x21543ef85f908f2)) (q (w 0x1c9a3efc27708a2 0x1c9e39f81211252 0x9242ae850b1065 0x1aec0d384311253) (w 0x7bc0f686d30d42 0x215c393862f03ce 0x10d439f84d5044e 0x922219c48f0866))))))) (q (q (q (q (q (q (w 0x1c9e41b84358f42 0xa2a317c6510c5d 0x69c49440438086 0x10c420c87330ca3) (w 0x1b4c35086bb045e 0x18bc0f381ef03da 0x14fa218c48f0866 0x6d40e240bf817e)) (q (w 0x18be32f84128867 0x24e060809301e5 0xffa079c22b093d 0x53c27d449f8622) (w 0x69c12446a18a7e 0x30406285028d77 0x1cce24b88548da7 0x220215ac2b508dd))) (q (q (w 0x8ac2a0473f81d2 0x114420a47a18462 0x24a62de876290af 0xc64290495f88a2) (w 0x25860a484148a43 0x13ea4b1c4730821 0x55c41d49658196 0x1fb40af81c49077)) (q (w 0x15942ac854d0492 0x33c000851682bf 0x33e05384fa8003 0x11b2218c4310e6d) (w 0x18e228bc2d905a6 0x41c124463987ca 0x14f42d283ac820f 0xe601c81648a7b)))) (q (q (q (w 0x59a39bc22f0995 0x18f20bcc16502f2 0x18e43614967813a 0x20824b4c6c10d6e) (w 0x9cc36f4821848e 0xdec3e7496b84be 0xe541d286de92db 0x10b4288496f8146)) (q (w 0x974152442f885e 0x4dc10581ca92e3 0x25d6052861492e7 0x25de0d9813708b9) (w 0x982025c0730095 0x1694294856b04e6 0x98615c83ad0b46 0x15ae1d183930af9))) (q (q (w 0x12ca219c2070865 0x30a104c49b0412 0x12ce19983350572 0x25aa2d1c9710661) (w 0x195a2d2c25d04f2 0xcc01c496b814a 0xd401881648073 0xad2018c039069e)) (q (w 0x60a01ac53d057a 0xd2015c40d0056 0x72a01ac5170702 0x105201cc137042e) (w 0x60e0a88833098e 0x85e13c80530539 0x25ba15ac1510829 0x3243774381812e))))) (q (q (q (q (w 0x25be0d3846e8ddf 0x87a0bac43102e9 0x10c4254421f8862 0x2621880088953) (w 0x4a007c431001d 0x10c432240138862 0x22ce21888b28c8b 0x25524abc43112ad)) (q (w 0x10c411c49558862 0x10c600485dc8473 0xf4a4b8c22d0a81 0x4c2cf43d3874a) (w 0xc044aa800912f3 0x274326497b8612 0x27432c497d8c56 0x25d430e497f8c6e))) (q (q (w 0x3c218480b9016 0x29431e44318026 0x260e05286529303 0x11aa4c2c0a50cb1) (w 0x4c12c49878b9e 0x90c23049898012 0x262e121817488c3 0x1e44c6c9590229)) (q (w 0x111c3ce407981aa 0x6ec3d884da931f 0x83c25a41bb890a 0x2400789788f63) (w 0x814105854092f3 0x26464b586c08a83 0x1ada4c9c2150c79 0xd3a4cac62b013e)))) (q (q (q (w 0x66408a499784f2 0x240e12189029333 0x266e318809f0d79 0x265a4cec9030951) (w 0x240c10f49978196 0x127e1bd849e9207 0x8de11e823702e9 0x52259c01f0965)) (q (w 0x267e0048013001e 0x176a406c80d0c3d 0x7224d0c3eb07e6 0x25d2259c3350966) (w 0x3c4c44975813e 0x268e22a846c9313 0x25c1c085030b45 0xdec46743818146))) (q (q (w 0x1fd612f87f48b47 0x233e25e84730ec5 0x9f442a849d0a79 0x269e179858e934b) (w 0x1e8426584670491 0x125c10784af107a 0x62e0c582489353 0x26ae32a809d0c65)) (q (w 0x1afa3c9c7930a31 0xae429e49ad8842 0x1e3e26e878e935f 0x26c606880d50de5) (w 0x26ce183830d0be9 0x18ca478c8f111f5 0x101a4dac655022e 0xf8c2fa49b78626)))))) (q (q (q (q (q (w 0x26ee08b86549373 0x17d24dec0730051 0x1db43aa49bf87d6 0xe9c32a476d8796) (w 0x270e1e783809383 0x23d616b827311e9 0x2222dec4510b79 0x20ec28140898736)) (q (w 0x200a3a7c74f054a 0x15440ea45458a8a 0x20ee446859c9007 0x223613f815703b5) (w 0x1d3e3af87c30e9d 0x26d2453c439114d 0x26b40ae81e903d6 0x26b608b863e83d7))) (q (q (w 0x14142dd85fd09a1 0xf4422c834b0b32 0xf842fa445984fa 0xfcc4df44d187ae) (w 0x16ec45d81d48bfb 0x14642ce85990ab2 0xec41dc84309177 0x24943ee87fc937f)) (q (w 0x62a139c3d104e6 0x1b4c152418b8462 0x4540cc84da8da7 0x1f764e0858a8333) (w 0x195a4e0c50d0ca9 0x7542a887b30fca 0x29432a49c5845e 0x1ede3db87e4938f)))) (q (q (q (w 0xa624e4c1b30ff2 0x164c3a647618ec2 0x11cc16e459385fa 0xb763ef82770e9a) (w 0x18ca4e5c4510796 0x1edc44c49cd83ca 0x17d244cc1b30f6f 0x226432a49cf860a)) (q (w 0x1d1c18c89cd0dae 0x272432a49cd83d6 0x27343ee874693a3 0xc2c20347dd83d6) (w 0x274e1eb85f4939b 0x1f724eac7b30fc9 0xb8c49947dd8842 0x276608e865493af))) (q (q (w 0x15cc22e80190539 0x163410582050ab2 0x1ef419a89010b22 0x12743ef40198366) (w 0x32400c87f5079e 0x114422c88bb0196 0x66117831904ee 0x1f9432a445d938e)) (q (w 0x22ee4ea85508f7b 0x12ce3d987970965 0x212287c50f0491 0xe5419949d580ee) (w 0x1efc37789970fea 0x152c285875f05ae 0x8343f289010a86 0x1d041178655014a))))) (q (q (q (q (w 0x1cac27084ed0e92 0x6cc37887dd0632 0x1c140f586330f6a 0x724105813a93b7) (w 0x27444ed413b838e 0x7ac31987b50632 0xd3c00f826093b7 0x1f940e483350666)) (q (w 0x155c3d987970a0a 0x6cc18c81d50aa2 0x27763a8890084c3 0x1d524edc42313b5) (w 0x26bc19946238c46 0x26ec4ed49df866a 0x26be08b89ae93b7 0xa7417c80550da5))) (q (q (w 0xcd42c685730532 0x15606083190fea 0x1b4e1d883b90be9 0x100446c83b10be9) (w 0x2786382878710ea 0x278e0ab827f0fe1 0x1a0e114822d0d05 0x1cac382878710e9)) (q (w 0x23641ec85f490eb 0x25c6114897093cb 0x9824f3c9c703d5 0xf4a130c3cf045e) (w 0xd3c1c1833305aa 0x150c2a5875f0f7e 0x18ca16ac6550fca 0x98416a434f8f6a)))) (q (q (q (w 0xc644f3834f0366 0x1f7437884ab03d6 0xf4e4f0872a85ab 0x26744f0c4a10cb5) (w 0x1fd41c783d10e92 0x152c3df83830666 0x97c280852d0276 0x3244f389dd07a6)) (q (w 0x2f43da81b30196 0x57418c83c305aa 0x276c34286f103d6 0x1ef209dc7dd0c66) (w 0x2f43aa859d0a9a 0x21d44f242d58366 0x1cac382878707a6 0x107422e87408707))) (q (q (w 0x7ac1a783830de2 0x1f921e9c7dd13b6 0xe3c32a80a50b6a 0x12ec0c3899c88bb) (w 0x1d2425083e50f46 0x6cc16a845d07a6 0x7ac18c813b069e 0x1cac3ee89db0d0a)) (q (w 0xc644e8834e8277 0x4ee4dd813b03d6 0x91c2ce854d0eb5 0x31c0d987550c46) (w 0x7ae08e8658830f 0x14f216ac11d0ca5 0x15b414c833105f2 0xdf4202434f8b0e))))))))) (q (q (q (q (q (q (q (q (w 0xb7622882dc87a7 0x1e5c48289af0669 0xc6428c88730b2a 0x24744ab88688a7b) (w 0x188e20f86968b6b 0x278a3dac13912ed 0x60c1a547bd8196 0x60e285875f0f86)) (q (w 0x1fc23dcc7b90665 0x191a13cc14f04f2 0x107c31247dd883e 0x135417686e092ef) (w 0x272c35e49af8942 0xab41c3893293a3 0x128416484bf077a 0xf0c47982b493b7))) (q (q (w 0x128426a86e1089e 0x20ec3aa44d584ee 0x20ee41d85188eab 0x1ac2479c24b0fe9) (w 0x17a2358c6ab070a 0x263c25449dd8072 0x1b863708243043e 0x53e065814f0699)) (q (w 0x1c121a6c05f0de5 0x1d4c2c3498f8836 0x160a3a9c3330b22 0x278e0098009001e) (w 0x214a489c3e31225 0x1941a648538356 0x17f62fe8882869b 0x5540dc82290249)))) (q (q (q (w 0x4dc09c85591066 0xc6419987b90b22 0x191a4f2c1510366 0x263a4f3c6c91392) (w 0x6d4317498f8832 0x71c4f4c47b036e 0x262e11d898a93d7 0x1caa3cdc2770f35)) (q (w 0x27be20c89ed93b2 0x85c2f4845b0979 0x72c09a840d04b6 0x15343e185730072) (w 0xccc2c885870b1a 0x11ec32a80a5041a 0x12041c7845d0e92 0xc6444287ad0f3a))) (q (q (w 0x13b422086f10e6a 0x116e4b985e88073 0x4e43e182770c5d 0x6d40fa8587026e) (w 0x12dc199847b036e 0x1cd418c838f08ba 0xe427684410de2 0x207c02b865e83eb)) (q (w 0x11ec0db81b50826 0x1b1c48082770b6e 0x5dc0c088a104b6 0x7d43b384a50446) (w 0x110437887350632 0x29401c820309da 0x1a944f786bf0caa 0x208201cc98f0832))))) (q (q (q (q (w 0xccc2c387790796 0x72c3dc81f58632 0xc6419985910a9a 0x14e43af8030896f) (w 0x118c41640318cee 0x19de1e188828c5f 0x279a2a0c5010a81 0x48420f862503ce)) (q (w 0x45c3ee47678632 0x27941c785b48f5b 0x18940f384a10d92 0x1c0433686ff0e12) (w 0x1d9c3d6812b083e 0x16d426e88788b6b 0x19b605287dc8b6b 0xfac4c445b58b6a))) (q (q (w 0x16d62da862287d7 0xc6412685091209 0x10bc3da80cc8a13 0x161c09c80370ab2) (w 0x151c43181f50b22 0x12fc1c78333096e 0xf2c18c8203040a 0x11444c340378a12)) (q (w 0x1e7c24a8036819b 0x12cc2af85f70492 0x8bc3b680cb0192 0x14241e583190366) (w 0x7d60f386c8806f 0x69c0908625006e 0xde20f86970e06 0x14606280510ea9)))) (q (q (q (w 0x9244b982310bd1 0x12de08b8646885f 0x9fe0a9827f0b65 0x12cc2af881b0491) (w 0x1abc0a780c90967 0x53e11781b30632 0x98406480cb0965 0x1b240d9822f029e)) (q (w 0x1c0c31281a703ce 0x1eb4095841f0e02 0x16d401b84ab0632 0xde33686230072) (w 0x107c0a7c11d0c8d 0x12ce20f86fe84c3 0x11ac15bc2b70bc1 0x9842594509882e))) (q (q (w 0xde43b803709d6 0x98636a89c90ca5 0x97c25f820313d5 0x25cc3ba8335071e) (w 0x16642a687970b76 0x9dc3a6859d0b2a 0x1cc437687450942 0x15ec2e445478632)) (q (w 0x15344b9457b8632 0xe442ce85e10b67 0x164c3a684530732 0x48409583190956) (w 0x69c2bd846f08da 0x20ca2a3c54705fa 0x1b522bdc4d5044e 0x15642bd85b583ce)))))) (q (q (q (q (q (w 0x1d144cd874d0b3a 0xcbc3b0457b8632 0xc642c982770e9a 0x151e2a3857b05fa) (w 0xc643a2867704c1 0x1e5c1fb877484c3 0x14ec22784170b96 0x19ec22384a88af7)) (q (w 0x230c0b480530fea 0xfdc10181c30662 0x159429c87970492 0x12a620b85d50b96) (w 0xbf41e1857b03d5 0x89c0cb84a88af7 0x196429d88c5089e 0x15ec04f80990256))) (q (q (w 0x98417e81a7023a 0x151c1e183c9078a 0x47431e42618632 0x197a130c2610953) (w 0x213404985e9040a 0x147c0d3805b00a2 0x16742a689730a72 0x16543cb833504be)) (q (w 0x14618c82770696 0x32c0e380c90a81 0x79c36d81b306a2 0xcd412f80510c6e) (w 0x16742ca854d0f2e 0x1cf437c83190696 0x16ec20a405184ee 0x1442cc8455029a)))) (q (q (q (w 0x14613b83190696 0x1cf437c892713c9 0xd460f386da8127 0x45c31b837d0126) (w 0x1cbc32c80510786 0x1464c2874504c2 0x18640c386390cc9 0x1f9412f89e88127)) (q (w 0x153436385bb12e6 0x8342ce85950b32 0xab41de8956830f 0x23144998197054e) (w 0x61c1a583c30a76 0x19e4392864d04ee 0x128418c832d0dce 0x147e4d7862e877b))) (q (q (w 0xe3c1a5878b0ee9 0xc64049895704ee 0xe3c4ab40938942 0x1e5c41987750cca) (w 0xd2c2ce85950ab2 0x89c04981e704ee 0xef425083190a3e 0x197a049c3bd123a)) (q (w 0x185410281390182 0x9443f281c70392 0x12f420a847b085a 0x161c2a687c312e6) (w 0x9dc3ba88730b22 0x7e60fc822284a3 0x150625087a30cb6 0x15041c783d304a1))))) (q (q (q (q (w 0x2314499844f05c6 0xef404983c30a76 0x1fd41a740938942 0x1f244eb853a869f) (w 0x15061be83bd87ca 0x24c052880b0c9a 0x14613080510942 0x18f408b85410c35)) (q (w 0x1aa425082610d3a 0x10dc4b7405180a2 0x4744e586528127 0x25cc28442618632) (w 0x16442c6854d0b9e 0x10d43b14509834e 0x151e0f3862a886b 0x1b3c28489df022e))) (q (q (w 0xb7400c83d1079e 0x1ca4373872508a2 0xc6402884ab04c2 0x194c08b863084c3) (w 0xf3c28489de8af7 0x31402a462387a2 0x922317c3cf00ab 0x16442848565098e)) (q (w 0x253c37244c7834e 0x23ca216c42b085a 0x14f440f80c50182 0x9dc255831900b6) (w 0x1f0c4b081de8183 0x11ac0ba85c903f6 0x12fc4ab8437088e 0x60420640c58976)))) (q (q (q (w 0x12940ba84470986 0x23ba062c0c50902 0x10dc0ef846b0292 0x8f425f84c3090a) (w 0x96c05e80c509f2 0x61c30f83350a32 0x186430a80190a12 0xf3c1c780c10256)) (q (w 0x114416e825107a2 0x15ec0d3842d04ee 0x1f92062c3190956 0x9dc0d981830a86) (w 0x52618c86530daa 0x14220c0c1b30fc9 0x1de416b84510b52 0x3b409584ab0b0e))) (q (q (w 0xe3c44b82dc83f7 0x79c0a481fb0eea 0x9841fa80c506fa 0x1512062c0510632) (w 0x26520a4c31904ee 0x7ee18c899b1396 0xd3a11ec3191395 0x6cc0c182518f7a)) (q (w 0xf441e781e70d9e 0x10b411e827705ba 0xc640fd8983034e 0x26405280510956) (w 0x7ee062809f0256 0x60c1e883cf04a1 0x190413b82dd0366 0x79c32981a7085a))))))) (q (q (q (q (q (q (w 0x4ac0fd83f51016 0x31404f80a50132 0x31602884ab0632 0x79c30d80550a79) (w 0xf441e780190d22 0xc6413b89cb05ba 0x1a8c349869f0956 0x3144c08051018a)) (q (w 0x85c374868a80a3 0x31619783990722 0x16940c1c0531021 0xfe41e483c50fea) (w 0x15c42d680c50662 0x172c2e685d30f2e 0x7ee04c82fd0632 0x137427581eb0e5d))) (q (q (w 0x94616a8728842f 0x143a130c05109d6 0xb562ad85e10f42 0x11b416a85b30ba9) (w 0x3042a342d5834e 0x641e883cf0d9e 0x8f4373872505ba 0x6610b84eb0632)) (q (w 0x15dc2b681370061 0x31422b85e1054a 0x105c23783990722 0x12ac18c81fb0292) (w 0xbf404f812b034e 0x22a42f986e48063 0xc60d383cb0062 0xbdc16b845710e1)))) (q (q (q (w 0x31617c82988183 0x6405280310c99 0x144275821704c2 0xc6254869c8033) (w 0x6600c805109d6 0xe3c2e780930f09 0xbf41a585930b32 0xad2028c2910cc2)) (q (w 0x105c35585c90f86 0x14ec462844f0482 0x12ac33080510786 0x14617e86c30522) (w 0x25a435840938632 0x150430e41498522 0x137425084ab0292 0xc6404986b70d86))) (q (q (w 0xdc00c868f0d7a 0x14435e40938072 0x150440540518632 0x137404980510d6e) (w 0x6434786c30942 0x2742028c0370072 0xee43b740938632 0xdf4275840707a6)) (q (w 0x16c02a883a8293 0x1af435686b90632 0x105a02ac2910cc2 0x1aac17982b50f52) (w 0x1520fdc1e70292 0xf3c0fd861d1016 0x1adc334866105ba 0x69c02880c10126))))) (q (q (q (q (w 0xa4400c86bd0d1e 0x6601c8319006e 0x114c331403793b2 0x35c4cc883480a3) (w 0x26ec1c140558482 0x1002049c72b09c2 0xdc04941fb93a6 0x71201bc0190e92)) (q (w 0x16c40e54093826e 0x643a886be842f 0x98600c89b4847b 0xb5e25583190c45) (w 0xd2c2d4827d0a11 0x11442c3875f0ef2 0x80442185a884fb 0x13fc2bf85c1075a))) (q (q (w 0x59a1a7c2310f42 0x170402684ff029a 0x11ac13882010546 0x14e42cb85cf0696) (w 0x17fc2fc85fb05e6 0xae41a788ed007e 0x9f419a833304b6 0x834105820505ae)) (q (w 0x11440d384ab0632 0x1de44d2834a807f 0x150c21742018ebe 0xccc15c82010aba) (w 0xb5c13f827d066a 0x11440d384ab0632 0x85c09c87f28403 0x1a4309420588b2)))) (q (q (q (w 0x9c4179811b0546 0x1d7c2e7834b082e 0x8c422d85430a92 0x96c15c8395040a) (w 0x9fc13e83350666 0x1bc439a84ab0632 0x8162288705034e 0xae41c7890d05a9)) (q (w 0xf3c28483350666 0x80410283c307a2 0x1144130837f007e 0x12ac18c89d90e56) (w 0x1afc35286f10e6a 0x643a080370e0a 0x6435f89c70072 0x12ec223899c806f))) (q (q (w 0x18e436b81b308ba 0x14643a680bd0786 0x1cac2708655030e 0x1d24250827713b2) (w 0x1a9434286f10e6a 0x6418c80370d7e 0x8bc2d881c6807f 0x17844c341878366)) (q (w 0x85c12481370ac6 0x1f644b94201834e 0xa5c10087a1026e 0xcd412e855b05aa) (w 0x114416e83cf098e 0xc6401f80c1047a 0x1afc37887350956 0x1d043528037034e)))))) (q (q (q (q (q (w 0x271c01bc0390032 0x1bca01fc0190d7e 0x32c13c420180ba 0x82e1b18790840b) (w 0x22c210bc35d123d 0x139c27a423d89c2 0x1161b5804484c3 0x30a110c24f0441)) (q (w 0xe9c22640c38496 0x93612685a48497 0x229a03cc00b00f1 0x32c446424f8852) (w 0x146215805084f3 0xd213ec2f711e9 0x86c3d740358dca 0x4c609881ba84ff))) (q (q (w 0x6203cc2ad00f1 0x7b431b41bb83c6 0x1aa436d8879070a 0x1eb44bb42978632) (w 0x1b8216ac01903da 0x48436782d787ca 0x7043e9866509ba 0xd2c18c83848697)) (q (w 0xe4608e863a869f 0x276c1c88243043d 0xcb41fa84d50832 0x18aa10fc4dd0632) (w 0x87c0f6861905ae 0xa5c26e834b069e 0x90e08b863c843f 0x90c14bc1ed0c35)))) (q (q (q (w 0x640dd82d5043e 0x17fc23d880e8377 0x87e22888ed10d6 0x9dc16e862f1075) (w 0xde436886d504fa 0x16c18c841903c6 0x1f4a13ec319070a 0x1b7a1a5c27d0382)) (q (w 0x11b21a7c2f900ae 0x16342e7846b056e 0x924108810b0672 0x42c45e855e8217) (w 0x8463cd87288217 0x172408580350671 0x16dc3e188f30f2e 0x159c20a83cf0192))) (q (q (w 0x9dc13c88dd08a2 0x10b43cd803582a2 0x106410881a70182 0x9f409583190956) (w 0xd2085c34b045e 0x18b431881a70182 0xd6117812b0632 0xd2108c8f30669)) (q (w 0x42c1fa841903da 0xd613e84ab0696 0x90a085c4190d45 0xb5401a8297006a) (w 0xd621080190376 0x4ea0ddc7951065 0xde01b80350e6a 0x26e213ec48503bd))))) (q (q (q (q (w 0xd44ec429787b2 0xb5601a872b056f 0x7841a5c0351369 0xe1601a80370dae) (w 0x127c0b9818f021d 0xa4040817f0362 0x2c43798073010a 0x1a43e783110156)) (q (w 0x46c309402986f6 0xa605e80290103 0x43e32a822f0d5e 0xffa014c0290ca9) (w 0xe3c1d285cf134e 0x11440ec87530aaa 0xf441e7802902a2 0x1bc418c810f0786))) (q (q (w 0x1a943a0837b045e 0x108c20d82d50caa 0xe1401b84ab0696 0x161a014c0350e92) (w 0x23ca087c591127a 0x32419a8333072a 0x9e422c81db021e 0x1a9432a827702a2)) (q (w 0x8bc39a8319083a 0xa43828749070a 0xa920bfc0350e82 0x16342818573018a) (w 0x23cc40f833500ae 0xc6406480cb0692 0xb740a883cf03b6 0x1bc439a831904ee)))) (q (q (q (w 0x69c0608385045e 0x1d24014870502fe 0xd3c14e4029806a 0x4ec35240c58532) (w 0xa601a87350052 0x5fe270868505ad 0xdc01482b70e56 0xb840fd4029806a)) (q (w 0x1b4c1f08082806b 0x13843828875006a 0x48430a40358e56 0x11ec3f84037823a) (w 0x87a041c0c711e2 0x54442b418f82a2 0x41c2ae87c304ee 0x7ee4d5802883b7))) (q (q (w 0x27630c809d0c75 0xda10fc11d0c29 0x186a15bc03f03da 0xadc4ec42d592ce) (w 0xfc0f6897c856f 0xade15b872b0052 0x3121a5c81d0c49 0x78c40640c591e6)) (q (w 0xd2c0a8888e869f 0x8bc18c80c7083e 0xc644e186ae8697 0x76a1c2c1cf06f2) (w 0x25dc20c8631034e 0xb54117834b0c2a 0x64014834f12fe 0xb5a0edc01903da)))))))) (q (q (q (q (q (q (q (w 0x76c0f684eb013a 0x6615b80290032 0xee436982970ba1 0x10041858296813b) (w 0x7ea04ec09d080e 0x3dc48141db8032 0x222207bc3e50f3a 0x16742cc85590b76)) (q (w 0x7ec4e1874c83f7 0x54422c8279021e 0x1d240f086d7045e 0x27432a827701ee) (w 0xa418c80390882 0x1a9434286f10e6a 0x6415b83f50706 0xada01cc1db01da))) (q (q (w 0xe0204ec01902fe 0xd2406240f7893a 0xe1407b84cd079e 0x1de43cb8571132e) (w 0x15742af85610ebe 0x78436b822f020e 0x1d240608655012e 0x1d040d3803f013a)) (q (w 0xa418c83830072 0x1bc439a82b707ea 0x76c07680190d4a 0x25e4b187628073) (w 0x1f0c3bc845102a2 0x1b5c11781070aba 0x1d2435281a703c2 0xe4276874109c2)))) (q (q (q (w 0x19540ed803f056e 0x108400cc0290032 0x1cd409d80188053 0x91c41c40198052) (w 0xec41ec84008053 0xfe11b81de8073 0x1dba04ec0bd1285 0xffa062c4010586)) (q (w 0x1dc08a40f7860e 0x192209dc3e3020f 0xc1c387417f876e 0x3c009825283b7) (w 0x8de137826b0562 0x8da092c1370249 0x6cc09242b7864a 0x14ea092c1cf06f2))) (q (q (w 0x144c05442d587e6 0x1fb2054c12b09ee 0x1ffa11ac2350296 0x94c4a6434b8196) (w 0x2400982b104ae 0xb8423f830b001e 0x13b41b983b7080e 0xecc192833c869f)) (q (w 0x80c04888fc8703 0x8ec12081be8707 0x95c05c83428477 0xac40098009001e) (w 0x23fa1a1c445046e 0xe163f881d708f2 0x20e063808308fa 0x9dc041439182a2))))) (q (q (q (q (w 0x120c4a6408382a2 0xdc41db87708733 0x128c44d8380874b 0x12fc20583988703) (w 0x25321ccc3b711ee 0xedc11b83431282 0xac615882568687 0x821ccc3710731)) (q (w 0xb72010c16d0356 0xcf20d5c7df08ea 0x8216ec26506ea 0xa44213402180ea) (w 0x102e27b8568875b 0x16a2214c2651029 0x3244b2442f88a2 0xc0e18189d4886f))) (q (q (w 0x267a220c00904ad 0x9dc40c4447823a 0x213c0e88414889b 0x1de446741d18f86) (w 0x103222bc4510f86 0x1a4222dc14504de 0xd4a22ec6a9045e 0x1cd2237c32306ba)) (q (w 0x193a23fc6d103ce 0x11fe23f862d022e 0xcca240c2370679 0x52c35044858fb6) (w 0x4140fb81d30297 0x1574285812b0962 0x71409c81370a9e 0x1ecc0d981c7012a)))) (q (q (q (w 0x4160d382490abe 0x41424d814b0fd9 0x1574285812b012a 0x71409c8137038e) (w 0x9242af87b30366 0xe5c0544105834e 0x4ac27d857d0ad6 0x132c23388d48153)) (q (w 0x150c2a687790be2 0x125c0d981c7030e 0x3641ef81a88297 0x3de1f180f6830f) (w 0x5d20e2c2bb0879 0x44433781ff035a 0xc14429813b00ee 0x4e412f87ba835b))) (q (q (w 0x7fe27088c883ef 0x250a233c3b10801 0x129636b81b31176 0x1ad2263c04903bd) (w 0x1c3a266c6b30032 0x1c7a26ac71b0032 0x3c14544f58032 0xf7c20044f785be)) (q (w 0x14261ea846689ff 0x254a049c2190125 0x122c491450f8712 0x1b3400c86ca8a27) (w 0xf2e1e581aa8a33 0x126e24d8499049d 0x1b1229ec20f0491 0x69c393454191de)))))) (q (q (q (q (q (w 0xc7c1e7874c8a8b 0x151e210865c863f 0x120c26988d706b1 0x123c3bd877707e2) (w 0x34003836d068e 0x79c2e34561883e 0x3400380110acf 0x59c14a84148ad3)) (q (w 0x155429a85bb0b9e 0x69c22881511066 0x1774346822f0d02 0x7bc12c856903da) (w 0x1064008800d000e 0x4420f85830ac2 0x1a1214ac00d000e 0x108434245618832))) (q (q (w 0x16ec2ff80968ad7 0x54441985550ab2 0x15a4117856b04b2 0x340f685dd08a2) (w 0x15843408011000e 0xf0c43745698d0a 0x14f4344853b0ad7 0x160c13b8415089e)) (q (w 0x16ec282855d083e 0x20cc2aa85570a16 0x15a42d082950cea 0x54434281ed0bba) (w 0x340038011034e 0x147a282c5610d02 0x10dc1c2453b89ba 0x58c04981390a7e)))) (q (q (q (w 0x19ec333852f0a86 0x8a411681510366 0x15ac26c455784ee 0x1d7c3e18415089e) (w 0xe7c3bf456b84ee 0xf1402b824f0e9e 0x19e417e874d100a 0x1394229847308f2)) (q (w 0x15ac0dc84150826 0x155c285875f0f86 0x1a2420f858304ee 0x89c11682290a76) (w 0x5c40a881a70a0a 0x1584340867b0cce 0x15a42d082950cea 0x186434281ed0bba))) (q (q (w 0x151c00680070022 0x3434285670d0a 0x1e30c8011000e 0x3f2006c2bd0755) (w 0xbbc1ad401187ba 0x33a07ec11505d6 0xb7c14540cf8132 0xa5620f868482e3)) (q (w 0xd6e12e84390ead 0x22021cfc82911f5 0xb0420043ab87ba 0x151e25389328a0b) (w 0x1e00381170c75 0x10022abc1170029 0xd9c1a94561875e 0xda406c87c08acf))))) (q (q (q (q (w 0xabc2ab89510ad3 0x1c15482ab04aa 0x155c22385da8aaf 0x1c15482ab055e) (w 0x155e1c984b0888f 0x21621adc3a306b5 0xa34206456b80b6 0x15ee1ee85668aef)) (q (w 0xabc4f1841f0de5 0x15fe00382a90556 0x9dc1c881ed12a1 0x108412c81e30b8e) (w 0xaa415584470e36 0xe462bf8007055e 0x267a096c12d0aed 0x167c1c885dd0f1a))) (q (q (w 0xaac223871b0032 0x15de00382af0552 0x171c08283e50db9 0x3b42c081e701ea) (w 0x5bc08083410172 0x167c00a821b025a 0x10844a685dd04b2 0x119409982a90722)) (q (w 0x15dc2c28371055e 0x406003825304ae 0x12c42f888e90bc9 0x4042d0849708a2) (w 0xe3c048859f0436 0xcf41a0894d002a 0x1c6c12b825306e2 0xabc15482ab088e)))) (q (q (q (w 0x16141c885dd000e 0x168200ac57f0aee 0x176c223871b0796 0xabc15482ab002a) (w 0x2572080c57f000e 0x4842ec410586ee 0x94c2558105025b 0x161400a85db04ae)) (q (w 0xabc15582a90aee 0x79c0964105800e 0x8ec29d8173037e 0x4142cf84a1091a) (w 0xe4400a85db0202 0xaac12b813308ca 0x5600382af0552 0x1bca080c4510979))) (q (q (w 0xf8c03c4015802a 0x4b61ed892c820b 0x23e2099c3d51259 0x5be18c83310b12) (w 0xd020dfc4e108cd 0x2c42d5423b8166 0x1742d542538156 0xe7c3ad405d80c2)) (q (w 0x11cc25842578632 0xaa608b865884b3 0x58a157c151105d 0x9dc1c24391834e) (w 0x69c29e438582a2 0xebc1da84f6873f 0xd6225ec401080a 0x22e2176c2e905da))))))) (q (q (q (q (q (q (w 0xed44e6453d80b6 0xb6616c843e8aef 0x87610e843b0969 0x2482131c2b304c5) (w 0x13bc1fe42b387aa 0xfa411b443f860a 0x8ee133823a846f 0x99e45982810011)) (q (w 0x24aa140c08d1001 0x8bc393457f84d6 0xc1c08d86088b03 0x10041da83af0862) (w 0x160436183e50f92 0x10c22c1c377034e 0xf4c2008305075e 0x160c35e85770ede))) (q (q (w 0x18fc1bb8671091e 0x3140a4458383d2 0x3161bb84eb076e 0x52633888e11249) (w 0x1b0407685830fa5 0x113c48c4583818a 0x151e15685468b0b 0x1f2420082c10782)) (q (w 0x10641be83e50b06 0x19c42c045838956 0x1a3c0d385830d86 0x1af40f386ab0842) (w 0x31426645818832 0xd62062c5810d82 0xf6c14383d302e2 0x8bc21a417186fa)))) (q (q (q (w 0x12ec3c28203092a 0x26fc21884450986 0x3640b842038d82 0x69c06285090406) (w 0x107c35e85810d82 0x1aac210868f0832 0x1f5a062c37d03ce 0x5c622881510dd6)) (q (w 0x16e40b884210d1d 0x20dc2ff85f90ab2 0x1b0c27786bd045e 0x31427586c109ca) (w 0x63a062c0ed0fa6 0xc05c418f845e 0x15642dc84ac8407 0x3144d6861c850f))) (q (q (w 0x1012062c7ef0d6e 0xa2c2b3443185e6 0x24dc46b857a886b 0xe3c4a544ad8906) (w 0x8de1f782368977 0x132c2ff82870bf1 0x234c498828a850f 0x13361b588de8987)) (q (w 0x23ca2b3c0d91241 0x1d722bdc27b04ea 0x31435f45818eca 0xb8c16f85808b07) (w 0x162620c89328b03 0xd4a2b3c36d0acd 0x24a22ccc3610646 0x167622887c30ef2))))) (q (q (q (q (w 0x23322d0c051081d 0x9c420745a59146 0xc5e18b847906a6 0x7fa207c76b0e6d) (w 0x19447141ff87ba 0x117c1f6818c8b57 0x117e12e8822831b 0xbd61e682f507f1)) (q (w 0x952038c18500e1 0x166449781a9011a 0x2e0058202811b 0x80e14f82630539) (w 0x1f82131c4df0ee5 0x128426b8957032e 0xb404688be832f 0xffa016c32306c2))) (q (q (w 0x18d2162c2c50596 0x156a1e6c6a703de 0x12c41e887a1057a 0x16a446584cb095e) (w 0x150c2a687790be2 0xac16742bd892e 0xccc15c80c28057 0x542d340c3866a)) (q (w 0xae608b864a802b 0xb3e31380190c51 0x169e34c80190d35 0x92e28680a50495) (w 0x1c74286c3190f6d 0x16a638887430ca6 0x1c4c35f89c10e8d 0x13d627a87128b63)))) (q (q (q (w 0xaaa005c00b0a25 0x2622289c0ad0166 0x65a2d9c3af076a 0x5ec25745c789c2) (w 0x17d20bdc2130492 0x2682109c3af076a 0xf7c39f45d987ca 0x6fe1eb81be8bbb)) (q (w 0x23622b3c3e90acd 0x13ac1d245f386f6 0xe662758398874b 0x1602099c3290265) (w 0x201c00e432987da 0xe061d98380803b 0x92a07ec3f301f9 0x1c4ce424b8436))) (q (q (w 0xd63c380348b03 0x7da0d6c3e30359 0x5741d641f7814e 0x182618282f0875b) (w 0x171a30cc0090029 0x86c3c045c787ba 0xc1c18689e28c3b 0x18be1ee892c8c47)) (q (w 0x18e61ef850510f9 0xa2a21ac9370869 0xff449b83530612 0x1d1a31dc483054e) (w 0xabc36c463f83ce 0x25e232dc0bd01ae 0x21a420084a70582 0x244c3a583e50f92)))))) (q (q (q (q (q (w 0x19761be8227045e 0x197407688330799 0x198e0f680c48cc3 0x25ec188838900f5) (w 0xe54126884480f7 0x1c1c3ba8335071e 0x93638a83190e72 0x93403d80bb0b45)) (q (w 0x142c3af87bf0dde 0x2943f285430a96 0x195c0d981c10e2a 0x2ee1ec856080f7) (w 0xc2c126c18f0e85 0xf0c1f289790e96 0x1aa1c4c40105c2 0x44407d850f000a))) (q (q (w 0xc1c48981050a26 0xfec160897905ca 0x1a2405d897b0712 0x7bc0f386d906fa) (w 0xb2088c0ed079a 0x106412642e587be 0xe261948404849b 0xb41da83af12f2)) (q (w 0xf7427283670d12 0x16242418434872b 0x107c1ee84e506ce 0xe561ca83c0879b) (w 0x10041ca82ad0799 0xe561ee84e506ce 0xb0620082c10809 0xd9c27283dd072a)))) (q (q (q (w 0xf3621086a6872b 0x16ec2ac85fb081d 0xf321ecc22f0b7e 0xf943a583c3049a) (w 0x9dc0fd874c849b 0xf321fdc31902a2 0x10d631a840f8106 0x1d0a287c0830c69)) (q (w 0xed42288979060a 0x2ec1e98401082a 0x9dc41985550b76 0x9341e6848f02a2) (w 0x10d40f686c1045e 0xf3c10843058e2a 0x9dc1fd8459021e 0x3244c8831902a2))) (q (q (w 0x1b040d982050e72 0x8bc4e283cd0632 0x18d40f686c10366 0x143a108c305081e) (w 0x8461e6821106fa 0x1982182c227127d 0x139433183cd0cb6 0x13449c8332886b)) (q (w 0x14d42008167071e 0x69c2a885550f2e 0xe143a18435017a 0x198c0d9841902a2) (w 0xc64207863506fa 0x1d2c272824d079a 0x4443e4424d8422 0x198c32e807b06fa))))) (q (q (q (q (w 0x1d9203dc37d0f92 0x10541378341089e 0x3d412682770e2a 0x3442cf841f0e0e) (w 0xdf41f2807b01aa 0x15542dd83cd02a2 0x1c840f386d9086a 0x6ec3f2407b872a)) (q (w 0x1b040d983cd0cae 0x79c36c822f03da 0x101a07ac07b0e96 0x2ec4bd8979076a) (w 0xdf446c80f50e2a 0x21f416f897881eb 0xdf42b485670c72 0x79c10886d88223))) (q (q (w 0x1ec3a580f50e0e 0x1ee24781110e42 0x3d628587c302e1 0x1ec31a81170cad) (w 0x3160f180c480f7 0x1faa088c40b0405 0x30a0b8c325075e 0x1ec3a3401b8036)) (q (w 0x6e400d81648187 0x152c28585350f7e 0x1eec0e485430a92 0xc640d987bd02a2) (w 0x6e36086a712d6 0x1cec0e4c45f0d29 0xc64298852f0f2e 0x7dc06484fb0722)))) (q (q (q (w 0x1bd439c801b070a 0x6cc3de86a702a2 0xc64061872d0d82 0x43c0e483fa8037) (w 0x32421b850112e2 0x1bd439c838504ee 0x6cc3de86a702a2 0x166c18c80c30e5a)) (q (w 0x1a9c3a38139026e 0x1d1a00dc6c10036 0x6e00d87430832 0x20c383841f0e8d) (w 0x7b431a41c98d4e 0x6e3a3801b0392 0x1b620e4c1390a05 0x48431a801b0c7e))) (q (q (w 0x1d1a00dc0c30e5a 0x1d1a00dc01b0842 0xebc3c440c383da 0xc7447941e3864a) (w 0x80e19c83330636 0x8fa108c8250e29 0x8fe1b480d30656 0x1042126c30f121d)) (q (w 0x1bea16fc455029a 0xe1423d847d0f26 0x16bc23a87e6872b 0xfee12087e2879b) (w 0x102e206813f084d 0x2342207c1891115 0xbac02144358336 0xbae052885c8087)))))))))) (q (q (q (q (w 0x11561eb83e10e35 0x4b6099812d001d 0x7ca22cc4ed0f89 0x1bda27dc0fb00ce) (w 0x16f442a450f87da 0x85c05680148ac3 0x1e9a2c4c323112a 0xa8a2cdc21b074e)) (q (w 0x5201ec049007a 0x241a024c0eb01c6 0x30c31a40e387aa 0xe6e1cd83a081d7) (w 0x189a155c0230555 0x1ec39643a183ce 0x192400c864a8b3f 0xc8c1b0833c8b47))) (q (q (w 0x16f610788fc8b5f 0x14161be850507a5 0x24e20afc1b302bd 0x111c26a463f809a) (w 0xedc004800f0026 0xd2c34144478772 0x73c1bc855902be 0x474325434b8366)) (q (w 0x196e26e819689ab 0xc2418089550881 0xac600482b08883 0x186232ec9930d4d) (w 0xac230cc013001e 0xe1c30c42b1801e 0x128426e82c9097e 0x65c2228454870f)))) (q (q (q (w 0x65e27586750f06 0x11561d983bb0c31 0x1932330c3090c31 0x12b426c461d8c3a) (w 0xf741b384e509ae 0xf741c481fe895b 0xa9c171886483ff 0xb8e2a3893309a6)) (q (w 0x38619580e106a9 0x11b21c8c1510721 0x125422784b10976 0xf94272886909b2) (w 0x64428801a88db 0x79c44c86908977 0x167c18c81ed0b06 0x7b631e83f50032))) (q (q (w 0xf0c1f281ab0d51 0x36430d46658d46 0x17fc2df895e8ccf 0x19b62d984808cd3) (w 0x12f61b384bd0b31 0xb22ccc3d70a8d 0xba43f04671846e 0x212233bc3ed0eba)) (q (w 0xfcc1f5467984de 0xfce1ed843e87d7 0x13f222cc30b08b1 0xf9c26144fd841e) (w 0x6f42c144c3855a 0x19ee0f3845c837b 0x160a0edc30d03b5 0xb5816a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683920247373133037572),(3,163),(4,119860593524869),(5,65289853495502267374305415),(6,2211045119104011747347490360803356),(7,119860593524871),(8,1148557009174143191),(9,119860593524883),(10,131951194325124),(12,16979255381),(13,138546787311701),(14,572025879736541237),(16,1085481873097220241),(20,1387176309423513620),(21,584376010969011970168549965992),(22,9187478468785342161058),(24,15033761832),(26,9408979024643480944664),(27,1245281),(28,1153060607929049304),(29,999917878961578119),(30,7969930299079092658311),(31,6752310066280509227158),(33,13423403151),(34,8191322753158112985223),(36,1080982120351064196),(37,7305658333200229924999),(40,34156249986663390040768556),(42,9408965509455008948377),(46,7895895594564756512854),(56,112162870763652),(60,122059683471495),(61,138555177050236),(64,16644177949),(65,391853303446970393),(67,13209409048328048140361),(68,38388006895679902000422967),(69,12544200348019135275027),(70,75263823593770421912248452),(71,100067639189659),(73,11363757328498919055401),(75,115465624213973144688902182),(78,1396198906136027189),(84,20771337599837721755763337266649415684),(90,117108257234996),(93,1153045214363582677),(95,2150098843603716468584700197396484),(96,4685981949314176983088),(97,138550613057660),(98,16711606324),(102,1914099668205010992),(103,14647097636781151133702),(111,824251100920053800),(112,122060287959187),(113,77380144799410672321093833),(114,972895731307823254),(115,999917878962151559),(117,138550612819992),(121,210015244632123),(122,1860056472676130857),(123,1013430876934627473),(126,1148536116372553878),(128,13208440776057699360841),(129,9408924968812025708689),(130,123708950913159),(131,999912929481638033),(133,136900472864808),(135,1535765960001511462),(136,6652838345989826892325654798319620),(146,421967749017621098016838501415330152333316),(147,9445818456959444779153),(148,1139534415213011092),(149,548888),(150,8302007728900404772999),(151,95668787273862),(152,77077913330979720920457388),(153,1013430327178879111),(157,1013423728363749521),(158,1315079681447600132),(163,968391031027835033),(164,6641399892413900357687),(165,314474553079592963810383011860),(167,13422567496),(170,170427993702447),(172,100067236446375),(173,117661167575174),(175,15975159623998408925225),(176,138554573168781),(181,1769972931565568044),(183,3394592769464752218180),(184,123709756711113),(186,102266259734690),(188,89471283784231328468238340),(189,14020966716627682312237),(191,1139534415614607388),(192,1387155418165714973),(193,99136086609449551411879943),(195,1121520016703529113),(197,14094753694022032130095),(198,1148557009375387855),(199,572019281391706153),(202,4686036006805302919216),(203,77078356174453923959717974),(204,9408965509455009005718),(206,1819512527466668073),(212,1121518367436087446),(213,572019281391968329),(214,72846082598948770449334408),(220,1396163716931960851),(221,1391646373409366057),(222,12013690932),(223,1148557008301678808),(226,1639371844329447468),(228,123615100264526885496700934),(232,15237506048676554334263),(237,8302016734450324480084),(241,1013430326977274009),(244,10268082216),(245,17046683745),(246,75263934062532691300622376),(250,1121506268646277174),(251,25692699261630871540932613),(252,105016045502636),(253,1544773159256252454),(255,77380661434356521273852119),(256,9150274191577006022788),(257,841831266642862133021270769670),(258,26297162171439285639913479),(260,14020088505352482938909),(261,999917329071923353),(264,1135023662652203101),(265,1117016417478811854),(267,1139534415213011077),(270,14020088508101261893661),(271,10201341976),(272,32039670540121858879045636),(274,138551150084251),(282,11437553313092724973609),(283,122609976647877),(284,77078245444448234050519202),(285,7969952822025367265413),(286,1148557009375469775),(287,1148541614467260563),(289,11274616857),(290,9371945888628964769934),(293,68725181423645),(294,1148550411231887561),(295,309519165997544756919495245870),(296,16107962480),(297,7896021699202881994838),(298,896305396087570564),(299,26297272838395678129823769),(300,1711436584522055740),(304,9408924968811555397777),(305,1148557009375371469),(307,8043748802220925706402),(313,38388006850642805812437047),(316,391858251719172103),(318,1130507972356915350),(319,1878069769794920477),(320,968391031363133587),(322,1013428127148482695),(323,4686022494354066038822),(324,117661570236615),(325,113263121064070),(326,1135039063399170220),(327,117661570228358),(330,1646755),(331,136354543165644),(338,15053020595190753755202),(340,17046683673),(341,7637681711578803675270),(343,1396146124611723286),(344,981900731069595794),(345,1013430327178879126),(346,1612349144436236329),(347,117112150016197),(348,14362001433),(350,6267579042081335271672296522612780),(352,1153045214564909261),(353,9445872495206566863053),(354,1013431976446238861),(356,1148557009912176828),(358,120960709206217),(359,1139528367697231896),(362,1148557009912447183),(363,9445881522747591794850),(364,13503584177088541483054),(365,990910129817165977),(366,990909030104375449),(367,1612350795582660649),(368,1153045214430691535),(369,5192928284126414261216808191852756),(370,9187491979584224272546),(373,11363757346091440709661),(374,1076479072627450006),(378,12987079838376689000521),(385,932355635596632200),(386,1153061706366836799),(395,13208868674655000313939),(399,1540300897656692809),(400,1540278906215669779),(404,9445881502405955821775),(417,5192923324204827137583255054090392),(421,71946615422696261450314445896686911492),(422,1117003218775326857),(423,1139543211977121945),(424,1144051204818452534),(427,972895731106570390),(429,114860497212371975625351241),(431,117111478493331),(439,76472860084835697019748486),(444,1491011),(447,119307280056392),(448,1153060607526371541),(449,1387212599078608949),(450,3210062261838185570326),(451,77078356174462170498187452),(452,77380661308245835498840271),(453,1153061707440685264),(456,1333127615799959588),(458,3210062270084858322966),(460,1139547610023633084),(461,116556621946973),(463,11806479219254102499369),(464,1121512867729408024),(466,1139547610023633044),(469,1148541614467752086),(470,136355548569641),(478,633902378470293671467420491992),(483,119688342092277903713206338),(485,572019281593294921),(486,1589839394113216572),(489,9445854485756463677593),(492,1616862092596797462),(501,1148540514217558056),(505,75264524615085071064031439),(509,108208269694886635664851014),(517,74962256316236159713312901),(519,15905955972),(523,1657386792661942313),(530,38388006841625159586455600),(532,990909029500002452),(534,508965587604021296),(535,1720444884227940439),(536,1153045214564909137),(537,1387177408666705956),(538,936828446616625201),(539,14647106643980540108804),(542,1639371844329504812),(543,75264524615086170844102863),(544,68010121084113462272213138),(547,1139534415615705294),(550,12101455965657785245721),(554,1139542661952872654),(555,15237582624165011726398),(556,9335137992517187469517),(557,1062973771169046661),(558,1144014372185038888),(559,12544222866021097775177),(560,1153061708514443439),(561,131957436039342),(563,9445872500154973249752),(566,63145794357942331747352384642027585584),(567,1013431976379195590),(575,876598),(576,8117549295912521187534),(578,102770058275970783923052564),(584,1720497661725851761),(589,37783470270965980770877486),(591,8302034753246343667857),(594,74960116002953724585811990),(596,11275083816),(598,9408960997608574746814),(601,136904230830152),(603,13422362649),(605,1531271707766267924),(606,77380439947316950917095624),(609,1148538315999994056),(611,7342659925882862485639),(614,8191322758109136871577),(616,1148554259522642124),(618,14362091606),(625,972895730435014803),(628,544758907138954726934582444164),(634,139104865665236),(635,981899631423717575),(636,12685050031),(637,614083548195233381211310293137),(638,563000536660877332),(639,1153045214430691543),(640,1823994134176776196),(641,1842008532686258180),(642,9445854485756463653017),(643,15385147558008749203476),(644,9445872500154771898583),(645,3383607),(646,4612077878327770497053),(647,1148554259388358860),(648,1860053722890649650),(649,7859245309593845407878),(650,2629943),(651,1657386791655301168),(652,1139528367697477686),(655,9445881522748598501550),(656,15385147574503235821645),(659,3318049),(660,14352044320389790793794),(661,119311306506264),(665,3449129),(666,3481897),(667,24181209932205710035435528),(668,3547433),(669,9408979025202901401774),(670,10920801284648174125081),(671,1783483730447679532),(672,34156213124698791014170662),(674,4686036006802215632937),(675,1153061708447334619),(678,3547445),(679,3416445),(681,38387896201690914952200230),(683,14020088513048997437500),(684,3547447),(685,14942340130748496445506),(688,14094924830807268507718),(690,3547457),(691,136903896260761),(692,123709488152729),(693,84627943648308485461057558),(696,3449161),(697,3481929),(698,2941257),(699,9445818456959042101453),(700,1139534415213011140),(701,32039855016567046115205138),(702,14610298737421724516418),(703,1013428677710028948),(704,1153061707238965398),(705,1474612),(706,1153061707440439407),(708,626470203729587025750044909702),(709,563000536660877337),(711,7464233777429770583498205906436162),(713,34155733495852522185310281),(715,3449175),(716,1153061708447359195),(717,11400650854581838192669),(718,1860056472676253758),(719,138555176222816),(720,7261382442178179844518984678850604),(721,139102583947292),(722,13209264926540284968967),(723,1139528367697362984),(724,76171182036763894597722162),(725,7785431311701242953865),(726,3514721),(727,1121517267924459716),(728,1135043459767762994),(729,8302030245798761267240),(730,1121528258879160374),(732,3449191),(733,3481959),(734,1387177408398270484),(739,9408979012007419895970),(743,3481969),(744,9445818456959444779215),(747,3121461),(748,140202699489376),(749,1008926177124515936),(750,123709488275639),(751,940899719710343969995888762940),(752,37480722203628425615786028),(753,51177427936563469212387987540404125700),(755,990910679572709509),(756,51177427936563469212387987541813526534),(759,15790975927630359339028),(761,1153045213558153369),(762,136354073264332),(766,9445881522749135487159),(770,999917328870719671),(772,72846562295392469364818062),(779,123314344747336099095494722),(780,131956026753228),(782,93095552814674201868124185),(784,2576128491667288936085707345477676),(785,8302016732800453058632),(791,9408852906269715611783),(796,1153045214162247885),(797,633901168511330271976415224013),(799,972861642218053641),(802,1148541615004549255),(808,4169243416824295890985),(813,9408979025201693687970),(814,138549739888680),(815,262463237744544753136515039236),(816,8855450585157538005193),(817,16711360564),(818,72543851216106001500020776),(819,968366288995155992),(820,1945624865596293182),(821,51509734935508186912649946079026003972),(822,557138912105542943020330319912),(823,8892344050210917433480),(824,9187469458837174001826),(825,1945624866401779772),(827,77380661434343326463181007),(828,972895731307413637),(829,9372067478120912379944),(830,77380144799411771899838671),(831,1121515609998917656),(835,1612342547567656967),(837,2150158272886700134584118252052486),(861,1441214007326769193),(873,1139547060267884750),(889,136349240836228),(893,1612342547366469673),(909,981902380337037398),(915,4686036006802215632944),(921,1720444885033427038),(923,1720444884832075831),(940,999917878961954963),(943,3383639),(946,1153061708313116883),(948,116551789518869),(955,1148536666665402521),(956,3383679),(957,84122774044758),(958,1013428127551529110),(961,1148557009912430812),(963,119303454654488),(966,562997787881807901),(967,1148557009912299708),(971,3416405),(972,123709488251033),(973,4685909891719736254505),(975,1720444884831944759),(976,1819524075560099884),(978,11363577185613537116185),(979,1391681012522254396),(981,1116976830227316788),(984,1711436585126035509),(985,3416373),(987,4612068869479248314397),(990,391858251249369095),(991,3514709),(993,3383655),(995,65289669037080275546341511),(996,1153061707440652496),(997,37783433282875301464145940),(998,972894631594893460),(1000,38388006873147058443141158),(1001,136892821962776),(1002,1121512865716142134),(1006,16710696988),(1010,1387155418031472669),(1012,1387141674270367780),(1014,1396149973036736550),(1019,1396185707164639270),(1020,12544222866021097578525),(1021,1711437685778513980),(1022,1540282755446382662),(1025,1873531533537984534),(1028,1143983578141630485),(1033,196821105123395),(1035,767599902602380218662916603942),(1043,138546787393561),(1045,139646432944181),(1048,972894631594008597),(1049,1396149973036736553),(1051,1720444885033427006),(1054,14020088513050473570349),(1055,113260906021007),(1056,16912982191),(1059,15033171993),(1061,4612235505416387600413),(1062,10920801280799883444249),(1066,1720444884832100446),(1069,38388006967750141026107440),(1071,1535771458297954312),(1072,1013430327178879174),(1075,14020088513048594579485),(1078,1711436584052031547),(1081,3394592769464282038292),(1085,1153045214162190431),(1086,1153045214162247888),(1087,9445818456959042117839),(1091,12544902944752088555602),(1096,1612349145577234470),(1097,1657394489444892720),(1098,9335065929974743187604),(1099,1153045214430691423),(1102,1720444885033402430),(1103,138004548583588),(1105,196819158228999),(1106,1135029716073300092),(1109,12101424440460527869977),(1110,972895727079120967),(1111,76170591758970140204089492),(1114,1148548762098712766),(1115,13245091034087286947865),(1120,1004420927826411592),(1122,1148557009912316094),(1123,131957436039359),(1130,1711436586065690677),(1131,131405062922374),(1133,9335065929974743072916),(1138,65289927305007556807803014),(1139,7969961829224554872966),(1141,1612350795582922825),(1142,1720444884227964990),(1145,262470492295739760873408970758),(1148,1477228511902638148),(1150,1387141674270367764),(1156,123709488275609),(1157,140202162692249),(1158,1013431976714764369),(1159,1148550411231887568),(1160,7969930299079226622085),(1162,11363577188362316300317),(1163,67103352950441144154128518),(1165,120411020517526),(1169,972894631594926228),(1175,1121518367436087431),(1177,9445881521099331322062),(1178,1616862088905768998),(1179,1130525566757953671),(1181,13577375657531823169584),(1185,1396185707164639254),(1186,1153061709319774398),(1187,1657386792661884945),(1188,999917878962077849),(1194,1013429776953188487),(1196,8191336258459235664014),(1197,8302034750497363517593),(1201,196820836663334),(1206,8301940140817106763921),(1207,1657386792527724585),(1208,1819512527802261548),(1209,1387137825308483604),(1210,83568588398613),(1218,1143983580289343509),(1220,981897982156013608),(1221,140200551743650),(1222,999918974111203470),(1226,8264952076524132671509),(1227,12617964804669790674951),(1233,1657386790648414255),(1236,8195039380925048233427537897537589),(1239,1153061709319626942),(1240,136349710737540),(1241,1117016417277452433),(1242,2031768),(1243,9445818456959310561425),(1245,2031641),(1246,8154397711225463046279),(1255,9150670551779823460556),(1260,2031713),(1262,51177427936563469212387985891740778502),(1264,1153061709319733421),(1270,2031840),(1271,1974496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2603530,get4 s2603530 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2603530 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e20e6c1cd0b05 0x2ac2c140b98382 0x2be05785828157 0x160a058c0b10b05) (w 0x7842c140b7816e 0x88e0e0822283c3 0x160a0a0c1410b05 0x7040f84145828a)) (q (w 0x7ce0e081f283e3 0x160a047c1c1011d 0x13a42c14147828e 0xb6e16d858289d3) (w 0x265227cc1c109f1 0x4c42c146818382 0xb5e16b85828263 0xd0a0fcc1c103f1))) (q (q (w 0x116c2c143438382 0x5260e0814888b7 0x2a2d8c1c10b61 0x704015400b8382) (w 0x78e0f185828057 0x160a061c0c30b05 0x94c2c140eb81d6 0x7060e084fa84a7)) (q (w 0x72a27dc1b31229 0x8d405f4583826e 0x104205fc1b303ae 0x2fa11ac33308f2) (w 0x4e409b87ed0466 0x142c29a853d017f 0x1982119c5430a92 0xc8c24043018602)))) (q (q (q (w 0xfc44a4441186ba 0x198610a84b08a7b 0xd4a2f3c0b30bcd 0xa043be468391ae) (w 0xb341da83af0026 0xa8c01d82aa8503 0xf6c19182650f9a 0x1c30c830104ce)) (q (w 0xb341da83af06ca 0x99a140c41b0502 0x1c4a133c3b10772 0x11ec37d42ab8832) (w 0x6a166c7c303a6 0x86c433401b8032 0xe261ee8388875f 0x12163d987970909))) (q (q (w 0xa9c15683c105c1 0x1a260d3893a8d0b 0x1ecc33181810c95 0x1b340a881670a62) (w 0x1a361d281e70e16 0x1c74419822708d9 0x10642a7850b0baa 0x1c8c298852f0a72)) (q (w 0x1b8c0a8842502ce 0x177c385869b009a 0x14c42a78663041e 0x79c366815102ce) (w 0xdf40d2868d0e42 0x174307869b009a 0x8c012802700c6 0x1c8a002c0050e32))))) (q (q (q (q (w 0x20cc3fb8227128a 0x6cc3f285430a16 0x198c011c15109d6 0x79c38586cd0c96) (w 0x96210869b074a 0x6cc0eb80bd01f5 0x9bc09a85de804f 0x153c27d87e90e16)) (q (w 0xdf401385510f66 0x854210869b02a2 0x1b3432580250e42 0x1c6a012c1e70cc6) (w 0x10642cc83e50a0a 0xe9c34287d10e46 0x6cc0118721091e 0xdf40f386cd02a2))) (q (q (w 0x9e385864b041a 0x1a6c01280b304a6 0xfd400280030842 0x11dc49a8962800b) (w 0xa1c2dd8962804b 0x8bc3fb84510aaa 0x1c2c011864a809b 0x1343918197076e)) (q (w 0x1a6c0a884190e3a 0x1a6c01386628047 0x144c03580fa804f 0x141438d8105060e) (w 0x9c3bd83e50f92 0x1c8c20c8599083e 0x161be80050cea 0x1f442a9838f112d)))) (q (q (q (w 0x83c002822f092e 0x198c0d980230e42 0xdf40f386cd02a2 0x8bc14340058d36) (w 0x79c366402382a2 0x1c7424b84510046 0x139427787210e46 0x1c7c34d800509d6)) (q (w 0x258a002c71f0842 0x135438c402780a2 0x12e41464005800a 0x10340c4802e80a3) (w 0x8e40f9405d8286 0x13cc46d84f080c7 0xa9c2f983be80d7 0x6241b789ec8313))) (q (q (w 0x10a420d832500d6 0x954243805d00c6 0xba414182e70a26 0x108c13282a3083e) (w 0xdd4241835f0b56 0x1440e64063852a 0x174031814508b6 0xa0c28982550852)) (q (w 0xa8c243848b054e 0xa542d583750836 0x3ea028c26506be 0x1441478047016a) (w 0xdd413282a30646 0x1761af82950b56 0xa3c023833b01f5 0xdd413282a30646)))))) (q (q (q (q (q (w 0xd7c02882950b56 0xa3c023803e80c7 0x18c015844903e6 0xac4147803d00ba) (w 0x108c151841f00a2 0x121c245837504ca 0xa542d58323064a 0x107c4f6402b86be)) (q (w 0xc940158441007b 0x178a015c29506be 0x4dc09c847b05be 0x268a01fc1cb038e) (w 0x1f1c30c4051833e 0x9940b883b512aa 0xd7c00a805f05ba 0xae1ba802b0476))) (q (q (w 0xac201ec41b007a 0x131a02ec327064a 0x46c32a4047808e 0x54c0a689dc80bf) (w 0x16dc2f884150a9a 0x114424b85070962 0x88c06240638436 0xfac0b681730592)) (q (w 0x90435288c50a76 0x1ac13183ea80d7 0x9042d386a5118a 0xafc02e833e80d7) (w 0xcc281414d868a 0xd5412186668067 0x5c635283610646 0x5c41ed83d50cd9)))) (q (q (q (w 0x12a434e83610646 0x17c441e41718d4a 0x62624b854d057a 0x75406386630c35) (w 0x107c34b810108f6 0x17fc2fc85590b72 0x1a4422e801d0e6e 0x125c26281710d36)) (q (w 0x1a920cbc6a508a2 0x10d406f419f818a 0x1dc183813b08d6 0x10bc3038227049e) (w 0x46c0c580f30996 0x17b42b287790b9e 0xb4431e85f10bca 0x1a4c1c785b30962))) (q (q (w 0x114424b81710d36 0x173c486846881bf 0x8c412784af0bda 0x3cc265842f07a2) (w 0x5c434d869310aa 0x1a94228849706e2 0xffa079c19701be 0x71c07b8091029a)) (q (w 0x4044a3847b0c0e 0x16e42e7841f0d2e 0x37c07985f90bf6 0x11440cb819f0312) (w 0x5c434d86930d3e 0x100206fc6a506e2 0x3ce35284ef06e2 0x13bc07985d10b65))))) (q (q (q (q (w 0x1a941b880df0d46 0x100206fc4ab0cba 0x37c354837109ca 0x46c30340f38d4a) (w 0x3cc2d98405060e 0x37c35484e50c7a 0x100206fc6a506e2 0x37c03d84eb076e)) (q (w 0xff206fc6a506e2 0x37c01840f38602 0x3de20f86a481bf 0x40606f83bb07d5) (w 0xf0c0d5806b0d51 0x1a6c07b869701be 0xe0c331406b82e2 0x1a742a683a50732))) (q (q (w 0x1aa422e83cb0cd2 0x1a6c07b869704ee 0x1ac34886a502e2 0x1e0c22283ea80d7) (w 0x37c352806b0202 0x1994090869c80d7 0x3dc34b806b0c36 0x37c0b8869b08ca)) (q (w 0x1a92035c6a50216 0x21c34b41018832 0x17e42cb85b9083e 0x404351873308a2) (w 0x37c1e181710d36 0x1aa4352806b0d4e 0x12a434e80df07ca 0x11ac0be824880d7)))) (q (q (q (w 0xe9c33040878346 0x1a640f686a481bf 0x4cc145410180d6 0x13da085c36710c2) (w 0x120c1a983fd0c76 0x536121861a8267 0x37c33d84570bc9 0x1ac34c801b092e)) (q (w 0x10c4c6406b898a 0x1e6406c85690656 0x1a5c035869b0ace 0x1e3400d406b8c7a) (w 0x26241c4869a82e3 0x139428285470202 0x1064351806b0d52 0xab4085406b86fa))) (q (q (w 0x1ae035814c8203 0x10641ef86650d35 0x1ae352869700d6 0xc2085c0cf0405) (w 0xc5a018c0f700d6 0x1ae22884750922 0x11f423a859b0fc9 0x3de2f787bf066e)) (q (w 0xf7427081bf01e5 0xec422340f386ca 0x2fe05f87a4829b 0x13020bec3d50be9) (w 0x26cc038840f0946 0x1c6042807f061a 0x128428f84f9097d 0x1f0c3bc809680ff))))))) (q (q (q (q (q (q (w 0x20c4258409788a2 0x65e24c85568317 0x4e401f865f0d0d 0x72c23d81b5036e) (w 0x1d941aa403f838e 0x13941b383dd03ba 0x77417688c6833f 0xca0cfc367033e)) (q (w 0x5e1508299002e 0x1c8a019c39b0421 0x1d220d1c7170032 0x2a20dac71f0356) (w 0x153c29087fb0f7a 0x6cc18c820f092e 0xa6a054c099014e 0x23cc09182fb00fa))) (q (q (w 0xf3c1a485250afa 0x250c4cb879f086e 0x15bc2ca85f70492 0x264054855f0aa2) (w 0x212c18c820f014e 0x1f61398089092e 0xcd446a817b0389 0x1efc2af85f10b82)) (q (w 0x152c3d9854d0a52 0x23f40a583930746 0x125c139807d09fa 0x14ba03ec319041e) (w 0x3c41ec4089812e 0x29e20e8030812f 0x2a600282b90c51 0x5b40b98223070d)))) (q (q (q (w 0x137429d89af118a 0x3de05280f681e3 0x5b606980db0de5 0x14da0b9c4210061) (w 0x125c1d7417b82a2 0xdb406984e2836f 0x153c0c588fc81a7 0x11cc2d0418b8f66)) (q (w 0xfbc1f485da837f 0x72e423862a838b 0xc4431141d5806e 0x3140f089b483af) (w 0xf9c1f6861883bb 0x5420c86f283c3 0x2e605c8340802b 0x16620f6c30f0601))) (q (q (w 0xfbc073421189ca 0x7161ef81c481cf 0x6a111c37b0499 0xdcc2c442399096) (w 0x90e14084bc8477 0x6a126c4e105ad 0x221c3d5425384e6 0x52e107814a84ab)) (q (w 0x3da092c1390249 0x7bc01840f78436 0x7be21180308273 0xc20d7c1af0061) (w 0x794018406780ce 0xc609f803083cb 0x4ba09fc15d02b1 0x5740d8412f82ba))))) (q (q (q (q (w 0x6c60ae842682b3 0x7ca0f8c15d03e1 0xf6c0be415d82ba 0x7ce1b383f282fb) (w 0x4ba132c3df0e15 0xdcc4da427380e6 0x7c088428386e2 0xc84426816902a6)) (q (w 0x16c13b85970a66 0x1582088c571089a 0x520b4c3c304e2 0xe7a068c0d501a2) (w 0x15741cf40d58a2a 0x89c06a8832850f 0x24cc17684d281ab 0x48a145c3f101b2))) (q (q (w 0x14fc29180cf009e 0x23f4116822902d6 0x150c35d81670126 0x1c94373855d0a5e) (w 0x13e0d3820f0366 0x1b3a067c2290249 0x5ae395812583ce 0x8b6457848f0a8d)) (q (w 0x172146c015064e 0x12ac146822d00f2 0x554067839080bb 0x142c29a81d30372) (w 0x5440d985430a92 0x1764137805c80f3 0xd2c2f885df04d6 0x2440508095026a)))) (q (q (q (w 0x1e447e87e90126 0x1064394890b0e32 0x6cc326820d0e4a 0x194202ec72b02d6) (w 0x83439480f1044e 0x17c412c86fa819f 0x5ae2a1854d0f86 0x1bec227847b102d)) (q (w 0x54428587c3056a 0x51e13781468373 0x14420e9c8e501c9 0x8b63e1877900d6) (w 0x9661ac80430229 0x1de447688ad0b39 0x74e19181d2851b 0x2260d3808902cd))) (q (q (w 0x193203ec07d0035 0x198c02e872d019e 0x1760b983770832 0x5543fe82d90569) (w 0x1e4285875f0f86 0x1ca2067c1b30a86 0x25c420c850b050e 0x33c2de80930cd6)) (q (w 0x10dc06485c50a02 0x6cc0fb8385040a 0x54413b87250dce 0x1c3433183190036) (w 0x5cc20f86ff00ba 0x1ca202ec125098a 0x33e0a8804d0832 0x17820c4c4510311)))))) (q (q (q (q (q (w 0x33c09241f785f2 0x1743978663019f 0xa9202ec72b02e6 0x93c21c84330392) (w 0x1360a8804c8393 0x1142d589110029 0x4c00a40458656 0x19f2004c009001e)) (q (w 0xca4022401387b6 0x440a682ef0cee 0x3cc133836507ba 0x18bc48b4011800e) (w 0xd741c4404587ba 0x50c136889e81e7 0x1d413941438892 0x2ec1f18008840b))) (q (q (w 0x9b61f0800884cf 0x9ce1f882410331 0x1a0a143c05d0e31 0x135c26c8483126e) (w 0x7fe27081fe851f 0x2214ac4590011 0xb04004429b8886 0x89c2c281d08543)) (q (w 0x46270801083a3 0x22152c2870c55 0x9ec0c142ad8616 0x9f4102883e8307) (w 0x3a413980fd022a 0x120c13881b881fb 0x3f20dcc35506b2 0x64c09740fd8482)))) (q (q (q (w 0x64e02384db03be 0x81615780bd0371 0x64a097c191025d 0x89c0cc41918916) (w 0x45c30141938d76 0x9e0a880268333 0x374266819106b1 0x106020812e8323)) (q (w 0x35c08a805504fa 0x4be02988f280ab 0x139c11e84670529 0x81c436423d87ba) (w 0x57e107815e840f 0x52139c3b30011 0x2d449140b38166 0x133a13ec32306c6))) (q (q (w 0xa7a014c4c90052 0xa6a097c299025e 0x6343c1865b07ce 0x112c0fc418d800e) (w 0x1e3c26e81e100fe 0x1fe00387830cb6 0x1fa0fcc17313b1 0x19c42d7407f831a)) (q (w 0xa561c78007031b 0x19220e4c1530391 0xa564ec8295023a 0x158400b82750c2d) (w 0xfdc3e187790ae2 0xbf434485c90b9a 0x27c095832f0132 0x194c03f89850fba))))) (q (q (q (q (w 0xcb41c780330c9e 0x1de40144017873a 0x17542e483f70a9a 0x19643ee84510d12) (w 0x5c019865300fe 0xe3c14a832d073a 0x276200bc9d903f2 0x40200bc0170832)) (q (w 0xab4014c4ef01c6 0xca409989328067 0x8441ee83fd03da 0x274146409989ca) (w 0x93a04ec22f0a16 0x11440ca885b05ee 0x3f61f880fc81c7 0xf7c1b3848f0801))) (q (q (w 0xc1c18680088267 0x2661b38098832b 0x4ca0f6c2650801 0x10fc0194133871e) (w 0x13941ee809907fa 0x4cc0ea403386ce 0x1c0c6870c8133 0x194c02686408267)) (q (w 0xc2c1ef83fc831b 0x7cc27780290012 0x1c420f9c36d0053 0x1b2a0fcc00705ca) (w 0x7e402681e71212 0x1c5a0f9c13303e6 0x4cc01981f305ca 0x492099c139000e)))) (q (q (q (w 0x33c39741f3809a 0xe9c2cf807f02e6 0xa203fc38f0c9a 0xa603f836d071e) (w 0x33e0c0822f0375 0x6ee1b684eb09fd 0x167c1d381e70319 0xa403f838f0376)) (q (w 0xe9c0dd859e8053 0x1fc01980290cb2 0x2640998173071e 0x26d4014c017071e) (w 0x1424009800880ff 0x1292009c4ed08b2 0x4a04cc0bd01ba 0x184a009c36907be))) (q (q (w 0x9244a3819b00e2 0x10c228855d0b92 0x1b5c1ac822f013a 0x85c38280db0076) (w 0x1c4c140823b0416 0xf7c3a08369041a 0x26ca01dc6550026 0x46c1ff86130566)) (q (w 0xe3c1ef803b0132 0x1cac03f83690caa 0x1caa038c0170052 0x36e014801707be) (w 0x46c1ff83130c25 0x1fc1b4838f01b6 0xa432a80170e56 0x36c27884fe81b7)))))))) (q (q (q (q (q (q (q (w 0xda41c784c500e2 0x5c014872b00fe 0x36e00385c680e3 0x1c4c1d585e702d9) (w 0x1d2406d8747074e 0x195403f836900e2 0xe3c00b80290e56 0xa60a88232802f)) (q (w 0x1042038c2190b05 0xd5a03fc3d507b6 0xc6c2bd40db82da 0x1e9c47e4133863a) (w 0x122c02081de8337 0x22020c0430c0a 0x6ee1b2877d0566 0x9320bac00702e9))) (q (q (w 0x1c0d641df800e 0x236003808c835b 0xb20fcc0071315 0x1c274402d800e) (w 0x246c22a8480800f 0x452105c32306ae 0x10e401340418082 0x81c25884b5032e)) (q (w 0x15342db85f1043a 0x1bc436b84fb04fe 0x120c0c840278436 0xdac1f882410eee) (w 0x1c4c1db803a8323 0x2743a385430302 0xda43a08655003a 0x6fa04ec9b513da)))) (q (q (q (w 0x81c0cb827104ba 0x15a407b821d01be 0x1f0c2f881ff0e8e 0x1c4c0c085430a9a) (w 0xda437880171216 0x1d04382820d136a 0x19544f6809d0e92 0x1b5c0f289b4813b)) (q (w 0x27436b40df813a 0xacc4ac8040813b 0x10c1b4875901ba 0x26d4020c3df12b6) (w 0x27604e89ed01be 0xf7c369849f0c25 0x2643a3877d0236 0x1c4c3a089b5003a))) (q (q (w 0x442d840998502 0x6cc4da80990e92 0x19544f6809d0502 0xf7c36983fe8133) (w 0xb0206fc9b506d2 0x17943bc88550786 0x1d1c27881b7092e 0xda43a084c501be)) (q (w 0x6440f740df936a 0xa0438980df0e92 0x3740dd83090efa 0x27404c86d7136a) (w 0x29c04cc65513da 0x104c13a8220813b 0x97c12e84790b4a 0x152c3df83390ff2))))) (q (q (q (q (w 0x121427d85510b6e 0x206ec0a50366 0x60d980950142 0x8f41db803b0e91) (w 0xcb44da83690132 0x153400085bc8077 0x1f442f881570ab2 0x6cc106822f0ff6)) (q (w 0x4c43f86d28003 0x4e1b4809909da 0x1d2427380f30089 0xc8c01d87470002) (w 0x3b43788017068e 0x1cac1b480990caa 0x812000c9b513b2 0x150c3a4850b07ba))) (q (q (w 0x43898181019e 0x27643958369013a 0x1d1a000c655136a 0x4c4f6403b8496) (w 0x17744f64013936a 0x1c4c009803a808b 0x195400086d7008a 0x420d80988003)) (q (w 0xce2009c1730003 0x4cc455403b90be 0x14743cb85730666 0xee02d803b0a36) (w 0x9ec4518575025d 0x22c10184790636 0x54405f40458666 0x105202dc54d0ab2)))) (q (q (q (w 0x80c1498153116e 0x2045c2f70672 0xb4424d40998926 0x62c0778802813b) (w 0x6cc24b822f0336 0x126c3d840bf841e 0x16dc2f8815511d6 0x141c2a684730aa2)) (q (w 0x83c0d985bd0336 0x33e19180bf1012 0x1b2a06fc58b0e2d 0x8dc05c40ef8b16) (w 0x6a427181d30006 0x1cbc02686cf01d2 0x232001c3230e52 0x23610b83b700fe))) (q (q (w 0xe1918003112a 0x1b9c0d980290c39 0x2c0e240298e4a 0x3940d481d3008e) (w 0x83c39380e9044e 0x1cbc01486cf034e 0x2e001859f0e52 0xf6c03f83b50011)) (q (w 0x33c05f87448053 0xc8c00b81cf06f2 0x190404d8062808f 0x1fe1bc86d50db6) (w 0x4dc409854d007d 0x12c43e585b70be2 0x1fa01fc4970a0e 0x9c4023847f0bba)))))) (q (q (q (q (q (w 0x2c080802908de 0x26400b80030b3e 0xe0098001006e 0x1242ac82af0c3d) (w 0x24425886790be2 0x167c10d8063092e 0xedc05e82710c2a 0xa401681a908de)) (q (w 0x18ac318862d0256 0xc31586370202 0x4c01b8099002e 0x16fc11a40038002) (w 0x2e02d81510b22 0x8c412381530bd1 0x1534146884d12e6 0x69c2c885870a72))) (q (q (w 0x105c11685c8805b 0x22c23e847508f2 0x69c074802d0666 0x1ca4228800b0d9e) (w 0x1a0437387250e5e 0x73c0f8400b8e1a 0xd1c0bf81ec805b 0x1e5c022404789d6)) (q (w 0x5342e5856b05a2 0x10c420084170076 0x13ac08b804707be 0xb6016845108fe) (w 0xb404f809b008d 0xb61548001002e 0xb401dc1170ca5 0xdc00980030016)))) (q (q (q (w 0x3ba005c0170132 0x1da401f402d803a 0xb40e7847f041e 0x162c388402d81be) (w 0x5c005859f005a 0xc0008013006e 0xd6427b84048017 0xf7c20083b901d2)) (q (w 0x187c315810109d6 0x4c04c8037009a 0xfa016c6310002 0xb42cf820f12ea) (w 0x18b431886370c4e 0xdc00b80030016 0x1892001c0010026 0x7c2001c003096e))) (q (q (w 0xf74272828f033e 0x264009800303aa 0x5ac47e40038002 0x9c445289230122) (w 0x6a41058357001e 0x3642b388e701ca 0xc8c1b6804d1056 0x3940b481a88017)) (q (w 0x172406c87c30ef2 0x79c1b686db0d12 0x1340f5400b8016 0x117c08583c6801f) (w 0x1ac0c183f905ea 0x1f0c3bc85710b5a 0x17242e685d30f2e 0x196417e86890b96))))) (q (q (q (q (w 0x3c23f87d5023a 0x3b4095836d0016 0x2c0f9872e8017 0x3641ef82588017) (w 0x21f431c84f6801f 0x57c339402d8ad2 0xb2022c22f041e 0xc023c36d09d6)) (q (w 0x962024c0010202 0x1ec06c83df01aa 0xc009836d0092 0x40402340498002) (w 0x48c29387a0808f 0x173c44989470876 0x1c9c12587fb0bda 0x1f54023807b041e))) (q (q (w 0xfd40768451030e 0x1241a8847f034e 0x400180130016 0x11403d400b802e) (w 0x1d140098017008e 0x1b52022c0010006 0x2c12880450082 0xa2a005c0130006)) (q (w 0x1061b684a109ba 0x70c02982030e29 0x64c1c88167041e 0x14bc2c3842b08a6) (w 0x120c0dc85410aba 0x14f43bb83f104e2 0x1160a881a701b2 0x3641f881b9009d)))) (q (q (q (w 0x114386872d0496 0x104485815101da 0x3f4320404586da 0x1140928045023a) (w 0x13941ee8242808b 0x12c424a82e2808f 0x83c1cf855f0a9e 0x89c0ff807b008e)) (q (w 0x1141ee84e5051e 0x374329404586da 0x1cc40a8890b0e22 0x1ca40208743041e) (w 0x10602281e70daa 0x130c02084e50059 0xc1b680170016 0x7d2005c0130002))) (q (q (w 0x5e3818709009a 0x64c26e820f0e0d 0x6e4241855d0516 0xdb446080d90eee) (w 0x79c36484c50e06 0xc009800b002e 0x175c17540038002 0x107c000400b836e)) (q (w 0x600084190006 0x15fa001c29707fd 0x1edc32a40138506 0x98c2fe40178632) (w 0x34257404189be 0x164a006c4970ff6 0x11617e83f9079a 0x1cc023c0ad0165))))))) (q (q (q (q (q (q (w 0x13e03082008093 0x17d403a80ff02e9 0x14e08381150226 0x35c07d80490109) (w 0xb0c4d9831480b7 0x1861db840705c2 0x184c0a4819510f5 0x1d1c0a5811b0212)) (q (w 0x19543a080bb00c2 0x27643958373045e 0xaec2c74061936a 0xffc17988f908d2) (w 0xf3c1e8856d0b92 0x6d422884570786 0x18427884ab076e 0x1c1403e871306e6))) (q (q (w 0x1d0407687350de2 0x1cac4da80010e3e 0x1863a4822f13b2 0x2764395802b1369) (w 0x1c4c005801a80d7 0x1c7c3a4806100d6 0x2e32a86d70002 0x1f24030c9b30101)) (q (w 0x5c438983730176 0x276439580010e3e 0x1024246406b936a 0xc941c6833d011e) (w 0x46c3098195094e 0x1cac1b983e507fe 0x102a039c9b513b2 0xbc1a08161090e)))) (q (q (q (w 0x3ec4d8826f0062 0xc403380808063 0x1cc1098105008e 0x1c7c0b8871306e6) (w 0x195403584e1136a 0x2764395800b0002 0x274258400b83de 0x19bc02481c08063)) (q (w 0x1261b981af00ce 0x243c2bb80bb139d 0xffa035c37309ce 0x12408680770426) (w 0xc4c0d780670cde 0xdcc005811b0c26 0x19544da89d90e56 0x1c4c00b801a8017))) (q (q (w 0x6cc000871f0016 0x2e4da81e50dae 0x2a00bc27702f5 0xc7c479404982ba) (w 0xc6408781fb0662 0x6c4005406784ee 0x101c1eb819480e7 0x65c2ad40758802)) (q (w 0x16342fd89a906b6 0x1ee10785630bda 0x1c7c1b981710e25 0x276439589b50002) (w 0x1fe02f861280fb 0x2b4027847100b5 0x1cc18989b70092 0x4c4ec872b136a))))) (q (q (q (q (w 0x1fc189807d0006 0x19544ec872b00e6 0xbc4227889c8007 0x17940ad82270ef2) (w 0x4141f1813b00ee 0xc1c782130ff6 0xd3c3a3821b01ae 0x438f81710e26)) (q (w 0x1fc18986550e92 0x2764395804900e6 0x10427a4003936a 0x15dc26881268083) (w 0xfea02dc4e706e6 0x11ec2db80bd07ca 0xe9c286848510e6 0x184c02d8713014a))) (q (q (w 0x26d438f827700be 0x83438289d90e56 0xc02087470caa 0xe000804900e6) (w 0xc000802b09e9 0x1064da89d90e56 0x96c151827100c5 0xe9c2f787bf066e)) (q (w 0xac3898319014a 0x195402087470436 0xdec00587350de2 0xc44000871f0e92) (w 0x1fc03489d90e56 0x106c3a08003136a 0x15401340418006 0x9fc2af839f044e)))) (q (q (q (w 0x127c1c7802b0e26 0x19543a0800b07ca 0x1cac03f80350e8e 0x276400182910082) (w 0xc11189b501da 0x1044ec872b136a 0x191a005c1730007 0x9e32986590796)) (q (w 0x48431883cb0c49 0x18da015c0010152 0x2a401580270232 0x45c152402b8002) (w 0xac01ac64d0002 0x10642382a48057 0x4002811d004d 0x4015800500ba))) (q (q (w 0xae08c8646804f 0x278422782d508a9 0x69c0a881f90a82 0x190413b813901e2) (w 0x79c08e85a30ca6 0x2a401384dd006e 0x1040a780030002 0x20c0b940278002)) (q (w 0x1ef412e868a8083 0x5bc27e83c50792 0xe6c32480450632 0x6cc17e864f0c86) (w 0x2f431f88fc808b 0x69c1c28079002e 0x6cc02283770272 0x185410782fd0c9e)))))) (q (q (q (q (q (w 0x79c32040458cae 0x194c0908615008a 0xc000811d0c96 0x9e01a814f004e) (w 0x9c01ac41f0005 0x101c1da8266804f 0x1260ca87c8808b 0x18a202ac4e50422)) (q (w 0xb0c133405b800a 0xc5202fc401080e 0x101c17082c3032a 0x17a01cc3b70072) (w 0x17e2758371076e 0xdf40d184a10779 0x17c28c82cf009a 0xc2cf84eb02e6))) (q (q (w 0x1b2a026c00107ea 0x18e00e84970472 0x1a1428281db0629 0x139410883e50f92) (w 0x5c4313871706fa 0x1141e9406380c6 0x1161b880bb032a 0x187c08d860b091e)) (q (w 0x4242584069803a 0x16fc2f886fb08e6 0x71c04a80a10696 0x8340d980790126) (w 0x25bc028803080e7 0x10041798315071e 0xf943e480450a0a 0x157c2a784e506e2)))) (q (q (q (w 0xf4a018c5630b9e 0x1d40ca83b504da 0x182a028c4e506e2 0x1b6c10880510236) (w 0x9dc03480730c3e 0x5cc03181a7085a 0x9c001804d0956 0x136000811700b6)) (q (w 0x167c00d805f0df9 0x1832028c00307ea 0x8443e481d70236 0x14400e870909ca) (w 0xc02686c90f0e 0x45c02d802707ea 0xb841a1401d8002 0xe841b883b70702))) (q (q (w 0x167c00d84eb03ce 0xc000805b07ea 0xea431080e2809b 0xfe01f8071072e) (w 0x224c20b82d30391 0x173c2b08891085e 0x17942f687c30ef2 0xfc04a81090ff6)) (q (w 0x15140c4822b0462 0x9dc0d3820d08a2 0x46c0248600807f 0x18dc27282110093) (w 0xc216803f06e2 0x4ac000805b034e 0x16c0b883a103ce 0x13400580030002))))) (q (q (q (q (w 0xfc0f38624807f 0x45c0138003003a 0x13ac01c8710803b 0xdf41fa859f0036) (w 0x46c30840398006 0x6cc2d4848f008a 0x18c401c84ab0006 0x408b805b003a)) (q (w 0x7431885b5004e 0x7601a8003022e 0x180c1c08195080d 0xdc40bf84eb023e) (w 0x19641618644806b 0x11c0c684070802 0xe941b884eb03ce 0xe401a86148073))) (q (q (w 0x6c2d1817f02e6 0x432583f50b3e 0xd600e80270006 0xf941be86850541) (w 0x192413b82570c2a 0xc141cf403989ca 0x4c01887c90012 0x1394108809103e2)) (q (w 0x107c03c86590b7a 0x43258641031a 0x2c107864f0c86 0xdc400e8653006a) (w 0x32009c003004e 0x1962006c0c1085e 0x47c0cc800d00aa 0xfd408885eb0bf2)))) (q (q (q (w 0x194c0d3864f0c86 0x1852006c371065a 0x1f74107800d03ce 0x9c000864b0026) (w 0xc00e800b006a 0x19641088038801b 0x1ea009c641031a 0x3041e7824f019a)) (q (w 0x6ac2a282310456 0xe2a018c1a7041e 0x47c1c78603032a 0x8440f386150b16) (w 0x4c018865909ca 0x83c255864f0c86 0x343ee86490ca6 0x7432580350016))) (q (q (w 0x60018001004e 0x600084190005 0x2ec13385d10011 0x9ca001c3710aee) (w 0x1424016400b8776 0x236c15b8894801b 0x7601082448027 0x36c010c0010cc5)) (q (w 0xc8c16d81470016 0x2e00080c306c6 0x179c00381050025 0x4e00081e8800f) (w 0x9e00086630e09 0xb6000866313b1 0xa1c1b983b7000d 0x2c00080b5005a))))))))) (q (q (q (q (q (q (w 0x18d2003c0010186 0x1d1c2cf8007104e 0xc605b86788017 0x2bc379826b0259) (w 0x4a410b835d0af2 0x23409440358e56 0x18cc01b862b0073 0xd4090800b000e)) (q (w 0xd6000800b0646 0x1c01a803903a9 0x1c4da40358016 0xfe00081dc8073) (w 0x1c022c0370549 0x2c01c805f006a 0xae20f802a800f 0xae015805f0965))) (q (q (w 0x1b3a023c121000d 0x17c02380c50082 0x2a400580070056 0x1e0008039006a) (w 0x8a005c0130c65 0x74309402b88a2 0x13dc02187410236 0x78c1ac802b0caa)) (q (w 0x51c395817d02da 0x13140e7836304fa 0x4003803d092e 0x164ec800b000a) (w 0x56c30480770101 0x113c32a8297020a 0x241a384970046 0xf4003800103c6)))) (q (q (q (w 0x1741b980b50afe 0x1012004c00113b2 0x13c432a829700c2 0x1c26284ab0012) (w 0xdcc05a857f03c6 0x1400089d900ba 0xd52002c6330016 0x9f40a3850f02da)) (q (w 0x402d852b0646 0x1640d280168013 0x8e28582cc803b 0xd61a389d9050d) (w 0xd4035803d0361 0x1400987490012 0x401840058c66 0x164dd80048013))) (q (q (w 0x400281dd0dad 0x4e13886fa800b 0xc600086630c6d 0x9f400a81e1125d) (w 0x1201ac00101a6 0xac31840398832 0xe401ec6630c3e 0x140b98007092e)) (q (w 0xdc31540418002 0x107c0048031006a 0xd600280410832 0xa449780e10029) (w 0x107c01a80298202 0xcb433f805b0012 0x4844234035800a 0xd84004841f0052))))) (q (q (q (q (w 0x5cc0024009800a 0x10620f80048053 0x2601a80090571 0xa01ac79b029d) (w 0xd1c01a82a509de 0xd604184b68007 0x106c01480090006 0xf40024003800a)) (q (w 0xc00384970052 0x104381403d8002 0x7642ac85ff106e 0x1c063808302a2) (w 0x24001803d045e 0x9dc1ca40038052 0x14010821e800f 0x43318004807b))) (q (q (w 0x8440248614808f 0xa94023863709ca 0x241a38005007a 0x112001c0030072) (w 0xd1c001837706e2 0xd2001c0050012 0xa400480030082 0x400287d30007)) (q (w 0xa608b86408013 0xa72001c0030012 0x14bc02b8165003e 0x31400140098ada) (w 0xaa001c001000a 0x5440124005892e 0x7e3a084510056 0x24ca012c02d006d)))) (q (q (q (w 0xb61f880e7126e 0xd600182ab0e21 0x2aa01bc0010399 0x405840398002) (w 0x10600081bc807b 0x502022c0010279 0x40a240478002 0x13600087d28093)) (q (w 0x5e2028c00104a9 0x409840558002 0x17600081de80af 0x32000c00101d5) (w 0x106c39584ed06d2 0xd400d80a90832 0x18ca000c001004a 0x6000800d8832))) (q (q (w 0x6e31880210e81 0x4c2b440018002 0x1fec23d85e50f86 0x19541d382150fa2) (w 0x1fa009c02102a2 0x84009874904c2 0x9e406480668027 0x195412983a7000e)) (q (w 0x106c20c87350e0a 0x16c18c8151045e 0x1064111874880bf 0xbcc00e861280c3) (w 0x139c1f287c9024e 0x7620c87050e92 0xb2c03681f900a5 0x12c00a8049005e)))))) (q (q (q (q (q (w 0x40c02781ad0512 0x544011404b87ca 0x67421e82088047 0x44a027c5c30342) (w 0xdc0bb822503f2 0x13c0b18135008a 0x164309804b0082 0x8c2f2852f00aa)) (q (w 0x96c12e85010a5a 0x12ec19880510146 0xc640a884ab021e 0x2f41d382770e6a) (w 0x1c1f280c90196 0x4d40fe80368047 0x5dc0b1817500ae 0x1442808971033a))) (q (q (w 0x44c29785870012 0x8c113822903a2 0x3241f28461027e 0x139c00380bd0196) (w 0x1cd43a4865504ee 0x18400e837d06fe 0xc640a8802500be 0x27bc009837900b6)) (q (w 0x3401a8001014e 0x10644da40018036 0x26ea004c00101da 0x2401d400d82e6) (w 0x106436b40018002 0x7da000c0010daa 0x11ac24e80870a2e 0xac2ae85c9082e)))) (q (q (q (w 0x8bc07a8451031e 0x5cc0054009834e 0x107c00f400b801a 0x4e0138624801b) (w 0x11941bc8009001a 0x258a004c00b0002 0x11440158089012e 0x2c000822f02a2)) (q (w 0x2c00080050012 0x3640218958800b 0xa44261853d001e 0x2611f836907ba) (w 0x58420684870eed 0xf40248269005e 0x44142834d002a 0x11943a48705047e))) (q (q (w 0x361b48001000a 0x1d2401280090e55 0x94395800d000a 0x202004c6330e3e) (w 0x26f424f400d92da 0x5408d86130622 0x344006803901f2 0x22d41818462801b)) (q (w 0x21040fc806f02b2 0x10342448037030a 0x9a40178161058a 0x3401e804900ca) (w 0x119400c865507ca 0x1c4c3a487870e0a 0x1439586330012 0x2c0008003004a))))) (q (q (q (w 0x16417f80168013 0x11941d68008801b 0x264dd80010016 0x3e01281cb0042) (w 0x4600480050061 0xb8c1e081430029 0x17401680e103f2 0xf7420f828f002b)) (q (w 0x4427282110066 0xd9c00084650006 0xaa200bc009001e 0x52002c017000a) (w 0x84427283670006 0xf74019800108ca 0x24007841f095a 0x227c4994005800a))) (q (q (w 0xf041538449058e 0x6542c08403008e 0xf940d3800d0c02 0xb3c0098007017a) (w 0x13941088021083e 0xc152805b0022 0x2c0008465004a 0xae2000c0050012)) (q (w 0x420f84b70106 0x6004800b000a 0xa4000804d0dad 0x3f0002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h32 h44 h51 h58 h59 h64 h78 h79 h92 h114 h115 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2603530 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1490 85),(R Z2484 u80 80),Z3895⟩,⟨(R Z401 u80 80),Z1796,(R u121 Z2939 121),Z4010⟩,⟨(R (R Z669 u69 69) u78 78),Z2042,Z3325,Z4108⟩,⟨(R u85 Z1107 85),(R u37 Z2278 37),Z3668,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z62 65),Z1544,(R u116 (R u114 Z2688 114) 116),Z3926⟩,⟨Z476,(R (R Z1844 u44 44) u52 52),(R u121 Z3132 121),Z4029⟩,⟨(R u32 (R u16 Z796 16) 32),(R u57 Z2080 57),Z3447,Z4131⟩,⟨(R u32 Z1193 32),Z2345,Z3737,(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z126 65),(R u79 Z1598 79),(R u114 Z2790 114),(R Z3945 u78 78)⟩,⟨Z516,(R u101 Z1933 101),(R Z3209 u122 122),Z4048⟩,⟨(R u114 Z927 114),(R Z2167 u122 122),Z3524,(R Z4162 u60 60)⟩,⟨Z1288,(R Z2380 u78 78),Z3810,Z1288⟩⟩,⟨⟨Z178,(R Z1735 u50 50),Z2841,Z3984⟩,⟨(R u79 Z551 79),(R u101 Z1986 101),Z3293,Z4082⟩,⟨(R Z1010 u28 28),Z2252,Z3616,(R Z1010 u28 28)⟩,⟨(R u92 Z1423 92),Z2416,Z3866,(R u92 Z1423 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1510,(R u116 (R u114 Z2570 114) 116),Z3901⟩,⟨(R u1 Z411 1),(R Z1812 u115 115),(R u121 Z2943 121),Z4014⟩,⟨(R u16 Z684 16),Z2048,Z3333,Z4113⟩,⟨(R u85 Z1112 85),(R u101 Z2311 101),Z3708,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u32 Z1554 32),(R u37 (R u21 Z2710 21) 37),Z3930⟩,⟨Z481,(R u101 Z1890 101),(R u121 Z3144 121),Z4033⟩,⟨(R u21 (R u1 Z847 1) 21),(R u121 Z2102 121),Z3488,Z4137⟩,⟨(R u32 Z1202 32),Z2349,Z3752,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u114 Z2798 114),(R Z3950 u78 78)⟩,⟨Z528,(R u101 Z1939 101),(R (R Z3232 u59 59) u64 64),Z4053⟩,⟨Z936,Z2188,Z3568,(R Z4166 u60 60)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2387,Z3826,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z185,(R u114 Z1754 114),(R (R Z2880 u52 52) u64 64),Z3992⟩,⟨(R u79 Z557 79),(R u101 Z1996 101),Z3301,Z4086⟩,⟨(R (R Z1015 u28 28) u52 52),Z2256,Z3632,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u92 Z1434 92),(R u79 Z2421 79),Z3875,(R u92 Z1434 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1514 32),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3914⟩,⟨Z459,Z1818,(R u92 Z3097 92),Z4018⟩,⟨(R (R u79 Z772 79) u80 80),Z2055,Z3341,Z4120⟩,⟨(R u85 Z1167 85),Z2330,Z3715,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1562 32),(R u101 (R u85 Z2736 85) 101),Z3936⟩,⟨Z499,(R u101 (R Z1904 u69 69) 101),(R (R Z3181 u58 58) u64 64),Z4038⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z2138 u44 44) u58 58),Z3509,Z4154⟩,⟨(R Z1230 u96 96),Z2358,Z3762,(R Z1230 u96 96)⟩⟩,⟨⟨Z149,(R u37 (R u1 Z1678 1) 37),(R u51 Z2811 51),(R Z3956 u78 78)⟩,⟨(R u79 Z539 79),Z1958,(R Z3237 u59 59),Z4059⟩,⟨(R u51 Z945 51),(R (R Z2195 u44 44) u59 59),Z3574,(R u51 Z945 51)⟩,⟨Z1358,Z2399,Z3830,Z1358⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1765,(R u116 Z2903 116),Z3996⟩,⟨(R u16 Z570 16),Z2009,(R Z3312 u96 96),(R Z4097 u60 60)⟩,⟨(R u85 Z1065 85),Z2261,Z3654,(R u85 Z1065 85)⟩,⟨(R (R u92 Z1441 92) u96 96),(R u79 Z2427 79),Z3879,(R (R u92 Z1441 92) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1518,(R u116 (R u114 Z2684 114) 116),Z3921⟩,⟨Z469,(R (R Z1839 u44 44) u52 52),(R u57 Z3111 57),Z4023⟩,⟨(R u16 Z790 16),(R u57 Z2067 57),Z3432,Z4124⟩,⟨(R u85 Z1171 85),Z2340,Z3721,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1592,Z2767,(R Z3941 u78 78)⟩,⟨(R Z506 u78 78),(R u37 Z1910 37),Z3204,Z4044⟩,⟨Z897,(R (R Z2143 u44 44) u58 58),Z3515,Z4158⟩,⟨(R u57 Z1251 57),Z2369,Z3787,(R u57 Z1251 57)⟩⟩,⟨⟨Z160,(R u101 (R u65 Z1704 65) 101),(R u51 Z2823 51),(R Z3960 u78 78)⟩,⟨(R u79 Z545 79),(R u37 Z1972 37),(R Z3262 u123 123),Z4063⟩,⟨(R Z984 u115 115),(R Z2221 u123 123),Z3579,(R Z984 u115 115)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u79 Z2412 79),Z3835,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u79 Z344 79),Z1774,(R u57 Z2926 57),Z4000⟩,⟨(R u92 Z605 92),Z2023,Z3319,Z4101⟩,⟨(R u21 Z1077 21),Z2266,Z3661,(R u21 Z1077 21)⟩,⟨(R u85 Z1475 85),(R (R Z2456 u44 44) u64 64),Z3883,(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1500,(R Z2485 u80 80),(R Z3896 u78 78)⟩,⟨(R Z403 u80 80),Z1798,(R u121 Z2940 121),(R Z4011 u60 60)⟩,⟨Z677,Z2044,Z3327,Z4110⟩,⟨(R u85 Z1108 85),(R u37 Z2287 37),Z3670,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1547 u78 78) u96 96),(R u116 (R u114 Z2689 114) 116),Z3927⟩,⟨Z477,Z1866,(R u121 Z3137 121),Z4030⟩,⟨(R u16 (R Z799 u15 15) 16),(R u121 Z2093 121),Z3470,Z4132⟩,⟨(R u32 Z1197 32),Z2346,Z3742,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z127 65),(R u79 Z1599 79),Z2793,(R Z3947 u78 78)⟩,⟨Z520,(R u101 Z1934 101),(R Z3210 u122 122),Z4049⟩,⟨(R u114 Z928 114),(R Z2168 u122 122),Z3563,Z4163⟩,⟨Z1305,Z2382,Z3816,Z1305⟩⟩,⟨⟨Z181,(R Z1737 u50 50),(R Z2855 u115 115),Z3985⟩,⟨Z554,(R u101 Z1987 101),Z3295,Z4083⟩,⟨(R (R Z1011 u28 28) u52 52),Z2253,Z3617,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u92 Z1424 92),(R u79 Z2417 79),Z3868,(R u92 Z1424 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1511 32),(R u116 (R u114 Z2579 114) 116),Z3902⟩,⟨(R u1 Z421 1),(R Z1814 u115 115),(R u121 Z2944 121),Z4015⟩,⟨(R u16 Z687 16),Z2051,Z3335,Z4114⟩,⟨(R u21 Z1131 21),(R u101 Z2317 101),Z3710,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1557 32),(R u37 (R u21 Z2716 21) 37),Z3931⟩,⟨Z488,(R u101 Z1894 101),Z3158,Z4034⟩,⟨(R u21 (R u1 Z849 1) 21),(R u121 Z2106 121),Z3491,(R Z4138 u60 60)⟩,⟨Z1218,Z2351,Z3756,Z1218⟩⟩,⟨⟨Z139,(R u37 (R u1 Z1666 1) 37),Z2799,(R Z3951 u78 78)⟩,⟨Z532,(R u101 Z1940 101),(R (R Z3233 u59 59) u64 64),Z4054⟩,⟨Z941,(R (R Z2191 u44 44) u59 59),Z3569,Z4167⟩,⟨(R (R Z1314 u28 28) u58 58),Z2388,Z3827,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z190,(R u114 Z1755 114),(R (R Z2881 u52 52) u64 64),Z3993⟩,⟨Z558,(R u101 Z1997 101),Z3302,Z4093⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2258,Z3637,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 Z1435 92),(R u79 Z2424 79),Z3876,(R u92 Z1435 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1515 32),(R (R (R u51 Z2618 51) u52 52) u59 59),(R Z3915 u60 60)⟩,⟨Z463,Z1819,(R u116 (R u92 Z3098 92) 116),Z4020⟩,⟨(R (R u79 Z773 79) u80 80),Z2057,Z3412,(R Z4121 u60 60)⟩,⟨(R u85 Z1168 85),Z2335,Z3716,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1566,(R u101 (R u85 Z2742 85) 101),(R Z3937 u60 60)⟩,⟨Z500,(R u37 Z1906 37),(R Z3183 u58 58),Z4039⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z2140 u44 44) u58 58),Z3510,Z4155⟩,⟨(R u57 Z1239 57),Z2361,Z3763,(R u57 Z1239 57)⟩⟩,⟨⟨Z151,(R u101 (R u65 Z1692 65) 101),(R u51 Z2812 51),(R Z3957 u78 78)⟩,⟨Z542,(R u37 Z1960 37),(R Z3258 u123 123),Z4060⟩,⟨(R u51 Z946 51),(R Z2217 u123 123),Z3575,(R u51 Z946 51)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z2406 u15 15),Z3831,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u79 Z331 79),Z1770,(R u57 Z2923 57),Z3997⟩,⟨(R (R Z589 u28 28) u44 44),Z2011,(R Z3315 u96 96),(R Z4098 u60 60)⟩,⟨(R u85 Z1066 85),Z2262,Z3656,(R u85 Z1066 85)⟩,⟨(R (R u92 Z1442 92) u96 96),(R u79 Z2428 79),Z3880,(R (R u92 Z1442 92) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1519,(R u116 (R u114 Z2685 114) 116),Z3922⟩,⟨Z471,(R Z1840 u44 44),(R u57 Z3112 57),Z4024⟩,⟨(R u32 (R u16 Z791 16) 32),(R u57 Z2070 57),Z3433,Z4128⟩,⟨Z1182,Z2341,Z3722,Z1182⟩⟩,⟨⟨(R u65 Z116 65),(R u79 Z1595 79),Z2768,(R Z3942 u78 78)⟩,⟨(R Z510 u78 78),(R u37 Z1911 37),(R Z3205 u122 122),Z4045⟩,⟨(R Z906 u50 50),Z2150,Z3517,Z4159⟩,⟨(R u121 Z1268 121),Z2372,Z3789,(R u121 Z1268 121)⟩⟩,⟨⟨Z161,Z1712,(R u51 Z2824 51),Z3981⟩,⟨Z547,(R u37 Z1974 37),(R Z3263 u123 123),Z4064⟩,⟨(R Z985 u115 115),(R Z2222 u123 123),Z3589,(R Z985 u115 115)⟩,⟨(R Z1367 u59 59),Z2413,Z3837,(R Z1367 u59 59)⟩⟩,⟨⟨(R Z349 u69 69),(R u51 Z1775 51),(R u57 Z2927 57),Z4007⟩,⟨(R Z613 u80 80),Z2024,Z3321,Z4102⟩,⟨(R u21 Z1080 21),Z2267,Z3663,(R u21 Z1080 21)⟩,⟨(R u85 Z1478 85),Z2463,Z3884,(R u85 Z1478 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1501 32),(R Z2486 u80 80),Z3898⟩,⟨(R Z404 u80 80),Z1800,(R u121 Z2941 121),(R Z4012 u60 60)⟩,⟨Z678,Z2045,Z3328,(R Z4111 u60 60)⟩,⟨(R u85 Z1110 85),Z2299,Z3680,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1550 u78 78) u96 96),(R u116 Z2690 116),Z3928⟩,⟨Z478,(R u37 (R Z1888 u5 5) 37),(R u121 Z3138 121),(R Z4031 u60 60)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2096 121),Z3471,Z4135⟩,⟨(R u32 Z1199 32),Z2347,Z3746,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1601 u96 96),(R u114 Z2796 114),(R Z3948 u78 78)⟩,⟨Z521,(R u101 Z1935 101),Z3211,Z4051⟩,⟨(R u114 Z929 114),(R Z2169 u122 122),Z3564,Z4164⟩,⟨(R (R Z1310 u28 28) u58 58),Z2383,Z3821,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z182,(R u114 Z1752 114),Z2859,Z3986⟩,⟨(R u79 Z555 79),(R u101 Z1988 101),Z3296,Z4084⟩,⟨(R (R Z1013 u28 28) u52 52),Z2254,Z3619,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u92 Z1428 92),(R u79 Z2418 79),Z3873,(R u92 Z1428 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1512 32),(R (R u114 Z2592 114) u122 122),Z3906⟩,⟨(R u65 Z434 65),(R Z1815 u115 115),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4016⟩,⟨(R u79 Z768 79),Z2052,Z3337,Z4115⟩,⟨(R u21 Z1133 21),Z2325,Z3712,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1558 32),(R u37 (R u21 Z2719 21) 37),Z3934⟩,⟨Z489,(R u101 Z1895 101),(R (R Z3179 u58 58) u64 64),Z4036⟩,⟨(R u85 (R u65 Z862 65) 85),Z2117,Z3495,Z4139⟩,⟨Z1224,Z2353,Z3758,Z1224⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1672 1) 37),Z2803,(R Z3952 u78 78)⟩,⟨(R Z533 u15 15),(R u101 Z1941 101),(R (R Z3234 u59 59) u64 64),Z4055⟩,⟨(R u51 Z943 51),(R (R Z2193 u44 44) u59 59),Z3570,(R u51 Z943 51)⟩,⟨(R Z1339 u122 122),Z2390,Z3828,(R Z1339 u122 122)⟩⟩,⟨⟨Z285,(R u114 Z1757 114),(R (R Z2884 u52 52) u64 64),Z3994⟩,⟨Z565,(R u101 Z1998 101),Z3304,Z4095⟩,⟨(R u85 Z1060 85),Z2259,Z3652,(R u85 Z1060 85)⟩,⟨(R u92 Z1436 92),Z2425,Z3877,(R u92 Z1436 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1516 32),(R (R (R u51 Z2619 51) u52 52) u59 59),(R Z3918 u78 78)⟩,⟨Z465,Z1825,Z3105,Z4021⟩,⟨(R (R u79 Z775 79) u80 80),Z2060,Z3424,Z4122⟩,⟨(R u85 Z1169 85),Z2336,Z3718,(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1571,(R u101 (R u85 Z2746 85) 101),Z3938⟩,⟨Z501,(R u37 Z1907 37),(R (R Z3184 u58 58) u64 64),Z4040⟩,⟨Z883,(R (R Z2141 u44 44) u58 58),Z3512,(R Z4156 u60 60)⟩,⟨(R u57 Z1242 57),Z2366,Z3784,(R u57 Z1242 57)⟩⟩,⟨⟨Z156,(R u101 (R u65 Z1698 65) 101),(R u51 Z2813 51),(R (R Z3958 u60 60) u78 78)⟩,⟨(R u79 Z543 79),(R u37 Z1969 37),(R Z3259 u123 123),Z4061⟩,⟨(R u51 Z954 51),(R Z2219 u123 123),Z3577,(R u51 Z954 51)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2409,Z3832,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u79 Z334 79),(R u51 Z1771 51),(R u57 Z2924 57),Z3998⟩,⟨(R u92 Z594 92),Z2016,Z3317,Z4099⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2264,Z3658,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u21 Z1449 21),Z2435,Z3881,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1520,(R u116 (R u114 Z2686 114) 116),Z3923⟩,⟨Z472,(R (R Z1842 u44 44) u52 52),(R u57 Z3117 57),Z4025⟩,⟨(R u32 (R u16 Z793 16) 32),(R u57 Z2074 57),Z3436,Z4129⟩,⟨(R u32 Z1187 32),Z2342,Z3724,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u79 Z1596 79),(R Z2776 u50 50),(R Z3943 u78 78)⟩,⟨Z512,(R u37 Z1913 37),(R Z3206 u122 122),Z4046⟩,⟨(R Z908 u50 50),(R Z2164 u122 122),Z3519,Z4160⟩,⟨(R u121 Z1271 121),(R Z2377 u78 78),Z3791,(R u121 Z1271 121)⟩⟩,⟨⟨Z172,Z1723,Z2830,Z3982⟩,⟨Z548,Z1983,Z3291,Z4079⟩,⟨Z989,Z2250,Z3614,Z989⟩,⟨(R u92 Z1373 92),Z2414,Z3854,(R u92 Z1373 92)⟩⟩,⟨⟨(R u16 Z370 16),(R u51 Z1782 51),(R u57 Z2928 57),Z4008⟩,⟨(R (R Z639 u5 5) u15 15),Z2028,Z3322,Z4103⟩,⟨(R u21 Z1085 21),Z2268,Z3665,(R u21 Z1085 21)⟩,⟨(R u85 Z1481 85),Z2482,Z3885,(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1507,(R Z2487 u80 80),Z3900⟩,⟨(R u1 Z408 1),Z1809,(R u121 Z2942 121),Z4013⟩,⟨(R u16 Z683 16),Z2046,Z3331,Z4112⟩,⟨(R u85 Z1111 85),(R u101 Z2304 101),Z3707,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1553,(R u116 (R Z2698 u115 115) 116),Z3929⟩,⟨Z479,(R u101 Z1889 101),(R u121 Z3143 121),Z4032⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2100 121),Z3473,Z4136⟩,⟨(R u32 Z1200 32),Z2348,Z3747,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 (R u16 Z1609 16) 32),(R u114 Z2797 114),(R Z3949 u78 78)⟩,⟨Z522,(R u101 Z1936 101),Z3231,Z4052⟩,⟨Z930,Z2170,Z3566,(R Z4165 u60 60)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2385,Z3823,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z184,Z1753,Z2863,Z3991⟩,⟨(R u79 Z556 79),(R u101 Z1995 101),Z3298,Z4085⟩,⟨(R (R Z1014 u28 28) u52 52),Z2255,Z3620,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u92 Z1430 92),Z2420,Z3874,(R u92 Z1430 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1513 32),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3908⟩,⟨(R u65 Z449 65),(R Z1817 u115 115),(R u116 (R u92 Z3096 92) 116),Z4017⟩,⟨(R (R u79 Z771 79) u80 80),Z2054,Z3339,Z4119⟩,⟨(R u85 Z1157 85),Z2329,Z3713,(R u85 Z1157 85)⟩⟩,⟨⟨Z87,(R u32 Z1560 32),(R u37 (R u21 Z2720 21) 37),Z3935⟩,⟨Z495,(R u101 Z1898 101),(R (R Z3180 u58 58) u64 64),Z4037⟩,⟨(R u85 (R u65 Z868 65) 85),Z2135,Z3508,Z4140⟩,⟨Z1227,Z2356,Z3759,Z1227⟩⟩,⟨⟨Z147,(R u37 (R u1 Z1677 1) 37),Z2806,(R Z3955 u78 78)⟩,⟨(R Z534 u15 15),Z1957,(R (R Z3236 u59 59) u64 64),Z4056⟩,⟨Z944,(R (R Z2194 u44 44) u59 59),Z3572,Z944⟩,⟨Z1341,Z2394,Z3829,Z1341⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R u114 Z1758 114),(R (R Z2885 u52 52) u64 64),Z3995⟩,⟨(R u16 Z566 16),(R u101 Z2000 101),Z3307,Z4096⟩,⟨(R u85 Z1062 85),Z2260,Z3653,(R u85 Z1062 85)⟩,⟨(R u92 Z1440 92),(R u79 Z2426 79),Z3878,(R u92 Z1440 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1517,(R (R u51 Z2620 51) u59 59),Z3920⟩,⟨Z466,Z1831,(R u57 Z3106 57),Z4022⟩,⟨(R u32 (R u16 Z789 16) 32),Z2064,Z3427,Z4123⟩,⟨(R u85 Z1170 85),Z2339,Z3719,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u79 Z1591 79),Z2753,Z3939⟩,⟨Z505,(R u37 Z1908 37),Z3194,Z4041⟩,⟨Z894,(R Z2142 u58 58),Z3514,(R Z4157 u60 60)⟩,⟨(R u57 Z1245 57),Z2367,Z3786,(R u57 Z1245 57)⟩⟩,⟨⟨Z157,(R u101 (R u65 Z1703 65) 101),Z2814,(R Z3959 u78 78)⟩,⟨(R u79 Z544 79),(R u37 Z1971 37),(R Z3260 u123 123),(R Z4062 u60 60)⟩,⟨(R u51 Z956 51),(R Z2220 u123 123),Z3578,(R u51 Z956 51)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2411,Z3833,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u79 Z335 79),(R u51 Z1773 51),(R u57 Z2925 57),Z3999⟩,⟨(R u92 Z601 92),Z2017,Z3318,Z4100⟩,⟨Z1076,Z2265,Z3660,Z1076⟩,⟨Z1470,(R u16 Z2439 16),Z3882,Z1470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1533,(R u116 (R u114 Z2687 114) 116),Z3924⟩,⟨Z475,(R (R Z1843 u44 44) u52 52),(R u57 Z3118 57),Z4028⟩,⟨(R u32 (R u16 Z794 16) 32),(R u57 Z2076 57),Z3439,(R Z4130 u60 60)⟩,⟨Z1189,Z2343,Z3735,Z1189⟩⟩,⟨⟨(R u65 Z118 65),Z1597,(R Z2778 u50 50),(R Z3944 u78 78)⟩,⟨Z515,(R u101 Z1932 101),(R Z3207 u122 122),(R Z4047 u60 60)⟩,⟨(R u114 Z925 114),(R Z2166 u122 122),Z3521,Z4161⟩,⟨Z1282,(R Z2379 u78 78),Z3792,Z1282⟩⟩,⟨⟨Z176,Z1727,Z2840,Z3983⟩,⟨(R u79 Z550 79),(R u101 Z1985 101),Z3292,Z4080⟩,⟨Z990,Z2251,Z3615,Z990⟩,⟨(R Z1393 u123 123),(R u79 Z2415 79),Z3861,(R Z1393 u123 123)⟩⟩,⟨⟨(R Z400 u80 80),(R u51 Z1785 51),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4009⟩,⟨(R u79 Z660 79),Z2030,Z3323,Z4105⟩,⟨(R u85 Z1105 85),Z2269,Z3666,(R u85 Z1105 85)⟩,⟨(R u85 Z1487 85),(R Z2483 u80 80),Z3886,(R u85 Z1487 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
