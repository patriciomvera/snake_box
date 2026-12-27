import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2613086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553901154406) (lf 57349) (lf 57349)) (lf 483373) (lf 123709085556881) (lf 2039929)) (node (lf 13758472325) (lf 3691421747) (lf 6241869907) (lf 141304224751841)) (node (lf 30238247673863) (lf 4094124083) (lf 14967038159) (lf 3244349)) (node (lf 10805780625) (lf 6912925703) (lf 139104396091565) (lf 139647641436176))) (node (node (lf 13221568645) (lf 12685025453) (lf 981902380739747986) (lf 16980599003)) (node (lf 2951623176328392572936) (lf 32988906012708) (lf 68725718605909) (lf 3326211)) (node (lf 17593863946248) (lf 9224227824150620029082) (lf 141302345474209) (lf 3293511)) (node (lf 12148121765) (lf 1679437) (lf 140203907735783) (lf 126455112319016))) (node (node (lf 11208302727) (lf 4228243471) (lf 990910679573217428) (lf 141304224768189)) (node (lf 14161191059) (lf 34638307680279) (lf 15101305045) (lf 3293467)) (node (lf 14698373275) (lf 1564735) (lf 129757540286628) (lf 3211615)) (node (lf 100617059377319) (lf 15906480269) (lf 62129856946225) (lf 123157516910646))) (node (node (lf 79790579942186610048679940) (lf 62125695688745) (lf 136903762043093) (lf 69826371108926)) (node (lf 99516071190675) (lf 101717107974297) (lf 12913153249393756520526) (lf 3260711)) (node (lf 122056529363086) (lf 1613893) (lf 8121032807) (lf 3260783)) (node (lf 26940786663433) (lf 6510223439) (lf 1153054011731607728) (lf 126458065109076)))) (node (node (node (node (lf 1106053) (lf 139654083887216) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 1728595) (lf 140754200232120)) (node (lf 9731956871) (lf 3691405331) (lf 8255168603) (lf 1157564759124410592)) (node (lf 47832446984199) (lf 4228341787) (lf 1843297) (lf 3211583)) (node (lf 1351717) (lf 565257) (lf 139104127393965) (lf 116558433779736))) (node (node (lf 11074183301) (lf 15906218149) (lf 46734814781461) (lf 16846119099)) (node (lf 7674638247921714299016) (lf 32988905898004) (lf 68725718556749) (lf 3244303)) (node (lf 828750302635262088) (lf 1423171021246464044) (lf 8302034753247350751392) (lf 3244363)) (node (lf 1368103) (lf 6241755205) (lf 140203907735727) (lf 139649252048936))) (node (node (lf 22541129293831) (lf 12819243183) (lf 1761367) (lf 1153060609606910172)) (node (lf 1220629) (lf 34088551858198) (lf 14832804045) (lf 3244321)) (node (lf 12684845197) (lf 1432213954964701238) (lf 61029808365607) (lf 3342687)) (node (lf 127005875314855) (lf 6376005711) (lf 4169459615997977296944) (lf 138550679928886))) (node (node (lf 84122371432581) (lf 62125695639569) (lf 136903762043033) (lf 1153061709118554334)) (node (lf 10268876933) (lf 136901614297241) (lf 140202833862875) (lf 3195179)) (node (lf 122058542629006) (lf 14295867589) (lf 66528037642281) (lf 3252619)) (node (lf 468400752277356552) (lf 7583965261) (lf 1007667) (lf 139652204838996)))) (node (node (node (lf 1089541) (lf 3288703013) (lf 6107619411) (lf 8523849851)) (node (lf 13892722831) (lf 12148170899) (lf 14832853147) (lf 3162371)) (node (lf 10256777044238822162438) (lf 12685107379) (lf 53332555735073) (lf 3326271)) (node (lf 1315075283132653572) (lf 647245) (lf 62129856897103) (lf 131951596797976))) (node (node (lf 1105927) (lf 8707709976289488437388) (lf 46734747664404) (lf 68727731888189)) (node (lf 1204243) (lf 101716973625493) (lf 123709890978005) (lf 3326229)) (node (lf 972878685320454280) (lf 12685107381) (lf 9445746396616225063072) (lf 3178833)) (node (lf 30239321546759) (lf 14027432133) (lf 131407143362735) (lf 123157382692916))) (node (node (lf 1140924421) (lf 11745419407) (lf 51682885648406) (lf 1153060608667254972)) (node (lf 29138736029701) (lf 105015777091751) (lf 1826911) (lf 3195173)) (node (lf 990895282853200020) (lf 12819325111) (lf 15973802210) (lf 3309923)) (node (lf 127005338427527) (lf 7449862223) (lf 132507192107217) (lf 1835104))) (node (node (lf 756688309946753158) (lf 132503030849705) (lf 136904298930329) (lf 1148555359906676926)) (node (lf 117108257235077) (lf 136901614182553) (lf 15101321431) (lf 3326251)) (node (lf 158336117121048) (lf 116561924366468) (lf 68727060930637) (lf 3342715)) (node (lf 101716168319113) (lf 6510223377) (lf 67076786634802) (lf 138552827412566)))) (node (node (node (lf 2483200005) (lf 7315234853) (lf 14698586323) (lf 8523833403)) (node (lf 927837190414786694) (lf 837769598330101906) (lf 9224371956933029675162) (lf 3227907)) (node (lf 18143619768329) (lf 12819325083) (lf 53332488618016) (lf 3293509)) (node (lf 11611218085) (lf 1695949) (lf 69826438291535) (lf 100066832859176))) (node (node (lf 122887) (lf 7449485359) (lf 117112149942421) (lf 68727664771132)) (node (lf 3422740499) (lf 846776247694688404) (lf 14832853205) (lf 3277079)) (node (lf 1269907) (lf 139100905971885) (lf 15906414757) (lf 3244381)) (node (lf 56628540203047) (lf 14832738501) (lf 1144045712428351662) (lf 139650057355316))) (node (node (lf 22541666230281) (lf 16040452239) (lf 14497276114) (lf 69826438225983)) (node (lf 10182836929063844724740) (lf 101167352135846) (lf 69825498701911) (lf 3326245)) (node (lf 12819112091) (lf 140200551833775) (lf 130857387704486) (lf 3342701)) (node (lf 1035927981531652230) (lf 16040845519) (lf 1153054011731837136) (lf 2064508))) (node (node (lf 95117487743109) (lf 132503030833297) (lf 1117015867454570648) (lf 141304358969585)) (node (lf 14295670933) (lf 1116994424628641944) (lf 140202699612375) (lf 3326257)) (node (lf 1843361) (lf 843863) (lf 16980517101) (lf 1179664)) (node (lf 828755251310133384) (lf 132506252353743) (lf 1859795) (lf 136354475212896))))) (node (node (node (node (node (lf 155653) (lf 139653412798566) (lf 155653) (lf 155653)) (lf 483375) (lf 132505178579089) (lf 141303956054201)) (node (lf 13758734477) (lf 3959857203) (lf 8255152219) (lf 141304224686305)) (node (lf 47830433718279) (lf 4094124059) (lf 17114587351) (lf 3277117)) (node (lf 15100813465) (lf 1468229559387799558) (lf 16980484301) (lf 98966247473176))) (node (node (lf 10000375941) (lf 15906250925) (lf 1744981) (lf 16980598971)) (node (lf 2951695242168969052172) (lf 32988906012692) (lf 53332555767885) (lf 3350935)) (node (lf 17593863929864) (lf 1548349) (lf 141302345441489) (lf 3342663)) (node (lf 11611185285) (lf 5436448837) (lf 132507192058063) (lf 131952670539816))) (node (node (lf 11208351879) (lf 7449600047) (lf 972894631594852500) (lf 139105067180253)) (node (lf 12013756563) (lf 30239992635415) (lf 139103322218701) (lf 3326235)) (node (lf 14698373275) (lf 69823216705591) (lf 15839297700) (lf 3277151)) (node (lf 96218610196615) (lf 8707854109071898083468) (lf 62129856716849) (lf 126456051843126))) (node (node (lf 84122371432583) (lf 62125695688721) (lf 119311441764505) (lf 141304358985967)) (node (lf 12147925139) (lf 136901614297269) (lf 12913288357932669026382) (lf 3309863)) (node (lf 122058542678170) (lf 5704884293) (lf 66527500754985) (lf 3285391)) (node (lf 468400752277372964) (lf 7583965263) (lf 1153054011597390000) (lf 131955623329876)))) (node (node (node (node (lf 1204357) (lf 138555109113976) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 5839167571) (lf 16711876792)) (node (lf 96216999387271) (lf 11289668611578937106450) (lf 4501428942933745877018) (lf 1157564759124345056)) (node (lf 10256632912558071889926) (lf 8254906427) (lf 53332690051153) (lf 3244351)) (node (lf 29140078370853) (lf 663561) (lf 1135039063399170220) (lf 117657945423896))) (node (node (lf 13221666949) (lf 12684992653) (lf 51132995510293) (lf 1144052860663316666)) (node (lf 7674638256168252850316) (lf 101716973740197) (lf 12839366271999406669900) (lf 3178773)) (node (lf 972865490711117960) (lf 1423205656064114740) (lf 9445746397716005191840) (lf 3260747)) (node (lf 30239724216359) (lf 7315497029) (lf 132507191861423) (lf 100067638165556))) (node (node (lf 22541666164743) (lf 11879702671) (lf 52232641470487) (lf 1153060609606910140)) (node (lf 29138736029715) (lf 30239925518358) (lf 16980353237) (lf 3293473)) (node (lf 12684894357) (lf 1432213954964701230) (lf 6913024039) (lf 3162467)) (node (lf 127004935774343) (lf 7449747535) (lf 508967238012370992) (lf 139650191573046))) (node (node (lf 92918464454789) (lf 11215841098488869093392) (lf 136904298930389) (lf 1153061709118554302)) (node (lf 12147957909) (lf 101716973658265) (lf 15101321435) (lf 3244331)) (node (lf 1318945) (lf 117111747289221) (lf 7584161833) (lf 3187075)) (node (lf 101716705222823) (lf 5436448785) (lf 811091) (lf 123159664394326)))) (node (node (node (lf 1409359877) (lf 4094042157) (lf 5839151123) (lf 8389615707)) (node (lf 11745222791) (lf 12550856883) (lf 14967070931) (lf 3187075)) (node (lf 1253401) (lf 12685107355) (lf 53332622934096) (lf 3350935)) (node (lf 1315079681447600132) (lf 745549) (lf 62129856897071) (lf 138548666662936))) (node (node (lf 1543577607) (lf 1433647) (lf 50583239688212) (lf 68726792364093)) (node (lf 1543675923) (lf 846777897163571364) (lf 139103322218715) (lf 3162391)) (node (lf 155035032051730) (lf 139100906021045) (lf 1859683) (lf 3162451)) (node (lf 56628540153895) (lf 14832771277) (lf 140203773255855) (lf 126455917625396))) (node (node (lf 22541666164741) (lf 16040452263) (lf 122610110882003) (lf 2089087)) (node (lf 46730922074117) (lf 105015642841255) (lf 53332690034775) (lf 3227941)) (node (lf 990895282853200012) (lf 140200551866551) (lf 130857387704486) (lf 3342691)) (node (lf 127005875298439) (lf 14966989007) (lf 132507192107185) (lf 1884262))) (node (node (lf 756688309946753156) (lf 132503030849681) (lf 1117015867454570708) (lf 141304359002361)) (node (lf 117110136316053) (lf 833265998702641304) (lf 140202833862863) (lf 3178801)) (node (lf 158336117121040) (lf 712783) (lf 68727060930605) (lf 83572547584016)) (node (lf 6789194545579406164104) (lf 7583965201) (lf 2056419) (lf 139652339056726)))) (node (node (node (lf 4630683653) (lf 7315365933) (lf 14295916691) (lf 8255135803)) (node (lf 1187857) (lf 1482805) (lf 1810525) (lf 3252619)) (node (lf 18143619751945) (lf 16845889723) (lf 141302345490649) (lf 3162439)) (node (lf 99517145063557) (lf 1794253) (lf 69826438291503) (lf 1376296))) (node (node (lf 2617434119) (lf 4228243495) (lf 121510599237829) (lf 563017030879117372)) (node (lf 5570224147) (lf 846777897163456660) (lf 16980353243) (lf 3326231)) (node (lf 1532059) (lf 16980091061) (lf 15839543492) (lf 3277149)) (node (lf 56628540137479) (lf 15906480325) (lf 1974385) (lf 1490998))) (node (node (lf 1677860873) (lf 8781505959783715618958) (lf 14899937495) (lf 69827176546398)) (node (lf 10182981044251920580612) (lf 104465954168998) (lf 69825498701903) (lf 3162407)) (node (lf 14966595727) (lf 17114325175) (lf 66528037642343) (lf 3162479)) (node (lf 1384489) (lf 16040714383) (lf 1153054011731837104) (lf 2080894))) (node (node (lf 11611021453) (lf 132503030800529) (lf 1117015867454554264) (lf 141304358969569)) (node (lf 117110136283269) (lf 1116994424494424216) (lf 14967070935) (lf 3277107)) (node (lf 10805780625) (lf 712711) (lf 16175177933) (lf 117657408552976)) (node (lf 828759099802173576) (lf 123709085573265) (lf 1859763) (lf 138553498501216))))) (node (node (node (node (node (lf 155655) (lf 136355548954736) (lf 155655) (lf 155655)) (lf 163831125229612) (lf 132506252353681) (lf 17181909208)) (node (lf 918828891648401540) (lf 3557187603) (lf 6241869851) (lf 141303956250849)) (node (lf 47832447000599) (lf 8254890043) (lf 17114587343) (lf 3309885)) (node (lf 15100813457) (lf 663621) (lf 16980484269) (lf 100065759117336))) (node (node (lf 11074117765) (lf 12684992677) (lf 51132995625029) (lf 17114816731)) (node (lf 6493974569610265067656) (lf 29140413874196) (lf 68725987057749) (lf 3178761)) (node (lf 101715094446217) (lf 68723570860085) (lf 141302345441441) (lf 3162443)) (node (lf 12148056197) (lf 6241787981) (lf 132507192058031) (lf 136350717116456))) (node (node (lf 91268995678343) (lf 4058562945784431820814) (lf 990909030104334484) (lf 139105067049149)) (node (lf 14161240211) (lf 34638307581975) (lf 15101305037) (lf 3178785)) (node (lf 10403094669) (lf 69823216672815) (lf 1892455) (lf 3293535)) (node (lf 127005338443943) (lf 1695823) (lf 508967238281003088) (lf 131953610063926))) (node (node (lf 92918464454791) (lf 26941055115281) (lf 136904298930391) (lf 141304358887647)) (node (lf 14295408787) (lf 101717107875993) (lf 12913288357382577635406) (lf 3326247)) (node (lf 999903581619568782) (lf 5704818693) (lf 7047274537) (lf 3309935)) (node (lf 468396903785332744) (lf 62128917192783) (lf 1007715) (lf 136353669906516)))) (node (node (node (node (lf 1204359) (lf 139654620758136) (lf 1204359) (lf 1204359)) (lf 12483674284) (lf 6107603027) (lf 140754200232120)) (node (lf 113809185431687) (lf 12282405043) (lf 14967087323) (lf 1157564758855909600)) (node (lf 10256777027746147745798) (lf 4501284810151336230938) (lf 53332690051105) (lf 3277119)) (node (lf 24741763391493) (lf 5436383241) (lf 1957999) (lf 123155503644696))) (node (node (lf 13221798021) (lf 15906349229) (lf 50583239802948) (lf 2072701)) (node (lf 7674638256168252850312) (lf 101716973740181) (lf 12839492374438441861196) (lf 3227925)) (node (lf 972878685320454292) (lf 1423205656064114732) (lf 9445746397716005126304) (lf 3293515)) (node (lf 25841275035655) (lf 7315628109) (lf 140203773452495) (lf 1474612))) (node (node (lf 1677795335) (lf 16040468655) (lf 5839151127) (lf 1153060609606779068)) (node (lf 46730922074131) (lf 34088551759894) (lf 16980353229) (lf 3326241)) (node (lf 846764701211852940) (lf 1432213954964668462) (lf 7449927719) (lf 3195235)) (node (lf 100617059360903) (lf 778319) (lf 508966138500743216) (lf 1736788))) (node (node (lf 92919001325701) (lf 11216124826914795126800) (lf 123709622493337) (lf 1153061709118423230)) (node (lf 14295441557) (lf 136901614280873) (lf 123710025162959) (lf 3260715)) (node (lf 53328528744465) (lf 13758931077) (lf 8121032745) (lf 3219847)) (node (lf 101716168335497) (lf 62128917192781) (lf 811059) (lf 126458199326806)))) (node (node (node (lf 2483101701) (lf 7315267629) (lf 12470404365078758055954) (lf 8389615675)) (node (lf 13892706439) (lf 12282388627) (lf 16846151899) (lf 3195139)) (node (lf 18143619768341) (lf 16845873339) (lf 53332622934048) (lf 3178821)) (node (lf 99517413531813) (lf 745551) (lf 69826572574799) (lf 139648178307096))) (node (node (lf 2617319431) (lf 3288719399) (lf 119311307530437) (lf 68727664902236)) (node (lf 3422724115) (lf 846777897163571348) (lf 15101305051) (lf 3211543)) (node (lf 155037179535378) (lf 16980091067) (lf 23757373539) (lf 3277139)) (node (lf 56627600613383) (lf 15906513101) (lf 1080995317645164718) (lf 131953475846196))) (node (node (lf 1677795333) (lf 12819226767) (lf 122060287959250) (lf 69827243663455)) (node (lf 46732801155093) (lf 855785096552530086) (lf 69825498701915) (lf 3260709)) (node (lf 990895282450497676) (lf 17114325179) (lf 15503999142) (lf 3178861)) (node (lf 819750800968704134) (lf 16040730831) (lf 141303419363537) (lf 1966192))) (node (node (lf 1207006484530044932) (lf 97318390276241) (lf 1008925627905638552) (lf 141304359002353)) (node (lf 12147925125) (lf 1116994424628740264) (lf 15101321423) (lf 3211569)) (node (lf 1319065) (lf 843855) (lf 1639371844329504812) (lf 92368640737296)) (node (lf 828759099802173604) (lf 62128917192721) (lf 2056403) (lf 126458870415456)))) (node (node (node (lf 4630814725) (lf 3984766962290204639244) (lf 14698602707) (lf 13946306041455445753914)) (node (lf 26940249612297) (lf 29140480991253) (lf 53332555817045) (lf 3260675)) (node (lf 17593863946260) (lf 12550824091) (lf 141302345474265) (lf 3211591)) (node (lf 12148088997) (lf 1794255) (lf 13503521126143398363182) (lf 116559507521576))) (node (node (lf 188423) (lf 3154436111) (lf 119311307415701) (lf 68726725247036)) (node (lf 3025491222364862709779) (lf 1499191) (lf 123709890928845) (lf 3244315)) (node (lf 1794203) (lf 16980091053) (lf 15839543460) (lf 3293533)) (node (lf 10847144907794660253702) (lf 13758931085) (lf 62129856946281) (lf 116560447045686))) (node (node (lf 2751602697) (lf 1450033) (lf 14899929298) (lf 69827176546366)) (node (lf 10182981059645083369476) (lf 104465887019174) (lf 69825364451415) (lf 3211559)) (node (lf 12819062927) (lf 17114325167) (lf 7584161895) (lf 3211631)) (node (lf 26940786663461) (lf 1071978771065200782) (lf 1085498367919390896) (lf 117661971955796))) (node (node (lf 13758505101) (lf 1080961229026328744) (lf 1794139) (lf 141304358904033)) (node (lf 30238247673875) (lf 1531963) (lf 17114587355) (lf 3309875)) (node (lf 15100813465) (lf 843783) (lf 16175177901) (lf 126453501706256)) (node (lf 828759099802157192) (lf 132505178595473) (lf 1728691) (lf 139653010145376))))) (node (node (node (node (node (lf 141838207991812) (lf 138554572243056) (lf 141838207991812) (lf 141838207991812)) (lf 1433773) (lf 1080987069898670284) (lf 17181909176)) (node (lf 1216014783430647814) (lf 3959873587) (lf 6376087635) (lf 1157564759124410608)) (node (lf 47832446984211) (lf 4228341811) (lf 9371954918371161194702) (lf 3326269)) (node (lf 123705863905425) (lf 860229) (lf 15906480301) (lf 1245208))) (node (node (lf 13221601413) (lf 11611185293) (lf 51132995624981) (lf 17114816699)) (node (lf 7674566190327676371080) (lf 270245118056103956) (lf 68725987057741) (lf 3326221)) (node (lf 119309428072601) (lf 68723570810925) (lf 9445746397716005191888) (lf 3195211)) (node (lf 810742502202318980) (lf 7315529805) (lf 140203907735759) (lf 138549740404776))) (node (node (lf 1122313) (lf 11879702695) (lf 990910679573102740) (lf 141304224522429)) (node (lf 945853788618653843) (lf 34088551858214) (lf 16980386013) (lf 3211553)) (node (lf 12684845205) (lf 1432179320012849198) (lf 7449927779) (lf 3318163)) (node (lf 100616656707719) (lf 663631) (lf 508967238281003056) (lf 136351656640566))) (node (node (lf 92919001325703) (lf 62125695672361) (lf 123709622509721) (lf 141304358887615)) (node (lf 117110136283283) (lf 136901614297257) (lf 123710025195735) (lf 3162411)) (node (lf 122058542678158) (lf 1459212463857246212) (lf 8121098345) (lf 3342703)) (node (lf 468400752277372936) (lf 6510223437) (lf 1007699) (lf 138552693194836)))) (node (node (node (node (lf 9798992004) (lf 139654889193596) (lf 9798992004) (lf 9798992004)) (lf 1417261) (lf 5704933395) (lf 2056315)) (node (lf 11745239183) (lf 12550840499) (lf 14832853203) (lf 1157563659344281824)) (node (lf 10256777044238889312262) (lf 12819341499) (lf 53332689952801) (lf 3309887)) (node (lf 29139809902597) (lf 57179973910536) (lf 69826572574823) (lf 126454038577176))) (node (node (lf 7231862348606289805445) (lf 15906218125) (lf 50583239802900) (lf 68727732019261)) (node (lf 7674638256168252833928) (lf 103916265447589) (lf 12839492372788973043788) (lf 3277077)) (node (lf 972878684850651272) (lf 1423205656064065580) (lf 9445746397715736690848) (lf 3342667)) (node (lf 56628003282983) (lf 6241755149) (lf 140203773452463) (lf 116560312827956))) (node (node (lf 2751537159) (lf 12819226791) (lf 6376054807) (lf 1139548160517701820)) (node (lf 46732801122323) (lf 101717107957927) (lf 9298167940976811344076) (lf 3178789)) (node (lf 990879889287708812) (lf 11732696719070832541742) (lf 495453140528414758) (lf 3228003)) (node (lf 127005875364007) (lf 909391) (lf 141303419363565) (lf 1753174))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 136903762026649) (lf 1153061708313116862)) (node (lf 99516071190661) (lf 136901614280857) (lf 140202833862871) (lf 3309867)) (node (lf 158331889188880) (lf 14295801989) (lf 1941613) (lf 3309947)) (node (lf 101716705222821) (lf 7584096337) (lf 679987) (lf 131955757547606)))) (node (node (node (lf 4630585349) (lf 4094009381) (lf 14430150867) (lf 8523833435)) (node (lf 13892968591) (lf 12550824083) (lf 14698569883) (lf 3219847)) (node (lf 13745439023113) (lf 12819325107) (lf 53332622835744) (lf 3227973)) (node (lf 95119098552453) (lf 181425459019852) (lf 69826572574767) (lf 98967321215016))) (node (node (lf 73735) (lf 4228259887) (lf 119311307530389) (lf 68727664902204)) (node (lf 5570207763) (lf 828761849185206420) (lf 139103053766869) (lf 3227927)) (node (lf 155037179789339) (lf 12685058221) (lf 1892579) (lf 3178845)) (node (lf 30239724199943) (lf 14027432077) (lf 1144046262788145326) (lf 138550545711156))) (node (node (lf 2751537157) (lf 16040583343) (lf 122060287959250) (lf 69827243532351)) (node (lf 46732801122309) (lf 104465954169010) (lf 53332690001999) (lf 3309861)) (node (lf 990895282853150860) (lf 12819292335) (lf 15973802150) (lf 3309933)) (node (lf 1035923583082487942) (lf 14027448463) (lf 141303419347121) (lf 2031736))) (node (node (lf 9731940485) (lf 132503030833321) (lf 1117012018962530456) (lf 141304359002337)) (node (lf 14295408773) (lf 1116994424628740248) (lf 17114603743) (lf 3244337)) (node (lf 1319057) (lf 647175) (lf 1639378441399271468) (lf 100065222246416)) (node (lf 792726454291169416) (lf 101553901350691461298487312) (lf 2056371) (lf 131956428636256)))) (node (node (node (lf 11074084997) (lf 11879686309) (lf 14430134419) (lf 17114833147)) (node (lf 44533509529617) (lf 33538661720085) (lf 68725987057755) (lf 3293443)) (node (lf 13745371906056) (lf 16845856923) (lf 123709890961569) (lf 3227975)) (node (lf 11342749829) (lf 14631420108) (lf 13503584176538181550126) (lf 123156577386536))) (node (node (lf 319495) (lf 7449468967) (lf 990910679573217476) (lf 141304224768237)) (node (lf 10403094675) (lf 34638307680295) (lf 139103322218709) (lf 3277083)) (node (lf 12550627475) (lf 1135011022429913260) (lf 15168209060) (lf 3342685)) (node (lf 10847144912193109417990) (lf 15906611405) (lf 62129856946257) (lf 117659958689846))) (node (node (lf 2751668233) (lf 26941189333009) (lf 123709622509781) (lf 69827176415294)) (node (lf 10268876947) (lf 101717107974313) (lf 69825364418639) (lf 3227943)) (node (lf 104464343318670) (lf 1144019321196298414) (lf 62129454243881) (lf 3244399)) (node (lf 22542605918217) (lf 1712209) (lf 9445818464107209818288) (lf 123159530176596))) (node (node (lf 11610988677) (lf 1466419) (lf 6376104027) (lf 141304224751857)) (node (lf 47830433718291) (lf 4228358203) (lf 140202699579599) (lf 3178813)) (node (lf 15100813457) (lf 6912925775) (lf 139104396091597) (lf 138548129792016)) (node (lf 385069) (lf 132506252353741) (lf 137454121795762) (lf 131956831289446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc8c408c4cb0c9d 0x205614682d69027 0x205e07a819b0575 0x114240cc6110cbd) (w 0x89c0a6481b8816 0x179c216481d844a 0x179c32f481f8c6a 0x208e06a82a29043)) (q (w 0xee40aa48258502 0x6ac1634827877a 0x1bac0c88205068a 0x1a64349869b0d9e) (w 0x262414c0070d22 0x17ec2a9482b84b2 0x20be082811c905b 0xae2418c58f0cb9))) (q (q (w 0x20ce2fe8439033a 0x192241ac5f50cd1 0x20e631088378af2 0xb2241dc05b0241) (w 0x13ac1cf483d8bd2 0x17bc228483f89ea 0x210e072800e9083 0xb22422c5f50881)) (q (w 0x187c32448478502 0x212e205842e9093 0x213615c81f10569 0x76612782d103b1) (w 0x1e6a370c7630dc1 0x21463eb884f85e2 0x1f42429c6731091 0x215e3ec88558d02)))) (q (q (q (w 0x1e6a42cc17d0261 0x3cc220485b85d6 0x217e33987d890bb 0x15e442448618fb6) (w 0x1f643ed88638faa 0x219e3b6872690cb 0x4aa434c61f0c99 0xd74106486b82fa)) (q (w 0x21be339860490db 0x4c4438c17d0fa1 0x21d643087d690e7 0xb5a43bc35b05b5) (w 0xb943dd487986b6 0x21f63c3887b8f36 0x21fe3ed88790f75 0x115a440c8510f0d))) (q (q (w 0x179c32d488389e2 0x221e42d8786910b 0x21a2444c61f0c95 0x1ad4085488b8cee) (w 0x223e0ba815e911b 0xb1a448c6b50219 0x58211ec241047a 0xa04152489382ea)) (q (w 0x225e2bc8650912b 0x1cb244cc85b0f59 0x8141cb86ef0e8e 0x22761a082d69137) (w 0x1bc610286a30de1 0xb6a44fc4170881 0xcec32648a1838e 0x1ade3b486b69147))))) (q (q (q (q (w 0x1ebe07580ed0f5d 0xe7a452c4cb0881 0x1aea453c4b90992 0x87c10646bb8d46) (w 0x22ae20584309153 0xad2456c139001d 0xd4c10648af8676 0x22c6339860686a7)) (q (w 0x116a459c2ed0c0d 0x185c32f48b589e2 0x22e62fe82d8916f 0x10c245dc4bb073d) (w 0x1bbc10248bd8bde 0x22fe2c786608ddf 0x178a460c4c71145 0x22ba461c58104ee))) (q (q (w 0x15bc29e48af851a 0x231e3088638918b 0x23261d883b50a75 0xda421f48cb880e) (w 0x37c00748cd873e 0x162a468c0e9119f 0x18a42ff48d38776 0x235e2f782a291ab)) (q (w 0x16741cb88670eb9 0x236e24d851291b3 0x19a246ec281058d 0x5ac28b48df8c3e) (w 0x1dce02e877291c3 0x1bac471c7690d31 0x1c541b348e5800e 0x239e1cb87250d26)))) (q (q (q (w 0x14ec29f82290b15 0x88c11481fc91d3 0x18ac2ff48eb8b16 0x23be19c820c91db) (w 0xaec2fe86470889 0xccc4774647856e 0x1c471872891df 0x1a5c44648e3872e)) (q (w 0x23a234bc0070d2a 0xa04150488d86de 0x23ce14682b691e3 0x126247ac13d0931) (w 0x14f247bc13d0976 0xcf410648f98b06 0x133445d48fb866a 0x58418c835e9177))) (q (q (w 0x1a8c350431982ce 0x1a8614880c686bf 0x14fc11185d711a5 0xbb40ce853d03fa) (w 0x1a8e06484328baf 0x18d247ec8c50c69 0x89410648ff8ade 0x205415b82b506a2)) (q (w 0x38c0074901851a 0x241614985fe9207 0x18d2483c2930419 0xfbc28949098c22) (w 0x24360c4853e9217 0x17fa487c5eb0861 0x162410649118c42 0x19343108623073e)))))) (q (q (q (q (q (w 0x244e45d88fb0ca2 0xb1a48ac4750c09 0x160c1cf49178bd2 0x246e0c482a49233) (w 0x146248ec3ef0a2d 0x88c2ec491f87de 0x118430249218bc2 0x91c0f581d49247)) (q (w 0x249e313820c924b 0x79a494c2810595 0xfd428b492b8ad6 0x1a6c34c8006925b) (w 0x1a6e2f7842e8d33 0xd84219492f854a 0x15bc1b0881e9263 0x58a499c53d0a7e))) (q (q (w 0x107446a49358276 0x24de01681a691ab 0x15d249cc3ab0c69 0xe5c39286930eaa) (w 0x24f648382d69277 0xa34159493f839e 0x250e148800e9283 0x83240bc2b5102e)) (q (w 0xd0432e4945838a 0x252606a8894928f 0x8124a5c0d50865 0x6944a148e591ca) (w 0x6844a04943856a 0x253e1dd8370929b 0x35449749518042 0x254e14082a2925f)))) (q (q (q (w 0xb1a375c6eb0409 0x179c31a49558bda 0x1ca41cb4957885e 0xcdc198820c8e53) (w 0x256e2f3863892b3 0x17dc15c495d885a 0x13f447a495f9146 0x161c29e49618c4a)) (q (w 0x2596016837092c7 0x14ea4b3c8bd0549 0xa924b4c00f005a 0x30c14c496b81aa) (w 0x25b603d82308187 0x1dd24b7c07702ad 0x1dd6091805f00b6 0x14f24b8c2e31029))) (q (q (w 0xd8421849738b0a 0x25de2f4865e92eb 0x1a4bcc4a30859 0x212a348c6930d22) (w 0x1452349c4a501aa 0x129428a497b89a2 0x25fe080812092fb 0x1db44c0c709068d)) (q (w 0x19aa4c1c3970e4e 0xd0416649858c3e 0x26260688122930f 0x11041dc84b7073d) (w 0x105c22b498b8886 0x3a4c7c461131b 0xdbc29f4991834a 0x2656016800e9327))))) (q (q (q (q (w 0x5424cbc35b0ce1 0x1ec05549998272 0xa8c2f486389337 0x267e13c80aa933b) (w 0x111a4d0c3f10a2d 0xa542ff49a386de 0x4e406349a58836 0x269e20d829501ca)) (q (w 0x1e6a4d4c3550ce1 0x26b63dd89ab8392 0x182c4d7c2ef0f59 0x26ce4d786069363) (w 0x182a4dac0c50841 0x26e617489b788d2 0x182a4ddc90d03c9 0x24dc29d49bd88de))) (q (q (w 0x27062c188f9137f 0x57a4e1c13d02a1 0x26d42ff49c58272 0x271e0ba8166936b) (w 0x17fa4e4c2f11379 0x18da18fc31f063a 0x1d024e5c573064e 0x1394433c39710ce)) (q (w 0x2736189833e89cb 0x2624d4c6271351 0x129448f409984a2 0x27461fa8518939f) (w 0x182a4e9c4a50a31 0x69415b49d585de 0x2766174860693af 0x14f24edc46f0c09)))) (q (q (q (w 0x11c430249dd92ca 0x27860c482a893bf 0x14f2495c05f1255 0x24dc29e49e38776) (w 0x111a4f2c58b11d2 0x105c22149e786c2 0x27ae230860a93d3 0x196a4f6c08f0159)) (q (w 0x1a1430349ef8b1e 0x27ce29b855493e3 0x8324fac07b02ad 0x107c22c49f78b5e) (w 0x27ee27b866c93f3 0x154a4fec22702ad 0x184432d49ff8a6e 0x280e278852e9403))) (q (q (w 0x28161fc84ed0a5d 0xaea503c49b088d 0x11c43054a0981d6 0x28361f9838e9417) (w 0x73c16a4a0f80ba 0x284609d832085ab 0x5424c6c45f1319 0x15bc2a04a138276)) (q (w 0x285e2bc864a942b 0x2802454c2491151 0x17cc3354a198b1e 0x28762fd82b29437) (w 0xada50fc361071d 0xd7c0034a218bf6 0x288e02e838e86bf 0xd4a512c08f02cd))))))) (q (q (q (q (q (q (w 0x93c16c435386b2 0x115a127c28d102a 0xd0416d4a2789de 0x163c2e34a298352) (w 0x28b60c387789457 0x59a517c3790fa5 0x28c61ab82db04a2 0x193a202c405015d)) (q (w 0x9f2519c56f0c1e 0x93c4804a35843e 0x10402180a49203 0x28e625f8440946f) (w 0x1f5251dc5370aa1 0x28fe3bc8a3d84d2 0x249a520c6110cb9 0x290e337866d0b52))) (q (q (w 0x290a522c28d10f1 0x26a62d089a910da 0x1924523c5f30a81 0x8341aa866c9493) (w 0xf6c4154a4b924e 0x26602180989057 0x2912061c31d0185 0x41443f431d85c2)) (q (w 0x1a7e34f800690ff 0x1a34ac695000d 0x1b9c10240078d3a 0x1b9e37482048d3b) (w 0xa2a102c6ed0409 0x1bf414546e98df6 0x1bb639283968517 0xe5a37dc727072d)))) (q (q (q (w 0x1cb41cb46fd8e56 0xe5e39783968e4b 0x1052393c7350829 0x1d3c29a44158e66) (w 0x1cb63a985348e57 0x14d2397c74d0a69 0x1d2c29a47338ea2 0x1cd63b8861c8a6b)) (q (w 0x1aca30ec76f0c39 0x1dac36d46b38ed6 0x1c6e3b5871a8db7 0x1a723a5c76b0eb5) (w 0x1dac376469d8ed6 0x10563b584148ddb 0x1b4229ac76b0a69 0x1db434a46d18eda))) (q (q (w 0x1b9e3b686e68d2b 0x1cba37dc76d0df5 0x1da4356472f8eda 0x1b4e3b486d28d5b) (w 0x1c5a36fc7690dbd 0x1da438f47178ed2 0x1cae3b4872a8e3f 0x1d8236ac7630da9)) (q (w 0x1d8c003474d8ec6 0x8163b18204800f 0x1b0237ec7630df9 0x1d1c36546c18e8e) (w 0x1c663a387188d97 0x1cf2390c7470e41 0x1d1c3a2473d8e8e 0x1a7e3a3869e8e8b))))) (q (q (q (q (w 0x1c42392c7470e49 0x1c4c36c47118e26 0x1b0e38986c28db3 0x1ac2372c7130dc9) (w 0x1c4c38346b18e26 0x1a9e38986a68e0f 0x1be2366c7130d99 0x24fc16d46f98e26)) (q (w 0x1d1e2b58a0e8e27 0x126c2fc8a150c79 0x23923a7c4470886 0xa8c0c782850506) (w 0x7242aa47518552 0x15ec1ff85d88ea7 0x13a4279839e8bb3 0x1d86116864c8eb7))) (q (q (w 0x1a623b1c35305ad 0x1da6228841306f6 0x1dae27983f90a4d 0x1db642e841b001d) (w 0x1dbe134805903d1 0xaca3b8c58d0cb9 0x1034471493f8052 0xfbc1c74a0f881e)) (q (w 0x22f645e82a2949b 0x23960d781b511c9 0x78a527c61f0cd9 0x1a62528c1890352) (w 0x135445b4a5381fa 0xf941f6839694ab 0x295e2fa845887cb 0x23da52cc28f1421)))) (q (q (q (w 0x23de31084fb083a 0x4e4148841f018d 0x51451b4a5b81c6 0x297600386b8946f) (w 0x1d5c2bb4a5f8222 0xa241644a618e4a 0x10b2532c0fd14c7 0x135428a4a67893a)) (q (w 0x140c5274a69893a 0xd24101834c94d7 0xd3627c839e8693 0x2aa536c6230c99) (w 0x1c3574a6f8122 0x29c60bb87788d5f 0x29ce26580f90881 0x196a53ac3bf0c99))) (q (q (w 0x6c41654a339466 0x29e624d842e94ef 0x171253dc56f0b89 0x4045294a7d87a2) (w 0x29fe02f812094a7 0xca2540c58f0b89 0xc14541c69d0dfe 0xd2c102870c950b)) (q (w 0x18d2544c2ff150f 0x17c2542c63d150a 0x140422d4a8b850e 0x2a3e30a8638951b) (w 0x64c548c69f0dad 0x8dc11c865c9527 0x8dc11c8660952b 0x2a5254cc26d152f)))))) (q (q (q (q (q (w 0x245e11b8235122e 0x9b454dc69d0de5 0x1cc63768730953b 0x2a7e1438343058d) (w 0x293a550c67511bd 0x94c4774aa386b6 0x8dc11a82cc954b 0x2aa611b82c6954f)) (q (w 0x372555c2130c79 0x140c3ed40dd8d5e 0x14c06981228d5f 0x2abe281880e955b) (w 0x1782558c30b0695 0x23bc15c4ab38b42 0x1cec06684ae956b 0x2ade39486fd0d32))) (q (q (w 0x105255cc3470cb9 0x2de2138481016e 0x1f52213c6190cbd 0x1f643ed8abb8cea) (w 0x2afe20b8444957b 0x136c28b83cb0cb5 0x2b0605980dc8797 0xe3a561c05f0245)) (q (w 0x73c16e4ac587e2 0x2b26025897e958f 0x2aaa565c01903c9 0x16843474aab842a) (w 0xb2a566c66d0ce2 0x134440c4acf83be 0x105c07c844495a3 0x2b561a0865e95a7)))) (q (q (q (w 0x197256bc75f0b39 0x16044444ad98c32 0xff40554adb8672 0x16344a34add8122) (w 0xff42d183dc928f 0x21a21eec5010122 0xe9c40f4adf8cea 0x1d9c2ce4ae18746)) (q (w 0x2b962c0823095c7 0x18e2573c6231421 0x73c2a94ae98c26 0x19d456d4aeb8b4a) (w 0xd3e386834e95b7 0x19b2576c5f30ce1 0x105c22e4aef86a6 0x2bce0d481e495e3))) (q (q (w 0x83257ac40d0859 0x188c327435186a2 0x2be60d981e495ef 0x10b257dc621073d) (w 0x163432d4afd8812 0x2c0603b80aa95ff 0x19a4581c5f30aa1 0x290a582c6790b42)) (q (w 0xcdc4ac8b0786ba 0x136c26a87249613 0x136c26a87289617 0x299e2068a66961b) (w 0xe7a491c6791245 0x2222587c4fb0a02 0x167c2e34b118ce6 0x2c562fb82b69627))))) (q (q (q (q (w 0x155258bc71d0705 0x1f2258cc45d0bf2 0x94c0ea4b1b894a 0x18f20eac5550aa2) (w 0x24fc15a4b1d8646 0x2c7e12b85b4927f 0x55a53aca751621 0x23c0554b2180fa)) (q (w 0xd743354b2384e6 0xb52593c5a9164b 0x22405242d586ae 0x2cae33c86049653) (w 0x2b12596c3d50b6d 0xf3428b4ac580b6 0x6ec1654b2f87c2 0x1bac34f8a531663))) (q (q (w 0x1dc0074b338dde 0x2cd605680af0112 0x153a59bc1490155 0x183c2f286710b1a) (w 0x5b44d04b398c72 0x2cee25f84469343 0x155259ec56f0a85 0x15ec2a14b3f8082)) (q (w 0xb64020812e9683 0x2d1626885129687 0x1e825a3c3611429 0x288429f47a18ac2) (w 0x20ae41586709693 0x20aa5a5c4190889 0x68429e482b8bee 0x159c3d14b4d8afa)))) (q (q (q (w 0x2d4629c8444969f 0xad42fb85fd0c9e 0x2d5629b853c96a7 0x4a25abc6790c0d) (w 0x14ea5acc0e900d2 0x105c22c4b5b8a6e 0x2d760e989f288b3 0xb6a5afc67f0c0d)) (q (w 0x3542174b618352 0x2d962ca865a96c7 0x2d9e07f810306bd 0x2da639483970ed2) (w 0x227a5b5c6d30e51 0x16c506489f88be 0x2dbe25f865096db 0x240a5b8c3371299))) (q (q (w 0x121c217490381ea 0x14dc2ff4b7388fe 0x2dde30885f096eb 0xaec15a82911329) (w 0x2dee2c68a3a96f3 0x2df6337825902cd 0x14a242ec46d10b9 0x25c0b34b7f82fe)) (q (w 0x2e0e0ce82ba9703 0x16843344b8585d6 0x169c279866e970f 0xf5e1eb81669713) (w 0x15625c5c229034d 0x13d45c04b8d8b5a 0x2e463698190971f 0x193a5c9c61f1181)))))))) (q (q (q (q (q (q (q (w 0x170c3304b958b06 0x2e5e23084568b87 0x220a5ccc16b02ad 0x1bc094488388ca) (w 0x19cc5274b9b82f6 0x11041dc8442973b 0x2e5e27f8b96973f 0x16da5d0c4bd088d)) (q (w 0x15542a881d107b2 0x18443b88a3a9747 0x2e9634286048ee3 0x15e429e4ba788ca) (w 0x2eae2c381a69753 0xada5d6c1790a55 0xabc29e4baf833a 0x19a458f866c9763))) (q (q (w 0x24b60b6892c9767 0x105c23180ed1149 0x2ede2fa864c976b 0x29025dcc5f508ad) (w 0x9fc5d74bbb8b1e 0x2ef620d8440975f 0x14fa5dfc22f0b15 0x13d42944bc18a6e)) (q (w 0x2f1626084409787 0x2f1e1e983d50cdd 0x162a5e4c1790a51 0x12d424c4bcb845a) (w 0x2f3e20e8456979b 0x2ba5e8c43d056d 0x225a5e9c40300fa 0x169c2f04bd58676)))) (q (q (q (w 0x2f5e252842c8bc3 0x2f6620e84fb08ad 0x4b25edc2e90c15 0xd6c16e4bdd8306) (w 0x225a5f0c5fd17bf 0x19d43244be38d06 0x21225f2c61f0af2 0x72416c4be78cee)) (q (w 0x84015812e97d3 0x26f617489bc825f 0xada5f5c49b0c9d 0x69a5f6c19d01c2) (w 0xb7c15a4227844e 0xb7c0ce88f297df 0x10f621e853e97e3 0x2fce3dd81051101))) (q (q (w 0x29625fac8410595 0x834493895906aa 0x2fde13c827314b3 0x16da5fcc0e9001d) (w 0xa3c1594bfb849a 0x9c42ed4bfd833a 0x2ffe32888fb0b4a 0x30061d6847f072d)) (q (w 0x226a601c5a10aad 0x1812602c343068a 0x41440d4c0788d6 0x14ec11289369813) (w 0x19242f9853d126f 0x302e33f8579112e 0x2bda606c5370ea5 0xd7a607c20d11f6))))) (q (q (q (q (w 0x2572608c0cf01ae 0x19dc4fd4c13894a 0x159c3ff4c158bea 0xd4c4c24c178ac2) (w 0x41442082c89833 0x306e187820c9083 0x30763268649045a 0x18dc00c835f1801)) (q (w 0x307e15086390546 0x4b2610c3270c71 0x119c22d4c2388e6 0x309e2c38540984b) (w 0x1b4c0848a770321 0x30a637786eb0d3e 0x16d2615c2190c79 0xa822dac25907b6))) (q (q (w 0xb2a615c3271856 0x30be0848c2d807e 0x17c2618c4d91035 0x126c4634c338c26) (w 0x30de2778c24986b 0x11424ffc1cf13fd 0x1640914885910a 0x30e60d2837080b3)) (q (w 0x261261dc1a112e5 0xc8c3274c3d8b42 0x31062fa845c987f 0x13444f74c438ce2) (w 0x311e33d8606988b 0x312630884d913dd 0x312e30884d90cb5 0x1a82626c4a51095)))) (q (q (q (w 0xdc2627c41b0272 0xe142894c518af6 0x3156033812898a7 0x182a62bc5a10aa1) (w 0xb9c3034c5985ce 0x3176265864c98b7 0x111262fc43b16b5 0x187c62e4c618bea)) (q (w 0x1bc13789ec98bb 0x31961e9853098c7 0x12ba633c6170be1 0xa4c5084c69874a) (w 0x31b6252899c98d7 0x2592637c4cd0c91 0x194429e853b099a 0x178a638ca170be6))) (q (q (w 0x28e2639c57f07fe 0x23b263ac41708be 0xf045df48ed827a 0x30f633a8c3c977f) (w 0x2e5a3b5c67d0ed5 0xbac5f64b97882e 0x31de1728c5497db 0x29d225bc4b71071)) (q (w 0x2af44324a758c3e 0x2cd60bb8b3490cb 0x1c6038800900e5 0x29d2039c29117d9) (w 0x12a45704a758ce6 0xee41de815295c3 0x1274251839697db 0x2f562638bd498f3)))))) (q (q (q (q (q (w 0x19444af85f516a1 0x3e419d84cb0c9a 0x1e862b687a096a3 0x17c23b9c05f0ee5) (w 0xb041af8c7b8e5a 0x20641bd8379020e 0x10b4205836508a2 0x12c0f24c7d8816)) (q (w 0x19dc46f4c7f836a 0x188425d88a29903 0xcec33f88969907 0x31c62bc8c70990b) (w 0x19fc64284cb0676 0x31c633f8c70990b 0x414643c05f023d 0x322e1dc89649913))) (q (q (w 0x11dc2954c8d8a7a 0xbfc18082c6991f 0x25564aa854e9923 0x47a649c239046e) (w 0xdec1af4c95820a 0x238a64cc397192f 0x326e40d80ff06fe 0x327637d874109c5)) (q (w 0xb2a64fc41d08b9 0x328e0838ca18512 0x329625489390859 0x362653c23f0b3d) (w 0x308a654c6910d56 0x8440c94cab85d6 0x3540668a92995b 0x79408f821101a6)))) (q (q (q (w 0x155a549c05f03ce 0x198c2ff4caf8b5e 0x32ce2d786709963 0x14aa4fbc9f70ab1) (w 0x12942894c6598ca 0x41c0848ca8996b 0x13bc22e4cb7820a 0xffc262852c9973)) (q (w 0x120424385129977 0x8d411f85ca997b 0x2d962f38b64997f 0x17142e5821514c1) (w 0x121e24387269983 0x306a393c28d17dd 0x53c0a882550456 0x43212ac1631126))) (q (q (w 0x2fbe16482c70076 0x306e30b84dd0cb5 0x1972661c17f02c1 0x137c44d483d907a) (w 0xa0c4114cc589ba 0x10041fd839e998f 0x332633b8aa28803 0x1452665c5850c91)) (q (w 0x1812666c517074a 0xf8444d4ccf8cfe 0x334e33f8c5a99a3 0x335634f86e30379) (w 0x31a466bc6fd0e75 0x14dc0e4855298d3 0x336e2dc85dc99b3 0x188c16c81c10419))))) (q (q (q (q (w 0x87c2ee4cdd8bee 0x2a440c84cdf8452 0x33861f785ca9523 0x338e16585ed0a9d) (w 0xd1446e4ce58366 0x17ec50a4ce78372 0x33a62fb8648942b 0x33ae117822d02ad)) (q (w 0x12aa676c2e1049d 0x1214677c6ed0e6e 0xa8c00c8a90890b 0xf242e24cf18542) (w 0x1cb2679c5950cb6 0x33d61bc837b1822 0x25021a7c205069d 0x72c2aa494185be))) (q (q (w 0x33e60598ca899ef 0x33ee26b84d30e51 0x241a67ec2390b39 0xb6c16b89078382) (w 0x241c3b14cff85ce 0xb844eb490785b6 0xd8c47140ef81de 0x340e0d485589a03)) (q (w 0x341614081050591 0x1ca2683c4d91031 0x6cc1634d098e56 0x184426c8c7c9a17) (w 0x342e1408d0a98fb 0x47a686c0df0259 0x15cc44d4d0f81aa 0x344e0d989289a23)))) (q (q (q (w 0x6cc0f34d15820a 0x346619286ee9a2f 0x2fd268dc6590599 0xac1b84d1d820a) (w 0x26fe4df853c9a3f 0x17c2690c4130be1 0x195c2f84d238e56 0x349e08384509a4b)) (q (w 0x115a694c977058d 0x85c3734d2b9172 0xd7c3914d2d8dba 0x224634a88909a5f) (w 0x34c630984a10c69 0x1a5a699c05f03d1 0x1bc43b34d35819e 0x34e62c9889a9a6f))) (q (q (w 0x247269dc6110c6d 0x10242174d3d89b2 0x350626c85129a7f 0x35445e4d4387de) (w 0x3440658b329a8b 0x352652986ea9a8f 0x238a6a5c49f0a25 0xa0c1504d4d8196)) (q (w 0x354638f83829a9f 0x196a54fca9f1539 0x2b026a9c4db0b32 0x128457a4ac18036) (w 0x355634e875495eb 0xfda6abc28514bd 0x33408f43f78e62 0xe3c1d485188e63))))))) (q (q (q (q (q (q (w 0x1b2c0b94d5987ce 0x35761928cc69ab7 0x172a6afc2890be1 0x17c1c74d618b2a) (w 0x359611d81e69ac7 0x359e37581b10d31 0x185c6b4c6191135 0x184c23f86349ad7)) (q (w 0x206c08a884a9adb 0x145c24f83e49adf 0xc9431b4d718a2a 0x35d644d8d738c2a) (w 0x226a6bbc2df1029 0x15cc6024d798426 0x172c10a85c49af7 0x1bf439d84ac9afb))) (q (q (w 0x14626bfc3a90e77 0xc2409b4d818946 0x361637386dc9b07 0x33ba6c3c3a50b99) (w 0xe942e24d898ae2 0x36362b886351b17 0x32926c2cd850379 0xfcc65f4d8f8816)) (q (w 0x364e0d482cc9b23 0x350a6cac2110541 0x17942a74d978936 0x366e2c789ef1b33) (w 0x367634e86ff0659 0x1a626cfc2430b95 0x2e443754da18212 0x8ec121854e9723)))) (q (q (q (w 0x297652e8bee9b47 0x18e26d2c02106e1 0xd942194da7894a 0x36ae10d85cc9b53) (w 0x1a626d6c1a911b9 0x40c08f4daf81ae 0xfc0f34db18096 0xf441e485ca9b67)) (q (w 0x36de01e8cf89b6b 0x13dc6644db99036 0x36ee00e81e89993 0x17c26dec38106bd) (w 0xf3c5004dbf8906 0x12b26e1c4df1b83 0x12c6d94395872a 0xd6c61e4db386be))) (q (q (w 0x371e2508ae89b8b 0x1f526e4c65f0fb5 0x187c56f864f14f6 0x2a5c6b24adf8fb6) (w 0x1eec66487da9b97 0x8d40df4dcd8fa2 0xe7a6e7c1e503d2 0x1bb2262c4b5098a)) (q (w 0x12b439b8dd1879a 0x10bc21883a916e6 0x2d9c63c4dd38816 0x10bc28684d7023a) (w 0x12c08f4dd58816 0x7926ebcb6706be 0x376e0258dd9807e 0x37763168c1b0e75))))) (q (q (q (q (w 0x17c40c982010515 0x1b7436b84831b9e 0x1cb402f837316d2 0x4145b386950d3e) (w 0xa2e1d4810301fe 0x196a6efc40b06ca 0x377a6f0c64f0c1e 0x10c440d829b06f2)) (q (w 0x2f526efc40b085e 0xa345ef4bd58d06 0x1f546c58ddc97bf 0x31e46f0856f0af2) (w 0x7fc0df4d8b8936 0x373c656819303ce 0x1b7436b83791bbb 0x34c08b86950d3e))) (q (q (w 0x3fc082829b1bbe 0xa2a6efc81b0206 0x163c660428b86f2 0x37962278dde9bc7) (w 0x2f7e3dd8bdf0fb5 0x376a6f3cde5190d 0x1b646d9835f195a 0xe5c1d28d629b67)) (q (w 0xa6c06980cd1b66 0x10ac6ef847f079a 0x18742f84ddb9bce 0x1b7436b8ddc8c3b) (w 0xdec6f4c6950d3e 0x34c066805f06f2 0xe5a6f5c29b1bce 0x37be26e8ded86c6)))) (q (q (q (w 0x156415a85af12b1 0x14dc2f881a904fe 0xdec3e9872d1526 0x138c3ed848906f2) (w 0x37ac15e82f91bde 0xf3406481130c02 0x37946d987491bbe 0xa6c6f380d3019a)) (q (w 0x2a4e2058ddb085a 0x3346d983cd1bd9 0x10b414d8de701a6 0x377c269840b1bb6) (w 0x32b40f34a939526 0xe2408f4cad83ca 0x143400b81229b67 0x102c218842f1baa))) (q (q (w 0x102c6d984309bab 0x2a4e549879a9bb7 0x1c1419481ff0695 0x377e34a869f0e12) (w 0x97c6c5823f03cd 0x1f640b9887f11f6 0xa0c37782331036 0x12b424185f104fe)) (q (w 0x48c3638dd70e7e 0x62c34f873306e6 0x1a5436e83791b9e 0xea408180ff0712) (w 0x10c4217828b020a 0x2da2145c40b1036 0xea41b9828b0942 0xa2e205842f0862)))))) (q (q (q (q (q (w 0x3672102c2050e05 0xd046e447038426 0x25ac16d88770bd2 0x7940d487ad0f76) (w 0x10c41458017003a 0xa2e40d81050816 0xa2c6c5c0d50f59 0x18040898a9305f6)) (q (w 0x37262a68dce8517 0x375e50083cf1135 0x102c218844f1b65 0x363c1cb428b8516) (w 0x36ce26e84df0c22 0xa2e1458a931b15 0x2d9c6c5c373072d 0x84c11a8d9c9bcb))) (q (q (w 0xaa40f281e90506 0xe246f2801d12d6 0x10c424e84a3094a 0x206c3d680d5085e) (w 0x2a4c3d64de58816 0x379c06a8dd49bcf 0xa2e549828b1bca 0x90c6eb4a938f36)) (q (w 0x260a6ebca011032 0x19dc5c949838486 0x1e0c3c687950f26 0x379e66487849bcb) (w 0x26162d7835d1309 0x1bba647c67d191d 0x1b7c6ee4deb850e 0x37be37687290d9e)))) (q (q (q (w 0x37c607582e1115d 0x37ce2f882c31959 0x1cb436786e51bb9 0x120c6f74df58a6a) (w 0x37a405c8df50be2 0x1b5c2418df29bdf 0xd7c34f83970e5a 0xe241bc8def020e)) (q (w 0xf41d4840b06e6 0x1eea6f7c81b06ca 0x37ce3d687db063a 0x238e1b2837311c5) (w 0x102c2178def0861 0x1f646f887ba9bdf 0xdfc0d7889a9be3 0x2b7e19d8ade9bef))) (q (q (w 0x36ea6fcc3050be1 0x28a445f4dbb802e 0x37c43c34a299b36 0x37f60e985549bf7) (w 0x37fe3078ad505ad 0x7a416285c3071d 0x10ac009801903ca 0x206c01e8cf91036)) (q (w 0x170c5ea87d48b87 0x170e3e88a931bde 0x7a2565c0131595 0x37ea700c0130032) (w 0x170e54985c30c5a 0x79437182c51b91 0xf3c00980190e4a 0x128450088191b72))))) (q (q (q (q (w 0x2a4c2e187d90952 0x170e40d803d1bde 0x1f4429683df071d 0x22403180449b93) (w 0x372433e8a3d0ef2 0x79409c81a9001e 0x4c00c8e0104aa 0x5f427b8db90022)) (q (w 0x3243e887870fb6 0x170c51ec42b0936 0x27da2e1cdef1526 0x544675813b0a6e) (w 0x6cc32787d302ea 0x1f646fd861f0676 0x6a406487870fb6 0x1e4433a88a29b93))) (q (q (w 0x170a701c7950c3e 0xf3c2e245c38536 0xf434b4e05878e 0x382636b8cac9c0f) (w 0x1baa703ce071035 0x6c6db4e0b84be 0x36de205881b085a 0xa6c706cdef1526)) (q (w 0x35c69a45c38b86 0x383e54987869a6b 0xaa2708c5c30f59 0xe5a709c18b0426) (w 0x197c1e78e158c2e 0x8540f44e178cc2 0x24140a184209c33 0x73c10686230642)))) (q (q (q (w 0x16342ac82d1059e 0x15bc2c283850b8a 0x50e1b085370a82 0x1c4c1a8c35706a1) (w 0x50c2a085851c37 0x1f541bc87d30a6e 0xd8422487bb17c6 0xa9415181890646)) (q (w 0x108c70380b1050a 0x102c21784310936 0x238c1a188b68163 0x41c44a818b1052) (w 0xea440d803d0502 0x50e205842f0862 0x2c60a180b10fa1 0x1b7c45bc9ef1b9d))) (q (q (w 0x8d45f186eb0faa 0x17a414183230426 0xaa40f481e50fa2 0x63c00b8895054a) (w 0x10bc218849b0162 0x2c640d840b007a 0xd8c4718cf518cd 0x17c270ec0cf0816)) (q (w 0x12b42418e1f99ea 0x3874216838f074a 0x102c4388129008e 0xbd4608873f0192) (w 0x170c30082bd0502 0x170e708881b007a 0x383c70880b11a6a 0x18b440d803d1526))))))))) (q (q (q (q (q (q (q (q (w 0x37a600d8de88163 0x50e44a818f0285 0x38861c483791b9d 0x20a2711c343084d) (w 0x381a414c2810316 0x375a712c0cf01ae 0xa8c3ec84a1064a 0x63c0c58e07050a)) (q (w 0x102c21784310752 0x12841938dd69c4f 0xa9415482830fb2 0x10bc21883a91c4e) (w 0x28041964dd78816 0x1b7c37f8dcf0a9a 0x8d470986eb0d3a 0xaa40f281e90506))) (q (q (w 0xf40c78017054a 0x389e20584311036 0x206c01e8d351bad 0x50c2e187929baf) (w 0x2a4c70880b11bae 0xc9c1a286ea8b87 0x2240224e299032 0xa8471485c29c57)) (q (w 0x35c34c8e231052 0x375c14081070286 0x206c01e80b11c22 0x37ec3d640b19526) (w 0x1b841bf8dce8b87 0x1ad635a86b90df6 0x1bac6fb86df1b9d 0x1ad408546e183ca)))) (q (q (q (w 0x642168a670946 0xf46dc80130036 0x42e40d80b30816 0x1c94133876519f9) (w 0x385c1e786190de2 0x6cc25186610cbe 0x10b45338a97058a 0x6c00c8e0103ca)) (q (w 0x37bc0858db90026 0x2c4205881b1526 0x186417f865e8217 0x31e4383832c8d6b) (w 0xa8c1b986b5094a 0x63c0c58e07050a 0x381a6ebc40b085e 0x375c15282851c4e))) (q (q (w 0x375e40d803d1a6a 0xb14196821303c5 0x16742518d429bef 0x198470b81ab079e) (w 0x38a46fb8d0b11ba 0x1c0471188290542 0x35c60886990ece 0x375c14081070286)) (q (w 0x206c01e8a930216 0x222c3fb40b18162 0x29242bc880911f6 0x8fc2e4410b86c2) (w 0x28ea0a1c26103ce 0x42c3ec488b8b42 0x1bac1198143157a 0x12842f885770506))))) (q (q (q (q (w 0x238c1c287330906 0x1a7c1c4875906f2 0x63c0c5835f0d32 0xea424d840b0312) (w 0x1a5436e8e208217 0x102c01e84311baf 0x12841964df79036 0x8d434e86e10dfe)) (q (w 0x5c0f281e91c26 0xa9415482831bee 0x10bc21883a90216 0x42e40d840b007a) (w 0x12b439b83730dd9 0xde468446e18752 0x37ee2f88df786e6 0x381e1d486e10c62))) (q (q (w 0x1284708cdcd0fb1 0x1872709c40b1c0e 0x18761b98df70e4a 0xa8a710c7330be1) (w 0x10c408582851c26 0x2c46f7840b085e 0x99c13086ea8217 0x12a425087289c27)) (q (w 0x9961328e0a9c4f 0x353a705c4c70fa1 0xe246f44d4f864a 0xe441ca4de986f2) (w 0x42c5498e24872b 0x38a605986969c4b 0x6fa716c81b007a 0xdcc1bc83970dca)))) (q (q (q (w 0x6c51e842c837f 0x42c0588a931c5a 0x36fa085ce250816 0x10c41d488e30e66) (w 0xde42058281085e 0x23740ef838e9c4b 0x120c18287349c5b 0x38c60d581e29c5f)) (q (w 0x38ce06b818f1129 0x3896719869f1c49 0x1cd41d2830b1c59 0x1cfc2158483095a) (w 0x237411b81e6895b 0xe5c30d8c290356 0x12b4216838906c6 0xdcc140840b0316))) (q (q (w 0x84c1c481e8895b 0xc14717832d085a 0xa0420584ad0542 0x12b66f6842c860b) (w 0x17c41828e270c26 0x1c04205828119ea 0x38cc34c835f06e6 0xc1608381091c4a)) (q (w 0x17c2043c241010d 0x36e46f742418616 0x206c54980b1060a 0x17a431a430b8216) (w 0x10b45498a3c8c37 0xc146f7830b0036 0x102c08580b11036 0xc1643187d88217)))))) (q (q (q (q (q (w 0xa8a185cc530859 0x238c142861d1bf2 0x10c439ac40b1bee 0x12742518c791822) (w 0xc2c431c3730816 0x28f6205881b007a 0x102c51e84a50615 0x1ed251ec10b0162)) (q (w 0x37243dc87b717ca 0x36e4009801903ca 0x2a4c6dc8013149a 0x126c51e8def0856) (w 0x2c6058810b094a 0x2c60588a3d1c19 0x42e3d68ab50fb1 0x1f142c28353149d))) (q (q (w 0x1ede30f88370c92 0x28f633b86750fed 0x2e5239ac37b0e69 0x16d42d7839f11f6) (w 0x59c338813d07b6 0x1f141ad817502c6 0x187c3db86750f22 0xb7402181d6956b)) (q (w 0x19bc2fb85a90b42 0x27845244b958cda 0x27862bc88970646 0x29261b1837b11c5) (w 0x60c1ad8b9502cd 0x1f025cac4d10cfa 0xdc6ec4c539546 0x201c3db88089b73)))) (q (q (q (w 0x1edc4f087d88f6f 0x10bc218849b06c2 0x1ede55e84d10816 0x1e4c3e48b950ff5) (w 0x2e563ea8dcd101e 0x126c6e4ca490859 0x1f64268840b156a 0x33c3ed8b9509a6)) (q (w 0x1a0c3e847b78f6e 0xffc1fc8afa956b 0x1e1c0be852d106e 0x1f5455a8e0b0fa2) (w 0x13443db84d90fb2 0x17323dbc0b11526 0xeb46c34b958756 0x379c3ca4d878e76))) (q (q (w 0x314e62987fc9bcf 0x1504113c025044d 0x193c0ab85f31bdf 0x36d423f8d869c1b) (w 0xf945ca83969b0f 0x36d61d58a60972b 0x38963ed86770fa1 0x38b630f89970f75)) (q (w 0x16342688e2f8fb6 0x128c28587d91982 0x38de55187ba9c6b 0xe7c2c284cd1c19) (w 0x9641ed88fb041a 0x58c0b3813d0276 0x38b4333878702ea 0x1f6426887db1c6e))))) (q (q (q (q (w 0x10bc21680c906c2 0x384426b84d31c6a 0xa6c0588a930816 0x30fc1514e0d8f6e) (w 0x10bc6bf8430987f 0x136426e84df0816 0x29226bfce0d0162 0x3a708c0cf09ba)) (q (w 0x2cd45808e2d80c6 0xe7c3bc83fb0122 0x361c1d0825d04d2 0x4e4708842d0e76) (w 0x382c0be8255027a 0x134420587d10f0e 0x32426f84dd09b2 0x38340588a931afe))) (q (q (w 0x2f23dbc7d90f6e 0x136439a4b01820e 0x10c45b983a90dc2 0x387a370c40b085e) (w 0x102c14087358912 0x1d241e684e29aff 0x38466088d7f1c1b 0x384426e84df1bd9)) (q (w 0x30447064ded9822 0x384632b8c7a9c1b 0x387e16582c90366 0x10b423f8e0d089e) (w 0x2c43708c111bda 0x1edc2058281185e 0x31e41b1842c9bdb 0x1a646f684d719f6)))) (q (q (q (w 0x2c437080cf1822 0x102c1408c2f1c66 0xa1447146e18f6e 0x1edc70382a28f6f) (w 0x2dcc21784a9094a 0x1ede1bd840b0862 0x35c14e8db91bad 0xf3471348e3819e)) (q (w 0x35c6dc8dd78d32 0xa74471842d019e 0x2922471c7b70816 0x238c20580cf0e6a) (w 0xf3464e47358f6e 0x2c439a86e091c7 0x30441e683968e6b 0x10b423f84a906f6))) (q (q (w 0x1b8405887b70e6a 0x129470347358816 0x10bc2188b730546 0x375a3dbc40b0502) (w 0xa0461787b7019e 0x35fc3db4dd79c66 0x99471886ee9aff 0x18f40b7829f064a)) (q (w 0xe8c1d585191856 0x1d24140839709c6 0x375c2168d7f079a 0x1a7c34c8db30d8a) (w 0x1edc0678c110d22 0x38cc37080b11526 0x1cd42058281185e 0xde41c48ddc84cb))))))) (q (q (q (q (q (q (w 0x1fec7128c528dc3 0x1cd626884d709be 0x195632a858f1c41 0x1b5a3dbc21903d1) (w 0x1b8c37047198e32 0xd8c1bd87250dae 0x1a0c3e246e18036 0x2a4c2e146e38f82)) (q (w 0xc743ed45c384ca 0xc763d687bb0f0e 0x23bc549c5af1901 0x187c32688370ffe) (w 0x35fc41b87f69aff 0x14ea6bfc61f147a 0x200c40485370af2 0x41c5314d7f9afe))) (q (q (w 0x34961448d2514c7 0x1ccc692836506bd 0x5c0f24dd78816 0x3776651835f003a) (w 0x375e6ee81b31bad 0x137c1bd8725072e 0x10c41d48b7311c6 0x1ed26f6c40b085e)) (q (w 0x1ece3dc87b31806 0x32b23dcc013071d 0x1b4434a81b1006e 0x38862c281a69c1b) (w 0x1f4c64085ad073d 0x35fc3ed87d10986 0x1edc2e447b38f66 0x329c37587b31c26)))) (q (q (q (w 0x32b414381a90356 0x1a4439686cf0be2 0xe141c4835f0d32 0x138c23e848906f6) (w 0x102c70687410eba 0x293a2e4c36109a2 0x13442e48a630682 0xde43ed8e250036)) (q (w 0x12cc261839e8b93 0x17261e685c88f67 0x349439983630e49 0x137c26e840b1492) (w 0x38323dbcded0b92 0x293c1a08a630f72 0x327427183a50e82 0x11fc3ed8e2509a2))) (q (q (w 0x2c46f685c9085a 0x994316840b0b86 0x76c05883cd03b6 0x32a41d287b88b93) (w 0x137c26e837b0e76 0x37b4205842d0b92 0x2c4132862d0b86 0x8723a0c1db0516)) (q (w 0xcac1c781e103be 0xeb41d287070de2 0x387c0d58343075e 0x2d46518a630e76) (w 0x13741328ded0e82 0x170c21685c909be 0x2c4227840b0c5a 0x9942e187b703b6))))) (q (q (q (q (w 0x8760ed80b10c5a 0x328c1c08acb1951 0x2c46f6821d0366 0x18b42e1828b04ca) (w 0x8e42cf421d83b6 0x2922195c5c50b9a 0x76c058821d09a6 0x172655885f08703)) (q (w 0xd8c6fb82410c39 0x102c1c080b514c6 0x134c26c862d0b86 0x9060ed80b1043a) (w 0xe066518acb01b1 0x6cc6538adf0f59 0x1d9435583810c3b 0x142c25187250dda))) (q (q (w 0x102c120842d0936 0x18b42e1828b04ca 0x87426984d909ae 0x3772120c1db0162) (w 0xdec63c87650c3a 0x126c28584a30e4a 0x102c120842f0862 0x135c31685c304ca)) (q (w 0x2c410e84d309b2 0x1724531421d83b6 0x37741af81ab016a 0x1cac1bd87110036) (w 0x136426b839719f6 0x2c4205836309a6 0x135c13286e103b6 0x9060ed80b109a6)))) (q (q (q (w 0x1f622e4c2190325 0x874205824117ae 0x17c418086e88483 0x172436786d50a6a) (w 0x1b842448d6d1b8e 0x36e4002801b0b86 0x76c0588265079a 0xe246fa45c98816)) (q (w 0x102c6f480b50be2 0x122400d81db04ca 0x76c13280b10dc2 0x76c05883cd0b92) (w 0x3646e886aa8b93 0x327206cc0050002 0x2d41e68df716ee 0xf3437d461d9952))) (q (q (w 0x4c00c8dcf0dba 0x173206cc0d90c3a 0x18762e2859f04c2 0x10b423f84a901b1) (w 0x99420585c30b92 0x9040ed80b10516 0xd2c17f863881b3 0x12242f8872d0e22)) (q (w 0x86c60245c3993a 0x170c26e88c71212 0x2d46518a630356 0x102c1e6837b1952) (w 0x76c14582650162 0x6c21580d90482 0x2d61b1821d0fb2 0x11fc64e84a90fb1)))))) (q (q (q (q (q (w 0x19741338cfc8b87 0xa1c15f8e01198a 0x1d9469285f11952 0x1c9439581b10356) (w 0x12a471386b10702 0x9942058db30c22 0x76c058847f0516 0x76c05885c30fb2)) (q (w 0x2d42168241043a 0x2c41e6840b01b2 0x185454540b583b6 0x2d61bc80b481b3) (w 0x76c132828b0639 0xd5c5b081e48483 0x4a40c48959008e 0x5f407588f3056a))) (q (q (w 0xb8412084d90fa2 0x1e1c05887bb051a 0x76c13287ad0516 0x12a45b988e28483) (w 0x1f6405a842f094a 0x102c0ed80b1043a 0x36cc3928dd684cb 0x12a41bd826509be)) (q (w 0x904217843116e6 0x76c058840b0fb2 0x79a058c0b5043a 0x8ec52040b58066) (w 0x2d8c3c3421d847e 0x30ba132c7ad0483 0xf2453e428b8502 0xa2c60842bf993a)))) (q (q (q (w 0xadc50a863c8703 0x6745a445c38646 0x6642be853c8b93 0x1b560678a488d63) (w 0x150a131c26302dd 0xaea370c1990afa 0x2c7415c45c38b86 0x14fc2a185fb0ade)) (q (w 0x1f64064842d06c2 0x994058879b033a 0x170a374c84b0816 0x241a2e1c85b033a) (w 0x98c375474186b6 0x1b543d642638d92 0x134c5eb83610b86 0x1f64058879b0816))) (q (q (w 0xc3c19f46d58192 0x21409c8163029a 0x1b40378067001e 0x17240ba8cbb0252) (w 0x1f4433e80c909a2 0x32722e4c3610dc2 0x18ea3dbc48906ea 0x18ee1508cf10432)) (q (w 0xc9c37582331495 0x1f4c3db863b064a 0xa2c34c83631352 0x226443e80cf0502) (w 0xd8400d86e10b92 0x1e6c268840b085a 0x19f408987d90162 0x1ba436a87d10faa))))) (q (q (q (q (w 0x20ac0b345c98fb6 0x31dc1ad88791736 0x122431782be8c77 0x33c415fccf50be2) (w 0x1eec140828b1856 0x33c26883630c76 0xd842e187ad10e2 0x3242e4840b085a)) (q (w 0x1b54058879b0fb2 0x138a244c6e90fb6 0xa0415f83910726 0x102c1458c110e92) (w 0xa041458c2b19e2 0x1eb4067848910fa 0x172421683610b86 0x1e6c20580c90daa))) (q (q (w 0x1ba408987d90162 0xcec5c142bf9096 0x212c0668dc88913 0x170e205878709a6) (w 0x170c71288c10fa1 0x1f6c30f840b04ca 0x274455e45c3857e 0x2b6c5938a4a8b93)) (q (w 0x27443ea46d58c3e 0x5ec3bc85c90daa 0x32ac3ed862d02d6 0x172628486010892) (w 0xa2c256cc110959 0x1eb40ba863b0f76 0x102c21180c90b92 0x212c3ed80b10f36)))) (q (q (q (w 0xa2c256842e8b93 0x134c2e4889910fa 0x1344058840b09ae 0x12b62e18113057e) (w 0x25841cf83b50c91 0x187c1ae8c15178e 0x21c4296886911f6 0xed63e884d11c16)) (q (w 0x1f6a2e4c5851111 0xafc71285c3076a 0x3543c242bf895a 0x1dc01743b58f56) (w 0x12b60ba863a805f 0x383a2e1c5e90541 0x6f236ac2e105be 0x3543d846e98a96))) (q (q (w 0x170c31c47ab8f1a 0x1ec619d8b848b87 0x1ede477835d149d 0x2df23dcc5b502cd) (w 0x3543da482b86ba 0xd74659485b8f22 0x241e03f800e90e3 0x54409d8139041a)) (q (w 0x20ac52549a982ae 0x21a647d886893a3 0x2ada256c2e50959 0x4140698121006e) (w 0x293250ac7bb0f0e 0x11fc50a4a7d8026 0x135c251850d094a 0x2e143cd4a15857e)))))))) (q (q (q (q (q (q (q (w 0x1f640648a8b8676 0xafc25280b1142a 0x2ac66ea8786942b 0x2ade07581751955) (w 0x3ac54547a78f4e 0x285455887a71517 0x2c430084490846 0x1e9e15f84a50a12)) (q (w 0xcec50ac19d1281 0x1e9c36a8a449563 0x238e23f88e28f4f 0x2b6e3ec82bf0952) (w 0x34c0668dbd0b3d 0x361c218874d0472 0xea43a187490b8a 0xf3439d84e3074a))) (q (q (w 0x37943278a3d0ade 0x126c205833b1146 0x18b43d382bf08fe 0x1d0e3d38adb0c3e) (w 0x32742548a8b0fb1 0x1e9c15f847f0162 0x2f023a1c3cd0e86 0x28f61b087a7833a)) (q (w 0x2923a1c7430f59 0x19dc43440a5811e 0x2b6e0e485b490d3 0x2b7e15f84a50fa1) (w 0x2c7613882770419 0xa6c1da8dd50f09 0x298c6c18b00876b 0xa94218801d0d32)))) (q (q (q (w 0x102c14582810702 0x16346604b018d86 0x187c33a86710f22 0x2c9e3c98aa306b6) (w 0xed428584d101aa 0x33ec26b8c791602 0x1d0c15f847f0946 0x13446ea8b269693)) (q (w 0x2c041da8b4909ae 0x142c2518cfb18f2 0x1d0c15f847f09ae 0x2c9e0828dda876b) (w 0xea423f87350e75 0x1eac593840b0862 0xa6c15f83b50f1a 0x26a21dacadf0e86))) (q (q (w 0x18ec3cd473591f6 0x83231dc87b02ea 0x54403d89a98276 0x1eea5a4c8fb02ae) (w 0x31e425187291602 0x1d0c15f847f09ae 0x3c1ad88a096c3 0x18ec06f80e90f36)) (q (w 0x2b6c338463b90f6 0xd6c33a887702ce 0x187c5518adb82ea 0x18ec5b04aa385ca) (w 0x128c3948b010162 0xafc23f84d718f2 0x18ee3a184d1076a 0xb9430f8adb18a5))))) (q (q (q (q (w 0x1e7c1da84d10f82 0x2b7c31d87fb0162 0x1d246088430876b 0x11fc64e84e30752) (w 0x1cfc580873889c7 0xa2c23f84e3072a 0x18ec1da83958816 0xed63a182bf15be)) (q (w 0xaa4271c1890a85 0x1f542e2856f0c66 0x11fc64e83d10792 0xd840bc8c8f0a12) (w 0x108c3c380d50862 0x1344300840b0892 0x12a41da87430936 0x3546e943c9857e))) (q (q (w 0x18ee1da85090e86 0xf2431d8de70f25 0x228446843c9876a 0x1eec3cd835b095a) (w 0x30343e944ad90f6 0x1344256463b86f2 0x1e6a1e4c3c90162 0x142447144ad8162)) (q (w 0x1ce61da82bf0952 0xe52374c6e90be1 0xed428482bf0e72 0x2fc215fc7430792) (w 0x3034401439581d6 0xafe15f87da876b 0x1f221e4c3a90861 0x1b543dd4739948a)))) (q (q (q (w 0xf46b786968dab 0x2cc21685150036 0x1a5e205881b1096 0x383c39c8ab10f75) (w 0x1a5e34b87ad094a 0x1a5c36ac6d50f59 0x102c1324697857e 0x7464d42658536)) (q (w 0x9fc0e4896b0fa6 0x10c43dd887f10ee 0x1e1c06a881b0206 0x128c24e8e0f0816) (w 0x1ce615f869704ca 0x35407f8a490861 0x127439c887d1036 0xafc058840b04ca))) (q (q (w 0x102c18542658d2e 0x102c6db842e8617 0x10ac53e8cf88d2f 0x1ce452488aa8e73) (w 0x127425287931c06 0x41c3c186970936 0x994604881b0212 0x12944314697857e)) (q (w 0x42434b830b0e73 0x99615f82651036 0x32428a816b1845 0x180422484231096) (w 0x44c058887d0a12 0x1f542c088488d2f 0xfd43bc473f9576 0x1d0e0b581810a2e)))))) (q (q (q (q (q (w 0x193c114822303e5 0x3a406f800f038e 0x34320f9c33d0252 0x1b4033800f08e6) (w 0x1d0439f874303e6 0x142430084490846 0x1e6c3ec87bb0c3e 0x21f434b849b094a)) (q (w 0xe7a0f9c1130162 0xc2a34bc4fd0a0a 0x2c4545430b857e 0x1eb414587388e7f) (w 0x7cc25287d90e7e 0x7ce132830b057e 0x9960e180930089 0x2372185cceb0c9d))) (q (q (w 0x8943284739837a 0x1d0615f881a8e7f 0x1e1c3d6828d10fd 0x1d2636a87410f76) (w 0xafc3a48c090f0d 0x12b41ca87ba8e93 0x28f451743958f5a 0x21de205842d10c7)) (q (w 0x95400880671159 0x10c40648cb70252 0x102c1bc87d3147a 0x21fe0be84f70936) (w 0x1d0212ac13904a9 0x226443b87d110fe 0x1d241ca84ad0162 0x9921cac7ad03e6)))) (q (q (q (w 0x1284703426580ce 0x1d06151842f0862 0x24623a4c1f30fa1 0x1e6a43fc4f309d2) (w 0x238e05887bb0c76 0x10b45248cf51865 0xa2c34c83731c4e 0x33c20588e30502)) (q (w 0x1f6248cc39501ae 0x21a251ec7bb1992 0x1f4c27b8e0b1526 0x7cc48c83790fb2) (w 0xa043a049198e92 0xe540f9840b11c6 0x85c54841f39232 0x22541518431003a))) (q (q (w 0xa04145881b020e 0x102c48c81f3147a 0x1d241ca82bf0162 0xafe713842c83e7) (w 0x172a0f9c1f30fb5 0xa345f443958b26 0x23ec509820c8b27 0x1d262fd87528e83)) (q (w 0x8ec0de491997d2 0x28f66518a631427 0xe5a522c4a11bf5 0x29a46668b67078e) (w 0x136408a80d30a2e 0x136440d878714fb 0x22bc3ec4a8b83e6 0x2da43c348af8f76))))) (q (q (q (q (w 0xea426c837306ca 0x2a2c217849d0862 0x1f4a545c1f30816 0x3340698dbd0b26) (w 0x12b43c387bb1b66 0x2ebc617459383e6 0x1e1c06680d306be 0x12b406485931b66)) (q (w 0x71c16c459383e6 0x2fc407180f5001e 0x1e1c59387bb051a 0x164e3d684ad0b26) (w 0x2c9c06680d3192d 0x36cc05888871527 0x2a4c3c14ab183e6 0x164c36a8db31562))) (q (q (w 0x12243ec459383e6 0xd5c16d44898192 0x1c9c3c1c8ef0382 0x3c05f81628e4f) (w 0x24fc0ca83511142 0x5e419d828d1282 0x1f6459387bb0e4e 0x12b424487d10f0e)) (q (w 0x1eb42c984d11516 0x2141fd80ac8913 0x1ba2549c19503de 0xb241658657068a) (w 0xae44268a928dd3 0xe7c04a86e904fe 0x1a541cb86dd0742 0x2136007803106be)))) (q (q (q (w 0x25c164834102cd 0xae41cf820d04fe 0x21340cd808100fe 0x54409d813d0272) (w 0xcec705817902ae 0x1f6406480cd01a6 0x221c0828b270fa2 0x137426880b10816)) (q (w 0x1b543d681f309be 0x2a2c25685930912 0x17c42a387328103 0x66e308865b060e) (w 0xc1e32d83cf1305 0x66c18381071491 0x10c432d83cf0e4a 0x212c40d84a90942))) (q (q (w 0x7cc20586111032 0x20641a08d768337 0x30243dd80c9115e 0x2fc190820c860f) (w 0x228416d800f0382 0x24fc0ca835119ba 0x1e0c393828d1282 0x1eec183819b0fb2)) (q (w 0x7cc3c38c090daa 0x2063d68081095a 0x954007806d0251 0xc8c463849b18aa) (w 0x1f440be84d1170a 0x2fe07581f309b2 0x5f462a833b102d 0x1f640f984d90fa2))))))) (q (q (q (q (q (q (w 0x226425680eb017e 0x2fe3d680810162 0x2ada183c49b112d 0x5f430084490846) (w 0x1672244c081095a 0x1d941c7877907e6 0x11c03783790486 0x4a41b98a010e4a)) (q (w 0x21dc6c784a10856 0x2fc30888190336 0x204058889903e6 0x1f6205fc489095a) (w 0x12b404080bf0f62 0x102c43184308103 0x1eb425680810192 0x2fe11f81bc8103))) (q (q (w 0xd7a0cdc3651a01 0xae2244c0cd01a6 0x165c32e44ad92b2 0x1b561d2838e8b27) (w 0x1c9e20586111489 0x1cd23c1c72d18cd 0x14b239ac1c50396 0x205e34187b187f2)) (q (w 0x21361a889350419 0x1c9a431c6830fb1 0x1eea393ca49050a 0x165c2e3463b8c76) (w 0xd4447d830a90ef 0x17cc2fd82dd06ae 0x35c34c8e268617 0x2286218842d019e)))) (q (q (q (w 0x2602457c7830e75 0x8a410649418dce 0x1c4414183469303 0x228425087269307) (w 0x102c1b986111b1e 0x228610b81908e4f 0x1ba416486e51c21 0xa04205844f06f2)) (q (w 0x204471828b0162 0xa0445746e983e6 0x237405f8660915f 0x28c1098d94817f) (w 0xd141a180870dd6 0xebc1c78061017e 0x1b740b888af074a 0x1a5435486c90d4a))) (q (q (w 0x35c1c086990d22 0xdcc14080b10862 0xa2c0f9872706f2 0x20440d81070816) (w 0xd7c3c1406191c6 0xde403083650336 0xa2c14081f306e6 0x20440d81070816)) (q (w 0x2c04394406191c6 0x18463c84a3093a 0x238c0408c0906e6 0x387421740618dd2) (w 0xa2c1408061085a 0x238c04081f30816 0x4c00d8a4c80c3 0x21e53e881a8103))))) (q (q (q (q (w 0x90c051c21b1505 0x2fe03087d68163 0x10ba0b8c49b1095 0x6644b941f3894a) (w 0xe062d285528517 0x28321d7c4f5073d 0xcec50446a5808e 0x1ba62c2820c8d53)) (q (w 0x832393c24902cd 0x23bc5fe8a1d12e6 0x1e0e0fc81fd048e 0x31f23dbc7b70575) (w 0x16bc2a848af894a 0x1b4033800e91c7 0x234e469853c9413 0x14fc522c94f0a79))) (q (q (w 0x3ac4ac82ba9493 0x7f40fc824714fb 0x2a2e0ce80731412 0x1e0e504819d0f05) (w 0xe5a43bca9510ed 0x254429e4a098912 0x14dc3d386070bae 0xac4a745d7833a)) (q (w 0x28ba4a7c53f0a7a 0x11d434084230bae 0x1124211860b1166 0x7d22ebca8b017e) (w 0x15444778aa5049a 0x8324a8ca210576 0xad415d828f032a 0x3442549c9591517)))) (q (q (q (w 0x102c2164ab18ae2 0x163453d4ab7894a 0x175e2eb87ac9577 0x30c256dc4710c19) (w 0x32fc66a4adf820a 0x16ce2d986709603 0x1842eb82ed0fad 0x2d8633d86048baf)) (q (w 0xe3a5bbc37111d1 0x175c3d64b7d8236 0x2c1e5838a4a8baf 0x32023c1c0730f05) (w 0x14dc5d44b838b5a 0xbae17587829737 0x1e0e10689450701 0x47a5d7c5f30c46))) (q (q (w 0x16342ab4bc7809a 0x59c2da867097af 0x336433382da8b6b 0xbc45054bf18392) (w 0x2ff600e88bc9417 0x150a60ac35119fd 0x10845ba497592ea 0x30c09e81391847)) (q (w 0x198c333817502c6 0x4b2619ca3b0cca 0x5f40368067119e 0x2fc3e8847110e6) (w 0x214603081db10a2 0x21ce25484a11135 0x1b3c0c8801d0861 0x25241a288cf8d3a)))))) (q (q (q (q (q (w 0x209419283271a0a 0xb9c48c8a2e98a7 0x315462987ba98ab 0x19ec3c387db01aa) (w 0x175c0ed840b017e 0x202a428c8510fa2 0x2146030885110ae 0xb2c629c23b1511)) (q (w 0x15d263bcd0518cf 0xf469a4c7d9aaa 0x175c15e84a51096 0x320445787ba9903) (w 0x102c5b187db1862 0x21443ec84a50bae 0x323e1f78cb49903 0x1f4a5f8cbf1145d))) (q (q (w 0x112421183791866 0x1e1c5f885d70536 0x32040ed80611102 0x102c3ec84a516c6) (w 0xdc2428c8510bae 0xd5449a4bf187fe 0x30ce1ab82dc926b 0x3512640c3231049)) (q (w 0xb9c48c4c9786c2 0x2fc4288c5a9937 0x220456d8786993b 0x2fc42881db00c2) (w 0x2eb627b8bac95b7 0x233a653c13d029d 0x252468282cb0476 0x4144128325064e)))) (q (q (q (w 0x102c64e87bb0502 0x175c56d80d503b6 0x22bc3ed48cf8fb2 0x184440860695b7) (w 0x2d8c05f885103b6 0x175c20587d1094a 0x33ea428c7d9119e 0xfe42dc48cf8dbe)) (q (w 0xfd61fa85ca96c7 0x81619683450409 0x55a434c4c710d1 0xe041064c9d8646) (w 0xd4416e85fb0526 0x32ce10b8d9c9957 0x16144ba4cb585fe 0x215405f49758332))) (q (q (w 0x13644304cb790a2 0x32dc428862d017e 0x31543dd4cc59036 0x31e46a14c55817e) (w 0x175c65b8c1106e6 0x331433f87d50212 0x332605f885118aa 0x10bc24e83730335)) (q (w 0x41c664840b0862 0x315465b8cc50212 0x2fc428862d10c2 0x1cee1f4873a817f) (w 0x1932304c2e70c11 0x30c4da485191f6 0x31561a08d04936b 0x182205fc0bf0c0d))))) (q (q (q (q (w 0x3154336460988ea 0x315630f881b09a2 0x6f257fcaff0aa1 0x6a42aa4cb79a5a) (w 0x14dc664c2cb198b 0x33d61bc87d319bb 0xa0430081db17e6 0x175c05f82e70f76)) (q (w 0x175e0c78828817f 0x16c41ec83db0631 0x16dc12989f29053 0x20a445d8c0b19fb) (w 0xa6c51d8605024e 0x1f4c05f82bd0ca6 0xc8c1834cff8c0e 0x1e1c1bc8cfe860f))) (q (q (w 0x34061f88a2299ff 0x33fc3c389d90f75 0x33fe28288de93b3 0x19b4686c3411a15) (w 0x33fc2d683d90fa6 0x1e6c30f82e90f76 0x293a67fc8bb017e 0x19ae30f866b07b2)) (q (w 0x187c3268cff1161 0x23ec4c28a2e9163 0xc5c2ff48b19162 0x834246848f0cda) (w 0x29d43268585073e 0x123647d861f1112 0x29d62058a790c99 0x27643c388b10fb5)))) (q (q (q (w 0x22c44d987869163 0x5d44148cfc9163 0x25ca4ecca3b1367 0x213409c858512d2) (w 0x16c41ed83d91126 0x27645ae8cfd0a6e 0x1e1c1bc87d31476 0x22c433f862d10be)) (q (w 0x1e1c33f87d50e86 0x22c4430885509b2 0x5b402c47438c5a 0x1124211891480b3) (w 0x14f426189649127 0x22c62bc8c0b16b6 0x373c0f486df1c25 0x15144b58283122b))) (q (q (w 0x17c40d81031812 0x25240ef811e9037 0x35408282810596 0x25ac1418e1283bf) (w 0x41462a496983d2 0x1d0c0ef879a93b3 0x27bc3e941df817e 0x5c606a817094f3)) (q (w 0x83416e81cf14f1 0x302c2c287d506a2 0x183c31181710ca2 0x29d426c829b0bee) (w 0x35405f81df0f76 0xf4c59b4a758e86 0x59c0af82470a0e 0x23ec1ab808f05ba)))))))))) (q (q (q (q (w 0x1f54496877914e2 0x17dc31086451816 0x194c284829b0892 0x8cc47d464589b2) (w 0x1f4c12e8a2a966f 0xf641e98a3b0156 0x57c0a4813d073e 0x29c447d808f02ce)) (q (w 0x160c49683510ef2 0x19243ea856f0b0a 0x29d432281711816 0x13640ef87bb0536) (w 0x22da1e9c743017e 0x25a44b586df0bd2 0x2d9c1b98c788c8b 0x10c41c48645031e))) (q (q (w 0x30c408180d5085e 0x19fc3ea840b09b2 0x2fc3a1879b07a6 0xd6433543d383be) (w 0xc1450b88bb11f6 0xc1630f862d0faa 0x28ec2d685af0919 0x22ec32443598a6e)) (q (w 0x38dc28286970b06 0xf4c43087db0c3e 0x343a0efc62d03be 0x243440d43d380be) (w 0x10c41b087d50a6e 0x1e6c14d8e0b1816 0x1d0c06a80bf03be 0xf4c2278a2f0816)))) (q (q (q (w 0x77e05f87430f36 0x1d0c043c4d9010d 0x16c45798552891b 0xe7c02f83790fa6) (w 0x624114820d0b06 0x257c32885f30c46 0x1e6c3e88e0b1182 0x320c19d80c9017e)) (q (w 0x12340ef87ad0e86 0x2fc3cd8743190e 0xd44477894c817f 0x1eec1718971049e) (w 0x1d0c05f824f820a 0x22ea05fc1df0f5a 0x12366048e370a0a 0xd7447785c91495))) (w 0x5c9949e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(23,7231862348606625349765),(44,436871705521192977),(48,66527433515093),(56,92369178460297),(57,99517144965267),(64,508963939007242245),(67,4685909891720541315093),(76,113260906021007),(81,490925898380771374),(82,6494042131851214160008),(88,4095668111361614233652),(90,3837138962656239214599),(91,1751951388109856789),(95,77380587629303697397964885),(97,100067639189659),(108,563003834994483255),(110,3099287203109908037636),(119,824258249557745797),(133,6567824606745649446964),(151,972885833756647557),(161,34156139369251540314693640),(184,995343352109375513),(205,3320796782121629925382),(223,27204041017101243474305030),(234,1040455770951712902),(236,1035932930072174726),(239,9335173954784692183093),(249,563003285440184340),(258,38387969849055071787474988),(270,69827377356839),(275,98967322140813),(286,30239925592079),(288,684597726600118325),(295,9335173997115889360919),(298,8191345248616261517459),(305,119687825367244666030006296),(306,96218610081927),(325,139103388934313),(351,14610384303066133938244),(362,1040432681274720431),(373,139100369002649),(386,1153061709319430256),(387,1153060609001758781),(389,76472933903327293913432212),(396,9371945888628964851854),(398,69272856854552),(399,124258908332187),(405,906210194089666828644727259214),(420,174830805049398),(422,1148540514956067020),(423,4648863265240792809516),(424,12819292332),(425,140200551833772),(428,1153061709319971047),(431,224851335888900),(448,1085494518957334694),(458,4169432591649823129647),(459,224306412503116),(471,123710025187532),(474,1144014922008477798),(484,418881500093194260),(485,572024229395554336),(489,382835108136296470),(491,999914030134444192),(494,1085494518219399313),(498,1837530776884428881),(506,4169459613798484017169),(507,33853465129440271045066768),(512,123709689569425),(514,72846082459336082153635976),(522,14351972260597132320786),(531,69825297104955),(542,1017932827092877461),(556,14497276117),(578,3542193743102302847003),(579,14757823148216879308818),(580,1842018978516606982),(582,633902378470162981855806791705),(598,815249400767217812),(603,1153060609002791125),(610,15101305038),(625,15839297573),(626,4649007398023202455628),(666,26106183779),(713,572024230469156911),(729,9408965499558397722799),(730,77078245453459833969164448),(737,563000534983155748),(740,1153061709319749813),(747,314454301432251563378183651334),(748,1153054011731747021),(752,9445881516149381390512),(772,633900564011490943317128323224),(781,68726725247027),(782,7423673909982550660257605707481129),(797,11342110774),(803,636377652609971868687901425812),(810,122106193763040056035655730),(840,213856219611140),(841,4612122915425703338009),(842,216055242866692),(843,17114587340),(844,218254266122244),(845,50583239548948),(846,213858904293420),(847,222652312633348),(848,945855437886095507),(849,81919790981188),(850,617055278336606225),(851,3350797),(852,1139511872942538905),(854,3252501),(855,14967038078),(856,132506319167657),(857,3186967),(858,69825297096763),(859,3252503),(861,3350807),(864,3318043),(865,3350811),(869,3318049),(870,3350817),(872,3219749),(873,3252517),(874,468425493705162760),(876,3350821),(877,3186983),(879,3252519),(880,132504305901737),(881,9482765964655509372982),(882,3350823),(883,216057927548972),(884,139104127238318),(885,217707194990636),(886,213861052039244),(887,222105241501740),(888,224854020571180),(892,3350833),(893,216060075294796),(894,220458121805900),(897,558479892791304238),(899,3350845),(904,3350847),(905,1040435979876753580),(907,3252549),(908,2662693),(909,3187015),(911,3252551),(912,3318087),(914,222657145061452),(915,999896435800670350),(916,217709342736460),(917,26643054691),(918,27381252195),(919,26374619235),(920,382819713698390024),(921,27112816739),(922,76473081477272187075559572),(924,727939572995847766944275300358),(925,37480869804610860333277262),(926,3318109),(927,9445872506202152607909),(928,9335043388884110278804),(929,9335173954784692183064),(930,3318111),(931,62126970707985),(932,127005875396777),(933,3187055),(934,3285359),(935,65289853454961072554352700),(936,18135842856281025699545094),(937,127008761110697),(941,140202833862860),(944,9445872513899875238061),(945,1148519072331612332),(948,1787980734951243780),(949,9408924968811891458255),(950,66498890031610683836121220),(951,4169432557562009690129),(952,127002116857918),(953,83572547723273),(954,756683904383131668),(961,8892371099299224060073),(976,126455112474729),(979,127006747828393),(981,8264952076524132671509),(983,84122639433780),(984,77380144799411771899764896),(985,139103322218702),(987,633902378470167534939766292628),(988,8855513642150263242912),(1032,1139548160517644476),(1033,1139548160517644349),(1034,104465954169013),(1035,76473450434700800018735264),(1036,69827377741886),(1038,779213455983067284),(1039,563009333223923780),(1040,69825297276990),(1041,382838957232504857),(1042,382838957366747161),(1043,923346238124015764),(1044,9372022476762879803552),(1045,1153061707238989984),(1046,130857387319462),(1047,391843406298685460),(1048,572024230469492798),(1049,7859263343236157448361),(1050,1153061708313116883),(1051,1153060609606951132),(1052,1153060609002799323),(1053,17593863946257),(1054,572017629976780822),(1055,15101321420),(1056,423386197889835033),(1057,117107988676740),(1058,1130524467246309524),(1059,34088551882774),(1060,1153061709319864540),(1061,50583374045204),(1062,999899734268543136),(1063,136901614051368),(1064,1153060609606779054),(1065,1148557009912430812),(1066,141304224751712),(1067,141303955292256),(1068,1013428675763445896),(1069,8855247886883912065045),(1070,8302025742199402438809),(1071,141304358969468),(1072,141303955308668),(1073,141303419248764),(1074,120954735788144),(1075,192970331111500),(1076,140204712927406),(1077,1013428673683030152),(1078,140200551858348),(1079,140204713124056),(1080,1148555359436914863),(1081,37782363340203724858834988),(1082,141295700902008),(1083,4686022496006420889647),(1084,140200082071730),(1085,101715093667880),(1086,101708449775640),(1087,1148557009107034335),(1088,101712878960664),(1089,136904298914002),(1090,572017632124526614),(1091,101716972601368),(1092,1153061709319864508),(1093,17114734823),(1094,9298240001319292731525),(1095,104463940657294),(1096,3172948079714691497988),(1097,9445854485202009251925),(1098,30240126828564),(1099,1153060609002799292),(1100,101715093651496),(1101,3320765255823988736044),(1102,101167352135743),(1103,1013430876867567764),(1104,1315084628981489668),(1105,1153060609606779061),(1106,1139529467276443796),(1107,14832804046),(1108,105015844151461),(1109,47834460618772),(1110,10402971780),(1111,4686035998007800537143),(1112,5132066196709740782116241000530088),(1113,140754199945385),(1114,15101264087),(1116,116010826260646),(1117,16980353230),(1118,382843355748802580),(1119,572019281996005438),(1121,9445872508950126370985),(1122,15167946861),(1123,69827377725500),(1124,15168315597),(1125,1080988170416955598),(1126,8117549295912521187534),(1127,1328615222764298316),(1128,10268876934),(1129,9298240001318218727588),(1130,1017933926738911410),(1131,45633759518740),(1132,33854018585810625662386222),(1133,121502545199184),(1134,34088551882790),(1135,1153061709319880926),(1136,88517196365904),(1137,140203236540591),(1138,31131979875570177766735876),(1139,3320792278522472734724),(1140,1135039062660972740),(1141,76171182140342292813521032),(1142,76776087722471079198212251),(1143,139100905971886),(1144,32989040255012),(1145,828762948898160788),(1146,1126021967399051474),(1147,16980336855),(1148,139103389196452),(1149,16980091054),(1150,1017903684128817244),(1151,130300517498972),(1152,101167352160404),(1153,12147925126),(1154,1126024165750956215),(1155,95117554851974),(1156,69827377856604),(1157,62128917299292),(1158,15168208933),(1159,54431530385428),(1160,1139534965237235890),(1161,140754468585646),(1162,2292169807570558582705734958514182),(1163,69822679752751),(1164,127005942538409),(1165,90713266470932),(1166,62128917299232),(1167,62128917282848),(1168,1153054011731607725),(1169,1148554810352132309),(1170,833265998501306502),(1171,140204578291884),(1172,30240126844950),(1173,508933148923707417),(1174,508960090515251217),(1175,414377898519330841),(1176,108308070047764),(1177,1017903684128571477),(1178,140202632241312),(1179,8707881120222623891621),(1180,563017029805252677),(1181,4132561614353581309996),(1182,855785096552497324),(1183,846777897163571333),(1184,283758665985802284),(1185,6936804533563104067718),(1186,1040433780048076967),(1187,131404458352762),(1188,382836208453320729),(1189,414377899526103065),(1191,124259042361493),(1192,76473081315149197694238868),(1193,32989040254996),(1194,4058752127206357917734),(1195,563009333223923732),(1196,12685058222),(1197,68725651431484),(1198,563000536661000252),(1200,140202498285778),(1201,124258572673188),(1202,116561924366501),(1203,382843355278901268),(1205,382835108740366361),(1206,8707709976289488437393),(1207,8117414157133011886213),(1208,136901949841589),(1209,139103388934308),(1210,9334831716947005685780),(1211,69825297104947),(1212,436895898602676292),(1213,122602056810528),(1214,563003286044188704),(1215,247715573369208839),(1216,130304611565733),(1217,15089720408761308700718),(1218,1153061709319823535),(1219,105007051751446),(1220,238708374114467845),(1221,9335025395928628052116),(1222,123709958054101),(1223,136904097587413),(1224,99516876472454),(1225,124259109470341),(1226,108312969494662),(1227,1148555359906676919),(1228,990895282853150867),(1229,7674638263316085088398),(1230,563000534983155732),(1231,72845455256526777146785932),(1232,53332622385169),(1233,990910679572709509),(1234,1126024165952250003),(1235,14295687315),(1236,11678351515),(1237,127005875298344),(1238,127004800630824),(1239,136901614051380),(1240,136903694426164),(1241,9372026984762164297881),(1242,619038331995242667016002633883),(1243,136903627571353),(1244,136903627563161),(1245,8338811084021038366728),(1246,136903493345433),(1247,1062973768954380456),(1248,9335070427524841701544),(1249,990912327162527892),(1250,104464343261326),(1251,122058542620814),(1252,136903493230745),(1253,563017031214342189),(1254,1135011022027194523),(1255,563012082338537504),(1256,1153061707238965408),(1257,563003285440167968),(1258,136903694655641),(1259,828761849185075333),(1260,633902378469559494555789074457),(1261,140754200207513),(1262,1062973771102126277),(1263,140754200305817),(1264,77380587593326033843429396),(1265,124258572869796),(1266,76171182090802696644034728),(1267,990910679572709445),(1268,972895731307806868),(1269,136903627808952),(1270,7674638264415596716168),(1271,572024230469492830),(1272,136905372737720),(1273,1892518),(1274,8117414164280642797713),(1275,9408879933363091505318),(1276,14497276051),(1277,1153061709118447806),(1278,8117414164280978440340),(1279,130857387352239),(1280,69827377872990),(1281,9445746394417134698656),(1282,77380144799408473029337248),(1283,972894630654935133),(1284,27203967239144241109311494),(1285,136904298537113),(1286,508963937061052424),(1287,3136320334185749331972),(1288,1126004373065261234),(1289,10847144917140509089798),(1290,103366375415977),(1291,1153060609606951100),(1292,572025879736934494),(1293,1153061708313157822),(1294,1022420481855627428),(1295,108308875313160),(1296,1022418282630906004),(1297,468418346275381265),(1298,999903582626250897),(1299,1148541614534877394),(1300,55617339782623201795563614),(1301,4685981960860727042096),(1302,123705863905296),(1303,1884247),(1304,999900284628361376),(1305,76472675504764283819761758),(1306,1080961229026295973),(1307,53198897996225465208152199),(1308,9335065929974743187604),(1309,1949927),(1310,88859811269309687924940806),(1311,131951059410985),(1312,69827377872958),(1313,9445881516150320775340),(1314,1017930077240066180),(1315,138004548583588),(1316,124259042361476),(1318,508963939007627272),(1320,752191854459879465),(1321,1787959290313760772),(1322,69825498669118),(1323,16846094551),(1324,140199880671404),(1325,14429888659),(1326,212944427136656475319624056836),(1327,3173083187703512612868),(1328,4575283472122610548780),(1329,47832917008403),(1330,34088551653395),(1331,53332421550148),(1332,572010485097603104),(1333,1153061709319692478),(1334,1153060607593251003),(1335,7674777876553801015436),(1336,1318928),(1337,1139529467276443829),(1339,247725470047715335),(1340,1035897741471785054),(1341,1067415241476603984),(1342,828761848916770969),(1343,22542136057878),(1344,4685981960860727042128),(1345,274751466596843564),(1346,4612172457768168833068),(1347,567488191557648428),(1348,567488191758975020),(1349,6936804533563708219540),(1350,14497276111),(1351,68725651243067),(1352,1623493642813708484612),(1353,828761848916811924),(1354,69827176046639),(1355,69825296998447),(1356,91883048268161378104475664),(1357,167679415926828),(1358,4132331908230449299472),(1359,314470621930798349222781698064),(1360,1148557009375576286),(1361,9408979010355669049497),(1362,1139542110049312935),(1363,30239858483222),(1364,247725470584791078),(1365,68725651152941),(1366,382828510462550021),(1367,1135029716073300092),(1368,37783101318059662709833774),(1369,9445881516150924902576),(1370,141304224686176),(1371,563003285574426692),(1372,96114288681857373186736174),(1373,1076490610653593680),(1374,141295700902000),(1375,990910129817288852),(1376,3099363781346339233798),(1377,22542136057876),(1378,468427692124086289),(1379,1040435979809603759),(1380,247720521641435143),(1381,468396903785209861),(1382,631425591586668718407550746814),(1383,2029367050631890780169),(1384,122604070346814),(1385,990910129817288885),(1386,105011884277854),(1387,14610325770565971460142),(1388,69826370846779),(1389,9371508992730026647607),(1390,8892262985418631422092),(1391,4685909891720541560857),(1392,68725181653069),(1393,15053047628335000698926),(1394,76473450268042321884119180),(1395,1139515171947372722),(1396,68725651497020),(1397,1085494518957400239),(1398,1148548762098712766),(1399,9445881521098123042988),(1400,14899929301),(1402,68725584339012),(1403,1139540462862303419),(1404,3837386668332527419400),(1405,139105066926284),(1406,116004651442244),(1407,1040455767260348510),(1408,2292169807571370176393482675994628),(1409,16846274791),(1410,1148554810352263390),(1411,1153061708514443436),(1412,9445881516150320767157),(1413,1824027674583752780),(1414,1783495277937418316),(1415,14967038156),(1416,1148557009912430780),(1417,7423673909982550660257605573017646),(1418,1130504673687797908),(1419,1765467134794252294),(1420,127008492937382),(1421,9297978721614351212598),(1422,132503634845865),(1423,1080995317645164735),(1424,8117490733720645304465),(1425,8892267488468502978700),(1426,1153061709118554287),(1427,391859900516605972),(1428,6493974569610130817159),(1429,140204444623064),(1430,1144046262788169902),(1431,6510207008),(1432,463901001544548359),(1433,2089231806845254059076751080964100),(1434,936845489315389576),(1435,16980090927),(1436,5172564151737207253092909745405990),(1437,9335065929974743072916),(1438,13154680941),(1439,127008760733831),(1440,132504910069924),(1441,65288783485265699161669767),(1442,122602056810576),(1443,124255820685381),(1444,9335043388883304874129),(1445,990912328840544404),(1446,132506319233197),(1447,1080956277666684968),(1448,140754468642997),(1449,626464158657640977000998150292),(1450,15839584420),(1451,140204444623032),(1452,828750302635237509),(1453,15839584452),(1454,15503646855),(1455,139104932995256),(1456,140204444491992),(1457,76775681952659250477670574),(1458,572019281391935567),(1459,1842020078028251140),(1460,28413077566733106960080900),(1461,161084493905996),(1462,508963937061117969),(1463,9445872506202488479932),(1464,101167352160429),(1465,52232909922324),(1466,137454457340082),(1467,9298240001319225622660),(1468,7268863942938726662278),(1469,1892463),(1470,3837283092687386517525),(1471,8302034753247350751377),(1472,999912929481842848),(1473,9408979015306290381007),(1474,846776247090618516),(1475,9445881521099398504670),(1476,9445881516150522241214),(1477,1067452079008948356),(1478,1148544913740783782),(1479,1013423728363954336),(1480,2140029502325107499012),(1481,1153061709319774389),(1482,1010193228048634083570570797104),(1483,1148554808607285455),(1484,990895282047778849),(1485,139104396042404),(1486,1148557009912316094),(1487,972894631594926228),(1488,8302007727800557535380),(1489,9372026980363782578311),(1490,136905372737752),(1491,136905372737751),(1492,139104396001444),(1493,8744680027829260558468),(1494,1153061707440685272),(1495,9335183037310157815977),(1496,1062973769558466741),(1497,77380661420845722727334094),(1498,139102651064473),(1499,1153060607593439420),(1500,138003609223383),(1501,572025879736934462),(1502,990910679572709523),(1503,138554573168781),(1504,15503753380),(1505,8302025743848535875744),(1506,1013428677710069908),(1507,13745371906055),(1508,1013431976714764496),(1509,1135039063399170237),(1510,9224385468831423414426),(1511,122060489294039),(1512,65592084914379326806704292),(1513,8892253978219376681096),(1514,139104395993269),(1515,15503507567),(1516,14698610903),(1517,136903694672025),(1518,1013428675763445908),(1519,99516943417398),(1520,140201894011046),(1521,1139543211977179324),(1522,140204713058524),(1523,1148557009039925468),(1524,1040432681274720425),(1525,1139548160517439581),(1526,923346238124064922),(1527,84023517582450822507331602),(1528,8892344070006422151300),(1529,6826115028381251993623),(1530,423386197419933718),(1531,1148550408278778001),(1532,84122639941766),(1533,1144046262788145329),(1534,3136216737647807332357),(1535,77380587593334832286630057),(1536,1837528577726980174),(1537,140203907670182),(1538,38386715538020300621275180),(1539,140754200305877),(1540,423386199433338905),(1541,9335174030110164943016),(1542,15503646889),(1543,1139540462862188716),(1544,1842018980395655174),(1545,563003285440069692),(1546,136901479989417),(1547,131956831363177),(1548,9445881522748464226476),(1549,69826371084375),(1550,9445872513898734149806),(1551,2535603286540910613948541442342918),(1552,563017029805056045),(1553,75566387103578757971460242),(1554,123709958054041),(1555,1017926228882333860),(1556,1764713253186827332293595865694212),(1557,563000534513369133),(1558,30239925387271),(1559,47832447205383),(1560,572010484829167638),(1561,100617260753062),(1562,121504558719036),(1563,140202833797273),(1564,954875284410507429),(1565,139103388999853),(1566,1148557009375518910),(1567,76473782525632611971645460),(1568,16846143703),(1569,1148548761763111102),(1570,1004372544080191591),(1571,140204444491960),(1572,4686036006804967399511),(1573,572025879535558743),(1574,563003285574426644),(1575,117110136275091),(1576,1085497816552874116),(1577,567488191758958631),(1579,140203907670242),(1580,136903694672041),(1581,140754199961769),(1582,1153061709319676092),(1583,1062976520485282005),(1584,1130524467044843668),(1585,7674633757517434527889),(1586,9445746396616225054880),(1587,38083487882363923601915926),(1588,37480131907821365780660300),(1589,1126004373065261239),(1590,4612122914324513988628),(1591,1153060609606910157),(1592,1139547611097366716),(1593,9445872508951267483824),(1594,1139534415213011092),(1595,2555799030065094259274660068925462),(1596,1837521980522930254),(1597,1837535725022232626),(1598,4132561606655657492524),(1599,3837386660635610390535),(1600,851227062508625945),(1601,140754468692149),(1602,139104932995253),(1603,22541666271252),(1604,391843406902665236),(1605,121510263562405),(1606,1062973771706171589),(1607,563012082338611285),(1608,33539064520742),(1609,3837386668333064380454),(1610,391843405828882440),(1611,887255859863134233),(1612,3320805789321354428420),(1613,136904701305001),(1614,990879888884990013),(1615,14899962071),(1616,30239120080915),(1617,47832447107091),(1618,563017029335531597),(1619,990912325283381388),(1620,1918569481602930360324),(1621,1085494516071628966),(1622,88255421988844984502124548),(1623,140203236122790),(1624,9482775003198496850098),(1625,558479892791279653),(1626,558480992504234021),(1627,252558206272996199300352745478),(1628,140202833797330),(1629,9445818456959444689056),(1630,53332421533776),(1631,508963937866604583),(1632,307043285955930541509908742220),(1633,1013431972284997774),(1634,15503999015),(1635,382838957635182617),(1636,1040455762427920406),(1637,1153060609606779053),(1638,53332622811168),(1639,139104932995288),(1640,29319771904421380357472300),(1641,1139547611097129129),(1642,30829305680793252013326340),(1643,191870819483724),(1644,130857387352233),(1645,628946386445504106124769886382),(1646,126997284405270),(1647,1085498366040055973),(1648,508967238012510256),(1649,4058752127205888016406),(1650,4058752127205888040982),(1651,572013781216305199),(1652,1153060608667254963),(1653,1067474069577007252),(1654,100617462079641),(1655,3542193746401240399948),(1656,18135842874295424141901830),(1657,4686022496006420889679),(1658,47832447205398),(1659,127008760995975),(1660,1918569482702643314692),(1661,1783478785128718412),(1664,468427692124217361),(1665,130857387704359),(1666,391847256133115929),(1667,572025878663061566),(1668,459421593857802316),(1669,463904850171043881),(1670,860244157368016937),(1671,382835107062530056),(1673,463901001746030614),(1674,3800421122591875735577),(1675,3837386668332997222408),(1676,14905532195049400811564),(1677,4685972946511357853718),(1678,423386197419933721),(1679,116561924366485),(1680,549493036447842323),(1681,1787996129121157170),(1683,423386199232012307),(1684,572008833883758630),(1685,8191327264456402460838),(1687,179771359150084),(1688,68726725238869),(1689,468400752277356569),(1691,201764276387884),(1692,279808000370424894123485380652),(1693,69827377856572),(1694,572019281593294880),(1695,116004651442196),(1696,572010485164728400),(1697,572019281593335895),(1699,2089231806845364757556692634509333),(1700,17531453733450004876681220),(1701,563003286044237904),(1702,222852783928994738480156295172),(1703,68723436593188),(1704,1787985132931104774),(1705,572024229798355023),(1707,25993897608793307228454916),(1708,468427692728123400),(1709,222657547345936),(1710,562996686625349657),(1711,549493036112338963),(1712,4685981958660092977200),(1713,468418346275381273),(1714,3837206520499544596488),(1715,143617668984422448746939432964),(1716,38387933077173461364097068),(1717,4686026980362446815276),(1718,68726725271643),(1720,15053106176229332729888),(1721,68726724976693),(1722,309517654139239919536151314476),(1723,104465887043753),(1724,27203708975711765798461486),(1725,2576175538829759688598221079699511),(1726,508967238012370989),(1728,436895898468458528),(1730,30829748429675369062522886),(1732,309519165997571786765207502926),(1733,224306412576844),(1734,4612235519711716900941),(1735,563017029469773901),(1736,508963935651946513),(1737,91813382119446),(1739,995365344221339735),(1740,554003234286264358),(1741,4685981958661636603942),(1742,558479892791279660),(1743,4169432579004298559535),(1744,14647106637931078631428),(1745,468430992672546863),(1746,116561924366473),(1747,563017030140862524),(1748,50583239294981),(1749,4169432579004164341805),(1750,91813382119477),(1751,14647097629632178044934),(1752,391835709247488007),(1754,4575283472122610491436),(1757,468412297619251205),(1759,441403896880578610),(1760,69827377741903),(1761,69827377684559),(1762,1148557009375518903),(1763,68725584339004),(1765,38387232118904810627211272),(1766,139096677417014),(1767,727940178934492589958258294790),(1772,468396903650885639),(1775,311979932732338774043544043524),(1776,76473265944723366846775390),(1777,2576173062949496708950326680076364),(1781,1819484489450373164),(1783,8707881124070914588813),(1784,99516070985782),(1785,84121095684148),(1787,54431866085452),(1788,441397847553171506),(1790,127008761110663),(1791,9261094287950891442270),(1792,468400752277233669),(1794,62129655578703),(1796,122105344938054601393897476),(1797,16980353120),(1801,1783487578738401321),(1802,1837538475210555468),(1803,1837538473264382014),(1804,4021858607171692167176),(1805,127005942538412),(1807,1010197458956893768208167018518),(1808,9335119953376042066052),(1809,69825297080375),(1810,141304223744096),(1811,1783494178157273166),(1812,1992356458997481521156),(1813,91269197004935),(1814,689131017068421252),(1815,1139541562507640886),(1817,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1724268848d1145 0x187c0ef87ad0e86 0x218205fc0bf0fb6 0x2fc42a862d1862) (w 0x77c3d68743049e 0x77e2848892817f 0x28ec60585a31175 0x15ac2b287d50fa6)) (q (w 0x180430382f11102 0x93e14d8787017e 0x1f5405f856b0f35 0xaf44d9448d8cfe) (w 0x1eea2e4ca3b0ca6 0x12342e486459936 0x15743e945c98cfe 0x19fc3ea85c90cd7))) (q (q (w 0x93e3c380bf049e 0x67429b894f12a1 0x15ac2ae879b0fa6 0x172664282ef0faa) (w 0x1f543a1c88b0fa5 0x181c440856b0aca 0x1eb412788610fb6 0x18b421187870b92)) (q (w 0x77a127c0bf0c02 0x21320efc24f0226 0x73c4f945c987b2 0x206c2e485b69037) (w 0x136460487ba8b93 0x1f4c0ef848d1936 0x5c460541df849e 0xa6c3cd855f0faa)))) (q (q (q (w 0x5c605f824f03be 0x76c3048bf31861 0x1124211860702e2 0x93c08985090c02) (w 0x1eec4ba8c1482e3 0x93c06a840b15be 0x19fc3ea855f0f36 0x5c605f81df02e2)) (q (w 0x32143ea855d03bd 0x5c605f81710f5a 0x18243d689d90f75 0x142422484231166) (w 0xc1417941df8226 0x1e6c2af87d5190a 0x181c1ac87d303be 0x44c0b888610fb6))) (q (q (w 0x5c605f862d049e 0x15ac3ea8c851161 0x33720efc53703b6 0x1eb43dd8bf30502) (w 0x77c3cd88b318b6 0x1f4430386010846 0x77e05f817110aa 0x35441283071095)) (q (w 0x22cc62d87ad0f76 0x15942ae879b0faa 0x11c43c381df0fa6 0x5c442a86050fa2) (w 0x32143d640bf817e 0x77e049820c82e3 0x93e29d8e210a7d 0x2e6a182c5af0aa5))))) (q (q (q (q (w 0xb3c2aa4307833a 0x25244508824891b 0x8344a283048c13 0x206e2b087d2860b) (w 0x8344a285b10aa5 0x212e3108623073e 0x1f5c449c56d00c1 0x9c42ee48a3817e)) (q (w 0xec460785a51163 0x14ec0cf83710772 0x1f4c29b828b1752 0x15e4451879b0ac2) (w 0x2fc3eb80610846 0x22de2b387d49147 0x2fc3eb80611146 0x228e2c0820c817f))) (q (q (w 0x2baa460c27313d9 0x25363278c0f0be6 0x8320a0c1410931 0x87c2f1449998d6) (w 0x14dc6468b5a92a3 0x25a600481a692bf 0x25464df89510a79 0x87e4df821f0a79)) (q (w 0x25d631084bb0c9d 0x21b24d9c1a917ad 0xd440b3486d86aa 0x17742c68de093b3) (w 0x8be117814c93db 0x2bfa525c351158d 0x3062527c5f30c1e 0x92c13e4a758b5e)))) (q (q (q (w 0x1232125c0af014e 0x1ba213ece1b0bf6 0xd4424c448d8c46 0x31ba24cc64f0b0a) (w 0x175c15046e98b06 0x27ee1a089fa958f 0x194256fc00903a9 0x123647d864d091a)) (q (w 0x93a579c1cf1865 0x2bfe004824f86e2 0x25ca5f9c5b70aa1 0x338239fc5850e7e) (w 0x68c4b94c098ad6 0x30662c68ce0982b 0x27fa618c4c70919 0x164469c49ff8b5e))) (q (q (w 0xd6c3dc899698ab 0x316e0c582a08f73 0x1cfc246827d1495 0x3a44b7427d8a6e) (w 0x292e2fb8dfe92df 0x31606284970841 0x125e14989050642 0x79a635c3611179)) (q (w 0x9642ac4c6f809e 0x326e27c8c9e991b 0x31ca077c28d01dd 0x156c5154c738d06) (w 0x28ae2b18d168ab7 0x3232414c5ad1051 0x6e46494c8d84a2 0x28f60028a3c9927)))))) (q (q (q (q (q (w 0x212a66ec34315b1 0xdec0df484b8be6 0x33f617f8dde837f 0x3e415d84cb16a5) (w 0x119c45a4b538676 0x95606f825499ff 0x1ffa24cc8fb0931 0x228a688c56b0aca)) (q (w 0x23ec32686510c46 0x345e02d81229147 0xb724dac13d1369 0x86c2e34d258bee) (w 0xd44512884c9a5b 0x4de18181369a6b 0x58a69bcd370b3d 0x63c1524d39827a))) (q (q (w 0x14141ae85b29a8b 0x1a6034812a8b67 0x14dc6aac5ad0aa1 0x35fe1fd852c9adf) (w 0x2a2a18cc7270631 0x1ba43ad472791de 0x2a2e2b68b4e8eb7 0x136469489b30cc1)) (q (w 0x34a61d88370969f 0x24de29b893716a9 0x163416e83410cc1 0x13642aa85570bf6) (w 0x15e42638bfe9b07 0x15843e14d878d06 0x23bc536820c9b2b 0x36ce2b387c494db)))) (q (q (q (w 0xa923dac5670f69 0x40c2284db7850a 0x36f63408c069b73 0x15e46058c5f08e9) (w 0x301c4af4c5f999e 0x19fc2bc8c0b18be 0x15e449b8be292bf 0x14dc39f8e1a97c7)) (q (w 0x30662b58c1898bf 0x215c3e68c070fa1 0x132c13e48578c5a 0x9f605f87bb0f9a) (w 0x2fcc596821f14dd 0x14dc103858500f6 0x48c3bc816b0b92 0x217c43084d9125a))) (q (q (w 0x1f543dd805f04fa 0x215c51d879b0c5a 0x1e1c224895f017e 0x264c014844684fb) (w 0x9f43eb45c986de 0x1f8c6e287e884fb 0x217e26c8a4a90af 0x1d8630f87611091)) (q (w 0xbec430c4cb18bd 0x1eec30080bf0f9a 0x2fc3e6492d84fa 0x81c2fb849894df) (w 0x180417d871305ae 0x23ec2c0864e8e27 0x145a42fc85f1c36 0x217c3ed43c7878e))))) (q (q (q (q (w 0x1c4c103835b0d1a 0x132c17d85091c36 0x1c4e30080bf0f9a 0x217e48a82830549) (w 0x1eec13e87131259 0x386c1038c308e27 0xbec43087df122b 0x63c6e748618c02)) (q (w 0x193c2278a4a925b 0x164a596c4bf0b0a 0x1d4413f85e9113a 0x83c59683230546) (w 0x373455a8e1b0faa 0x1c4c43087cd0fa2 0x180417d80bf1b62 0x55a13ec7ad04fa))) (q (q (w 0x321a03bc07701ee 0x9f63dd879b04fa 0x13d4389c09102cd 0x160c1b4854090c3) (w 0x86410885cc913b 0x9f613e8786956b 0x154a124c2490419 0x17cc3078d25128e)) (q (w 0x251e65585810c9e 0x264a596c28b0609 0x2bca603c537033e 0x29d23a4c8fb0e92) (w 0x12fc33b88690ec2 0x9f6606827c90d3 0x137420886170915 0x9f613e87ba94eb)))) (q (q (q (w 0xa8a62fc1c91b05 0x16342ac4c878506 0x20f26e4c6611b8b 0x4146c9810517ae) (w 0x8ec0268cb6907b 0xb2c64a895305fe 0x41414088950592 0x76c2a287ad196f)) (q (w 0x104c66a4d9384fa 0x2fd44d988849b9b 0x22545678cb69367 0x1e5a567c1050502) (w 0x364c64a8acf1912 0x266213ec27d0a8a 0xd146e6479781ca 0x4144208bf508a2))) (q (q (w 0x136408289b29333 0x9f613e87869367 0x245c2cb8cbf0489 0x1bfc34e8345047a) (w 0x1ad42b383ef065a 0x132c4284acf89b2 0x25142aa4851930a 0x1f1a4c2c5370c46)) (q (w 0x159c2e247498e92 0x373660687c49b27 0x1d246e68dc51b25 0x19242b78335128a) (w 0x14b41ef89850c9a 0x5e425f85370e7e 0x1f0660687c08e93 0x2b563078ad51a49))))))) (q (q (q (q (q (q (w 0x1d244c286e9107d 0x361c25f85370e7e 0xb54618473f8f82 0x14b41ef8d630f32) (w 0x17dc222836102f2 0x1f1a3a4c4bf0bea 0x386c3dd4799922a 0x12fc06487491996)) (q (w 0xda41cf47499516 0x17d4374839e8f83 0x13d427587c1088a 0x1e640648749097e) (w 0x1d2425f8be28e93 0x1cfc3e8827d05f6 0x1eea39fc0bf0f9a 0x12623a4c73f18be))) (q (q (w 0x22942fa85fd05aa 0xb5622484790996 0x1e663dd85090192 0x1e623e3c33d1c35) (w 0x1cfc13e874905f6 0x2b5a39fc0bf0f9a 0x1d264428769079e 0x111a3cccc0d0f75)) (q (w 0x11241fc4eb0f82 0x3c038809503a6 0x111403f807b0f82 0x17d431081570f2e) (w 0x28c424c88fb0e82 0x13d441f407182f2 0x131c06480710a36 0xbec13e86530d1a)))) (q (q (q (w 0x1f343cc873f0f76 0x23ec4a34071817e 0x11e445285f90702 0x1f7c22481c90996) (w 0xb543ef41c9817e 0x1b8c0e482fb017e 0x32403885bb0d06 0x193a038c73f04fa)) (q (w 0xe042a988fb0b9e 0x1cd20e4c5f50bf2 0x26840e4877702ee 0x132c2848479114a) (w 0x1364064844918be 0x72632985090d1a 0x2fc0e48c5f0f79 0x33341a08e168393))) (q (q (w 0x114408a8b6705ae 0x11e445285fd0812 0x142406880c90892 0xbec3e687bb09b2) (w 0x2fc39f80710392 0x11e44f3407184fa 0x72602f856b149a 0x2b52038c0710f59)) (q (w 0x30bc66a42d5839e 0x41468282cb068a 0x106447a451b8502 0x29fa39ac4cb0c42) (w 0x1a6470981e90236 0x1f540d885690bae 0x146c68282cb0686 0x32c0688281020a))))) (q (q (q (q (w 0x1f4228dc5450fae 0x1f4239fc9b31b0e 0x1d223bbc4cb17c6 0x1f3439f877709b2) (w 0x151405f8d05068a 0x34428d85bb020a 0x1c6038827d0f5a 0x266228dc18b1851)) (q (w 0x1cfe0828bf5007e 0x1f42322c64500e1 0x1e6603887779b7a 0x20fe26c8b7b1109) (w 0x126248ac1151a79 0x360c52781cf0996 0x245441f494789b2 0x1e6413e89470f8a))) (q (q (w 0x1914038844912be 0x1e62038c0bf0f9a 0x2fc3e680711366 0x1f4443487da80e3) (w 0x146a322c0710f76 0x27ec682451b8502 0x1f443ed861f0cee 0x2eb2322c64500e2)) (q (w 0x1f7c23b8677098e 0x2fc22486450fd2 0x187c428464580e2 0x1d74600832a8f33) (w 0x1a541af8451123e 0xdcc1bd81170236 0x111c2048361149a 0x159c1f78479114a)))) (q (q (q (w 0x32c06880c90892 0x1f5c3ea84cb0a12 0x9f403886450a8a 0x1f6a13ec0bf0f9a) (w 0x19d43cc432b80e2 0x1ef2322c27d0656 0xd04268884110ae 0x187c33a8c3d170e)) (q (w 0x9f42dd86450fd2 0x1e6213ec071017e 0xcae13e832b0ce6 0xcac3f4867306b1) (w 0x1c613e8071017e 0x1044228427d8f5a 0x1e1a1acc4dd0657 0x1aac06d464584fa))) (q (q (w 0x6415046758d22 0x104c69346ab8cea 0x20fe0bb8b488f8b 0x19d4714841308a1) (w 0x214605986749083 0x215e1a281ab11b9 0x14a2434c0ed0c89 0x15641ef87c107b2)) (q (w 0x74c0958047071e 0x2456236844706c2 0x193424683571a49 0x4f41ec8506928f) (w 0x323444781670ab2 0x251c19e88fb06a2 0xf6c022430b8616 0x28b448a40458ab2)))))) (q (q (q (q (q (w 0x21ec3ea8a8b0e8e 0x11b415e8b4305ca 0x1f543a387788a0f 0x4bc095887b030e) (w 0xaf4283800f0042 0x106c2fc85fd097e 0x2cec1b08a390832 0x191443487d708da)) (q (w 0x224053412f8fa2 0x19c02287c0814f 0x2cec1b7800f0396 0x28e420c841b0bf2) (w 0xbd4434864508da 0x3b45ee4045825e 0x116322846d008a 0x1f1470f823b0de1))) (q (q (w 0x104c0838ca314c6 0x254c10b82810bae 0x42453b412f912a 0x4be140812f0213) (w 0x6c4225869f0ca9 0x2b6435a82c914c6 0x63c09783431922 0x1952097c281112a)) (q (w 0x2b64164865f0896 0x175c34f83430c32 0x1f420c3c2810212 0xffc1cf4045808a) (w 0x14c463284b70897 0x5f4341846d097e 0x2b8a022c645008a 0x1aac4a944b78de2)))) (q (q (q (w 0x1143e845078502 0x73c18540458eee 0x14c62bc89368617 0x14ea355c4190bfd) (w 0x20e43e047778876 0x28ec5ad85a30876 0x28ea41ccccf0af2 0x13a45c348698b5e)) (q (w 0x16c40e8855890f7 0x302c2f98bb0911f 0x15e441b8b5f112e 0x19ae33587d4922b) (w 0x1bba4a3c4f31705 0x1c0c700495f8686 0x215c35a87c50cea 0x1c0e140810909b2))) (q (q (w 0x4243e28343158d 0x14c451749858502 0x1eb24ccc8970536 0x26664cc89e796a2) (w 0xa8408484270bad 0x109e14087c5130a 0x8324c2c4cb1331 0xde43fa499984e6)) (q (w 0x28b64c287d493f7 0x28c63dd869715dd 0x34540d98ca30ce9 0x1f4a51cc2810212) (w 0x2b2c51c47998f32 0x1eb251cc1b312a6 0x28e43cc4a4f8676 0x28e63e286748f33))))) (q (q (q (q (w 0x15a419180bf0f31 0x160c3b0861f1462 0x132c3ed8a4f1092 0x1f6c62e879b145a) (w 0xbec51487d28ec3 0xa6c21387bb0c8a 0x1f4a3ccc5690c02 0x132c07683790616)) (q (w 0x1e643dd88fb0892 0xc8c26c8653084e 0x1e6c3ea8d3d02d6 0xc2e52789850ec2) (w 0x15a42138703025d 0x6cc6cd412f89b2 0x1eec09789e6884f 0x27bc10687d305aa))) (q (q (w 0x19342c2860f0c46 0x136405f862d0ca2 0x29e2097cd970226 0x2d4432686450c1e) (w 0x1f5426c812f0996 0x26143b0830b0f36 0x163c672412f8fa2 0xc2e66b84ae85ab)) (q (w 0x1f4a257c0531311 0x87c4f647038c8a 0x1d862bc85370a62 0x177466f8273181d) (w 0xde43bc87d316aa 0x31a460d858d07e2 0x126c1e38579017e 0x136428b83df0a2a)))) (q (q (q (w 0x4bc31685bb157a 0x90c2ce42738a12 0x7fc53043c78cb6 0x1d741bc861d0b3e) (w 0x167e1f78cc10df6 0x1e66316891d1579 0x18043cc86530d19 0x9ce284812f04e6)) (q (w 0x135c269859f1579 0x4bc316827309b2 0x38ba139c79b0a12 0x18743ae86951946) (w 0xdec02b81e106f2 0x173426883911ab2 0x14641d685c50b1a 0x333426c8abd07da))) (q (q (w 0x142409782730c5a 0x9ce3cd856d0f36 0x187402b87690ebd 0x167c1b083ad149a) (w 0x1024208844d088a 0x144c24d837906e6 0x1b240b7439187de 0x15bc27143ed8d32)) (q (w 0x17340f484e386c2 0x1da6134805d1446 0x15c1bc844d0e91 0x179c32d8243071e) (w 0x102422283611042 0x1bb4362816e8e93 0x34043a483e70f33 0x1044222836106e6)))))))) (q (q (q (q (q (q (q (w 0x1f141f647498812 0x1d842ea855087db 0x1f543168abd1be2 0x15c0f247618a6e) (w 0x1d845a782c507da 0x14ec0c483611a02 0xdec3e9853716aa 0x3b43a4837908a2)) (q (w 0x2af43ea85790996 0x9cc284812f0c5a 0x3a1f6c79b0226 0x1a544fb801103a2) (w 0x20fc36382070416 0x463bc87c502de 0x1a4429a80b90be1 0x217a05cc3670e2a))) (q (q (w 0x37cc05c801b003a 0xc2c20d84830022 0x29341b083a9088a 0x144c24d837b06e6) (w 0x11441bc87d307de 0x44c32980ed0722 0xbd205cc62d017e 0x180415e8011189e)) (q (w 0x1d9c366816e8023 0x23ec0e789f68723 0x15bc327833d066a 0x443dd83910c3a) (w 0x14dc05c80470252 0xde41b9837b0fa6 0x194c30f849b01da 0xfbc34685130ed2)))) (q (q (q (w 0x4bc30083ed0b76 0x44c139816b0a12 0xd745c040118f36 0x3b439a883f073e) (w 0xe843b487790996 0x143c55e87db0b3e 0x134426c84d709a6 0x4bc316879b0022)) (q (w 0x46139816b0a12 0x30ec19d894d0f75 0x1f4c29b86451366 0x2af43ea857906f2) (w 0x2e626587870c5a 0x7241bc80f90e05 0x1e6c3c384cb0172 0x4bc30084490022))) (q (q (w 0x17e42a040118a12 0x4be2b6879a8173 0x2444e340118022 0x9ce1fe839e8393) (w 0x2d2219ac1a9130d 0x5d43bc80ed18c6 0x1e5c48343918936 0x71447d874102ae)) (q (w 0x155a1f6c4cb0396 0x23ec6f044838baa 0x167e2c685cf0b4a 0x42040c0810ce9) (w 0x145c1f883df0722 0x22c43a043918a2a 0xfb4145859f0906 0xde43e9853717fe))))) (q (q (q (q (w 0x18b426580ed10ca 0x442dd857902d6 0x14dc59643ed8722 0x2b3c3e9813b0fb6) (w 0xc8c10b837902a2 0x132c0768953112a 0xa0461787d50102 0x1f1408980bf0c5a)) (q (w 0x441c883ed02d6 0x293c5c287ac8103 0x4405f80810f5e 0xe461da87ca8103) (w 0x20600880810c75 0x27ca1dac1071b41 0x113c67a43ed8352 0x3a241c0810502))) (q (q (w 0x1c9c323836f04ca 0x67407980730f6e 0x76c44c87ad0fb6 0x20426884d90906) (w 0x2a8c3dd40738022 0x44039808109a2 0x13641bc839084cb 0x204008807304ca)) (q (w 0x20600c819080e7 0x1cc14d8645145d 0x344065835e84cb 0x29cc41984468723) (w 0x1eb423c80f90996 0x18042248265149e 0x1ce03980110a12 0x99626580f9107d)))) (q (q (q (w 0x2022241c56100e5 0x120c3e9459f8ace 0xbae17587868907 0x212c14088130541) (w 0x14ec0c483690f5a 0x15e429b8b550516 0x1eec241801105d6 0x44c183827c85d7)) (q (w 0x9f6008848305d6 0x1ce13e88b700e5 0x120a13ec5611005 0x460088073181a) (w 0x10644b040738fa2 0xc1e02082dc85d7 0xb72241c2110ab5 0x4402245d583a6))) (q (q (w 0x14e415c4011945e 0x2d4a31dc64f008b 0x14e4327464785f2 0xe7c44788ef0216) (w 0x10641b4836f001e 0x2cec2fa85fd0836 0x18b423680f310ba 0x14e614d84bf0a6e)) (q (w 0x4429c86010c8d 0x191e15e8a2f00e6 0x23ba381cb510021 0x1c9e1468a2f15e6) (w 0x1dbc3bc8af304c9 0xa3439382b90312 0x1e6c3dd8a8b0faa 0x14e43c387030d06)))))) (q (q (q (q (q (w 0x191c51780730022 0x7da132c01101f2 0x83459f882d049a 0xa44147800f128a) (w 0x1e9c19d863a849b 0x301c425824d01f2 0x67444e84bf0516 0x1cc13280110a6e)) (q (w 0x19fc3eb4011945e 0x936620866c80e7 0x2d82132c491099d 0x168c51d449188ca) (w 0x14e646b842e899f 0x1a6231dc67f1071 0x6ac6b3464781a2 0x1a6471386748e07))) (q (q (w 0x13d41eb85288e4f 0x1cd61d5857487af 0x3443818a530595 0x1f3a3a0c2810196) (w 0x443e74749915e 0x355a3d7c7cd0ec3 0xa8c01980550502 0x79a3dbc11d0246)) (q (w 0x8c0424813952a 0x14aa011c15302a2 0x1654330408589e2 0x12e4175482d89b6) (w 0x101c1ea855085d7 0x2f5c50048338762 0x484009811c9073 0x1f4448e87d49093)))) (q (q (q (w 0xb740f582d69097 0x187c346485f86a2 0x316a432c6510c9e 0x28e4420489d864e) (w 0x22c624f83969083 0x10bc0198017141d 0x235e08e81230866 0x1ef244fc0f9113d)) (q (w 0x1f3a483c7bf017e 0x25363d7894580c2 0x15da4b0c3f30ed1 0x2ac22bbc6f10eb2) (w 0x23aa4c2c6150c26 0xec466d48eb8042 0x13fc1a649878732 0x14fc5c5853a869b))) (q (q (w 0x219e43384e0938f 0xa0406780d714b9 0x59c1ed8c4293db 0x28a60678dae9447) (w 0x33c516c40f085d 0x46c50f8abe9463 0x2a6c1354a398192 0xd8c2b8881e94bb)) (q (w 0x17a431882a294c7 0x29ce26084468c63 0x14aa1d9c3b30a55 0x130444f452b8962) (w 0x104426e8db8913f 0x35406584ab0d3e 0x18da53bc73d01a2 0x18de2b78bbf193a))))) (q (q (q (q (w 0x298a53cc50308b9 0x34c34f4a638952 0x94c2db4a9b819a 0x109a551c5550aa2) (w 0x32450344278abe 0x150411289fc940f 0x134c28949fd99d6 0x11b45394ac787de)) (q (w 0x2b3e0d08a5894e7 0x2012355c6250d55 0x32c34a48058ad6 0xa9e34d82a695ab) (w 0x1a6e51e88cf0f89 0xad2467c4a5101d 0x1c92320c5f70c82 0x129c28c4ad786e6))) (q (q (w 0x14ea577c3e715c7 0x132421f4b2d8af6 0x11525a1c7c11677 0x116a22ac55107b2) (w 0x17c57c4b4987b2 0x191e065864695f3 0x2ba5a7c4d108b9 0x25fa0adc0a902b6)) (q (w 0xc94381497f809a 0x2dee2b68d3296bf 0x55a12ac17504a9 0xb224e6c14f139a) (w 0x1a143064b8198ce 0x1cee1f1873a8c1b 0x27525c1c4e7179d 0x13ec3e04b8b88d2)))) (q (q (q (w 0x2ec625c8440975b 0x1102539c0ed14e5 0xaa25ebc41b01ce 0x2aca5f1c2130422) (w 0xda45d04ab38cfa 0x1836238860c9743 0x1814303846905e5 0x2c8e2018b2297ff)) (q (w 0x112a2dccadd0b71 0xeec475444b87f2 0x23ae0cf853d0a7e 0xc7a50dca1b0aa1) (w 0xa1c3814c01818a 0xd0c1a28a82980f 0x2eb62808bac985f 0x1714103856f137d))) (q (q (w 0x15ac13385cc9863 0x23b618f88ec987b 0x2d6a063c297018d 0xe7c3e08c4f8af6) (w 0x2d0e5a1839e98b7 0x1a6262ec8d5073d 0x284a62fc055009a 0x318e16582c90dba)) (q (w 0x66a632c3630865 0x11a45e74c6986ea 0x2cf659e863c991b 0x1932598c03d1661) (w 0x217a64ec64f0b9e 0x217e58e82770526 0x2a82528ca510a79 0x10c2550c5a709fe))))))) (q (q (q (q (q (q (w 0x2c760c983650032 0x197a4bcc36312f1 0xf3c32d43c7878e 0x18c0534ccb89b6) (w 0xe3c01b838299af 0x337e0bb8d3499b7 0x33d626d83e10a25 0xbfc31a80b11401)) (q (w 0x2c63088819118e 0x10b268ac53719ed 0xb62693c0d3141e 0x3b44354d35852a) (w 0x210e07b884290d7 0x1ca247ac4b911e9 0x12e46534d3d94a6 0x20ee0b6883a994f))) (q (q (w 0x2eca6abc0890155 0xdbc55f4bb38c4a 0x307412b88de9acf 0xa2a60ec61f0cda) (w 0xef41b8428b8a6e 0x34456a4d83804e 0xc3c110824895ab 0x34400a88948443)) (q (w 0x37bc1e142499312 0xc3c16882b48787 0xabc524430f851a 0x2c29b8497102a) (w 0x106e20f841b0bea 0x30420d830f13e5 0xc3e158894e8183 0xc6c35080e7102a)))) (q (q (q (w 0x14dc06085ff063e 0x38c15c40c1851a 0x8340d0853d045a 0x3041468537039e) (w 0xae2060c5370aaa 0x38e0d0853d045a 0xc6e0d2894f13ad 0xc6c2aa81d3001d)) (q (w 0x106e060828d0a6e 0x30424bcb5d001d 0x1f7c449879e8d43 0x1f3c3eb82df1896) (w 0x1fa4449880c8f3f 0xb7c3cf87f30f52 0x73c2aa441b8836 0x6944a782b911de))) (q (q (w 0x1e7e14685370d42 0x14f220dc41b0fb2 0xe6c2c588e91872 0x14dc49385ff0842) (w 0x16843cf80c1051a 0x253c071480d9476 0x23be14685370342 0xe7c249848f0a4d)) (q (w 0x168c2e785d10bfe 0x106c23b858b062a 0x253c171836d0572 0x69418d853f0a7a) (w 0x83440686a101de 0x28ec2c6828d0a6e 0xa3457988ef0f3e 0xc6e0e9899081df))))) (q (q (q (q (w 0xc6c20dc993001d 0x14dc060855503a6 0x69420d40ef81de 0x14dc060831b801e) (w 0xccc2d1858a8837 0xdb415c853d073e 0x14dc007802b132a 0xac4c8853e8057)) (q (w 0x73c477820d11aa 0x30414685550aa2 0x14dc0778dfd0836 0x30620e89108057) (w 0x330a077cd35001d 0xae220dc13d09d6 0x27da19cc1a10672 0xe742db44778c4e))) (q (q (w 0x68461344938c56 0x16b4355839e8a4f 0x1dcc51f81e68ba3 0x1aae3e0853a8d43) (w 0x1dce54588050f49 0x2cea3cfc9450f99 0x74c5c647a58bfa 0xf041de8b5a900b)) (q (w 0xf0614988a8877b 0x2e6a051c2ff0145 0x20362bc8b5b1916 0x2e142a981c512b1) (w 0x22a629b819d129e 0x3342477c9430575 0x333428a8517093e 0xb2450982ca9223)))) (q (q (q (w 0x131c33b8c1c9287 0x26266938432928b 0x28024c8cb830801 0x27de40c89d78486) (w 0x26320b2c13b02c9 0x13ec646498d89e2 0x25be0c0896e9427 0x21aa430c17f10c1)) (q (w 0x106447a486b88da 0x288e2828a2291eb 0x261a23bc5f308ed 0x159457c49878776) (w 0x2a2e0658db69493 0x1da216ac55f05a9 0x8940ab47698ad6 0x273257cc227139a))) (q (q (w 0x21ea59dcbbf19d6 0xafa43dc67d0c4a 0x91c2a942bf8d32 0x2482123c5f3124e) (w 0x19f42d0887b0896 0x7f40ec866c8897 0x8431284e903ee 0xffc1b88009073e)) (q (w 0x1b840cc85e307f2 0x112c3d082770afa 0x108c43681d98cfa 0x108c0ec8a4300c2) (w 0x76633e806109ee 0x1f521ffc567100d 0x766030856703b2 0xcd633783350aa5)))))) (q (q (q (q (q (w 0x1ed40ce89030959 0x18043b9827f0502 0x389c0998a748897 0x1ccc39586c10e4a) (w 0x112c16385f10686 0x102c0d481c51946 0x1d4c6d986110a8a 0x305c29b86010ee6)) (q (w 0x4ce03080bf07fe 0x234a256cd090be1 0x1ed410387a7033a 0x137425682810896) (w 0x1d4c6d981331072 0x305c2a285370ee6 0x370c3088d8f0c02 0x102c03080bf07fe))) (q (q (w 0x1e9c0ce8a448267 0x30346d9444b8a6e 0x112c3da84ad0502 0x240e5883909ba) (w 0x18446c78dc30266 0x305c1ff859f0a8a 0x180405f84230ee6 0xe5a099c0610816)) (q (w 0x154e3b383c709ba 0x1d644848c210ae9 0x35c0678c110e4e 0xe1c45546c18c22) (w 0x12242a946e180c2 0x363c6e185450dc2 0x282408f44898c22 0x4cc2dd84888e4f)))) (q (q (q (w 0xafa244c37b03b2 0xdcc1c380d3019a 0x1ea43a987cb164e 0x184205856d0912) (w 0xafe1bd853703b2 0x14f401085d303f9 0x1e9c0ce844b1152 0x7643ed43878a6e)) (q (w 0x1b8436088988913 0x363c6e180610ada 0x1b043d647538c22 0x108c3a983870dc2) (w 0x18446c78dc30b76 0x1224030812f0f0e 0x76409982bf06f6 0xafe70a855283b3))) (q (q (w 0x76605f81d90fb1 0x7660ec881b00c1 0xc9c69d821911e1 0x2ac42558908870f) (w 0x18e2244c6ed0e6e 0x36022a9c61308fe 0xcec0ab46c187ce 0x7643e7433b898e)) (q (w 0x1d4e3eb86e18f9a 0xb223b9caa903c5 0x1faa3d0c30105fe 0x133c1cf47a993f6) (w 0x1f2e29b8b2d0f6b 0x2ef241cc68316dd 0xbb430540e581ca 0x13c41d98a029153))))) (q (q (q (q (w 0x2fc00887e08767 0x27ee5b9886691a7 0x832504c3cd1b81 0x1ac62fd82930d62) (w 0x14aa521c1751a71 0x13c44c7452b89d6 0xefe1df8b5a948b 0x108253ac5af124d)) (q (w 0x4f45e64aa98736 0x2c9e0b6877e827b 0x2dda5b7c54d1109 0x2a8c0ea83990012) (w 0x68453e4b858a6e 0x168450d4b8d94b2 0x13f43364bbd8cf2 0x12c0f34bcd8c4a))) (q (q (w 0x155e0e885568097 0x309e20c84b110b9 0xf34645c47f0615 0x1034207819a991b) (w 0xb62661c433085e 0x107c5134ccd851a 0x132c5694cd188ce 0x128425483f695a7)) (q (w 0x301435d8bee87ef 0x17bc206840f072e 0xe5c1f28ae29a13 0x135e6b884d709a6) (w 0x111a571c4d913ed 0x9e44cc436b86d6 0x349e232845a9333 0x28ea4bdc4a512f5)))) (q (q (q (w 0x2cfc0ea4c199832 0x24240518638967f 0x1ec4cf40a38c22 0x34d66ad86d6933f) (w 0x21ec33e85d9073d 0x249c48245d98b42 0x161c3554d39841a 0x17141f186ec9ab7)) (q (w 0x187c3474d719a62 0x361e6c182309b03 0x18d2034c0e900d1 0x363e2538513074e) (w 0x34026cbc40908b9 0x15cc61e4da186c6 0x66a6d7cc05187b 0x13545584db7807a))) (q (q (w 0xd7c1bc869a9b73 0x36f602a838e8d37 0x2dfa5e3c101178d 0xe745d94b7f8982) (w 0x172c10a8a5c9767 0x346c68e4a5d8b8a 0x283c2184d1b820a 0xc8631483209b83)) (q (w 0x1ec23b9c1ab0ee5 0xea449c47b189e6 0x370e29b8b4c9273 0xc326e2c6250cd9) (w 0x373630c82870686 0x10f650e843d0575 0x4ac096806f05e9 0x270e25c89c29b9f))))))))) (q (q (q (q (q (q (q (q (w 0x30126e8c9391135 0x1eb2410c82116ca 0x1bcc1354b658056 0x301e1448c069ba7) (w 0x31b25d9c4f91765 0x1cd42194c6d81aa 0x174e2e9821e9bab 0x176a6ebca531619)) (q (w 0x45c0f24b6396c6 0x3f408085d7112a 0x6cc46e8d130686 0x4f6275813c9bb7) (w 0xe1c40c8d8f1809 0x324c12244eb8c22 0xd1411e859b0372 0x37761248a528373))) (q (q (w 0x2a3a122c9170489 0x8ec6594a8f864a 0x377e16582c90f42 0x34825e7c4f9179d) (w 0x21cc2174d21850a 0x1e5468787e89bcb 0x1fcc0ec87e89bcf 0x37b602082da9bd3)) (q (w 0xc9c69d82190551 0x21e0438c4c9bdf 0x162a469c8d30fd9 0x14dc5e0853d06d2) (w 0x8b41174c4d834e 0xe7a116c81d0a7a 0x1a145c2422f9ab6 0x30240ec6050cf6)))) (q (q (q (w 0x203441b4d5b8532 0x24525d7c28b175e 0xb45f84df1901a 0x35360688d4c97e3) (w 0x2fa2293c52714b1 0x14dc57582e70d62 0x74e0e982da8d63 0x1724446836f077d)) (q (w 0x32c67843bf8a6e 0xefc00745c98546 0x1a2a5f4c537134a 0xba430382d70cce) (w 0xa5429b85510a12 0xb5c301866c99e3 0x249c1a985fd08a6 0x114e29b89ff1a72))) (q (q (w 0x2bc0bd8c9f08e9 0x232c1cf85b709fa 0x14dc2a8850907b6 0x101e1ea840689fb) (w 0x154420384fd0151 0x34e2054c5090a6e 0x89458844fd93fe 0x21bc22989730b0a)) (q (w 0x14c463842258a6e 0x3172298c02b19a6 0x26fc106857b0526 0x14ec694895092e7) (w 0x23f44b9857d0346 0x181c30282e908ea 0x1f643088aeb0056 0x14dc62b87db0a62))))) (q (q (q (q (w 0xa5420f8b7492e7 0x265629b8dfd132a 0x2654588cc4b0f9d 0xdc4104839b0c56) (w 0x14ec29e89bf005a 0x163428489730b9e 0x315c3ed85510b46 0x1f64252802b0a6e)) (q (w 0x2c42315c7cd0a62 0x1f642a8858d08c2 0x14dc62b87db0c76 0x312c22c87ce92e7) (w 0x18ac31d87d912e6 0x1ac462b87db0b1a 0x18ae3dd85370aa2 0x18143318b5d17d1))) (q (q (w 0x154401581130c8a 0x6a44dd463b8a6e 0x74c007855506de 0x199c3318603134a) (w 0x1de2358c56b0a6e 0xef451a815b0ede 0x22344c9801f121a 0x2dd4336800f086a)) (q (w 0x232c4ff856b134a 0x35bc2aa82d1059e 0x1e6c02f86b10c0e 0x15443ea8509181a) (w 0x1894117415b8a6e 0x2424b422f924e 0x18ec11789a502b6 0x44c3228d6f13fe)))) (q (q (q (w 0x312c3ed85370056 0x1f6429b85510b1a 0x56e01581130c8a 0x1f640ad86930f99) (w 0xac3d681130c8a 0x1d1c054877882b7 0x84013836d0446 0x68c5e0853d06c2)) (q (w 0x24643cd8bdb0faa 0x74c678800f13fe 0x2fc303868b0cce 0x154428489bd0f9a) (w 0x56c3c382e90a6e 0x27945548d38804f 0x1a2c67889ff004e 0x1f343038919017e))) (q (q (w 0x56c3c382e9137a 0x142401585370892 0x14ec2528930804f 0x114c11285870fb2) (w 0x14dc2a883990b6e 0x1e1c01587ad01aa 0x2a601387cf1372 0x68c21685e711f9)) (q (w 0x23a45bb84a506c2 0x93a0adc7cd0fb2 0x26fa0adc15b182a 0x1634054815b14f6) (w 0xfbc3e685370aa2 0x1e6c3ea856b0056 0x1e6c2b58c31181a 0x16340158c0d07de)))))) (q (q (q (q (q (w 0x2a63ea85370aa2 0x15bc1f7856b0b89 0x14dc10381a3937e 0x74e3cd87d50b1a) (w 0x26520d1c1a30f35 0x16dc29d853d0cc6 0x68c0ad83990b0e 0x2a462c860503a6)) (q (w 0x14dc2a8858d0056 0x18ac01387cf0faa 0x21bc5f440a98f76 0x11540e985b7045e) (w 0x2a4230841718b2 0xac01387cf1bfa 0x18ac29b85510f76 0x23a41cc8aa2804f))) (q (q (w 0x11943e840a98a6e 0x1814332845a82b7 0x14dc2a884530347 0x2a8c0ad8b48844b) (w 0x2f041148551044a 0xe7a112c53716b6 0x295c4ca42e986da 0xe7a1b6c5370a7a)) (q (w 0x2d241b683bb17b2 0x9c1128a3b02b6 0x3140b442258f76 0xf641ed8be90bfe) (w 0x124c5ae82cf05a2 0x81c10489f30b6e 0x14dc34089e5018b 0x5a6302802b0c16)))) (q (q (q (w 0xdb63f586450d15 0x26fa0b4c3bb02d1 0xdb43408169018a 0x2f6c30586050a6e) (w 0x35445540c58056 0x31433d87d082d3 0x13f405440c58c0a 0x23a41df839b0842)) (q (w 0x8a40d3800b0a6e 0x2a65e0802b16b6 0xdb632286810fd5 0xdb405480c50aa1) (w 0xac29b8bdb0c0a 0x181c29281668153 0x10845ba82cf05a6 0x2ddc104800b0926))) (q (q (w 0xe741ec83db13ca 0x155455181cf0732 0x316235802b0a6e 0x124c3ef84350bfd) (w 0x27941b0820902d2 0x73c167839911d2 0x1a2c30385551546 0x14dc51d80c50f1a)) (q (w 0x31601587ad0152 0x7920e7c4e91b89 0x22aa167c05f0ad6 0x1e72169c7e310b6) (w 0x1e1c3d682cf02d2 0x14f41b0818905a6 0x19b449385870a76 0xe7c27b867b08d6))))) (q (q (q (q (w 0x15540d482d1039e 0x27fc3e88c470cf6 0x2a429b80c51ade 0x1eec0158027044a) (w 0x1f42062c2250f9e 0x89405480c508e2 0x1faa062c7bb004e 0x11c44de87cd017e)) (q (w 0x5a432287ce82d3 0xac11280a9018a 0x14c2054c7bb004e 0x15e466789150eee) (w 0x1f42062c5370cfe 0x12d43da416988d6 0x73c0bc89cc839f 0x15f411380290fa2))) (q (q (w 0x2d6c5e089c7165a 0xa606285370056 0x73e29e8bf112a1 0x3140bc802b1399) (w 0x15f42bd8d1f1b06 0x14dc0158685039e 0x18a42478b74818b 0x241418a814c844b)) (q (w 0x31428f82250842 0xdc4149800b1802 0x15f42bd820d1a3e 0x11943428d83039e) (w 0x1f4429b8aeb0056 0x1f42014c1690052 0x2a4014802b974a 0x1eec60680270f76)))) (q (q (q (w 0xa60e28cae804f 0x1de03b8797001d 0x2402054c3b7080d 0x1a4c3ec40c581f2) (w 0x209c61c41cf817e 0x256429d853d1802 0x2d342d285cf041a 0x11c440e42258a6e)) (q (w 0x532113c027057a 0x2c6ad414d84ca 0x2bfa005c24f073e 0x14dc2db81d50732) (w 0x9963408604849f 0xae2167c68b0c09 0x38b2073c29101ce 0xcaa034c12b00d2))) (q (q (w 0x118421f42d189a6 0xa454942d3882e 0x2c0c338402981f2 0x17fc18881528657) (w 0x2cec10684370276 0x1e9c1de84c90452 0x1f041cf86ab1782 0x222c6b788e3045e)) (q (w 0x54e3ed82eb0a6e 0x54a014c2ed0051 0x11d414d807114e2 0x54e28481130892) (w 0x1f6c0a980290f59 0x1424089844908ea 0xa601381051076 0x2efc5e081ef015d))))))) (q (q (q (q (q (q (w 0x35bc46586ab0f82 0x1de453880470a6e 0x414284883b023e 0x9c34987cd05d6) (w 0x22a43d6860b0fb2 0x1f6c0148b2b10de 0xe7c2648b3a82a7 0x35bc1758a710d56)) (q (w 0x1f34082883b0a6e 0x21bc59587d90d26 0x54c3d680c9004e 0xa63ed80291152) (w 0x54e1cf88a706d5 0x7be2d685050655 0x20c0ab815902a9 0x23ac22540838992))) (q (q (w 0x67421e41598a6e 0xcae281845a8453 0x35d21b5c9c90f0d 0xdac3e6436d9396) (w 0x1f44505878686d7 0x26d40ba8162873b 0x56433386650cc6 0x2d5c29b8a3b0c0e)) (q (w 0x9c15e88af0fb6 0xdac31682f10846 0x27b2178c7cf073a 0x2fc3e7439d8076) (w 0xdac17883b78fb2 0x1a5458b42f18f0e 0xb241ce82c686d7 0xc5c5ce439d8502)))) (q (q (q (w 0x2dd2060c4f90182 0x1e1a14bc623052e 0x76c1788881136e 0x301c16642f18c02) (w 0x215430243178592 0x101e3e8847107b7 0x2fca21ac4711361 0xefc62683d7040e)) (q (w 0xa6c0be84710a6e 0x89c21a84c10d0a 0xd043e8840713be 0x1f442388b60844f) (w 0x89e1788787044e 0x89c0138dad13e5 0x1e1c3e884711362 0x23844148aa2844f))) (q (q (w 0xaf43e784d907de 0x28ec29b87d5004e 0x81c4e043d7844e 0x284c5a485b7073e) (w 0x275443a83d710de 0x14dc51d860510de 0xf5e17886010fb2 0x18b42848653059d)) (q (w 0x2d7a167c22707ae 0x10d61508407864e 0xa6221bcd6f0fb5 0x2754626800d0412) (w 0x14dc1df8b7503aa 0xaf41cf86250832 0x10dc3ed862d004e 0xda417883d7059e))))) (q (q (q (q (w 0xefc55b87cc877f 0x1f3c11383d706c2 0x27542c38968877f 0x2d6c5e088e903aa) (w 0xefc01382bd0a6e 0xefe1eb862d05e2 0x28ea1ebca13073d 0xb3c3ed81a38346)) (q (w 0x161c10f42cf877e 0x172a10fc24b015e 0x49c10f877904d2 0x1f543cd856b05de) (w 0x2f045c68baa824f 0x16bc216836116b6 0x245bb83bd024e 0x163415e8b3f03aa))) (q (q (w 0x1f6c6b788cb1476 0x14dc2848027115e 0x2fc3ec84a50816 0x11a43e7846f0f9a) (w 0xb3c3ea822707de 0x1d243ec412785e2 0x182a10fcc851716 0x11a40578af9024a)) (q (w 0x1f6445787cf0302 0x1f6c10f85d31816 0x315c3e6853d0772 0x316c2bd8c4f077a) (w 0xbc401385371476 0x100c1cd8399044e 0xe6462d4125824e 0x2d1422d421f8736)))) (q (q (q (w 0x22bc3e7824b88d2 0xfc463887d9094a 0x15ec62b89370fb6 0x1de4013829b0a6e) (w 0x49c10f87cd024a 0x1f3a092c22705e2 0x2e2c5ab87d915b6 0x4943d689af190a)) (q (w 0x89c013821f0f9a 0x1a5c5824125824e 0x2fc3ec88af0fb6 0x20643ec421f804e) (w 0x2cac3ed84d9199e 0x1f3c10f87cd08de 0xb3e0938227024a 0x1064104829916e9))) (q (q (w 0xe7c00689bf092a 0x28ec2d181d50b9e 0xbc401382bd0a6e 0x1f3423789d513b6) (w 0x89c09287cf043e 0x290c1cf421f824e 0x87c29b85510b46 0x49409382cf0682)) (q (w 0x15442d183d6843f 0x49c092821f0a6e 0x35bc2d8824e824b 0x1e1a093c027057a) (w 0x10645d84125824a 0x89e0bd8cd6843f 0x145a127c9e31781 0x19cc60e42999916)))))) (q (q (q (q (q (w 0x16dc12c80aa859f 0x3ec4d1425997f6 0x1a2a07dcbd7001e 0x2dd429e863f0b9e) (w 0x110415682b11962 0xab629b860b0c0a 0x112177c5a318b5 0x2f02022c5fd0872)) (q (w 0x193a178c4470562 0x8343458333008a 0x10e41b480e30ba2 0x17f420c82ef05e2) (w 0x27cc0e882ad0bea 0x182c30285371476 0xf545e4404581f6 0x2d845518a3b1746))) (q (q (w 0x2e945eb85370636 0x1542022c7ad008a 0x14dc47487c11052 0x2e9401382bd0a42) (w 0x181425f84bd0962 0x1a2c6b787c081f7 0x1ed429b860511d2 0x3ec26584b90992)) (q (w 0x2b7c5bb4045808a 0xd8429340fb8a6e 0x28ec07d842d0b5e 0x1f34252840b0a6e) (w 0x1f6401382bd0fa2 0x22a402286050d16 0x1f3a156c7cf0f5a 0x11415682f194de)))) (q (q (q (w 0x9c15e8b84855b 0x9943d68b611152 0x2e12156c045055a 0x22a401382bd0346) (w 0x68e15687ad008a 0x962199c61710cd 0x14dc465839f077a 0x28ec5a48aa2877f)) (q (w 0x68c1eac86f0a6e 0x134422d41a3855a 0x1f645cc897c855b 0xdc41dc8d830f9a) (w 0x2d540d282b1055e 0xac51d85cf16b6 0x18143058ccf055a 0x2d5415882248057))) (q (q (w 0x18143058a3b0b9e 0x68c02287ad0056 0x5e426281508057 0x168c2d2820d1802) (w 0x11d44f8830f1b86 0x14dc01581250226 0x31445e040458f5a 0x11400482af0a7a)) (q (w 0x27c41768a3b03aa 0x14dc3d68027057a 0xac092811308ea 0x54629b824e808b) (w 0xaac5ba8a751709 0xe6c21081510342 0xbb40ea800d01f6 0x3ee01382bd0a6e))))) (q (q (q (q (w 0x160c26182af0ca1 0x16c457d41a391f2 0x308a112ca6d0c9a 0xabc11284b30c86) (w 0xdc45e08b5b0556 0x2407d8c3b0346 0x9c15e81d5001a 0x180c51d82ed0a6e)) (q (w 0x49408984750f5a 0x5645c2400d8056 0x343038c470d02 0x9c15e8475008a) (w 0xac3d681250226 0xe5a006c02b02b6 0x11943e7404587d6 0x13fc46f40fb8fa2))) (q (q (w 0xc445e841598b5a 0x8a43d3819d0f06 0x2d420d1c5371b86 0x5a400641d58c06) (w 0x26cc3ed400d8056 0x136433687da82d3 0x17d4204845109a2 0x9c0928105001a)) (q (w 0x135c253869a844b 0x2f343e042298a32 0x286c2d688a7088a 0x89401389b30fb6) (w 0x44c224847501f2 0x34284802b024a 0x13411442258f5a 0xfbc53f81211092)))) (q (q (q (w 0x29fc3d14229820a 0x1f6c5de81050452 0x3409280271366 0x8943018b530fb2) (w 0x44c22484750f5a 0x34284802b024a 0x55c4348958844b 0xbac1cf84c900fa)) (q (w 0x5a43d680f903de 0x44c2248475004e 0x1de40b585090056 0x494006822502da) (w 0x7560ea8b5282d3 0xa432981a30d15 0x11d40ea82ed1166 0x142409281130892))) (q (q (w 0x5a43d6802b001a 0xa3c18f83208053 0xbbc4ac820d0832 0x14dc6e18a3b0b4a) (w 0x5dc3ba41698f5a 0x2fb4413816b0192 0xe7c3e58959063e 0x83414788d5099e)) (q (w 0x28ec2d287ad1b86 0xac092811308ea 0x68e29b800d0a12 0x25640d185f51421) (w 0x370c1068169051e 0x5a651d85a50f5a 0xefa0d1cc190019 0x9a453887791052)))))))) (q (q (q (q (q (q (q (w 0x1f5451d88f70346 0x44c0ea84750f36 0x494284802b0f5a 0x343298027057a) (w 0x1bbc2b88b0a83ab 0x99c5008cdd0b8a 0x28ec0d1858d04c2 0x1f643ea83ef0ad6)) (q (w 0x75400680270f36 0x2de20b4c16903ab 0x2ddc3018d1f0012 0xe6c27c8dc511d2) (w 0x14dc01584610f5a 0xe7c56781508013 0x25643e78d6f0012 0x1eb40148a3b0b5e))) (q (q (w 0x244a004c1690fb6 0x35bc2d780090ce6 0x2ef40b487db1476 0x240a004c1690fb6) (w 0x7142aa402999ee 0xbb429b80291526 0x2600480298f5a 0xe7a015c3d908b9)) (q (w 0x3e443682eb0106 0x16b43d6825712b2 0x8b2041ca3b0012 0x21b4538899b02ba) (w 0x68c12e82690ef2 0x20c187879b0faa 0x199c2d686071196 0xa400685090f5a)))) (q (q (q (w 0x3651d85370012 0xa400681d50fb5 0x1f62014c88b001b 0xd043d68c850ee2) (w 0x2400680290fb6 0x3643f8c1c8013 0xa629b89dd16b5 0x2414d80710f9d)) (q (w 0x37c2041c1250226 0x20c230867f175e 0xa2c1828aa282bb 0x2fca0b4c15d0a6e) (w 0x26fc1dc820710a6 0x5a4005858316b6 0x2414d8027057a 0x57429b808308c2))) (q (q (w 0x16dc060839e8017 0xa6c4df85510b06 0x82c10485370012 0x14dc0608aa282d3) (w 0x306041815d0016 0x67c007841f052d 0x3454060839f02a2 0x574041800b02d2)) (q (w 0x23ec09d81548017 0xa42c28253041a 0x2f046c1894f0732 0x345420f800f033e) (w 0x14dc2a8812713e6 0x2414d808308c2 0x1f32014c15d0016 0xa424d80c19296))))) (q (q (q (q (w 0x3c0cf8bc106c2 0x15440938d15083e 0x11840ae8537024a 0x20c00580090536) (w 0x2c2a883d908ba 0xf52005c0830a6e 0x1c43e7800b199e 0x49400481130536)) (q (w 0xa0421a82ca8017 0x1c600587d88053 0x49447483610181 0x20e29b800b0012) (w 0x96418285031269 0x20c0a883bd0332 0x232c092816d0ef2 0x9c15e816b1052))) (q (q (w 0x20e28485371476 0x24d45e0898116b5 0x1a2c219850306c2 0x5ac0418bff03a6) (w 0x2c013829b057a 0x2406a84230a12 0x274c2dd8a3b024a 0x23f2005c4a507de)) (q (w 0x315c3ed86111236 0xa0429b800b0faa 0x49425280d5004e 0x1162005c0710012) (w 0x2c3e6807188c2 0x20e2788d268017 0x2e3e7800b0fa2 0x41400482811991)))) (q (q (q (w 0x14dc01381250016 0x1bac3a08c888013 0xa0408282cb0356 0x9e06a87cc8017) (w 0x2e140889d0015 0x22744a987410dd5 0xbb43d640c18502 0x17341d28c54824b)) (q (w 0x130407241278b8e 0x107427d814081cb 0x54636b86088283 0x2eb44c7415d8d3e) (w 0x68e622898e82d3 0x19a42ef860f11fd 0x7565538d9e83a7 0x1c4a0f7c93f0f59))) (q (q (w 0x17d422142098a0a 0x154068811e8417 0x8a644387ac844b 0x363426f83450911) (w 0x306c5008a4119ba 0x2a5c2e5422d8c22 0x229c6b3424f8b2e 0x95e30a8d2084a7)) (q (w 0x1eb212cc89f0f59 0x140c58340f981f2 0xa5e0768b9e8517 0xaae2648369088d) (w 0x1eb2075c0eb0f59 0xa443d642b192e2 0x165c54a85ca8523 0xbbe14185c885db)))))) (q (q (q (q (q (w 0xc1630889cb064a 0x30f2187c2190ab5 0xfa41c7431187de 0xcdc3d6431f9272) (w 0x6560ca87ac8643 0x1eb2159c2b30f59 0xad43d642b7856e 0xb8e17187ac856b)) (q (w 0x1eb2079c0f30f59 0xaec3d642b98572 0x3d607a87ac8577 0x1eb2070c0e10f59) (w 0xb843d642df85be 0xa3614687ac85c3 0x1eb2147c28f0f59 0x6743d643318662))) (q (q (w 0x6860d087ac833b 0xbea0d2c1a50f59 0xa6c17942fb8536 0xbde14d82f685e7) (w 0x69a17ac29b05e9 0xa6c19f41a78536 0xabe15787ac866f 0x30a19fc9590f59)) (q (w 0x28743d640c38536 0xe6e51087ac8733 0x1eb21d2ca5b0f59 0x2c243d643bd8eda) (w 0xf5655287ac877f 0x1eb21ebc9030f59 0x21743d6440b96e2 0x10d647987ac8843)))) (q (q (q (w 0x1eb221bcbf70f59 0x320c3d6443997aa 0x110e67687ac887b 0x1eb2225cd770f59) (w 0xa6c3d5445397be 0x11be52c87ac88d7 0x1eb2238c29b10b5 0x29f43d64489942a)) (q (w 0x124e35487ac891f 0x1eb224acb530f59 0x30ec3d644979726 0x12ce14d86448963) (w 0x1eb225acb8b0f59 0xc6c3d644b98c82 0x38e07187ac8637 0xf0a25ecb4d0f59))) (q (q (w 0xce43d643c38536 0x12fe47787ac8673 0x1eb2261c29b1675 0xcec3d644d7984e) (w 0x13a666687ac8677 0x1eb227ecb150f59 0x20543d6451f95a6 0x31606287ac8a43)) (q (w 0x1eb214dc29b1b9d 0x370c3d640e781ce 0x10c42f7896a8a4f 0x1f8200bc017002a) (w 0x219a298c7e50012 0x184432e881907a2 0x168e529811e8ab7 0xaa2086c6b90219))))) (q (q (q (q (w 0x25822d8c0d717fa 0x340c0f345b78ace 0x174e0c582a88ba3 0xa0416588571a91) (w 0x180e1a185d68bbf 0x15ec2f183b10a85 0x18ae0688d448763 0x62c46e83430bbd)) (q (w 0x2a546bc45df831e 0x33cc2e38d6d05fe 0x36345008a411a76 0x3604337463b8c22) (w 0x17e422e463f8ce2 0x190e27f8d550c83 0x14c629880bf0fd9 0x17fe313828f0bfd))) (q (q (w 0x191619f89f508dd 0x193614783310571 0x194622f84171199 0x2f72331c39b0a7d) (w 0x3c44d1466588da 0x199e0bc8cba81e3 0x8b2334cd1b19c5 0x3014520422d9896)) (q (w 0x78c10a8d3a8d03 0x20e210ac18b064e 0x11243d746858af2 0x1fec4c687f08d27) (w 0x26343d746958fce 0x1a6e34a87d10f9a 0x1a4e34d86930fb1 0x1eca34dc0bf0fb1)))) (q (q (q (w 0xfcc296877910c2 0x1f542b385cb07be 0x188c1898a168d53 0xbc42788163041a) (w 0x26b45b188c28627 0x16040ed87bb05ba 0x1ac62fe845c8b03 0x1aa442f83130b02)) (q (w 0x1eec17884f10ca6 0x9fc2fb8c3e8627 0x1f4c4fd8d9a8b03 0x3542c082dd135a) (w 0x1ecc29484670f0e 0xe9c1f9877910c2 0x172c2b783df07c6 0x218c3ea85670b8e))) (q (q (w 0x1f44278869b0626 0x1f64178844b03b6 0x1f440bc87bb0846 0x17c67f87868627) (w 0xc4c3cd812f03ce 0x108c3ec82f10fa2 0x8dc11d82430d26 0x4be1a08233068a)) (q (w 0xf0c29685830d0d 0x10c41cf83610802 0x1174204841d098a 0x3543bc812302d6) (w 0x13c429b8b650b6e 0x1f544c687cd0ca6 0x1e6c02f80090fae 0x4f620e813c846f))))))) (q (q (q (q (q (w 0x35aa11bcc0d046d 0x24ac32f859704ce 0x27ec0d483410cc2 0x1e6c17d88b905ae) (w 0x10bc2188c0d0752 0x112422e85fd0812 0x2d9406a80090226 0x1f342848237078a)) (q (w 0x8de3ea84f1131a 0xba43b185870a75 0x17f420f800f073e 0x1f6c6fe8cb91936) (w 0x2d9417d8537046e 0x190c0ed81130012 0x2c6211bc2370fb6 0xaf411b89ad09e2))) (q (q (w 0x1a643648172846f 0xf0e0c58e188627 0x10bc21983ab1a11 0x14b61d685748897) (w 0x23ea2c0c2ed1b71 0x192432588bb0b66 0x90c46e45878c3e 0x9842e5823f847e)) (q (w 0x14b46b942438ad2 0x9841ca452d8402 0x16ce5938792872b 0x443c5816d0ef5) (w 0x10641cf45b38b66 0x15f40d085428833 0x34745b7873e8b8f 0x344321c4d9020a)))) (q (q (q (w 0x158c0d986688d27 0x13644424669820a 0x1ae65b581908d53 0x1cfe20b845f1789) (w 0xd1a3a0c67d1711 0x10443888451020a 0xd7a15fc8d9057e 0x68415c4747806e)) (q (w 0x2c2c4eb8a548e93 0x1d543ab893b0d3a 0x15d6319857519ea 0x3123b6c23f0cb9) (w 0x86c2ba40c585c2 0x1dbe2648b208aeb 0x293a27fc4ff0f81 0x37842f483231046))) (q (q (w 0xbfc2ba47718cb6 0x369c25289091b1e 0x2ba22bac6111032 0x4f23bac89b10e6) (w 0x1a34674413d8c4a 0x23ec66f8af30a06 0x1dde0048865067a 0x17123bdc3ef1b25)) (q (w 0x18c094478387c6 0x1e5e06a839c80c7 0x36623cec40f1abd 0x1e8e2c782ed197e) (w 0x46c34f8d191951 0x1b041c7840f0026 0x24ec1b183e7194a 0x24241be821b1986))))) (q (q (q (q (w 0x135426d84a51b4e 0x24a23d3c6110ac2 0x8d46cc47ab807a 0x128c27247ad952a) (w 0x11723e5c49d0f6b 0xd8c5b547e1883e 0x10cc00e8191081a 0x1f9606a892f085e)) (q (w 0x1e8416681b71505 0xec42341b78202 0xee40a647a191ba 0x35c697414d9b06) (w 0x293466d840f006e 0xfbc1b189790866 0x20565148cc28773 0xe8e21983a311ad))) (q (q (w 0x1cea351c6a30571 0x15b4637473b87de 0x208e27a8d7e903b 0x1db2413c0bf0f5d) (w 0x22bc34d476d868a 0x94e07b82529053 0x279a0e6c1cd1865 0x3e463a88398d1a)) (q (w 0x214e66c879a9093 0x74a244c4890f35 0x20d422b41d38936 0x215633d846509de) (w 0x119442a8b49163d 0x4c3a348558012 0xdc6544747871e 0x255a42dc38f0026)))) (q (q (q (w 0x404348485d894a 0xd44a1410181fa 0x1b6c08089291a1e 0x257a01ac6090d9e) (w 0x1ef236dc345070e 0x5340ab485f9636 0xe7c1748b40829b 0xd6140803485d3)) (q (w 0x1e6a430c03d14bd 0x7f43cd419d833a 0x38414882b683fb 0xa462fe82b281c3) (w 0x21a636084e50a29 0x18243fc5f70569 0x19c3cd48858ad2 0x1996076866480cf))) (w 0x24a20fcc1f90f35 0x104c0c78407089a 0x110f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(4,2040039),(5,37782141857665005685907481),(6,9445881522748397461724),(8,139102516093015),(11,3136185197056112009221),(17,66498447197157976790220944),(19,116551789518869),(20,309501634506904309066553769988),(21,131406069645519),(23,7231862348606625349765),(26,30830744594392693826854916),(34,1837518131426869265),(37,3837138962656239230983),(44,436871705521192977),(48,66527433515093),(49,6789122479188067098759),(51,84121834545192),(52,7969714099905478410385),(56,16711868629),(57,141304224686200),(59,8117526762517664243846),(64,1315075283132653589),(65,16711950551),(66,9445746396616225120416),(67,4686035998007800537113),(76,113260906021007),(81,4686035995257410584622),(82,6494042131851214160008),(83,7674566190327542120583),(84,1080995317242536077),(88,572025878461775924),(90,3837138962656239214599),(91,1751951388109856789),(92,129756533653668),(95,16979255381),(96,309503145848709327832360493081),(97,100067571884085),(98,117110270533684),(99,945858736420978835),(108,563003834994483255),(110,3099287203109908037636),(112,828752501658509364),(113,1017911383931650100),(114,123709555384467),(115,959370085729984564),(117,10268876852),(119,828762947891282052),(120,990910679572750469),(121,117108257234996),(122,10000310324),(124,14295408692),(125,136903761068118),(128,1751930493294796804),(132,391843407506776071),(133,6567824606745649446964),(134,14757782581731278340102),(146,136901614182452),(147,2292179711696996158189207577559084),(151,4686031507602916499503),(153,1144046254868324437),(155,155037179813915),(158,140202833830103),(160,1126020867820282043),(161,34156139369251540314693640),(166,623989487468036877527215669388),(168,122104643975297196517171204),(169,8043753310768690528389),(172,9445881522747994726607),(173,136903762042976),(174,210466431364069377427413975044),(178,999903583431557262),(180,136903627808965),(184,139104932995124),(195,2576145820408806596963043438116868),(202,95119098552372),(205,3320796782121629925382),(206,11073388584),(208,11611185204),(209,75263565330298909039140967),(210,11074052148),(211,774711505958502453),(219,18740600954530314533937159),(220,4685941425712012869679),(223,3320805788220366635047),(228,999912929481662609),(230,100617260753031),(231,436896998315434009),(233,5192928280801425454351815676395645),(234,34155991687203214269472790),(236,123703179010133),(239,102266125279367),(247,846777896961876020),(249,563003285440184340),(252,828753601908244520),(254,828759099466383400),(258,38387969849055071787474988),(260,1148531717184946321),(261,1130522268021588116),(266,38388006927186405009727526),(270,69827377356839),(271,120411020501140),(272,12819341489),(274,29138736037893),(275,936832844864520327),(276,101708315557912),(278,314474553079809160783900344375),(279,9408970005357451133102),(283,8855477610603995389977),(286,30239925592079),(287,61026586763311),(288,684597726600118325),(289,36574175367821401210085417),(290,38387453335714109019439118),(291,9408970011955728621740),(292,247727118711201797),(293,9187446906746391199824),(294,1153061707239317694),(295,4685981958661032509487),(297,118211795861637),(298,122060555886739),(299,4612127419023585878035),(300,123709488275508),(305,119687825367244666030006296),(306,139104932864216),(313,1085487370991141009),(318,1144040757646008425),(325,1153061708514386092),(326,12282388532),(327,12550823988),(328,950362887817560116),(331,972894631594926233),(332,307038449625372706996845379616),(333,614083548195143309218628640821),(339,3394583748519789887508),(341,118761551667348),(342,14497275999),(343,103916265316404),(344,136901949841460),(345,846777896962129972),(346,846777896961998900),(347,828760198978109492),(348,846774597487591476),(349,846777896022474804),(351,1416249785052182629973454309323359543273832473),(359,1148557009912316124),(360,53332421566486),(361,1121517267924459716),(362,4685981958108659130390),(367,101717107875892),(368,101717107744820),(369,136901614297140),(372,1085487370789486725),(373,17114554581),(374,4686022496006152257583),(375,18136064248735107538690054),(376,16980295892),(377,833265997897203765),(378,1116994424628641845),(379,1116994424628510773),(381,1116994423688986677),(386,314474553079579449162203340806),(387,855784546460835975),(389,4575211414528975290444),(391,38387859393793699971702821),(392,563012082338209833),(393,3541923490836615577604),(395,2287643987311497232388),(396,9371945888629166178446),(397,1017930623573082164),(398,69272856854552),(399,4612235519711314026504),(400,12684992564),(405,17114530007),(408,12685107252),(409,38387933104204405648506956),(410,633902377916805768217620832278),(411,1135011022429847605),(412,1139508573870653492),(413,9335065899184054960180),(415,12685000756),(420,174830805049398),(422,140202699579596),(423,4648863265240792809516),(424,12819292332),(425,140200551833772),(428,69825095983126),(431,224851335888900),(437,3763523143486863884292),(438,2535603291982183741980529763196974),(448,1085494518957334694),(451,572025875844210733),(456,1842001386330562566),(458,4169432591649823121449),(459,224306412503116),(460,1022420481855488052),(461,1022418281489924148),(462,25995041347460474903658517),(465,27808430162463454560198676),(466,14429610036),(471,123710025187532),(472,1153054009516753060),(473,9445746394417134674080),(474,1787976884513071108),(475,14362312789),(476,18777455063629804338421861942492241973),(478,66498890031595289398247476),(479,9445881516150320767028),(480,860288146155643045),(481,4021858611570007154696),(483,110621398517234025747955790),(484,418881500093194260),(485,572024229395554336),(489,382835108136296470),(490,1139542110049198132),(491,10000318516),(493,139104932790368),(494,1085494518219399313),(498,1837530776884428881),(502,1892391),(506,4169459613798484017169),(507,309518863286488021993932832784),(511,1135039055815188585),(512,123709689569425),(514,72846082459336082153635976),(515,309503447969474753250602401796),(517,101167352094772),(522,14351972260597132320786),(524,117112150016204),(525,123709756153998),(528,8302025742199402209332),(531,4685981958111276490793),(538,828762947757178932),(539,1148550408010080308),(540,139104395993140),(542,140754468692020),(545,100617059246132),(549,21103705443539299784353635982117109780),(553,91267921264692),(554,8523413694331284504783),(556,14497276117),(565,8264825944947502260245),(567,140199410892852),(568,8855121764102300934165),(571,1148555909192319142),(577,38387859393796452441759781),(578,3542193743102302847003),(579,14757823148216879308818),(580,103366374359080),(582,140754468700334),(583,828757999954894900),(584,140204444491991),(585,1139511871801598004),(586,139102516609076),(587,1153061709319774260),(588,1139548159443656878),(598,36876001039406278252265522),(599,238713322386694149),(600,139103388934196),(601,1139537709519003701),(602,136903627317300),(603,33854018585804027250196524),(604,9482766002593492795444),(606,132506319167540),(607,846777894948618292),(609,76171182140351087295758389),(610,15101305038),(615,16175128783),(619,1013430326977044532),(625,7315431461),(626,4649007398023202455628),(628,101167352037428),(629,314474552489441285133971152949),(638,1130504672546816052),(639,9408843900169972523205),(643,25389656068923175989297158),(653,1764713253186938012756388855562244),(655,1139528917520515124),(656,104465954168884),(659,132506654711860),(661,9445746396066469290144),(662,13429792697192867651637),(664,9335088446873300566118),(666,26106183779),(668,414377898989232148),(681,68725852823612),(683,130857387286663),(685,38388006891177951707627582),(698,4686036006254808907861),(699,4575283464424686731308),(704,172884214058004657791356654391719614857274),(707,140754603188460),(713,572024230469156911),(719,1144046255204147305),(721,14646962506250126950404),(728,46733271146501),(729,529902717722496021592265203745),(730,77078245453459833969164448),(731,66528037117969),(732,5152328798668263857952305454391436),(737,563000534983155748),(739,132504305901620),(740,18135842874295424141959174),(744,71939609680703183319801864),(745,270245117720600596),(746,1040435979809603719),(747,314454301432251563378183651334),(748,1148550411634614478),(751,38385424153325907137044505),(752,9445881516149381390512),(767,1148542163887808564),(769,314455812589526081664652034054),(772,88254721026087579625398276),(774,1121528813467402393),(781,68726725247027),(782,7423673909982550660257605707481129),(789,238718270792998917),(792,563017579627978772),(795,623994324093756107126853312634),(797,4686036006805437251688),(799,77078171666487937311948990),(800,15235530967),(801,38386973832958182785490948),(802,77077138351539348116217908),(803,1787958190802116614),(806,102815344263220),(808,8302025744948517314766),(810,122106193763040056035655730),(817,882806693041438772),(818,123709353820313),(819,1153054010859307213),(820,38387859348748908074704921),(821,16108011625),(826,3099161102320341663748),(832,314474552969038610054706028588),(834,1139543211977121980),(840,213856219611140),(841,314466089639593440526574231573),(842,1134975282261442644),(843,17114587340),(844,218254266122244),(845,8322211925),(846,213858904293420),(847,222652312633348),(848,8855121781695761948710),(849,56826081301418733940015156),(850,617055278336606225),(851,3350797),(852,572017632325853206),(853,1062973771504853198),(854,3252501),(855,14967038078),(856,14899929267),(857,3186967),(858,69825297096763),(859,3252503),(860,27203708975702418741567492),(861,3350807),(864,53332018831392),(865,3350811),(869,3318049),(870,3350817),(872,3219749),(873,3252517),(874,468425493705162760),(876,3350821),(877,14905541237433698803765),(879,3252519),(880,123709421158521),(881,9482765964655509372982),(882,3350823),(883,216057927548972),(884,140754468946125),(885,217707194990636),(886,213861052039244),(887,222105241501740),(888,224854020571180),(892,3350833),(893,216060075294796),(894,220458121805900),(897,17531453724441157293981700),(899,3350845),(904,3350847),(905,999912929481719953),(907,3252549),(908,2662693),(909,3187015),(911,3252551),(912,3318087),(914,222657145061452),(915,222854899623069623167546884102),(916,217709342736460),(917,26643054691),(918,27381252195),(919,26374619235),(920,382819713698390024),(921,27112816739),(922,1639371844329447468),(924,727939572995847766944275300358),(925,558508482442772561),(926,3318109),(927,123709488275604),(928,1148550411231813822),(929,17114734694),(930,3318111),(931,15089905070640688439314),(932,846774598091571252),(933,3187055),(934,3285359),(935,65289853454961072554352700),(936,18135842856281025699545094),(937,136354543091924),(941,9445881522749269876959),(944,139102583955577),(945,1148519072331612332),(948,62127776014353),(949,9408924968811891458255),(950,572024226576769071),(951,7859236316688711581841),(952,626468994618899092284591743001),(953,3837170492802037260324),(954,309510702373046261654355296300),(955,5132043912277876361743058515452049),(957,544997684701659233),(961,508967238281003087),(971,3173222820734921252885),(972,3320765255822310834192),(974,549493036313665555),(975,117661972242536),(976,34088551882759),(977,4685981958661636489263),(978,972894631259308211),(979,2576175541247722066849163477950510),(980,126458871332960),(981,30240126844935),(982,4685968447862754123823),(983,139102583201876),(984,77380661380305079072579744),(985,139103322218702),(986,311990209856341742286021501006),(987,3173110225794890932244),(988,77078245453459833969107104),(992,119861063303365),(994,51682885427219),(995,1139537712002826423),(997,38084742414104216319205454),(1008,14899929235),(1010,27808430148938912588169241),(1026,9408879933364500881543),(1030,1139543212379840724),(1032,1139548160517644476),(1033,38387896246718663949074440),(1034,14647129172425581174790),(1035,76473450434700800018735264),(1036,69827377741886),(1037,15436030057),(1038,544961945942671367),(1039,563009333223923780),(1040,314470925601283958557255327788),(1041,9445746396615620690065),(1042,382838957366747161),(1043,139102583201879),(1044,572010484829167671),(1045,1153061707238989984),(1046,572019281593229374),(1047,391843406298685460),(1048,572024230469492798),(1049,8855477611154355396805),(1050,1153061708313116883),(1051,1153060609606951132),(1052,76776124715054913644306484),(1053,53327991848977),(1054,8522967767039405907993),(1055,1139531663681945745),(1056,28412966872728175315566596),(1057,14295408774),(1058,1130524467246309524),(1059,34088551882774),(1060,76776124715054913040326708),(1061,131956428488736),(1062,999899734268543136),(1063,136901614051368),(1064,3099161103420054618116),(1065,130857387352104),(1066,9408961005855583166655),(1067,571987392802971689),(1068,1013428675763445896),(1069,31435023095305515644919826),(1070,563009333559468052),(1071,9298113876332685008950),(1072,387339256311463940),(1073,141303419248764),(1074,76473708756679523212951740),(1075,3542202753600629358668),(1076,311990209745647764845791658016),(1077,123709353566344),(1078,17114325164),(1079,140204713124056),(1080,1148555359436914863),(1081,37782363340203724858834988),(1082,141295700902008),(1083,4686022496006420889647),(1084,140200082071730),(1085,1148550411634614491),(1086,101708449775640),(1087,1130506872912248884),(1088,101712878960664),(1089,136904298914002),(1090,544997683157966889),(1091,309511307020355952962512953381),(1092,1153061709319864508),(1093,17114734823),(1095,1040455772629491847),(1096,3172948079714691497988),(1097,66526292647977),(1098,30240126828564),(1099,1153060609002799292),(1100,101715093651496),(1101,3320765255823988736044),(1102,562979093835259945),(1104,1315084628981489668),(1105,1153060609002799278),(1106,1139529467276443796),(1107,14832804046),(1110,10402971780),(1112,15053106167432971141196),(1114,15101264087),(1115,16107118697),(1116,116010826260646),(1117,16980353230),(1118,382843355748802580),(1119,572019281996005438),(1120,8892267488468502978696),(1122,15167946861),(1123,69827377725500),(1124,15168315597),(1127,9372080965826292457557),(1128,10268876934),(1129,1139537163924217958),(1130,1017933926738911410),(1131,27808430148951556166459412),(1132,33854018585810625662386222),(1133,121502545199184),(1134,34088551882790),(1138,31131979875570177766735876),(1139,3320792278522472734724),(1140,1135039062660972740),(1142,9372081020809457844379),(1144,32989040255012),(1146,137453853434069),(1147,16980336855),(1148,139103389196452),(1149,16980091054),(1151,130300517498972),(1155,1139528367697477686),(1156,69827377856604),(1157,62128917299292),(1159,54431530385428),(1160,37782510954677715259981856),(1163,69822679752751),(1166,62128917299232),(1167,62128917282848),(1168,1153054011731607725),(1169,1148554810352132309),(1170,833265998501306502),(1172,30240126844950),(1173,508933148923707417),(1174,5963285945831363350983996258435077),(1175,414377898519330841),(1177,1017903684128571477),(1178,140202632241312),(1180,68727664648261),(1181,4132561614353581309996),(1182,855785096552497324),(1184,283758665985802284),(1185,88859811125191751070040070),(1186,140204712927454),(1187,1148557008704381135),(1188,382836208453320729),(1190,139102583201896),(1191,124259042361493),(1193,32989040254996),(1194,4058752127206357917734),(1197,68725651431484),(1198,563000536661000252),(1200,62129386627089),(1201,124258572673188),(1202,116561924366501),(1203,382843355278901268),(1205,382835108740366361),(1206,8707709976289488437393),(1207,990895282383364229),(1210,139104060399804),(1211,69825297104947),(1212,53332018872397),(1213,1004371442890612768),(1215,30238717452295),(1217,15089720408761308700718),(1218,4612240023311276949550),(1219,76775681912113108056670382),(1220,27808430148951558582378502),(1221,9335025395928628052116),(1222,15101255893),(1223,136904097587413),(1224,1013428677844279441),(1225,124259109470341),(1227,1148555359906676919),(1228,132503634845841),(1230,563000534983155732),(1231,8892267487368991350926),(1232,53332622385169),(1235,14295687315),(1236,11678351515),(1237,127005875298344),(1239,136901614051380),(1241,8522967772538641768473),(1244,136903627563161),(1249,986405429000274068),(1250,104464343261326),(1253,563017031214342189),(1255,563012082338537504),(1256,1153061707238965408),(1257,563003285440167968),(1260,999899734134227086),(1264,77380587593326033843429396),(1268,972895731307806868),(1269,136903627808952),(1271,572024230469492830),(1273,1892518),(1275,69827377741871),(1276,14497276051),(1277,29017724939481407440912404),(1278,8338919220998489505940),(1280,69827377872990),(1281,9445746394417134698656),(1282,77380144799408473029337248),(1283,972894630654484501),(1284,8523849807),(1286,508963937061052424),(1287,3136320334185749331972),(1292,572025879736934494),(1295,108308875313160),(1297,1148536116372553888),(1298,999903582626250897),(1299,1148541614534877394),(1300,1787975784867209222),(1301,4464575966839121977352),(1302,50583239294995),(1303,1884247),(1304,50583239565331),(1305,76472675504764283819761758),(1307,53198897996225465208152199),(1308,544758604907153001017950543893),(1309,1949927),(1310,10847144930335655264275),(1311,131951059410985),(1312,69827377872958),(1313,122060489080985),(1314,136904298914005),(1315,138004548583588),(1316,463901000940683289),(1317,1130504673821712478),(1318,508963939007627272),(1319,16980090932),(1320,8707881108122894729257),(1321,1787959290313760772),(1322,69825498669118),(1326,279807698175818431620207411216),(1327,3173083187703512612868),(1328,4575283472122610548780),(1329,68727060734029),(1330,34088551653395),(1331,53332421550148),(1332,572010485097603104),(1333,1153061709319692478),(1336,1318928),(1337,123709353918617),(1339,8214690355266556165292223898001429),(1340,17114521810),(1341,1067415241476603984),(1343,22542136057878),(1344,4685981960860727042128),(1346,4612172457768168833068),(1347,567488191557648428),(1348,567488191758975020),(1349,29139474259987),(1350,14497276111),(1351,68725651234869),(1352,1623493642813708484612),(1354,69827176046639),(1356,91883048268161378104475664),(1357,1824004580007124998),(1358,4132331908230449299472),(1359,314470621930798349222781698064),(1360,1148557009375387855),(1365,68725651152941),(1366,382828510462550021),(1367,1135029716073300092),(1368,37783101318059662709833774),(1369,9408924972110761820336),(1370,508963937866588197),(1372,96114288681857373186736174),(1373,1076490610653593680),(1374,141295700902000),(1375,990910129817288852),(1376,3099363781346339233798),(1377,22542136057876),(1378,468427692124086289),(1379,508960090381574231),(1380,247720521641435143),(1381,468396903785209861),(1382,631425591586668718407550746814),(1384,122604070346814),(1386,1769943792292634630),(1387,222657145135180),(1388,69826370846779),(1390,8892262985418631422092),(1392,68725181653069),(1393,572025878663061551),(1394,76473450268042321884119180),(1395,1139515171947372722),(1397,1085494518957400239),(1398,1148548762098712766),(1399,68725986926624),(1400,14899929301),(1402,68725584339012),(1403,1139540462862303419),(1406,116004651442244),(1408,2292169807571370176393482675994628),(1413,1824027674583752780),(1414,1783495277937418316),(1415,14967038156),(1417,7423673909982550660257605573017646),(1420,127008492937382),(1422,10773281390098171396133),(1424,8117490733720645304465),(1425,8892253977669620867212),(1426,1153061709118554287),(1428,6493974569610130817159),(1429,140204444623064),(1431,6510207008),(1432,56628540227591),(1433,2089231806845254059076751080964100),(1434,936845489315389576),(1435,16980090927),(1436,5172564151737207253092909745405990),(1438,882795695307456572),(1441,981903480318476494),(1443,124255820685381),(1445,990912328840544404),(1447,14430126175),(1450,15839584420),(1451,140204444623032),(1452,828750302635237509),(1453,15839584452),(1456,140204444491992),(1458,15503646772),(1459,1842020078028251140),(1460,28413077566733106960080900),(1462,508963937061117969),(1465,52232909922324),(1469,544961945942655001),(1470,3837283092687386517525),(1471,8302034751048126169233),(1472,4648854256392002174998),(1473,123709756735703),(1475,9445881521099398504670),(1479,1013423728363954336),(1480,2140029502325107499012),(1482,1010193228048634083570570797104),(1483,1148554808607285455),(1485,139104396042404),(1488,1013428677710028948),(1491,136905372737751),(1492,139104396001444),(1494,122609976647877),(1497,9445881515601102069975),(1498,139102651064473),(1499,1153060607593439420),(1500,138003609223383),(1501,572025879736934462),(1503,138554573168781),(1505,8302025743848535875744),(1506,1013428677710069908),(1507,30238247649287),(1509,1135039063399170237),(1510,140754602909886),(1511,140202431152343),(1513,8892253978219376681096),(1516,14698610903),(1520,140201894011046),(1521,29140346839060),(1522,140204713058524),(1523,1148557009039925468),(1525,1139548160517439581),(1527,84023517582450822507331602),(1530,423386197419933718),(1532,84122639941766),(1537,140203907670182),(1538,38386715538020300621275180),(1539,2029371555881054167044),(1540,508967237542346793),(1543,1139540462862188716),(1544,1842018980395655174),(1545,563003285440069692),(1547,131956831363177),(1550,1153061709319749852),(1551,2535603286540910613948541442342918),(1552,563017029805056045),(1554,123709958054041),(1556,1764713253186827332293595865694212),(1557,563000534513369133),(1558,30239925387271),(1559,4685756755037546512428),(1562,121504558719036),(1563,140202833797273),(1566,563012081197359145),(1568,16846143703),(1569,1148548761763111102),(1572,4686036006804967399511),(1573,572025879535558743),(1575,132506654974148),(1577,567488191758958631),(1578,34156250045217882449068076),(1581,1085494518420775118),(1583,218254735982601),(1584,1130524467044843668),(1585,118478493705750165850341382),(1586,50583239761940),(1587,38083487882363923601915926),(1588,3800434649884505817094),(1589,887255859863134228),(1590,4612122914324513988633),(1592,1139547611097366716),(1593,1139543211977056432),(1594,1139534415213011092),(1595,2555799030065094259274660068925462),(1596,1837521980522930254),(1597,1837535725022232626),(1598,4132561606655657492524),(1599,3837386660635610390535),(1600,851227062508625945),(1603,32989308690452),(1604,391843406902665236),(1606,558498586838073420),(1607,563012082338611285),(1608,33539064520742),(1609,468430989786751023),(1610,391843405828882440),(1611,887255859863134233),(1612,3320805789321354428420),(1614,9335178533711067709628),(1615,14899962071),(1616,30239120080915),(1617,47832447107091),(1618,563017029335531597),(1619,986405427121127564),(1620,1918569481602930360324),(1621,1085494516071628966),(1622,88255421988844984502124548),(1625,558479892791279653),(1626,558480992504234021),(1627,30830818381368988665061396),(1628,140202833797330),(1630,53332421533776),(1631,508963937866604583),(1632,307043285955930541509908742220),(1633,414377900196921350),(1634,15503999015),(1635,382838957635182617),(1637,69827176439887),(1639,139104932995288),(1640,1148541614467260563),(1642,30829305680793252013326340),(1645,98531291680774055686422596),(1646,69826370822199),(1647,122058073014417),(1648,508967238012510256),(1649,4058752127205888016406),(1650,4058752127205888040982),(1651,572013781216305199),(1653,1067474069577007252),(1655,3542193746401240399948),(1657,4686022496006420889679),(1658,69825498677327),(1660,1918569482702643314692),(1661,1783478785128718412),(1662,38083487882362272186679300),(1663,15101255833),(1664,468427692124217361),(1666,391847256133115929),(1667,572025878663061566),(1669,463904850171043881),(1670,860244157368016937),(1672,131956831232041),(1673,463901001746030614),(1675,17593863929873),(1680,549493036447866899),(1681,1787996129121157170),(1682,138001461469350),(1685,8191327264456402460838),(1686,4169459613796068098093),(1688,68726725238869),(1689,468400752277356569),(1690,161084896190480),(1691,38085258954455229361668140),(1693,69827377856572),(1694,27203708975708465048772612),(1695,116004651442196),(1696,572010485164728400),(1697,572019281593335895),(1699,2089231806845364757556692634509333),(1701,563003286044237904),(1702,27203708975707365537128454),(1703,68723436593188),(1704,1787985132931104774),(1705,572024229798355023),(1706,140203236540623),(1707,7674638256168252833927),(1708,468427692728123400),(1710,562996686625349657),(1712,4685981958660092977200),(1713,468418346275381273),(1714,3837206520499544596488),(1716,38387933077173461364097068),(1718,68726725271643),(1720,963155133665348427031205552204),(1721,68726724976693),(1725,2576175538829759688598221079699511),(1726,508967238012370989),(1729,14228693133),(1730,30829748429675369062522886),(1731,71334445664062866655125668),(1732,309519165997571786765207502926),(1733,224306412576844),(1734,4612235519711716900941),(1735,563017030140936269),(1736,508963935651946513),(1738,1035927977974374454),(1739,14899929171),(1740,554003234286264358),(1742,558479892791279660),(1744,3837359663229853573137),(1745,468430992672546863),(1746,116561924366473),(1747,563017030140862524),(1748,50583239294981),(1749,4169432579004164341805),(1751,21104030014087648602418576122127507497),(1752,391835709247488007),(1753,1080963974248079414),(1754,4575283472122610491436),(1755,3320796782121629966354),(1757,468412297619251205),(1758,468418346275250181),(1759,441403896880578610),(1760,25692551701197325070286852),(1762,1153061707239350462),(1763,68725584339004),(1764,8523413666837587279934),(1765,38387232118904810627211272),(1766,571990141984759834),(1768,309521885379608566890307633196),(1769,14314894102872073764880),(1770,110016382146546708460699668),(1771,314466089934835922396606816260),(1772,468396903650885639),(1773,38387232159432809629687833),(1774,14646962521644095184919),(1775,4575067280097163911190),(1777,2576173062949496708950326680076364),(1778,309510702520629220342969499668),(1779,76774611649632621593542664),(1780,9371959417022582866041),(1781,1819484489450373164),(1782,855785096552194183),(1783,572025875709927444),(1787,54431866085452),(1788,441397847553171506),(1790,127008761110663),(1792,468400752277233669),(1794,62129655578703),(1796,122105344938054601393897476),(1797,16980353120),(1801,1783487578738401321),(1803,1837538473264382014),(1809,69825297080375),(1810,141304223744096),(1811,1783494178157273166),(1813,91269197004935),(1817,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bbc02b831f15ad 0x221c44a87730cea 0x104c2088507064a 0x2274084856d0bce) (w 0x184c39245078502 0x1cb41b983e90be2 0x2b2c00d81b3071e 0xfa430e488780ae)) (q (w 0x1844309862f0e4a 0x1f141bc83cd18f6 0x1bc43b388870d32 0x23c46a786eb0dde) (w 0x4242b688950ee6 0x2c4a317c281113a 0x7742f88611130a 0x1bc4651872b0ece))) (q (q (w 0x63c140851b0dd6 0x15c423f8df68ecf 0x3644a986391082 0x42419286151ae6) (w 0xe2c0f340d98502 0x1d9c12181ab04c2 0x22742b6837901b2 0x3660c785070502)) (q (w 0x12da443c2ff15b1 0x4bc2c943d187a2 0x227e2b88a80911b 0x21463d0801910a1) (w 0x29a454c3d702ad 0xd8457a48ab80fa 0x22ce5b984e0915f 0x230e3df8011120d)))) (q (q (q (w 0x1f94661803d07a5 0x24bc29c821706ea 0xf408f48cb81aa 0x1ca46618c5f119b) (w 0x2dcc1ba840f06c6 0x193a46fc42f0866 0x1e8466148e1948e 0xe3428b439d873a)) (q (w 0x23ae00487d291c7 0x14c20a0c6290281 0x6045ac453191a6 0x1ec633e87b091df) (w 0x208a07bc0f702a5 0x16942ab415382fe 0x148617085208aaf 0x2b321cac55f0729))) (q (q (w 0x19dc24b455f8012 0x1de0bb8076892f 0x18fa3d6c2390f59 0x12941fb463f8012) (w 0x1a60c0806887ef 0x146a322c1770c89 0x21c34d451b831e 0x5e0698016810f)) (q (w 0x1e6a31bc62d0c6d 0x9dc3cd427584ea 0x65e0cb879a84ef 0x1e6a0cac1950f35) (w 0x9ec3cd42e785ce 0x9c6138879a84f7 0x1e6a137c26f0f35 0x1bc3cd41eb83d6))))) (q (q (q (q (w 0x1b6036879a80df 0x1e6a035c06b0f35 0xb943cd406580ca 0xb7e16f879a85cb) (w 0x1e6a0e0c1c10f35 0x7143cd41c38386 0x72e0e5879a838b 0x1e6a0ccc1990f35)) (q (w 0x7b43cd419f833e 0x7c60f8879a83db 0x1e6a0e3c1c70f35 0x7d43cd4125824a) (w 0x7ee0fd879a83eb 0x75a0fbc1f70f35 0x76c0d341d783b6 0xbe60ed82f8834f))) (q (q (w 0xbca17dc1db05f5 0x76c17a42f383b6 0x8b6030822c83b7 0xbd619383c31a75) (w 0x182a1e1c19d0a7d 0x181a3cdc469109e 0xf3c15f482385ce 0x2b8c6258d8f1c46)) (q (w 0xafe30884d91a0e 0x10121e7c449104d 0x89466a4185830a 0xa92202c03f06f2) (w 0x209e068811f002a 0x32ac13b819903ed 0x7c0f880ee909f 0xb9403680ee803f)))) (q (q (q (w 0x7c62be8b5481df 0x377a479c2e505b1 0x1ac05748fd8202 0x116a03cc07904ea) (w 0x16bc31f490188f6 0x28b434f490386ba 0x9c410649059536 0x31042da490784ee)) (q (w 0x1f72486c1750a06 0x2240eb491389e2 0x16462c88782922b 0x1ca2012c025034d) (w 0xe3c34c83e907c6 0x32c223836106f6 0x89402f811f0192 0x3443a883048f07))) (q (q (w 0x1e2248cc3250002 0x14c248dc7930022 0x12ce22484b30022 0xb641a085fb1b91) (w 0xa8a298c9ab05b6 0xc941418d4f0102 0xb6a040c6d10dce 0xdc4664927838e)) (q (w 0x31e09f80c6919b 0x2d0a09fcd0d1219 0x24c620b8bcf172e 0x67c4c947f98ff2) (w 0x2e6c3fd49378a6e 0x3be4d580ee927f 0xb6c16c83c103f5 0xb6c0e0820c83f7)))))) (q (q (q (q (q (w 0xa4e3b183530526 0x4e409d81df001d 0x10d20efc16302ce 0x6c44a42d9833a) (w 0x141c3174353803a 0x254c192851a8783 0xc946434435912a 0x18be1e684508a37)) (q (w 0x1d8e61e8d370b89 0x27ca4a5c3ad18f9 0x19459449519356 0x256613a807b12af) (w 0x2f920fdc1fb03f1 0x24024afcaa11176 0x74423b496995e2 0x11de1b28a9083a3))) (q (q (w 0x104106819503f9 0x132455f40418386 0x7141c041958f82 0x25560d989548703) (w 0x14ec5d48c7312c9 0x20dc18a85f3120e 0x307218ac579112e 0x56627781590f66)) (q (w 0x225c4f08323192d 0x25ce3c2897181aa 0x47c4bec03d1985 0xb40d3498180be) (w 0x26560ce85429327 0x16845598921048d 0x8340cc8962848f 0x19bc313839f0b5e)))) (q (q (q (w 0x189e29b866d1b8a 0x25542c688351971 0x1040fa466f89de 0x14ac502839e8083) (w 0x23c48a43b38766 0xece22f83b2906b 0x7c21d7c52b075d 0x23ec32741f18332)) (q (w 0xdd46db452b8936 0x144c2198a2d16e6 0x1f343ea83ef0a56 0x140c3dc49159c4a) (w 0x1ec13a82308f73 0x66429e42318332 0x1b400749218b0a 0x1ee2033c06700db))) (q (q (w 0x1eec300868f0c3e 0xa54033496382ea 0x5d417288790262 0x1a3c4b184731186) (w 0x67424944738c02 0x11ec19548799132 0x253423988c38c02 0x11ce300868f182e)) (q (w 0x13a616f81c709d1 0x1efa4b1cc170f3d 0x9324cdc7bd00c2 0x269628189a386b6) (w 0x11ce4b187bb08e6 0x26b6067842b0e8d 0x14aa4d8c2131b55 0x1644486856f06ba))))) (q (q (q (q (w 0x1b0428c847f09ca 0x305c22486531096 0x1f541f787d30c3e 0x161448a88888b23) (w 0x211c3cb89530646 0x16d41a0886d06ba 0x1f4c357859102d6 0x1124329861f0f9a)) (q (w 0xdd41ce484b88e6 0x1f4c252890d0682 0x44c42587d90f9a 0xe3a239c44908e6) (w 0x10c400a840d0e76 0x35c1a988950866 0x258c23987d08e77 0x674415848e88e7))) (q (q (w 0x1f64252851902d6 0xfbc35788790d1e 0x18043e687d50f3e 0x11cc44c8c170ca6) (w 0x23f436744738fa2 0x1abc22d482b8c12 0x11ec60b86530f3e 0x19b2239c60108e6)) (q (w 0x173c338484b9772 0x171c2f9828b10da 0x171e28183c3132a 0x10cc19180c90299) (w 0x12941b08d831826 0x12062408dbe829b 0x9c4020806d03f9 0x384075848f0c9a)))) (q (q (q (w 0x2682036c19d1132 0x355c00740e1855a 0x2b741cf82e90806 0x9ec0ce85c71b06) (w 0x1e7c4af847285d3 0xa4a247c7d30ac2 0x1eec43e81fd0332 0x2cc440a42938226)) (q (w 0xe7a2e3c2810e52 0x11f623e85cf8122 0x6045e980ad0b8e 0x1de413d806f0526) (w 0x14641ef83e107e2 0x150a149c4a50d82 0x171e2be8199029a 0x24d410685a91885))) (q (q (w 0x171c32986af10da 0x1e7c239829302d6 0x123c3ec87d30ac2 0xa4e239806d0f9a) (w 0x24bc42e84e30865 0x16a625280d509c7 0x1de41d28a7105d1 0x1e1c5e785a901c2)) (q (w 0x123c3ec829308f6 0x1f343e985610f3e 0x3863e884730c02 0x2512149c2e510b1) (w 0xba630f86770eb6 0x13bc33b8e0b1839 0x142430087530fb2 0x119c149447381c2))))))) (q (q (q (q (q (q (w 0x254c064812a8527 0x1b3a247c06708ce 0xd4c0c88c551ae2 0x10c444a84a10c66) (w 0x4ac20480c9085e 0x33440338467144e 0x123c192832714c6 0x19c14987bb0306)) (q (w 0x1d4c3e987d519a2 0x305c070860108e6 0x10c42048cb88527 0x272c1ba86b888e7) (w 0x371c15182a90bd2 0x153a247ca630b62 0x171411a8385121e 0x18cc4398c55024e))) (q (q (w 0xc9c1ba87e50942 0x1f64531851b091e 0x1f543c380d505d2 0x305c07082930fa6) (w 0x51c0498160824f 0xe7a0a3c33f07ae 0x355c056807d011a 0x32e2149c401011b)) (q (w 0xba627785b50bea 0x2b403d808b0419 0x2ecc5c185231aae 0xb62045c0650526) (w 0xa4e27482df07ae 0x172a1c2c17905d1 0x371c62a877507c6 0xfec03c448f94c6)))) (q (q (q (w 0x1ec454800f098a 0x1e413a808a80f3 0xe941c2886d06aa 0x30943c3407982f2) (w 0x374c247408b89de 0xd041c243558d3a 0x1afc1ba86fc870b 0x1854143830d026a)) (q (w 0x31a45b6448f94ca 0x1e4119833e898b 0xdf4262877906aa 0x1eec1c2848f14ca) (w 0x1f645318dc70526 0x1f4c3ea808b092e 0x21b4174408b982e 0x22e0bc808b041e))) (q (q (w 0x119c513819d0521 0x22c19187870452 0x1e603c87788527 0x34c42b780b91971) (w 0x1e45b684c506c2 0xba4436820f036e 0x1eec1c28a6502f2 0x125c3ec819d0912)) (q (w 0x1f5404583230526 0x38430087530fa6 0x1e63e68127182e 0x19f455087b30629) (w 0x1d045e6839e8117 0xfe42f040b98cfa 0x19f40ce83b1073e 0x169c0e987b0824f))))) (q (q (q (q (w 0x199c09e839f07f2 0x4f6277867d02f2 0x1d4a0e9c28b04ee 0x1f62045c6010116) (w 0x19f43a9808b03a6 0x1e630080e100f2 0x10ca045c1a903e9 0x38606a803506a6)) (q (w 0x252441282811055 0x1460288a0c83a7 0x293400a80131129 0x377408e401386a6) (w 0xa4e34789a4802b 0x1a8a1aac5850461 0x150c29e83610bf6 0x2cf21d8c56f070b))) (q (q (w 0x2312247c95d06c2 0x217c27144978a66 0x129407044c58f92 0xec619183b081c3) (w 0x225428d83271721 0xee453044e392a6 0x144c1b083cd14ce 0x17142b7852b0a76)) (q (w 0x21b431f858d1afa 0x1514316861f1242 0x13a61f789030a6e 0x1e5c46e8cbf09c5) (w 0x1a3c3ec86270682 0x18041f7801309d2 0x35543dd84490a06 0x22dc3ea80790a6e)))) (q (q (q (w 0x159c3cf44e98fa2 0x13a627485238faa 0x26ac17280ef03f5 0x1262077c5371bfa) (w 0x3bc3c341fb9176 0x115a2d3c07909d2 0x44c23d86af17c2 0x26ac32986010b4e)) (q (w 0x13a6291807909d2 0x11ca0acc67702b1 0x3544b58035003a 0xa042a28c370f0e) (w 0x11ce27480790f76 0x11ce23986e109d1 0x148e23382e51a55 0x148c11bc2370f0d))) (q (q (w 0x11cc4d584e909de 0x1804274875300f2 0x11cc445807888e7 0x4c1f78b0088e7) (w 0x386070878a89d3 0xaea291c5670f21 0x14fc4a783bb1796 0x169e29b819d0a7a)) (q (w 0x24ca2d8cb650f75 0xada2e3c537033a 0xe044a7820d051e 0xade29b8527033a) (w 0x8322f0c28f0565 0x13e420e85ff1206 0x24846aa88f9073e 0x1e42398537033a)))))) (q (q (q (q (q (w 0x9d405745ff8fb2 0x1e2057c17700f6 0x9d625284730b8e 0x17fa313c4a50b8d) (w 0x11ba13ac7d104ea 0x11cc29b85270702 0x189c1db807904ea 0x9d63e8847300f2)) (q (w 0xede0e580651c55 0x251c3d9800d17cd 0x3613a80790cee 0x126c0bc894f19d5) (w 0x14fc1dd858b0b8e 0x1e429b819d0a7a 0x9d400687d908e6 0x49c0f582b6801b))) (q (q (w 0x1e4006887b1806 0x363e6827508e6 0x1e65778cfb1239 0x22544a986d71141) (w 0x49e3e288410d3e 0x211c06d81d509c5 0x1ab436f83b5147a 0x7ae1dd8bca81b7)) (q (w 0x93213ac1b51039 0x11ea126cd0b0682 0x116c15bc6010b22 0x140c3dd87b902d6) (w 0x29c42da43b58c3e 0x187c32985b70d5e 0x342c1a080bf0f9e 0x2fc3e783b50fa6)))) (q (q (q (w 0x1eea05fc7d5001a 0x18043e783b58526 0x11ce0068885017e 0x16462688c8f155d) (w 0x59c69288350131 0x240204cc7b91446 0x4fc32986010b22 0x1f4c239800d017e)) (q (w 0xdf40098890827f 0x28c444285691a26 0x1fb425288cb094a 0x2214239813f0fb2) (w 0x1f443ea80bf001a 0x2661ad8098817f 0x3427787bb02f2 0x1494174413f817e))) (q (q (w 0x342c126834108b6 0x3405f84ef027e 0x9440eb413f8fa6 0x76409f87ce83af) (w 0x16b40fd40bf817e 0x187c05f89971206 0x604590413f8f76 0x1f64281813e83f7)) (q (w 0x18b43008292827f 0x193a09fc7bb027e 0x93645d839f0b12 0xd042c2852b0739) (w 0x83412683c51446 0x240c47b893511f6 0x44c22480bf02ea 0x2a22126c13f0c3e))))) (q (q (q (q (w 0x9343ec42519362 0xa4e30a8da6849b 0x98405a4473864a 0x23744948a871122) (w 0x129451884730e06 0x1124329824d113a 0x38cc14081130ad2 0x1baa05ac00d027e)) (q (w 0x4fe5188699151e 0x2d628180b50fa1 0x140c05a86011201 0x9361308c08816b) (w 0xf4c49580fd080d 0x2d605a87d48a4b 0x56405f452b99fe 0x1eea0acc7d9016a))) (q (q (w 0x2d405f8237846e 0x294c70940b58a56 0x146c05fc3d30a4a 0x1e1c06a88250c56) (w 0x14ac05a81590502 0x1f3c05ac7d5001a 0x1f3a0acc00d110a 0x1fba292c00d110a)) (q (w 0x2d40ac852b9126 0x17f419c40b5801a 0x240c075846f14f2 0x16d4258886c82b3) (w 0xadc53c816b0bf2 0x187c32986af08b6 0x56405a87d10fb2 0x194c35780b50fb2)))) (q (q (q (w 0x6cc49541599186 0x12c667c81f2856f 0x162608986530639 0x16466548cf91941) (w 0xb2c51585c10c35 0x164401e803719ca 0x6cc6cb81f31596 0x2d408987d30b12)) (q (w 0x564252800d0ad2 0x33942e08a848b13 0xadc08a826104ce 0x1e1c1da8d9703e6) (w 0x18b42b486010fa6 0x342c489cf094a 0xade2818159016a 0x34c21dac9cf02b1))) (q (q (w 0x13922c4caf5168e 0x14dc0d08589079a 0x194c28989d114c6 0xfbc252816b0892) (w 0x18b405a86010d1e 0x140c1da82b702b2 0xade23d845682b3 0x33fc0acc1590fa1)) (q (w 0x162602781e4876b 0x253a2dac3210e91 0xcfc32283998732 0x3404c87ba8bff) (w 0x56411b815909de 0xed43c34627876a 0x19bc28e85fe8ce3 0xba4195834106ba)))))))) (q (q (q (q (q (q (q (w 0x29240d981890d42 0x2d417c86710fa6 0x15a431382bd076a 0xba6300800d02b2) (w 0x3a195c3d7097d 0x21c427e81d1034a 0xe94190833f028e 0x7461488cb8828f)) (q (w 0x7440c48cc503c9 0x23520e8c53700be 0x51c0e84291851e 0xaf427782f90ce2) (w 0xba400685690c4e 0xed430080b502b2 0x25b205ac15902f2 0x51e52781a10b0a))) (q (q (w 0x5665648a9b1585 0x149405ac0b50fa9 0x2d600680b50a56 0x40408b86cf1959) (w 0x2d43e641019596 0x6fc2698d4a816b 0x1a420e8c3ef197e 0x1c5434e853504ae)) (q (w 0x794130818f06ce 0x30f402f81d11256 0x7461bd837907de 0x35cc0a1c1430ec5) (w 0xdcc1bc81d10ae2 0x95e1f7805f1ac6 0xa0408486750869 0x7760ee88f085d3)))) (q (q (q (w 0xeac4c284130959 0x3741b981ab180e 0x358c61e85cd1c02 0xfbc644837b1256) (w 0x75a06ec10505a2 0x33bc31a40438086 0x36ec4b341d79c0a 0x1f62190c18f01ae)) (q (w 0x1a6c3e783b592be 0x368c1a744bf816a 0x18e42e185e50316 0x17ac14f81f289fb) (w 0xd3c4728da303c6 0xc8423984fd064e 0x2d43a184a51462 0x15b425f800d0ca6))) (q (q (w 0x14c0c9434f801a 0x78c0f38b39042e 0x2d9422987d30352 0x194c3dd831d0d5e) (w 0xd3c2b68053801a 0x194c1a487090da2 0x12fc2528341001a 0x13f644987ce869f)) (q (w 0xd3e3e8800d069e 0x129460987350c79 0x2af453587d88a3b 0x1f3c1a085bb0ca6) (w 0x2242292c0b50d36 0x28c4719803300be 0x14ac2b681e68a57 0x28c444e87031252))))) (q (q (q (q (w 0x1294719828108e6 0x1b6458e87728a57 0x18543aa87590d3a 0x18e428e895b0bd2) (w 0x375442e45e5894a 0x1c0419445ff894a 0x314c0f181930da6 0x10ca0c9c5e505fe)) (q (w 0x64a2f2cdbb1c02 0x64e25285e50a56 0xe3402e816f0a31 0x1c3c36589050c4f) (w 0x78c0f481b10696 0x1794609863d0432 0x18f60ff8201094a 0x1c3c06686cb0c4d))) (q (q (w 0x207c0d8834b19fa 0x86c0f181e910ba 0x12942f2863d042e 0x14ac0c981ff0402) (w 0x15b400641938ada 0x194c224819283d3 0xd3c00680b50b76 0x1f4400684fd0a4a)) (q (w 0x13dc33380b88327 0x64c05a867d0682 0xa7c1c484328173 0x23940f181e71672) (w 0x1294518832108e6 0x6a402589048327 0xc7402984530dae 0x3432981930bca)))) (q (q (q (w 0x15bc528404b894a 0x2d400686351806 0x157c576860f094a 0x1f4402587d30b42) (w 0x140c25f862d016a 0xcc6cb84b08097 0xce25285e51456 0x14e4aa858d1885)) (q (w 0x23742398a310e05 0x14c3a14193894a 0x2e4025800d016a 0x38cc0c987d08097) (w 0x12e281804a80a7 0x1eea0c9c3b50169 0x12e02581ff86b6 0xcc08b8d9703e5))) (q (q (w 0x64c05a87431456 0x179418b86af001a 0x194c0c984a500a6 0x1f44025800d0172) (w 0x170a019c0610f9e 0x62c25f84a5064e 0x85c59c404b801a 0x1f4c22981a903c6)) (q (w 0x3432985b10d5e 0x1f4425f804b094a 0x7fc01980610f9e 0x1840c987ce8097) (w 0x45e140889c80a7 0x64e31c821b0c69 0x17a416381b30e85 0x2e402984a50326)))))) (q (q (q (q (q (w 0x12c00680b50066 0x18941cf40338fa2 0x13bc33e87410cda 0x2d4277867d0cce) (w 0x7fc01980610f9e 0x3433787428097 0x1843e780b90096 0xce05a80330cfa)) (q (w 0x12e30d8ca518f9 0x792019c1e90065 0x28a43e988e50092 0x17fc28e80d7053e) (w 0x1bac34e8a9d0eaa 0x2aac51880b50b76 0x12940068a8f0066 0x18e46cc87d28093))) (q (q (w 0xe240f240b9894a 0x17ac0f9842d053e 0x8e411a84a50a9e 0x8d411c80b90fa6) (w 0x12600680330092 0x1eec29086af1201 0x12fc02486530c02 0x1843e787d103fe)) (q (w 0x12a024c00d0ada 0x12e2f485ef050e 0xb1c5438a890525 0x2aac0d98c930096) (w 0x16ec32987d3094a 0x1f440068033016a 0x222c0f4804900a6 0x168c375400d816a)))) (q (q (q (w 0xcc12e813c8093 0x340ec87cf097e 0x2bc4006c7cd016a 0x2472019c6530d5e) (w 0x2cbc272404b969e 0x194035800e80a7 0x4f607c82b88173 0x53a0f1c46308b1)) (q (w 0x1f4032806b115a 0x53e13d8bd30992 0xe7c007807d12ad 0x6740fb41e984a6) (w 0x7a60bb81e883e7 0x13a20ffc16d1a2d 0x86e53288dd0f42 0x18fc2f985ad045d))) (q (q (w 0x240c10d83410abe 0x1462117c545001a 0x294c49442358532 0x80449d8d728473) (w 0x97617c849484a7 0x9720eac1d5150d 0x1f0455f425d8c02 0xa660c08bd28527)) (q (w 0x1f620cac195073d 0x273c3ea431791ee 0x24ea18bc3170f9a 0x203a18ec9091842) (w 0x22e422e434b91ee 0x1f84033434f838e 0x11243da87e8876b 0x114e019847f078a))))) (q (q (q (q (w 0x12561f78de30fa5 0x11fc1e284a50946 0x24741f7851908a6 0x1f2c28c44538f9a) (w 0x12c61f78449123a 0x17ec22e83d90ab1 0xb944d588f31172 0xcc25887e887b3)) (q (w 0x17e42c685508963 0x1294251845d1982 0x12fe23f84d107de 0x165c32c86e50e71) (w 0x336c01b877b0e46 0xfbc1d48d59075a 0xc2c30884ac806f 0xa0422e8409006e))) (q (q (w 0x11fc25884bf0f7a 0xf6448e851909a2 0xf1422484530a8a 0xab448e403787de) (w 0x180401b82ad88f6 0x37c06340378a12 0xd9445040c7883e 0x26b466d889512a6)) (q (w 0x31c10643d98a32 0xe7c01b87d4818f 0x23dc1cf4037862e 0x180408982ac862f) (w 0x228454542ad8a12 0x5c58686d318be 0xf841c68dc0883f 0x13420f838d8a2e)))) (q (q (q (w 0x5e09187b7002e 0x12741d0844900a5 0x1fa448e83ef0a32 0x1252229c0370066) (w 0xc446844958742 0x21f4142812906be 0x109466083d90caa 0x12542a28cdb06ca)) (q (w 0x11240ba825500ce 0x1b4c585849b09a2 0x14642528b0d0e3e 0xe8426a839707de) (w 0x114c3c3891d09b6 0x1e721ecc7cd006e 0xf643ea44538a92 0x5a156c2ad07b3))) (q (q (w 0xab43f1880908e2 0xcc22483d90226 0x14a00bc0370742 0x1b04224851908fe) (w 0x2b423e8868806f 0x1bc0c0827b0532 0xfc41f0850b0f02 0xcc224803707be)) (q (w 0x2b40488316806f 0x1bc0c0827b0532 0xf841fb8781101e 0x145c28a83df07e2) (w 0xcc3f48795006e 0x2fe201bc0170b76 0x6f2029c129069e 0x33745f787a108a6))))))) (q (q (q (q (q (q (w 0x301410186191922 0x22544a98217065a 0x21f402941bd8502 0x112412a81bd0f76) (w 0x129424d84db09a2 0x1c1458686df0d6e 0x26b41da81751616 0x13443608a69072e)) (q (w 0x4a2029c51909b6 0x2304063412985ca 0x1bc13d80af166a 0xf7c037c1750ef2) (w 0x14c0dec3f1018f 0xde01b80170f0e 0x14e44a8cb312a5 0xfc43c380c70a2d))) (q (q (w 0xde00b80370a2e 0x1f32056c5cf0159 0x274c1a54037806e 0x31e1e283e1073e) (w 0x127421884e511c5 0x2f4c06388d7141e 0x11243c0827b02ee 0x11c36080d50066)) (q (w 0x31e026805b00aa 0x1b04224841f0f6d 0x31c1c680d50246 0x1b040918055009a) (w 0x2b2063c7cd01aa 0xda056c17717a6 0xc7200bc017018e 0xde26a84db0c22)))) (q (q (q (w 0x9ec5e982730159 0x31e01987da815b 0x19c00780e90251 0xb9449382d7052a) (w 0x330c018800e84ab 0x3a606480df01d2 0x19403589f9001d 0x85c1964295815a)) (q (w 0x1c1c4d68953112a 0xd1411f86608533 0x126216bc053055b 0x1eec12a8a4b06ae) (w 0x31c0b5887d0fb2 0x129400b850d0936 0x1c086892884ab 0x35c1ba837719aa))) (q (q (w 0x31e41568053019e 0x129412a8e230532 0x31c22485110a1a 0xed409440d7802e) (w 0x4360b584d10f76 0xfc41f7806f0fa9 0x3a4086851307be 0x2932037c0c719ea)) (q (w 0x2974602809d06c6 0xd0c1a28d7d0b96 0x13541ce86590faa 0x27667a84490a1e) (w 0x27428983ef0fa9 0x12b204ec0c700de 0x1d1c1be83630852 0x2b92074c2811822))))) (q (q (q (q (w 0x23ec106807f032e 0xe7c04a8097001e 0x14c07483970742 0x336a03fc9070fb2) (w 0x1b6c3d383630e42 0x2561a28cf5006e 0x59c09d813900fd 0xd0c04a8a4302c6)) (q (w 0xe741a08657068a 0x1124268850f09aa 0x16ec67a8a3102d6 0x1fc0de851280ff) (w 0x35c03780c7013a 0x331a037c787002e 0x25dc151407f8d6a 0x1c4444d83471362))) (q (q (w 0x128c24e80d518f2 0x165404ac24f00fe 0x25e03f824f14ba 0x143404b82950fa9) (w 0xcc0b587db0a22 0x25e5ec816d0ef2 0x24bc29c82170fc9 0x1f6c06a809719ea)) (q (w 0x44c23d80170066 0x25e03785090c02 0x4641c7836503a5 0xa0428884a51bbe) (w 0x10ca04ec949104a 0x27406bca3108ee 0x20944a48bc7042e 0x1bc06a8017012e)))) (q (q (q (w 0x129471182d6802f 0x5c3e6406f8a1a 0x25e2c7821a802f 0x25a04eccdd0686) (w 0x245c52e40978cb2 0x25e04e80970b96 0x5c3dd80ef1035 0xe04607410d8f0e)) (q (w 0x14dc40685791242 0x4a66d98d950f92 0x4e62bc8921181d 0x5c094862d0989) (w 0x1f52094c10d01aa 0x206c2b389ab109e 0x3540918047032f 0x1f6400f8b9a837b))) (q (q (w 0x26ac0cb83b70faa 0x206c3bc85670b52 0x43409481bd02da 0x22ec09c401f802e) (w 0x15bc0a6853a821b 0x1f64252890902ea 0x1f541c084cf021a 0x1e1c40d85670a6e)) (q (w 0x43600b80c70a12 0x2f1c5cd88cf01ad 0x62406a827d0b3e 0x2094140896b042e) (w 0x388c3b68d9c81af 0x10c428684a50bce 0x3541a982490866 0x2094140896b042e)))))) (q (q (q (q (q (w 0x4a42b080348253 0x5c019810d01ae 0x337a00bc7cd003e 0x26b4218401f8a02) (w 0x15c5078397085a 0x299c1c783a106ea 0x14ec016836106e2 0x1274245402d8a7a)) (q (w 0x186456c830909aa 0xd942bb8a61141e 0x153c0f0838f06c6 0x15bc016853306ea) (w 0xe54604877b1afa 0x1f4c1f7837d0b1e 0x7c1cf402d802e 0x7e2c1858511ee))) (q (q (w 0xb6063802d0fa9 0x18441f78581191d 0x11cc4848cf50faa 0x31c01680d7894a) (w 0x4364438d9c805b 0x1dda094ca330ef5 0x142424d8779003e 0xee426a87988273)) (q (w 0x151467a85190a26 0x1da409c414d87de 0xf440a413987de 0xee40a68b0d07a6) (w 0x112409c8cf50a26 0x5c1f787690a8a 0xb6063802d0f76 0x31c01680d70fb1)))) (q (q (q (w 0x2c8c1cf402d8faa 0x337c0af85010292 0x23ec19e8357011e 0x276209cc8f702ee) (w 0xff4048899f0a02 0x94470409182ee 0x55c2f98d8313fa 0x66c57e40258c9e)) (q (w 0x53611388d08293 0x133403e840303f6 0x24409c88f7073e 0x55a0cbc8010efa) (w 0x37f46c188fb11a2 0x15fc29b8b5b15d6 0x2034267839f02af 0x25945ad41bd91ee))) (q (q (w 0x126c5cd857902ae 0x74e08780bc82af 0x62c4708b371135 0x83c0d341e18312) (w 0xc8c196896f11c2 0xcb20d3c1e10552 0x259c45e81e18316 0x1c1c4d681a706c2)) (q (w 0x1274252849b18f2 0x7920d3c5790946 0xa8a0dac04f036a 0x43c14280bd026e) (w 0xd94212837d06be 0x1aec361849d1a02 0x283c0e940bd935a 0xc8413a830306be))))) (q (q (q (q (w 0x80c141826d0546 0x43e37c86bb0402 0x1de408781a70fb1 0x128c28589ad017a) (w 0x44c2dd844918f2 0xfc405e410f894a 0x9403e814c817b 0x24409c88f7073e)) (q (w 0xf7c3ec81750af2 0x2f43bc816f0a2e 0x129463c86cd021e 0x44c01684490936) (w 0x9600b83750f76 0x13541be814908b9 0x2f6518837509a2 0x5bc364837d1029))) (q (q (w 0x2f4289851507e2 0x44c0638375004a 0x2840c58074804b 0xe0c01f803903ca) (w 0x55c3ec403980ba 0x336c1b28039032e 0x1294285850d02ea 0x1bec38e8c790d4e)) (q (w 0xe6224849d0946 0x1d615181e10549 0x7940f3818b1531 0x3044027803f1a02) (w 0x17a430c80750856 0x1be43b28039078e 0x16ec63c87250e0e 0xe6251849d094a)))) (q (q (q (w 0x2863ec81bd0fa5 0xf8428b80bd82d6 0x5c252803909b6 0x943dd80c7005a) (w 0x97c6b484ac8073 0x7940f3818b053a 0xe24362803f02de 0x10b421786ed0336)) (q (w 0x146422e840912f2 0x43e26a84d119ea 0x43c1f380370141 0x31c01685bb02ea) (w 0x28c401287bb0226 0x145201bc0170072 0xe401b8575017a 0x31c01685bb004a))) (q (q (w 0x372c70b40258f76 0x1d415187071966 0xd9452f82851516 0x14346b1807f119a) (w 0x17c1e98ac30a22 0x1294251878701aa 0x115c2048240806f 0x204c659403989a2)) (q (w 0x14e4661803b0bce 0xf4c497807f085e 0x15d43c380d500be 0x11ec01b8cf50072) (w 0x142430080c7004a 0xb42dd8449002e 0x1e8450784ac804b 0x18641a183cb1a16))))))))) (q (q (q (q (q (q (q (q (w 0x38cc140805300de 0x215c251849d094a 0x23c4e2800e805b 0x76c031883f11de) (w 0x162201bc1750ef2 0x31e40c5835f0362 0xe6251849d180a 0x5bc0278a290d91)) (q (w 0xe41f08b2f071e 0x33c3cb842b1a02 0x1f6c719802d01aa 0x9400b80330892) (w 0x330c0d88c90805b 0xe5a01cc95300a6 0x144c26a865701d2 0x101c3d5404f99ea))) (q (q (w 0x18e4638387027e 0x1be3bc8b0f0e25 0xdc26684bb073e 0x13a01bc78702ea) (w 0x13e68083f106c6 0xd0402780370fb1 0xe406480d50f2e 0x28c415e84490c02)) (q (w 0x18c063885719ea 0x31c42b8a311c66 0x960128017005a 0xa92016c5970499) (w 0x24ea01bc2a3196a 0x18441008d731996 0x1f3201cc49f094e 0x1ba41a6404f804a)))) (q (q (q (w 0x18e16786730c3e 0x2b203ac86d03bd 0x17dc327407f82ee 0x16ac464839e811f) (w 0x23dc2f185db0be6 0x2861388579106e 0x269c13d809103d1 0xe0c56a871c815b)) (q (w 0x33e0b482d2817b 0x33a074cbad05a5 0x361c2a140cf8936 0x43e13b857d0332) (w 0x268a09bc3511279 0x264c29d41498cf2 0x15e441b85f31752 0x140c0a4414d8cfe))) (q (q (w 0xcf41aa414985e6 0x5260a48b5682af 0x5a620e84fb08b9 0xeca0cbc2650fb1) (w 0x31d434286830296 0x199c40b839e8297 0x188434184f102f2 0xc520cdc683106e)) (q (w 0x6245cd41a78d06 0x1f3424d80e8837b 0x1f4425287d881d3 0x3a666780e903a7) (w 0x19242f185f31191 0x5341388b0f0afe 0x1cc24d88a3040e 0x7860e987cc83bf))))) (q (q (q (q (w 0x3a6074846103be 0x228c103814d0141 0x25aa039c0730936 0x28614081b30bbe) (w 0x3a44c7807303c1 0x18b41ba8cc080e7 0x3a62ae83ef0b1e 0xd4409b81c105b5)) (q (w 0x3a43e9414d85ce 0x292074c0090faa 0x127407440a584de 0x33c3e687d10946) (w 0x18440d140cf80e6 0x1f643ea87d303c2 0xc9c2e940e98012 0x1cc06780e88347))) (q (q (w 0x126c03187da80e7 0xb4c27c84fe819f 0x126c3ed81e1131e 0xdd41be8d4c81d3) (w 0x1cc06780e88383 0x33e00e836680e7 0xd9c06780d10549 0x1ce03987d681d3)) (q (w 0x77e27384ed0ca1 0x36f20f4c58f19b5 0x11940cb420386ca 0x20c3eb41978fae) (w 0xac2a8407380e6 0x8f465f82448057 0x26a40114227868a 0xc9419386ea8047)))) (q (q (q (w 0x90647b80ac847b 0x24ea122ca9d03cd 0x10cc31a840d06c6 0x34d4304424d885e) (w 0xa0406a8827023a 0x3f46d4815c84ab 0x57606a8bc704aa 0x2f1c07e85d71291)) (q (w 0x3544ce832507a6 0x17f402182dc84ab 0x52c0d3404388ba 0x131c0cd41a7898e) (w 0x97e2c78c088337 0x19a021c04302cd 0x37e098812d01be 0x144c2b28da11615))) (q (q (w 0x25ec22d413187e2 0x1bbc363813102de 0x4c668583430dce 0x9965478a631135) (w 0x54213ac3251561 0x5462898c651616 0xfbc10182e70f76 0x80c0a8427d81aa)) (q (w 0x287a0a8c0d507de 0x6643bc854300b6 0x1eea0abc1570b0a 0xfbc0a88157029a) (w 0x1e1c3e6866b0faa 0x11943e884610012 0x5463eb80730fb6 0x1eec0a682310ef1)))))) (q (q (q (q (q (w 0xa9c19186090ade 0x15cc58586d70322 0x1f6450c889f1502 0x157448f820302da) (w 0x1e1c1f780d511d6 0x1cc3ea84610f9a 0x8f20a8c1510fae 0x55e3048ce70da6)) (q (w 0x1f5c23281510fa1 0x135453041518fb6 0x10346a98cc08463 0x10cc21783630bce) (w 0x344431688eb0b1e 0x1f3406a800907de 0x135413a429588c2 0x2864540899d1aa6))) (q (q (w 0x23ac1ca87d90c22 0x1f3468880d5052a 0x1e1c00483ef08c2 0x6bc3d681e6852b) (w 0x354c193824c835f 0x1f5214cc61118da 0x5443ed815b052a 0x21b20a8c7d700e6)) (q (w 0x19cc53585870b0a 0xa560a887d702b7 0x1d60cf819900e9 0x10342a18c5514f5) (w 0x10cc217836106c6 0x3f46338a64833f 0xc9c03a819e854f 0x19ac03acc6d064a)))) (q (q (q (w 0x5ac3e987d90d5e 0x1f343298009123e 0x1cc3eb846102a2 0x9c3ea83ef052a) (w 0x3ec3c387d708c2 0x1eea0cfc7d70892 0xf4c11e809914a6 0x1abc3ec816b18da)) (q (w 0x1f4c1018123072a 0x194c02f87cd01aa 0x56c3c387d507de 0x3ec0048d1108c2) (w 0x1f5c2248151033e 0x26422c87cc8133 0x182c13e87da81f7 0x264475855d01f6))) (q (q (w 0x1e1c3ea80730fae 0x26443787d681f7 0x1d43ec415181f6 0x35448f816b0d5e) (w 0x1f4c2ae89310f9a 0x26407d865300e6 0xfbc0a887d70012 0x220430540758faa)) (q (w 0x1d43eb809901f7 0x25f42f38d5280eb 0x1f343e9811f085e 0x35402f80090fb6) (w 0x5460ad84590f9a 0x62c206837504c9 0x35421785ef054a 0x1f3447583950fb2))))) (q (q (q (q (w 0x1f5422c83ef02a2 0x1f5c03980750f0e 0x100429740758132 0x26403a83da82a3) (w 0x2914345415b8fae 0x2d843fc419f8c0a 0x26403a815b033e 0xfcc101419f8fae)) (q (w 0x3544a9815702ba 0x1f6c3dd855d0f9a 0x2430582e70fa6 0x26403980fb0fb2) (w 0x67c3eb807502b6 0x2d843e840fb8faa 0x1d404c87d701f6 0x1eec12a87cc81f7))) (q (q (w 0x244c0bc804282af 0x1f4c0ab8bbb0682 0x34fc44141578892 0x1f6c004815701aa) (w 0x1f440ad87d90faa 0x1f5c07d807500e6 0x1f4207dc787033e 0x2154425407580ea)) (q (w 0x3ec03a84ef0cf6 0x92a03ac7d70132 0x22d204cc7d107de 0x1f5c03a809908d2) (w 0x1eea03ac7d500e6 0xf9444f40999372 0xfd207dc4d51616 0x14e20abc779147e)))) (q (q (q (w 0x1f3463880d50646 0x20520adcccf08c2 0x354636823d178e 0x18446a98ce70f9a) (w 0x1f4c0ad87d900e2 0x261c6d2415b8012 0x15f40cc81fd0a86 0x27ac0a6820704ee)) (q (w 0x1f6c0ad87bb05ce 0x2e9c3c387d10012 0x5363eb807500e6 0x1f341458c81021d) (w 0x56c41187ba82b7 0x53433c89230f0e 0x1f5a0a6c0750fae 0x4e4638415b80e2))) (q (q (w 0x4e414c87d88273 0x2b0c3dd816d0ef2 0x56c3e680d50142 0x1e1c03a85bb00e6) (w 0x243e987db029a 0x2e9c3e840a18fae 0x1d43eb80a10273 0x1d43eb814d0292)) (q (w 0x5263d2839e8143 0x105c4c78297161d 0x339c098414d88d2 0xa0466787d9113a) (w 0x1f4c3cd811308d2 0x2640a687cd0012 0x11a459581390fb6 0x1cc3eb80750142))))))) (q (q (q (q (q (q (w 0x1d606188ec80e7 0x280204cc83502cd 0x5ca050c59509be 0x146c1a340c392c2) (w 0x20645b480d112a6 0x4c637e870d13ee 0x137440c89f71281 0x18444a088308273)) (q (w 0xe5c1bd8390829b 0x56e2868373105e 0x254c1bd83911b15 0x4141408c7682bb) (w 0x15bc5aa4167864e 0x18a41158336833f 0x8ae47a8ca71386 0x157a125c9ab1955))) (q (q (w 0x110212ac9ab1a4a 0x26c46ce426591b6 0x9f6172853084ef 0x3b423680e500d1) (w 0xa560048a2e80d3 0xa663eb82978f9e 0x2a412d407380e6 0x83413780a5011a)) (q (w 0x2240bb886d02ca 0x254a046c17712b2 0x135426d836d04ea 0x339c1f7855d113e) (w 0x702054ca190c22 0x157444f816589aa 0x2a60548a1907de 0x13544e581c10ea1)))) (q (q (q (w 0xdf41f783950c22 0xab60c888f084eb 0x1ff2167ca2f0f9d 0x150a0e7c7e9039e) (w 0x15345fa42d398d6 0x1de216bc4d90d52 0x1fe023805b00fe 0x15f403d85b90bb5)) (q (w 0x1f6a03dc20704f2 0x71458c42079052 0x132c2468bad0fa6 0x1f6420b84cb088a) (w 0xa8c30084790192 0x229216dc0730502 0x46c48f42e7882e 0xb9c40383ff149a))) (q (q (w 0x27a422083610936 0x1fea08dc0c9082e 0x1cc08d84410996 0x262a08dc4170192) (w 0x1e3c3c9853708aa 0xb6c3e784170236 0x46e14082a30192 0xfbc04b8a391239)) (q (w 0x305c3ff8803158a 0x324222836100e6 0x18043464097882e 0x30d404b42db80e6) (w 0x25e14082a31006 0xda45df8bcb02a9 0x1d429f853d0876 0x1fd203ac4170a6e))))) (q (q (q (q (w 0x62415e8075012e 0xa0415180c911e2 0x1cc30084790c5a 0x5561a28b9080eb) (w 0x1e54173c19f1a75 0x14dc22a42f38f1e 0x25e20b80970607 0x29341c3804d0b91)) (q (w 0x25c3f787f30ace 0x23c40c4874f06c2 0x1cc14082a30192 0x1fd420b8302812f) (w 0x87c3e080970fd6 0xa0415180c90e9e 0x23c40c482f300ea 0x335203ac2db0236))) (q (q (w 0xb2c11d8097807e 0x6403a81051a0a 0xa0415180cb11e2 0x294c61686988237) (w 0x86c1a282db8dd6 0x246a181c281013a 0x624211807505e6 0x1d608d807311e2)) (q (w 0x86c009809d02a9 0xa9410b88b70faa 0xc0a08dc0730502 0x32c06883ef1362) (w 0x46c3ea856702ab 0x1a4c65b411b80e6 0x1f4408d87da85e7 0x1bac6c282388237)))) (q (q (q (w 0xa0411f82268473 0x1d408d8786844f 0x1fa400c864280eb 0x209447882a30fba) (w 0x89c01b411b8502 0xfbc10d815501c2 0xbcc3f787dd0ace 0x38603980170502)) (q (w 0x46c07081cf0fe5 0x38603a8073002e 0xfa4268840d1041 0xd4c101845b0862) (w 0x25ac3f58217006a 0x11ac2b38133104a 0x3843fb87df0ffa 0x180403a847b0502))) (q (q (w 0x943c540e180e6 0x148c3c6878900c2 0x96039807501c2 0x2742c78d7d1665) (w 0x642b081b907de 0xa0415180cb11e2 0x294c35e407580e6 0xc3426a8847026a)) (q (w 0x6430c8e230686 0xa0415180cb11e2 0x1d603a87d481c3 0x2a41f7809d04ed) (w 0x1cc14085610372 0x294c6ac8b0c813b 0x1d404e87d48153 0x8fc6498ce080eb)))))) (q (q (q (q (q (w 0x1f6a04ec0730ac2 0x864241407580ea 0xa8c00c80cb1666 0x46e039828111e2) (w 0xa042b081b900a5 0x4ce039858f19ba 0x18cc5b688df01d1 0x286431d81731b1a)) (q (w 0x46c00a81330c22 0x1bbc36586eb0e2e 0x15840dc858f19ba 0x1bac32380730502) (w 0x15841be82810372 0x4ce039858f19ba 0x4cc0aac2131a59 0x163c0dc8cdd0236))) (q (q (w 0xa0403a87f70ffa 0x1d603980250ac2 0xab207dc0fb1431 0x1bac36980131b3a) (w 0x3ec66e83ef1afa 0x35f466e86ef0de2 0x1e541f7858f013a 0x158403a87910f1a)) (q (w 0x442012c073004a 0x317c26c811f119a 0x1adc151828512ee 0x2761358b9480eb) (w 0x317c6ac8a4d02da 0x20b439280750196 0x1a744a086f314aa 0x1d637586ef0de2)))) (q (q (q (w 0x1cc07dc4b30fb1 0x17c465e84148237 0x73e0c886cf0a6a 0xa8415180190196) (w 0x1d430c8283198e 0x136c32d401987de 0x129c09842198b2a 0x13646a1811b1a96)) (q (w 0x1d430c82190032 0x36d4526401987de 0x17a430885c9009a 0xbb43bd84d509b6) (w 0x1cc00c8597049e 0x132c51c401987de 0x1f3c00b87d90263 0xf4090822780e6))) (q (q (w 0x272c08d836b009a 0xa8415485e901a2 0x35f42ca8ab51516 0x1b3a00cc3ef0032) (w 0x1540c883830e36 0x74526423f8246 0x27466d427780aa 0x8fc38d86f702da)) (q (w 0x1436786d90da6 0x5c21181cf0322 0x16542cb83ef0f9e 0x295403982a504ee) (w 0x367430c82ff0602 0xfbc00c89b10236 0x374466d40058b2e 0x250438f8a551a0e))))) (q (q (q (q (w 0x143088325047a 0x644d885970b2a 0x1c6c66d400587de 0x29840c883ab0d9e) (w 0x136c2f482a504ee 0x367412782ed09aa 0x1dec1f789b10236 0x250204ec073110e)) (q (w 0x73e3088a4105da 0x26c40028887013a 0x9aa002c3ef0032 0x16c62f85cd0dee) (w 0x247c11a8d59075a 0x26c408d822707de 0x1406580d507de 0x2762ca85970032))) (q (q (w 0x317c52a831f1135 0x1844192823d1282 0x26c42cb8595013a 0x1406583ef0032) (w 0x1c6c1d58cda800b 0x1bfc38284db1616 0x46c6ce832d049e 0x221c0e783ef1362)) (q (w 0x644d880050ef6 0x943ea807307de 0x2682002c073116e 0x143ed4019969e) (w 0x1e8c1778074800b 0xfbc1be858f1afa 0x367203ac0730ac2 0x35f403a8887029a)))) (q (q (q (w 0x15841f7858f0f46 0x143ed87d500e6 0x163c387d1004a 0x15b453f80a91239) (w 0x384060402580be 0x135426d830a80eb 0x247448f8d5901aa 0x17c039856d1586)) (q (w 0x1c8c4c18036813b 0x1654185838314aa 0x108c51c8129119a 0x242c45d83a9009e) (w 0x18044b484d10a02 0xb41f7805f149a 0x12cc2b6809d057a 0x17f42ea403780e6))) (q (q (w 0x250448c88e6813b 0x29344858819093e 0xc7c1f78c3d005a 0x2824308856d00be) (w 0x2d3c35a40a980e6 0x105c098895300a6 0x253402780730ada 0x941f7802d0fb2)) (q (w 0x96039856d0026 0x8f405f871701d1 0x184418f8075064a 0x29341408013004a) (w 0x1cc016805f0ada 0x25343e38036804b 0x180417d856d0fb2 0x1cc3e980250f76)))))))) (q (q (q (q (q (q (w 0x13444b487ce806f 0x35c18f80a903a2 0x180401280370c22 0x1402f856d149a) (w 0x354646402580e6 0x2b0c48e891f1ab2 0xde039805f0ada 0x2f2012c0250fb5)) (q (w 0x943ea4075807a 0x25430b830a804b 0xdd41f789ef1216 0x163c3bd83ab1bb6) (w 0x1cc02f856d149a 0x1dec6be83ab0462 0x17c1f78a4d0b1e 0x1f6c03983750ada))) (q (q (w 0x250417f8274812b 0x376c5dd8a19113e 0xfbc61e856d072a 0x9404a87db00e6) (w 0x2522002c7d5000a 0xa04719882511fa 0x1600287d0804b 0x1bbc14f8dd90d3d)) (q (w 0x1cc2b68a8f0c72 0x9846b28592812b 0x1b9c36381728153 0x35406bc51b017b) (w 0x17c30880a91396 0x1172074c0730ada 0x143c3411b8a02 0x336c0678d4e800b)))) (q (q (q (w 0x129438b871f0dde 0x14645868b0b09b2 0x33e1f78aef123a 0x108c03980330f5d) (w 0x2d401987608253 0x4c600287d900e6 0xcc3f6822f0f7d 0x2474268862d0ace)) (q (w 0x2bbc0ad414d80e6 0x1eec48f849f123a 0x5360028131029a 0x56e03980330f9d) (w 0x86c0828c2b03a9 0x2a3c1f785670502 0x194c28687bb00e6 0x14098814d02b6))) (q (q (w 0x129c0b3815c829b 0x5343dd890b093e 0x14098865302b6 0xd6c12a87d2829b) (w 0x13440a6862d000a 0x9520aec131123a 0x59e1ad862d09a2 0x157c04688431089)) (q (w 0x20cc3d2408d85d6 0x3c2ea80a70bf6 0x1a5c282807d01ee 0xbac3bc80b9011a) (w 0x59c485849b134e 0x2d41ad87d31356 0x1804002803308f2 0x53403981310c5a))))) (q (q (q (q (w 0x1f540ae816d02d6 0x236469880080fb 0xb4412881dd1729 0x341464a83910596) (w 0xdcc1408243020a 0xfbc3f887c906f6 0x1cc02f856d149a 0x16b41058996814f)) (q (w 0x1e0c08f88a70192 0x2d426884d3089e 0x17c2b68a4d06c2 0x8240a440f780e6) (w 0x126c22388430baa 0xd6c17580f71216 0x23409487f1014e 0x194c01b816b0b66))) (q (q (w 0x140198479016a 0x15b452683610c02 0xde039807d00be 0xa0406082a705b5) (w 0x146c5038a8e811b 0x90c009808c814f 0xfbc0398c3d0ada 0x23412b87be811b)) (q (w 0x210a046c0730ada 0x276223843f013a 0x20144cb88430415 0x27445385050b5a) (w 0x95c3f6835b0a6e 0xdc053808d057a 0x108c3298a4d06c2 0x140198479016a)))) (q (q (q (w 0x1f42b6805f0c02 0x1f6201bc7d500e6 0x2363e7807d8022 0xcc04ec3790f9d) (w 0x160398037000a 0xe00181110449 0x4144bf8ad518c5 0x101201bc281196e)) (q (w 0x341406589290476 0x1f42053ccb7020a 0x32c1894005800a 0xa04644837b0c56) (w 0x1600287868183 0x30ac2b882630b99 0x49c2868cfb151e 0xa0400980db06f6))) (q (q (w 0x36447840f787de 0x141c083862f1702 0xa04009824305d2 0x36603983ef187a) (w 0x1bea088c49f158d 0x1d2c363861d0ae2 0xdaa093c3730d8a 0x47409080cb009a)) (q (w 0x1d40914129844a 0x1d61f1838b0252 0x1f32094c98d0009 0x8dc3e94131806a) (w 0x1f3439d81308293 0x140a480730ace 0x22ac1cf41318252 0x2aec29d414d8802)))))) (q (q (q (q (q (w 0x1f3a0aec53710a6 0x1b1406141318262 0x2b0c2b38509004a 0x52403987cd01aa) (w 0x4c43e78005131a 0x1db41828238804b 0x18444e5897f0492 0x5e426080848187)) (q (w 0x1cc300868708be 0x1440b940858c5a 0x1bbc11c86cb06a6 0xe1c2b3851b178e) (w 0x14603986110eda 0x32c08a80971251 0x18443b6805101a2 0x21604287ce80a3))) (q (q (w 0x9400280c30291 0x15401a8148812f 0x25c3f480d50246 0x1560028025010a) (w 0x23345048873027d 0x159c1f9820305da 0x35428d86111396 0x1440a4408580e6)) (q (w 0x94002850900aa 0x1f3202ac7cf0fb6 0x2b0c06480d50e7e 0x12628d8048812f) (w 0xb2401481b10c05 0x12406581151252 0x3a2014c2810c56 0x5240024085810a)))) (q (q (q (w 0x184405489cb0052 0x30e039805f0ace 0x12ac0f2829d0901 0x1cac34c873d007e) (w 0x1cc2b386eb0dde 0x272c04a80cb00be 0x1cc2b3805f063e 0x2fc412403f8196)) (q (w 0x2fe06a851b1c66 0x283c31882851a45 0xf8c6618a5f1c4e 0x24ac0c78cbf0076) (w 0x16dc05e826116f6 0x146c0d18a630ace 0x379c05f807301aa 0x25c09480c30fd2))) (q (q (w 0x17c01280050a12 0x1d46b1403b80aa 0x6242b7854106c2 0xfc29b8d4f1ae6) (w 0x159c2578ac301aa 0xfa03ac7ed00e6 0x25e4e580d701a2 0x16fc0188c1f1401)) (q (w 0xdbc6b1800f1412 0x62429b854106c2 0xc941418d4f1ae6 0x3240658637012e) (w 0x1f740b589a701ae 0xa43df85b7010a 0x272c2b380a900ea 0x1cc3f6805f0c22))))) (w 0x1d404287dd0982 0xec3f986110152 0x14284805500be 0x9601280730ace)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,84023517546420924298870789),(2,131956428963893),(3,220453289377796),(4,2040039),(5,37782141857665005685907481),(6,17114497145),(8,139102516093015),(9,4169432588349610565637),(10,14646962521644095184916),(11,7933054781343073214504),(12,968389375115337745),(15,1139541012282531985),(17,66498447197159077107204240),(18,628946081114469218645698846745),(19,116551789518869),(20,21104029870475420226951290270915960840),(21,1040455773166649551),(22,572019281592967209),(23,7231862348606625349765),(25,17114521721),(26,30830744594392693826854916),(27,30830818381368988665118745),(28,38388006963239394505875509),(31,11419342040929368869007678005775689797471591112708),(32,56221839806623085169639464),(33,69521425950588290358050857),(34,1837518131426869265),(36,2535437389880744603344391999913988),(37,968389376189669408),(39,7933054781343543337013),(40,21104030014091275970069634931000352793),(41,4575053769298483200020),(44,436871705521192977),(48,66527433515093),(49,1148557009912299735),(50,79723788034088),(51,84122438541352),(52,123709353566353),(53,79723788017704),(54,132501419229224),(55,7933032308980910915600),(56,16711868629),(57,983093),(59,990909028627521670),(60,14610384318460303433760),(61,77380624486819677278044305),(62,117106310848599),(63,1085487359648276489),(64,14499703821029274386472),(65,16711950551),(67,572010484829167641),(69,828759099465596967),(70,117662039375993),(71,1139540462862303411),(72,1085485721589309585),(74,170161456053517870783137439791692558434308),(76,69521425837985653746442281),(78,1753191),(80,572025879736803407),(81,4686035995257410584622),(82,6457081081462711713832),(83,3763527634444456624153),(84,38387896287282397079478280),(86,72845824380588575295676456),(87,936843839980765224),(88,572025878461775924),(90,140203840405625),(91,1751951388109856789),(92,80274080735272),(96,237710783708750192395686191120),(98,117110270533684),(99,14429438073),(103,172884213875440686321905959397128233386016),(108,171523084407756930956526278590338246713368),(109,36264903326672848703105871815657863095327349997572),(110,1393950399820045201701611512736938624844898329),(111,972878685320454184),(112,38386973711363192876605465),(113,1017911383931650100),(114,123709555384467),(115,959370085729984564),(117,10268876852),(119,127005875183656),(120,990910679572750469),(121,117108257234996),(122,10000310324),(123,1393950399820045201701611512736939174063775768),(124,14295408692),(125,5608368711288796930101),(128,257508152820024850473084444693),(132,391843407506776071),(133,6567824606745649446964),(134,4686031501553253597228),(135,1085484071046717480),(136,563012082338586711),(139,562980193548214313),(141,14430126287),(146,136901613223976),(147,48020917240859311832254813382696894505),(151,4686031507602916499503),(153,314470925933352358087085096985),(155,101167352103084),(156,38388006868658302424105004),(158,959370086669647924),(159,309512818251381413798393987076),(160,120960977658043),(161,171523084407766836593014130278595991773192),(163,1139507474359001140),(165,1139543211977138389),(166,68010121061568522342170759),(167,72845639868082702519509032),(168,77379554490088415019925649),(169,1153045214430617745),(170,508967238012215341),(171,72540862348138216845746217),(172,14942245535912384790553),(173,17113464885),(174,69822698030642590179262504),(178,314467903397437900574878277653),(180,1794263),(184,139104932995124),(194,8892344050210917417096),(195,2576145820408806596963043438116868),(201,68727664771117),(202,981902930562629780),(203,123709487546488),(204,11611185192),(205,139104395993303),(206,11073388584),(207,15503491181),(208,11611185204),(209,562979093499682836),(210,11074052148),(211,1139543211977138216),(215,4685941425711475925000),(218,468430988847120391),(219,18740600954530314533937159),(220,4685941425712012869679),(222,139104396042277),(223,3320805788220366635047),(224,3800434644935629807637),(225,96218475716648),(226,127005338427432),(227,100616522227752),(228,999912929481662609),(229,127004801294376),(230,100617260753031),(233,138553498247253),(235,2535603291982183805040821090811980),(236,123703179010133),(237,1116994424627699753),(239,1013432526470570197),(240,138553499222109),(241,14430150809),(244,6612380001716673094515911618576452),(245,1135039063399112893),(246,101716033871912),(247,846777896961876020),(248,132506654711848),(249,792724803009544232),(250,828759099600830504),(251,792724804889280552),(252,828753601908244520),(253,8117490733720175542417),(254,828759099466383400),(255,53327991832593),(258,38387969849055071787474988),(259,1143967637505220663),(266,38388006927186405009727526),(268,572024230469443663),(270,69827377356839),(271,120411020501140),(272,12819341489),(274,29138736037893),(276,101708315557912),(277,76170517976495792168534069),(278,314474553374970580061811040311),(288,76473450389659853459169320),(290,2271887384668280129627101616799752),(291,77380661425349872177651920),(293,1085494516071628840),(294,309521886191328365325746274324),(297,37783064338996525166714933),(300,123709488275508),(302,76472417223339398754893865),(303,4685981958111477760041),(306,65289853518002667821711440),(311,97318524297256),(312,132503030849576),(313,1085487370991141009),(315,4169432588348402376709),(317,132503030603816),(318,8523220004906784768040),(325,1153061708514386092),(326,12282388532),(327,12550823988),(328,1017933926738911284),(329,8117549295362765340820),(330,2039895),(331,2040022),(332,1753208),(333,614083548195143309218628640821),(341,118761551667348),(343,103916265316404),(344,136901949841460),(345,846777896962129972),(346,846777896961998900),(347,74961665957369359715942552),(348,846774597487591476),(349,846777896022474804),(351,314474553042879639991171342361),(359,1884374),(360,53332421566486),(361,8707601839863068270612),(362,4685981958108659130390),(363,4685936918815998140438),(364,828762946682650664),(367,101717106917416),(368,101717107744820),(369,136901614297140),(370,101717107744808),(371,1040421682399911996),(372,20770952211765379494974515999617990660),(373,17114554581),(374,4686022496006152257583),(376,16980295892),(378,38388006927186405009727496),(379,1116994424628510773),(380,1116994424628510761),(386,314474553079579449162203340806),(387,855784546460835975),(391,38387859393793699971702821),(392,563012082338209833),(393,3541923490836615577604),(396,9371945888629166178446),(397,1017930623573082164),(399,4612235519711314026504),(405,103366442139700),(408,12685107252),(409,38387933104204405648506956),(410,633902377916805768217620832278),(412,1139508573870653492),(413,9335065899184054960180),(415,12685000756),(420,174830805049398),(424,12819292332),(425,37936842579973),(428,69825095983126),(448,1085494518957334568),(450,8707709969686982205492),(451,572025875844210733),(456,1842001386330562566),(458,508963388110790697),(460,7822266265148872368180),(461,1022418281489924148),(465,27808430162463454560198676),(466,14429610036),(471,77379554494590914934702240),(472,6051022999119355945012),(478,66498890031595289398247476),(479,9445881516150320767028),(480,20771641885502098480616574748557869080),(481,124257967702056),(483,110621398517234025747955790),(484,418881500093194260),(485,572024229395554336),(487,16979533911),(488,33854018585813373099032620),(490,1139542110049198132),(491,10000318516),(494,1085494518219399313),(502,1892391),(512,123709689569425),(514,215417586800046681877540683794),(517,101167352094772),(524,117112150016204),(525,123709756153998),(528,8302025742199402209332),(531,4685981958111276490793),(538,309511305987302251089151295506),(539,1148550408010080308),(540,139104395993140),(542,140754468692020),(545,100617059246132),(549,21103705443539299784353635982117109780),(556,14497276117),(567,140199410892852),(569,563003285439995957),(576,53882311630898),(578,3542193743102302847003),(579,14757823148216879308818),(580,103366374359080),(583,738659064540209212),(584,140204444491991),(585,1139511871801598004),(587,11006746723),(598,36876001039406278252265522),(602,136903627317300),(603,33854018585804027250196524),(604,9482766002593492795444),(606,132506319167540),(609,76171182140351087295758389),(615,16175128783),(619,1013430326977044532),(625,37780961243521341462839300),(629,314474552489441285133971152949),(643,20771641885502098480742676638441218072),(653,68723436593172),(655,1139528917520515124),(659,132506654711860),(662,13429792697192867651637),(664,8523224524999086555176),(666,26106183779),(681,68725852823612),(683,132506654728327),(685,38388006891177951707627582),(698,4686036006254808907861),(712,16624648652234798334525444),(723,76171182113325093094850600),(730,97868145918004),(731,66528037117969),(739,8522958762590473715752),(744,71939609680703183319801864),(748,1148550411634614478),(752,846779546632224820),(774,1121528813467402393),(789,238718270792998917),(797,4686036006805437251688),(800,15235530967),(802,9408830365177337749556),(806,102815344263220),(817,882806693041438772),(818,123709353820313),(820,38387859348748908074704921),(832,314474552969038610054706028588),(840,213856219611140),(842,1134975282261442644),(843,17114587340),(844,218254266122244),(846,213858904293420),(847,222652312633348),(848,8855121781695761948710),(850,617055278336606225),(853,1062973771504853198),(855,14967038078),(856,14899929267),(857,3186967),(859,3252503),(869,3318049),(872,3219749),(874,468425493705162760),(879,3252519),(881,9482765964655509372982),(885,217707194990636),(887,222105241501740),(888,224854020571180),(893,216060075294796),(897,17531453724441157293981700),(908,2662693),(909,3187015),(914,222657145061452),(915,222854899623069623167546884102),(916,217709342736460),(917,26643054691),(918,27381252195),(919,26374619235),(920,382819713698390024),(921,27112816739),(927,123709488275604),(929,17114734694),(930,3318111),(934,3285359),(936,18135842856281025699545094),(937,136354543091924),(947,93546427804269036253209593955560716112317604988002341),(949,9408924968811891458255),(950,572024226576769071),(951,7859236316688711581841),(952,626468994618899092284591743001),(972,3320765255822310834192),(975,117661972242536),(977,4685981958661636489263),(980,126458871332960),(981,30240126844935),(982,572014334193311791),(983,139102583201876),(992,119861063303365),(994,51682885427219),(1026,9408879933364500881543),(1030,1139543212379840724),(1032,1139548160517644476),(1036,69827377741886),(1037,15436030057),(1044,572010484829167671),(1052,76776124715054913644306484),(1053,53327991848977),(1054,8522967767039405907993),(1055,1139531663681945745),(1060,76776124715054913040326708),(1062,999899734268543136),(1064,207992666979528472166138044437),(1067,571987392802971689),(1069,31435023095305515644919826),(1072,387339256311463940),(1073,141303419248764),(1074,76473708756679523212951740),(1075,3542202753600629358668),(1077,123709353566344),(1081,37782363340203724858834988),(1082,141295700902008),(1083,4686022496006420889647),(1086,101708449775640),(1087,1130506872912248884),(1090,544997683157966889),(1093,17114734823),(1094,38387970114800438842490927),(1095,1040455772629491847),(1098,30240126828564),(1099,1153060609002799292),(1100,101715093651496),(1101,3320765255823988736044),(1102,562979093835259945),(1103,38388006967746843095203917),(1107,14832804046),(1111,108310284689493),(1112,15053106167432971141196),(1113,105784551419031454325784596),(1117,16980353230),(1119,572019281996005438),(1120,8892267488468502978696),(1123,69827377725500),(1132,33854018585810625662386222),(1134,34088551882790),(1135,3800457171732007165972),(1138,31131979875570177766735876),(1139,3320792278522472734724),(1140,1135039062660972740),(1141,2039910),(1144,32989040255012),(1147,16980336855),(1149,16980091054),(1151,130300517498972),(1153,9408920468511067455663),(1155,132503634845736),(1156,69827377856604),(1157,62128917299292),(1160,37782510954677715259981856),(1166,62128917299232),(1167,62128917282848),(1168,139103388934184),(1170,833265998501306502),(1172,30240126844950),(1173,508933148923707417),(1174,5963285945831363350983996258435077),(1179,127007888285736),(1180,68727664648261),(1181,4132561614353581309996),(1183,8892371098198235644000),(1184,283758665985802284),(1185,88859811125191751070040070),(1188,382836208453320729),(1189,4132561616001506328620),(1191,124259042361493),(1192,15503646760),(1193,32989040254996),(1200,62129386627089),(1206,8707709976289488437393),(1208,77380587593326026394345497),(1209,5192923329040604049862136034672693),(1210,139104060399804),(1215,30238717452295),(1216,3394583758414589141012),(1220,27808430148951558582378502),(1222,15101255893),(1224,1013428677844279441),(1228,132503634845841),(1229,7896161326732369788982),(1235,14295687315),(1239,136901614051380),(1241,8522967772538641768473),(1249,986405429000274068),(1253,563017031214342189),(1273,1892518),(1275,69827377741871),(1277,29017724939481407440912404),(1280,69827377872990),(1281,9445746394417134698656),(1284,8523849807),(1287,3136320334185749331972),(1292,572025879736934494),(1298,999903582626250897),(1301,4464575966839121977352),(1303,1884247),(1304,50583239565331),(1307,53198897996225465208152199),(1309,1949927),(1310,10847144930335655264275),(1312,69827377872958),(1316,463901000940683289),(1318,508963939007627272),(1319,16980090932),(1321,1787959290313760772),(1322,69825498669118),(1326,279807698175818431620207411216),(1327,3173083187703512612868),(1329,68727060734029),(1330,34088551653395),(1336,1318928),(1337,123709353918617),(1339,8214690355266556165292223898001429),(1346,4612172457768168833068),(1349,29139474259987),(1350,14497276111),(1351,68725651234869),(1354,69827176046639),(1357,1824004580007124998),(1358,4132331908230449299472),(1359,314470621930798349222781698064),(1366,382828510462550021),(1368,37783101318059662709833774),(1370,508963937866588197),(1372,96114288681857373186736174),(1376,3099363781346339233798),(1377,22542136057876),(1378,468427692124086289),(1381,468396903785209861),(1384,122604070346814),(1386,1769943792292634630),(1388,69826370846779),(1392,68725181653069),(1393,572025878663061551),(1395,1139515171947372722),(1399,68725986926624),(1403,1139540462862303419),(1413,1824027674583752780),(1414,1783495277937418316),(1426,1153061709118554287),(1445,990912328840544404),(1447,14430126175),(1450,15839584420),(1451,140204444623032),(1458,15503646772),(1459,1842020078028251140),(1462,508963937061117969),(1465,52232909922324),(1469,544961945942655001),(1470,3837283092687386517525),(1471,8302034751048126169233),(1475,9445881521099398504670),(1479,1013423728363954336),(1485,139104396042404),(1488,1013428677710028948),(1491,136905372737751),(1492,139104396001444),(1494,122609976647877),(1498,139102651064473),(1499,1153060607593439420),(1501,572025879736934462),(1505,8302025743848535875744),(1506,1013428677710069908),(1521,29140346839060),(1525,1139548160517439581),(1527,84023517582450822507331602),(1538,38386715538020300621275180),(1543,1139540462862188716),(1547,131956831363177),(1551,2535603286540910613948541442342918),(1552,563017029805056045),(1556,1764713253186827332293595865694212),(1559,4685756755037546512428),(1566,563012081197359145),(1572,4686036006804967399511),(1573,572025879535558743),(1575,132506654974148),(1581,1085494518420775118),(1583,218254735982601),(1584,1130524467044843668),(1594,1139534415213011092),(1598,4132561606655657492524),(1599,3837386660635610390535),(1604,391843406902665236),(1607,563012082338611285),(1608,33539064520742),(1612,3320805789321354428420),(1614,9335178533711067709628),(1615,14899962071),(1618,563017029335531597),(1622,88255421988844984502124548),(1627,30830818381368988665061396),(1633,414377900196921350),(1646,69826370822199),(1647,122058073014417),(1649,4058752127205888016406),(1655,3542193746401240399948),(1657,4686022496006420889679),(1658,69825498677327),(1663,15101255833),(1664,468427692124217361),(1667,572025878663061566),(1672,131956831232041),(1680,549493036447866899),(1689,468400752277356569),(1693,69827377856572),(1694,27203708975708465048772612),(1696,572010485164728400),(1699,2089231806845364757556692634509333),(1703,68723436593188),(1704,1787985132931104774),(1705,572024229798355023),(1710,562996686625349657),(1712,4685981958660092977200),(1713,468418346275381273),(1718,68726725271643),(1721,68726724976693),(1725,2576175538829759688598221079699511),(1726,508967238012370989),(1729,14228693133),(1732,309519165997571786765207502926),(1734,4612235519711716900941),(1735,563017030140936269),(1736,508963935651946513),(1739,14899929171),(1742,558479892791279660),(1745,468430992672546863),(1747,563017030140862524),(1751,21104030014087648602418576122127507497),(1752,391835709247488007),(1757,468412297619251205),(1763,68725584339004),(1766,571990141984759834),(1771,314466089934835922396606816260),(1773,38387232159432809629687833),(1778,309510702520629220342969499668),(1780,9371959417022582866041),(1781,1819484489450373164),(1782,855785096552194183),(1783,572025875709927444),(1788,441397847553171506),(1792,468400752277233669),(1796,122105344938054601393897476),(1797,16980353120),(1801,1783487578738401321),(1809,69825297080375),(1811,1783494178157273166),(1817,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613086 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8c1f48333117d 0x159c3d1812f111a 0x2f8c18782a88063 0x77c5bf403b80e6) (w 0x32463a877f0982 0x5541ef83f30076 0x163c03985671afa 0x250432e405588be)) (q (w 0x43415185e90506 0x1424018858f0266 0x31d434a403180e6 0x32406a85090f9a) (w 0x9c01d40318062 0x159c018815500aa 0x1a7a013c58f00e6 0x9c3e7403186fa))) (q (q (w 0x9e3ed8025000a 0x4cc4a0838b0f45 0x2eec2b3851b0246 0xee03986111396) (w 0x163c3088d8d0381 0x48202ac0730ace 0x1e8c1be838b14be 0x1542a983251282)) (q (w 0xec06880cb0266 0x272c50c8bbb0ace 0x64201dc0730c22 0x1b1436886b30006) (w 0xdf40b982a50d8e 0x1e8c6d183f30bda 0x272c5dd81331282 0x146c2b3803b0c22)))) (q (q (q (w 0xdf4189400380e6 0xc944a087a307e6 0x34406580550aa6 0x272c01d81330006) (w 0x159c5dd8a190c22 0x9c28487db00e6 0x1f32001c025000a 0x250201dc7cf18ea)) (q (w 0x11fc04a40758a36 0x1d406880cb00aa 0x376c30889cb0152 0x17c2b38bbb1432) (w 0xc01387db00e6 0x532001c15b004a 0xa012c0890836 0x1a62013c07301f6))) (q (q (w 0x9a02ac6df125a 0x34ea013c00306f2 0x159c03088c71b12 0x75a03ac07306e6) (w 0x16c176831f1562 0x1844039856707e6 0x54c0128076810b 0x1a1c26089a70172)) (q (w 0x2143dd8a710ef2 0x37bc09c80750646 0x184284860106e6 0x1cc28d862d0ace) (w 0x1843e68cb70fb6 0x24aa012c0730ace 0x1bac70981731b22 0x15436480730ace))))) (q (q (q (q (w 0x32246d8811f01fe 0x17c03acac30346 0x146c2b38509004a 0x14013837900e6) (w 0xdec02a40258006 0x17c06580730ace 0xde028803680ab 0xd6409c81030609)) (q (w 0x3262028c6111396 0x1de0398567063e 0x1ca4375857110ed 0x159c0268c5f060a) (w 0x1dc03986111396 0xdcc308803700a2 0xa0c3998480806f 0x25403b803f14ee))) (q (q (w 0xdcc06580d100c2 0x17c18f80a91396 0xdc03985670c22 0x50a01bc0cb01a2) (w 0x326430a83e90ae2 0xdcc02f856700ee 0xdc3ed404d80e6 0x9401380050a12)) (q (w 0x9600183790006 0x100405c80af19bd 0xde17584f7134e 0xfcc5b6836102b9) (w 0x1eec03985670ef2 0x1f0a028ccb70fa6 0x1cc65b80b5006e 0x1de4a887ba806f)))) (q (q (q (w 0x1465b8051006e 0x1aaa01bc0250006 0x14dc49b800f100a 0x5e426182eb134e) (w 0x4426087bb0fa6 0x32403980a7016a 0xc0128005006e 0x159c28d8074806f)) (q (w 0x1cb2028c05f00e6 0x154c22885f116ce 0xa7402686130822 0x3440398b7b053e) (w 0x30409040758196 0xd22042c05f020a 0x121402a830d0e16 0xfc04a83250506))) (q (q (w 0x18402683930c26 0x3441b9805f0ace 0x21413082670196 0x1cc028807504d2) (w 0x194c0028509006e 0x160138003004a 0x1f5400283790005 0x1642b80288007)) (q (w 0x250440c83d11481 0x2a3c3ac852c804b 0x32241bd800b0722 0xa740d68c1e8017) (w 0x137c5bd81e7053e 0x1cc2b689f7152a 0x9e30880cb00be 0x14b41d68a770ead)))))) (q (q (q (q (q (w 0x17c04a80251ae6 0x184406580d10016 0x1cc2b682f5004e 0x11344a1402780be) (w 0x639580010be2 0x1d9a001c0030f0d 0x45c44a851b0a0e 0xa6039885706e6)) (q (w 0x104c08383590959 0x23c42b8818f030e 0xde30882811a76 0xdc039829f0781) (w 0x24fa014c3730052 0x62402d812302da 0x105c00c4037912a 0x23746488204807f))) (q (q (w 0x1de413d81f50352 0x225410b8189006e 0xfc3e7403792a6 0x53c1cf403f8fa2) (w 0x1f641ee8a7111ee 0x32401f87790f9e 0x18043e982f7006e 0x1fb201bc0730006)) (q (w 0xfe03987f5002e 0x1cc3ef80170fb9 0x5c5cd87f0809b 0xfc001893f00e6) (w 0xdc02689490312 0x26343e740378f76 0x2252028c037007f 0x1f9a02ac7d9037a)))) (q (q (q (w 0x1f4c02a80d50336 0xdc00187cf00a2 0x1ef4406897280a3 0x1f243e186e30296) (w 0xdc28480510f7e 0x1fb201bc0030b76 0x1f3a028c8030066 0x1d60398055818e)) (q (w 0x7c41254037806e 0x2564308120810b 0xc042c0850fa5 0x50462d4037806e) (w 0x7c41c088a7041a 0x1f4c04bc4cf0a6e 0x2be44587da814f 0xde03980fb006d))) (q (q (w 0x2e6c0c483ed03c9 0xc05ac05f0ada 0x1f643e98073006e 0x167426a8680806f) (w 0x184457783cb078e 0x1d7c56a8014817b 0xe1c05e897f0eba 0x1f3a05ec6110eda)) (q (w 0x33d412640bf812e 0x13406a84a51bde 0x18442dd87d3017e 0x13601b80030fa2) (w 0x17c17a80050179 0x16ec3dd80730ada 0x1f4402680370006 0x2a5410e81e6800b))))) (q (q (q (q (w 0xe454740bd8c22 0x2f417a80250073 0x2fe039856d00be 0x353c6b98189033d) (w 0x17c05e82f5004a 0x2fc3fa80730ada 0xdc15e80bf8b76 0x1602680050006)) (q (w 0xd41a98d970861 0x263427887cd01aa 0xd63dd87cf000a 0x6642be832305a5) (w 0x1f3406a824b021e 0xc3e787d3131a 0x12201ac035000a 0xa0431587cd01aa))) (q (q (w 0x1ef46ae80248093 0xbd42dd898d0092 0xdc00187cf017a 0x17c039856d000a) (w 0x2dc2f84005806a 0x2a3c29687550a6a 0x184401282830a36 0x15b402f80bd05ea)) (q (w 0xdc00185bb00e6 0x1600282bd006a 0x1db406584051251 0x1eec3088cb7020a) (w 0x9201ac005006e 0xd2012cdef0a36 0x2fa01ac003010a 0x92024c5bb0016)))) (q (q (q (w 0x15b402f80bd004e 0x12428480730016 0x16ec0028037006a 0xcc3fe40058006) (w 0x1d0c001400b8fd6 0x22a002c0050fb6 0xbf46488189120e 0xa0402982a3112a)) (q (w 0x20fc2d585dc804b 0xe3c3bc83df04f6 0x11141498361158a 0x15e403f80250192) (w 0x1f6417b88f70996 0xc3008017082e 0xa042b081b9057a 0x1f443e78073000a))) (q (q (w 0x641208778804b 0x1f643dd8017082e 0x9403980030f9e 0x382c4b840258fa2) (w 0x52c3e640278a12 0x1f3c43187d9004e 0x1cc02a8003004a 0x9e19280e0804b)) (q (w 0x138a01ac2811a8d 0x6e41c38035044a 0xde03982810ac2 0xf9c2888c7d1211) (w 0x294c08c8353071e 0x1bac01a8015006e 0xe1c14085610372 0x1202013c073004e))))))) (q (q (q (q (q (q (w 0x35b44848a010a8e 0xdd41f5872518fa 0x4640b98353071e 0xdc365801514a6) (w 0x6e428d86ef0dd6 0x1cc1c382810ac2 0xeb42cc8484802b 0x35cc5478cdd1b9a)) (q (w 0x5406a8035064a 0xc601886ee802b 0xf9c577893916f9 0x166c0b28a00806b) (w 0x1cc2b08611006a 0x2a3c24f8252806f 0x308424f81c08093 0x1cc2b08611006a))) (q (q (w 0x354c01b80490062 0x184401a80cb01a2 0x5201ac0730ac2 0xa040dc8387004e) (w 0x2b200ac0730ac2 0x5c0ff877902d2 0x16ec00a87bb0f9e 0x1664459402780e6)) (q (w 0x1bbc52088190e8a 0x17b415140379282 0x29040878da30646 0xdc119859b109a) (w 0x13c44c687cd02f2 0x543dd87cf0ac2 0x1cc6f7851b0b76 0x1f4200ac0270fa2)))) (q (q (q (w 0x35401a87cd0e7e 0x16ec3e780150192 0x15401280050006 0x1ebc3ec401580e6) (w 0xde400a402580e6 0x2f8c6ce4015800a 0x34cc15482830f5a 0x1cc2b0818f0c56)) (q (w 0x36742a38df8804f 0x2ec151818b021a 0x9c52f82851516 0x17c0d78ddb023e) (w 0x9e1be80730ac2 0x25040f3854d1481 0x9c28d81a3153a 0x158402f81af1bb6))) (q (q (w 0x34ca01ac07303fe 0x1d4201bc18b17c6 0x31f46b6403d807a 0x1d142cc84e10726) (w 0x1bbc4a0865f0cba 0xf401383250c22 0x47c6ed81af006a 0x1cc2b0803700be)) (q (w 0xd62788042804f 0x1cc2dd802700a9 0x9e00a80050006 0x15846ed805f0129) (w 0x2394122403780e6 0x10e24385f0807b 0x79c2a6854b0cb6 0x2b5400386f504da))))) (q (q (q (q (w 0x186414180d506fa 0x34406581af007a 0x5b4039856100be 0x1e06580d1006e) (w 0xc606580d10061 0x32434a803b0fa1 0x1e2dd800701aa 0x14b43aa837d0d21)) (q (w 0x16ec0188007151e 0x17c0d780cb01a2 0x2ae2003c0730ac2 0xa8438485e90a9a) (w 0x31fc0f2821315aa 0x1c100818b1a66 0x158402f81af1bb6 0x5a40ca400780e6))) (q (q (w 0x1c02a40318122 0x14001802700e6 0x1e1c0028379002a 0x1bac0008c288007) (w 0x28f414088950a36 0x18443b680810dba 0x353c42882c88003 0x12da002c2810686)) (q (w 0x2b8c625803906e6 0x1fbc0198808800f 0x105c5d6845c802b 0xde25388b0804f) (w 0xe644e85e91395 0xa01dc247170d 0xb9406f403d99fe 0x13cc01d40498006)))) (q (q (q (w 0xf43e7403b87f2 0x3bc001403d8fa2 0x14e0768002809b 0x32409580e500cd) (w 0x1f641c3817d0002 0x1cc008804d0f76 0xc01e87d108da 0x19f401d85d88003)) (q (w 0xa026c7db0077 0x1a943bc406782fa 0xc300829b0256 0x23a41b080730ace) (w 0x14dc3ea80531742 0xc026895108da 0x1f44008800100ce 0x7643e68073007a))) (q (q (w 0x1f4c039803d0fa2 0x1cc03e80748003 0x3dc06d8078809b 0xc089856707de) (w 0x4a033c0730002 0x1cc00080670ace 0x19e05787d48027 0x108c03a804d0026)) (q (w 0xda009c0770a8a 0x5bc1f88d411412 0x1bc400181131222 0xe1c57186ef0d96) (w 0x1f64026c4d91c46 0x4c03980010022 0x14c43dd40758a8a 0x1514000801309b2)))))) (q (q (q (q (q (w 0xc089807510fa 0x1d60f187ce8027 0x1f32009c0130006 0x1de00687db1052) (w 0x151400087cf00e6 0xbc43ec40798026 0x400b807880fb 0x1e603980130a8a)) (q (w 0x1cc03fc00d0fb5 0xc13e87ba8103 0x151400084d900f2 0x5c3e780130102) (w 0x1cc2a280010026 0x63e783790fa6 0x4e03983cf0fb1 0xfc422d84d104c9))) (q (q (w 0x14c0ba829b0ef2 0xc23180730c02 0x2f1203cc001082e 0x105c001846300a6) (w 0x14e00080790fa2 0x14c03980170001 0x1e667f87d080a7 0x422480530079)) (q (w 0x1cc0f18016807b 0x1f4200bc0010006 0xf40ba804908ce 0x600080170006) (w 0x1f440398459009d 0xc231804e802f 0x33fc3e88073002e 0x4039856d0006)))) (q (q (q (w 0x962118025002f 0x13401ec0170f9d 0x19c3e94049804a 0x12401e804d86f2) (w 0xf4001811301b2 0x108c01280010092 0x19943e840498f76 0x180400181db0092)) (q (w 0x146a024c0730002 0x160018113000a 0xb141688a0909d5 0x1bac21a86991596) (w 0x341c26c80050f8a 0xa04084811710ae 0x11454e404f8002 0x15c7008a09071e))) (q (q (w 0x10d4174841106a6 0x1bc43958d210be2 0x215c14080050dd6 0x408b83790c22) (w 0x6fa002c0030226 0x1c10a8c21093e 0x2b8c308800106f2 0x363c3cc80ce800f)) (q (w 0x2b8c26c8c490432 0xe400181130c22 0x1bea01cc0010222 0x5bc363812706fe) (w 0x44c485891d094e 0x4441f780010006 0x12400b807c808b 0x1c0c3d5813e80a7))))) (q (q (q (q (w 0x11cc71988571462 0x343ee87f3094a 0x266c3e88053022e 0x1cc00080170092) (w 0x18402787e880cf 0x343e8805300ce 0x1cc00b80491336 0xf40308004809f)) (q (w 0x14c0068de91336 0x1cc0248017009e 0x8b42c78028800b 0x37a401e88850026) (w 0x344cd8005009e 0x400181130092 0x2f0a002c01700e6 0x2e84220841907f2))) (q (q (w 0x11b426080ed0306 0x270c3b7839e8027 0x12610f87c08053 0x3c2fe830710d5) (w 0x11b41b780e50882 0x13040018a7301da 0x13646c78006809f 0xf400282bd0c22)) (q (w 0xde401e40078fb6 0x14c3a1800680a7 0x1e3e880250faa 0x14e00089610ef1) (w 0x19b445387c118c1 0x8ac347835b0392 0x60407680730c02 0x11426887db0006)))) (q (q (q (w 0x14c04d80250072 0x4400280070b76 0x1e039803d0fa2 0xfe43ed8ad10a51) (w 0x13c02483410ed6 0x29cc076818308da 0x1400187d90982 0x1cc01e8011000e)) (q (w 0x1f542db8778800b 0x1cc000800500d2 0x1cc3cf8003000e 0x4039856d002e) (w 0xe5da87d88003 0x293c4084005811a 0x142441c40078002 0xc0028298802f))) (q (q (w 0x1600082908007 0x1a012c5b508dd 0x6742bc8ba90be6 0xc3c340078002) (w 0x5e30080168073 0x401986011091 0x1e3ec8007007b 0x5e0198001002d)) (q (w 0x9c40e1806503e5 0x1c3e740458002 0x972003c7d90022 0x147a008c001057a) (w 0x109a024c001004e 0xc2027c2d51bae 0x643bc800101f2 0x4420b87bb0063)))))))) (q (q (q (q (q (q (q (w 0x1f6400380390006 0x1f42001c7d9002e 0xe3ec80030296 0x234001803d0fb1) (w 0x4092860a8007 0x4602487d8800f 0xa5a001c0030fad 0x181a001c0030022)) (q (w 0x1e1a008c001024a 0x1b200bc7cf03c6 0xb9c51740398002 0x3cc44c82bb0646) (w 0x1e1c000819d0006 0x9643fa4017802e 0x226c18888d8807b 0x363c051849f06e6))) (q (q (w 0x28041bc8343068a 0xc30884d91a0e 0xfec3bc40498002 0x1a1c3ea852f12c2) (w 0x15b40be84f50026 0x135c5d0839f0fae 0x1d402487d108da 0x194c001862d01e6)) (q (w 0x4e3c38001002e 0x18b45aa81eb0a7d 0x5e000819d0006 0xe400b81e3059d) (w 0x3cc0ce839b0576 0x2dfa024c0011132 0x16bc59240538802 0x1f04453833f18c2)))) (q (q (q (w 0xa600082eb0052 0x1863ed83790e85 0x240c322406580aa 0xa428c85050936) (w 0x1424079818102de 0x1f4c09380010ef2 0xde41f789610222 0x19434787db0faa)) (q (w 0xc31685090ada 0xa6009804900aa 0xef42fe888f0049 0xe7c260842101e2) (w 0x135c079846d1742 0x1df2012c0010a6e 0x1ffc279896100a6 0x1e02029c56d1006))) (q (q (w 0x25840be83af02a2 0xc31688090d0e 0x3cc2368ba109ae 0x943e840658002) (w 0xe7c1bc805300ca 0x135c079846d1742 0xa43e880610ada 0x4009804900aa)) (q (w 0x2892009c7870fae 0x3e4260864506ba 0x96000817f09ee 0xb3416481ab1bd5) (w 0x12601383c28053 0x3c1b7806b005d 0x5dc03d820d008a 0x67407c83a50c9a))))) (q (q (q (q (w 0x194c3bc802f8002 0x18b434484170032 0x1f5432980130006 0x29c3e787d10a8a) (w 0xba022c7cf0faa 0xcc001862d0d12 0x1e040228015012e 0x4c20b80330032)) (q (w 0x7fa005c0450016 0x4562883b1582 0x2e00587ce802b 0xdf41a1801514b9) (w 0xfbc1768bbb0b1e 0x12200ac6110ace 0x108c00a87d30a6e 0x1f3c3e880010006))) (q (q (w 0x2e02a80130016 0x5608282d7057d 0x2c02680030fa2 0x26cc51740198026) (w 0x14dc2d68334805f 0x1f6c1bc86970fa6 0x87c155839f005e 0xc316868f01f2)) (q (w 0x4c0898479020a 0x16ec00580010892 0x1f3a005c7d10032 0x66000800b04b2) (w 0x4f2017c5570419 0x39c007802f051e 0x7c42b78d3b0646 0xde43e98b55126e)))) (q (q (q (w 0xbe000819d0006 0xbc3ed803b145d 0x6600580190faa 0x72c0fb80b90ef1) (w 0x162c18d8b6d0446 0xf0c1dd80e706c2 0x18b429b8b55002e 0x42dd819d0006)) (q (w 0x6401f8567145e 0x2e3eb80130016 0x1d743a6872f0085 0x282452088190b3a) (w 0x6cc0d580510c22 0x2cc08082c50586 0x17c2b68ac30242 0x84454f40178002))) (q (q (w 0x6cc5248a2b035e 0x1f4c00cc05f0ada 0xc00b816d005f 0x1c641b340338846) (w 0x358c00e8939195a 0x29245158019013e 0x184402f856d0366 0x9643f640198002)) (q (w 0x5c01987d10032 0x15400084230006 0x3e44538b4a803b 0x42678c5b004e) (w 0x26343e840278f9e 0x76013801c8067 0x1f5200bc019002d 0x9dc0274019803a)))))) (q (q (q (q (q (w 0xc7c3e985691492 0x642b4805f0c22 0x125c2a7401d8006 0x29242c781890c76) (w 0xf2013c5690366 0xc00c8027003a 0xc01387ed0002 0x76009800b0032)) (q (w 0x28c0db8d511619 0x9e00088c70162 0x143401b8e230de1 0x12c1f78c3d004e) (w 0x184418f80a91412 0x105c019856900be 0x1f3c2a280030032 0x154009800b003a))) (q (q (w 0x33bc49c86d48033 0x108c41e83450146 0x7600080030c22 0x24ec1d389391ac5) (w 0x15b430889090326 0x5400e87d2804f 0x19a42b6805f1412 0x56001810506b2)) (q (w 0x7668383ef1b5d 0x740b986fb0d8d 0x17c4b08121063e 0xd6400a85690142) (w 0x64082800b0c22 0x6200ac0030026 0x2a1200ec015009a 0x984473849b0ae2)))) (q (q (q (w 0x3741b0801b088e 0xfbc5268479187a 0x44c211850905a2 0x17c2b481050892) (w 0x3224064837306f2 0x6400e87d10002 0x4e00180130016 0x4c3ed80250ef1)) (q (w 0x742b48961002a 0x1e12005c7d70016 0x312009c7cf03c6 0x2c00987870002) (w 0x2e00587ba8027 0x560008b65145d 0x9a009c0130016 0x450480b109aa))) (q (q (w 0x7e41108dec8033 0x40e382df03ea 0x96401887d08037 0x2c00087cf082e) (w 0x2d3c50c40138026 0x1f3c3e987d5082e 0x2d94001801300aa 0x34ea001c0010016)) (q (w 0xa009c8c71296 0xe3eb800b002a 0xa005c7cf00e2 0xe12001c00b052a) (w 0x293c005c00117d6 0x562bc8ba90be6 0x123c00ec3b11211 0x103c42d40258002))))) (q (q (q (q (w 0x24ec5708ca506c6 0x2302018c4d5049a 0x5ec41f81fb04e6 0xce0008a4f01d6) (w 0x16941578af70419 0x203451d8b9b0a4e 0xde00085790006 0x7ec5db802b073d)) (q (w 0x14dc21e8a4f01d6 0x17d408d402b8002 0x219401dc64b1176 0x369a01ec001149e) (w 0xe43c3401d803a 0x24240c980308073 0x7842b6857519ea 0x1f6430885090f9a))) (q (q (w 0x1de2018c0010006 0x794023805d0066 0xdc0c487d30366 0x3ac4ba84b90572) (w 0x293c44b864f011e 0xce00085790936 0xd840ba8d0100dd 0x150445d84cd0682)) (q (w 0x17ec04781b3058e 0x2d5415c87d304fe 0x40758a4f0af2 0x330c02b8590807f) (w 0x40d981b503ca 0x203443f8c9c8087 0x10c3e980371476 0x293c075803f0312)))) (q (q (q (w 0x1eec01980030f9a 0x15b40198cf50002 0x16ec01c87bb0062 0x2eea018c78700aa) (w 0x18443e982ed0146 0x14243ec81e10b4e 0x1f542b383ef0452 0x8a424980010006)) (q (w 0x2fba019c001033a 0xa435b80b3050e 0x1354225889b180a 0x30f467a8b0b161a) (w 0x7845318c8f1212 0xb41f785090fb2 0x1f4a014c0550f9a 0x15bc2e2802b0b1e))) (q (q (w 0x1f5424d8a4f10ca 0x1424001800d0d1a 0xd8c0f4402b8002 0x15bc37d871b0b8a) (w 0x5bc01e86c70d8a 0x1f543e680550f9e 0x1354001800d0d1a 0xac67a85191216)) (q (w 0xfbc4b087790052 0x14243ea80330ad2 0xc400180550f76 0xa63eb87870f9e) (w 0x425e85fb0b69 0xa400180768057 0x52014c7d70f76 0xada00ac001033a))))))) (q (q (q (q (q (q (w 0x2edc2c1839f0a02 0xc47b8a4f10ca 0xc3e6402d8002 0x5600a87d88063) (w 0x72019c031094a 0xcc00a80010c22 0x560008031033a 0x76001850903c1)) (q (w 0x2ab41e58d3d0239 0x96c51b815e8067 0x1dc432f858d0682 0x29c44cc80330a1a) (w 0x303c02c80930ef2 0xe940d080c9001e 0xbe415982b503de 0x23c30786230f9e))) (q (q (w 0x742bc8a4f0c9e 0x44c24d849d0946 0x540148031010e 0x643ec401d8002) (w 0xa400a801d0b76 0x32435882b48067 0x146426884db0746 0xba01bc0010a2a)) (q (w 0x293c01b816d016a 0x16ec08987cf05f2 0x540148031010e 0x1f6c0008033003a) (w 0x563dd8003001a 0x262434c8dbb0b8d 0x1ca43e985bd0b82 0x29545dd8a41036e)))) (q (q (q (w 0x15c410c8c2f14ca 0x231c48486110ae6 0x1f6c0e987d90faa 0x4001800d0a12) (w 0x760148031002a 0xc178868d0059 0x22ec23d8a8c805b 0x44c28482f1005a)) (q (w 0xa400a8003001a 0xe1200ac7bb003a 0x76191800111fe 0x81a00ac0150fad) (w 0x12d43e7803116ae 0xa60008015135e 0x1f3c01483790f85 0x400a8009096a))) (q (q (w 0x15f44b640298f0e 0xa2c21b83bf0342 0xa601487d4805f 0xce00083310bc1) (w 0x3c07a80210cc5 0xcc483804103fa 0xce000819d074a 0x1f6201bc3990575)) (q (w 0xe600a800102e2 0x494003803308e9 0xfe0c48a48807b 0xf2020c27b0ef1) (w 0xc28480150226 0x184400e403d8002 0x7843088639007e 0xc3e6862d0a12))))) (q (q (q (q (w 0x1abc0178778807f 0xbe00087db02da 0xa2c09180c90055 0xfc3ed8679005e) (w 0xf402f83790f9e 0xa401c80090fa6 0xa63ea87bb002a 0xda015c4690259)) (q (w 0x67409280010006 0x2e40fe402f8002 0xcfc23a826f074a 0x674092802f0c16) (w 0x12d201bc0010006 0x78448f40398002 0x1424001803905e2 0xaa01cc029002a))) (q (q (w 0x40b589af01d6 0x544758039013a 0x293c345402b8f0e 0x42dd85090ca6) (w 0x1de2017c011005e 0x142448f816d006e 0xbc43a84a50226 0xa400880310c02)) (q (w 0xe92008c02b002a 0x2b6444d402f8002 0xde24e84a3180a 0x1af419781351b99) (w 0x2a6c34c87050dde 0x135466180d3019a 0xdf413380370a26 0xfbc1ca825f06ea)))) (q (q (q (w 0xde01880010b1e 0x227c2e284d51af5 0x163c1f78d531432 0xdc308865d0c22) (w 0x16ec0048d110b1e 0x74a01bc0090fa6 0x382201cc49b00c6 0xdf44c08a9b01a6)) (q (w 0x402f81b306ea 0x1f6c1bc87cf0072 0x2468880310a12 0x443e980370b76) (w 0xac01480150012 0x415a40118f76 0xa600082b8802b 0xa32015c0010651))) (q (q (w 0x414740378002 0xf600081a08073 0x293a01fc0010349 0x415840438002) (w 0x126000833e808b 0x102a025c00107a9 0x421c404d8002 0x1460008442809f)) (q (w 0x30ba029c0010215 0x407140578002 0x186000833880bb 0xcea031c00116c9) (w 0x405140658002 0x1a600083d680cf 0xb82035c0010a4d 0x4171406d8002)))))) (q (q (q (q (q (w 0x1c600089ae80df 0xf0a039c00101e9 0x40ce40758002 0x1ee00082de80ef) (w 0xb6203ec0010911 0x419540818002 0x21e0008146810b 0x402045c0010b69)) (q (w 0x40f9408d8002 0x4403c87ce8003 0x23e00887d080f3 0x23a038c0710c19) (w 0x76403c409199fe 0x1f5a03cc031011e 0x1e1c047807900e2 0xf2421740718faa))) (q (q (w 0xd0c02b801280f3 0xa1c0468de48027 0x24e16382cd0bde 0x371a04ac37510e5) (w 0x1c9a00ec4a1003a 0x10400040979412 0xb1404b804700b6 0x184400e81a90376)) (q (w 0x603b80250952 0x14f45c7857b073d 0x4ec1078533041a 0x58c64f80950be2) (w 0xd0427880770582 0x317c04b404182f2 0x16641be82891c4e 0x365c0208ce30596)))) (q (q (q (w 0x184400e881b0002 0xc403b80250952 0x13c42a281a70fb2 0x442ad83450686) (w 0x12a4308801d0892 0x1f640188077004a 0x6038808f034e 0x1240118d830309)) (q (w 0x7b449280750af6 0x1ac5aa83810396 0x5e43e989f30a6e 0x403b80030066) (w 0xc403b80250936 0x15404781a70fb2 0x23c5d387d70892 0x7602787d88003))) (q (q (w 0x151400b4023811e 0x8440098092802f 0x29245048a2b035e 0x5c0d9856300be) (w 0x8c03880010892 0x313c45788668003 0x834002839f0742 0x28ec2c685a51402)) (q (w 0x14dc03584cf1412 0xc422480110fa6 0x112402a80230002 0x60478ba70fae) (w 0x243a94005813a 0xc00280138fa6 0x1d2000c08f0002 0x1940148d830bf6))))) (q (q (q (q (w 0x1602180770006 0x1f52003c465000d 0x12a401340018002 0x43dd40178726) (w 0x17ac03c88668003 0x109c2a78b73079a 0xb5404685690b1e 0x2443c340238366)) (q (w 0x14320894e804b 0x13c403b800302f2 0x12aa002c08f0fb2 0x15c03387370aa6) (w 0x4431d85730d3a 0x18446c68a0119ba 0x45dd83450b1e 0x2a6c04a88de804f))) (q (q (w 0x18ec2b986ef06fa 0xd142c78a0119ba 0x305c00280271776 0x1f4c01280010b76) (w 0x23c00387d6800b 0xe40144005800a 0xe40294027841a 0x5fc49080a5041a)) (q (w 0x159c5b687d90ef2 0x360c1b0894f004a 0x14f41dd83710042 0x4047800300ee) (w 0x86002853700ea 0x155402581c5004d 0x8440589210aa2 0xc03b894f000e)))) (q (q (q (w 0x860028537011e 0x159c6798c05058d 0x24243e684a90942 0x1f5c00086110006) (w 0x1742aa827f0352 0x84316858b041e 0x14f403a856f0776 0x1c0028537129e)) (q (w 0x42dd800300ee 0x8c3e94005811e 0xc2b480250f9a 0x1422480010022) (w 0x860478197000f 0xc6405581450029 0x117404485fd02c2 0x13c447b80850802))) (q (q (w 0x8e1f18d60802b 0x9e365817302b1 0xce13382610ddd 0x5cc2f882c30241) (w 0x283c39486c90c2e 0x2ad40c683e90d32 0x24ac0d881ab0dde 0x17c019802316f6)) (q (w 0x1cc2011c569004e 0xbe400a403381fa 0x29c43ec80430ef2 0x9408985b70012) (w 0x1400086530042 0x8400487d7011e 0x9c3998022802b 0x35b42e085d08043))))))))) (q (q (q (q (q (w 0x290440c855b0b1a 0x8e2b48611063e 0x1a1c3bc89911405 0x18043c3846702fa) (w 0x962dd86530c5a 0x8602f80330041 0x82013c7050055 0x9402f80230686)) (q (w 0x151429b803112c2 0x11240088569000e 0x400a808f000a 0x604780830fae) (w 0x404780030ea5 0x1e1bc8012800b 0x600082970009 0x1f5c000800300fd))) (q (q (w 0x4e2b58960800b 0x23a000c0010fb5 0x600080050922 0x1400480110f51) (w 0x1c3e740058002 0x1eec0018001000a 0x1dc00d80688003 0x403e807b0102)) (q (w 0x1e0bf8098800b 0x3c0e68ae70419 0x1a004c037005e 0x1e002800100c6) (w 0x3e01f80730051 0x114000804d06a1 0x3a008c00100de 0x1e7a007c001006e)))) (q (q (q (w 0x11243e987d70ac6 0x1400080630006 0x1b40268136802b 0x6e000878700a2) (w 0x2602183510011 0x1643bc8279010d 0x3c00480610192 0x1400080370086)) (q (w 0x78400c40098036 0xc3ea80090fb2 0x1f4400287cf0036 0x7c01d802c8013) (w 0x400d81130086 0x2c2c013400f8d1a 0x231c0c98d8d05fe 0x7843088bbb1432))) (q (q (w 0x163c0ab800f0fb2 0xc3e880090b76 0x1f4c2b187cf0ca6 0x26002800100c6) (w 0x27ea007c01d0fa9 0x22c50480c9002e 0xd41a083511032 0x1400d803702f2)) (q (w 0x1f3c004800f0a12 0x3e018800100c6 0xf42c2860f0015 0xd5c1a8865d11f6) (w 0x1de40bf80350682 0x1f4c2c780050026 0x1a82005c00100c6 0xd0416e81a9000e))))) (q (q (w 0x16ec00587d91776 0x158c00484f1001e 0x18c01b87d30f9e 0x1401881130002) (w 0x1f5c00687db0036 0x880150006 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h35 h44 h58 h59 h64 h75 h78 h79 h96 h100 h114 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u99 := (R u35 Z1765 35)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u36 := (R (R (R Z4067 u32 32) u96 96) u100 100)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4152,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),Z2052,Z3052⟩,⟨(R u78 Z291 78),(R u57 Z1239 57),(R u37 Z2281 37),Z3302⟩,⟨Z520,(R u21 Z1452 21),(R u79 Z2426 79),Z3601⟩,⟨(R u78 Z814 78),(R u35 Z1785 35),Z2794,Z3917⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1104 85),(R Z2112 u97 97),(R u121 Z3137 121)⟩,⟨(R Z375 u136 136),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2335,Z3327⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1496,Z2477,Z3649⟩,⟨(R u114 Z927 114),Z1905,Z2837,Z4027⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1143 21),(R Z2166 u122 122),Z3188⟩,⟨(R u65 Z441 65),Z1353,(R u78 Z2368 78),Z3447⟩,⟨(R u78 Z654 78),Z1553,(R (R u114 Z2592 114) u122 122),Z3752⟩,⟨Z967,(R u101 Z1941 101),Z2863,Z4056⟩⟩,⟨⟨Z162,Z1189,Z2252,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z488,Z1423,(R Z2404 u15 15),Z3503⟩,⟨(R u79 (R Z772 u75 75) 79),Z1712,(R u36 Z2655 36),Z3822⟩,⟨Z995,(R u36 Z2016 36),(R Z2910 u116 116),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4164,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),Z2064,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u79 Z331 79),(R u57 Z1251 57),(R u37 Z2290 37),(R Z3313 u96 96)⟩,⟨Z532,(R u21 Z1461 21),Z2435,Z3608⟩,⟨Z883,(R u36 (R u35 Z1822 35) 36),Z2799,Z3929⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1109 85),Z2126,(R u121 Z3150 121)⟩,⟨Z402,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2346,Z3385⟩,⟨(R Z612 u75 75),(R (R Z1521 u14 14) u32 32),Z2483,Z3665⟩,⟨Z936,(R u37 Z1910 37),Z2841,Z4033⟩⟩,⟨⟨Z147,(R u85 Z1157 85),Z2170,(R Z3205 u122 122)⟩,⟨Z459,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u78 Z2373 78),Z3471⟩,⟨(R u78 Z705 78),(R (R Z1576 u15 15) u32 32),Z2607,Z3757⟩,⟨Z971,(R u37 Z1960 37),(R Z2882 u184 184),Z4063⟩⟩,⟨⟨Z178,Z1201,Z2259,(R Z3258 u123 123)⟩,⟨(R u78 Z496 78),Z1430,Z2411,Z3519⟩,⟨(R u79 (R Z776 u75 75) 79),(R u114 Z1755 114),Z2665,Z3854⟩,⟨(R (R Z1015 u28 28) u148 148),(R u36 Z2023 36),(R u57 Z2925 57),Z4123⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1077 21),(R u57 Z2076 57),(R u57 Z3106 57)⟩,⟨(R u79 Z335 79),(R u121 Z1271 121),(R u101 Z2311 101),Z3317⟩,⟨(R Z538 u15 15),(R u85 Z1478 85),Z2450,Z3612⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1873 37),Z2812,Z3936⟩⟩,⟨⟨Z88,Z1128,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3168⟩,⟨Z406,Z1328,Z2356,Z3420⟩,⟨(R Z616 u75 75),(R u78 Z1532 78),Z2487,Z3689⟩,⟨Z944,(R u101 Z1932 101),Z2851,Z4041⟩⟩,⟨⟨(R u36 Z154 36),(R u85 Z1167 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3210 u122 122)⟩,⟨Z473,Z1372,Z2382,Z3489⟩,⟨(R u78 Z720 78),(R u79 Z1591 79),(R (R (R Z2641 u99 99) u116 116) u123 123),Z3773⟩,⟨Z981,(R u37 Z1972 37),Z2888,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨(R Z192 u100 100),Z1215,Z2268,(R Z3263 u123 123)⟩,⟨Z500,Z1440,(R u79 Z2415 79),Z3525⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R (R Z1760 u97 97) u100 100),Z2767,Z3872⟩,⟨Z1029,(R u36 Z2029 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1083 21),(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨(R Z349 u69 69),(R Z1282 u81 81),Z2325,Z3321⟩,⟨Z570,(R u85 Z1487 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3639⟩,⟨(R u114 Z922 114),(R u101 Z1889 101),Z2823,Z4018⟩⟩,⟨⟨(R u35 (R u1 Z101 1) 35),(R u21 Z1133 21),Z2152,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z420 1),(R Z1339 u122 122),(R u78 Z2362 78),Z3427⟩,⟨(R u79 (R u78 Z645 78) 79),Z1544,(R u114 Z2586 114),Z3745⟩,⟨Z954,(R u101 Z1936 101),(R Z2858 u117 117),Z4049⟩⟩,⟨⟨Z158,(R u85 Z1171 85),(R (R (R Z2220 u75 75) u99 99) u123 123),Z3231⟩,⟨(R Z480 u14 14),(R (R Z1391 u75 75) u123 123),Z2388,Z3496⟩,⟨(R u79 Z753 79),Z1597,(R (R Z2646 u99 99) u123 123),Z3817⟩,⟨(R Z988 u81 81),(R u101 Z1998 101),(R Z2906 u116 116),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z285,Z1224,(R Z2274 u100 100),Z3295⟩,⟨(R u78 Z504 78),(R Z1445 u96 96),Z2420,Z3551⟩,⟨(R u79 (R u78 Z807 78) 79),(R u36 (R u35 Z1773 35) 36),(R u114 Z2790 114),(R (R Z3903 u32 32) u96 96)⟩,⟨(R Z1039 u116 116),Z2045,(R u121 Z2942 121),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4153,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1050 21),Z2053,Z3097⟩,⟨(R u78 Z293 78),(R u57 Z1242 57),(R u37 Z2284 37),Z3304⟩,⟨Z521,(R u21 Z1455 21),(R u79 Z2427 79),Z3602⟩,⟨(R u78 Z816 78),(R u35 (R Z1791 u33 33) 35),(R u114 Z2796 114),Z3923⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1106 85),Z2117,(R u121 Z3138 121)⟩,⟨(R Z377 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2340,Z3328⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1500,Z2478,Z3651⟩,⟨(R u114 Z928 114),(R u37 Z1906 37),Z2838,Z4030⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1144 21),(R Z2167 u122 122),Z3192⟩,⟨(R u65 Z449 65),Z1355,Z2369,Z3449⟩,⟨(R u79 Z660 79),Z1566,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3754⟩,⟨Z968,Z1957,Z2869,Z4058⟩⟩,⟨⟨Z172,Z1192,Z2253,Z3239⟩,⟨(R u78 Z491 78),Z1424,(R Z2406 u15 15),Z3505⟩,⟨(R u79 (R Z773 u75 75) 79),(R u36 Z1723 36),Z2656,Z3823⟩,⟨(R (R Z1011 u28 28) u148 148),(R u36 Z2017 36),(R Z2911 u116 116),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4165,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u57 Z2067 57),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨Z332,(R Z1256 u17 17),(R Z2299 u173 173),(R Z3314 u96 96)⟩,⟨(R Z533 u15 15),(R u21 Z1462 21),Z2437,Z3609⟩,⟨Z894,(R u36 (R u35 Z1825 35) 36),(R Z2803 u117 117),Z3930⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1110 85),Z2135,(R Z3155 u117 117)⟩,⟨Z403,Z1316,(R Z2351 u14 14),Z3412⟩,⟨(R Z613 u75 75),(R (R Z1523 u14 14) u32 32),Z2484,Z3666⟩,⟨Z941,(R u37 Z1911 37),Z2842,Z4034⟩⟩,⟨⟨Z149,(R u85 Z1158 85),Z2183,(R Z3206 u122 122)⟩,⟨Z462,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u78 Z2374 78),Z3473⟩,⟨(R u78 Z709 78),(R (R Z1577 u15 15) u32 32),(R u35 Z2610 35),Z3765⟩,⟨Z972,(R u37 Z1961 37),(R (R Z2884 u64 64) u184 184),Z4064⟩⟩,⟨⟨Z179,(R Z1203 u32 32),Z2261,(R Z3259 u123 123)⟩,⟨(R u78 Z497 78),Z1434,(R u79 Z2412 79),Z3521⟩,⟨Z777,Z1756,(R u36 Z2666 36),Z3866⟩,⟨Z1020,(R u36 Z2024 36),(R u57 Z2926 57),Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1078 21),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨(R u79 Z343 79),(R u121 Z1274 121),(R u101 Z2313 101),Z3318⟩,⟨Z565,(R u85 Z1481 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3613⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1875 37),Z2813,Z3938⟩⟩,⟨⟨(R u1 Z90 1),Z1129,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3178⟩,⟨(R u1 Z408 1),(R Z1336 u122 122),Z2358,Z3422⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1533,Z2488,Z3697⟩,⟨Z945,(R u101 Z1933 101),Z2852,Z4043⟩⟩,⟨⟨Z155,(R u85 Z1168 85),Z2197,Z3211⟩,⟨Z474,Z1378,Z2383,Z3491⟩,⟨(R u78 Z721 78),Z1592,(R (R Z2642 u116 116) u123 123),Z3774⟩,⟨Z982,(R u101 Z1986 101),Z2889,(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨(R Z193 u100 100),Z1218,(R Z2270 u100 100),Z3291⟩,⟨Z501,(R Z1441 u96 96),Z2416,Z3545⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 (R u35 Z1770 35) 36),Z2768,Z3895⟩,⟨Z1036,(R u36 Z2030 36),(R u121 Z2939 121),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1085 21),(R u121 Z2100 121),(R u57 Z3124 57)⟩,⟨Z353,Z1288,Z2329,Z3322⟩,⟨Z576,(R u85 Z1488 85),Z2467,Z3642⟩,⟨Z923,(R u101 Z1891 101),Z2824,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1140 21),Z2154,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u1 Z421 1),(R Z1340 u122 122),(R u78 Z2365 78),Z3430⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1545 78),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3746⟩,⟨Z956,(R u101 Z1937 101),Z2859,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u36 Z159 36),Z1180,(R (R (R Z2221 u75 75) u99 99) u123 123),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z481 u14 14),(R (R Z1392 u75 75) u123 123),Z2390,Z3498⟩,⟨(R u79 Z759 79),(R u79 Z1598 79),Z2652,Z3818⟩,⟨Z989,(R u101 Z2000 101),(R Z2907 u116 116),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨(R u78 Z287 78),Z1227,(R Z2275 u100 100),Z3296⟩,⟨Z505,(R Z1446 u96 96),(R u79 Z2421 79),Z3559⟩,⟨(R u79 Z808 79),(R u36 (R u35 Z1774 35) 36),(R u114 Z2791 114),Z3908⟩,⟨(R Z1040 u116 116),Z2046,(R u121 Z2943 121),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4162,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2057,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨(R Z296 u69 69),(R u57 Z1245 57),(R u37 Z2285 37),Z3307⟩,⟨Z522,(R u21 Z1456 21),(R u79 Z2428 79),Z3603⟩,⟨(R u78 Z818 78),(R u36 (R u35 Z1819 35) 36),(R u114 Z2797 114),Z3924⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1107 85),Z2122,(R u121 Z3143 121)⟩,⟨Z400,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2341,Z3351⟩,⟨Z605,Z1507,Z2480,Z3661⟩,⟨(R u114 Z929 114),(R u37 Z1907 37),Z2839,Z4031⟩⟩,⟨⟨(R (R Z139 u75 75) u99 99),(R Z1154 u151 151),(R Z2168 u122 122),Z3194⟩,⟨(R u65 Z450 65),Z1358,(R u78 Z2370 78),Z3469⟩,⟨(R u78 Z702 78),Z1571,Z2594,Z3755⟩,⟨Z969,Z1958,(R (R Z2880 u64 64) u184 184),Z4061⟩⟩,⟨⟨Z173,Z1194,Z2255,Z3245⟩,⟨(R u78 Z492 78),Z1428,(R Z2408 u15 15),Z3506⟩,⟨(R u79 Z774 79),(R u36 Z1727 36),(R u36 Z2657 36),Z3824⟩,⟨(R (R Z1013 u28 28) u148 148),Z2019,(R u57 Z2923 57),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2070 57),(R (R Z3104 u116 116) u122 122)⟩,⟨Z333,(R u121 Z1265 121),(R u101 Z2304 101),(R Z3315 u96 96)⟩,⟨(R Z534 u15 15),(R Z1470 u157 157),Z2439,Z3610⟩,⟨Z895,(R u36 Z1831 36),Z2806,Z3931⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1111 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3158⟩,⟨Z404,Z1317,(R Z2353 u14 14),Z3415⟩,⟨(R Z614 u75 75),(R (R Z1524 u14 14) u32 32),Z2485,Z3668⟩,⟨Z942,(R u37 Z1913 37),Z2849,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1159 85),(R u35 Z2185 35),(R Z3207 u122 122)⟩,⟨Z463,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u78 Z2375 78),Z3475⟩,⟨(R u78 Z718 78),(R (R Z1578 u15 15) u32 32),(R u35 Z2613 35),Z3767⟩,⟨Z979,(R u37 (R u35 Z1969 35) 37),(R (R Z2885 u64 64) u184 184),(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨Z181,(R Z1206 u32 32),Z2262,(R Z3260 u123 123)⟩,⟨(R u78 Z498 78),Z1435,Z2413,Z3522⟩,⟨Z795,(R u114 Z1757 114),(R u36 Z2667 36),Z3868⟩,⟨Z1023,Z2025,(R u57 Z2927 57),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1080 21),(R Z2086 u33 33),(R u57 Z3112 57)⟩,⟨(R u79 Z344 79),(R u121 Z1277 121),(R u101 Z2316 101),Z3319⟩,⟨Z566,(R u85 Z1482 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3632⟩,⟨Z920,(R u37 Z1879 37),Z2814,Z3939⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1130 21),Z2145,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z414 1),(R Z1337 u122 122),(R u78 Z2359 78),Z3424⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1536 78),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3703⟩,⟨Z946,(R u101 Z1934 101),(R Z2855 u117 117),Z4046⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1169 85),(R (R Z2217 u99 99) u123 123),Z3225⟩,⟨Z475,(R Z1389 u123 123),Z2385,Z3493⟩,⟨(R u78 Z722 78),(R u79 Z1595 79),(R (R (R Z2644 u99 99) u116 116) u123 123),Z3810⟩,⟨(R Z983 u81 81),(R u101 Z1987 101),Z2893,(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1220,(R Z2271 u100 100),Z3292⟩,⟨(R u78 Z502 78),(R Z1442 u96 96),(R u79 Z2417 79),Z3546⟩,⟨(R u79 (R u78 Z804 78) 79),(R u36 (R u35 Z1771 35) 36),(R (R Z2776 u50 50) u53 53),Z3900⟩,⟨(R Z1037 u116 116),Z2031,(R u121 Z2940 121),Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1102 u150 150),(R u121 Z2102 121),(R Z3129 u53 53)⟩,⟨Z370,Z1296,Z2330,Z3323⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1490 85),Z2473,Z3644⟩,⟨(R u114 Z924 114),(R u101 Z1895 101),(R Z2829 u53 53),Z4023⟩⟩,⟨⟨(R u35 (R u1 Z103 1) 35),(R u21 Z1141 21),Z2158,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z429 u137 137),Z1341,Z2366,Z3445⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1546 78),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3747⟩,⟨(R Z959 u17 17),(R u101 Z1938 101),Z2860,Z4054⟩⟩,⟨⟨(R u36 Z160 36),Z1182,(R (R (R Z2222 u75 75) u99 99) u123 123),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z484 u14 14),(R (R Z1393 u75 75) u123 123),Z2394,Z3500⟩,⟨(R u79 Z764 79),(R u79 Z1599 79),(R u36 Z2653 36),Z3820⟩,⟨Z990,(R Z2009 u99 99),(R Z2908 u116 116),Z4114⟩⟩,⟨⟨(R u78 Z288 78),(R Z1230 u96 96),Z2276,Z3298⟩,⟨Z515,Z1447,(R u79 Z2424 79),Z3560⟩,⟨(R u79 Z810 79),(R u36 (R u35 Z1775 35) 36),(R u114 Z2792 114),Z3911⟩,⟨(R Z1041 u116 116),Z2047,(R u121 Z2944 121),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4163,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1060 85),(R Z2058 u100 100),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1248 57),(R u37 Z2287 37),(R Z3312 u96 96)⟩,⟨Z528,(R u21 Z1458 21),Z2429,Z3604⟩,⟨Z821,(R u36 (R u35 Z1821 35) 36),(R u114 Z2798 114),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1108 85),Z2124,(R u121 Z3144 121)⟩,⟨Z401,(R (R Z1313 u58 58) u154 154),Z2343,Z3380⟩,⟨Z610,Z1518,Z2482,Z3663⟩,⟨(R Z930 u81 81),(R u37 Z1908 37),Z2840,Z4032⟩⟩,⟨⟨Z141,(R u85 Z1156 85),(R Z2169 u122 122),Z3200⟩,⟨(R Z455 u75 75),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u78 Z2371 78),Z3470⟩,⟨(R u78 Z703 78),(R (R Z1574 u15 15) u32 32),(R u35 Z2606 35),Z3756⟩,⟨Z970,(R u37 (R u35 Z1959 35) 37),(R (R Z2881 u64 64) u184 184),Z4062⟩⟩,⟨⟨Z175,Z1195,Z2256,Z3246⟩,⟨Z495,Z1429,Z2409,Z3517⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R Z1737 u33 33) u50 50),(R u36 Z2664 36),Z3825⟩,⟨(R (R Z1014 u28 28) u148 148),(R u36 Z2022 36),(R u57 Z2924 57),Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4167,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1076,(R u57 Z2074 57),Z3105⟩,⟨(R u79 Z334 79),(R u121 Z1268 121),(R u101 Z2307 101),(R Z3316 u96 96)⟩,⟨(R Z537 u15 15),(R u85 Z1475 85),Z2444,Z3611⟩,⟨Z897,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2811,Z3933⟩⟩,⟨⟨Z87,(R u85 Z1112 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3167⟩,⟨Z405,Z1325,(R Z2354 u14 14),Z3417⟩,⟨(R Z615 u75 75),(R (R Z1526 u14 14) u32 32),Z2486,Z3670⟩,⟨Z943,(R u37 Z1914 37),Z2850,Z4039⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1166 85),(R u35 Z2188 35),(R Z3209 u122 122)⟩,⟨Z469,Z1369,Z2376,Z3488⟩,⟨(R u78 Z719 78),(R Z1579 u15 15),(R (R Z2616 u59 59) u179 179),Z3769⟩,⟨Z980,(R u37 (R u35 Z1970 35) 37),Z2887,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z184,Z1214,Z2265,(R Z3262 u123 123)⟩,⟨Z499,Z1436,Z2414,Z3524⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u114 Z1758 114),Z2753,Z3871⟩,⟨Z1026,(R u36 Z2028 36),(R u57 Z2928 57),Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1081 21),(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨(R u79 Z346 79),(R u121 Z1280 121),(R u101 Z2320 101),Z3320⟩,⟨Z567,(R u85 Z1484 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3635⟩,⟨Z921,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2815,Z4017⟩⟩,⟨⟨(R u35 (R u1 Z92 1) 35),(R u21 Z1131 21),Z2147,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z415 1),(R Z1338 u122 122),Z2361,Z3425⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1543 78),(R u121 (R u114 Z2516 114) 121),Z3742⟩,⟨Z953,(R u101 Z1935 101),(R Z2856 u117 117),Z4048⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1170 85),(R (R Z2219 u75 75) u123 123),Z3227⟩,⟨Z479,(R (R Z1390 u75 75) u123 123),Z2387,Z3495⟩,⟨(R u78 Z723 78),(R u79 Z1596 79),(R (R (R Z2645 u99 99) u116 116) u123 123),Z3816⟩,⟨(R Z985 u81 81),(R u101 Z1988 101),Z2900,(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨(R u78 Z284 78),Z1221,(R Z2273 u100 100),Z3293⟩,⟨(R u78 Z503 78),(R Z1443 u96 96),(R u79 Z2418 79),Z3547⟩,⟨(R u79 (R u78 Z805 78) 79),(R u36 (R u35 Z1772 35) 36),(R (R Z2778 u50 50) u53 53),Z3902⟩,⟨(R Z1038 u116 116),Z2035,(R u121 Z2941 121),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1103 85),(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨Z373,Z1305,Z2332,Z3325⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1493 85),Z2474,Z3645⟩,⟨(R u114 Z925 114),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2832 u53 53),Z4025⟩⟩,⟨⟨(R u35 (R u1 Z104 1) 35),(R u21 Z1142 21),(R Z2164 u122 122),Z3186⟩,⟨(R u65 Z437 65),Z1352,Z2367,Z3446⟩,⟨(R u78 Z650 78),(R Z1548 u96 96),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3749⟩,⟨(R Z962 u17 17),(R u101 Z1939 101),Z2862,Z4055⟩⟩,⟨⟨(R u36 Z161 36),Z1188,Z2250,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z486 78),Z1422,Z2399,Z3501⟩,⟨(R u79 (R Z771 u75 75) 79),(R Z1601 u96 96),Z2654,Z3821⟩,⟨Z992,Z2011,Z2909,Z4115⟩⟩,⟨⟨(R u78 Z290 78),Z1235,(R u37 Z2278 37),Z3301⟩,⟨Z516,(R u21 Z1449 21),Z2425,Z3598⟩,⟨(R u79 Z812 79),(R u35 Z1782 35),Z2793,Z3916⟩,⟨(R u21 Z1044 21),Z2051,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4150⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
