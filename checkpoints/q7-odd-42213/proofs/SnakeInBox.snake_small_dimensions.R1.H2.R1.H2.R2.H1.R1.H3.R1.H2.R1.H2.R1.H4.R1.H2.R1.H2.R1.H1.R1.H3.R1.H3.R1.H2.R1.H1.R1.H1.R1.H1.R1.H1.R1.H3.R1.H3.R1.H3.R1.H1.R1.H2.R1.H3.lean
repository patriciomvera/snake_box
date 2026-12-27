import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2297589 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 6241689621) (lf 141838207991812) (lf 141838207991812)) (node (lf 1677910023) (lf 892973) (lf 1677910023) (lf 1677910023)) (node (lf 163831125229612) (lf 3408183) (lf 163831125229612) (lf 163831125229612)) (lf 112163609419908)) (node (node (lf 11208302727) (lf 14832853147) (lf 11208302727) (lf 11208302727)) (node (lf 1261025489527668744) (lf 1007699) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1450033) (lf 3473749) (lf 1450033) (lf 1450033)) (lf 1646665)) (node (node (lf 110511187370117) (lf 53332690001999) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228128795) (lf 17249067233) (lf 4228128795) (lf 4228128795)) (node (lf 170428463366166) (lf 3514795) (lf 170428463366166) (lf 170428463366166)) (lf 14027432077)) (node (node (lf 10109185061857406386195) (lf 12986944728738600452128) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 15100813469) (lf 3424537) (lf 15100813469) (lf 15100813469)) (node (lf 8523341871) (lf 3383707) (lf 8523341871) (lf 8523341871)) (lf 6510223439))) (node (node (node (lf 9798992004) (lf 186923151294484) (lf 9798992004) (lf 9798992004)) (node (lf 5838675991) (lf 8523735119) (lf 5838675991) (lf 5838675991)) (node (lf 4094009381) (lf 3522871) (lf 4094009381) (lf 4094009381)) (lf 56630687899719)) (node (node (lf 7305658333200028598407) (lf 794717) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 720660063086346376) (lf 1007675) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11879702697) (lf 3408215) (lf 11879702697) (lf 11879702697)) (lf 1477224663142137864)) (node (node (lf 7379454313395251101828) (lf 6376054863) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228079639) (lf 3252619) (lf 4228079639) (lf 4228079639)) (node (lf 12685107355) (lf 3342703) (lf 12685107355) (lf 12685107355)) (lf 7449862223)) (node (node (lf 1677893651) (lf 1153045214564941984) (lf 1677893651) (lf 1677893651)) (node (lf 3020234789) (lf 3227941) (lf 3020234789) (lf 3020234789)) (node (lf 17248526521) (lf 1179664) (lf 17248526521) (lf 17248526521)) (lf 6510223377))) (node (node (node (lf 4630585349) (lf 14899929286) (lf 4630585349) (lf 4630585349)) (node (lf 5838659591) (lf 140203773452463) (lf 5838659591) (lf 5838659591)) (node (lf 11879702695) (lf 3162443) (lf 11879702695) (lf 11879702695)) (lf 127008023060679)) (node (node (lf 40133852274697) (lf 123709890863261) (lf 40133852274697) (lf 40133852274697)) (node (lf 120407060603027) (lf 2089087) (lf 120407060603027) (lf 120407060603027)) (node (lf 11879653521) (lf 3359067) (lf 11879653521) (lf 11879653521)) (lf 1044949476249747592)) (node (node (lf 112710479126669) (lf 140202833862875) (lf 112710479126669) (lf 112710479126669)) (node (lf 2214797329) (lf 3416479) (lf 2214797329) (lf 2214797329)) (node (lf 499741) (lf 3252619) (lf 499741) (lf 499741)) (lf 16040730831)) (node (node (lf 204821) (lf 1612349146651181094) (lf 204821) (lf 204821)) (node (lf 3154452519) (lf 3244331) (lf 3154452519) (lf 3154452519)) (node (lf 1153025970560958624) (lf 1638472) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 123709085556937))) (node (node (node (lf 13221601413) (lf 122060220711062) (lf 13221601413) (lf 13221601413)) (node (lf 1253401) (lf 202317522370640) (lf 1253401) (lf 1253401)) (node (lf 16040452263) (lf 3359055) (lf 16040452263) (lf 16040452263)) (lf 127007486173319)) (node (node (lf 110511187370119) (lf 123160135041180) (lf 110511187370119) (lf 110511187370119)) (node (lf 8117414157133615939732) (lf 1720444884026638398) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 20804255782) (lf 3408225) (lf 20804255782) (lf 20804255782)) (lf 1794255)) (node (node (lf 1187857) (lf 140202699612375) (lf 1187857) (lf 1187857)) (node (lf 10805813401) (lf 3383707) (lf 10805813401) (lf 10805813401)) (node (lf 516155) (lf 3441021) (lf 516155) (lf 516155)) (lf 16040714383)) (node (node (lf 86321931657349) (lf 130857387475110) (lf 86321931657349) (lf 86321931657349)) (node (lf 95668787273862) (lf 3424565) (lf 95668787273862) (lf 95668787273862)) (node (lf 4899512325) (lf 2080894) (lf 4899512325) (lf 4899512325)) (lf 712787)))) (node (node (node (node (lf 1106053) (lf 186923151409220) (lf 1106053) (lf 1106053)) (node (lf 204823) (lf 8523735143) (lf 204823) (lf 204823)) (node (lf 1433773) (lf 3424567) (lf 1433773) (lf 1433773)) (lf 1630279)) (node (node (lf 13355786375) (lf 122060556427418) (lf 13355786375) (lf 13355786375)) (node (lf 101715094462613) (lf 811091) (lf 101715094462613) (lf 101715094462613)) (node (lf 3288719401) (lf 3490133) (lf 3288719401) (lf 3288719401)) (lf 40136939708425)) (node (node (lf 110511187435657) (lf 6510338135) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228128791) (lf 3162371) (lf 4228128791) (lf 4228128791)) (node (lf 12416524441) (lf 3539297) (lf 12416524441) (lf 12416524441)) (lf 14832738501)) (node (node (lf 10134659219) (lf 1585320401323032608) (lf 10134659219) (lf 10134659219)) (node (lf 10805780625) (lf 3490073) (lf 10805780625) (lf 10805780625)) (node (lf 17114325179) (lf 3408255) (lf 17114325179) (lf 17114325179)) (lf 6510223437))) (node (node (node (lf 1089541) (lf 1540282755446358038) (lf 1089541) (lf 1089541)) (node (lf 188435) (lf 8523735087) (lf 188435) (lf 188435)) (node (lf 7315234853) (lf 3547567) (lf 7315234853) (lf 7315234853)) (lf 56629748359175)) (node (node (lf 1122313) (lf 761933) (lf 1122313) (lf 1122313)) (node (lf 828750302635278484) (lf 208915397443676) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11879702673) (lf 3473751) (lf 11879702673) (lf 11879702673)) (lf 1044949476249747652)) (node (node (lf 86321394720901) (lf 8523604055) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228046863) (lf 3293443) (lf 4228046863) (lf 4228046863)) (node (lf 1548349) (lf 3375473) (lf 1548349) (lf 1548349)) (lf 100949364644900102929432590)) (node (node (lf 172051) (lf 9445746397716005126304) (lf 172051) (lf 172051)) (node (lf 2751766533) (lf 3309861) (lf 2751766533) (lf 2751766533)) (node (lf 17248493745) (lf 1245208) (lf 17248493745) (lf 17248493745)) (lf 123709085573321))) (node (node (node (lf 9463472261) (lf 122060220711062) (lf 9463472261) (lf 9463472261)) (node (lf 118207768879251) (lf 139654017630414) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243183) (lf 3244363) (lf 12819243183) (lf 12819243183)) (lf 118210990497927)) (node (node (lf 40134926016521) (lf 123160135155916) (lf 40134926016521) (lf 40134926016521)) (node (lf 119859250946194) (lf 1720444884832075870) (lf 119859250946194) (lf 119859250946194)) (node (lf 20670021668) (lf 3391835) (lf 20670021668) (lf 20670021668)) (lf 181425459019852)) (node (node (lf 112710479093893) (lf 123710025162959) (lf 112710479093893) (lf 112710479093893)) (node (lf 6509830169) (lf 3449251) (lf 6509830169) (lf 6509830169)) (node (lf 12685107357) (lf 3449251) (lf 12685107357) (lf 12685107357)) (lf 14027448463)) (node (node (lf 237589) (lf 1612345298024710182) (lf 237589) (lf 237589)) (node (lf 2751782919) (lf 3309867) (lf 2751782919) (lf 2751782919)) (node (lf 1153024871049330848) (lf 1753174) (lf 1153024871049330848) (lf 1153024871049330848)) (lf 114912724066449))) (node (node (node (lf 7231862348606289805445) (lf 6376104027) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10330320810210796666888) (lf 202317522141232) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12819226767) (lf 3375445) (lf 12819226767) (lf 12819226767)) (lf 127008023044231)) (node (node (lf 84122371432581) (lf 1826911) (lf 84122371432581) (lf 84122371432581)) (node (lf 8117414157133615939724) (lf 140754603065566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 20804255766) (lf 3440993) (lf 20804255766) (lf 20804255766)) (lf 14631420108)) (node (node (lf 6493974569610265067656) (lf 140202699579599) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 123705863938201) (lf 3522835) (lf 123705863938201) (lf 123705863938201)) (node (lf 516143) (lf 3506557) (lf 516143) (lf 516143)) (lf 1712209)) (node (node (lf 85771907383428) (lf 15638257865) (lf 85771907383428) (lf 85771907383428)) (node (lf 1384489) (lf 3506485) (lf 1384489) (lf 1384489)) (lf 1459208065542299652) (lf 745555)))) (node (node (node (node (lf 1204357) (lf 186923151409172) (lf 1204357) (lf 1204357)) (node (lf 5838675991) (lf 7449927759) (lf 5838675991) (lf 5838675991)) (node (lf 1532077) (lf 3473719) (lf 1532077) (lf 1532077)) (lf 47834058006599)) (node (node (lf 10134610055) (lf 1810525) (lf 10134610055) (lf 10134610055)) (node (lf 101715094446217) (lf 1040507) (lf 101715094446217) (lf 101715094446217)) (node (lf 3288703017) (lf 3539285) (lf 3288703017) (lf 3288703017)) (lf 1477224663142154308)) (node (node (lf 110512261177481) (lf 6510338127) (lf 110512261177481) (lf 110512261177481)) (node (lf 6375612439) (lf 3187075) (lf 6375612439) (lf 6375612439)) (node (lf 12416516248) (lf 3457383) (lf 12416516248) (lf 12416516248)) (lf 13758931085)) (node (node (lf 10403111059) (lf 1153045214564942032) (lf 10403111059) (lf 10403111059)) (node (lf 15100813465) (lf 3522841) (lf 15100813465) (lf 15100813465)) (node (lf 17114325167) (lf 3441023) (lf 17114325167) (lf 17114325167)) (lf 6510223433))) (node (node (node (lf 1409359877) (lf 1540278906820018198) (lf 1409359877) (lf 1409359877)) (node (lf 188423) (lf 13503584176538181550126) (lf 188423) (lf 188423)) (node (lf 12685025453) (lf 3178821) (lf 12685025453) (lf 12685025453)) (lf 56630687883271)) (node (node (lf 40133852209159) (lf 761885) (lf 40133852209159) (lf 40133852209159)) (node (lf 828750302635278472) (lf 208915397312572) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11879686313) (lf 3490135) (lf 11879686313) (lf 11879686313)) (lf 936859236700815496)) (node (node (lf 95117487743109) (lf 8523604047) (lf 95117487743109) (lf 95117487743109)) (node (lf 6375858199) (lf 3326211) (lf 6375858199) (lf 6375858199)) (node (lf 499771) (lf 3457393) (lf 499771) (lf 499771)) (lf 14027448519)) (node (node (lf 1946361877) (lf 1153045214564843680) (lf 1946361877) (lf 1946361877)) (node (lf 1315075283132653572) (lf 3457321) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 855787295642878112) (lf 1277980) (lf 855787295642878112) (lf 855787295642878112)) (lf 114912858284177))) (node (node (node (lf 10000343173) (lf 14899929238) (lf 10000343173) (lf 10000343173)) (node (lf 118207768879239) (lf 131407076245678) (lf 118207768879239) (lf 118207768879239)) (node (lf 11879702671) (lf 3293515) (lf 11879702671) (lf 11879702671)) (lf 127007083520135)) (node (node (lf 40134926082057) (lf 123160135155868) (lf 40134926082057) (lf 40134926082057)) (node (lf 6936696433977169445004) (lf 1720444884832075838) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 20670021652) (lf 3318163) (lf 20670021652) (lf 20670021652)) (lf 1695949)) (node (node (lf 113261375783055) (lf 140202833862871) (lf 113261375783055) (lf 113261375783055)) (node (lf 6509830161) (lf 3514795) (lf 6509830161) (lf 6509830161)) (node (lf 12684992669) (lf 3391869) (lf 12684992669) (lf 12684992669)) (lf 14966972615)) (node (node (lf 172037) (lf 130857454854342) (lf 172037) (lf 172037)) (node (lf 6912548903) (lf 3326251) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 1835104) (lf 1613893) (lf 1613893)) (lf 123709085556881))) (node (node (node (lf 1105927) (lf 6376087635) (lf 1105927) (lf 1105927)) (node (lf 1261025489527685140) (lf 202317387923504) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16040583343) (lf 3391829) (lf 16040583343) (lf 16040583343)) (lf 963883583378350214)) (node (node (lf 110510650499205) (lf 53332690034775) (lf 110510650499205) (lf 110510650499205)) (node (lf 8117414157133615890572) (lf 140754602934462) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 20804059158) (lf 3473761) (lf 20804059158) (lf 20804059158)) (lf 6241755205)) (node (node (lf 7674566190327676371080) (lf 1585320401457348688) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 10805813393) (lf 3375385) (lf 10805813393) (lf 10805813393)) (node (lf 8523341871) (lf 3539325) (lf 8523341871) (lf 8523341871)) (lf 53331750412361)) (node (node (lf 1237015) (lf 15638257833) (lf 1237015) (lf 1237015)) (node (lf 22542605918217) (lf 3522869) (lf 22542605918217) (lf 22542605918217)) (lf 13758963909) (lf 679955)))) (node (node (node (node (lf 1204359) (lf 186922480205844) (lf 1204359) (lf 1204359)) (node (lf 1677910023) (lf 7449927727) (lf 1677910023) (lf 1677910023)) (node (lf 12483674284) (lf 3506487) (lf 12483674284) (lf 12483674284)) (lf 56630151028807)) (node (node (lf 13355901063) (lf 761947) (lf 13355901063) (lf 13355901063)) (node (lf 6789122479188201341064) (lf 1007707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3288670225) (lf 3359063) (lf 3288670225) (lf 3288670225)) (lf 1477224663142154248)) (node (node (lf 110512261243017) (lf 8523620447) (lf 110512261243017) (lf 110512261243017)) (node (lf 6375858209) (lf 3227907) (lf 6375858209) (lf 6375858209)) (node (lf 12819341499) (lf 3539303) (lf 12819341499) (lf 12819341499)) (lf 6375989319)) (node (node (lf 1220629) (lf 1013431976714698912) (lf 1220629) (lf 1220629)) (node (lf 1351717) (lf 3178789) (lf 1351717) (lf 1351717)) (node (lf 12819341497) (lf 3539327) (lf 12819341497) (lf 12819341497)) (lf 5436416017))) (node (node (node (lf 2483101701) (lf 1540282755446259734) (lf 2483101701) (lf 2483101701)) (node (lf 712727) (lf 140203773452495) (lf 712727) (lf 712727)) (node (lf 7449468967) (lf 3457353) (lf 7449468967) (lf 7449468967)) (lf 118211393167559)) (node (node (lf 40134925950983) (lf 123709890977949) (lf 40134925950983) (lf 40134925950983)) (node (lf 828750302635262088) (lf 208914457788476) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11879686289) (lf 3539287) (lf 11879686289) (lf 11879686289)) (lf 1044945627757707400)) (node (node (lf 95118293082253) (lf 123710025195735) (lf 95118293082253) (lf 95118293082253)) (node (lf 1318945) (lf 3350935) (lf 1318945) (lf 1318945)) (node (lf 499757) (lf 3482023) (lf 499757) (lf 499757)) (lf 14966989007)) (node (node (lf 1677893637) (lf 1153045214430625952) (lf 1677893637) (lf 1677893637)) (node (lf 1368103) (lf 3506473) (lf 1368103) (lf 1368103)) (node (lf 1153025970829459616) (lf 1376296) (lf 1153025970829459616) (lf 1153025970829459616)) (lf 123709085573265))) (node (node (node (lf 13221568645) (lf 14430027926) (lf 13221568645) (lf 13221568645)) (node (lf 117657878806662) (lf 139654017433774) (lf 117657878806662) (lf 117657878806662)) (node (lf 16040468655) (lf 3342667) (lf 16040468655) (lf 16040468655)) (lf 127008023109831)) (node (node (lf 92919001325703) (lf 121510666272924) (lf 92919001325703) (lf 92919001325703)) (node (lf 8117288054694580748428) (lf 1720444884831944766) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 20669825044) (lf 3375457) (lf 20669825044) (lf 20669825044)) (lf 1794253)) (node (node (lf 113261375774854) (lf 140202833862863) (lf 113261375774854) (lf 113261375774854)) (node (lf 88521223381137) (lf 3547567) (lf 88521223381137) (lf 88521223381137)) (node (lf 1564735) (lf 3416479) (lf 1564735) (lf 1564735)) (lf 13893165199)) (node (node (lf 86321931657363) (lf 127558852591782) (lf 86321931657363) (lf 86321931657363)) (node (lf 6912532487) (lf 3391797) (lf 6912532487) (lf 6912532487)) (node (lf 5167980613) (lf 1884262) (lf 5167980613) (lf 5167980613)) (lf 941365585509941392))) (node (node (node (lf 4764803079) (lf 104576584825608357357961242) (lf 4764803079) (lf 4764803079)) (node (lf 1261021641035644936) (lf 1007715) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16040452239) (lf 3424597) (lf 16040452239) (lf 16040452239)) (lf 1035941177416278150)) (node (node (lf 92919001325701) (lf 6510338139) (lf 92919001325701) (lf 92919001325701)) (node (lf 2214813719) (lf 1153061708313116862) (lf 2214813719) (lf 2214813719)) (node (lf 170428463366166) (lf 3490145) (lf 170428463366166) (lf 170428463366166)) (lf 14832771277)) (node (node (lf 7674638256168252833928) (lf 1585320401457348640) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 123705863938193) (lf 3408153) (lf 123705863938193) (lf 123705863938193)) (node (lf 1040447) (lf 3359103) (lf 1040447) (lf 1040447)) (lf 5436465225)) (node (node (lf 1677910035) (lf 893005) (lf 1677910035) (lf 1677910035)) (node (lf 1333091880732508168) (lf 3359031) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 13490495621) (lf 6107619411)))))
set_option maxRecDepth 65536 in
private def p2297589 : Prog := (q (q (q (q (q (q (q (q (w 0xb8617083530675 0x1c4114809d04be 0xdee15282b68677 0x7e4105437d82be) (w 0xaac150820286ff 0x58c0b281068703 0xe1615082b68707 0x4d21c3c2c104dd)) (q (w 0x96c108438980e2 0xe361b083268717 0xcb416a83070279 0x62407a820f071f) (w 0xe4e1b082fe8723 0x2741cac13b05ba 0xe661ab8354872f 0x4040ae80f10271))) (q (q (w 0xb2417382f101da 0x416182c7058a 0xb9e14182b48587 0x2dc05e81490165) (w 0xe6e1c682dc8293 0xc1c09d439d8416 0x4ea1cfc32d05aa 0x7e410243a1811e)) (q (w 0xe961b0835e8747 0xe9e0fc808f0419 0x23c125839f0415 0x63c109424b83f2) (w 0x1b409a439f84a6 0xc9c1b0831a80db 0x50e0a1836e8753 0x9a21d5c361066d)))) (q (q (q (w 0xd4c17c43ad8582 0xec61ab831c875f 0xeac19343b38672 0xed60c88276864f) (w 0x98419fc341067d 0xee60c88216876f 0xc7a1ddc14306d5 0x64c109431f86a6)) (q (w 0xd2e1b0834a877b 0x6cc17983350629 0x64c00443bf8202 0x40416782f48783) (w 0xf0e1ab82f685eb 0xf16191834105f5 0xef21e3c3410645 0xbcc08043bd849e))) (q (q (w 0xa6c1a5835e85e7 0x2c4111434b8572 0xab41d783588163 0xd7e03c80ae8447) (w 0xc0e1b283530605 0xb1a15bc2b70272 0x3ec07c435386a2 0x41a9831281f3)) (q (w 0xeac17f43138366 0xb6417f813c86a7 0xb3616782cc85b3 0x5ea167c3410659) (w 0x6cc18882c5061a 0xb1616b82e482f7 0x812172c31f06b1 0xc8c17fc2ad0542))))) (q (q (q (q (w 0xbec16982d506b2 0xb1c00042d385f2 0xb4c09a42c78592 0xb4e16b83088593) (w 0x4da16ac1e5034d 0xb5c17e42f980e2 0x406178810085af 0xd5410182a10559)) (q (w 0xd32101c2d1063a 0xd5c16f42d1869e 0xd3c18742f185ee 0xbee02580bc85ef) (w 0xbb217ec3b105bd 0xe3c10642ed869e 0x81417e809c8613 0xc3601d805c85fb))) (q (q (w 0x92a187c07d014d 0x1cc164424b82be 0x12c186431182a2 0xc461168310861b) (w 0x8b41d182e50559 0xe0a172c15100e6 0xc760b78173025e 0x41a18fc22d0409)) (q (w 0x94c10843238522 0xd361278210865b 0xb0415682a506f1 0xdfc1d4820486ab) (w 0x54c0aa810686b3 0xe8c1d4820c86cb 0xd121d4c1f90312 0x8bc1344345869e)))) (q (q (q (w 0x1041af434f849e 0xebe0c182788757 0x5605680150155 0x2011c02304ed) (w 0x6540d842cd859a 0x1400180968793 0xc7e039831e812f 0xad21acc1f906b1)) (q (w 0x55c15e43cb854a 0x9fc0bd43cd8276 0xc3606b830c879f 0x182000c2cb0001) (w 0xc540d9406185b6 0x6ce18b81b28597 0x87a0e5c3190395 0xccc10f42db8662))) (q (q (w 0x72e1b081ca843f 0x87a16dc36105b5 0xd04171421f86ae 0x186185806085c7) (w 0x2174c35105d1 0xcd41654001866a 0xc2e0b281708597 0x4ae097812b020d)) (q (w 0xda218ac1f30375 0x20c1cb43178256 0xcc6027805a8633 0x2ea199c0830275) (w 0x8a413140b38166 0xcd615482ac8177 0x8421a0c183034d 0x64413a43518322)))))) (q (q (q (q (q (w 0x28601a80a084eb 0x8621a3c2d3068d 0x63c0dd43578306 0x6c400b81aa831f) (w 0x47608e8294802f 0xaca0d5c1f30359 0x14405e41b1854a 0xa5612c821083e7)) (q (w 0x8d2159c1e504b9 0x9b211ac239036e 0x84011423983d6 0x8e150820a8043) (w 0xc9e12f83270415 0xae21b0c1e90539 0x62410743d18506 0xf5608b82be87a7))) (q (q (w 0x86e10d821d0409 0xf3210ec3c50269 0x14c0a443c58106 0xf3612b82be80a7) (w 0x1e405e80130151 0xf5e0f7826c8027 0xcca1ecc2d30741 0x384135433382be)) (q (w 0x844013821487b7 0x8460708268804f 0x47615d811d0579 0xaee0f8817d0359) (w 0xaec1cf83bd0375 0xe601c80950326 0xb3212fc24304bd 0x80a15dc06b00ea)))) (q (q (q (w 0x42c157439f8452 0xe641e1814f0266 0xc1c167837e8217 0x82a1dec3a1011e) (w 0x90c1bf438f871e 0xf7e11482b287bb 0x9ba12fc0d304bd 0x8a416441cf839e)) (q (w 0xee604983b887c3 0x1161b7804506d1 0xe6e04e839b06fd 0x9a2191c32304f1) (w 0x6441a641cf839e 0x1dc03c8008869b 0x9d613d827487c7 0xe6a15dc2bb0365))) (q (q (w 0x55c1d0439b8112 0xf9e072826e87cb 0xec095804d00b5 0xfa603981348257) (w 0x5dc18943eb8786 0xebe07783ae8627 0xb4c1f6c0890275 0x2ba1f7c157064a)) (q (w 0x4e2031c0ad00c6 0xa9417343f181ea 0xfd6038809e87e7 0x2a21fbc281077d) (w 0xd221fcc0d707c6 0xc0c1f942f585ea 0x40407982c68693 0x9c614f827087e7))))) (q (q (q (q (w 0xb1a14fc08f05b1 0x3bc13b42d980ea 0x440d1817a87f7 0x86c106809f038e) (w 0x81410381bd06fe 0x3a4161401183f2 0x494091810082f7 0x6e025801a837b)) (q (w 0xa6a0e3c2a7043d 0x5e41894207850e 0x86e14582b4841b 0x97a076c10901d9) (w 0x8a410283b10672 0x7bc0fa81ba8213 0x97e04783dc843f 0xec417182cf0021))) (q (q (w 0x5b2008c301060e 0x9fc1fb416d81ba 0x8bc11881ba850f 0x43e08782b4845f) (w 0x95e12882570375 0xfb2016c02d013d 0x6ea14dc0890022 0x75c0d642c383e2)) (q (w 0x8ac11383be835b 0x1c40fc810883af 0x8141d9825c8213 0xc9406383d8859f) (w 0x7e4102835905fa 0xd940b942e380e2 0x92c1bc417381b2 0x3dc0c683088627)))) (q (q (q (w 0x5ee075817a81ef 0x9aa048c09101ed 0xa6a07bc1d5039a 0x4409e418d80e2) (w 0x5ee0bd81368023 0xe220a2c0fb0289 0xf42076c2f901da 0xb520eac3f10606)) (q (w 0x3a4099426b805e 0x4ce03c82fa81d3 0x4aa10cc2590431 0x5441f5412b81c6) (w 0x9ce1a382728537 0xa320d1c1a301fd 0x9c4173428d85ea 0xb56170809c84e3))) (q (q (w 0x6ea083c113020d 0x7fc10540b18162 0x9e40ec80288227 0xbc409a41998332) (w 0xc41b8409d813a 0xa8c139403186d2 0xe1a0ecc309027a 0x1a416641ff81ca)) (q (w 0x884119406980de 0x9ce12282608467 0xc7a151c0f107e5 0x7da10ec073043a) (w 0x8e2170c1b70372 0x94c1eb423984a6 0x3a60a780e885cf 0xbc6070836502dd))))))) (q (q (q (q (q (q (w 0xb4c1a2836704e1 0x9c607a83f1060a 0x75216cc06b05b1 0x91412e41d582be) (w 0xb0412a826c85eb 0x5dc13f838085f7 0x3de07b819c82ef 0x5da0cec2270559)) (q (w 0xd41fa41778456 0x9fe07283ac806b 0x4f210ec1510439 0x74c02d430981ea) (w 0x76202dc0dd00be 0xcb206ec0f50312 0x5341514189832e 0x7661278214832f))) (q (q (w 0x14e0db823100a5 0x75a0dbc0790151 0x6b418641d78512 0x5ca0d6c04103da) (w 0xa720b9c0d90616 0x3541314125824a 0xa54013819e83db 0x7f4151813c804f)) (q (w 0x7360e6838a833f 0x9da0c7c18f0425 0xa5c0c8827b0232 0x66c10b41198526) (w 0x46e08d80568427 0x36c002807900a5 0x640e2818084ef 0x2de03280b68033)))) (q (q (q (w 0x41e0a3810d020d 0x71a086c1f90439 0x4aa0a3c1fb044e 0x35c099412b820a) (w 0x60607282fa8267 0x15a029c00500a5 0x17602f805d022a 0x456165821b05e5)) (q (w 0x1b20e2c2c107b5 0x9ec1da406d82a2 0x6de02081b6838f 0x42149c067061d) (w 0xbe2008c08901ea 0xb1416b809f01fa 0x1c41bf838f065e 0x83207ec1f90112))) (q (q (w 0x82410281fb03fa 0x7b60f481ec852f 0x64e0c9804307f1 0xb2092c2810249) (w 0x6e408e402d810e 0x476128827e810f 0xdec15a81c90229 0x72604a8212822b)) (q (w 0xf82109c259010d 0x53409a428180e2 0xccc181837c853b 0xb2e12c8214856b) (w 0x2d2179c1f504dd 0x8f408942338466 0x8f604a80088227 0x85217cc28f0799))))) (q (q (q (q (w 0x53c0cb42fb847a 0xbec0498214832f 0x1ac03a819685f7 0xc0e01083c8832f) (w 0x860ca8021035d 0x6ea0cac0df05e5 0x37c0ca834f05ce 0xb9e1448286835f)) (q (w 0x2ea179c3b1052d 0x9440dd40bb85aa 0xb560ca8269039e 0x99413680db046d) (w 0x1b211bc1b9036a 0x1b611681510446 0x996199815f0691 0x3b20cac2310329))) (q (q (w 0x972000c00105d6 0x72a120c1e10482 0xaec14b4187830e 0x976062813a8397) (w 0x9a15dc2c104d9 0x602013c1b904b2 0xd7417f41cd839a 0xebc0d34259864a)) (q (w 0x1e400d42eb81fe 0xbfe0f582c28037 0x9b417f834d010d 0xb0c137408784aa) (w 0x8e611c822f069e 0x8da050c0a106e1 0xf8c05341eb83d6 0xda418b8330814f)))) (q (q (q (w 0x32409c4105820a 0x3cc046813c8193 0x326064813c846f 0x9540c081bf04fd) (w 0x5604b8014827b 0x25e141815f04e1 0x81a137c23f050d 0x90c1b942078246)) (q (w 0xa0e12b82ba84e3 0xa5a00fc01f0599 0x70c119401d803a 0xdca0e1c2350032) (w 0xf4c1b942338626 0x93c0dd423586e2 0xe940878138849f 0x672087c15d0726))) (q (q (w 0x3400f415d854e 0xdca006c1a9034a 0x70c05e401f8496 0x9e408f8054833b) (w 0x8f2014c0290332 0x92410540558126 0xde01b836e823f 0x3fc177833f03d9)) (q (w 0x17c0e980568333 0x38c081812f0256 0x6fc0dd40e38076 0x2d402d805f0442) (w 0x12c0b4816b017a 0x65c045817a816b 0x96012811a8207 0x6a08dc25b06a1)))))) (q (q (q (q (q (w 0xc071401b8076 0x37e06f82d481c7 0xaf2095c28b05cd 0x4b41b7412f8706) (w 0x4a6094836e825b 0xdba098c13106dd 0x11c1b7416b84fa 0xfe01f836e808f)) (q (w 0x5ca024c0fb0091 0x3c09b40fb8286 0xdc2007c06f013e 0x1be0dc81b5031e) (w 0x93a0bdc1e104e5 0x4c402f418f84a6 0x6d616082328353 0x220dcc24d050d))) (q (q (w 0x4640e88303002e 0xee40c8827504f6 0x13602680e2802f 0x38e092828d0531) (w 0xbec0fb804d025d 0x9540e68181027a 0x73401381ba809b 0xfc0044027827a)) (q (w 0x804006403f806e 0xa140c3411980d6 0x52c033819c824b 0x5d400c839f0412) (w 0xbd200cc2290762 0x8fc0a3412f83ba 0x51e06c835e827b 0xbc2098c13102d9)))) (q (q (q (w 0x4a607081710252 0x3541678293064d 0x5b612181f903d2 0x18c057801500f5) (w 0x18e0c5826a802b 0x18c097823f0395 0x18e11483df02ee 0x2203dc0d703e5)) (q (w 0x6ec05882190336 0x394043804c8013 0xf405a404d8582 0x21e1608086807b) (w 0x9ec010829101f1 0x860be8275038e 0xcd2017c02f0419 0x1440d440b1829a))) (q (q (w 0x69401781a680a3 0xa740a783be805f 0x8a41ba40b5826a 0x5340ad83be81af) (w 0x6cc034809d072e 0x53c04e40f98106 0x20c0d980f900d2 0x276116836c80d3)) (q (w 0x2d2076c2e901d9 0xb4c1e183670436 0xccc0af824d0602 0x89c03882a5056a) (w 0x2d61b583790456 0x95416082110139 0x27606b8225016a 0x2d617682f705d5))))) (q (q (q (q (w 0x75207cc28b03ad 0x24c01f4171848e 0x2740a180af0156 0x15401b80ac815f) (w 0x8b41b6807907c6 0x35c0728143015e 0x25c1bc4037813a 0x35c013837700f3)) (q (w 0x72404bc037013a 0x2741f180d70072 0x1e201cc22d06da 0xddc04b82390582) (w 0x8b41b6803701ca 0x12204bc09d01ae 0xbec0c7807b0392 0x5c01b82250026))) (q (q (w 0x8b41b68097009a 0x35c01c80e50152 0x1c0a44013813a 0x9dc0e0807b8092) (w 0xf9c0d781cf03ee 0x2ac0ec801302d2 0xe401b80e50152 0x25c0268017044a)) (q (w 0x27406b822d06da 0xa7408c81b28027 0xf2c0ed80f9049a 0xd9c13380e906fa) (w 0xb4c0c783c305ee 0x4ec13b8301060a 0xdc4009807d00aa 0x89c01b80e5002e)))) (q (q (q (w 0xde4112815f0456 0x8b41b68097009a 0xefa009c09d01ae 0x56c0fd824503c6) (w 0xc6417e833b0176 0xa040a6814f0106 0x34c1b5801300e2 0x4d201bc37506d6)) (q (w 0x53c08040398446 0xc441b64097829a 0x25c0bc80ec813b 0xf0c1d8810f0412) (w 0x1c401c82df05ba 0xbcc1804039854a 0xb415a8333049a 0xdc41b580710072))) (q (q (w 0x22016c3790026 0x8bc02b82130006 0x16c10f81f5004a 0x27c015805f020a) (w 0x3441b4804f072a 0x59409680830632 0xb0415e81570706 0xdac038802d04aa)) (q (w 0xe01b809d01c2 0x4540d881610371 0x5dc15581fb0256 0xec41cc83a5040a) (w 0x53c0a682df05ba 0xdc415280710592 0xb6c09540098026 0xd6c15c83850556)))))))) (q (q (q (q (q (q (q (w 0xa9418d83c7074a 0xb1c0de834a804b 0xa5c0bc828903be 0x1fc04080250412) (w 0xd406280c3017e 0xb240a680090142 0x4c1b5807106e2 0xd40ab83948013)) (q (w 0xdac0a2808302de 0x38400483790582 0xc44164836d0296 0x1c41b880370026) (w 0xf12001c00306d6 0xd741bc835504aa 0x1b418082d7054a 0x4c0a8829b07d2))) (q (q (w 0xdda004c03706d6 0xb041bc826506a2 0x241b680e10472 0xad2012c03706d6) (w 0xb041bc80250476 0x241b680e10472 0xe001803706d6 0x840dd4009802e)) (q (w 0x26004811b052a 0xf8a00bc25b00dd 0xfa00ec067003a 0x8605680ab00ee) (w 0x24c02a803f028d 0x36404c83bb0042 0x662010c003013a 0x18a012c033024e)))) (q (q (q (w 0xc141d8839905ee 0x98c06383f10602 0xefa016c1e507be 0x32c066813d024a) (w 0x3240bb80b1040e 0x42c16883f10612 0xcf416983b10732 0xb41a18339066e)) (q (w 0x4c01080f503ca 0xb61b8837706ea 0xdd41bc81710041 0x1dc1e08216806b) (w 0xb404e80d9036e 0x8ec1db40378006 0xac07f821505de 0x49c0f480370152))) (q (q (w 0x3d406c801301aa 0xdd40108003013a 0x64c0d5403786ee 0x5f401b83690086) (w 0x27400b82cb0376 0xb401a80030342 0x9bc130401786ee 0x7a41b0817b040e)) (q (w 0xc5201bc0d5024e 0xf40d6805d0426 0x2c401b83690096 0xc1c1cc82d1067e) (w 0xeac0bf8301060a 0x15418483e30082 0x4c00b807d012a 0x84001809d01b2))))) (q (q (q (q (w 0xddc016803506ea 0x23404582c6802f 0x5c0138078805b 0x9e1bb80210006) (w 0xddc010808700f1 0x27400b802701b6 0xd5c01740178006 0xcfc1ef812f0476)) (q (w 0x4e4182830705ee 0x3ac0fd81fd0546 0xf0c0f28137040a 0xe64058810b0762) (w 0x48c0d1800c804f 0x8fc1df81b3005e 0xbdc19f83df025e 0x794182830705da))) (q (q (w 0x1ac1518139001b 0x2c40bb802700ea 0x9e1d883990216 0xce41ef825d04c5) (w 0xda2017c1e50602 0x39c151801b004a 0x2c102813703fa 0xa8c006813e8037)) (q (w 0x154005801b00d6 0x9c058817700fa 0xec41cc810b0032 0xc009802f0786) (w 0x841ba8371013a 0x67c1a9812e8017 0x7ec07583bf005a 0x660808205026e)))) (q (q (q (w 0xb64151800d046d 0x40400c807500d6 0xec41cc810b02ee 0x31c131400d8786) (w 0x56c006833907be 0x84009800b02b2 0x3641b8837503ca 0xab2005c003013a)) (q (w 0xe6409d80b10206 0xd8c07982d305ae 0xa941be82b706ce 0x5a40a3400d82be) (w 0x9dc0fb81330076 0x8ec17d826904ce 0xde40c4822f001a 0x5c0098021009a))) (q (q (w 0xc04e800b01b6 0xc0c880088007 0x7c001c021002e 0xd92005c3790013) (w 0x26a006c2bf0522 0x8ec04280d1073a 0x37c13483690062 0xdd41b682c101c2)) (q (w 0x8a403881f9045a 0x2c1b5800306e6 0xc1384013844a 0xdcc04482e2802f) (w 0x4e009836b0006 0x66001810906e5 0xdb407083ad0015 0xc1b981f9043a)))))) (q (q (q (q (q (w 0x8141f782f88037 0xdb400d8225045e 0xdcc03881f9043a 0x2c160836b0006) (w 0xda402280508037 0xe6c1b680cf01a2 0x1c40fc80fd043a 0x8ec128825705fe)) (q (w 0xdac00c83750036 0xdcc1bb80130016 0x31c03440138006 0x3c00040198492) (w 0xcbc03082c505ae 0x641cd837f0182 0x1c4044818d0022 0xc1b981f90122))) (q (q (w 0xdac009822b044e 0xdcc1b5808905c6 0x8c15640018006 0xce419b8399071a) (w 0xdc400b82290566 0xf3a007c00306e6 0xcdc0ae82af0482 0xca41c683990406)) (q (w 0x8a412f835900ea 0x68400183730486 0x23c1b9400f801e 0x29a007c00f0006) (w 0xfec0a0401181b2 0x4e143815b02d6 0xa840c181850556 0x44c105820f06ee)))) (q (q (q (w 0xb4c1cc838d046a 0xacc1a18339066e 0x5341b8808f0452 0xc1b98243001e) (w 0x61414380e28033 0xb44089820f01e2 0xcdc19e838d053e 0x23c1c882290566)) (q (w 0x53400582b10486 0x7940018373001e 0x4c200cc3710032 0xcbc1b482d307ca) (w 0xdcc0a5825f02da 0x50c02382290006 0x5441b680d90032 0xe3a00cc001001e))) (q (q (w 0x7e41148359032e 0x3c0018373011e 0xdda007c019002e 0xea408f81830026) (w 0xe341ad82af074e 0xaa418d83c705a6 0xb941d18259054e 0x8b403981f902a2)) (q (w 0x4e0018373011e 0x4c1b880470029 0x3940a1800306da 0x4e00783750002) (w 0x3ec094812d0705 0x50c1b98313036a 0x3c1ba80030026 0xd0401440138002))))) (q (q (q (q (w 0xe3c19580ef05ee 0xc8200ac1f906fe 0x8bc00e81d1016a 0x92413f826d044a) (w 0x49c0f380150476 0xb0406d80590066 0x23c06e837707c6 0x8bc0f78282802b)) (q (w 0xda400bc0df032a 0x36c05280150033 0xc141d040158582 0xbe41478157016a) (w 0x2f40b3800c8037 0xb040e281f70382 0x54054400d845e 0x4341b6800101b6))) (q (q (w 0xdc400783750016 0x76009800306e6 0x95c0e0805300f5 0x8bc006811d03fe) (w 0x16409381e70036 0x3741bb82c101b6 0xdcc0078375011e 0xac00983710006)) (q (w 0x5400e80190002 0xdb406d800b0582 0xdcc0098371021a 0x400783750006) (w 0xb041ea82f0802b 0x58c08380b28033 0xb840fb81c10032 0x2d200cc22f038a)))) (q (q (q (w 0x55c19582f1022e 0x6411d83bd06fe 0x16401981e70036 0x6604781210582) (w 0xda418b81530639 0x1c0248010803b 0x7402c8019000a 0x5cc04780dd06ee)) (q (w 0xdb406d800b0582 0xdcc0098371021a 0x400783750006 0x640b94005802a) (w 0x407280770146 0xddc086836d0582 0xde4001837301ba 0xdc4002807d0012))) (q (q (w 0x46009800f06ea 0x95c0e080b70291 0x394006811d070e 0x444191400d845e) (w 0x2e40a9836502aa 0x64003806501ee 0x6c117800d02e6 0xcc09381e70022)) (q (w 0xddc16080e506d2 0x4c086836d01ba 0xde403e800306e6 0xdd400283710012) (w 0xdb400b8001001e 0x241bc82c1021a 0x4001837301ca 0x8ba001c00f06ea))))))) (w 0x16160827f03d6 0x95c0f8823103fd 0xdd404e800b000a 0x18001001e)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2297589 : (runProg 5 (evenMask 217) (s2297589,get4 s2297589 0) p2297589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h27 h28 h32 h44 h52 h56 h58 h59 h64 h91 h96 h108 h114 h120 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u26 := (R (R (R Z4047 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u42 := (R (R (R Z4121 u60 60) u106 106) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2297589 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u42 Z2135 42),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u15 Z517 15),(R u62 (R u56 Z2768 56) 62),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3574,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,(R (R Z1760 u97 97) u106 106)⟩,⟨⟨(R u65 Z117 65),(R u101 Z2311 101),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z591 u28 28) u44 44),(R u57 Z2924 57),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1182,Z3712,Z1182,Z1182⟩,Z1818⟩,⟨⟨Z182,Z2387,Z182,Z182⟩,⟨(R u15 Z727 15),(R u96 Z3300 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u27 (R Z1367 u25 25) 27) u59 59),Z3763,(R (R u27 (R Z1367 u25 25) 27) u59 59),(R (R u27 (R Z1367 u25 25) 27) u59 59)⟩,(R u101 Z1935 101)⟩,⟨⟨(R Z429 u25 25),(R Z2459 u64 64),(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R u96 Z819 96),Z3434,(R u96 Z819 96),(R u96 Z819 96)⟩,⟨(R u15 Z1573 15),Z3881,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u56 Z2019 56)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R u42 Z2143 42) u44 44) u58 58),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u27 Z522 27),(R u56 Z2814 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u21 Z1081 21),Z3579,(R u21 Z1081 21),(R u21 Z1081 21)⟩,Z1773⟩,⟨⟨Z139,(R u62 (R u42 Z2341 42) 62),Z139,Z139⟩,⟨(R Z613 u108 108),(R u62 (R u57 Z3112 57) 62),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u96 Z1213 96),Z3718,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R (R Z1844 u44 44) u52 52)⟩,⟨⟨Z190,(R u15 Z2400 15),Z190,Z190⟩,⟨(R u15 Z736 15),Z3322,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u85 Z1481 85),Z3825,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u37 Z1972 37)⟩,⟨⟨(R u26 Z462 26),(R Z2484 u108 108),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z894 26),Z3491,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u96 Z1645 96),(R (R Z3915 u60 60) u124 124),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u56 Z2031 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z2217 u105 105) u108 108) u123 123),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z532 27),Z2850,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u85 Z1156 85),Z3661,(R u85 Z1156 85),(R u85 Z1156 85)⟩,Z1799⟩,⟨⟨Z159,Z2370,Z159,Z159⟩,⟨Z651,Z3211,Z651,Z651⟩,⟨(R u96 Z1225 96),Z3733,(R u96 Z1225 96),(R u96 Z1225 96)⟩,(R Z1869 u108 108)⟩,⟨⟨Z288,Z2411,Z288,Z288⟩,⟨(R u15 Z782 15),Z3331,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u62 (R u26 Z1519 26) 62),Z3854,(R u62 (R u26 Z1519 26) 62),(R u62 (R u26 Z1519 26) 62)⟩,(R u101 Z1987 101)⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R (R Z2616 u52 52) u59 59),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨(R u27 Z941 27),Z3521,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u96 Z1657 96),(R (R Z4111 u60 60) u124 124),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2048⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z2222 u105 105) u123 123),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z565,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z565,Z565⟩,⟨(R u85 Z1168 85),Z3680,(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z1810⟩,⟨⟨Z176,(R (R Z2381 u106 106) u126 126),Z176,Z176⟩,⟨Z720,(R (R Z3236 u59 59) u64 64),Z720,Z720⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z3759,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,(R u101 Z1895 101)⟩,⟨⟨Z353,Z2420,Z353,Z353⟩,⟨(R u96 Z815 96),Z3341,(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R u27 (R u15 Z1565 15) 27),Z3876,(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩,(R u101 Z2000 101)⟩,⟨⟨Z496,(R (R Z2646 u113 113) u123 123),Z496,Z496⟩,⟨(R (R Z983 u81 81) u91 91),Z3566,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R u42 Z1727 42),(R (R Z4166 u60 60) u124 124),(R u42 Z1727 42),(R u42 Z1727 42)⟩,(R u57 (R u42 Z2067 42) 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R u42 Z2138 42) u44 44) u58 58),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 (R u15 Z518 15) 27),(R u56 Z2811 56),(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,⟨(R u85 Z1060 85),Z3575,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1765⟩,⟨⟨(R u65 Z118 65),(R (R Z2325 u105 105) u125 125),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z594,(R u57 Z2926 57),Z594,Z594⟩,⟨(R u56 Z1189 56),Z3713,(R u56 Z1189 56),(R u56 Z1189 56)⟩,Z1822⟩,⟨⟨Z185,(R u15 Z2389 15),Z185,Z185⟩,⟨(R u15 Z730 15),Z3317,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 Z1437 96),Z3764,(R u96 Z1437 96),(R u96 Z1437 96)⟩,(R u101 Z1936 101)⟩,⟨⟨(R u65 Z434 65),(R (R Z2461 u44 44) u64 64),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z820 96),Z3437,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u96 Z1583 96),Z3882,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u56 Z2025 56)⟩⟩,⟨⟨⟨Z35,(R (R Z2193 u44 44) u59 59),Z35,Z35⟩,⟨(R u27 (R u15 Z524 15) 27),(R u56 Z2815 56),(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,⟨(R u21 Z1083 21),Z3620,(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z1775⟩,⟨⟨Z141,(R u62 (R u42 Z2346 42) 62),Z141,Z141⟩,⟨(R Z614 u108 108),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u96 Z1216 96),Z3721,(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R Z1865 u108 108)⟩,⟨⟨Z284,(R u15 Z2401 15),Z284,Z284⟩,⟨(R u15 Z741 15),Z3325,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1500,Z3826,Z1500,Z1500⟩,Z1983⟩,⟨⟨(R u42 (R u26 Z469 26) 42),Z2485,(R u42 (R u26 Z469 26) 42),(R u42 (R u26 Z469 26) 42)⟩,⟨(R u26 Z897 26),Z3495,(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R u96 Z1650 96),(R (R Z3937 u60 60) u124 124),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2042⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z2218 u105 105) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z542,(R (R Z2853 u117 117) u120 120),Z542,Z542⟩,⟨(R u85 Z1157 85),Z3665,(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z1800⟩,⟨⟨Z160,(R (R Z2376 u106 106) u126 126),Z160,Z160⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z3232 u59 59) u64 64),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,⟨(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),Z3735,(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨⟨Z291,Z2413,Z291,Z291⟩,⟨(R u15 Z784 15),Z3333,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u96 Z1529 96),Z3861,(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u101 Z1988 101)⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R (R Z2618 u52 52) u59 59),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨(R u27 Z944 27),Z3524,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u96 Z1658 96),(R (R Z4130 u60 60) u124 124),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2050⟩⟩,⟨⟨⟨Z87,(R u37 Z2278 37),Z87,Z87⟩,⟨(R Z587 u44 44),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u85 Z1169 85),Z3707,(R u85 Z1169 85),(R u85 Z1169 85)⟩,Z1811⟩,⟨⟨Z178,Z2382,Z178,Z178⟩,⟨Z721,(R (R Z3258 u123 123) u125 125),Z721,Z721⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z3760,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨⟨Z400,Z2425,Z400,Z400⟩,⟨Z816,Z3410,Z816,Z816⟩,⟨(R u27 (R u15 Z1570 15) 27),Z3878,(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,Z2011⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R u114 Z2676 114),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z989,Z3569,Z989,Z989⟩,(R (R Z1735 u33 33) u50 50),(R u57 (R u42 Z2070 42) 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u42 Z2140 42) u44 44) u58 58),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z519 15),(R u56 Z2812 56),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u85 Z1062 85),Z3577,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1770⟩,⟨⟨(R u65 Z125 65),Z2329,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z605,(R u62 (R u57 Z3106 57) 62),Z605,Z605⟩,⟨(R u56 Z1195 56),Z3715,(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R (R Z1839 u44 44) u52 52)⟩,⟨⟨Z186,(R u15 Z2391 15),Z186,Z186⟩,⟨(R u15 Z731 15),Z3318,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),Z3789,(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,(R u101 Z1938 101)⟩,⟨⟨(R u65 Z443 65),(R Z2482 u108 108),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z822 96),Z3439,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R u96 Z1588 96),Z3883,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u56 Z2028 56)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z2194 u44 44) u59 59),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 (R u15 Z529 15) 27),(R Z2832 u53 53),(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,⟨(R u85 Z1104 85),Z3632,(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z1785⟩,⟨⟨Z150,(R u62 (R u42 Z2348 42) 62),Z150,Z150⟩,⟨(R Z616 u108 108),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u96 Z1219 96),Z3722,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R Z1866 u108 108)⟩,⟨⟨Z285,(R u15 Z2402 15),Z285,Z285⟩,⟨(R u15 Z743 15),Z3327,(R u15 Z743 15),(R u15 Z743 15)⟩,⟨(R u62 (R u26 Z1507 26) 62),Z3829,(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,(R u101 Z1985 101)⟩,⟨⟨(R u26 Z471 26),(R Z2486 u108 108),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z906 u17 17) u50 50),Z3512,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1653 96),(R (R Z3958 u60 60) u124 124),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2044⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z2219 u105 105) u108 108) u123 123),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z547,(R (R Z2855 u117 117) u120 120),Z547,Z547⟩,⟨(R u85 Z1158 85),Z3668,(R u85 Z1158 85),(R u85 Z1158 85)⟩,Z1801⟩,⟨⟨Z161,(R (R Z2378 u106 106) u126 126),Z161,Z161⟩,⟨Z718,(R (R Z3233 u59 59) u64 64),Z718,Z718⟩,⟨(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),Z3756,(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58)⟩,(R u101 Z1889 101)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z2414,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,⟨(R u15 Z786 15),Z3337,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R u96 Z1540 96),Z3874,(R u96 Z1540 96),(R u96 Z1540 96)⟩,(R u101 Z1995 101)⟩,⟨⟨(R u42 (R u26 Z479 26) 42),(R (R Z2641 u113 113) u123 123),(R u42 (R u26 Z479 26) 42),(R u42 (R u26 Z479 26) 42)⟩,⟨(R u27 Z945 27),Z3525,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1712,(R (R Z4138 u60 60) u124 124),Z1712,Z1712⟩,Z2052⟩⟩,⟨⟨⟨Z88,(R u37 Z2287 37),Z88,Z88⟩,⟨(R (R Z588 u28 28) u44 44),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u85 Z1170 85),Z3708,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R Z1813 u97 97)⟩,⟨⟨Z180,Z2383,Z180,Z180⟩,⟨Z723,(R (R Z3260 u123 123) u125 125),Z723,Z723⟩,⟨(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z3761,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59)⟩,(R u37 Z1910 37)⟩,⟨⟨Z401,(R (R Z2456 u44 44) u64 64),Z401,Z401⟩,⟨(R u96 Z817 96),Z3432,(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u27 Z1571 27),Z3879,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2016⟩,⟨⟨Z512,(R u114 Z2677 114),Z512,Z512⟩,⟨Z992,Z3570,Z992,Z992⟩,(R u114 Z1750 114),(R u57 (R u42 Z2074 42) 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u42 Z2141 42) u44 44) u58 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z520 27),(R u56 Z2813 56),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3578,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,Z1771⟩,⟨⟨(R u65 Z129 65),(R u62 (R u42 Z2335 42) 62),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z612,(R u62 (R u57 Z3111 57) 62),Z612,Z612⟩,⟨(R u56 Z1201 56),Z3716,(R u56 Z1201 56),(R u56 Z1201 56)⟩,(R (R Z1843 u44 44) u52 52)⟩,⟨⟨Z187,(R u15 Z2392 15),Z187,Z187⟩,⟨(R u15 Z734 15),Z3321,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u85 Z1475 85),Z3792,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u37 Z1969 37)⟩,⟨⟨Z459,(R Z2483 u108 108),Z459,Z459⟩,⟨Z883,Z3488,Z883,Z883⟩,⟨(R u96 Z1633 96),Z3886,(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R u56 Z2030 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z2195 u44 44) u59 59),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 (R u15 Z531 15) 27),Z2849,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,⟨(R u21 Z1142 21),Z3656,(R u21 Z1142 21),(R u21 Z1142 21)⟩,Z1796⟩,⟨⟨Z151,Z2359,Z151,Z151⟩,⟨(R Z617 u108 108),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u96 Z1222 96),Z3724,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R Z1868 u108 108)⟩,⟨⟨Z287,Z2409,Z287,Z287⟩,⟨Z777,Z3328,Z777,Z777⟩,⟨(R u62 (R u26 Z1518 26) 62),Z3830,(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩,(R u101 Z1986 101)⟩,⟨⟨(R u26 Z473 26),(R Z2487 u108 108),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z936,Z3514,Z936,Z936⟩,⟨(R u96 Z1655 96),(R (R Z4031 u60 60) u124 124),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2046⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z2220 u105 105) u108 108) u123 123),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z564 u79 79) u91 91),(R (R Z2856 u117 117) u120 120),(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨(R u85 Z1159 85),Z3670,(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z1808⟩,⟨⟨Z175,(R (R Z2380 u106 106) u126 126),Z175,Z175⟩,⟨Z719,(R (R Z3234 u59 59) u64 64),Z719,Z719⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z3758,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,(R u101 Z1891 101)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z2416,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,⟨Z814,Z3339,Z814,Z814⟩,⟨Z1553,Z3875,Z1553,Z1553⟩,(R u101 Z1997 101)⟩,⟨⟨Z486,(R (R Z2644 u113 113) u123 123),Z486,Z486⟩,⟨(R u27 Z956 27),Z3564,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u42 Z1723 42),(R (R Z4151 u60 60) u124 124),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R Z2060 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2299,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z589 u28 28) u44 44),(R u57 Z2923 57),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 Z1171 85),Z3710,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R Z1814 u97 97)⟩,⟨⟨Z181,(R u15 Z2386 15),Z181,Z181⟩,⟨(R u15 Z725 15),(R Z3261 u125 125),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z3762,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,(R u101 Z1933 101)⟩,⟨⟨Z405,(R (R Z2458 u44 44) u64 64),Z405,Z405⟩,⟨Z818,Z3433,Z818,Z818⟩,⟨(R u27 (R u15 Z1572 15) 27),Z3880,(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,(R u56 Z2017 56)⟩,⟨⟨(R u15 Z513 15),(R u62 (R u56 Z2767 56) 62),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1014 u28 28) u52 52),Z3572,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,(R u114 Z1754 114),(R u57 Z2076 57)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2297589 ok2297589)
