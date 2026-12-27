import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2689477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302156388) (lf 57349) (lf 57349)) (lf 6715398561535624495238) (lf 98531217821735768159698950) (lf 128108608413863)) (node (node (lf 112710479126669) (lf 15436636262) (lf 112710479126669) (lf 112710479126669)) (lf 11879702671) (lf 14966972615) (lf 1080995317913600174)) (node (lf 1237015) (lf 1499191) (lf 119311441649815) (lf 8188051518)) (node (lf 423372451980951566) (lf 4228309039) (lf 794719) (lf 3309923))) (node (node (node (lf 1597587) (lf 15033761888) (lf 1597587) (lf 1597587)) (lf 1044928033423917192) (lf 647245) (lf 7584161893)) (node (node (lf 44533509398537) (lf 126458199326806) (lf 44533509398537) (lf 44533509398537)) (lf 11215908654132681342992) (lf 7583965201) (lf 9445818464107210014896)) (node (lf 10805764245) (lf 4228341811) (lf 6376104027) (lf 3211529)) (node (lf 123705863938193) (lf 35738154827808) (lf 53332622934096) (lf 11275468816))) (node (node (node (lf 13221666949) (lf 15772057652) (lf 13221666949) (lf 13221666949)) (lf 1532067) (lf 5436448837) (lf 1958123)) (node (node (lf 10403111059) (lf 16107044971) (lf 10403111059) (lf 10403111059)) (lf 132504104607889) (lf 5839151123) (lf 2056419)) (node (lf 1269787) (lf 35738221977629) (lf 53332555816989) (lf 3326247)) (node (lf 1351717) (lf 565315) (lf 1859683) (lf 98966515908636))) (node (node (node (lf 13356032135) (lf 117660629778496) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 15906480269) (lf 15906676909)) (node (lf 12147925139) (lf 12550824083) (lf 50583239688212) (lf 17249034429)) (node (lf 33537319477269) (lf 12685058205) (lf 15101305037) (lf 3227975)) (node (lf 8412526040113556504708) (lf 55531042021381) (lf 1062977070778040516) (lf 12080930868)))) (node (node (node (node (lf 155655) (lf 1925155) (lf 155655) (lf 155655)) (lf 97318121824421) (lf 127008023044231) (lf 8781695141208057757862)) (node (node (lf 1171471) (lf 1925315) (lf 1171471) (lf 1171471)) (lf 16040452263) (lf 16040714383) (lf 62129856716849)) (node (lf 3691175943) (lf 30239925518358) (lf 9076798002144061571270) (lf 17248952513)) (node (lf 6509830173) (lf 106115691372719) (lf 778327) (lf 3309933))) (node (node (node (lf 2483101701) (lf 1925288) (lf 2483101701) (lf 2483101701)) (lf 368675) (lf 12175328519692063703106) (lf 128108608659625)) (node (node (lf 7674638256168252850316) (lf 125359358771296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849705) (lf 132505178595473) (lf 9445818463007429755056)) (node (lf 14563942551) (lf 12685107355) (lf 8255168603) (lf 3178773)) (node (lf 15101075617) (lf 141300197744817) (lf 53332488618016) (lf 9664225296))) (node (node (node (lf 2617319431) (lf 13087719478) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 7315497029) (lf 62129722662989)) (node (lf 7748434236364146507923) (lf 8855301943827497320592) (lf 14295916691) (lf 1859763)) (node (lf 10404369013426366930962) (lf 11658617006051033448476) (lf 53332555702301) (lf 3260715)) (node (lf 10773132750418740527108) (lf 1614019) (lf 1876069) (lf 13087506460))) (node (node (node (lf 1140924421) (lf 12885778496) (lf 1140924421) (lf 1140924421)) (lf 1433647) (lf 6376005711) (lf 62129856897103)) (node (lf 117110136283283) (lf 33538661720085) (lf 972894631594852500) (lf 17248919741)) (node (lf 88521223397517) (lf 35738356244535) (lf 121510330736797) (lf 3195211)) (node (lf 56628540137479) (lf 125908377182341) (lf 1062977070777794724) (lf 12886237248)))) (node (node (node (node (lf 1106053) (lf 16107462768) (lf 1106053) (lf 1106053)) (lf 128104447402121) (lf 5436399685) (lf 1908841)) (node (node (lf 96216999387271) (lf 123159530176596) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715618958) (lf 7583965263) (lf 508967238012370992)) (node (lf 12282159251) (lf 1107989974220161190) (lf 9076798002144061472918) (lf 3162371)) (node (lf 35736342732817) (lf 1581121) (lf 123160269373654) (lf 3309935))) (node (node (node (lf 9463472261) (lf 12080144436) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318609442) (lf 1925325) (lf 131957033582760)) (node (node (lf 1543675923) (lf 131956428636256) (lf 1543675923) (lf 1543675923)) (lf 106114751766697) (lf 1080987069898670284) (lf 811091)) (node (lf 14563844233) (lf 12550824091) (lf 14832853147) (lf 3178789)) (node (lf 303139) (lf 141300197630113) (lf 141302345474257) (lf 123154966773776))) (node (node (node (lf 4765048839) (lf 125356540198966) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 14832771277) (lf 13429734148749316948012)) (node (lf 46732801122323) (lf 3557187603) (lf 1744981) (lf 16577781943)) (node (lf 120409073868947) (lf 12685107381) (lf 123709890978005) (lf 3211569)) (node (lf 125905692598437) (lf 1613893) (lf 486445941139456036) (lf 125354795368476))) (node (node (node (lf 11342520455) (lf 14228676692) (lf 11342520455) (lf 11342520455)) (lf 7449485359) (lf 5302181903) (lf 7449927759)) (node (lf 12147925125) (lf 270245118056103956) (lf 52232641372183) (lf 140754267504828)) (node (lf 8117414157133615890572) (lf 4362592311) (lf 1826911) (lf 3342667)) (node (lf 96218610196615) (lf 1026937276495052932) (lf 56631493189671) (lf 1597603)))) (node (node (node (node (lf 1204359) (lf 1376323) (lf 1204359) (lf 1204359)) (lf 128104984289417) (lf 468418346409820168) (lf 7584161895)) (node (node (lf 113261375783055) (lf 15772319828) (lf 113261375783055) (lf 113261375783055)) (lf 35737416605713) (lf 62128917192781) (lf 132507057856721)) (node (lf 14429905047) (lf 9076653868811560468630) (lf 15101272279) (lf 3252619)) (node (lf 10805813393) (lf 35738289143856) (lf 1843297) (lf 3219847))) (node (node (node (lf 10000375941) (lf 123157382692916) (lf 10000375941) (lf 10000375941)) (lf 1925293) (lf 1794243) (lf 909419)) (node (node (lf 10134659219) (lf 131956697071716) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 5839167571) (lf 2056439)) (node (lf 118757994446996) (lf 35738222026805) (lf 16846119067) (lf 3326245)) (node (lf 1351843) (lf 9445602264933595480224) (lf 9445746397716005191840) (lf 131951059927056))) (node (node (node (lf 13355786375) (lf 131953610063926) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 15906480325) (lf 132507057823917)) (node (lf 46732801122309) (lf 12550840499) (lf 51132995510293) (lf 1007675)) (node (lf 981886983818403986) (lf 106115557073053) (lf 14832853149) (lf 3277117)) (node (lf 125906229502117) (lf 5704818693) (lf 130307766132933) (lf 131951865233436))) (node (node (node (lf 756683911430455428) (lf 15033983072) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449600047) (lf 14027448519) (lf 132507192058063)) (node (lf 117108525670533) (lf 103366241173652) (lf 51682885550102) (lf 8255299647)) (node (lf 6375612439) (lf 532543) (lf 6510338135) (lf 3277149)) (node (lf 127004935774343) (lf 5302181895) (lf 468430992672604198) (lf 14362632278))))) (node (node (node (node (node (lf 155653) (lf 15435874339) (lf 155653) (lf 155653)) (lf 8486322024707362447522) (lf 127008023109831) (lf 131407143297191)) (node (node (lf 112710479093893) (lf 876611) (lf 112710479093893) (lf 112710479093893)) (lf 16040468655) (lf 16040714439) (lf 1076488969238724782)) (node (lf 3691175955) (lf 34638307581975) (lf 122609976631495) (lf 7382745150)) (node (lf 1318945) (lf 516151) (lf 6376087639) (lf 3342691))) (node (node (node (lf 873787397950718084) (lf 15302197348) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957384) (lf 630851) (lf 860261)) (node (node (lf 6493974569610265067656) (lf 14362173526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11216124826914795126800) (lf 62128917192721) (lf 8892402629997261095088)) (node (lf 10134659209) (lf 4501284810151336230938) (lf 6241869907) (lf 3293449)) (node (lf 123708011454621) (lf 106115691421873) (lf 53332622934048) (lf 98965710602256))) (node (node (node (lf 13221798021) (lf 131953475846196) (lf 13221798021) (lf 13221798021)) (lf 1925307) (lf 6241787981) (lf 1925347)) (node (node (lf 12013723795) (lf 16108052592) (lf 12013723795) (lf 12013723795)) (lf 7084346957107568115856) (lf 102157552558725185994768402) (lf 2056403)) (node (lf 1946378259) (lf 35738221912093) (lf 51133398294557) (lf 3162411)) (node (lf 29140078338053) (lf 581699) (lf 6913040483) (lf 100066027552796))) (node (node (node (lf 7305658333200028598407) (lf 123158187999296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 8707854109071898083468) (lf 8855504637150434525356)) (node (lf 14295408787) (lf 6863008549520194945170) (lf 121510330671253) (lf 16846266589)) (node (lf 51129505521685) (lf 12684992669) (lf 123709890863261) (lf 3293511)) (node (lf 1368103) (lf 125908377247941) (lf 1062977070778040484) (lf 12214255651)))) (node (node (node (node (lf 548871) (lf 1335403) (lf 548871) (lf 548871)) (lf 92919941079177) (lf 963883583311200390) (lf 9076843046387410583718)) (node (node (lf 3154255887) (lf 16107044931) (lf 3154255887) (lf 3154255887)) (lf 12819226767) (lf 8781650092566125265038) (lf 62129722499121)) (node (lf 5838659591) (lf 34088551759894) (lf 8191327264458147414166) (lf 17248821441)) (node (lf 4362346513) (lf 864796144299327662) (lf 778319) (lf 3342701))) (node (node (node (lf 2483200005) (lf 16107503728) (lf 2483200005) (lf 2483200005)) (lf 483373) (lf 1695949) (lf 132506789404841)) (node (node (lf 7674638256168252850312) (lf 126458870415456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783057) (lf 132506252353741) (lf 1007715)) (node (lf 14563860617) (lf 16845873339) (lf 4501428942933745877018) (lf 3227925)) (node (lf 123708011454609) (lf 141300197744801) (lf 123710025212065) (lf 13087408144))) (node (node (node (lf 4764803079) (lf 116560447045686) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 7315628109) (lf 62129722662957)) (node (lf 1220629) (lf 1466419) (lf 14698602707) (lf 1728691)) (node (lf 102814874558611) (lf 106115557187765) (lf 51132995575837) (lf 3309867)) (node (lf 10773348923200854310916) (lf 1630403) (lf 59930162520101) (lf 116558702215196))) (node (node (node (lf 1188959098322862084) (lf 15772155968) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3288719399) (lf 7449747535) (lf 62129856897071)) (node (lf 10537312389) (lf 32988906012708) (lf 990909030104334484) (lf 17248788669)) (node (lf 103914654638235) (lf 4362592315) (lf 14832803997) (lf 3244363)) (node (lf 10846928735012479320070) (lf 1026937276964839618) (lf 1892455) (lf 548899)))) (node (node (node (node (lf 1204357) (lf 12080971828) (lf 1204357) (lf 1204357)) (lf 97318121808009) (lf 7047094343) (lf 62129454243941)) (node (node (lf 113809185431687) (lf 125358553464916) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 62128917192783) (lf 508966138500743216)) (node (lf 14429642899) (lf 1107989974220161174) (lf 9076798001593970114710) (lf 3187075)) (node (lf 53328528777233) (lf 35738356260913) (lf 123160269373646) (lf 3342703))) (node (node (node (lf 10000343173) (lf 13087703092) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 1695939) (lf 131957033566376)) (node (node (lf 5570207763) (lf 126459138850916) (lf 5570207763) (lf 5570207763)) (lf 132503030833321) (lf 1008921229322190992) (lf 811059)) (node (lf 14563942537) (lf 16845856923) (lf 16846151899) (lf 3195173)) (node (lf 319523) (lf 869299194305052832) (lf 123709890896033) (lf 125353990062096))) (node (node (node (lf 9597689991) (lf 126456051843126) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 15906513101) (lf 13429720636300764741676)) (node (lf 29139004465157) (lf 3959873587) (lf 51132995625029) (lf 16577650871)) (node (lf 102265051635858) (lf 12685107357) (lf 15101305051) (lf 3244337)) (node (lf 99517145063557) (lf 5704884293) (lf 468429893160960036) (lf 126454307012636))) (node (node (node (lf 9731907717) (lf 14362001475) (lf 9731907717) (lf 9731907717)) (lf 3154436111) (lf 7449862223) (lf 7449927727)) (node (lf 14295408773) (lf 32988905898004) (lf 51682885648454) (lf 140754267373756)) (node (lf 2214813719) (lf 4362592311) (lf 53332690034775) (lf 3277139)) (node (lf 127005338443943) (lf 1630279) (lf 61029808136231) (lf 14227767331)))) (node (node (node (node (lf 1335431) (lf 1597608) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 57179302821896) (lf 7584161895)) (node (node (lf 113261375774854) (lf 131955623329876) (lf 113261375774854) (lf 113261375774854)) (lf 62126769446957) (lf 62127843418129) (lf 132507057856689)) (node (lf 118209782145171) (lf 1531963) (lf 15101272277) (lf 3293443)) (node (lf 12953329821) (lf 35738289143840) (lf 53332690051153) (lf 85771570872336))) (node (node (node (lf 11074117765) (lf 125356405981236) (lf 11074117765) (lf 11074117765)) (lf 1433763) (lf 1925339) (lf 876643)) (node (node (lf 10403094675) (lf 15435915366) (lf 10403094675) (lf 10403094675)) (lf 106114751733905) (lf 6107603027) (lf 2023651)) (node (lf 118757323341960) (lf 35738222026781) (lf 9224371956933029675162) (lf 3211559)) (node (lf 1368227) (lf 1153027620231053472) (lf 9445746397716005126304) (lf 10469269532))) (node (node (node (lf 11208351879) (lf 12885450816) (lf 11208351879) (lf 11208351879)) (lf 12684992677) (lf 13758931085) (lf 16175177933)) (node (lf 10182836931262867980292) (lf 12148170899) (lf 50583239802948) (lf 2056411)) (node (lf 119859250946194) (lf 12953559213) (lf 123709890928845) (lf 3326269)) (node (lf 125906229436549) (lf 6778560517) (lf 130307766132901) (lf 1376291))) (node (node (node (lf 42333143965709) (lf 15301640259) (lf 42333143965709) (lf 42333143965709)) (lf 4058562945784431820814) (lf 14966989007) (lf 132507192058031)) (node (lf 117110136348821) (lf 99517749035156) (lf 423386199232135190) (lf 7449862207)) (node (lf 4228079639) (lf 4228341815) (lf 6510338135) (lf 3293533)) (node (lf 127005875364007) (lf 6912925767) (lf 495453140528185382) (lf 15033172003))))) (node (node (node (node (node (lf 286725) (lf 15436374118) (lf 286725) (lf 286725)) (lf 8486285992611741450374) (lf 118211393151111) (lf 9076870068535266394310)) (node (node (lf 918828891648401540) (lf 1925187) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 16040845519) (lf 1974385)) (node (lf 5838659603) (lf 34088551858214) (lf 118211661586583) (lf 67077592039486)) (node (lf 2214830097) (lf 516143) (lf 778331) (lf 3178861))) (node (node (node (lf 1089541) (lf 15436415078) (lf 1089541) (lf 1089541)) (lf 1044931881915941000) (lf 647235) (lf 925801)) (node (node (lf 7674566190327676371080) (lf 15772336214) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783081) (lf 132506252353743) (lf 9445818464107209818288)) (node (lf 14563860629) (lf 12819341499) (lf 8255152219) (lf 3326217)) (node (lf 12953329809) (lf 106115691421857) (lf 436900847076114464) (lf 100065222246416))) (node (node (node (lf 7231862348606289805445) (lf 105565330604086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064430754) (lf 7315529805) (lf 2056427)) (node (lf 14161207443) (lf 8855301943827497320616) (lf 14430150867) (lf 2056371)) (node (lf 3959660571) (lf 33538661785629) (lf 53332555767885) (lf 3195179)) (node (lf 55528894341157) (lf 680003) (lf 106993846205060452603936802) (lf 105563585773596))) (node (node (node (lf 1122313) (lf 125357211287616) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 1695823) (lf 1957999)) (node (lf 99516339626131) (lf 1482805) (lf 990910679573217476) (lf 16846266557)) (node (lf 51131384602653) (lf 7084401006900703232156) (lf 15101304989) (lf 3342663)) (node (lf 56628540203047) (lf 117111747289221) (lf 1044961022799544484) (lf 12215148598)))) (node (node (node (node (lf 286739) (lf 1925283) (lf 286739) (lf 286739)) (lf 128104447402149) (lf 1035941177349128326) (lf 9076870068535266164902)) (node (node (lf 5301739535) (lf 16107724912) (lf 5301739535) (lf 5301739535)) (lf 16040583343) (lf 1712209) (lf 508967238281003088)) (node (lf 5838921751) (lf 105015642742935) (lf 9076798002144061571222) (lf 141303419248833)) (node (lf 6509830161) (lf 105565935583406) (lf 123710025195735) (lf 3211631))) (node (node (node (lf 4630683653) (lf 100067638165556) (lf 4630683653) (lf 4630683653)) (lf 385059) (lf 1679555) (lf 132506789388457)) (node (node (lf 7674638256168252833928) (lf 15033262176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 123709085556881) (lf 1007699)) (node (lf 10805747849) (lf 12819325083) (lf 14967087323) (lf 3277083)) (node (lf 1008911880453062800) (lf 106115557105825) (lf 141302345490593) (lf 116557896908816))) (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 3984911095072614285324) (lf 62129722466349)) (node (lf 29139004465171) (lf 3691421747) (lf 14430134419) (lf 1126035161941164210)) (node (lf 120407060603027) (lf 106115557187741) (lf 12839366271999406604316) (lf 3326251)) (node (lf 99517413531813) (lf 1728707) (lf 59930162274341) (lf 117658213859356))) (node (node (node (lf 9731907719) (lf 131954281152576) (lf 9731907719) (lf 9731907719)) (lf 4228259887) (lf 6375989319) (lf 7584211023)) (node (lf 12147990677) (lf 32988906012692) (lf 990910679573102740) (lf 15906611389)) (node (lf 8117288054694580748428) (lf 4362592315) (lf 14832738461) (lf 3260747)) (node (lf 10847144907794593103878) (lf 954875284410613892) (lf 61029942616135) (lf 1597475)))) (node (node (node (node (lf 1335429) (lf 12215189558) (lf 1335429) (lf 1335429)) (lf 128104984289445) (lf 57179973926980) (lf 7047274597)) (node (node (lf 113811198713999) (lf 126458065109076) (lf 113811198713999) (lf 113811198713999)) (lf 35737416622097) (lf 6510223437) (lf 132507192107217)) (node (lf 12282159239) (lf 1107986125593821334) (lf 123709622509781) (lf 3195139)) (node (lf 53330676293661) (lf 35738356260897) (lf 123160269340878) (lf 3252619))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (lf 1417379) (lf 1794255) (lf 1925227)) (node (node (lf 1812127763) (lf 15301697636) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 1080978823360118928) (lf 679987)) (node (lf 87970997764232) (lf 9224227824150620029082) (lf 14967070875) (lf 3227941)) (node (lf 417827) (lf 1153027620231151792) (lf 9445746397716005191888) (lf 126453501706256))) (node (node (node (lf 10134560903) (lf 12214689846) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 14027432077) (lf 16175177957)) (node (lf 46731190509573) (lf 3691405331) (lf 51132995624981) (lf 2056315)) (node (lf 119857237680274) (lf 106115557138589) (lf 123709890977949) (lf 3326257)) (node (lf 125906229469349) (lf 6778626117) (lf 486444291670442020) (lf 10469859356))) (node (node (node (lf 11342520453) (lf 14362894422) (lf 11342520453) (lf 11342520453)) (lf 7449468967) (lf 7449731087) (lf 7449731119)) (node (lf 14295670933) (lf 103915996881045) (lf 51682885648406) (lf 137454792966332)) (node (lf 4228128795) (lf 4362592303) (lf 6510338139) (lf 3178845)) (node (lf 100616656707719) (lf 5839118407) (lf 495453140528414790) (lf 14228414548)))) (node (node (node (node (lf 1597575) (lf 14228455508) (lf 1597575) (lf 1597575)) (lf 1044931881915957412) (lf 57179973926920) (lf 860263)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 62125695672337) (lf 7584096337) (lf 141303419314353)) (node (lf 118209782145159) (lf 4228358203) (lf 123159866687700) (lf 3326211)) (node (lf 15100813469) (lf 292768064666468384) (lf 53332690051105) (lf 9663963152))) (node (node (node (lf 13221601413) (lf 126455917625396) (lf 13221601413) (lf 13221601413)) (lf 1532079) (lf 1053962173398220994) (lf 1007723)) (node (node (lf 12013707411) (lf 15772467302) (lf 12013707411) (lf 12013707411)) (lf 132504104607913) (lf 5704933395) (lf 2023635)) (node (lf 118757994446984) (lf 33539064504349) (lf 1810525) (lf 3227943)) (node (lf 1466531) (lf 1153027620096835744) (lf 9445746397715736690848) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 15906611405) (lf 16175177901)) (node (lf 10182981046450943836164) (lf 12550856883) (lf 50583239802900) (lf 2056379)) (node (lf 1286173) (lf 12953559197) (lf 15101305045) (lf 3350935)) (node (lf 6641602578041397330052) (lf 55531042086981) (lf 128108474179749) (lf 1376419))) (node (node (node (lf 86321394720901) (lf 15302418532) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 16040730831) (lf 132507191861423)) (node (lf 117110136283269) (lf 846776247694688404) (lf 119311441748167) (lf 8188182622)) (node (lf 423372451980984342) (lf 4228341815) (lf 6510338127) (lf 3342685)) (node (lf 127005338427527) (lf 5839052807) (lf 135805726957799) (lf 15033720928))))) (node (node (node (node (node (lf 548869) (lf 876579) (lf 548869) (lf 548869)) (lf 8486322024707295297670) (lf 127007486173319) (lf 9076870068535266394278)) (node (node (lf 918828892453707908) (lf 1597547) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 14966972559) (lf 62129856946257)) (node (lf 47832446984211) (lf 34088551858198) (lf 122609976533143) (lf 17248952545)) (node (lf 4362346525) (lf 106115691405495) (lf 6376054863) (lf 3244397))) (node (node (node (lf 1409359877) (lf 1376363) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 745551) (lf 132506789404901)) (node (node (lf 7674638247921714299016) (lf 131955757547606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 123709085573265) (lf 9445818464106941382832)) (node (lf 10805764233) (lf 12685107379) (lf 6376087635) (lf 3211535)) (node (lf 15100813457) (lf 141300197744829) (lf 53332622835744) (lf 105562780467216))) (node (node (node (lf 1105927) (lf 12214362166) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 6241755205) (lf 1941613)) (node (lf 12013756563) (lf 8855234388183685070992) (lf 14698586323) (lf 1859795)) (node (lf 6107144219) (lf 11658630518499585654812) (lf 53332555767837) (lf 3244331)) (node (lf 55528894275589) (lf 811075) (lf 15504023779) (lf 10469531676))) (node (node (node (lf 1140924423) (lf 126456722931776) (lf 1140924423) (lf 1140924423)) (lf 8707709976289488437388) (lf 5436465223) (lf 7584211047)) (node (lf 117108525670547) (lf 29140480991253) (lf 990910679573217428) (lf 17248919773)) (node (lf 51131384569877) (lf 1564735) (lf 14832804045) (lf 3162443)) (node (lf 56628003266567) (lf 125907840311429) (lf 1062975421309026468) (lf 12885426211)))) (node (node (node (node (lf 9518817198302440767492) (lf 16107044899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289447) (lf 1035945575395639430) (lf 9076870067985174806694)) (node (node (lf 9961593105863934074886) (lf 117661971955796) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040452239) (lf 6510223439) (lf 508967238281003056)) (node (lf 47832446984199) (lf 855784546461073558) (lf 9076770979996205891734) (lf 141303352131776)) (node (lf 6510092321) (lf 105015844192430) (lf 123710025162959) (lf 3285391))) (node (node (node (lf 4630814725) (lf 105565196386356) (lf 4630814725) (lf 4630814725)) (lf 483363) (lf 1794253) (lf 131957033582820)) (node (node (lf 1204243) (lf 15772418144) (lf 1204243) (lf 1204243)) (lf 132503030849681) (lf 132506252353681) (lf 1007667)) (node (lf 14563942549) (lf 16845889723) (lf 16846135515) (lf 3326235)) (node (lf 1335331) (lf 141300197728417) (lf 123709890961617) (lf 117657408552976))) (node (node (node (lf 4764917767) (lf 123157516910646) (lf 4764917767) (lf 4764917767)) (lf 4094009381) (lf 14027432133) (lf 13429734148749317144652)) (node (lf 46731190509587) (lf 3959857203) (lf 14698569875) (lf 16577781975)) (node (lf 120409073885339) (lf 12953559227) (lf 12839352759550854397980) (lf 3178801)) (node (lf 95119098552453) (lf 1859779) (lf 486445941139456068) (lf 123155772080156))) (node (node (node (lf 92918464454791) (lf 14227767363) (lf 92918464454791) (lf 92918464454791)) (lf 3288719375) (lf 7449731143) (lf 7584210991)) (node (lf 14295474325) (lf 29140413874196) (lf 1761367) (lf 140754267504860)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 8265136760400524181660) (lf 3293515)) (node (lf 100617059377319) (lf 1026932878448541828) (lf 61029942616103) (lf 1335363)))) (node (node (node (node (lf 1597573) (lf 12886278208) (lf 1597573) (lf 1597573)) (lf 128104447385737) (lf 43985163288584) (lf 7047274597)) (node (node (lf 95667176464518) (lf 14227955796) (lf 95667176464518) (lf 95667176464518)) (lf 62126769446959) (lf 7583965261) (lf 132507192107185)) (node (lf 14429642887) (lf 1107989974220062870) (lf 14564384981) (lf 3227907)) (node (lf 53330676293649) (lf 35738221944865) (lf 122610177982670) (lf 3187075))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 1925327) (lf 893035)) (node (node (lf 3025491222364862709779) (lf 15772450916) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132504104607917) (lf 1728595) (lf 67076786634802)) (node (lf 972865490509791368) (lf 1548349) (lf 14698569883) (lf 3309861)) (node (lf 811043) (lf 1153027620231151776) (lf 8302034753247350751392) (lf 15771762704))) (node (node (node (lf 11208302727) (lf 15772074038) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 14832738501) (lf 132507057823949)) (node (lf 46732801187861) (lf 12282405043) (lf 46734814781461) (lf 1007707)) (node (lf 119859250954395) (lf 12953559221) (lf 14832853205) (lf 3244349)) (node (lf 125905424130181) (lf 6778691653) (lf 486445941139210276) (lf 15771861020))) (node (node (node (lf 11342585993) (lf 15033172035) (lf 11342585993) (lf 11342585993)) (lf 4228243471) (lf 4058707078566841466894) (lf 110620845065368920025317422)) (node (lf 99516339626117) (lf 103366241173668) (lf 47834259308566) (lf 140753327849660)) (node (lf 4228128791) (lf 4362592303) (lf 6510338139) (lf 3195229)) (node (lf 127005875314855) (lf 6912860231) (lf 495453140528414758) (lf 14362001443)))) (node (node (node (node (lf 1335443) (lf 14362673238) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 57179973910536) (lf 7584161893)) (node (node (lf 44533509398543) (lf 125358687682646) (lf 44533509398543) (lf 44533509398543)) (lf 62126769446929) (lf 6510223377) (lf 9445818464107210014928)) (node (lf 963870385950048390) (lf 8254890043) (lf 1794139) (lf 3350935)) (node (lf 106113677893777) (lf 35738289045536) (lf 53332555735073) (lf 10939924496))) (node (node (node (lf 11074183301) (lf 12080472116) (lf 11074183301) (lf 11074183301)) (lf 1925295) (lf 1679437) (lf 1941739)) (node (node (lf 14161191059) (lf 131956831289446) (lf 14161191059) (lf 14161191059)) (lf 132503030800529) (lf 6107619411) (lf 2023603)) (node (lf 118757994430600) (lf 35738221977645) (lf 53332555817045) (lf 3309863)) (node (lf 1859747) (lf 1597507) (lf 9445746396616225063072) (lf 11275567132))) (node (node (node (lf 13355901063) (lf 116561118134336) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 14832738445) (lf 15906676941)) (node (lf 10537312403) (lf 12282388627) (lf 46734747664404) (lf 16846119099)) (node (lf 18143888236565) (lf 12685058221) (lf 123709890928797) (lf 3211591)) (node (lf 8412490009117514285188) (lf 46734412128261) (lf 130307497435301) (lf 12080021539))) (node (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 14027448463) (lf 131407143362735)) (node (lf 7822230220957683957892) (lf 103366241058964) (lf 122610110881991) (lf 8188182590)) (node (lf 423372451980984334) (lf 516155) (lf 6510338127) (lf 3318163)) (node (lf 127005875298439) (lf 6912794631) (lf 131407277777095) (lf 15301640227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61c462c3710735 0x23261fd84f2918f 0xc3e18786bf062d 0xbfa18bc2d70625) (w 0x13d2465c0f703a6 0x1ab438048cd8972 0x23462bd84f8919f 0xc22469c35505f1)) (q (w 0x72a46ac5f90d66 0x3c38887130e62 0x1afc364860691af 0x236e33386fe91b3) (w 0x139c32a804107dd 0x131c36d86ef09ca 0x237e05d815291bb 0x5b40b8832902b5))) (q (q (w 0x238e357830691c3 0x1ad427a48e58e02 0x1bbc36184e691cf 0x23ae166830691d3) (w 0x43427b48ed821a 0x13d2478c4b911df 0x12e408688f38b12 0x142c35e851091eb)) (q (w 0x210c32a883a8a17 0x23de35c86ee8a23 0x1da247cc0f509cd 0x186434848fb8f32) (w 0x23fe35885d291fb 0x1bf2480c6550bc1 0x241627989038d5a 0x1c02483c4b909bd)))) (q (q (q (w 0x1854454490986e6 0x1f0407a87ca9217 0x243e35f82f8921b 0xbba488c2b10489) (w 0x9cc1824913859a 0xaf41de427384ee 0x245623086f484ef 0x245e40e80f51025)) (q (w 0x1bda48cc6ab0ba5 0x1b14378491b8caa 0x210c07a889a923b 0x1d2c3bf876e923f) (w 0xc52490c2310852 0xb6c17c492383ea 0x11c423a8904924b 0x11d615e83b488e3))) (q (q (w 0x1bca493c3570de5 0x1c7c3a64929866e 0x1314273474d8462 0x24b646784f29257) (w 0xc4a497c1f5061d 0x1acc2e9493185be 0x24d61b086f29267 0x20d249bc6dd0489)) (q (w 0x243648680ed01de 0x139a49cc6670e05 0xb5c17c493b8ad6 0x24fe12a8244927b) (w 0x15b44a0c65b0ded 0x25162bc85a69287 0x3ec4a3c36105f1 0x252e0f7830e9293))))) (q (q (q (q (w 0x20ba4a6c8cf09bd 0x217a4a7c8390352 0x21824a8c8910352 0x8924a9c89d0352) (w 0x218a4aac1d5057a 0x1bca4abc19d0336 0x6ec11045ad8b5a 0x191c37b49598372)) (q (w 0x25761b9839e92b7 0x1c024afc19d026d 0x195434f49618dae 0x1af4365831492c7) (w 0x259e36d853a92cb 0x137a4b4c5610b69 0x1d2c118496b8d6a 0x25b62b289348e97))) (q (q (w 0x13d24b7c6650e05 0x1b4c18a4971919e 0x6ec0de87e512e7 0x251e16b894692eb) (w 0x25de0cd835d0779 0xe624bcc3e909d1 0xdcc182497b86e2 0xa1413e83b292fb)) (q (w 0x2606065813a92ff 0x1b324c1c0eb027d 0x1ad417649858dbe 0x26262bd84f2930f) (w 0x19dc21488fb0f19 0x262e1e8841491f7 0x63c4c6c379073d 0x26463ca8716931f)))) (q (q (q (w 0x9124c9c00f0e8e 0x1daa4cac35106be 0x2646214800f1322 0xbea4cbc2cd05d5) (w 0x16042d3499985ae 0x1bd419b839c9337 0x267e32f85e2933b 0xc124d0c6b30609)) (q (w 0xd8c12249a3859a 0xa1c04d435386a6 0x269e2c08700934b 0x1c7c38e49a986f2) (w 0x1c7e16d80c88e3b 0x136c4d5c6b10b9d 0x26be16e86cc935b 0x178236fc4cb0dbe))) (q (q (w 0x24924d8c4db07a2 0x1b54380492581ca 0xb7412249b386ce 0x26de1b989a2936b) (w 0x13724dcc6db0d99 0xbba4ddc54701ae 0xf5c43249bd8382 0x270624e85a8937f)) (q (w 0x169a4e1c2930741 0xf5c26d49c58946 0x1c6438b800e938f 0xbbc35a84dc8e2f) (w 0x27261eb883a8e33 0x21424e5c74d0f25 0x26d418949cd87ae 0xfc24dac1bb03f6)))))) (q (q (q (q (q (w 0xb5c17b49cf8086 0x274e0f9824493a3 0x8c24eac3670dfd 0x7644e849939326) (w 0x7041e885e493af 0x276e24e841493b3 0x173a3a3c7470461 0x1dac21449dd8d56)) (q (w 0xf5c31084148ed7 0x278612d82f893bf 0xb8a4a6c5711299 0x1abc48449e3818e) (w 0x279e03e817093cb 0x1c024f4c6610bc5 0x151426d49eb8d5e 0x1c4c388800e93db))) (q (q (w 0x1c4e2a385a28e23 0xc2a4f7c10109f1 0x151c3e149f186e2 0x19dc1b689ca93e7) (w 0x272e37e870104f2 0x17924fac2cd0611 0x15c428649f787d2 0x102e1e5840a93f3)) (q (w 0x207a4fdc3e909d9 0xb7c36649fd8af2 0x28060a5838c93ff 0x12c2501c1010269) (w 0x281605580a308aa 0x136a503c0650839 0x13142864a09937e 0xccc19886cc9417)))) (q (q (q (w 0x283e08084f6941b 0x168a508c18f0b45 0x7dc4104a138b02 0x285e23c85b6942b) (w 0xe6a50cc4c509d1 0xde43804a1b8306 0x174250fc589143b 0x1aac3824a218d66)) (q (w 0x1ac42fa4a238bea 0x95417b4a2589ee 0x289e12c86f10d8a 0x2482514c6670df9) (w 0xe32515c145028e 0x1422516c233046e 0x13342874a2f8b1e 0x137a518c6d30236))) (q (q (w 0x912519c3d711fe 0x1e8a1a6c34d06b2 0x26fc26f4a358942 0xb640ef82f6946f) (w 0x18418a4a39846e 0x120c3404a3b80be 0x19c43398920947b 0x290635885f8947f)) (q (w 0x812521c5c70c0d 0x1b2c4b28313050a 0x5662988158948b 0xd32523c0570279) (w 0xd361dd83bd0712 0x17d2524c1ab0b75 0x104426d4a4b8d56 0x293e32386f0949b))))) (q (q (q (q (w 0x16f2528c11912e9 0x16e2529c4a50b1e 0x28aa2aac58d0aaa 0xfcc307408b8116) (w 0xc5252ac6651457 0x4e252bc1e30202 0xbfa52cc13d0066 0x17c3074a5b81da)) (q (w 0x297e13e83ba94bb 0x1bcc530c6c505f1 0x136c26f853d0196 0xe2415b824494c7) (w 0x29961db83bd070e 0x17e2533c3fb09f1 0xe1c1224a6987e6 0xcc01a82fe94d7))) (q (q (w 0x29be332860494db 0x2252538c6550de1 0x24fa539c89b0cce 0x164305493f84fe) (w 0xbfc16c893e94eb 0x13a253bc3bd05f2 0x16244664a7981ea 0x29f636482f694f7)) (q (w 0xbea53fc4a1083d 0x1b3c3074a818d92 0x29e62628a789507 0x3a542c4530b7d) (w 0x1634285471d8e3a 0x189c367860a950f 0x171c5414a898b8e 0xe2452f83109517)))) (q (q (q (w 0x46453d88a4951b 0x7fc18a4a8f8202 0x2a4e192838c9523 0xc4254ac1db05f5) (w 0xa1418a4a978512 0x17da54cc2d7062e 0x1b4418b4a9b8b86 0xc5c54c8a92953b)) (q (w 0x27864f082fa9527 0x2a7e0098011023d 0x78c550c367061d 0x2a96333868e9547) (w 0xc3a553c3fb10cd 0x170c2fc4aa984fa 0x1bd2556c3fb1557 0xbe2557c6470daa))) (q (q (w 0x2942549c2d71526 0x15742734a518602 0xd6c1a782449563 0x29be1f98a6e9567) (w 0xeea55ac5c70c09 0x183a554c3891552 0xdc2744ab78cca 0x1bbc36085e69573)) (q (w 0x1b1431f86f09577 0xd5c1db82f914ee 0xb5c16d811e94ef 0xec12e81de957b) (w 0x16e02d89a48077 0x80a01dc1b90075 0x6f417142038376 0xb8e320868284bb))))))) (q (q (q (q (q (q (w 0xfaa206c3cb0819 0xf241f643eb8792 0xfbe1e483ee87db 0x8021f8c3c907e1) (w 0x6ec10342018376 0x8160dd8204840f 0x1a02207c3cb081d 0x18fc33146818c82)) (q (w 0x77e0dc81de8cc7 0x7820eec1b903b9 0xf244e741e18372 0x269619889e28d07) (w 0x24fa4e7c51714f1 0x190451e493f8372 0x234e07688d293c7 0x194a327c6370c9d))) (q (q (w 0x18dc32846538c6e 0x7ae0d981ea8ca3 0x130a0f6c1b303d9 0xf0c20044c3878a) (w 0x7260d881c88803 0x171233bc6390ced 0x6c40e545c58c76 0x28f630b8aac8397)) (q (w 0x289a4f8c10d13e1 0x1b444da4a2786be 0x28e61208a38936b 0x2372522c6bd1489) (w 0x161c23848dd8872 0x28fe31c8a3e88e3 0x3a46bc1b111ad 0x1c54007471b8e36)))) (q (q (q (w 0x1c563a18230801f 0x8c23a1c7450461 0x1d9c21442318e92 0x1d263b484288e8b) (w 0x10a23b3c76d0851 0x1dc421447698ede 0x130e3b984c28853 0x17123b6c7830b89)) (q (w 0x1e5c38a45c58f02 0x1d163cb87448e2b 0x1dda399c7990e65 0x1e64007476f8f32) (w 0x1d0e3cc8742801f 0x1caa3a4c7990e91 0x1e5439a472b8f2a 0x1cf63ca873c8e6b))) (q (q (w 0x8c23b0c7950ec1 0x1e3c3b342318f1e 0x1c8e3bf87228ecf 0x1dea3b1c77f0ec5) (w 0x1dfc38d47718efe 0x1da63bf87688e37 0x1cba39cc75d0e71 0x1d743a0472f8eba)) (q (w 0x1c963ae87248e83 0x1d523adc75d0eb5 0x222401147558eba 0x10ce21980228ebb) (w 0x8a1e6c3cd0045 0x1fb401143c98792 0x1dde44380228ee7 0x8a1dfc3bf0045))))) (q (q (q (q (w 0xf3c01143cb8796 0x10b62168022879f 0x8a21cc4390045 0x21f4011477b9036) (w 0x1e0643880228eff 0x8a3c1c85d0045 0x21d4011478f911a 0x1e5e42480228f2b)) (q (w 0x8a3ccc8810045 0x20cc01147ed90f2 0x1eae3d580229037 0x10f2011c7c90045) (w 0x1fc421e40218042 0x5e00b843c8f93 0x1f2200ec01d0879 0x20343ae443d901a))) (q (q (w 0x1f260de89a48ebb 0x1dda3b9c1af0ee5 0x1fbc1df47779016 0xf3e0df83ce877f) (w 0x17123b6c1b70ed9 0x1f743bd45c5836e 0x1dfe400877e8ef7 0x1e0a3c0c7f50f01)) (q (w 0x20443c747838fd2 0x1e563fc87948f1f 0x1e623cbc7e50f2d 0x1ff43f64799900a) (w 0x1fc63f0881a8fdb 0x8a3cfc79f0f55 0x26d418740238f7a 0x206e21788dc8f57)))) (q (q (q (w 0x20ce08a81110f05 0x264a424c93305d5 0xf2242ec2d1059e 0xc1a438c1150222) (w 0x182a43ac371021a 0x21f60fb88798da2 0x1aa436e82b306c9 0x18b432a86f70dde)) (q (w 0x198c13186f29103 0x13b422c86c3110f 0x22262ae88e909ce 0x23b2446c27f0591) (w 0xb3417648dd8706 0x75416d82fa91db 0x26d61bc839a934b 0x137a53cc3410741))) (q (q (w 0x3cc3bd4aad81ae 0xd044da4abf81c6 0x2b0e1fd883c9583 0x13e426083fd0e2d) (w 0x199c41e4ac589ea 0xb3443a4ac79086 0x2b2e42188591593 0xbea566c29f073d)) (q (w 0x2b4616b8acf83a6 0x2b4e428861f10b1 0x224a56ac62310a1 0x7d41e64ad78c46) (w 0x221c3774ad992ca 0x2b6e25285b4910f 0x60256ec6231075 0x604046817d0116)))))) (q (q (q (q (q (w 0x454088877a8117 0x45408887f0811b 0x1894250869282fb 0x2b861a088c695bf) (w 0x29aa571c1f70c0d 0xef41db82ab056a 0x2b961c483ba94d7 0x2b9e5358ab30556)) (q (w 0x1bfa574c3d109d5 0x1b0436a860f0cca 0x9fc14580a295d7 0x2bbe01f82f695db) (w 0x91451cca3905b2 0xef41db8a2704fe 0xec0b84af194ee 0x12ec4c8403b85fe))) (q (q (w 0x127420f4991897a 0x2bd60e085d295e7 0x136c06586b105fe 0x15c42894af789c2) (w 0x2bee4b582ec95f3 0x1bdc3798259126d 0x2bc61ab8af0926f 0xbe401f825f03bd)) (q (w 0x1bdc37986c505ee 0xb6451c82f895fb 0xad415582449473 0x2bfe1b383b2856b) (w 0x10a2580c57512c1 0x1a32581c4930932 0x1b0c2874b058c92 0x15de2bb85a2960f)))) (q (q (q (w 0x2c2631b86390d1d 0x2c2e3b487890ca5 0x137a586c44909c1 0x14fc26d4b0f8196) (w 0x2c4e29f85769623 0x1bca58ac8cf09b9 0x8c43ac4b178dba 0x15042bb43498692)) (q (w 0x2c662b887008aef 0xe0c58dc5810e05 0x15c408088e4963b 0x17d258fc5090a1e) (w 0x2c8e2e18b218cce 0x5c00e80210f05 0x1a3455786fc964b 0x2c9e3578304955f))) (q (q (w 0x2ca637a853d09b9 0x1c02595c4990b51 0x17443ff4b2d86fe 0xfba597c1b1036e) (w 0x2cc6275845b007a 0x1bfa599c2d30d6d 0x136a59ac26d04e2 0x1c0a59bc3c50782)) (q (w 0x194259cc26d04e2 0x111459dc7450f0a 0x2cea59ec637049a 0x2c9c59a4b3b8c6e) (w 0x1d3a593c26d04d6 0x934328474f8e2a 0x2d0631d85d0967f 0x2d0e136826b0615))))) (q (q (q (q (w 0x17d25a2c04f0bf1 0x24f25a3c46d08e6 0x1345a24b4986ae 0x2d2e38b8752968b) (w 0x2cfa5a6c6b3060d 0x170c2e74b4f888a 0x2d4e247876a96a3 0x21625aac35713a1)) (q (w 0x175a5abc8450e12 0x216a5acc4470896 0x1bca5adc88b0e12 0x1e2a5aec2fd0d8a) (w 0x2cfe31b8b3f0e9a 0x2d7e31e86390df9 0x2d861b686d90e01 0x2d125b1c44b0b9d))) (q (q (w 0x13142754b658b86 0x169c23586fc96cf 0x18dc5a04b698afa 0x2dae02183c89683) (w 0xc625b6c49f083d 0x743bf4b6f83f6 0xc5a5b8c0170042 0x7fc18c4b738da6)) (q (w 0x2dde1b3870096eb 0x142a5b5c1b916d5 0x2dee0808b798ae2 0x26b2592c86b1649) (w 0x2de25bec441088a 0xdd41cf4b7987e6 0x2e061cf885a96ff 0x2e0e31b863b0b9d)))) (q (q (q (w 0x19da5c2c6d90dfd 0x7ec3034b878f26 0x743ca4b898cf6 0x2e2e4528021002e) (w 0x136a5c6cb611241 0x1b7437a4b8f8976 0x27964f283069723 0x142a5c9c6650df9)) (q (w 0x115c1f74b9587e6 0x3a45cbc4e709d2 0x1b743784b998026 0x265432e86f09737) (w 0x745b54b9d848a 0x2e8600b83ee973f 0x2e8e27384e908ae 0x1da2534ca690a25))) (q (q (w 0x1daa5d2c57d0aea 0x2c425d3c57d0aea 0x14f42d14b118976 0xadc15682449753) (w 0x6f40dc82f69757 0x144c363860a975b 0x2ec622085ce975f 0x10f25d9c0e90795)) (q (w 0xf3c1e581bd1372 0x27961b989e4976b 0x182c30282890401 0x14144ba8a44976f) (w 0x2bbc17c45058602 0x291612f86f492eb 0x2dfa577c4cd0799 0x2cdc4374295852a)))))))) (q (q (q (q (q (q (q (w 0x2ee639e81ec96ff 0xfba5ddc371060d 0x2d1c2d34bbd88b2 0x2f0612482a2977f) (w 0xc123a7c74f0545 0x2f161b78bc383ca 0x17d25e3c1e90611 0x2efc5e4c46b08ce)) (q (w 0x2f2e1f98414977f 0x7aa5e6c1c105f5 0xf0420a4bcf87fe 0x15fc2d34bd18786) (w 0x2f4e12881c88aff 0x17fe2ff84830819 0x17c24085070815 0x2f5e060815a97ab))) (q (q (w 0x7b25ecc49d0b41 0x6543894bdb821e 0x2f7e35688c897bb 0xbe25f0c101061d) (w 0x12e426e4be381da 0x2f9e3858a7697cb 0x1bba2d5c5ab0b59 0x2fa632a85ad8e0e)) (q (w 0x1bba5f5c55d09d9 0x6403c4bed8caa 0x296409c813d01fe 0x1bdc12c82c697df) (w 0x2eac5724bf1877a 0x2fce532834f1566 0x1efa548c6d11521 0xf5c20d4bf581da)))) (q (q (q (w 0x163c02c840c97ef 0x29d25fcc50d0a1e 0x195c2f44a7580ae 0x2ff606b87be97f7) (w 0x2ffe18a80570275 0x1432600c6470b9d 0x1c245f94c038232 0x301e24e85a6980b)) (q (w 0x143a604c073027d 0x1032605c11912ca 0x303e2868c0d8902 0xfdc2fa4c118a1e) (w 0x160449c4c138cd2 0x45c09e4c1586f2 0x306608688cc982f 0x77a60dc61d1049))) (q (q (w 0x4fa60ec0430bba 0x77a60fc13900aa 0x1fc05641df93c2 0x308e1ae87be9843) (w 0x2482612c6610de9 0x1c04237866f0db2 0x301a613c4f30e06 0x30ae0c48c298b02)) (q (w 0x178a520ca411191 0x20aa616c65903b2 0x63c4a24c2f8c4a 0x30c62e385e2928b) (w 0x30ce07580730269 0x143a54bc28d152d 0x3943bd4c35898a 0x30de33686fc81cb))))) (q (q (q (q (w 0x11da61cc2511675 0x11c633683f508e2 0x1dea23bc7350ed5 0x157437b4c3b8992) (w 0x6ae0d58ae6987b 0x137a573c11d1869 0xf5c27049ab9356 0x170c30985d0987f)) (q (w 0x39607b80e49883 0x3de0d981b50609 0x139a621c70b0b71 0x260a622c4e50082) (w 0xb6c5b54c4780ea 0x13ac624c2ff05f2 0x313626f886e9897 0xefa27dc58909f5))) (q (q (w 0x6542d14c4f8176 0x314e2bc8bdc98a3 0x139c28b88ef10e5 0xf141e182ed0196) (w 0x3cc6274c55859a 0x26ec62a886e989f 0xf1419b835d0f8e 0x145c4c4887298ab)) (q (w 0xf141e18c4f09ce 0x27160c689c498af 0xefc03e85810f52 0x32c0cd814d02e2) (w 0x21bc4dd84df0f8e 0x31543798b5b18ae 0x14dc29c83c1078a 0x198a62ac3910a62)))) (q (q (q (w 0xb6c12f83bf03b6 0xefa62bc2f905fe 0x1c2462b80e101e2 0x20c41ab86f30dea) (w 0x14c429c842f18aa 0x315e0c485a298ab 0xf0c4784c598af6 0x146428d887310de)) (q (w 0x21dc0d48c4311e3 0x211c29a853118aa 0x21ec4aa888a9887 0x188c31280651032) (w 0xf0c20a84170c22 0x146c47c49558782 0xf0c31289da98ab 0x65446249db8782))) (q (q (w 0x231262ec34118b7 0x317e37a88c5866e 0x21ec630c6230b9d 0xf1c1e086470caa) (w 0x222c0c78c5f18c7 0x3196298853913b6 0x14e438388c50de5 0x187c2e74c678a62)) (q (w 0xbf2634c3c70782 0xd040eb883101e2 0x53c0a887c7077e 0x75417e43318662) (w 0x54c41880bb018e 0x23ba05dc15d0682 0x2f42477c3c50786 0x1f1a635c48d0c4a)))))) (q (q (q (q (q (w 0x14642db81a10176 0x1ea4477887318d6 0xe6c14f88190662 0x21ec4628373073e) (w 0x14e462f864718d2 0x319c44585310a6a 0x16da05dcc6510ee 0x21cc0c1851918d6)) (q (w 0xcc6298853511de 0x222c38384af0b75 0x60c0c587a90662 0x21dc29885350176) (w 0x310c42d884718ca 0xcc61b888ea8177 0xbfa621c8ef10e5 0xcec3e34c6583aa))) (q (q (w 0x29c055874302d2 0x1ea404780770e4e 0x10942d3848d013e 0xa4c00588830fd6) (w 0x9bc044839b0496 0xdc41cf814102fe 0x23e2c08819031e 0x2cca0a0c85b10ee)) (q (w 0x5a61e383c5063e 0x139a0a0c141108d 0x9be28c84c5189e 0x222c3838c630ddd) (w 0x21fc30e85f50cce 0xf1c1e186b90d9e 0x10962c78a16863f 0x5c041c08311c1)))) (q (q (q (w 0x1c9e44283bf02aa 0x188c36685c710f5 0x194380841b0daa 0x31c28681370ae2) (w 0x109420687270182 0x14641e083c3163e 0x143250bc31f06e2 0xca419980c10b56)) (q (w 0x285c0ce815702aa 0x55250bc31f0a32 0x2b344454b1f833a 0x16dc3d484a50316) (w 0xdc4470858f00fa 0xf3458f81550e4e 0x14643f78a17099a 0x21bc1e083c5161e))) (q (q (w 0xf0c27d426f84de 0x1d440c44fb878a 0x5041378c428e4f 0x9be42380bb10b6) (w 0xefa50bc2090c0d 0x1294599c021002e 0x5042ae826e98cf 0x31b629e8b368283)) (q (w 0x9bc0a08c6f90de 0x31b42ae886e8283 0x31b606b82ec84df 0x69409a80771031) (w 0x25564aa849f0f52 0x145c43b8c5910e5 0x105a62cc53d0a36 0x1ea41e083c3093e))))) (q (q (q (q (w 0x6a40d2806510ee 0x1f1c62c81390276 0x145c6214c598182 0x31640cd813918e3) (w 0x23bc4234c598182 0x31d6393813e98e7 0x31d263bc19b02a9 0x31dc63988730a2e)) (q (w 0x31bc6278c59077e 0x2ee42380bb0282 0x1bda62cc6cf0a1d 0xd743794c6f86ba) (w 0x222c38685ba98f3 0x106c20b8625091a 0x4042b8813500ca 0x147427b84f30352))) (q (q (w 0xf041e283c310e6 0x1f1c15e8976882f 0x276c2a38b5b1116 0x32c20b851910ee) (w 0xf144378b7f09be 0x31c440c83910782 0x23bc4958872882f 0x2dfa477c417189e)) (q (w 0x31c63e38c4f8a8e 0x21bc0d4819b10ee 0x30439383be98f7 0x31ec20b8139027e) (w 0x50442380bb11de 0xf14477886f161e 0x2ec0a088470782 0x113c23d8b328177)))) (q (q (q (w 0x146c2df85b909da 0x319a0a0c8850352 0xd5c17f44178956 0x23be4ed88768e4f) (w 0x1ada633c56b0de9 0xf1c1e28c7d8daa 0x320639a81ca98ff 0x2c9c0b4824b0691)) (q (w 0x4da0b4c39f0736 0xc607581710062 0x16f2344c6890e05 0x12042874c83894e) (w 0x12042c94c858a1a 0x32262868c878a1e 0x13a2645c0770269 0x4fa646c4e708ae))) (q (q (w 0x32462768c8f806e 0x13b220bc885082d 0x17c2864c938ab6 0x14d40ad4c958a12) (w 0x326622c8662992f 0x55264dc4050a15 0x7264ec0190aca 0x19542f14c9f88f6)) (q (w 0x328e1f685e49943 0xfba652c05d0a1d 0x72653c6550cb6 0x16fc29a847b0956) (w 0x1c41114ca98b72 0x32b61a082ec9957 0x145c657c0ef1275 0x2c3c09b4cb1898a))))))) (q (q (q (q (q (q (w 0x552659c3c1078a 0x276c5ad4cb58a6a 0x32e616686b6996f 0x31da65dc3c7078a) (w 0x3d447c81390a62 0x32da63bc4c50a2e 0x276c4454cb7811e 0x32de65b8846997b)) (q (w 0x1bc4377832902b1 0x32c44ed888b18c6 0x31dc4188cbb0daa 0x1bda0acc1170032) (w 0x151c3e3835d18c6 0x276c4458b370a7a 0x216a0acc15910de 0x1bca047c159011e))) (q (q (w 0x23c05d41598d86 0x211c6218cb7108e 0x2cde24f87a8811f 0x310e379832902a5) (w 0x16fc2dc8459193d 0x31a443d4c638dde 0x1fac0b44c698cbe 0x32520b4c3731106)) (q (w 0x1bca63bc6b90d86 0x1c1c6544c9f82d6 0x2a1654286f69953 0x222c37a864718d1) (w 0x159419483331952 0x32d458f815b003a 0x6444285350b1e 0x2c84445415b8a32)))) (q (q (q (w 0xf0c58f8c9d1952 0x187400c83c7110a 0x1464285840910fe 0x6a42dc4333822e) (w 0xc7c64a45358e16 0x56c19985370a62 0x2ec63988730a32 0x21ca047c08f10ee)) (q (w 0x2ee080811709f6 0x56e29e855f16fd 0x211a18fc2bd0d51 0x75417d433391e2) (w 0x2c7e0ea8ca091e3 0x2062590c0cb120d 0x1c1c2df4b1f963e 0x105e00e841698d3))) (q (q (w 0x20640ea8b0f05f5 0xf041e288f910de 0x2c7c36386c90666 0x32763168818963f) (w 0x13340644b1f963e 0x32a608980e105b6 0x108c39c878b0ca1 0x174c2e782510392)) (q (w 0x1c58f887b0c46 0x1a1417283c70782 0x2cce00e8b32963f 0x105a5cdc6551735) (w 0x2c7a20bc4a5110a 0x2214599426f84de 0x2cce08b8c9a963f 0x171c2f24c9b8b1e))))) (q (q (q (q (w 0x259e2c68966996b 0x1943d481a7027d 0xf0c5e8841b0942 0x222c19986250782) (w 0x1c2c493426f84de 0xf041e1841a996f 0x330615d83bc997f 0x313606580f51899)) (q (w 0x9be1e083c504de 0x21bc1e083c5161d 0x12ac2b18c689987 0x12bc63a8084998b) (w 0x3314634816f04c2 0x35c3e3819d02da 0xf145bf84df0a7a 0x21bc418808f0782))) (q (q (w 0x31d6199826f1986 0x331e2c6858f163d 0x16dc2b884f310e6 0x31ae1e283c318d6) (w 0x2043d4829f12f5 0x5b40b7833718d6 0x14f406b87c7033a 0xf041e28b7f09be)) (q (w 0x330c4378831011e 0x222c423833304de 0xd740b74c7598ea 0x31d442d8cc3011e) (w 0xf14556415b82b6 0x68c0ad4cc38782 0x31d442d8cc30f8e 0x56e137883110de)))) (q (q (q (w 0x13b40b6845b18d5 0x56c2af808f01de 0xa7c4ae416d8666 0x6840d187a910b6) (w 0x5b6423816d0306 0x15c42c684f310e5 0xf0c65d86d50a76 0x105c263808f078a)) (q (w 0x674662855f18d2 0x211c199826f1062 0x5b60ad816d1116 0x131c0d48c630281) (w 0xbb406584ed1562 0xb3444286f3066e 0x2b8442d41418daa 0x50665d8141082f))) (q (q (w 0xccc0a0870b082d 0x20c40b687c702b6 0x56c2ae884704de 0x139436186ee8283) (w 0x1a420adc44f08a6 0xefa0b6c29f0942 0x246a137c0f301c6 0x1d5a199c53d06c2)) (q (w 0x1fac3a744178e56 0xcdc1cd472b9106 0x1d5e0a088ee8e9f 0x3274441c1c10bd1) (w 0x13a441880cb1226 0x131428b8847139e 0x318e33e86a091df 0x2d6c5388ab3055a)))))) (q (q (q (q (q (w 0xb3463f8c5d10b6 0x50443b88850fde 0x31a6423888b0caa 0x25542b88c5110b5) (w 0x32a421980bb0a16 0x23c3f78c691062 0x29e205dc14110ee 0xa4c5ad8831032a)) (q (w 0xefc351869f1952 0x2ec202848308f2 0x23bc1f484e3193a 0x50443b808f0caa) (w 0x145c2b587c70a7a 0x155c58f87571116 0x1c9403540bb8ace 0x94424f86510f16))) (q (q (w 0x173c65f85d317a2 0xf0400580070c46 0x50443b8423078e 0x2ee3ab80bb10f6) (w 0x2ee05d8c7310e5 0xefa211c0f312f1 0x168a271c07100ea 0x103428447258af6)) (q (w 0x2ec26d886e8eaf 0x2ee1e083c50a7a 0x23be0cd80ed02dd 0x191c1e383c118c1) (w 0x2ec63f86f492ab 0x25e64aa8847059a 0x65c628c2490e55 0x9a41cd839905d6)))) (q (q (q (w 0x32ec3e386d906a6 0x21dc44287ef18da 0xdcc34282cd0282 0x31864bc8337108e) (w 0x131427380cb05d9 0xcdc630886f0a2e 0x31cc43980bb12f2 0x1bba4bcc847059a)) (q (w 0x1a144bc8b5b18fe 0x255442382cd0176 0x25560a08877197a 0x5bc0b4c18302d1) (w 0x23c0ae836101da 0x211c4aa88310176 0x21dc2688c4e92f3 0x145c4954c4f8282))) (q (q (w 0x23bc42d492b81ea 0x2ec047836112f2 0x21bc63889551062 0x21cc4aa88311256) (w 0x50443b80bb18e6 0x5a45ad48ef90f6 0x32c1b0833302de 0x2dfc62784df0f8e)) (q (w 0xf14172892b10de 0x21cc05d808f0782 0x211c44588ef18e6 0xe641358c50811f) (w 0x317c1b989b7032e 0x1b6419b8b5b05d6 0x32ec63f86f50dde 0x21dc0478831059a))))) (q (q (q (q (w 0x195405d88470282 0x21dc4ed88ef1116 0x132c286408f8282 0xefc0eb88188177) (w 0x1b1c26684050bca 0x1b4c08c850d0a16 0x19544454141811e 0x1b1c2f0816993b6)) (q (w 0x331c24088770a1e 0x23c36981190282 0x1f1c0cc87a88283 0xf0c20a8713093e) (w 0x24fa199c1830782 0x88c18a830f05ba 0x21fc40c81f70442 0x211e04788850c3a))) (q (q (w 0x21ba477c3331965 0x14b443b88ef09ca 0x132c2868571198e 0x4644238141163e) (w 0x13920a0c08f0da6 0x137a477c4c50ace 0xf041e289559302 0x4640a088ef10de)) (q (w 0xb7c18a4141811e 0x20640fb84e312f3 0x32fc4c0c61d10fe 0x19404781190da6) (w 0x26064c0808e96b7 0x133418a81f717f1 0x46436984e305be 0x2d6c0a04b7f811e)))) (q (q (q (w 0xf141e189888283 0x313e2c484f296b7 0x5044398c518786 0xf146264141878a) (w 0x1b4443f4c4d8782 0x31860fb822098bf 0x25525ffc11517fd 0xf041e28cbf00ca)) (q (w 0x31a6314881892ab 0x23c08c861112a9 0x14b42408b1e98d7 0x23bc272850f0a1a) (w 0x23c08c86d3098a 0x31c664e888a91df 0x5044778c6b10dd 0x132403a8ad891df))) (q (q (w 0x23c3f784e90276 0x2f4425087a898d7 0x4f44ed8877034e 0x21bc63580e309c6) (w 0x31c4308881912aa 0x23bc4398a0f0282 0x21ca0a0c3c50786 0x23be080811909ee)) (q (w 0x23c4aac3c50786 0x1bd4323869293b7 0x31ae08084fa941f 0x32c09a4c7190e6) (w 0x211e4c0884698e7 0x21da4c0c3c518a1 0x2604439851902d2 0x31a42e381410bc2))))))))) (q (q (q (q (q (q (q (q (w 0x31ec1b38b8082d3 0x23c09a830f0306 0x1c1c48d4b8189a2 0x31a6369831898a3) (w 0x1c8e03587230e7d 0x2c00380a103d6 0x9d45c0808f0602 0x17d45e880cb03c6)) (q (w 0x32fc03284df0bf2 0xf1c1e083c50786 0x2ddc1874c758c3a 0x21dc5ad887298f7) (w 0x21bc63fc51b0a2e 0x21fc4ed814118ea 0x78c2fc414182d2 0xb9e17386b682d3))) (q (q (w 0x21cc64ec5171431 0x60c5d44cb396b6 0x16409e84e51977 0x143c2b88cb304de) (w 0x1b4c28b84c50a1a 0x2d6c439808f0232 0x32f60328cbe9967 0x20640fb8aab10fd)) (q (w 0x78c311808f0786 0x86c1498b809987 0x137c2e980cb0382 0x206418a82df09c6) (w 0xf1c1e083c51986 0x32cc311886f011e 0x21cc04781190da6 0x2d6e0a0887b16b6)))) (q (q (q (w 0x2e060a0862310f5 0x29e465f80a117a1 0x67442d87a90f8e 0x21dc0c181a9034e) (w 0x1b2c18947a996b6 0x19458781349967 0x188c65f87a913b6 0xf041e2851b10de)) (q (w 0x1ea45bf813c93b7 0x21dc08c8b811032 0x32f2587c08f16b6 0x15742724cbd9702) (w 0x32f43d4813c9987 0x2c3c4398c6b1702 0x21ec5ad887713b6 0x2f342e947a98282))) (q (q (w 0x21ec1e383c1189a 0x1ea441882d70282 0x7dc18a4141811e 0x276e07a82fa8f53) (w 0x2ac20a0cb810281 0x4e40d48a930d7a 0x3d44ed804310e2 0x23c16b81410fde)) (q (w 0xdc020813a961f 0x69c5bf807896b7 0x4645ad813b0272 0x1f1a5bfc08f0282) (w 0x6a40ce885b1582 0x464418813d0306 0x1646054b81811e 0x164a5e6c6d300ae))))) (q (q (q (q (w 0xa4c1cc4c4d885e 0x1b4c5054c6b86ce 0x187462f88469417 0x2b02423c08f0c22) (w 0x313c4394c5f830e 0xf0c62f87c71962 0x2c3c4188c4f878a 0x1b4c4394b0f98fe)) (q (w 0x20c407a8a931312 0xf0c5878877189e 0x2c3e1c8808f078a 0x2c7a627c0f51691) (w 0x139c64684810aae 0x145c262850d0a1e 0x21da58fc08f0da6 0x2e045e881a5166e))) (q (q (w 0x2c7c1378bcd027a 0x313c4c088730a2e 0x211c0478b0f10b6 0x2062137c08f12aa) (w 0x216e01b804318c2 0xc3c16e828d0489 0x1fbc0fb81d1062a 0x4d24aac08f110a)) (q (w 0x2f44065859b0666 0x32fc03284df09b6 0x9bc43783c1078a 0x14f437a4333908e) (w 0xb7c2718220908f 0x7dc303831512aa 0x5043f788711032 0x216c2e3808f0da2)))) (q (q (q (w 0xcca271c141011e 0x23c1e283c311de 0x75407082fa8667 0x88430e816890b7) (w 0xf1c1e180370086 0x138c43f88190282 0x5a44388c7482d3 0x23c3f784e310fe)) (q (w 0x5a6137886f0282 0x19ac0f584a10e45 0x32fc2fa85f917a2 0x18b4314888b10fe) (w 0xf1c00580070786 0x5a4308808f0602 0x2dfc63840079032 0xfc4020801116b6))) (q (q (w 0x2e0a0826f000e 0x1043418999011d 0x504137800707e2 0x1f1c0ce813482d3) (w 0x20c427d8aad0202 0x2c28c887302d2 0xdc43783c1078a 0x9bc00383f10082)) (q (w 0xccc43b40078282 0x9443284007800e 0x5060ea89988017 0x1e020b4c8e70611) (w 0x226400e80170042 0x384078878084df 0x14342048aee8667 0x1e021f8c6cf0a16)))))) (q (q (q (q (q (w 0x264a271c0df01d6 0x2f1418483690162 0xa0c34044fb860a 0x75416c82f68d07) (w 0x1f1e15289108e47 0xd4c33d82a90d41 0x1b4418848778dee 0x23be25c84f69117)) (q (w 0x181c30486cf0815 0x112c29084289223 0x260636889ae92ab 0x264e1be83811241) (w 0x96c4d7c04303b9 0xd843e24aad8bc2 0x17e413a81ea95df 0x171c43e4b0f8bea))) (q (q (w 0x8c43ac8346963f 0x304a59bc279063a 0x1c2437b4b7f8c36 0xd4c5c84b8186ba) (w 0x36438e4b91848a 0x3a438f4bd181a2 0x132c4b3471f8992 0x189445f49678aa6)) (q (w 0xc941224c138c3a 0x318637986ef04c6 0x31c601f80330435 0x169a42ec85d05d9) (w 0x142a63ac49f031a 0x32f608c8c7f8a32 0x1d1a58fc629163d 0x14427b4c819902)))) (q (q (q (w 0x1f6a65fc10f0612 0x19da662c79d00ee 0x2c043a488c90f1a 0x123c1bc88cf0e06) (w 0x8b46038945092a 0x8b62bd88070fd6 0xde40a4809f02fd 0x664396879d131a)) (q (w 0x119c22187bb0ece 0x25142d187131626 0x8bc00684b909e6 0x27e2bd88070fd6) (w 0x1cb62c4837912e1 0x18543ed81410ffd 0x33260788a94998f 0x6dc0d983fb0bf1))) (q (q (w 0x333608c850e9997 0x200c667c6670bed 0x334e2c7840c99a3 0x13a457380fd0ee5) (w 0x2b3a66ac6d31732 0x4744914acf81fa 0x335e1eb85d29247 0x184466cc1b70362)) (q (w 0x336c62787f299b7 0x33765aa81d50ffe 0x1fcc1e889cf0fed 0x200c66c85d31996) (w 0x6c4316862b0ffe 0x203a66fc611036e 0x1eec0ca8cdf1852 0x33743f382d71292))))) (q (q (q (q (w 0x1ffc3148cd09293 0x203c4a487f319b6 0x18440db81b319be 0x33743ed49498fb6) (w 0x131428a8cd499bb 0xf443f987f707e6 0x174c66c8a3d0bf2 0x18b431587ff1006)) (q (w 0x18440db81b10366 0x33424a4c9490ff6 0x203c30881b70366 0x33560788ad099a3) (w 0x252418a86d119a1 0x3843b981f5022a 0x25263ed8cd505ae 0xcdc668c1871369))) (q (q (w 0x251c17c87bb19bf 0x33743f382d71292 0x45408887729293 0x2cbe3238b2e99bb) (w 0x18545f2853d0dea 0x88417a81d50ffe 0x1fcc3b981f500e2 0x32c07a80e101e2)) (q (w 0x1b4c3fb86b91292 0x1fda4a4c6d11006 0x200c66386d31996 0x33724a4c9490da2) (w 0xe1c5494cc799aa 0x6bc4cc81cd048a 0x331c18b8a991012 0x3c43b94cd59292)))) (q (q (q (w 0xc540fa8cd501c2 0x252616b8949198e 0xe6a663cccf101d 0x7ec5214cd5830e) (w 0x25264a487da9487 0x4f2481c90309e9 0x15744954ce1979a 0x6d40d9897c99c7)) (q (w 0x339e36582fa99cb 0x33a62b086630de1 0x33ae00e80210ee5 0x7644f44ced802e) (w 0x33c631487da99df 0x3dc4a483830fc5 0x1bd24a4c9490fc6 0x1c246634cf3866e))) (q (q (w 0x130a663c1b70366 0xe0c07b44c38ece 0xfb267bc7e319eb 0x6cc6674cf988b2) (w 0x4042894ccf836e 0x6cc086830899f7 0x11e44884cfd836a 0xd2c3914cff8c12)) (q (w 0x340e29184c29a03 0x341630384830815 0x454683c0710269 0x1d416f87729a13) (w 0x7dc6848135062a 0x4044684d0b8da2 0x13bc1f9840f1a16 0x18ac111440f9a12))))))) (q (q (q (q (q (q (w 0x187466548d1857a 0x342e68587da9997 0x3362686c2dd0621 0xd041754d0f8c46) (w 0x6743f38d118f76 0x1f7c0d881b50352 0x343c3ff4d139292 0x1eea68ac70717da)) (q (w 0x14f42b284dd01ae 0xbba68bc9490fbe 0x1f7c0da81b101ae 0xd741db4d199292) (w 0xd9c1bc87e70e16 0x1d1433685870e06 0x1494223854d0eea 0x201c3f584dd09be))) (q (q (w 0x34544078d130b32 0x6d435b86d51a2e 0x34643dd84b9036e 0x118413286629a2b) (w 0x6d449482ea9a37 0x34764a487df0362 0x2c7c2e386291a09 0x200c3ff81f70da2)) (q (w 0x1f6c6848ccb1a1e 0x1c2c3f389b70fc6 0x345c68a80cb1a3a 0x1b5427781b31a26) (w 0x1f7c0db81b50d6e 0x1ffa689c4b91292 0x343c2078803163e 0x147409c440f9996)))) (q (q (q (w 0x1f8c18481011997 0x13bc0da81b3081e 0x103e3ed87fb09a2 0x103a595c5451655) (w 0x27c3f3440f9a26 0xbba04fc1830336 0x25243ef81b1036a 0x103c68bc0cb1a2b)) (q (w 0x1fec4dd87bb013e 0x25243ef84b91a26 0x103e2bd85a0813f 0x15943794d13893a) (w 0xbac06b83370f76 0x1f7c0d881b505de 0x15ac3dd4d1d9292 0x347e19b83410de6))) (q (q (w 0xeea690c6c309d5 0x347c3ef4d23834a 0x5645584d1f9292 0x1eea0acc51b0aba) (w 0x60c0cd85a302ce 0xcdc40481af14ca 0x191c2ea87fe94cb 0x13ac37b891b07a2)) (q (w 0x347c3dd86c30ad6 0x15e453287e70682 0x25243ef81b70362 0x32c04f87f3066e) (w 0x1c041ca8c068bab 0x1fcc68f86d50af2 0x105c06e4a65813e 0x8a40068005068e))))) (q (q (q (q (w 0x5843924005845e 0x2994114c00502ce 0xbbc04f85d5101e 0x1f7c0d881b505d6) (w 0x8be67e87e31292 0x14d420bc47b0b7d 0x1f9c00e85d58352 0x1eec661834108b2)) (q (w 0x38c36186db0ee6 0x30f437980f301de 0x1f7c404833702b2 0x29962ae851b1292) (w 0x6d411787fb05d6 0x1f7c04f87f30362 0x1d466e422f9292 0x3454065813f0272))) (q (q (w 0x337604f87f30a36 0x1f6c66e819d1a21 0x6c40da870b0fce 0x33f43f189490fbe) (w 0x63c116422f845e 0x8a2116c22f0ff6 0x1b5c35b409f813e 0x3376221854e8453)) (q (w 0x3454175822d013d 0x6c40da822f0ff6 0x262204fc9490fbe 0x8b65b484670d5a) (w 0x169a117c6d11485 0x29544814b69891a 0xc4408086c909f2 0x29562bc86d1061e)))) (q (q (q (w 0x1d409389790ee5 0x1b440fb82231956 0x198a67ec2bd0c56 0x7dc206425984b2) (w 0xc46754d118902 0x20242b2819d0b1a 0x4fa675c09f0fee 0x20246764d1f80ea)) (q (w 0x333e30c8cce99db 0x40408c83090fc5 0x27c3fb81b50366 0x163c5428cea9a4b) (w 0x1eec2868565033a 0x347406b86b90d86 0x27c3fb8a650fe6 0x6c4175833705de))) (q (q (w 0x29960da89490fbe 0x19b422384d91a05 0x1bf42d084150d6e 0x1434287857107e6) (w 0x6d435c86c30daa 0x201c3f581b7001a 0x1274312809f0fee 0x4dc1f98a06801b)) (q (w 0x16a42b881830a16 0x34379853d0b42 0xcdc53287fb093a 0x349417782eb0196) (w 0x27c3fb81b1036a 0x3631289490fbe 0x100c46c83890d01 0x7dc6058315061e)))))) (q (q (q (q (q (w 0x203a3f5c1190da6 0x11f41714807801a 0x1974503c6a10d52 0x6bc1c48387048a) (w 0x7bc5594ceb9012 0xaf467583b5061e 0x201c3ed8809035e 0x33ac67e87da99d7)) (q (w 0x201c40481af17e6 0x143c240802097e7 0x32342ab877307e2 0x1c403a84c509ce) (w 0x32c06b813b0fe6 0xaf44bb87bb1226 0x20240d786cf0fb6 0x1fdc4a487df0362))) (q (q (w 0x2fcc3f18807013e 0xf4430e8b6c99d7 0x1314274879d0ff6 0x1fcc03280770352) (w 0x32c06b813b0272 0x27c3fb89490fbe 0x25dc3dd8ceb1006 0x6c44898807057a)) (q (w 0x2fcc3f189490fbe 0x32c09c48078fb6 0x13344fc4b6d9a2a 0x2f3403a877318ea) (w 0x6643ce87db0276 0xd043fd87bb16da 0x345406582eb14ca 0x25243ef81b1036a)))) (q (q (q (w 0x1fdc07b87e30da6 0xde440387e7013e 0x14323cec8070fce 0x34943ce48079966) (w 0x299602183ec8f3b 0x1bdc2f185e10ada 0x91436e898096db 0x19943028a4309fa)) (q (w 0x2db432386610d1a 0x1b4c66788030b8e 0x343c3ff8809035e 0xcdc28c87fb093a) (w 0xbbc06b87bb05d6 0x1fcc0d881b50c4a 0x27c3fb879d0a2e 0xee227ec9490fbe))) (q (q (w 0xa4c1c987e70336 0x2db21c9c367066e 0x191c37889818d82 0x1f8c07b83930d26) (w 0x35c19b87bb09fa 0x6c40da82ef05d6 0x145c3f98d0f0ffe 0x189428c87fb093a)) (q (w 0x1f7c3ce809f0fee 0x29c21c9c80f1292 0x1eec17583371302 0xe4c32a8d1501ae) (w 0x145c3f98d0f0ffe 0x1fdc0d881b50f3a 0xe4e4a487df013e 0x13f632d84ab0d51))))) (q (q (q (q (w 0x1fcc6878cf10ffd 0x27c3fb800d0a2e 0x200a006c393101e 0x36407800d199e) (w 0x2b623cec5611509 0x2cbc3784981899a 0x143419b86c314e2 0x6c40da8d2505d6)) (q (w 0x25243ef809f0fee 0x290e00683930c22 0x3494542cb950bf1 0x6cc52186cf1006) (w 0x184404f87f7036e 0xd745384a438726 0x343c06b87ff0f76 0x1f8c6728d150fce))) (q (q (w 0x25243ef86b90da6 0x2b66006809f0fee 0x2e6c0cd8bab0771 0x35c19b87ff0f76) (w 0xbbc1758d0f06ce 0x6d467287e701ee 0x1f7c0d88809035e 0x145c3f9800d1292)) (q (w 0x3de04f87f71486 0x189c3618a691005 0x343c19b87ff14e2 0x3dc3f1811905d6) (w 0x6dc0d881b50366 0xe4c30889490fbe 0x145c3f98ad9001a 0x3de521809f0fee)))) (q (q (q (w 0x18443168cd90ffd 0x69c25785bc835f 0x131428a8ab09013 0x63c5d4891a9487) (w 0x32c43f98d0f0ffe 0x25243ef83410f76 0x15c4006809f0fee 0x1f6a534c33701ee)) (q (w 0x6be0068393035e 0x140b381610b45 0x3dc2b88a69035e 0x1f7c0d882eb05de) (w 0x1f9a002c1b51292 0x60c0d48337136a 0x196c25585bf0dee 0x163c2c68ced0ac2))) (q (q (w 0x3dc00287fb0a32 0x1604f87f7001a 0x200c67a8d0b0fc5 0x1eec692819b199e) (w 0x346417780cb0e1e 0x1f7c0d881b5101e 0x1bd2006c0051292 0x6d429e84d518fa)) (q (w 0x331409a40f7836e 0x34945098183032e 0xcdc07b80cb0ff6 0x19540da81b105d6) (w 0x1f9c68a8d0f0ffe 0x344a487df0e12 0x145c3f980050a32 0x331a006c09f0fee)))))))) (q (q (q (q (q (q (q (w 0x203c3f588030c32 0x1404f87f70e12 0x46464240f7801a 0x139c646855719da) (w 0x1fdc26286d3001a 0xeac18741af813e 0x345c0d741b1827a 0x1ffc3148802835f)) (q (w 0x6bc3f98cdb198e 0x33dc07b8611000a 0x14346888314800b 0x1dcc2668a3105be) (w 0x1b4c09d8bcd00ea 0x6cc692897d0fc6 0x3404f87f7036a 0x345406580050fce))) (q (q (w 0xf1c2e240058fb6 0x27e1e3876c801b 0xcca07bc68b169d 0x185455541af81ea) (w 0x6d630a8b648367 0x2b9a0adc45102b5 0x1b4c49141b78da6 0xe4e31b89548667)) (q (w 0x2c8a1e3c5571035 0x1a2c59e45c58c26 0x1db63698c0a8d17 0x2c2a14ac18b0529) (w 0x1c2c0d547738c6e 0x1eee35c8aea8357 0x21da238c58708e1 0x10d42ca47db8c56)))) (q (q (q (w 0x1aec30645918b22 0xb6c42d45958c12 0x18362648b988c13 0x11c23efc44316f9) (w 0x7345aa44718922 0x14fc2a284288fc7 0x1fae0108b9e8fcf 0x3ec1b08a611269)) (q (w 0xb9c26f47f38ad6 0x12459d89910dae 0x106c22282510052 0x174c2e281b3082a) (w 0x1430a85c30b9e 0x1fde68d817085cf 0x1f123fdc1c705dd 0x116437b47ff8aca))) (q (q (w 0x203e22b8a649007 0x271c26f8bd10fcd 0x19bc3a5481b800a 0xb4416786fd0e36) (w 0x192c2e682ef0d5e 0x1cac5a5485b800a 0x17da395c0050546 0x21de138826d1342)) (q (w 0x170c491c3fb0be9 0x105425b8ae8926b 0x22dc5b8494989e6 0x19741af86f692ab) (w 0x1c40fa822086bf 0x6400880fe9343 0x13de1fd84f694d3 0xf54555c6490b9d))))) (q (q (q (q (w 0x3f45d94ad98d62 0x1c4439480da95cf 0x3c46044ae9800a 0x44c070813895d7) (w 0x3d40ef89da9617 0x146c0d4813e83bf 0x3d40e987269647 0x189431188b88e4f)) (q (w 0x127424f87b8965f 0x6345a5c5a9167b 0x312c03b853d0f3e 0xb6c3658cab0446) (w 0x2d3e15280f505f2 0x694625853d1695 0x1b2c4bf81f10306 0x29724bfc0f505f2))) (q (q (w 0x4d41d9811f051a 0xfbc22c86f494bb 0x284c29e84eb16db 0x85c3178a5d0306) (w 0x1c9c152897f169e 0x1afc49e8c650a2e 0xb6c36586c90d8a 0x3d41ab82ff05f2)) (q (w 0x13ac29e840e92ff 0x229446183ef093a 0x1c9c4bf82450862 0xb643658bad18ca) (w 0xd5c17f81cd05f2 0x1c24207c51701ea 0x284e29e8a1292ff 0x25fc13b8183124e)))) (q (q (q (w 0xd5c17c86c5081e 0xe0c4b8440f81ea 0x213c4bfc10d0b12 0x145c44e80f5127a) (w 0x4a4187440f881e 0x103a52ec38903de 0xd5c17c440f86ae 0xbe43658b96969f)) (q (w 0x1c9c1ab80f518ca 0x6343cd440f881e 0x2c2e747278312 0x1e7a005c6b10ba6) (w 0x1edc00e80170042 0x105e20b85b896e3 0x16825bec5650de9 0x1a42291c5230a4e))) (q (q (w 0x30da5ccc26b04ea 0x14546614b9f8d5a 0x1a4412687729753 0x26943064bb38d1a) (w 0x18428549a581d2 0x1642854bf380ba 0x163c2864c0980aa 0x1b4c518811b081a)) (q (w 0x192c4904c0b8032 0x142e985d10892 0x1b5c2c186fc8893 0x31f647186fe986f) (w 0x5a662c6230829 0x1bba663c4ad094e 0x168a667c8870cc2 0x272a66cc5a70886)))))) (q (q (q (q (q (w 0x1451f49cb800a 0x1c460028710947f 0x2642007c005001d 0x1438e4991800a) (w 0x1c5e00287168e3b 0x1d2a38dc0050e35 0x14045474b800a 0x1d36002874c8117)) (q (w 0x1c523a3c0050e8d 0x143a14715800a 0x8c600282308e87 0x2e32562c0051589) (w 0x144904b8d800a 0xd2600283489243 0x309a59fc005167d 0x1427d4c27800a))) (q (q (w 0x2cde0028b3689f7 0x21724c9c0051325 0x145e8485d800a 0x160028c8097a3) (w 0x320603881f50445 0x336e3368671117d 0x1cfe38d873f03d9 0x3396428861510a5)) (q (w 0x3374675c7670ef1 0x33c6296859299db 0xe6a67ac50f0902 0x33f61bc8cf7831e) (w 0x181a681c8d90629 0x342e2e381f70c52 0x86a687c0770435 0x2f442144d1183c6)))) (q (q (q (w 0xc540f782449a2b 0x345e35c86c50dba 0x7aa68cc71b0e6d 0x1a4268dc7470e7a) (w 0x15e43814d1d893a 0x349e038813c9a4b 0x8400b801d0fd9 0x1c742144d29915e)) (q (w 0x1b4c08d850c9a57 0x115c4014d2d899a 0x1bdc36d856e9007 0xd410e4d2f8de2) (w 0x1b143774d318446 0x6a428c85be9a67 0x99413181709a6b 0x274e0dd89d284cb))) (q (q (w 0x4641894d378b2a 0x282a69cc6cb0d7a 0x10342854a0b8232 0xac46b4d3b87e2) (w 0x1a3246bc2eb05da 0x34f633686fd08d2 0x161e2c383f509e5 0xfec1fe8bd1013d)) (q (w 0x8cc11e8364813f 0x7e4204860a9a7f 0x2c45744d418d9e 0x350e138867695d3) (w 0x34aa636c34118d9 0x10409f4d4587a6 0x1ea201bc3ed006e 0x7dc30747a98da2))))) (q (q (q (q (w 0x3526100860e9a8f 0x230c6a5c2bd1051 0x18fc32286f09a9b 0x178453285e29a9f) (w 0xea41d18d4e9aa3 0x18fc2188d508747 0x78c3034d518c86 0x35363128d4c9aa7)) (q (w 0x230a6aac6d11a15 0x102a160c7b70582 0x17a445b4d5780b2 0x2f2e1e88bca9ab3) (w 0x285a571c6d115c5 0x285e3218641042a 0x356e30380610c09 0x13a45b58a17183a))) (q (q (w 0xbe435f86cb05b6 0x190c320823905fe 0x190c3208d5a983b 0x7fc51d860e9abb) (w 0x20a26afc6430c82 0x2fc3ae4d61841e 0x35960fb88289ac7 0x4fc50b85011a91)) (q (w 0x190407882ff026a 0x29b65368643047e 0xc526a4cd51116d 0x1c44144d678232) (w 0x23ac42b4d69827a 0x4f405c813e9ad7 0x44408a875c9adb 0x35c618888569adf)))) (q (q (q (w 0x35b409e81170eb9 0x2e565ca85fa9ae7 0x4fa6bac3571a9d 0x128447e4d7781e6) (w 0x10dc15d8b710526 0x230c33384310876 0xb026bcc829057a 0x1bba160c49d093e)) (q (w 0x27ba6bdc5a10a7a 0x183c4f7c31907e6 0x319c3eb4d7d8da2 0x190c31f85e09aff) (w 0x18fc32286ee9b03 0x178c4d785e09b07 0x361e10485e29b0b 0x128420a83f30b2a))) (q (q (w 0x18fc3208d8107a2 0x2dc46bc88bd0c86 0x10c421d84370576 0x1b3c08688a49b03) (w 0x32726c4c2cd0612 0xf4442d88990196 0x277c37d806700d2 0xfcc205841d082a)) (q (w 0xb341828d890c0a 0x78c0fb81f910ae 0x35e445e88850c6a 0x1a4c34886410c86) (w 0xa4c15d8b710942 0x230c6a68d8112aa 0x10dc218843b1a96 0x440f0822090b7))))))) (q (q (q (q (q (q (w 0x216c2ca891100b2 0x190c21b86410472 0x35346c08d79117a 0x20a46a588c305ca) (w 0x3276075813490b7 0x352e3ae8d6f1261 0x105406585cd05dd 0x183c08083f3026a)) (q (w 0x190c3208d890612 0x59c2d04d81859a 0xc1c69486fb166e 0x4d41db81010e16) (w 0x244c17580cb066e 0x13d259bc2cd0722 0x22942608583020e 0x1cec367800f0e92))) (q (q (w 0x19c1f981ed0c1e 0x71c2e6841f198a 0x19bc3368d81166e 0x10ec21b84310c82) (w 0x22f444286430c6a 0x19e32586490942 0x34a437b853d0b51 0x60c0d483b1075a)) (q (w 0x864107863f00ce 0x2dc425086930d22 0x230c14986110576 0x20a43148955057a) (w 0x10dc218843b10b6 0x19e1d18d79117a 0x4641d8c1150815 0x215c368830f0c1e)))) (q (q (q (w 0x216c414820f00ce 0xe8c32184370c82 0x222a033cd79117a 0x19c42082d71aca) (w 0xe8e6bc88bd0746 0xe8c260c97f10ad 0xd5c536485b914a 0x14640d48b0b0796)) (q (w 0x22f442d86cf101a 0x19c42083a31af2 0x44c07081348747 0x76c16383cb034a) (w 0x354431385e70c52 0x1941e883d7116e 0x22bc160841d082a 0x203411c84d10746))) (q (q (w 0xfcc321863f047e 0x216c6a680671082 0x3072160cd79117a 0x22640d7851706ae) (w 0x216c03388410582 0x216a160cd79117a 0x35e445e82c10812 0xe8e02e82008583)) (q (w 0x216e3078d610c09 0x35e445e86430c82 0x1afc5a74a6d8582 0x19c42080f514da) (w 0xbe40658b2894db 0x1b3c45284b906ae 0x2cde31f86450d7e 0x35d4385856f0de9))))) (q (q (q (q (w 0x18fc21d84310c8a 0x210459b885a969f 0x22f4321864100ce 0x29b444c82c11af2) (w 0xb0602e8a4680cf 0x4ea42dc1871319 0x1b32523c11301c6 0x29b63218645096e)) (q (w 0x356259bc1190279 0x2dc631f83d107ae 0x353a60ec2d703bd 0x63c4354d4d866e) (w 0x35341ce4d5980ce 0x1c3c24e86910df6 0xa4c308862b1186 0x19c4358d591052))) (q (q (w 0x257442b439d915e 0x1b3c1ce860703ee 0x19046ac8579114a 0x19c43582930c86) (w 0x35ea1cec8af1052 0x18ac461849d0e1e 0x20a4033863f0c8a 0x2b8a1cec39d115e)) (q (w 0xe7a4aec6430c82 0x257442b8373031e 0x21ac4578293073a 0xc121cec82900ce) (w 0x3b43eb4ae393d6 0xe7c0bc830a9a9b 0xa4c0f1837315c6 0x22926acc06710d6)))) (q (q (q (w 0x356430386cf12fe 0x22926acc6430c82 0x16dc28c81351642 0x22641eb89df091a) (w 0x1f5c080856518ce 0x19141668341060e 0x2c8619b81830c7e 0xbfc07681870fad)) (q (w 0x183c1f98b211082 0xe743218641142e 0x18ac461820f0432 0xcdc31488b7073e) (w 0xa4c4148d590732 0x285e033886b06e6 0xd04590cb7d0fad 0xbdc6b2c8411ac3))) (q (q (w 0xcdc50b82150d7e 0x18fc3228d590732 0xdcc1ce88290526 0x2ea250bc06710d6) (w 0x13146224ba9898a 0x25942864d598aba 0x285c08c88569af3 0x358619b8d609af7)) (q (w 0xe746bd85191af1 0x285c42b86d103ee 0x35841cc4d7b9052 0xc3c16b83671082) (w 0x35ec205805f1abe 0x215c36881f70c1e 0x1904322839d142e 0xa4c321863f086e)))))) (q (q (q (q (q (w 0xe76414806710d6 0x285e1ce857118f5 0x1ab450b887510ad 0x19c43584f30d6a) (w 0xe745ea83f30ae2 0x285e20488a500c2 0x112439d824f0e85 0x19bc35586d703da)) (q (w 0x1c0c484804d0cda 0x2b8c4f2897b16c2 0xa4c442863506e6 0x18441ce85710bd6) (w 0x18ac4618629116e 0x357e414806710d6 0x2b8a6bdc18f180d 0x19c4358d8186e6))) (q (q (w 0x181c0f1839d0ae2 0x357c36786410c86 0xe7c0c1813c9b13 0x257410c830f06ce) (w 0x13fc6c4885703ee 0x10dc5ea8a170816 0x20a4033886b0526 0x1b446a34219873a)) (q (w 0x165227fc6430c82 0x13fc42b86411abe 0x78c6c04a179052 0x21ac27f8857142e) (w 0xe742b8882900ce 0x1c3c37842198432 0x22bc0cb87b7057e 0x19c435863f0c8a)))) (q (q (q (w 0x2f245e28920873b 0x1aac36b844504a6 0x2a943488b850d5e 0x18d430c866711b6) (w 0x86445e8293110a 0x285e033886b06e6 0x1edc590c1911641 0xe7450b88c3057e)) (q (w 0xdcc4bd839f066e 0x21ac149863f0c8a 0x19145904bd580ce 0x248a590c3370c7e) (w 0x351e33388db0d56 0xafc4618d5f8c32 0x360610c88bd0f6e 0x21ac1498b21073d))) (q (q (w 0x211c2d14b2180ce 0x2c84457839d0af2 0x229431f8645066e 0xa4c6c083990da6) (w 0x1b4c452806710d6 0x2892590cbd510ae 0x22f4333861907f6 0xde45904d898432)) (q (w 0x2ca2590c06710d6 0x32c07a88990972 0xcdc31f864505f2 0xcdc1a08d7e9653) (w 0x35c26bfc63f0c8a 0x70417582cb059a 0x18fc1cc83670bc6 0x19c43582930c86))))) (q (q (q (q (w 0x35c46bf8d509ae3 0x3546033886b1642 0x170c6b8c1c119ad 0x86445e88b71b17) (w 0x19c4358d7f1132 0x35fc5b888989b1b 0x13825b8c06710d6 0x2dc42e98d8f85d2)) (q (w 0x191437a853d1b1a 0x22dc2e186150c7e 0x226419b8219117a 0x2dc6033886b1afe) (w 0x19c435818f177d 0x2a6a5dfc219117a 0x264459d866b03ce 0x12ec44286351242))) (q (q (w 0x1c541bb88da83cf 0x153438387751186 0x1bdc0f38bbf115e 0x1ab425d853d0896) (w 0xba40e384df09c2 0x18fc31a85d30b9e 0x86445e85c30c2a 0xce419f8341066e)) (q (w 0x19c4358d7f1132 0x2dc66a88b7083cf 0xa4c5b883790731 0x13d25b8c06710d6) (w 0x74c3ae4bbf82ee 0x19c635886a9aa3 0x215c16b831098d7 0x21ac1498c6b12f6)))) (q (q (w 0x2dc44208b2100ce 0x29b408084f698d7 0x86445e82d7062a 0xac0e44a6d914a) (w 0x2ca416588749b1b 0x22946358a6d10ae 0x2104590806710d6 0x35441104a6d96e2)) (w 0xc5408d82d70666 0x2c845ea885705ae 0x31ae5368b711082 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32040223829836485148057604),(3,67),(5,110016382124033657992216644),(6,222108194734179),(7,1769950938648330244),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(24,66498889919009148548333701),(27,972894081436393632),(29,564567155771003225575670390932),(45,13825794191),(51,15772164273),(65,544759511306622050728527675525),(69,17614177678839714107991178874106069009),(70,100616589467780),(71,1491011),(79,247617931981227830882779701269),(93,9076798003793396162710),(114,815243902068105350),(123,200118431785009),(160,1031424932129874068),(172,1153045213960700052),(173,1153040266158547149),(180,423386197419933718),(182,508967238012248081),(190,824257697989820468),(213,8634089642527382847633),(215,99515802632276),(216,77681453772975111538917512),(217,56631627399206),(218,56631627014151),(219,7969961830873688367239),(228,1315079681447600132),(229,1315106069726666756),(238,810742502202318980),(239,8412674663849934520452),(240,1026919682631049348),(243,8670766907307434942517),(245,1324087980348203014),(246,1324114368627269638),(256,819750800968704134),(257,1035927981531660455),(258,1035923583082487942),(259,1035927981531652230),(268,15772475569),(276,53882177339442),(278,436896998047211552),(279,8781695141208258961583),(280,1806001728584532012),(300,1080994217999302833),(302,837769598330101906),(306,8744747577974843482260),(311,981901280825409620),(313,30239925592079),(315,9445818439364976648352),(330,4362461201),(346,8633945523490613641361),(352,118758464290951),(369,131407076245678),(371,2150190464163683096356213546827829),(391,104465886920854),(395,1107989974220185750),(399,77380144848956864553558185),(408,35737819324438),(409,968374537145360519),(420,32038784983802034472189980),(422,633896029395829624506663829661),(425,1053946228331790493),(431,1153054010523426989),(457,15053034108739421585474),(462,8670978624325992914977),(465,819750800968704151),(472,963883583311110295),(479,80273342496835),(483,1153054010456604885),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(501,125358554316997),(502,116561924366468),(503,125358017388676),(504,69823657410009289765077124),(512,12027736550504854511622),(517,117661570228358),(518,126457663250566),(519,1008923427472842921),(523,9445746396616225054880),(529,1031443076219551877),(530,68010194893611054185111712),(532,15053020595190753755202),(534,923326993851793540),(537,932334193106534532),(540,986377388634980484),(542,119860593524899),(548,153825244228829027910474014717492913881124),(568,7584014415),(570,9445818439365111021737),(571,10810269458237556883522),(608,15772074071),(609,2150158273189152981948456065581074),(625,954849442665644116),(635,56630687973398),(637,144296838723723621971026709771024144056324),(638,9445818460807936712880),(639,1058472919314129065),(642,69521167678161807717236870),(645,999917878962077846),(648,1067452075250319412),(657,53332421533776),(666,1013431976714764481),(682,77379554476576516559077533),(699,53332421115933),(703,53331683303456),(707,5839142991),(712,15034212566),(714,1071984270166769830),(725,1126023616867565729),(726,1126032413833306332),(738,62129320009798),(746,9445746396616225054913),(767,131407277514886),(772,125906229469331),(774,1026939476591943827),(807,1639371844329701452),(808,1639371844329504812),(809,1639370194458083372),(817,1080994217999302828),(827,13503521126143398363182),(832,131957436039342),(833,131957436039345),(836,508958440375697457),(837,4021795576570601553969),(879,9076816018191838306487),(904,1751936540138848260),(905,436900846605959197),(906,1751958533056086060),(907,1787965337157812228),(908,414377898519330836),(909,1823994134176776196),(910,1842008532686258180),(911,959366236768223379),(913,1031427681311695017),(914,53332488675360),(915,85771571437601),(917,2271773491464582780496249394085892),(918,5839003670),(919,3350811),(921,3219749),(922,3252517),(924,3350821),(926,3252519),(927,30830043577577798159613956),(928,3350823),(929,1769972931565568044),(930,14352044320389790793794),(931,1783483730447679532),(932,14499618272979467206722),(933,1819512527466643500),(934,1842030525603495980),(935,103908211408928),(938,3350833),(939,609136020754362200886062203014),(941,3350845),(942,129202415255684),(944,3252551),(945,3318087),(947,14794766178158820032578),(948,14942340130748496445506),(949,14610298737421724516418),(950,972895730301067430),(951,3219805),(952,3318109),(953,32946918338680239438708780),(955,80273342496875),(957,92368775725188),(959,1026900988382969956),(960,954843394345042004),(961,864771401797632064),(967,1080944183911415920),(970,963850593599782998),(971,819735405523927094),(972,1035908187637710950),(974,9445746394416463446176),(975,657604719426961424),(980,1040432131183288470),(981,8634116662475879710870),(989,1130530513351917630),(995,8633945523490613698722),(996,100067639189659),(1005,5192893616969020655765086629281949),(1007,468429892288651341),(1009,869295345544569001),(1011,123314344747336099095494722),(1013,8634058124478226407589),(1014,1008886589873487968),(1016,810728206269186100),(1017,140751784026269),(1019,594282856124500891624589729940),(1021,454892702778163205),(1023,1013431425078657052),(1025,140751247286460),(1027,74357129233564151049543830),(1028,9445818456959444779153),(1031,121510263562405),(1037,17614319707706164455336192668613386246),(1049,864791743903596608),(1059,137454792704093),(1060,3837377668281373466660),(1069,4362469405),(1070,2150098844208105591415719610859524),(1080,887309742778802308),(1082,47833118335026),(1083,3837386668333064380454),(1084,8560329705973257527462),(1086,8560329705973257527465),(1088,5192893614852883859007237852045468),(1089,1062977070777794597),(1091,9445858997602831007948),(1092,77380107919436072361828500),(1093,1040435979809603750),(1094,8855301951524280041616),(1122,103908211351584),(1123,35738154885149),(1124,56631157776466),(1125,846776247090651269),(1126,51682885672982),(1127,6308913214),(1128,8892371081156141301896),(1129,106115020243101),(1130,3837386676579804168214),(1131,247607957346947703477347958790),(1132,1071984270166614182),(1133,67077793439806),(1134,5838921781),(1135,102265051635861),(1136,66498963579883003948712076),(1137,67624126308374),(1138,51681207705622),(1139,51682885394454),(1140,9445795936212126179476),(1141,34088551882774),(1142,32989040254996),(1143,47834460635158),(1144,1031423832416919700),(1145,5839142934),(1146,5839167543),(1147,140754066178268),(1148,990910679573217461),(1149,2271904730338006202848682145497134),(1150,508967237945262128),(1151,468429892154327076),(1152,1085495068914892996),(1153,60479448473622),(1154,60479448473670),(1155,47834460618772),(1156,67076518060087),(1157,1026943867390058592),(1158,81919253839900),(1159,135802303979668),(1160,71939646596776409689276550),(1161,30240126828564),(1162,1126020866880536717),(1163,92368976642100),(1164,553999935549767716),(1165,1153054011127726268),(1166,140753327587507),(1167,1080945831702069300),(1168,262470492037476332793191841836),(1169,495453140528414807),(1170,103366241001619),(1171,1153058958325850293),(1172,140754267373629),(1173,120960709206197),(1174,51682885550142),(1175,855784545856962695),(1176,1107989974219931795),(1177,468429891147554852),(1178,495453140528439383),(1179,77379886522458047245566114),(1180,62129319952446),(1181,972894631594533012),(1182,103366375415956),(1183,1053947328648847525),(1184,1153054010523623612),(1185,1153054009516851357),(1186,53332153073729),(1187,100617461932180),(1188,544757998046166471821327204422),(1189,855784546259771542),(1190,1004349450711711764),(1191,810736450055700532),(1192,954851638131720256),(1193,963858837386477632),(1194,1026940575633997924),(1195,88521222914112),(1196,127554691555464),(1197,140752253845613),(1198,1058473471284535465),(1199,8302007697010540576904),(1200,6308978750),(1201,9445818464106941554896),(1202,116010759012502),(1203,123709756727450),(1204,9445746397715736690893),(1205,46733808001044),(1206,1153058958661296285),(1207,16039788606),(1208,51682885484566),(1209,968374537145335958),(1210,103366241173637),(1211,140750441808029),(1212,1107986124788383891),(1213,35738154885168),(1214,35737819299878),(1215,712759),(1216,64987548154537074985451652),(1217,972865490979455109),(1218,9076816018191502762162),(1219,45633759518740),(1220,53332153090118),(1221,108308875313222),(1222,4362469408),(1223,6510092336),(1224,262468981064678267941168398340),(1225,262470492037476332793527459884),(1226,1053946228801650850),(1227,32989040255012),(1228,100617461989524),(1229,6510215200),(1230,75566571579944770638053408),(1231,1044961022799618212),(1232,1044935730206638215),(1233,34088551882790),(1234,972894629648474259),(1235,8188076094),(1236,8188076097),(1237,3984965149813551693844),(1238,3984965149814021595204),(1239,887308094182588581),(1240,71335183677961888196108370),(1241,16845889630),(1242,4362567712),(1243,35737819324454),(1244,1108009767845642418),(1245,436895898602479645),(1246,90713266470932),(1247,1026926273861558336),(1248,62128917282848),(1249,97311141625888),(1250,62128917299217),(1251,55531511914578),(1252,1026919676791791668),(1253,302091223419751159162976346156),(1254,1026920776303419446),(1255,118211795779765),(1256,103366375415972),(1257,8634116660276118233255),(1258,12818792558),(1259,1031427681043259565),(1260,1044961022798503973),(1261,117110136520868),(1262,554002134774620228),(1263,508962288934977606),(1264,99517749108884),(1265,131957435981998),(1266,51681409032214),(1267,66497856775238581375606917),(1268,1044961022799356068),(1269,6308741171),(1270,436895898602676292),(1271,609126650398519927660924878935),(1272,47833118335014),(1273,6715317457704702353462),(1274,30240126844950),(1275,8560320698775009263749),(1276,9076770979996205498463),(1277,8449599696438547349637),(1278,117659019255903),(1279,9224480046622017249427),(1280,7084410007501344563347),(1281,87970863448087),(1282,594278926303732231058777817224),(1283,77380144848956866029813934),(1284,8412580039323250475072),(1285,999917878962200759),(1286,1108009767241474203),(1287,75565981140045614954446896),(1288,53332622934081),(1289,14831853600),(1290,1040454671507185760),(1291,1058443226794926135),(1292,972895731307806868),(1293,88515048620092),(1294,8188051521),(1295,8187994177),(1296,486445941139071012),(1297,4058752127208505524286),(1298,4058752127208035762198),(1299,140749636509869),(1300,67077793439838),(1301,9076870067985174544455),(1302,12886466733),(1303,74357239914028594649227462),(1304,972895730301067411),(1305,468429892288282644),(1306,810727105347854388),(1307,8412580035474758303764),(1308,1026924081684324520),(1309,1107994922022486151),(1310,56631627538470),(1311,33551491928950896100589612),(1312,3837386689776091447334),(1313,123709488275604),(1314,1126020865739563173),(1315,972895731307405448),(1316,77379554490089513994952849),(1317,554003234286264390),(1318,414377900465856583),(1319,140754267111533),(1320,14429905059),(1321,77380144799408473029337248),(1322,8523251546599468048471),(1323,1107986125592780823),(1324,118757994446981),(1325,103366241058973),(1326,8006756223335087284385),(1327,9445602264932722991264),(1328,138001327235220),(1329,9445579741980743319620),(1330,116561924366501),(1331,56631157776406),(1332,954862087519248519),(1333,633896029395852146353091379345),(1334,8671014667416663040166),(1335,9076843046387409870919),(1336,1153058959735431356),(1337,1080990368634101844),(1338,9076843046387410083975),(1339,9445602259984048193684),(1340,292763116058705949),(1341,5839167510),(1342,124807187701924),(1343,508963937061052424),(1344,124806717800596),(1345,8781690634858913120422),(1346,549710667369743580851375718438),(1347,8302021240249378193558),(1348,8892371100950437871782),(1349,8781690636508180562086),(1350,77380329122715877623849120),(1351,129204898422869),(1352,1040432131183132807),(1353,9076662876011016405140),(1354,1031423832416747653),(1355,1108016912255041711),(1356,1107986125795221654),(1357,495453140528439334),(1358,1040435979809628310),(1359,117659959222405),(1360,100616455241791),(1361,100615380787239),(1362,508966138500931632),(1363,1035933473250533440),(1364,9445602261084432236694),(1365,4169432590551519699012),(1366,584377824689863841435209760933),(1367,66497856563543557412733008),(1368,1013428677710069908),(1369,1053948428361777314),(1370,9076870068535266418886),(1371,9076838540037124833391),(1372,7969952822021810364549),(1373,9445795941160196800676),(1374,963869838073323654),(1375,117109263868038),(1376,35737684934685),(1377,1035926876180766772),(1378,14647138180723541983236),(1379,1080990366486618164),(1380,47833118335029),(1381,8855256909476329611329),(1382,508942496181780497),(1383,959366238378991749),(1384,824258248953725061),(1385,1080989267109158966),(1386,125356540239926),(1387,125358553505876),(1388,508963939276185677),(1389,77380144799411771899838671),(1390,125356406022196),(1391,62129655119889),(1392,35737819324445),(1393,51681207705638),(1394,9445602261084499468448),(1395,7859209291242790887558),(1396,19949194611138482535448580),(1397,972877036052947077),(1398,7047444454062500708488),(1399,864795044451188764),(1400,633896030687146748411787886752),(1401,508963939007627272),(1402,743151119899574340),(1403,56826191711672146827321412),(1404,9076766473646993752159),(1405,382843355748802580),(1406,9445759907413227905192),(1407,869298093987987519),(1408,6510305342),(1409,123314603042287727034376258),(1410,4169459613798752714829),(1411,9261373529272213880982),(1412,62129588469808),(1413,972895729160028307),(1414,490942942623146004),(1415,88859885128367218314625030),(1416,53332421550148),(1417,53332421550112),(1418,423388948212465684),(1419,140752253845691),(1420,14966276158),(1421,7382769726),(1422,7382769719),(1423,1040457421293019305),(1424,135805458063529),(1425,1013427027099943048),(1426,981897982156210240),(1427,3691388975),(1428,1058445430180470845),(1429,508960089911697440),(1430,8188051515),(1431,16107995241),(1432,8412706206641659478157),(1433,999917878962151559),(1434,8187682863),(1435,972895729294246024),(1436,6308634671),(1437,33853944744784538091667500),(1438,131951059804241),(1439,33853944681723146380099628),(1440,58830852235300),(1441,30239858483222),(1442,468430992672219143),(1443,468430992672809039),(1444,106115154485396),(1445,1080943081916432416),(1446,54429986775062),(1447,8670924583879981834396),(1448,486445941273698372),(1449,119687567288490562035482690),(1450,106115154485412),(1451,1157525167309062198),(1452,468429892825489444),(1453,118760477474949),(1454,9445723861023552995476),(1455,876638),(1456,6308765755),(1457,3837377684776262672452),(1458,468430992873545735),(1459,990910129817288852),(1460,114905475432480),(1461,108312969494662),(1462,9224398978529317322884),(1463,74357461157846294518423702),(1464,8671014647075161030709),(1465,968378385771700374),(1466,74357461157846294518218887),(1467,12818792542),(1468,972895727079120967),(1469,972895730300346391),(1470,1126029664315736221),(1471,62129319985231),(1472,1085497267333898397),(1473,58830852235332),(1474,7382483003),(1475,15053047628335000698926),(1476,74357830281905344559374511),(1477,981902380337037398),(1478,2150168177918171692144604718940204),(1479,50583642480708),(1480,71335257424377204454998173),(1481,16040018014),(1482,549710667369743584149977751590),(1483,8412688192243149996164),(1484,508963937866604583),(1485,1153054011127464123),(1486,633900866870225203179308826786),(1487,62128715882575),(1488,8634103167071704154309),(1489,579424855201029313284707827860),(1490,14942340134597927993410),(1491,14610298741271156064322),(1492,123709488275652),(1493,8892384591956164354210),(1494,12617949347),(1495,609136625549340423124380074134),(1496,3984965149814424215629),(1497,2292184663457042605729569818902594),(1498,609129975534914265385565995140),(1499,609136625549358428175966994566),(1500,1787985130246430726),(1501,35737819299862),(1502,130307430326404),(1503,423386199232077857),(1504,11216124826914795069456),(1505,463904850171019311),(1506,463906499438460975),(1507,463901001544548359),(1508,468430992672694351),(1509,109414628261968),(1510,972895729294057607),(1511,10847149425139122552871),(1512,15089819494550180372486),(1513,1315111018065862660),(1514,129204495917111),(1515,119859250946199),(1516,62128917299292),(1517,88859811269309688327757847),(1518,436900846606229533),(1519,67626878091351),(1520,104465886920727),(1521,103366241173661),(1522,50583374045204),(1523,8301904127414055993492),(1524,1126032413363544284),(1525,1013428677709955220),(1526,1153058959735431388),(1527,534854176681308413346918350992),(1528,5192891136251725979851903137480848),(1529,999917878961823879),(1530,99517077823516),(1531,468429892288561160),(1532,609136020865042665328319053961),(1533,8892375604549394137252),(1534,756690505009897493),(1535,9076770962401871954055),(1536,1067410293070250052),(1537,9076798002144061571255),(1538,8892384591955962904736),(1539,62128917299232),(1540,999917878961578119),(1541,69521536635570077950206099),(1542,126458804101254),(1543,609136020532996765652402487430),(1544,74357424381469331744276614),(1545,16108011625),(1546,62129319977025),(1547,972895727750545543),(1548,51682885673015),(1549,15436415081),(1550,8412674664949647474820),(1551,118757994430599),(1552,62870636653085369849487496),(1553,106115557031964),(1554,1126025815689494701),(1555,18777495608639855208526839753340338220),(1556,7584096288),(1557,7584096285),(1558,8892375604550803300525),(1559,16107503721),(1560,1062977070912282788),(1561,720662262109577349),(1562,9076770979996407218326),(1563,7382720599),(1564,33853944744784538091667493),(1565,959382730382033028),(1566,1153051262080164028),(1567,55531511914516),(1568,508966138433806372),(1569,9445858986602882359442),(1570,990910679573217413),(1571,972870438983278725),(1572,887312492832915590),(1573,66498779337639292866560134),(1574,123160269275341),(1575,117110941868213),(1576,1085493419378966716),(1577,436896998315532317),(1578,1013430876733325493),(1579,53332622934045),(1580,8523368657784919343254),(1581,436884902009823261),(1582,436884901674262557),(1583,4362510365),(1584,77380476881336393859973282),(1585,77380144848956864486310063),(1586,1031427680908943508),(1587,1126029663510429853),(1588,7932955736241568268438),(1589,8671014647075161030792),(1590,382841706011574301),(1591,1153051261744455837),(1592,792726454291046533),(1593,87970997665813),(1594,6510329873),(1595,1130525566757953671),(1596,1153058958325850269),(1597,824250001341235294),(1598,60477300727830),(1599,1013431976379072662),(1600,1044935730676441223),(1601,77379554490087314904318097),(1602,9076770979996205965462),(1603,609134207402535274839065378966),(1604,74357203029548196576247958),(1605,761196308023378065),(1606,972894631594926228),(1607,972885832145993861),(1608,8117540287060441727109),(1609,8302007727800557535380),(1610,9076798002144061571207),(1611,122608030015634),(1612,1080994217999245484),(1613,1013428677844263047),(1614,720662262109503621),(1615,9445858986603217920155),(1616,1085495068914892964),(1617,70126147164364328817426564),(1618,74356907868128918665224327),(1619,132507057561732),(1620,118209647952019),(1621,1044931881915957383),(1622,292763116192899092),(1623,118761551708317),(1624,14430150813),(1625,1108001519562055830),(1626,1044962122512498852),(1627,1126023616666280117),(1628,549493036112338997),(1629,121506840191070),(1630,1013431976379072695),(1631,391858251249369095),(1632,9445602263832808652945),(1633,1013428677710069956),(1634,55530706485316),(1635,8634089656273022886021),(1636,125906229543045),(1637,8265105231901107601556),(1638,9076770979996205891767),(1639,9445858997602294005933),(1640,4362567709),(1641,8486515706432528638086),(1642,35738289143837),(1643,468429893161099300),(1644,53332622811168),(1645,131956831281231),(1646,12839352759550854438940),(1647,12684107805),(1648,7969961814378463543431),(1649,123709488275637),(1650,1035953270835454006),(1651,116010624778388),(1652,633900866833304714877286711468),(1653,12876304794493026664514),(1654,2150165702038314504837535380291612),(1655,1044961022799421613),(1656,123160269398222),(1657,137454792966205),(1658,609134207402548785637947490454),(1659,53330676531260),(1660,130306356584580),(1661,9076798001593970114583),(1662,6510092348),(1663,71939646596776409890603142),(1664,1031430430090764457),(1665,74357719601440899416244374),(1666,609136625549358436973200851078),(1667,761196308023378055),(1668,824251651279978631),(1669,9076870067985376010409),(1670,1107989974488637606),(1671,792726454291169425),(1672,792726454156722215),(1673,62128917282903),(1674,2150158272886700134584118252052486),(1675,75868729081297777934483606),(1676,1319590975911280644),(1677,32038674285319895036256262),(1678,508967238012510256),(1679,972870438983204997),(1680,1130524467044843668),(1681,1153027620231053457),(1682,60479649800254),(1683,972870438983221383),(1684,1008926177124515936),(1685,262470492037476332790507159556),(1686,999917878961954963),(1687,77379960327461936544841884),(1688,1044931881915957381),(1689,140753327849651),(1690,9445746396616157954241),(1691,589330189420618157237992784041),(1692,118211661512887),(1693,549710667369995814319500083332),(1694,549501284194779215),(1695,864795044384989340),(1696,8560329705974398263431),(1697,13503521126143398363185),(1698,2150158272886700103058918511525892),(1699,508963939410436158),(1700,129208187256932),(1701,9076856534643418120324),(1702,129204764188700),(1703,17181794492),(1705,9076870068535266394151),(1706,1071983720276615337),(1707,117661570228361),(1708,1013428677844312197),(1709,9076870068535266394247),(1710,1108014716520554631),(1711,62129319895102),(1712,75566571647586726180266037),(1713,1058461920909115524),(1714,619041354937030528496690536509),(1715,1108003718115508390),(1716,1058464670426513543),(1717,1058445972151377942),(1718,118757994422408),(1719,129204898422916),(1720,743151119899574357),(1721,8670942610371239805060),(1722,140753260519605),(1723,972894628238917765),(1724,74357129233564150579642518),(1725,62128917299265),(1726,4827785482278566801817606686490711),(1727,1058463014783000629),(1728,8670766944692105363472),(1729,17181794524),(1730,71335183677961894102401192),(1731,71335183677961893901050023),(1732,1058443226795139094),(1733,743151120033816661),(1734,1315079681447600149),(1735,3394583752918373408805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689477,get4 s2689477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eda6a8c2d71acd 0x1f5c0c88d9180ee 0xe7c19b82ff01da 0x354442b83710732) (w 0x21045368c6b0426 0x21ac1498b2116e2 0x4641874a6d80ce 0x2dc646788c89643)) (q (w 0x2902635c38d0621 0x29b44144a4187f6 0x35360ca8d4c94db 0x233a6a8c3370de1) (w 0x144a6c9c1011542 0xa4c1cf4d9592ca 0x1edc15f88289b2f 0xe7c50b818b1186))) (q (q (w 0x21ac1b9829312f6 0x35941ce4a1780ce 0x21ac31f864505ae 0xe64635833700ce) (w 0x8fc4148379073e 0x19c43582930486 0xe7650b88570da6 0xb141ce8d811149)) (q (w 0x8e411f82c9013a 0x62c1d042c580ce 0x1edc033886b0526 0x1a746a88829057e) (w 0xb26536863f0c8a 0xdcc6c48be110ad 0xb2446182c506ce 0xe74452806710d6)))) (q (q (q (w 0x80c03081b6858b 0x1846524205840a 0x18fc1078d868593 0x20a4107c2c50c86) (w 0x28f434ec8b7073b 0x86445e82c503c6 0x7d46ac875c942f 0x145410284c51816)) (q (w 0x29b611f8219058a 0x8145368bd510ad 0x864162823f0a2a 0x80a102ca17114a) (w 0x864162885717aa 0x1bec4ce4203847e 0x65c2d485a70a7a 0x230c15f87b7093e))) (q (q (w 0x83c45b8a9b0cce 0x78c149863f0c8a 0x21ac10288af058a 0x86445e861d00ce) (w 0x18420642059052 0x143c1c68cb2933b 0x8fc03382430232 0x28f445282030da6)) (q (w 0x22f421b899d0d3a 0x80e16281e30432 0x22f2107c20f116d 0xfec452469d8c3a) (w 0x80c0d98a178a32 0x22f416281e3041e 0x80e45788290432 0x79e1ce81e7116d))))) (q (q (q (q (w 0x1aa107c66b1241 0xe8420f8721032e 0x12f40f38495001e 0x174c40d81c71322) (w 0x221431a83d707fe 0x170c10288990526 0x18540d98a9b08de 0x22dc033886b0406)) (q (w 0x78c10c88bd073a 0x63c1014197858a 0x30fa0f3c06710d6 0x191417f80cb108e) (w 0x22dc10288990c7e 0x8240cb8841073a 0x79c1d04197858a 0x21ac1498197066e))) (q (q (w 0xbe2033c82900ce 0x704179419781ea 0x80e1aa87d683cf 0x8163658acf07dd) (w 0x4e2104c3790e05 0x1924490421981de 0x159437742c58c96 0x4f21cec63f0c8a)) (q (w 0xf5c26f481b80da 0x77601f81dc94db 0x2f4e2e98bd30b9d 0x2f562be86710df9) (w 0x2e125f0c7150f09 0xd845be4c0b86da 0x1a42635c63f0c8a 0x32ce2348ca58cda)))) (q (q (q (w 0x102a6a8c55d1b05 0xa6c1cc4d6580be 0x1a44126868c9b03 0x361e1e889069b07) (w 0x16a21eac3d50829 0x18fc2f34d898a8a 0x1d0c39d4d998c86 0x367622186929b37)) (q (w 0x367e234846d0829 0x1d2a6cdcd9b03d9 0x236a6d0c37706da 0x2ca44da4da39496) (w 0xb5c63587d7030e 0x4641c683169653 0x21ac59488a50da6 0x35d2594c243047e))) (q (q (w 0x4344f24d758e16 0x215c6d3c5891b4b 0x36a66ba886b1652 0x69c03b8aeb1ae5) (w 0x146456687b71052 0x35cc38388c29ae7 0x61c46383371a9e 0x215c1b98da9114a)) (q (w 0x21ac63587d71652 0xd944234b299aea 0x8e406580df17ca 0x31ae31f82430c8a) (w 0x1aac0f18aa111b5 0x199c50b89230bf6 0x22f427f8828942f 0x13bc21b840b142e)))))) (q (q (q (q (q (w 0x38c63588989543 0x2a8452c81390eba 0x17cc1734aa19652 0x161c1eb8923147a) (w 0x22dc25c88bd0b86 0x20a431688990c56 0x190438386a11aa2 0x19c442863f0c6a)) (q (w 0x86a173cb291082 0x3574314807103c2 0x22f441486d103fe 0x2ca40338239142e) (w 0x285e5508d690022 0x157428d80f31921 0x285c5478d6f1132 0x285e45782e71186))) (q (q (w 0x69c3db829f1319 0x364409b4aa18306 0x23b44bd80cb053e 0xb341b983070202) (w 0x2ca4564884098d7 0x2a8450b8857115e 0x22bc43582e71186 0x2f341c68d4a85cf)) (q (w 0x8fc550813d14b2 0x1b4c28c886b0486 0x358c5fc4a178232 0x4f452c8139179a) (w 0x324608c86d30a32 0x6742d983650ded 0x1a94414862b1922 0x285c46187070d42)))) (q (q (q (w 0x18fc12186410472 0x31aa50bcb2900ce 0x146431f86451ac2 0x20a45508b291082) (w 0x2a8650b885710d6 0x2264636839d0fad 0x2a8446187071aa2 0x229450b8857059a)) (q (w 0x2ca4420886b05ce 0x11bc21442e7915e 0x111c2a187050e3a 0x137427986af005e) (w 0x42c08282ed05e6 0x162425c88cd15f6 0xe7606b88850c6a 0x4e407f84cd13fd))) (q (q (w 0x1464369811914b2 0x1f5c19b839d114a 0xeec4bb83bd06ce 0x210403386430c8a) (w 0x354444c81a91652 0x1594637439d8e16 0x23b442047058e16 0xe3c1dc49ff9652)) (q (w 0x1f5c06b89ff066e 0x22641ce88570e0a 0x90c11f870b1aa2 0x2ca442080670c7e) (w 0xb9e45782e70352 0x2a3c6b78acf1131 0x78c2fd439d85ae 0x189417343b9861e))))) (q (q (q (q (w 0x230c38386a093ff 0x19c31f864113fe 0xb9e1738611115e 0xd5c62788d3169d) (w 0x127c3db48af85ae 0xde45b849ff8b4e 0x22f41738579142f 0x20a416b839d0f52)) (q (w 0x3b4665439d8982 0xd5c5a7819b0983 0x103c44c88cd0202 0x1664414839d10d6) (w 0xe76173857909de 0x28a4547c6ab0bed 0x11ac4904aa18cce 0xcfc59c8cd9159f))) (q (q (w 0x63c4a287031602 0x2d841bc8cfd131e 0xb9c2bc88850c6a 0x1a921cec39d1082) (w 0xd743eb4b298e12 0x2d3e1738c070312 0xeec5a787091185 0x31d43db81a50766)) (q (w 0x21ac173857900ce 0x232445e439d873a 0x233c4c483f309fe 0x20a41ce8367071e) (w 0xb9c2bc8243047e 0x13fe03a8c9c873b 0x1f9a5a7c57b1b49 0x18d42d185a70926)))) (q (q (q (w 0xb9a635c2e7110a 0x35461cd8c91831e 0x1b4c08c831706ce 0x301a6aec39d114a) (w 0x32c03a81350306 0xb7c0fa82ed0eba 0x20a4189830f0596 0x2294369811905ce)) (q (w 0xd9c6ae8841073a 0x358e079813a9ac3 0x173a6b0cd611185 0xf5c29f85c30d16) (w 0x169c44c88b7091e 0x145c31683a10b46 0x4d409d82250306 0x22f406581c100ea))) (q (q (w 0x7dc17682eb0eba 0xc3c16582df03ea 0x19c44288290626 0x2294369811905ce) (w 0xd9c6ae8841073a 0x21ac6a8886b1ac2 0x215c1b88d508d17 0xeca345c86b0d16)) (q (w 0x19c0c181930406 0x2ca4461420385ce 0x80c2d3848d0946 0xb9c033863f0c82) (w 0x6941ab83b28407 0x80e03382030f6e 0x2262251c68b06ce 0x2ca62d187d70a8e))))))) (q (q (q (q (q (q (w 0x4ec0c1819b0a2e 0x1d417680cb026a 0xc4c0fa82cb1a96 0xb9c08c86d3061e) (w 0x20a41ce88a506ce 0x354625188410d16 0x357603b8c750f6d 0x32c1738183026a)) (q (w 0x1edc0d28c8a9ac3 0x35842d3849f1917 0x86a6b0c0cb05ce 0xc243ae81e300ea) (w 0x19c08081170226 0x23b417581c11ac2 0x22946a88857059a 0x21043458829073a))) (q (q (w 0x80c34544a38946 0xe3c457868a8407 0x80e121823f0406 0x2602121cc751915) (w 0x267405185130072 0x1dc10d81f700b6 0x164c63a87b7034a 0x19c21d8437101a)) (q (w 0x90c36982e70b32 0xb9c6b082f10382 0x357410d405b93d6 0x268c17581e30382) (w 0x19c02d8857059a 0x128c1ce88a505ce 0x1a2c41482031082 0x40408c8d6a80b7)))) (q (q (q (w 0x128c1ce88a500b6 0x2ca202dc2031082 0xb9c07a80ed1a9a 0xf5c4238af68407) (w 0x19141f789cf1132 0xe74452863f0862 0x319417f81d3116e 0x20a402d83370406)) (q (w 0xb2c4de42039082 0x19c0fa83330436 0x2e64328424380e2 0x1c5c24787870e8e) (w 0x1ac425e89910b9e 0x30fc3fd84df0a8a 0x7046cc88b707ae 0xdc416689a31226))) (q (q (w 0x11c1f6824310ae 0x32c07580df0eba 0x229444286350862 0x1f5c19c833f073a) (w 0xb9c6bf88990682 0x7d46a5443b90d6 0x280406444a3861e 0x8fc3ae84cd05be)) (q (w 0x230a11fc6d30946 0x60c63581e10c5a 0x7d46408bd10436 0x11c0388d090486) (w 0x19c4428239047e 0x6644ff423985ca 0x4d211fc2e70306 0x8e611f823900ea))))) (q (q (q (q (w 0x248211fcc9110d5 0xe7c29f848f04d6 0x18d42d185a719b2 0x268c11f82e7110a) (w 0x10ec11c885706e2 0xce419f839d114a 0x35fc44c83410fae 0x20a4435820300b6)) (q (w 0x46419888568473 0x21ac10182390202 0x1a4a101c39d114a 0x14f45ec423984a6) (w 0x1c2437a88c3047f 0xb9c31f86451a9e 0x8660cd82188487 0x80c02d83370485))) (q (q (w 0x80e1eb8af680b7 0x26ea121c3d711fd 0xb9a1cecc6d0d6a 0x1a7202dc05b0b02) (w 0x20a402d861112ba 0x215c5a788a48877 0x1c5a21dc2e70876 0x188c6a444a381b2)) (q (w 0x18d6268805b0c22 0x78c09a810102d1 0x244c2bc82230196 0x12cc0e081a500ee) (w 0x22dc46186a30bc6 0x103c42086230c4a 0x1904452843b10d6 0x190c31f84370862)))) (q (q (q (w 0x215c173859900ce 0x187445e882912ba 0x16c30886351132 0x2dac1058a4680cf) (w 0x188c45b85e10bc6 0x19c6a085171222 0x226430e88bd1052 0x190c02d86110c6a)) (q (w 0x16e32084370c7e 0x19e1cf81610731 0x136a0b0c70712d9 0x15320b4c3dd16c6) (w 0x1532105c7670ef2 0x14fc3b542e7884e 0x13cc66c85a308ce 0x2bba213c4b90b4e))) (q (q (w 0x1b5437e443186ae 0x1a3446044378dea 0x18d61b986fe8877 0x1d6231fc1db0ef5) (w 0xbca118c3470462 0xea320c33f038a 0x251a01dc0ed06aa 0x25bc2ca464381da)) (q (w 0xf641fa8d2a8c8b 0xd5c38583bc8d17 0xee0cd803a8d3b 0x1d665508aa31271) (w 0xeda3aec1ff0c15 0xc4a3b3c6f31366 0x1de635c86d516ee 0xe1c1c481bb0489)))))) (q (q (q (q (q (w 0x1ede02d8313062a 0x3542a1854b1a55 0x18f431d86b68faf 0x20a61e98428901b) (w 0x2cb2420c1a90d39 0x1b5c21448478db2 0x215e381870108de 0x1c0c36b846f0415)) (q (w 0x27c114486b8e02 0x12e41eb83d30d16 0x19bc381409f81a2 0x22160c487128453) (w 0x215c23381770b4d 0x1b6418e87009133 0x151444c87e6914b 0x110442b489996be))) (q (q (w 0xfd43a2417782ee 0x1dd6223854d0eea 0x2112006c7690019 0x1f42457c7c306ba) (w 0x218a45bc8a90aca 0xdd43a347ff8ffe 0x1084173436b86d6 0xdd641484da85cf)) (q (w 0x246c19b81e71575 0xff434541e78caa 0x1c2443143fd87a6 0x112c6ce44218e0e) (w 0x1a2e65985210416 0x20a60de81bb0621 0x2de0a18105016d 0x50e41c87071085)))) (q (q (q (w 0x216245ec6c10bc1 0x1f5a461c84f0e0e 0x189c2f047d7819e 0x2446013841e91ff) (w 0x251e0b381630735 0x210c47fc5c711fd 0x257641d883d0a22 0x1eaa122c05b0489)) (q (w 0x16c1a947ab80b6 0xd3602d834c86a7 0x2aca49fc05b127d 0x16c4ca496d80b6) (w 0x5e02d80169303 0x29aa4cac05b15e1 0x16c49b49b380b6 0xad602d82b4926f))) (q (q (w 0x8200ec05b0039 0x16c5ce402180b6 0x27fe02d8ba2937b 0x2eaa500c05b1741) (w 0x16c6024a6b80b6 0x6ae02d81aa9567 0x1f1a577c05b18c1 0x16c3ed47c780b6)) (q (w 0x2bc602d8b908fb7 0x1faa594c05b198d 0x16c69b47eb80b6 0x274e02d89d2965b) (w 0x244202dc05b1a2d 0x6a43e74b638886 0xa4c1d94b918336 0x2e8600b87f0973b))))) (q (q (q (q (w 0x24825d1c36f0e95 0x2eb44ca437b86f6 0x1f5c26f499586ae 0x5c01087969757) (w 0x8400e879897b3 0xb3465f4c05802e 0x8400e8ba098c3 0x74432c85e29743)) (q (w 0x6e417d46598c5a 0x35c5c84c6b837a 0x1ee03d844c9917 0x113600b80210ef5) (w 0x24dc68086dd19d1 0x9dc1528a270f8e 0x1f1a34ec3570d3a 0x32461de83b7070e))) (q (q (w 0xd3c4b687c715c9 0x2d145874ae59922 0x11603e8044961f 0xe6265ac6291969) (w 0x32fe17588d70492 0x331e19c833f0e95 0x33a631686550bd1 0x198a68bc5c30ba5)) (q (w 0x5c437a807f0102 0x69c566879a8cc7 0x32d2695c183033a 0xf444df8d3783aa) (w 0x23be08088ee9a93 0x107a6a5c3d909bd 0x2c7c5614a35946a 0x4544974d4d87e6)))) (q (q (q (w 0x37c07587ec925f 0xaa415982449a9f 0x6a40ce87c49aa3 0x358658f88669abb) (w 0x32426b4c1d513a1 0x198a6b5c1a306ba 0xbe417f86c503aa 0x11840424d6f86c2)) (q (w 0x7340b086630dea 0x31940b882ff0d8a 0xd8407688cb17c6 0x35d60cd8cca9ae7) (w 0x168c6bfc1831995 0x13bc2688be50196 0x15645924d918b32 0x23340808d909b33))) (q (q (w 0x1efc32188129b23 0x31d43d14d9d902a 0x8400e80229b4b 0x63c2134da9802e) (w 0x1c05880d90e2e 0x109e25c84f3009e 0x22a26d5c077026d 0x28226d6c8390282)) (q (w 0x12e45f280cb0282 0x36be08088cc9413 0x1e7a553cd49154d 0x1dc03a87b30c12) (w 0x30644274d4980e2 0xfd41fe8baa9b63 0x22a25d5c5430972 0x271a6d9c8ab163e)))))))) (q (q (q (q (q (q (q (w 0x7141754db58a7a 0xb7c3d44db7867e 0xe6c14c836a9b73 0x1e6a14cc18b0742) (w 0xa621b5c19d034e 0x2eaa14cc295198e 0x742264dbb820a 0x2f6600e8bd8889b)) (q (w 0x4f21c3c3870489 0x25b26dec0710a3a 0xe7a648cc911552 0x21f26dfc36f052e) (w 0x1efa6e0c7a90d92 0x4e40c1819b0e26 0x15e428e88cd0202 0x370e27784d10b32))) (q (q (w 0x370c41081a917cd 0x2fd26e2c7dd0196 0x2eaa5facdc30a8e 0xd9c3df89eb016e) (w 0x206416b8a9d11a6 0xfec41284b909ba 0x1efc0768be6816f 0x2dc40a81071756)) (q (w 0x13c5fa88210352 0x162446684f30202 0x205c4098dc509ba 0x2de25c88190fba) (w 0x2fd60e086470ba1 0x73404286c51229 0xbfc0b882f91ade 0x7dc44548cb9196)))) (q (q (q (w 0x1a76385869c922b 0x1f0a6b7cb49109d 0x29844934dc39692 0x1c2c6b54a6186ae) (w 0x1f5c38e83749ad7 0x74c16d878286eb 0xdd23ebc2ff05f2 0x175a1bac0d5019e)) (q (w 0x30646e14dc58c8e 0x370e0cd8d910a8e 0x6a46e188f51add 0x151c63a879a9adf) (w 0x370e0cd81a51b22 0x24bc1c3c389070d 0x1ff43f68db10fc6 0x3840788dc31b63))) (q (q (w 0x162405b81a91ade 0x3c46de80229adf 0x4042608ccb01c2 0x16646c888cd0a8e) (w 0x332a260c4ef09a2 0x370e27784d11b5e 0xd5c17f81b90d3a 0x371e05b85891ade)) (q (w 0x1a72260c4c11b61 0x13062608db1975a 0x37260f880710435 0x38407883570981) (w 0x162405b8d6f1b8e 0x24f460c88448983 0x35be2a38d909833 0x21142798bab1411))))) (q (q (q (q (w 0x233408681050216 0x282621880070972 0x35a44df4c199832 0x2334086884509be) (w 0x4344224d918972 0x86c13f894b14f6 0x364417a898103e2 0x3c409681210f06)) (q (w 0x2dc60c80cb01c2 0x252e26087e90b12 0x1f5c0388daf0269 0x1624260894b1412) (w 0x2a9c27947d7816e 0x1f5c06584b909be 0x13062c480b70982 0x253c0cd8d6f0f81))) (q (q (w 0x43441647d7905e 0x404385894b9922 0x370c41787e1119a 0x130405b85890fae) (w 0x88c31681e09413 0x18b43504aa78436 0x3066421883b0a22 0x3ac06f8dbd0fe1)) (q (w 0x35bc46687c10202 0x1f5c27784d11072 0x13042c48a09016e 0x1f84080894a9413) (w 0x1f5c504870b14f6 0x2dc2c484c1105e 0x13063688a98816f 0x35123ebc98113a1)))) (q (q (q (w 0xfec412494b87b2 0xe4440a8a930da2 0x137c24b89109413 0x3c3c983df0cee) (w 0x7b439d87410e92 0x1b5c23785f304ea 0x2424083870315c6 0x12e4279804f06e6)) (q (w 0x4141fe43df919a 0x137c3df85430f27 0x282406580ed17ca 0x2334279810107be) (w 0x2dc25c88190b12 0x244612483a087bf 0x107a504c66f0dfd 0x2d8c43544438886))) (q (q (w 0x252c1ba84db15d2 0xf0c50f83790dae 0x233405884f3009e 0x2dc2c484b90b0e) (w 0x287c48c8d4886eb 0x60c01585a7093e 0x332c57484d90276 0x16646298a110a3a)) (q (w 0x40427784d106ea 0x2334279804f0786 0x2dc25c83df0b12 0xf7e6d6884e86eb) (w 0xde40828bab10d5 0x169a48cc04f0786 0x104448c85991afe 0xdd45f284df088e)))))) (q (q (q (q (q (w 0x12e427984ef09a2 0x2dc2c488cd0202 0x233448c84f286eb 0x2f9425c84df088e) (w 0x137c20889450196 0x162427983750196 0x5a205bc0b70972 0x278c68543758b86)) (q (w 0x1c0248cc6d1163e 0xc3c2e983670d56 0x2ba40fb883b0056 0x20c45d58ac31a9a) (w 0x40405b882d1026 0x2c426d84f3009e 0x162446684b909be 0x13cc6a689c894f7))) (q (q (w 0x2dc409882d0972 0x2de4bf858914f6 0x29ee38384a50b75 0x1a3a1dcc3670771) (w 0x1ac221468f8cde 0xde414c8ac390ae 0x35ac4334ae9800e 0x2d8e0fb81bb0fa6)) (q (w 0x2f961b3830f07f6 0x1945f2844310ad 0x1c845748d5d026a 0x3c38d87170e3a) (w 0x34406b80d9009e 0x40426f84f30196 0x162405b84b9119a 0x18ac6e04443800e)))) (q (q (q (w 0x66414c87b097cb 0x1c7444c87cf12ae 0x13c665871b0e2e 0x32c06880d701b2) (w 0x233408084df09e6 0x2dc25c84ef09a2 0x110e22180070b12 0x5c423082650109)) (q (w 0x1dc42288af0e0a 0x14f409a8ae900ea 0x1c7439087c3033a 0x13c007871b0e2e) (w 0x32c06880d701b2 0x233408084df09e6 0x1c2c480b70972 0x35d442242658886))) (q (q (w 0x40426f84270196 0x213c2a388cd0f86 0x13bc268844304ca 0x9962c480b70972) (w 0x364027871d1131 0x233426f84f301a2 0x162405b84b9000e 0x317c1bc886a884f)) (q (w 0x1664221c4470782 0x31ea230c4b909e6 0xf043ba8b630dae 0xf041fd8dbb0b32) (w 0x13cc230804f0202 0x162405b84b9119a 0x195445e446184ca 0x13ca3bacbed0c5a))))) (q (q (q (q (w 0x2dc2c484b90886 0x12e42798411128a 0x14fc3c944438b12 0xf041eb83fb1b66) (w 0x13cc1f9846104ca 0x11862c488cd0972 0x287a3c9ca3f0e05 0x2eac457486b8dae)) (q (w 0x13cc3b381050216 0x110c42281a90e16 0x14f42c484b9119a 0x226623082650782) (w 0x66c0188d270f2d 0xff43e188af015e 0x147429f854709e6 0x22640808845109e))) (q (q (w 0x13bc26888cd0886 0xf0429e85890972 0x14aa018c46104ca 0x252c42b86af02f6) (w 0x136c1e98587013e 0x13cc0278bd101a2 0x233404fc4b909ba 0x2dc01880070b12)) (q (w 0xa643908ac28063 0x1c5c38d800f06f2 0x137c06880d917a2 0x13c40c80b70886) (w 0xc446684b909e6 0x25b45f840af8b12 0x1c2c5598aa902f7 0x2bc40b81a90356)))) (q (q (q (w 0x233408088150fba 0x27c29e85890062 0xc44668819016e 0x93c0e5409f8b12) (w 0xb4439c82ef05da 0xf641eb83fd0fce 0x136429f84b90b0e 0x1a441b38b9c815f)) (q (w 0x2bc21342658e06 0x20842c484f31032 0xc405b84b9013e 0x16845e88176815f) (w 0x2bc26d84dd0b46 0x206405b809f1042 0x233425c84f3009e 0x2da018c5890062))) (q (q (w 0x2452018c03111ba 0x248c37f88bb06ce 0x27e31d86390c7a 0x22ec1eb8d371169) (w 0x209c31d86391246 0x23c2057c3d10062 0x2e0c26f88b50196 0x18f435b82cb015e)) (q (w 0x20fc25c88270c76 0xb2c04f40af8062 0x18f435b82cd10aa 0x209c057863b0972) (w 0x341430540318062 0x2be4f18606813f 0x2a4a05bca3b0c15 0x5de16b89e10f6e))))))) (q (q (q (q (q (q (w 0x88a14cc4470415 0x7444f443fd9aae 0x110e33d8606884f 0x118638384af0b7d) (w 0xaa4257c67d0d49 0x292a2c3c9810dda 0x18b42f148998cce 0xd8452d48cd8caa)) (q (w 0x2456330824491e3 0x1a724f0c9e90489 0x29f44f0469d8352 0x89413e89810e46) (w 0x67c1d947238442 0x114c2cb85b493c3 0x221c377842b085e 0x1bfc332860693d3))) (q (q (w 0x7544ac87229497 0x1c6c3c486508e47 0x178c0208cf88f13 0x1afc17d8a5b8bca) (w 0x7341224ac38d76 0x2ba617c82ff05b2 0x17de33581e50bed 0x1122335c1a70f45)) (q (w 0xa7c3d144498d56 0x1f041ae882e96c7 0x2e7613a86fe9707 0x161a5d5c1d707d9) (w 0x1c41e74587894a 0x18b439188cd00ea 0x23325f8c1d50c12 0x14b42b74c7b8b8e)))) (q (q (q (w 0x319453e8a5a8adf 0x9144e984429923 0x154c2b08ba09997 0x120c6a883fc99f3) (w 0x1ea45f282dd11b2 0x1c43c74be583ee 0x1a3e14b868e9a0b 0x1712685c6650b29)) (q (w 0x1cdc0e54d2787f6 0x35260178afa9a8b 0x28426a6c6bb0bc9 0x28ec1e54a118af6) (w 0x106c02485f89aaf 0x81e13e82068bf3 0x34363e383a91a19 0x24826b5c4ab0b7d))) (q (q (w 0x6ec10e4d6f838a 0x7041784d758372 0x342e1f98d0a85e3 0x32026bfc6c1084d) (w 0x72a1d4c92f0752 0x364617682ef067e 0xa6626f829909b9 0x23325d1c3691745)) (q (w 0x24e26d6cbe90d82 0x74402d4daf86f2 0x16e32a85ad1b5a 0x25dc1ae82a5126d) (w 0x129425587ea9b67 0x36b444087750db6 0x93c11847eb97d2 0x19741c383b49b77))))) (q (q (q (q (w 0x1ac20f4dbd857a 0x288e51f8a229b83 0x36626e1c4970415 0x23344084d998ada) (w 0x9fc49b4dc78372 0x13d40808758926f 0x373605c83149b97 0x200a1e0c3c11295)) (q (w 0x10c4d783ed06b6 0x195431385e10bc6 0x3b453b494b8b8e 0x19b422449af8336) (w 0x211c38187010cde 0x373e02e860a8893 0x76c401c80307d9 0xe1c15283b49ba3))) (q (q (w 0x23d44274dd39232 0x375e4dd87c29bab 0x7dc111812717c9 0x1f1c1114dd99aea) (w 0x187c4544ddb92b2 0x38417c4ddd9162 0x31ee0ea8c7a9bbf 0x109c3e389d30439)) (q (w 0x37862e38d0103aa 0x178c2f083571ba1 0x208c2e386551296 0x252e3088c1b1056) (w 0x19540eb88030bc1 0x22a2401c5c7119a 0x6a46ec88f51bae 0xaf44018977077a)))) (q (q (q (w 0x184425c84ef09a2 0x23d46e988589ba3 0x2cbc40885c7084e 0x1c926e8c6111ba2) (w 0x22a43e881830a8e 0x20ec34e89af04ee 0x134415e88031aea 0x2cbc4088de084ef)) (q (w 0x18446e882771086 0x114423e84b284ef 0x1aa435081a9034a 0xaf432a891b077a) (w 0x184413b8c131166 0x134431286231296 0x2cb423c83fc84ef 0x35d44b6867b0d4e))) (q (q (w 0xd3c1ad89d3057a 0xe1c08887aa87fb 0x1aa447a88588d53 0x1f1c6988cab0f1e) (w 0x13bc4e983fd1022 0x214a1fec34f06b6 0xeec47a8127061e 0x1a84144828d1bb6)) (q (w 0x22cc15e896d0caa 0xd3c1fe8c13100a 0x1894311894b04ee 0x9de018861109a2) (w 0xea61d486a90f1d 0x311c1d488f516ad 0x20442e384270336 0x12e44dd43a98e12)))))) (q (q (q (q (q (w 0xff41d487d887fb 0x20444588de11086 0x304c597851d1056 0x9dc384870b0c4a) (w 0x13bc26880310c22 0x14f436089b084ef 0xea632a891b14e2 0x9dc354c61d0061)) (q (w 0x2be057860a84ef 0x35d2392c7e3070d 0x14f40f347e3857a 0x1a8433d896c83cf) (w 0x252e5cd8a6a9007 0x222a4d7c1d51921 0xc9e6a88327064a 0x113c22b87db1101))) (q (q (w 0x23342f081d707da 0x219443386550b8e 0x1894311861d10da 0x134440b86110fd2) (w 0xc24d8c2770062 0x18744334b2d8c46 0x7542f185c71737 0x2cb44328655102e)) (q (w 0x26c413b80310c22 0x324629e84da9363 0x26c4655c62510d9 0x1a8a4d8c2770062) (w 0x113c578867b0552 0x17840eb83ed08ae 0x1f142e38427119a 0x205c30e83fd10ce)))) (q (q (q (w 0x1fa426884210caa 0x20bc4d880310c22 0x32ac13b8b2d10ca 0x219a1fec2770062) (w 0x188c30e886518f6 0x9dc40b83fd0062 0x9de13b80311956 0x1bdc1fec65d0489)) (q (w 0x1bcc36086dd1712 0x26c63688d0288af 0x1a7a63dc27d0d41 0xa2463d4d038cfa) (w 0x361412a85e298f7 0x374e0f18d0a9ba3 0x1b0436e8b890489 0x30c63138c309baf))) (q (q (w 0x24526edc71b198d 0x1b046c249158dba 0x11143b94de18dde 0x221e22988869bc7) (w 0xd4c37989150ded 0xd961928364922b 0x1c6a443c8870ddd 0xb346364de587b2)) (q (w 0x37a637d86909bcf 0x83a6f5c297198d 0x3ac4f3420f8cd2 0x279e203860a8cd3) (w 0x282a271c0ef09c5 0xb5c6644a0b8a2e 0x356628a8d589993 0x13f256cc62115b1))))) (q (q (q (q (w 0x145c52344fd8e0e 0x371e0df8dc6948f 0x26425c4c6d11711 0x93459f4991878a) (w 0x2a9630c8aa4967f 0x35e25d7c6cf175d 0x6746b94d798da6 0x37b62c089c49ae7)) (q (w 0xb12574cbad15d1 0x1c246de42c58c6e 0x83e31c820e9b7b 0x1de243bc1e510ed) (w 0xd8446547798d8a 0x2f963158be49197 0x215a2c3c7070b0d 0x2d7c4e543c38786))) (q (q (w 0x22e0c2808a90af 0x24920c2cb090d15 0x445de468b86c2 0x1b2c27585df1896) (w 0x15ac17c86c50dea 0x3ee1b080fb05fe 0x36c2492c6171269 0x15946b9493586ae)) (q (w 0xf0e5af83c29397 0x2c261b080ed121d 0x312e4558c530fa5 0x1bc26b9c4790c09) (w 0x378c3484db184be 0x37be1e084de9bc7 0xff268ccd190391 0xff637986f70dba)))) (q (q (q (w 0x154c4f44df186a6 0x9641de4df38db6 0x1b1418c42598de2 0x120c6b24df58d72) (w 0x35966aa8b1f17ca 0x14f41e888bd0de9 0x37de11e8af0917b 0x1c0a6fcc2931a21)) (q (w 0x35c3e14a6f94de 0x20f406b87d29bf7 0x26560d489949bfb 0x37fe14d82970e99) (w 0x1372574c98115d1 0x184425c8907117a 0x188c41148bd8062 0x2b8c6e98702920f))) (q (q (w 0x38062bc89891ba7 0x262421b846f10ad 0x1b5413b84b90af2 0x324437a4e038dea) (w 0x113c1f64c918caa 0x381e61780309c0b 0xc2704c9d905e5 0xdcc7004e0b920e)) (q (w 0x26046eb8c909c1b 0x19542f083d119de 0x32462e38b890da2 0x31ec5f686b90885) (w 0xea426d89810a7a 0x19542e385e107a2 0x96c701882098f7 0x30c42f58685048e))))))))) (q (q (q (q (q (q (q (q (w 0x17841e884db0a7a 0x184470586550b8e 0x205212dc4b90062 0x1f747058c911c1a) (w 0x12e4018861104ee 0x171c12d8d851042 0x382c32a80310c22 0x32461b9881484b7)) (q (w 0x96e018825b1835 0x2ab62e38aad1861 0x33be32a86111836 0xea46778c7b1835) (w 0x12e4705825b0e0e 0x381c01887dd0c22 0xfcc47787aa84b7 0x7ec117860b051a))) (q (q (w 0x171c01886110da2 0x162453784f291df 0x31ee3688a6f86f2 0x22ca485c90b1155) (w 0x375e5968cef8c3a 0x199418c83670e05 0x40430585950d92 0x1b444c484f507e6)) (q (w 0x38344284e038af2 0x184425c8b2d1152 0x4043d44e078062 0x162453784f50d92) (w 0xc436886110972 0x29be13b825b1c0e 0x214427a810117c9 0x2cb440088f50b12)))) (q (q (q (w 0x375c12d84b909de 0x104c4a24b2d8062 0x31ec6ea8dd79312 0x9dc01886110972) (w 0x1f6a63dcb2d0b8e 0x1a146e386550aca 0x15841f647db8e0e 0x31ec38387db0fd6)) (q (w 0x171c61885e103ae 0xe44018861109a2 0x2cb432a825b04ee 0x1fae06c8dda8fb7) (w 0x9dc01884b91bad 0xbcc0e08ce898f7 0x22f426f833707a2 0x22f632a825b0972))) (q (q (w 0x162438185ed09e5 0x12e463d88ab06f2 0x17b63ed82770062 0x1dd4684811116d5) (w 0x15940ce8dad00b6 0x1c1c3428dc71bfa 0x32fa02dc61d0196 0x31861b982cd18c2)) (q (w 0x318463dc61d10a5 0x3441d4833700b6 0x9dc25c8007117a 0x172412d80310c22) (w 0x17b438387db165a 0xea630e883c80b7 0x16e01887db00b6 0x1f4225cc6231151))))) (q (q (q (q (w 0x314c3218c4b0c2a 0x16c018890b04ee 0x23d467245ed94de 0x2fc40188a6f0bda) (w 0x9122f6c05b04b6 0x20123edc981162e 0x33ba45ec8010c2a 0x188c40048f58c46)) (q (w 0x8400b83ce94df 0x1b045388587003a 0x36b446685530ac2 0x1c1c59681d51b8e) (w 0x96c342805b0bda 0x161e36086f280b7 0x17b602d8b2f0061 0x20f2466c28d1231))) (q (q (w 0x246258bc8430c32 0x18442e3842711de 0x96c2f6805b0062 0x23be02d80311826) (w 0x235a48cc62510b1 0x210a115c22b0672 0x16c56548d78c4a 0xc4312827711de)) (q (w 0x23be080833084ef 0x17b413b8d871a6d 0x1c41e44acb84b6 0x1c8c6358075165b) (w 0x34dc56580cb0c12 0x17b412d80310c22 0x16c0188c1304ee 0x217212dc81d00b7)))) (q (q (q (w 0x9de32082f3038e 0x39e07384c91275 0x13b22f6c56b18dd 0x12fc4c44641807e) (w 0x6f40dd83149597 0x314e11685a69897 0xe1c0fd82cb0631 0xcdc1ad896d05da)) (q (w 0x7ec1224c618da2 0xe6c6f5839e98df 0x3e40b84ce59b42 0x158413740f980fa) (w 0x24dc1de4ce98aa6 0x97c0f04937876e 0x912677c21d1a62 0x125c3464d3784fe))) (q (q (w 0x36b614d8da09b0f 0x37562e381d713ed 0x19942ca88d913dd 0x1ab446786fd06ce) (w 0x27be36885791c06 0x375e2ae85650f95 0x21f61e783cb10f9 0x9da466c8cd1aa9)) (q (w 0xd0c3a54277998e 0x36b41d04ddb8676 0x19246c34dad8736 0x1d2a6c3cc370852) (w 0x24ca6f5c33d068a 0xf6e0e387fb07b6 0x1c7442e866f1b0d 0xbb417982d1038a)))))) (q (q (q (q (q (w 0x12fc56c876a85a3 0x11c442ec4f5158a 0xcdc5b649338af2 0x36b41138cc696db) (w 0x125c1ea4ce599ca 0xf5627885830ed2 0x13c619b8397141d 0xd9c30786c91115)) (q (w 0x240c46783f30cca 0x240e36884f509f2 0x28ac2794a0f8b12 0x28ae38188cf0cca) (w 0xc541b386c90b12 0x24441794d87861e 0x10fc4904911867e 0x37f619f88ec9b5b))) (q (q (w 0x38062bc88cf1c01 0x2f6e1988bdb136d 0x11e425a8b2907dd 0x1b545254e03889e) (w 0x102a525c6b90d82 0x18943464e07803a 0x181c2418e069c17 0x13ac4e983e30c16)) (q (w 0x1ae436186dd0db6 0x35f2703c6290b8e 0x1b0436286d51726 0x24125bbc6d516ee) (w 0x2c7c6aa83f30cca 0x7401083c8920b 0x2e4e1f483e3087a 0x280401083cd09d5)))) (q (q (q (w 0x280621e801d002e 0x27ba6bec1fb1be1 0x6ec6be49ef83ee 0x37c631589ee9afb) (w 0x2a8a690c3ef1a41 0x2046904aa38202 0x15ac0b880f90cc6 0x155c2b38ba081f3)) (q (w 0x43c14b873e8cc7 0x3486198897b136e 0x2f6e3a3873d17b5 0x3740338b2703d9) (w 0x1c4400787290e76 0x38364db8373000e 0x1c388872901b9 0x1c5c0858ac481bb))) (q (q (w 0x383e01582ea8217 0x33642d3857716a5 0x78c685898896a7 0x15e44be88cf0e06) (w 0x15244904d0b86e6 0x4f41b38d2a9c23 0x34ae08a8071125e 0x1c0446786d7184d)) (q (w 0x18942788395092e 0x1f6469587be872b 0x4043964c278046 0xb2c70ac7a91c27) (w 0x2345ba4e1785da 0x61c1cd83670ef6 0x32c36882ed0596 0x385c1a080f301c6))))) (q (q (q (q (w 0x146c61380cb0682 0x23607780f301c6 0x1f3c1a08e171041 0x23606580ef011a) (w 0x139c3658e150f7d 0x4045074b758a36 0x283e36881f7062a 0x12345c984850b6d)) (q (w 0x16420f86330c1e 0x7fc09b806514ea 0x13b41e886d1022a 0xf447041378a36) (w 0x30bc09b8c3a94eb 0x29d43658a0f0d8e 0x13242638b75033a 0x157428d84ed09ce))) (q (q (w 0x222c1b38cd4941f 0xa7c3d04a7583ee 0x69c53c882b16eb 0x323c3bd4c278306) (w 0x13b46178c27026e 0x13241a08a75098e 0x283c28d86cb0d8e 0x4de2ae851b09ce)) (q (w 0x3262507c1111b71 0x34cc46684eb145a 0x7dc3d4830f12ca 0x1f3c410856b0722) (w 0x4dc3878c5f1c26 0x18a046c08d0722 0x25b449b41378912 0xbb2244c70b1552)))) (q (q (q (w 0xb2c36288cd16da 0x259418a830f1986 0x146c2ae86d103ee 0x1d9a53ac0f30196) (w 0x15c45548c4b12da 0x1e0c0d485350e16 0x18cc2038b9296db 0x1eee36d8a4b0f76)) (q (w 0x1b3437a85c71779 0x1b4418c83670f76 0x1c2c40b47bb83fe 0x15743dd86c50de6) (w 0x1eec63088168f77 0x183a3ddccc30036 0x1eea09bc407026e 0x7fc53a80cb12ca))) (q (q (w 0x146c07180f316da 0x10e23ddc6d10aba 0x105c48185970376 0x20cc29a870b0b12) (w 0x13bc0808121022a 0x23407180f30f76 0x2ffa3ddc51b0aba 0x2db2525c51b0da2)) (q (w 0x15743688a4b16b6 0x2fac55884c90d96 0x4044794a4b8a36 0x1eec55884b71496) (w 0x361a046c08d0a36 0x3cc3f647bb8da2 0x28543dd4a4b81c6 0x162450a89028f77))))))) (q (q (q (q (q (q (w 0x23604687bb0202 0xe623ddc187073d 0x1b451a4a1599e6 0x2d8c42d4a3580ca) (w 0x28d409e81a714eb 0x18944b28cc307a2 0x16c486851b1086 0x38c07987f103fe)) (q (w 0x13245ad87f0946b 0x2ffc28d8beb1562 0x1b4451a8ab10d96 0x253c2444a358a36) (w 0x15743f08a35105e 0x23ca244c08d1072 0x5f462288f3896e 0x157428d84890202))) (q (q (w 0x2232046c08d1072 0x317c3e1417d945a 0x3bc446c97f0913 0x2d8e0ce888c946b) (w 0x146c0468a350272 0x24604880a296db 0x14d419b85710ecd 0x1e0c47681a90e16)) (q (w 0x1c2c49b47678f2e 0x23b419b8817184f 0x6c09e8071102a 0x6a446e88449877) (w 0x157404687671876 0x38c0658b6d0a36 0x25fc422476781e6 0x4e2630c1a91877)))) (q (q (q (w 0x2db43b38c610a36 0x25fc4164767811a 0x47a3b3c08d0ece 0x28d455884c909de) (w 0x11f400e4b6d8a36 0x2d8c2db4c8f889e 0x183c64784f50ae2 0x131c5b6805f00ba)) (q (w 0x2fac35e84b70d8e 0x15740468a351562 0x28d63b381010a36 0xbb419b8c271875) (w 0x47c00d858911ce 0x13bc06580e30242 0x2ac2473c1010aba 0x23451a88e711e6))) (q (q (w 0x239e3b381010a36 0x12d457682ab0775 0x32bc4b680870246 0x2a7c3798ccf1562) (w 0x56c5d086db098e 0x253c38585bf082e 0x1f844168da7105e 0x157428d876711ce)) (q (w 0x34823b3c08d09de 0xb3447682eb0056 0x213a473c331020e 0x1d9c41c88f391ba) (w 0x5c43e408d811a 0xf1c255843d003a 0x146c2ae85bf082e 0x1d9e507862b0e0e))))) (q (q (q (q (w 0xd9c19b882908ad 0x3764149839f0742 0x157431587670306 0x1132414c6d10e0e) (w 0x16fc20b83c70956 0x28d6383851b0aba 0x67454fcc5f0f7d 0x2342778829146a)) (q (w 0x115c1938dd89053 0x157431581f70ece 0x205c193c6d10e0e 0x12ac21e44578fd2) (w 0x2acc2df8417078e 0x13bc41484570352 0x234383851b0aba 0x1d9e2558bd888af))) (q (q (w 0x15742df8417078e 0x3182414c7070a36 0x20a6414819d111a 0x10f41e683c91985) (w 0x12ac00e80170042 0x15742df8417078e 0x3182446c7070a36 0x223422b88291592)) (q (w 0x2f944104457811a 0x20a627787fd1c26 0x376251ac74d170d 0x1eaa564c62b057a) (w 0x2b244104b63870e 0x13bc41488631566 0xac70648298ffa 0x2db616688ed05d6)))) (q (q (q (w 0x33606680d30e35 0x23422b882911e5 0x20b4193881288af 0x253c3f084ef1b4e) (w 0x23422b8839111a 0x20a61f78cc288af 0xf5410d83951b2d 0xbbc13b81c10e5a)) (q (w 0x1c432380cb0d1e 0xd9c37a80471a12 0xc3c16586c50f02 0x225c00387a909fe) (w 0xd043e5833f066e 0x189450781f700b6 0xc3c466889308e2 0x16c44d8e1303ee))) (q (q (w 0x22441a08dd7103a 0x1d43c0439580b6 0xbb40658d09026a 0x207450787a90596) (w 0x115c41a8e13072a 0x2f9440e439580b6 0x1fd42778e13072a 0x212a1cac05b08ae)) (q (w 0x16c22b83951b4e 0x3360668dea872b 0x1fd457288dd1095 0x217c40e870b00b6) (w 0x115c41a8891072a 0x317c3e5439580b6 0x20d41ca8951033a 0xe5602d84571122)))))) (q (q (q (q (q (w 0x1e746eb841704dd 0x25b21eac3370682 0x115e1dd83bd050a 0x25b437683ad095d) (w 0x13fe06987fa875b 0x139a4a8c62310c9 0x1b6c263853b11be 0x2a9c0718b2c8a77)) (q (w 0x237e2728c4509ce 0x2ab632a86271559 0x274c350865519dd 0x29745724b2d8c56) (w 0x8cc11b838e94bb 0x21141a087c2846f 0xc440f18a3c871f 0x30ee3608a70970f))) (q (q (w 0x2fb43ba86db1725 0x323e0d4888c8eeb 0x129453d84850d49 0x179c0ee84ea94f7) (w 0x25b453584ae83bb 0x10c4ed4c99869e 0x146c16b8c1d17d6 0x29744794c1d81ea)) (q (w 0x242c5a84a5d8ffa 0x34a433e8b2d1156 0x14ec323865b07a2 0x22a452e88e909da) (w 0x8cc6d98839057a 0x1ff42778591047a 0xff64b683fc8a77 0x292c07981e11b91)))) (q (q (q (w 0xff411982bd0a76 0xeb229dc40f0ffa 0xe1c23a829108fe 0x8cc15e8ae503de) (w 0x155c69488f30cfa 0xeb63fe88390ace 0xfec27c8a571479 0x22ac35c86c50b12)) (q (w 0x213c6de8ac90de2 0xef43fe84ef11ba 0x1ff41d6896d057a 0x34a21d6c8391152) (w 0x9122c8c5570ace 0x1b742138d5118c6 0x242e31686550d82 0x6e40de835705ed))) (q (q (w 0x23a432d8a009497 0x12ac2da4a57878e 0x3d452b4a5d8b2e 0x2c9252bc55d0a36) (w 0x157428d83c714ba 0x8145f54a5d89de 0x157428d8c5501ea 0x1bcc36188de840b)) (q (w 0x8cc1548d3f03de 0x1574622882891bf 0x1b2c5778b869053 0x237c41486bd0d86) (w 0x2374422832710ce 0x13bc28d888d033a 0x20bc43287e90aba 0x242c3ba43278856))))) (q (q (q (q (w 0x741e484e491bf 0x3cc071815b087a 0x22242df8df30d86 0x157428d81a913d2) (w 0x10e403680909113 0x175628d85d48123 0x19fc0fe84070c1d 0x15742ea888883fb)) (q (w 0x222623e8604880f 0x20a24f4cc8f10cd 0x29c3d04ac98d86 0x221c0ad8ac8814f) (w 0x10f41e648878aba 0x2e1e0d48ab29593 0x43443a86b509ed 0x318e1af87da89ef))) (q (q (w 0x233a667c2ad12d9 0x290453388c90606 0x185441084ef13fa 0x33be0d28ab28607) (w 0x205440b8c750f42 0x237441085810fba 0x11bc13a8a3499e7 0x2d8446787031312)) (q (w 0x15e45af8373136e 0xc0e16683031b6e 0x2d9435a8db71a35 0x249453388c90ce6) (w 0x2d845af8615147a 0x2ddc49449258af2 0x2a7c2b58d7d19fa 0x249441288150af2)))) (q (q (q (w 0x208467986850606 0x313c40b43039046 0xc0c4bf8813102a 0x232413a8bb8924b) (w 0x233c3818ae316a6 0x27941b98195021e 0x13bc41389fd0f7e 0x24a62a485a8821f)) (q (w 0x1ac44c44a35892a 0x9242eb85d10822 0x24846ed83a1167e 0x1da41af87db04d2) (w 0x169c2d1848f0a7a 0x2d840ca8577146a 0x1f7441389fd0f7e 0x188c34284ef1032))) (q (q (w 0xc0c49288130fe6 0x26d419b81968607 0xc0c410435f85ae 0x4344b843039046) (w 0x123420a44118706 0x2e4c3088c9907f6 0x7746f0882507a2 0x1b6c1ad8357155a)) (q (w 0x2fb448d86c10d86 0x315a0eec7dd0caa 0x1efc2bc81dd0a7a 0xc0c32a88170bda) (w 0x4040f18df483bb 0x299c5208367102a 0x27f441287011212 0x2ab460d86d509de)))))))) (q (q (q (q (q (q (q (w 0x174648d8bed05ca 0xbd655d82f509d5 0xe841498b690d49 0x1efc5c981950cfa) (w 0x204c3f98c6305ea 0x1b6c36186550fba 0x15e448d833717da 0x14f450842f58ba2)) (q (w 0x77618181dd05ea 0x2082157c2af0489 0x25fc42c41dd83ba 0xc0e603882a85eb) (w 0x301a218c4311705 0x1efc2e8c1890af2 0x17b6415881706ba 0x29523edc2ab1a45))) (q (q (w 0x6243ec47f383f6 0x22bc1c387da924b 0xd6c1ae81890e4e 0x1ab46e547db92da) (w 0x2f7c5144a3d9452 0x17b60ee85ec953f 0x774181c5790605 0x210c62788589577)) (q (w 0x222e0ff888a96cb 0x24dc4d9856b0e4d 0x104440a49b38306 0x17b42bc87dd1366) (w 0x2eb43f045ed9576 0x17b62f688169367 0x20842f6818f1575 0xe9c3f9896c8bdb)))) (q (q (q (w 0x12740c485a6874f 0x20ac27789fd0fe7 0x16642f688170e12 0x319c3618b309577) (w 0x3bc0cd87f702e2 0x1efc598c35d0ad6 0x17b440b87091576 0xa6c5d14b698b32)) (q (w 0x36da5c1c3a10736 0x2cfc6d081c51442 0xd0453c839b04da 0x43e40c810e9443) (w 0xbe45d1c3371369 0x2054409891705ae 0x245c3118a20922f 0x1a141168769021e))) (q (q (w 0x1c3c5b08cd90b4e 0x17b402d85790aee 0x208c41388190b32 0x2da40ca815d0722) (w 0x245e24c8928821f 0x8b4435c86b19d9 0x16c66c85a30b4e 0x13bc4fe88271032)) (q (w 0x43e0878b69031e 0x41656281050215 0x319a085cceb0a9d 0x314a116c56b0fee) (w 0x1c24181454f8af2 0xc0e2cc85ed102e 0x374421b86650d45 0x195431385c7155a))))) (q (q (q (q (w 0x1bf413c86768fef 0x24a635688cf0cef 0x27f425f8bbf1601 0x2bfc4674a2189de) (w 0x13d2562c81706ba 0x19456284f59406 0x111c3498af30526 0x3bc510810b0896)) (q (w 0x11c424e8abb0f7e 0x1c244fe882b1a26 0x16c2778827102e 0xc0c0c185990bda) (w 0x1e444944303800e 0x1c2441549298ed2 0x1c246174a03902e 0xc0c40b85990bda))) (q (q (w 0x216c6a187028607 0x1da43c88a1706f2 0x301c2a0848f16be 0x1c2bd8a11128a) (w 0x2c3c27c4945946a 0x284646483fb0d62 0x168a4a2c9450605 0x36722b9c5730a82)) (q (w 0x209448487f705ca 0x33b425f85251192 0x1c087805b091e 0x17b41c8870f128a) (w 0x14f45af8cd90b32 0x169c24683030b46 0xc0c0c784ef13fa 0x1a9c33d83fc821f)))) (q (q (q (w 0x169c2d1848d0a7a 0x6243de43038e12 0x5940b188ec8bdb 0x301c24e85a10fef) (w 0xf6e06983da928b 0x27f64288df11165 0x28444fe83db0209 0x2d7c0038b530e7a)) (q (w 0x1f0c677879a93fb 0x25dc24f89fd0f7a 0x27f62d38709057a 0xac027818901b9) (w 0xbb417584f30162 0xd9c4f588cf12e2 0x60c1de83bb066e 0x1c24208805b13fa))) (q (q (w 0x36924b8c10f057a 0x25c441687e119de 0x10440878599081e 0x1ee40d28ae492e3) (w 0x301c24f881110b2 0x285e1c2870293fb 0xeec510c28b12d9 0x1dc0d280ab077a)) (q (w 0x27f42d34abb8576 0x1f6e1c887da93fb 0x60c3ed8cc10e4d 0x43c4fe85ed0fb7) (w 0x17b620889711662 0x1f641ed810516a5 0x2d7c0038c071172 0x13c35a84f293fb)))))) (q (q (q (q (q (w 0x58c49982d105da 0x21443e183db02ca 0x1c9a027c47116be 0x1bd41c3825f1a1e) (w 0xe9c52a8b771a1a 0x1ef43e981f70da2 0x2a7c29e804f0312 0x1f0a027c0071a26)) (q (w 0x13c49242d18312 0x2cc408785ed13fa 0x1f02027c41112e2 0x2cc40278b650fe6) (w 0x1664207841112e2 0x9d45ed404f821e 0x26dc1b9833f0e06 0xe9e5af8b6116da))) (q (q (w 0x33721edc4bf1251 0x284425f873b0ede 0x78c6c945ed9192 0x219c52088c914ce) (w 0x1daa3b7c8451be2 0x1ab425f873d17aa 0x1cf65af88c91422 0x26d44c68b391bb5)) (q (w 0x24963b487f396be 0x314c5af80070aee 0x168c66c886b19b2 0x2d7c0038c530b4e) (w 0x43c02d876f031e 0x376a435c411009e 0x24a63b48b831b7e 0x3bc0cc84bf09e9)))) (q (q (q (w 0x230400387d90216 0x33642b98924897f 0x123c60388c1000e 0x1ee403b84bf0b4e) (w 0x301c247849f10da 0x21ac027810f00b6 0x13d62d185a719b2 0x15ce27688710275)) (q (w 0x23b41668e0f10b9 0x9442e4925821a 0x211409a81011066 0xcdc21883f5124a) (w 0x3bc07c80771292 0x1f143d3849d0ad6 0x634434886510da 0x1c087818f0312))) (q (q (w 0x13d40c1886b009e 0x3e6384831e809f 0xc7e5ab890510cd 0xe6c179826d1781) (w 0x34e1a08a7901a6 0x9b64168d651079 0xc7c13680d30209 0x1dac3a087551422)) (q (w 0x3e44408b5f0852 0x123c24f853d0a82 0x169c2d18cd9091a 0x18b40ae800709de) (w 0x1a146e38bf10caa 0x41638487da81a7 0x13c087818901a5 0x241445f40d38822))))) (q (q (q (q (w 0x230421487411422 0x301c247854110b2 0x1c2d385a319b2 0x13c08780d30312) (w 0x270c35140d38822 0x30dc42b8665067e 0x2d7c08585250ede 0x123c2f680f904da)) (q (w 0x169c2d18cd9091a 0x18b4003805b09de 0x1a146e38bf10caa 0xaf44bb810484db) (w 0x371c3b781058e12 0x1044069826d0d0a 0x252218fc10f009e 0xfd61fd873d092a))) (q (q (w 0x43c136818f063d 0x9b60698411009e 0x127c3dc8077097d 0x168c66c8c07091e) (w 0xfd445f431f8b4e 0x1f642b580ef120a 0x13c003810f10b2 0xfd613680d30822)) (q (w 0x1f0c54f89050fa5 0x12fe6b088448863 0x13d60fc80c1023d 0x1dc3148595026a) (w 0xe1a292c7a510a6 0xaec03f83b3100a 0x6342928b1f0f6a 0x5bc55786650306)))) (q (q (q (w 0xfec25f835d02e2 0x10c4077894907e6 0xfd424e85a10a7a 0xc7c0c1804f09de) (w 0x43c20880d304da 0x9b418f818f00b6 0x13e087805b01a6 0x6e40dd8d0f0f3d)) (q (w 0x34e00f80150036 0x247c0a0426d857a 0x366a18fc8591086 0x23ac184836f06d2) (w 0x18dc31c843a87eb 0x13e2bd804e8863 0x104221dc9171251 0x1c2423a44bf8af2))) (q (q (w 0x13a292c3570e4a 0x104442945418c3a 0x35d42c083030af7 0x43c0278611057a) (w 0x17b420888588bdb 0x160402786250a82 0x17b425f88448bdb 0x1cf6609804e8bdb)) (q (w 0x13c48c8b4f0bd9 0x114c22785e08edf 0x169c209892c8fb7 0x20ce429857906e6) (w 0x13c30882cd1a15 0x104c1ed84f290af 0x15e42a785a719b2 0x13c419885710aa))))))) (q (q (w 0x1a142a085ed011e 0x20f41b98e0087b7 0x13c30883db105a 0xf6e3b785410bda) (w 0xc0a2f6c8f5009d 0x211442982bd0af2 0x184408784bf0fca 0xc0e5a78541009e)) (q (w 0x43c1818bf115a9 0x13a181c3db009e 0x34143914541965e 0x375430886250c12) (w 0x184408785410e7a 0xc0e1ed8303009e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,32040223829836485148057604),(3,67),(5,110016382124033657992216644),(6,262474119626695511910847709250),(7,1769950938648330244),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(24,6980034645),(27,972894081436393632),(29,8412706195644597207197),(34,59243416400319521383055493),(39,117104968474711),(45,712789),(51,292768063861006357),(61,32644391690834856225513489),(65,544759511306622050728527675525),(69,2150168173686488538573141751021585),(70,8855477604004576100439),(71,1491011),(72,4442283510990026350577335271522436),(79,74357498236005668575559814),(83,62870636630557474967060496),(87,74357793388417197140197542),(91,609136625549358419929361334407),(93,9076798003793396162710),(102,262463237855265752723526688774),(105,96768365977616),(110,3099179116718851145732),(114,815243902068105350),(115,118761551274131),(123,200118431785009),(124,8892393620597372362921),(125,14295670941),(130,72844901836191263640436769),(133,262471399174598936929398964252),(135,117109263442007),(155,609136323133350497794323972231),(160,1031424932129874068),(161,1157524067797696564),(172,1153045213960700052),(173,1153040266158547149),(176,1126032413094748317),(180,3837377684775725842509),(182,508967238012248081),(187,1107986125795016852),(189,5192891136251725916798209416757392),(190,1080969476504428688),(194,279805884492008677734298812444),(203,117110606307506),(213,1013416031312691345),(215,99515802632276),(216,77681453772975111538917512),(217,56631627399206),(218,56631627014151),(219,7969961830873688367239),(228,1315079681447600132),(229,1315106069726666756),(238,9445818456409084592215),(239,8412674663849934520452),(240,1026919682631049348),(243,77380144817411868233998356),(245,1324087980348203014),(246,1324114368627269638),(254,9076838540037728886919),(256,819750800968704134),(257,6936790980428728860757),(258,8412728724639393947817),(259,1035927981732978822),(260,7382745153),(261,262472305979671133941301526556),(263,279808000370424893023302664236),(268,972894630453682326),(276,62128715710511),(277,247607957531442167461877792774),(278,619042563604541682897061650580),(279,8781695141208258961583),(280,32038895677780574146494492),(283,12819284141),(284,4169432579004164341805),(287,121503618965598),(289,468429892288667684),(290,102266259734690),(300,633900866833304703330535571616),(301,14228455511),(302,837769598330101906),(306,477901680581145744507342143568),(310,1085473624411103248),(311,981901280825409620),(313,30239925592079),(315,8194355953691415560143200380420102),(330,4362461201),(332,2150173129678587115110931150110740),(343,8892168410377017901201),(346,869296994543485073),(352,118758464290951),(354,279807395833728110513388732462),(356,9076770979996205637767),(360,819740900598399009),(369,131407076245678),(371,1567305453124837404),(376,743126927422144532),(378,131953610063959),(385,959366782698315808),(391,104465886920854),(395,1107989974220185750),(399,72543998546833424771366964),(403,348489191345360534210363814297114644242496),(408,35737819324438),(409,968374537145360519),(420,32038784983802034472189980),(422,77378373722804218773110941),(425,103915527094429),(431,959367338091094048),(434,7084410015749225414812),(437,123705862881296),(442,3837386693624248025165),(445,2150158270771006118244576951386156),(451,869299743725289634),(455,7084369465202650300469),(457,15053034108739421585474),(458,127005673390167),(462,436895897461628957),(465,819750800968704151),(467,2069038538597091957121084326821894),(468,126455917649972),(470,348489191345358060748358248198307337470039),(472,963883583311110295),(476,55313890766044538136477759),(479,80273342496835),(480,32039855016569794759639046),(481,1837520330114523198),(483,1153054010456604885),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(490,42539859947085276503592313269042782261),(495,67706081564503874487107636),(501,125358554316997),(502,116561924366468),(503,125358017388676),(504,69823657410009289765077124),(506,2150187977402165231818591191613446),(510,9445818454208719208610),(512,12027736550504854511622),(515,77380107919436072227610817),(517,117661570228358),(518,126457663250566),(519,1008923427472842921),(520,6308945975),(523,9445746396616225054880),(528,141303418191936),(529,1031443076219551877),(530,68010194893611054185111712),(531,1044961022799356073),(532,15053020595190753755202),(534,923326993851793540),(536,131948576833616),(537,932334193106534532),(539,1062970470955860062),(540,986377388634980484),(541,18777495616067495112125664433872830493),(542,119860593524899),(545,74357830281905344559308966),(548,2292174759936765234195413307211812),(550,119860593524904),(555,9445602257235604684960),(560,8892344074404938121361),(568,7584014415),(570,9445818439365111021737),(571,10810269458237556883522),(580,819740898450915381),(593,119989023840511190087385094),(599,77380144848943670346776751),(604,125359358812256),(607,6510272567),(608,1040432131384664214),(609,2150158273189152981948456065581074),(625,86321663098964),(632,619036514732201521058603835425),(634,69823362108956434649800855),(635,56630687834167),(637,144296838723723621971026709771024144056324),(638,1085495068646285488),(639,454892702778236933),(642,69521167678161807717236870),(645,999917878962077846),(648,1067452075250319412),(657,53332421533776),(658,8892199938873548415138),(666,1013431976714764481),(669,42540184490400153863052587071362039895),(672,1080989269189468247),(679,53332153065504),(682,77379554476576516559077533),(695,8265145769249046364316),(697,544758907138963734133501657220),(699,53332421115933),(701,1035927976699215959),(703,53331683303456),(707,140752723869884),(712,1008927826861736032),(714,1071984270166769830),(725,1126023616867565729),(726,1126032413833306332),(738,62129320009798),(744,62128917241885),(746,9445746396616023728321),(758,1035953272915763287),(763,4169432591651031146543),(764,3837386691973973835783),(767,131407277514886),(772,125906229469331),(774,1026939476591943827),(794,67077591801911),(799,8449424029661579591814),(800,8117540287062857785477),(801,12282405021),(802,8560329690577946525758),(807,1639371844329701452),(808,1639371844329504812),(809,1639370194458083372),(812,1085493419445690537),(817,995412629463138356),(820,8117414157133615865989),(821,1013408883009814544),(827,110621214004751794283593791),(832,131957436039342),(833,131957436039345),(836,508958440375697457),(837,12147990675),(839,508966138500620335),(846,1013416031178530978),(852,6912925781),(879,9076816018191838306487),(898,129757473153181),(904,1751936540138848260),(905,436900846605959197),(906,1751958533056086060),(907,1787965337157812228),(908,414377898519330836),(909,1823994134176776196),(910,1842008532686258180),(911,959366236768223379),(913,1044961019779424392),(914,7121303500598176719010),(915,85771571437601),(917,2271773491464582780496249394085892),(918,5839003670),(919,3350811),(921,3219749),(922,3252517),(924,3350821),(926,1080990368701096023),(927,30830043577577798159613956),(928,3350823),(929,1769972931565568044),(930,14352044320389790793794),(931,1783483730447679532),(932,14499618272979467206722),(933,1819512527466643500),(934,1842030525603495980),(935,103908211408928),(938,3350833),(939,609136020754362200886062203014),(940,6752183933051188600926),(941,3350845),(942,74357498236005667501957255),(944,3252551),(945,3318087),(947,72846082648514208632062006),(948,14942340130748496445506),(949,14610298737421724516418),(950,972895730301067430),(952,3318109),(953,32946918338680239438708780),(954,77380144817425070427848873),(955,80273342496875),(956,138000991436894),(957,92368775725188),(959,1026900988382969956),(960,954843394345042004),(961,864771401797632064),(964,277331514832712041192136687620),(967,1080944183911415920),(969,255044061170305523542269575212),(970,963850593599782998),(971,819735405523927094),(972,1035908187637710950),(974,9445746394416463446176),(975,657604719426961424),(980,1040432131183288470),(981,1040435979809554582),(987,9076667379610442629270),(989,35738289045533),(995,869296994543542434),(996,100067639189659),(1003,824258249289400482),(1005,1044961022799651021),(1007,468429892288651341),(1009,1085495066498506915),(1011,123314344747336099095494722),(1013,17613995112394178188941906138840055814),(1014,1008886589873487968),(1016,810728206269186100),(1017,1819505930866524189),(1019,418865005472260125),(1021,454892702778163205),(1023,995401077208121372),(1025,5192893616968946868773949726392482),(1027,74357129233564151049543830),(1028,9445818456959444779153),(1030,7181320242),(1031,121510263562405),(1037,972865490509766791),(1044,8412728726289265606860),(1056,123708011618480),(1059,770107),(1060,3837377668281373466660),(1069,4362469405),(1080,887309742778802308),(1082,47833118335026),(1083,468430989786751023),(1084,8560329705973257527462),(1086,574474000446768720772995268740),(1088,5192893614852883859007237852045468),(1089,1062977070777794597),(1090,53332622876701),(1091,77380107919436072361828561),(1092,74357498236005668240351430),(1093,1040435979809603719),(1094,132506252386464),(1100,554004883553706054),(1106,6308732987),(1111,851280389426561052),(1115,1026942217787015196),(1118,126459139350633),(1121,1157525167309324342),(1122,103908211351584),(1123,35738154885149),(1124,56631157776466),(1125,72543666559514634710392980),(1126,8855477612801408032937),(1127,6308913214),(1128,8892371081156141301896),(1129,106115020243101),(1130,3837386676579804168214),(1131,131953475788852),(1132,1071984270166614182),(1133,67077793439806),(1134,5838921781),(1135,633901169101657607532310765730),(1136,66498963579883003948712076),(1137,67624126308374),(1138,51681207705622),(1139,279805279696926857310180401205),(1140,9445795936212126179476),(1141,34088551882774),(1142,32989040254996),(1143,83017490423861),(1144,12148048029),(1145,1008906378532282421),(1146,15436906601),(1147,140754066178268),(1148,990910679573217461),(1149,2271904730338006202848682145497134),(1150,508967237945262128),(1151,1085497268072390852),(1152,1085495068914892996),(1153,8523220012051395698710),(1155,15302197353),(1156,67076518060087),(1157,77380513806354687546695842),(1158,81919253839900),(1159,135802303979668),(1160,292763115857379348),(1161,30240126828564),(1162,9445764411011915595933),(1164,131953610006582),(1165,1153054011127726268),(1166,140753327587507),(1167,1080945831702069300),(1168,262470492037476332793191841836),(1169,495453140528414807),(1171,1153058958325850293),(1172,18777495598732707710884520402922766365),(1173,120960709206197),(1175,104465886945415),(1176,1107989974219931795),(1178,1013416031178530976),(1179,9445723863772801810592),(1180,62129319952446),(1181,972894631594533012),(1182,103366375415956),(1183,105015844151461),(1184,1153054010523623612),(1185,1153054009516851357),(1186,4169401061502951530525),(1187,418870503634346005),(1189,77380144817410225342914722),(1190,1004349450711711764),(1191,810736450055700532),(1192,125357211328576),(1193,963858837386477632),(1194,1026940575633997924),(1195,88521222914112),(1196,127554691555464),(1197,140752253845613),(1198,7231934386406568001588),(1199,8302007697010540576904),(1200,6308978750),(1201,9445818464106941554896),(1202,116010759012502),(1203,123709756727450),(1204,9445746397715736690893),(1205,46733808001044),(1206,106115557081250),(1207,16039788606),(1209,968374537145335958),(1210,103366241173637),(1211,140750441808029),(1212,1107986124788383891),(1213,35738154885168),(1214,35737819299878),(1215,712759),(1216,103915996954786),(1217,972865490979455109),(1218,9076816018191502762162),(1219,45633759518740),(1220,53332153090118),(1221,108308875313222),(1222,4362469408),(1223,6510092336),(1224,32039670540121858879045636),(1225,262470492037476332793527459884),(1226,9445759910162342518952),(1227,32989040255012),(1228,100617461989524),(1229,6510215200),(1230,126457663250599),(1231,1044961022799618212),(1232,1044935730206638215),(1233,34088551882790),(1234,972894629648474259),(1235,8188076094),(1236,8188076097),(1237,3984965149813551693844),(1238,3984965149814021595204),(1239,8560320691076750287017),(1240,8781695141205171814550),(1241,12617801780),(1242,4362567712),(1243,35737819324454),(1244,1108009767845642418),(1245,436895898602479645),(1246,77380476912842898882805922),(1247,1026926273861558336),(1248,62128917282848),(1250,62128917299217),(1251,55531511914578),(1252,1026919676791791668),(1253,123707206213789),(1254,1026920776303419446),(1255,118211795779765),(1256,103366375415972),(1257,1040433780048076967),(1258,12818792558),(1259,1031427681043259565),(1260,1044961022798503973),(1261,117110136520868),(1262,554002134774620228),(1263,508962288934977606),(1264,7121298999746992775313),(1265,131957435981998),(1266,51681409032214),(1267,74357498236005668105797767),(1268,8892366595151652241472),(1269,6308741171),(1270,436895898602676292),(1271,8560329682331810668631),(1272,47833118335014),(1273,6715317457704702353462),(1274,30240126844950),(1275,8560320698775009263749),(1276,9076770979996205498463),(1277,8449599696438547349637),(1279,68916815471344631917691028),(1280,68916889267328125742186644),(1281,141298519375936),(1282,594278926303732231058777817224),(1283,77380144848956866029813934),(1284,67077793103919),(1285,122060220833975),(1286,1108009767241474203),(1287,127005875314835),(1289,14831853600),(1290,9224435007317476884528),(1291,7382745135),(1292,972895731307806868),(1293,88515048620092),(1294,8188051521),(1295,8187994177),(1296,869299744127860879),(1297,17282053266153013490616366653805903916),(1298,4058752127208035762198),(1299,140749636509869),(1300,67077793439838),(1301,74357461319966529617059902),(1302,12886466733),(1303,74357239914028594649227462),(1304,972895730301067411),(1305,468429892288282644),(1306,53331481591837),(1307,8412580035474758303764),(1308,1026924081684324520),(1309,1107994922022486151),(1310,6752017294917106384983),(1311,33551491928950896100589612),(1312,468430992404308006),(1313,123709488275604),(1314,1126020865739563173),(1315,118211795378312),(1316,77379554490089513994952849),(1317,12953493667),(1318,414377900465856583),(1319,140754267111533),(1320,14429905059),(1321,77380144799408473029337248),(1323,77380144812924219579547829),(1324,118757994446981),(1325,8560320698774942154901),(1326,633898146196740695308639068224),(1327,9445602264932722991264),(1328,1153042463839395988),(1329,9445579741980743319620),(1330,116561924366501),(1332,954862087519248519),(1333,1085473625552068770),(1334,55531042127892),(1335,15302156393),(1336,1153058959735431356),(1337,1080990368634101844),(1338,6641476447008549404701),(1339,9445602259984048193684),(1341,633898146602623115823366406304),(1342,124807187701924),(1343,508963937061052424),(1344,124806717800596),(1345,8781690634858913120422),(1346,549710667369743580851375718438),(1347,8302021240249378193558),(1348,8892371100950437871782),(1349,8781690636508180562086),(1350,77380329122715877623849120),(1351,554003234286264358),(1352,1040432131183132807),(1353,9076662876011016405140),(1354,1031423832416747653),(1355,1108016912255041711),(1356,1107986125795221654),(1357,495453140528439334),(1358,1040435979809628310),(1359,62129319952471),(1360,508963939410493478),(1361,100609542119447),(1362,62129655570480),(1363,596741507091464576815783280772),(1364,9445602261084432236694),(1365,4169432590551519699012),(1366,8892371100948692893864),(1367,66497856563543557412733008),(1368,1013428677710069908),(1369,1085473625350619296),(1370,9076870068535266418886),(1371,9076838540037124833391),(1372,7969952822021810364549),(1373,9445669820575998296209),(1374,963869838073323654),(1375,117109263868038),(1376,35737684934685),(1377,9113736533434378395812),(1379,1080990366486618164),(1380,65894242622850078675615876),(1381,53332421566534),(1382,508942496181780497),(1383,2251609936497483573855380341899308),(1384,824258248953725061),(1385,1080989267109158966),(1386,125356540239926),(1387,125358553505876),(1388,62129185644621),(1389,77380144799411771899838671),(1390,125356406022196),(1391,62129655119889),(1392,35737819324445),(1393,51681207705638),(1394,9445602261084029599904),(1395,7859209291242790887558),(1396,815247201408401556),(1397,972877036052947077),(1398,7047444454062500708488),(1399,9445858986605231325346),(1400,8707854090377985540253),(1401,508963939007627272),(1402,743151119899574340),(1403,56826191711672146827321412),(1404,9076766473646993752159),(1405,382843355748802580),(1406,9445759907413227905192),(1407,869298093987987519),(1408,6510305342),(1409,123314603042287727034376258),(1410,4169459613798752714829),(1411,9261373529272213880982),(1412,16577372317),(1413,972895729160028307),(1414,490942942623146004),(1416,53332421550148),(1417,53332421550112),(1418,423388948212465684),(1419,1080990366486569012),(1420,14966276158),(1421,7382769726),(1422,7382769719),(1423,1040457421293019305),(1424,118210252169382),(1425,1013427027099943048),(1426,981897982156210240),(1427,3691388975),(1428,1013429776952729733),(1429,508960089911697440),(1430,5192893617573372682423985964941481),(1431,16107995241),(1433,999917878962151559),(1434,8187682863),(1435,972895729294246024),(1436,6308634671),(1437,33853944744784538091667500),(1438,131951059804241),(1439,4132561606655657517102),(1440,58830852235300),(1441,30239858483222),(1442,468430992672219143),(1443,468430992672809039),(1444,106115154485396),(1445,1080943081916432416),(1446,54429986775062),(1448,486445941273698372),(1450,106115154485412),(1451,1157525167309062198),(1452,468429892825489444),(1453,118760477474949),(1454,9445723861023552995476),(1455,876638),(1456,6308765755),(1457,8523265057398753345686),(1459,990910129817288852),(1461,108312969494662),(1463,74357461157846294518423702),(1464,56631157776446),(1465,968378385771700374),(1466,756683909819277361),(1468,972895727079120967),(1469,972895730300346391),(1470,1126029664315736221),(1471,62129319985231),(1472,1085497267333898397),(1474,7382483003),(1475,1085491218207924386),(1476,8892375605650314944687),(1477,981902380337037398),(1478,2150168177918171692144604718940204),(1479,50583642480708),(1480,106113677393948),(1481,1031444175731146949),(1482,549710667369743584149977751590),(1483,8412688192243149996164),(1484,508963937866604583),(1485,126456722956352),(1486,67074370428967),(1487,62128715882575),(1488,981897982156111924),(1489,12684107808),(1490,14942340134597927993410),(1491,14610298741271156064322),(1492,123709488275652),(1493,8449563661043385049253),(1495,70126220933327874010955926),(1496,3984965149814424215629),(1497,2292184663457042605729569818902594),(1498,609129975534914265385565995140),(1499,609136625549358428175966994566),(1501,35737819299862),(1502,130307430326404),(1505,463904850171019311),(1506,463906499438460975),(1507,463901001544548359),(1508,468430992672694351),(1509,109414628261968),(1510,972895729294057607),(1511,10847149425139122552871),(1512,15089819494550180372486),(1513,88255422209552704338296836),(1514,67077122302031),(1515,119859250946199),(1516,981897982156128310),(1517,2150187984051626197101273363628076),(1518,436900846606229533),(1519,67626878091351),(1520,1643872141999194156),(1521,103366241173661),(1522,72846303991414398502846614),(1523,8301904127414055993492),(1524,1126032413363544284),(1525,1013428677709955220),(1526,1153058959735431388),(1527,534854176681308413346918350992),(1528,132506520559785),(1529,999917878961823879),(1530,1067443828376248418),(1531,468429892288561160),(1532,609136020865042665328319053961),(1533,8892375604549394137252),(1534,756690505009897493),(1535,9076770962401871954055),(1536,1067410293070250052),(1537,9076798002144061571255),(1538,1035947774888738918),(1539,62128917299232),(1540,999917878961578119),(1541,7382507579),(1542,126458804101254),(1543,609136020532996765652402487430),(1544,74357424381469331744276614),(1545,16108011625),(1546,62129319977025),(1547,972895727750545543),(1548,633897237842002364170351968308),(1549,15436415081),(1550,8412728724637984661672),(1551,118757994430599),(1552,62870636653085369849487496),(1553,106115557031964),(1554,1126025815689494701),(1555,8302025731202809610400),(1556,7584096288),(1557,7584096285),(1558,8892375604550803300525),(1559,16107503721),(1560,1085497268072390820),(1561,720662262109577349),(1562,9076770979996407218326),(1563,7382720599),(1564,33853944744784538091667493),(1565,1153054011127783612),(1566,1153051262080164028),(1567,55531511914516),(1568,508966138433806372),(1569,9445858986602882359442),(1570,990910679573217413),(1571,972870438983278725),(1572,887312492832915590),(1573,135252212474006),(1574,123160269275341),(1576,1085493419378966716),(1578,1013430876733325493),(1579,53332622934045),(1580,8523368657784919343254),(1581,436884902009823261),(1582,436884901674262557),(1583,4362510365),(1584,1013409982521729088),(1585,9445818454207913902242),(1586,1031427680908943508),(1587,1126029663510429853),(1588,7932955736241568268438),(1589,12148039828),(1590,382841706011574301),(1591,8523233532201361793186),(1592,792726454291046533),(1593,87970997665813),(1594,6510329873),(1595,1130525566757953671),(1596,1153058958325850269),(1597,126456051867702),(1598,60477300727830),(1599,1013431976379072662),(1600,1044935730676441223),(1601,77379554490087314904318097),(1602,9076770979996205965462),(1603,609134207402535274839065378966),(1604,74357203029548196576247958),(1605,7121168344774156394517),(1606,972894631594926228),(1607,132506252386497),(1608,100066832949311),(1609,8302007727800557535380),(1610,9076798002144061571207),(1611,122608030015634),(1612,633898146602546547481936109730),(1613,1013428677844263047),(1614,720662262109503621),(1615,9445858986603217920155),(1616,1085495068914892964),(1617,70126147164364328817426564),(1618,508963937866866736),(1619,132507057561732),(1620,118209647952019),(1621,131954281095232),(1622,292763116192899092),(1623,118761551708317),(1624,14430150813),(1625,508963938873499696),(1626,1040457421158686884),(1627,1126023616666280117),(1628,549493036112338997),(1629,121506840191070),(1630,1013431976379072695),(1631,2028404388097684947838993942331398),(1633,1013428677710069956),(1634,55530706485316),(1635,14905446628856040955950),(1636,125906363785349),(1637,4990069519723467428909853051265186),(1638,9076770979996205891767),(1639,1085473625753395362),(1640,4362567709),(1641,8486515706432528638086),(1642,35738289143837),(1643,468429893161099300),(1644,53332622811168),(1645,131956831281231),(1647,12684107805),(1648,7969961814378463543431),(1649,123709488275637),(1650,14905478176593689354272),(1651,116010624778388),(1652,1013431426421997652),(1654,2150165702038314504837535380291612),(1655,1085473625350619281),(1656,123160269398222),(1658,609134207402548785637947490454),(1659,53330676531260),(1660,1013431426019131444),(1661,9076798001593970114583),(1662,6510092348),(1663,71939646596776409890603142),(1664,1031430430090764457),(1665,77380144848956864553672879),(1667,761196308023378055),(1672,792726454156722215),(1674,2150158272886700134584118252052486),(1675,468430992873914404),(1676,19949194683203772953444356),(1677,32038674285319895036256262),(1678,508967238012510256),(1679,972870438983204997),(1682,60479649800254),(1683,62129320009815),(1684,1008926177124515936),(1685,557138306424949827219380248604),(1686,999917878961954963),(1687,77379960327461936544841884),(1688,1044931881915957381),(1689,140753327849651),(1690,9445746396616157954241),(1691,860289795288826018),(1692,118211661512887),(1693,549710667369995814319500083332),(1694,549501284194779215),(1695,864795044384989340),(1696,8560329705974398263431),(1698,1819509227992162308),(1699,508963939410436158),(1700,3136216737647807332357),(1701,46734747271173),(1702,1112516666678870180),(1703,1008892638194090080),(1704,1085469776657326242),(1705,9076870068535266394151),(1706,1071983720276615337),(1707,74356280534697629862477956),(1708,123709488275589),(1709,9076870068535266394247),(1710,123705863176220),(1711,62129319895102),(1713,972894627567829125),(1714,72846304058985436283216034),(1715,1108003718115508390),(1716,1031427681043259561),(1717,77380144799410672119685280),(1718,118757994422408),(1719,17614319690372888063741565640496234533),(1720,743151119899574357),(1721,74357719601440902302277839),(1722,127555161366691),(1723,972894628238917765),(1724,8191327264456335212694),(1725,62128917299265),(1727,1130531065188163753),(1728,508942496182009901),(1729,508967238012370989),(1730,71335183677961894102401192),(1732,436895898468458528),(1733,743151120033816661),(1734,1315079681447600149),(1735,3394583752918373408805),(1736,88255274473445787856699396),(1738,74357129229051205103435926),(1740,995408780232728640),(1741,32040297616812779986280454),(1743,57180980633668),(1744,1819512527936544812),(1745,4169459613798886850622),(1747,5839003703),(1748,981897982155915292),(1749,7969754636150549676177),(1750,507587455961990950708201242668),(1751,62129319952449),(1752,1153058956178202789),(1754,121502813560914),(1755,454899300049502253),(1757,32038895677780574146437148),(1759,508942495712141344),(1760,79792941377658211776118788),(1761,2292174757518618429041630098505756),(1762,1067410293070004260),(1763,125905424113776),(1764,792729753027379335),(1766,9076622340864584360083),(1767,74357498236005667501695111),(1769,8560329633396966277175),(1770,8560329707623531487365),(1773,14905446628856040898589),(1774,1080989269927731296),(1775,103366241173651),(1777,18777576775420702713789970804409499692),(1778,14942245543610643791878),(1779,382841706145816605),(1780,4169432587251776741424),(1781,14905446626656480772125),(1782,7584096273),(1783,262470492295757778017409187846),(1787,8707854097524811120797),(1788,761198506106298407),(1789,6715317451105015078933),(1790,292764215905984532),(1791,15089945617330784911409),(1792,8560329635047307460663),(1793,72543961905605138991079621),(1794,116562259910788),(1795,5091456808033839826315145712574612),(1796,70126147164285704071454740),(1797,62129789829200),(1800,17614238568165740544017971682778382365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689477 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6e02784bf18f5 0x12fc3f281051089 0xc0c0c78303021e 0x12fe31187d0820b) (w 0x4142bc841115a5 0x18943ec4411809e 0x4d427a82228edf 0x197c04280770576)) (q (w 0x381c0b8816f18ce 0x1dbc2b580ef06ba 0x37542138cab0312 0x13bc1ed84110b8e) (w 0x60c0278611021e 0xc0c0c781050606 0x1dd42b384b2810b 0x3e467786a108fa))) (q (q (w 0x371c32a82bd0e12 0x17b45cd81058d0a 0x13c308810f0b32 0xf3c2f04303810a) (w 0x845c98017003a 0x1a841e3815b08fa 0x195415e870901f2 0x34c415e895087b7)) (q (w 0x18445f2811510fa 0x13bc5378a0f03ee 0x43c0428303009e 0x10446e38d648823) (w 0x21408784ef0606 0x317c41e43038d0a 0x2b2c67644118c3a 0x168c2d38cd90826)))) (q (q (q (w 0x22ec0c785790a9e 0xc0c027805b0c3a 0x13c1818411000e 0x35440f7821c8607) (w 0x7546b483511302 0x43c2f68dc70606 0x1a14042804f0c22 0x13c30889ee8607)) (q (w 0x13e08780850606 0x187c43243038e7a 0x13c2a0441190da 0x102c466892e8827) (w 0x104c6aa8b1f0906 0x43c042804f0606 0x323c40b404f89de 0x216027842103ba))) (q (q (w 0x562087c04f1041 0x1c1c0c180f51746 0x287c2c48bde82b3 0x216042882503bb) (w 0x146c2dc8571153d 0x1c2c415855d0352 0x43c0428825102e 0xf4425b8cc2810b)) (q (w 0x12342b884151192 0x6a428d85bf0b72 0x15ea181c3fb0aba 0x15c40ad84b50356) (w 0x175428d85b90b7e 0x104e402855d0352 0x16da042c1dd0109 0x21441244b3834e))))) (q (q (q (q (w 0x10841d6853a810b 0xeb60278863081e 0x13c4588d271151 0x297227ac085075a) (w 0xc9e0278421064e 0xc9c102842b14ad 0x214647804f0842 0x1c2c203432789ea)) (q (w 0x21b46938864880f 0x13d419384ef080e 0x101e24d868c864f 0x2a7a24dca4b0fc1) (w 0xd0466a44f58b12 0x150632d82048a77 0xc9a2a7c29b1549 0x237c5f4432783ba))) (q (q (w 0x15ee3428dc70aba 0x22c2082c62d0209 0x23cc027810509ea 0xc9c042804f10c6) (w 0x17b6210857a820b 0x28f2181c70b0605 0xc0c43688450b12 0x13c04283270bda)) (q (w 0x21b239ec1050706 0xc9c2f68d5f0606 0x41439e804f010a 0x1c1c2bd410583ba) (w 0x1d243268aa48607 0x7ac68d873b0536 0x11c451285fb009a 0xdb43338c3707f6)))) (q (q (q (w 0x231c3e7457b86ee 0x218c1ef80fb066e 0x75420780f505fe 0x187408285c91072) (w 0xf7e0278085064e 0x2044421869d10d9 0x187408284f50bdb 0x21419383df0606)) (q (w 0xc046a382f489eb 0x18ec2bd42f586e6 0xc7c6af86671246 0x1c02d84f505ea) (w 0xf7c181861d020a 0x8aa082c085064e 0x378c347422b859e 0x104a17ac227052e))) (q (q (w 0x22ac43389e90e16 0x16b218fc105009e 0x317c36a883d0a82 0x22340ce87d3143e) (w 0x13c455855d010a 0x1e62193c31f020a 0x34ac0ce80e7188e 0x214c62f851b0fa6)) (q (w 0x22ac0428da707bf 0xc9c45f831f009e 0xa4c4bd4413820a 0xcdc111885309eb) (w 0xbe40388bff03e2 0x1af436583e5085a 0x8143068beb15d2 0x104c41e80f518aa)))))) (q (q (q (q (q (w 0x201404283270c5e 0x13c455851b0aba 0xbd2193c105063e 0xe9c5ed85830cde) (w 0x1340838339067e 0xf7c4db833111ce 0x22ec43f805b08e2 0x22ac18188bf0b92)) (q (w 0x214193831f009e 0x1b2c4ed4107820a 0x41c41e81d518aa 0x22ac2ae8085064e) (w 0x23d2083c04f020a 0x22ac0428c130606 0x2160838105009e 0x2141d6840f0119))) (q (q (w 0x236087804f10c6 0xe6a083c18706bd 0x21217ac36d0676 0x213a18fc04f072a) (w 0x13c0468da7020e 0x3ec3e7408d863e 0x236027831f011a 0x31543618cb7102d)) (q (w 0x41e046831f0aba 0x23418f81591119 0x286c2db4159820e 0xbf47018481066e) (w 0xf940218bb71402 0x1af407a851b0022 0x315426386c70d96 0x13ca193c3730c66)))) (q (q (q (w 0x60c2db85711ba6 0x113c19b83730736 0xc9c5de83ef0dea 0x3d45f58c1d010a) (w 0x315425b86c30a36 0x41c046831f0aba 0x307440a81590c66 0x3182083c08d063e)) (q (w 0xf942168c1f17fe 0x2fac63586bd0d96 0x3d462a82050c1a 0xc7c046855d0a36) (w 0x8f46314159820e 0x1b0c11643278482 0xd7e19b8a1a845b 0x183c1bc858912dd))) (q (q (w 0x7cc038813b00be 0x1af436383e5085a 0x18345f58c6b15d2 0x157428d8c55040a) (w 0x41c18f808d010a 0x23618f80f502b2 0xbf206ec0b101b9 0x1fb2083c6f50bbe)) (q (w 0xc7c304872300e2 0x13c08786291baa 0x179a027c085011a 0x7f44c0410f87d2) (w 0x2e4c08387dd0792 0x1b2c26484c707d2 0x31545f586bd0d86 0x15742e3851b01ea))))) (q (q (q (q (w 0x13c18f8085011a 0x43e0ed810e820f 0xf345c981f913cd 0x2fac35e84c9098e) (w 0x18a46ea85c71562 0xc7c28d80f518d6 0x214046804f020e 0x2164b08448809f)) (q (w 0x1c02046c34119f9 0x10c2083c6d906fa 0xc3a0acc8c1093a 0x16044564205933a) (w 0x1b2c2b8850d0a32 0x2d7c08c86d30626 0x215431c863d13aa 0xd9c2b88702863f))) (q (q (w 0x2fe21b6c30f1af2 0x19e455a43a7899a 0xc7e18f88a2875b 0x13721efc4b70a25) (w 0xcd453543e5930e 0x46418c4335876a 0x181403082008827 0xa1452f44318c0e)) (q (w 0xca40b581528893 0x11c6379816b8182 0x10bc21a83c70969 0xa4400d824489e7) (w 0x142c367899d081a 0x54a148c4350176 0x6420645418482 0xca40b581530a16)))) (q (q (q (w 0xe3c416457b8de6 0x160e1bc89b50616 0x160e2c189bf0829 0x160c56a89f515b9) (w 0x1a6434a8cff03c6 0x54c2c386f7064e 0x3040b5811907e6 0x2ec2848c950202)) (q (w 0x132c4b3857b0d9e 0x67429a848d0306 0x16e40d384b517d2 0x154c36d84350b6a) (w 0x2e8c379416b885e 0x1b6c29a816b10c2 0x16c2a985b90306 0x16e464f896682d7))) (q (q (w 0x2ea2c1c5530db6 0x10d42bd86cf08e2 0x259c2a985b90db6 0x13044de44718b06) (w 0x20d444a8101064e 0x212c62f81dd0e5a 0x223c3798337118e 0x12d43fa87cb10be)) (q (w 0x14d40ce81a709e6 0x16e436d842f086a 0x11c40b585530b6a 0x217c027886082d7) (w 0x11c604d80a2864f 0x13060de81bf0d99 0x310a279c01f0a81 0x2dbc12245358db6))))))) (q (q (q (q (q (q (w 0xd6c3794541870e 0x31c289840d0a82 0x14d400c80c102a2 0x154c21a81a309e6) (w 0x132c36d86d312ce 0x1bda0d1c70b0b1a 0x1504279c65d06b6 0x5440638513081a)) (q (w 0x12d429a80190182 0x132c369842f086a 0x154c2dd89670356 0x1b6c63c870b0b1a) (w 0x1b6c26085530e16 0x660d184cb0da6 0x30641a805b106d 0x16c063c04f1039))) (q (q (w 0x13c02d878082a3 0x6c29ac7f90347 0x207a2a0c01f002a 0x6438587f915ca) (w 0x2b940a840198352 0x6402d804f0fea 0xeda00cc70b0352 0x2d541ab81d9070e)) (q (w 0x160e1eb8b508af7 0x161e3338a8f0dfd 0x31ba2fdc05b103d 0x18ee2e3860f0376) (w 0x1fe21c2c3851411 0x8407f464d94a2 0x1a662fd881c8d2b 0x1a763fc805b0fe9)))) (q (q (q (w 0x165a391c6d31999 0x1e744b68aa90232 0x16e420b85bf096a 0x2e1c0d480190e16) (w 0x16c13740198356 0x2b7c3d745979716 0x2a32396c05b114e 0x191c69986ef0d72)) (q (w 0xeec149881d0e5a 0x6428c817b0712 0x1c2c5c38ae50356 0x294434e417b8352) (w 0x19320bdc17b0d3b 0x5ec28d8019009e 0x1a7457285fa8033 0x6a438580190aba))) (q (q (w 0x2b942bd899482f7 0x1c2c00c855d0d3a 0x5ec447457b8352 0x1a743858ae504b6) (w 0x5ee0d480190aba 0x5ec28c811917dd 0x1a7457281ab0af6 0x6a400c855d0aca)) (q (w 0x1e409f40198e16 0x11241d1407981fe 0x1424363860e82f7 0x12dc26e41ab8d9e) (w 0x1ad417689c884b7 0x96419b84dd09c2 0x96c28486b91a9a 0x1b1c28442598c62))))) (q (q (q (q (w 0xfc12c881c84b7 0x2ff440943a38196 0x4fc01a881d04b2 0x11f40bd81ab0746) (w 0x294c2c785bd08f2 0x45c0898079002e 0x64385803717de 0x158429e85190352)) (q (w 0x103201bc5530aca 0x113203cc479003a 0x23b20bdc5530ac2 0x96619b835d17fa) (w 0x105c12c879d0899 0x14642dc858d0e16 0x205440e870b0352 0xdc12cc8130032))) (q (q (w 0x9662688258806f 0x11320bdc4a702f5 0x14640d485bd0b1e 0xe8e2a985610e16) (w 0x964268817b006d 0xda0bdc2590746 0x1574674858f1906 0x5ec28c81a90e16)) (q (w 0x10f41e48ba8806f 0x2ca4137801d0042 0x56c25a4259895a 0x163412c881d111a) (w 0xdc69a85b9082e 0x14640d4870b02f6 0x5ee2c78c82806f 0x9fc2a982c7089a)))) (q (q (q (w 0x252c1db879d126e 0x26541ab89b3144e 0x6a401b82e51082 0x21a01bc70b0a32) (w 0x115c57684ad18e2 0x4fc1ad896d1576 0xef41dd80d312ee 0x1c2c04e82bb00ee)) (q (w 0x2a1c010409d8352 0x29a407f8123081a 0x14646478aa7165a 0x112411e8233126a) (w 0xa941dd828d12ee 0x48e0d480370e16 0x34d42ae85530d29 0x6a449a8123096a))) (q (q (w 0xa944bb8519013a 0x1062091c70b006e 0x106212cc84b139a 0x96447688351392) (w 0x1b0430386110c52 0xcdc22489350032 0xa941dd828d077a 0x1bbc24681a90e16)) (q (w 0x23dc2878bf907e6 0x44c6b684cd00ca 0x34d40ad845301fe 0x24d406581230ac2) (w 0x1c2c15289770a32 0x1fc2091c1a9006e 0x404089879711d6 0x640918139183e)))))) (q (q (q (q (q (w 0xeec1b389350a32 0x6a401b870b054a 0x48c6388d1e8247 0x6a438582a50892) (w 0x5aa091c0370a32 0x25b43ce42598b1a 0x9be3858015002e 0x1fd41d1c0d711d9)) (q (w 0x56c3f287e10f7a 0x34d419b835d12da 0x146400c85610f3a 0x10660d489350e16) (w 0x15c46d480d71629 0x34d42de853d0aca 0x330c15e8781096a 0xf341e483bd0706))) (q (q (w 0x8400e8bd912da 0x9bc20c843d1742 0x1c2c12c80190246 0xdc04e81a9126a) (w 0x293c56f41238a32 0x40447587a510b2 0x1e8a137c3670a16 0xe4413785ed15be)) (q (w 0xedc04e89350032 0x294c01b83bd0526 0x16f423c86f10c8e 0x1464091858f0352) (w 0xedc3e3832f0e16 0x1c2c01b896d077a 0xe0c475409d8352 0x4043f287e104df)))) (q (q (q (w 0x112410d44198a16 0x1d468f803f054a 0x44c20c8433013a 0x16f423c850b022e) (w 0xdc49a81230b1e 0x1c2c28c81a90032 0x27635c8b06806f 0x19b438141238dde)) (q (w 0x1f1c1c642a58afa 0x2944187827f0833 0x464369831505ba 0x9fc16e84188893) (w 0x1bda20cc30f062a 0x2c64286457b8e1e 0x17b635c86c30daa 0x142234acb43073d))) (q (q (w 0x142234ec6bf0d96 0x212a396c3cb079a 0x218239ec84d00b6 0x194a3f2c3270062) (w 0x2c123fac74d0f16 0x15e454f44998932 0x1eac14689b09067 0x1ec23d5c23303f6)) (q (w 0x1d443e48558942 0x283c0fb82211342 0x16c027889090af 0x1c963928b7290bb) (w 0xaf43e38d010c5d 0x182a435c21b0442 0x302464c1bb037e 0x2a0a46fc837009e))))) (q (q (q (q (w 0x30c2473c1bf0376 0x7c3bd48f38caa 0x1ef2482c01b002a 0xe7c3c081911962) (w 0x1dc1498bf70f3e 0x1e544ac8d7500ca 0x7c00d80150346 0x248e26284c0922f)) (q (w 0x29443cb8373122d 0x23cc3bf890514de 0xfcc11d81b913c6 0x1e5436786070c16) (w 0x6c00f80150346 0x1e5a48bc1bb037e 0x24961b3841306e2 0x27a48bc9171009))) (q (q (w 0x27e0df81bb0036 0x6c00a89170f05 0x18a43bd4917803e 0x6c00a801f125b) (w 0x1e3c315877a925f 0x1e5c08c85ec9267 0x32c3f8834111da 0x8c2b38c8d1256)) (q (w 0x13146588923176a 0x7c00a87810a2e 0x7c00a87830036 0x6ec0de89250036) (w 0x6c00a801f0f06 0x6ec0de89249247 0x150440286cf0f06 0x252600f801b002a)))) (q (q (q (w 0x20064ef892d1001 0xf5c20a849d1265 0x5400f892f0efe 0x2042496c6110036) (w 0x16dc383848d1002 0x7c0ce85650b72 0x20061f9801b002a 0x2c9c1258dad0879)) (q (w 0x216c463896705ea 0x20040118153030e 0x7c2b8858b0b0a 0x1fbc120801b002a) (w 0x54e28c84031016 0x1fcc38d80d51a95 0x140c26042f5830e 0x40c17a87bd1002))) (q (q (w 0x2b8c4f286d5009a 0x14640a98701119e 0x104c3cb892d0ffa 0x8ec0dd81bd071a) (w 0xfcc3c187ef0482 0x1b3c47384031246 0x5448b8541100a 0x54e4a4801f0036)) (q (w 0x31f217ac5710411 0x1e5c080841386e6 0x146417a8cbd0a16 0xbd600d8015003e) (w 0x17fc17a8b1b0ff9 0x1e0c0a98665122e 0xbd600d8015003e 0x540de801f1249)))))))) (q (q (q (q (q (q (q (w 0x1e0c17a81bb0036 0x54c48b88050bfa 0x14d400f801b002a 0x54e00d8015003e) (w 0x6f60dc81bd13b5 0xbd60df81b90bc5 0x6c00a801f0345 0x282c606850e8983)) (q (w 0x145c26286d30232 0x2f241fb84148a07 0x32c457080228a83 0x543c085030f2e) (w 0x54c2f5801b003e 0x5400f87830f2a 0x6f43f045fd8036 0x7c3c085fd037b))) (q (q (w 0x1f822fec01b002a 0x231c3cb45ff98d6 0x6c00a801f0f06 0x3b401189b3066e) (w 0x5400f801b0fc2 0x13043ca8a510bfe 0x17fe00d801f002a 0x10f23f9c65f0bcd)) (q (w 0x2c0451148018996 0x1ff41b98ba50786 0x202c3f789430e0e 0x11b449043c3887e) (w 0x24e435586d70bea 0x1fbc1b988db0cce 0x1d341e188111016 0xce419f87bd198e)))) (q (q (q (w 0x202c47683370682 0xb3430e8bc5087e 0x7c00d80150f2e 0x1c6c0f489b68787) (w 0x245e40587ef198e 0x72c0f481b50611 0x1fbc3a387350e2e 0x20423841b59016)) (q (w 0xa7c3cf819900ee 0x2414215823b0526 0x1e0c1668c6d0f7a 0x17fc32687970bfa) (w 0x7c00d80150982 0x36448b881112f6 0xb345e283c301a2 0x17fc32687970bfa))) (q (q (w 0x7c3c181530982 0xa8a238c01b002a 0x7a438b818b0ea6 0x6d41b489a30736) (w 0x245c4cb87ef0492 0x2f141e180d101b2 0x17f43c18153059a 0x13042ff864d0f2e)) (q (w 0x1a1400f801b002a 0x36448b897b08e2 0x54c5e283c301a2 0x1e5c16685fd0f06) (w 0x6c00a84c10c9a 0x36aa0dac5ff003e 0x32c18387dd0202 0x1ff43cf851911da))))) (q (q (q (q (w 0xe6c0c1818f0316 0xb343c1879506e2 0x54260864d0f2e 0xf0e2ff801f0036) (w 0x23f408082930521 0xb8c4088667060e 0x26c2db8707091a 0x10f42c682590716)) (q (w 0x17ac120823b046a 0x1e0c1b9851902a6 0x7c00d80150f2e 0x23aa11ac19d0aca) (w 0x163c212850b0202 0xdcc2b2819d046a 0x1e5c16687830a32 0x8d600f801b002a))) (q (q (w 0x2c0c595839711f9 0x8ee40587ef0cce 0x22f41ba86ad1351 0x1f7411d8dc70efe) (w 0x1fbc1b98b011242 0xce419f874d0bd6 0x1ef411a87fd178a 0xb340a985fd0682)) (q (w 0xf0c405864d0f2e 0x1e0c2608795036a 0x17fc00d8015003e 0x90606884a28477) (w 0x1e5c11d86711639 0xd043de82350ffa 0x54c2ff864d0786 0x1e0c2608795036a)))) (q (q (q (w 0x54e00d8015003e 0x13720dac3ff0e2d 0x187420e4235897a 0x1dc53f879e8477) (w 0x6c00a801f00ca 0x41608287f88523 0x251463a826d0f1d 0x5400f80370ffa)) (q (w 0x1ff2136c1530036 0x9b42c082e3806e 0x1f7408082190046 0x54c28b8383060e) (w 0x7c00a8781059a 0x17ac3c081050036 0x41600d801f002a 0x11140e281c70f11))) (q (q (w 0xf5c2c18cd7083e 0x86c3bf80650b86 0x4243f182bd0c5a 0xe0c18387dd0206) (w 0x1fbc0dd81b90d0a 0x187408282cd02a6 0x9b600d801f002a 0x17c44c886d71971)) (q (w 0x8ec1ec83d30782 0x86c25080650522 0x202c0dd81b901a6 0x268c1368811020a) (w 0xb3418381090206 0x1ff2069c61d0fba 0x1e7c0a980371bda 0x54c3ee80d30576)))))) (q (q (q (q (q (w 0x5408286a90f2a 0x9b4408801b003e 0x11e420640d38706 0x1e5c5288534820b) (w 0x5400f80d30477 0x126c0a940d38036 0x1aac5ea40d381a6 0x19c41fb861d0bea)) (q (w 0xdc3ca40d381a6 0x7c06987fd0982 0x34e0a9801b002a 0x9b60df81b9133d) (w 0x54a148cd9f1241 0x20045da43758722 0x5400f860f0806 0xe2e0df81bb0036))) (q (q (w 0x6c00a801f0475 0x138c3fb80228477 0x14f449584e70fe2 0x127428b8c070b42) (w 0x1e543c084c50476 0x6c00f80150982 0xfcc4c585e68477 0x1b3c1c588e70cbe)) (q (w 0x2abc3338665100a 0x14f42a387bd06ba 0x6fc0dc823b0b42 0x1e541ba87e9093a) (w 0x6c00f80150982 0x239c40241bf8c4a 0xe2e55786670cca 0xe5e3a187510541)))) (q (q (q (w 0xfcc3de835d0715 0xdd43f489df0a8e 0x168429e84c10f2a 0x5400f81bf0efe) (w 0x8ec24e86250036 0x8ee1be8b84837f 0x13b20dfc581037d 0x113c05643758abe)) (q (w 0xb8a1c5c3ed08b6 0x542608795037e 0x173a0dfc01b003e 0xb8e358853d12b6) (w 0x1dea0dfc1bf02a5 0x40447587f11396 0xf2c65e850b0f2e 0x1e5a1e1c519037e))) (q (q (w 0x40408c842593ca 0x1e62227c571087b 0x113c28786cf1b5e 0x61c6d483c30ae2) (w 0x10cc1e584390a32 0xf0e0df83cd085a 0x10e41e1818f1a51 0xde40df842d0866)) (q (w 0x8c1a087f08787 0x31f2227ccb1139e 0x11c6333893916f6 0xf0c28c8c071a51) (w 0x6fc21c8433085a 0xf2c21e850e8947 0x15c425181bf079a 0x1b3c49c8798887b))))) (q (q (q (q (w 0x109221ec571087a 0x142428586d30202 0x6fc1e683cb0946 0x2cac6944425887a) (w 0x142c49087810a32 0x404236844f0536 0xc1c2fa839b073e 0x1abc3558529178a)) (q (w 0x186433388db170a 0xf2c1e483bf0eee 0x10e4219842d0786 0xf0e212843d037e) (w 0x1464227c5811a51 0x10b421984390e5a 0x1e5c1e1879888db 0x109423686d30d9e))) (q (q (w 0xf0e1bc81bf087a 0x10e421985190b25 0xe0c3cb4425837e 0x10f2236c119087b) (w 0xf2c287843d8da6 0x109423681bf079a 0x109421e8512884b 0x6fc1e683cb08da)) (q (w 0x18141448680884b 0x164c28942898c16 0xf0c01b8b24887b 0x6fc21684390866) (w 0x34a421289a688db 0x10e4219842d08da 0x11b422744a3837e 0x6fc21c8433085a)))) (q (q (q (w 0xb5c5718796889f 0x1b3c30786cd03c6 0x24e438187990cca 0xf3c25186d5089e) (w 0x6fc21283cd0796 0x1b4c58e8796889f 0x128e36787990cce 0x2c9425180371a51)) (q (w 0x10b421c84330786 0x46421e44a3837e 0x10e421983cd0796 0x2adc3cc443d837e) (w 0x144c2b889390e06 0x268c18381e30202 0x11b421e8797059a 0xf2c1e7844f0fe2))) (q (q (w 0x128c21281bf079a 0x18140fb8632884b 0x146c1ba443d8c1e 0x10940d18b8a86eb) (w 0x6fc21c8433085a 0x1b3429c8020889f 0x2832236c5c70806 0x1d2a251c71f0992)) (q (w 0xf3a260cda10452 0x143464a81130846 0x108e36386bb0a2e 0x138e07080f10f29) (w 0x14a608881150f29 0x14d628d83d7111d 0x157e039806d0f29 0x17c603880750f29))))))) (q (q (q (q (q (q (w 0x17f663680d712d5 0x17fe36286e105f1 0xeb2121c24309b5 0x97c50343ad8806) (w 0x190212ac23304aa 0x11fc051425f8086 0x195c2f040a3815a 0x1edc16e824488ff)) (q (w 0x193631683da8c83 0x143c29684811725 0x1aa636784c507e2 0x1b3c30284850a11) (w 0x120c242850a8d77 0x1cb66e78bb68dc3 0x1cd63678403145d 0x35aa3a9c1890b51))) (q (q (w 0x171c43c47898ab6 0x23cc5d588fe8f3f 0x1ef62488dc28f6f 0x137c26e83d103cd) (w 0x2ee2c680ba83cf 0xf2a1bac0ef06e9 0x324a3f4c03f017a 0x15445d047ef87c6)) (q (w 0x12b42538ba08ffb 0x10bc2b180829003 0x158e03888128107 0x202e08b81130fe1) (w 0x2e82005c00b14d9 0x9645298cf91ad6 0x12942558ba0917b 0x16e42df858d11cf)))) (q (q (q (w 0x245e27788de920b 0x241452987890ff9 0x92462047898a2a 0x6da3fec64b154a) (w 0x25b44a549058812 0x253c3c442ad855a 0x62c4c647899072 0x249617080c89247)) (q (w 0x2f428685330d99 0x30c36640bd8172 0x139c274852f0d52 0x171c36784c5017a) (w 0x30e36783ac817b 0xeb65c9865711fd 0x1fc405e80c31742 0x204c4218d411baa))) (q (q (w 0x1f841d486250b8e 0x195e28b8add0c22 0x972354c0130179 0x6dc3668681047a) (w 0x325420485330c1e 0x6de36784c50592 0x13a401f8cb51025 0x1aa40db87f107d2)) (q (w 0x6de2e384c50fc2 0x1fc4204880b0a1d 0x18a4409423d8d9e 0x1174496c5e104bb) (w 0x6dc5d08b9309ca 0x1aea0dbc5c7098a 0x13140db840304ba 0x13a20dbc5170b8e))))) (q (q (q (q (w 0x145c07180bd1726 0x35046ea87f1098a 0x189c06185c70fc2 0x291a05ec813036e) (w 0x14442f186a30426 0x1b8459984790fe2 0x108c40986850b92 0xfa440585170a16)) (q (w 0x1bd40ca874e836f 0x198c36d87c11072 0x3202109ccb10606 0x1b4c28182c90892) (w 0x84a12ec517098a 0x9744168b9306e6 0x20ba05ec0bd1026 0x204c28b80bd07b6))) (q (q (w 0x2f634285c90a22 0x20bc1498195073d 0x32c41ed86a30f82 0x20b441c83830a22) (w 0x6dc369858f08f6 0x202c05e8c850dc2 0x1a142e484c50a2e 0x20d205ec81307d2)) (q (w 0x146c0dbc8370062 0x145c28442138a32 0x29d4421425d898a 0x22f4253882f0f82) (w 0x16bc2d980370aca 0x16821edc8df0b62 0x14f424684238b02 0x1d4a1edc3db1072)))) (q (q (q (w 0x15643e0853d091a 0x33e441c84511742 0x1b4c60143db87b6 0x19543db88128893) (w 0x972228c3a915ba 0xf4c270425d8d9e 0x16c63338da28b5f 0x173c2e986871871)) (q (w 0x11ac29e84e507a2 0x6242d385a319b2 0x32c426286570f82 0x237c41d88310a2e) (w 0x194433a8be08d77 0x19bc16246759676 0x174c1288675054a 0x2ea441c474f8b9e))) (q (q (w 0x11041ee85a1106a 0x111e1e888df088e 0x20d45d4849d1071 0x1a4c4e483d111be) (w 0x173c22389210492 0x214337866d058a 0x1c0c083883f1062 0xe0c38086d70d56)) (q (w 0x1aec41c47538b92 0x1b5c35587031752 0x1ede46f83830e02 0xf443db89c91069) (w 0x94433a47b78b92 0x20c43db85cf0ba6 0x1aac3818107107e 0x1d4c1c187010dae)))))) (q (q (q (q (q (w 0x20e42ae85ac8ceb 0x191c222844b0b42 0x5a422388350b9e 0x233c3a988430cea) (w 0xe0c38086ab0daa 0x1f04463882e888b 0x159467c83371932 0x1b545f48a7107b6)) (q (w 0x19543f083830e02 0x1f04149885a888f 0x2fa41ed85650d4a 0x1c0438186d50cca) (w 0x20b400c882f06f2 0x2f1a223c655088e 0x16041044675968a 0xab638482ac8ea7))) (q (q (w 0x17d23dbc58118ad 0x2b343d1492f87e6 0x346a499c183034e 0x10ac626494380a2) (w 0x25263ef8422928b 0x1e4a4a5c9dd0e01 0xf4c4f6479396c2 0x30e31380c292b3)) (q (w 0x1b6441783770e99 0x1f0438186fd1702 0x105429e854708de 0x15f4247878b0b42) (w 0x20fc4188b3b0ca2 0x34624adc6470d0a 0x107c20a802b0096 0x15143ef84bd09c2)))) (q (q (q (w 0x173c128895b02d2 0x188c588883119ae 0x19de33b870092b7 0x2420084150b36) (w 0x1ca43b0878d01b6 0x36e3a2876b0e92 0x123c37e846f0829 0x100420d47298afa)) (q (w 0x36c3b08001004e 0x29b42a387290ed6 0x1ac42e18959138e 0x2724588895b0d56) (w 0x237c277883f1062 0x36e41d86230d0a 0x94459d81890aed 0x170c5a885410ba6))) (q (q (w 0xfbc11e843f107a 0x3114071890d07a2 0x145c33184e709ca 0x20c406d8835098a) (w 0x1a1446f883b0c46 0x196c5d186f68ec3 0x22f44178ba10306 0x84c01b8cf904b2)) (q (w 0x188c3b088390286 0x1d8634288df1076 0x1422486c37119ed 0x1002094c5130252) (w 0x256e20a841f0096 0x25c62be848f0b41 0x3502130c261010d 0x16e24c3c5c70c52))))) (q (q (q (q (w 0x20b21edc5bd07b6 0x2cc26145b98706 0x8ec49040b38a4e 0x170c3fe85f70932) (w 0x102462c44998cce 0xb7c08d83148987 0x1c241fe45278da6 0x1fc40718ab087fb)) (q (w 0x26560798ab89317 0x158c28b84c51316 0x32c43db87c08ac7 0x38c273898b8a7a) (w 0x268628b84c50fe2 0x30243d1857118e9 0x2682036c51700da 0x145c262806d132a))) (q (q (w 0x1b42b1883880db 0x158e29e87b680db 0x35643e08c451072 0x202c28b84c51962) (w 0x204c31680bc9017 0x262c35d80bd89ca 0x1aac3818517098a 0x20b41c187010dae)) (q (w 0x111c5de85ac8d77 0x50c6ac855d1752 0x1c0436a86bb1072 0x1aee41683830d0a) (w 0x1c343c4498b8ae2 0x257a386c839105e 0x1574379478981de 0x1f0446383370286)))) (q (q (q (w 0x160441c870d0f12 0x262c28686b90d76 0x1b428b84c5105a 0x1d82036c6851016) (w 0x145c2628663017a 0x202c26286d3190a 0x1432036c06d0a2e 0x30ac41c40bd8d9e)) (q (w 0x1b4421882f006e 0x30a2331ccb10f82 0x1f040368843032a 0x36ba35dc6631962) (w 0x20f41bc85b116f2 0x356455880e3047a 0x210c33186bb1072 0x202c28b84c500da))) (q (q (w 0x93c2eb406d8cae 0x16342c78ba0847b 0xa9424c8bb28caf 0x20c44218ac7093a) (w 0x1266580883d107e 0x15fa331c3e916cd 0xa34340457f891e 0x4c07580828d77)) (q (w 0x18a42134083833a 0x116c1f644278b8e 0x4443c0403d807a 0x95c69b445b822a) (w 0x1c3610d8257864a 0x202e26f86b505dd 0xc62267c4cf1309 0x1b440fd822f051a))))))))) (q (q (q (q (q (q (q (q (w 0xc96192893c851b 0x2fc19280c51539 0x24f405c8a9c817f 0x2fc366832b065e) (w 0x2fe16b85c70da2 0x7642f1826313a1 0x7c2e381fb048a 0xb5c6e640c5817e)) (q (w 0xbf2192c6d1018a 0x98e0ec85e304c6 0xc941318a970489 0x7c05f80c50c0e) (w 0x2fe16b85c70da2 0x3160ed8a5b1529 0x6e40df88f31021 0x76452d8262864b))) (q (q (w 0x2da131c2d70b8e 0xb5c2e386d103fe 0x2dc43e877a816f 0xb5c2e380c5017e) (w 0x11fc00e40b7864a 0xcbc36684c71726 0x180c205805f0632 0x2e24616824505ae)) (q (w 0x1b4405b809f0b8e 0x27dc1e440c58cf2 0x2c7c3bd43198bca 0x182c0ff831903b6) (w 0x27c2e380bf018a 0xc62062c6d1016e 0x18140ff83cb03b6 0x27c05f85c70c0e)))) (q (q (q (w 0x1e3a192c6d1016e 0xc640ed832f889e 0x17c14689e28817 0x171c20581ff10f2) (w 0x2dc04f80bf05ae 0xc9406283250da2 0xc640ea863e80bf 0x1dea04fc5c7017e)) (q (w 0xbd43038697043a 0x6e40dd81bf1022 0x171c05f809f002a 0x10243ae409f8da2) (w 0xd4417e40b78da2 0x3161e4804116d6 0x914062863f0bc9 0x2c7c46481fb04c6))) (q (q (w 0x2fc16b86d10c16 0x171c02f80b7013e 0x132c37286cc818b 0x296c1f382fd002e) (w 0xf2c0ed85e50bc6 0x27c05f82d70da2 0x31420185c7016e 0x9b465140bf80be)) (q (w 0x27c05f80150372 0x17e2e3805f016e 0x20aa04fc1bf1021 0x2fe02f86270c52) (w 0x1fca062c4cb1371 0x98e0ed801707ce 0x31413185270849 0x180416b85c70da2))))) (q (q (q (q (w 0x2fc201840900be 0x17c314881c817f 0x1844018881e84db 0x9b405f805f0c52) (w 0x18a440f804f017f 0x117400b426d80be 0xa36331810f0a5e 0xf8c275856902ad)) (q (w 0x128c236853905eb 0xa341e5811b0e3e 0x100c2628ae70d9a 0x1b4405f826d0812) (w 0x189c04f82d70b8e 0x131417a40bf80be 0x15ac2bd426d8a72 0x55c1b186611692))) (q (q (w 0x9b401084850c76 0x28c428985390a2a 0x189c08d871f0946 0x131436680bf00be) (w 0x9b636885c705ae 0x43a146c4250f1d 0x1aea087c6630dc6 0x183c63482f5890a)) (q (w 0x1b4408e81ff0a26 0x43e07e810e83ff 0x43c14680e904d9 0x1b4426286cd03fe) (w 0x17c31382d70b8e 0x159c37a410f817e 0x18a4027881e83ff 0x275a087c10f00be)))) (q (q (q (w 0x2a42136c38706ae 0x9b4445428d822a 0x17c313809f05ae 0x27c1368a9c85fb) (w 0x25d218cc05f0c4e 0xc6405c832f06ae 0x189c16b8b4905fa 0xa3419740b980be)) (q (w 0x17c31382d71992 0x1f5a17eca9301c2 0x260417b41fb83f6 0x98c0fd860f0cfe) (w 0x31408e832f03b6 0x27c16b85c70da2 0x1a6405f805f0c4e 0x2fe087805f0c52))) (q (q (w 0x18a405f811b0d31 0xbf202fc10f00be 0x17e02f80b90da2 0x178205cc18b0f61) (w 0xc440e40bf9726 0xf5c4d64031903e 0x15442ad844c821f 0xbf616e893e83f7)) (q (w 0x195447f880f11e5 0xbe416d844e8633 0x2852192c2ff03b6 0xb144a543638cbe) (w 0xa6c1b189c91076 0x19b436a86d71242 0xde438187010cde 0x195c5b08cf9087e)))))) (q (q (q (q (q (w 0x20c441f85710b1e 0x2ca21b1c06d106a 0x6fc6e343e38176 0x102e2ae8ce8837f) (w 0x27a212c55d0b21 0x464294444f8fc6 0x11b60dc87e888bb 0x149223fc1990cd1)) (q (w 0x146429a44a39496 0x149628d87888997 0x115a0dfc1bf1215 0x188c5fb41bb8376) (w 0x14a631b87f488af 0x3262297c11519c1 0x1c1c53d45358e12 0x90e1eb82428a73))) (q (q (w 0x10622a8c36f0d29 0x1b4421e44199896 0x2165a08084887b 0x26a21dc1950875) (w 0x26e05680a50502 0xa06426897b10c1 0x1a8c303827d0861 0x122e252848a8863)) (q (w 0x1f4a2b4c61d1809 0x5c19745918c3a 0x203400686b68c03 0xf343918796801b) (w 0x12944aa46038796 0x16c449460b8956 0x362231dc89f0c6f 0x16c430463f892a)))) (q (q (q (w 0x1c1c61e465790be 0x12b62568c048cc7 0x19a602d804f1129 0x19a44508cb11129) (w 0x1a5e36988528d2b 0x142c08280590279 0x20f41b0847e820b 0x40408b88eb0872)) (q (w 0xde42248853020a 0x15542db870b10ce 0x16344b38537029a 0x16c4508565100a) (w 0x129c25641058342 0xf4432f8462829b 0x82c4e384db1166 0x1c0c46786d719b6))) (q (q (w 0x10fc45d887f0e02 0x204385886706f2 0x16fc2b8858f180a 0x1184082814d0b6e) (w 0x6842b2815d0b32 0x228428c805b1142 0x163c2db410580b6 0x41434a414d894e)) (q (w 0x68633488a0820b 0x1d5a231c19d0f39 0x1b0c35c842b18ee 0x219c0c589b48857) (w 0x1ed4231833706ba 0x67420b4463820a 0x159412c8463180a 0xa7c49144178342))))) (q (q (q (q (w 0x1c2c4338707117e 0x146408287b5082e 0x196412241058342 0x15a220bc6c905ba) (w 0x11f43ba85670aae 0x195407c87090d42 0x306c15e88f50c22 0x12dc6da40f99826)) (q (w 0x265c066891288c7 0x265401a8ce6895b 0x2a8c27c453781ea 0xfec2bc8b711482) (w 0x3c40708d5687f7 0x92c1a444f985ae 0x12ec25e83c08693 0x25ca2aac4e109ba))) (q (q (w 0xd244c7456985ae 0xe0c4724349921a 0x185630a8b508cd3 0x1384536844b1321) (w 0xae4157469587ae 0xae61b38930855f 0x32f2351c019105d 0x1b8e20186cd8b1e)) (q (w 0x18ac06d87ab082d 0x1ea403688350fc2 0x1b9640988df0232 0xfcc21e82f50a25) (w 0x233424e883b13be 0x259436486e51086 0x46441a87a9061e 0x7dc36888df00da)))) (q (q (q (w 0x31c409d42f59026 0x106420487f100ea 0x283c36881190eda 0x20e4109881303ee) (w 0x237a109c8df05ea 0x105c56e42f58232 0xbd43d487ab11ae 0x1f8440982130c22)) (q (w 0x46428c88068427 0xbd61c88a2d0da6 0x179c69f82150585 0x144453886a50bc2) (w 0x136c4e383d11392 0x67429e8cf90dc2 0x50c1ed88090b6a 0x239c36184b70d8e))) (q (q (w 0x46428c80bb0a1a 0x166436986850722 0x111c3b042c385ea 0x15c42cc86850286) (w 0xb0e16181438b1e 0x1e4a17ac48f0b4d 0xde44c78cfd0496 0x63c31f8b131062)) (q (w 0xb0c41c8213107a 0x237c16188390b02 0x15c465e88388587 0x16c449c8c1507e6) (w 0x6dc1bc8213107a 0x84c1618843162e 0x1b446f41b789a2 0x31d20dbc1b7106a))))))) (q (q (q (q (q (q (w 0x1d6442142c38b02 0x20f43f08cef0232 0x84c1d481b7105e 0x20dc16187a30b02) (w 0x6dc3514213922e 0x18c20dbc2131072 0x84e2f085e703ae 0x171c3028bcb0bc1)) (q (w 0xf6e3328ac70d9e 0x1bfc20bc6ad12b1 0x20c42e483db1766 0x1274580806d106a) (w 0x127421143db9086 0x111e41c88430833 0x143641c8581119d 0x25643a287850c9d))) (q (q (w 0x1a1406d85c90a1a 0x20d4418883f088e 0x20e40368b0112e2 0x2c45a283c0888f) (w 0x7a416a83c08a1b 0x1704286830b060e 0x18b44ae85e10c3a 0x136c41d851107a2)) (q (w 0x20b441f89c709ba 0x1a1441a8813036e 0x125401389908a1b 0x20f22f3c4150836) (w 0x78c1f985f31512 0x187421f88fa8c9f 0x1a14418883f08a2 0x179c327883a8d47)))) (q (q (q (w 0xf042aa86a3021e 0xc1c37f8275009a 0x1ad435684bd060a 0x25c441a883f0a1a) (w 0x20b441c806d1602 0x312286c447036e 0x78c5d083050596 0x1814303865f0806)) (q (w 0x1b3c2e3862907b6 0x43c3328ac71076 0x210c46b849d1c16 0x6dc41684470a1a) (w 0x1b44b888351026 0x6dc41683831072 0x109c6fb8cca888f 0xea428886cf0b8e))) (q (q (w 0x235c312862315ba 0xd221d4c7e10c22 0x20b441f8581108e 0x2e044178269036e) (w 0x20d441c85470f82 0xd26223853d00da 0xd4c5788d7f0de9 0x14f440987e10692)) (q (w 0x20d422385470f82 0x20d406d883900da 0x36a1a4c06d1072 0x18b406d450d8caa) (w 0x204c41a850d0692 0x111206dc06d1072 0x20ec0db882d0b02 0x151c3e083a90693))))) (q (q (q (q (w 0x204c223853d106a 0x14a2222c83900da 0x8ec7058381049a 0x1266563849911fa) (w 0x11142e48629107a 0x151c3e083a90a8a 0x204c223853d106a 0x127403681b7105a)) (q (w 0x111641c80db1086 0x6dc41685eb0931 0x16e224cc843093a 0x60c0b7450d836e) (w 0x266c0a78cb508da 0x2e841a983d1018a 0x100c0f989d3082a 0x1994302860707e6))) (q (q (w 0xa941ed8bb30cbe 0x261c2e384270a1a 0x172424c883d0d9e 0x14fc2a288310fc2) (w 0x20d42a387c10752 0x1b440984470a7a 0x20e406d8843093a 0x1f041d48349088a)) (q (w 0x20d4223853d0a8e 0x237c41c881300da 0x29b41f983de81b7 0x191c087414f93be) (w 0x1c1c34286a51832 0x40463e434981b6 0x33e41a486650dc2 0x5ac47385b50a7a)))) (q (q (q (w 0x36c4c682930e0e 0x20d40db882d06e6 0x1584440416b80da 0x1c1c2288add0956) (w 0x50c0b5434981b6 0x20bc03685190692 0x237c06d819d0306 0x1c1c28c88bc8287)) (q (w 0x50c0b5c0db11be 0x146c28c80c08287 0x50c40940c181b6 0xd26556891a8287) (w 0x50c1c8894f02d5 0x2b320a1c0db0b32 0x6aa0b5c3710316 0x1994563830b03c6))) (q (q (w 0x20bc209836306e6 0x210c06d80c1006e 0x235c0db882d11be 0x9341cb43a98286) (w 0x31fa1cbc68d0d22 0x237c42180db06c6 0xea4080814311ae 0xea401b882e8753)) (q (w 0x235a1d4c0db11be 0x19ac2db43db8286 0x100c67c848d0942 0x20bc1b180c10752) (w 0x237c0a18843006e 0x210a1efc0db07b6 0x20bc1b981431266 0x20b406d88df006e)))))) (q (q (q (q (q (w 0x114c4964427836e 0x27242e383d1096a 0x16dc1f983df082a 0xdc4178363084e) (w 0x50c421806d106a 0x237c2018cf907b6 0x111606080db0752 0x20044b387c90189)) (q (w 0x171c21385b7088a 0xd8c1ef84151392 0x33e40608037105e 0x1b43678403106a) (w 0x36c0db83db11be 0xea41f981431086 0x1aac1c186fe80db 0xfcc0db882d0bea))) (q (q (w 0x2c5c563883d0752 0x2212036c14300da 0x11ac4c940c18b02 0x23b446786fd068a) (w 0x138435684bb0882 0x151c2d080d71376 0x50e44287cc81b7 0x21a0dbc2db1bbd)) (q (w 0xaac57680ab08aa 0x157c05242ab8466 0x21c16384a70126 0x15842a9827f1716) (w 0x24dc49a83b7144e 0x1a141ab870b1082 0x3c43ca80ed0ff2 0x29aa043c1a901c2)))) (q (q (q (w 0x24d4052c2ad1472 0xb1e0d483571082 0x21e3fc8087114e 0x29615e83570149) (w 0x223a1b1c91b15f9 0x160440f840f0e26 0x25dc1de87cd0306 0x1c2416380a5113a)) (q (w 0x258a163c7f906ae 0x92c56743a98e0e 0x2c044238cd90b4e 0xe7c4da87531672) (w 0x1bc21edc379031e 0xd5c03643df8a6a 0x1106311889e884f 0x11160368935103d))) (q (q (w 0x2e2a223cd0100d9 0x30b2228c5530ac2 0xc8a22ac5c70c4e 0xb4e36c82d306fa) (w 0x2a4a191c70712d1 0x13c31b437d8d7a 0x233c5cf899288d7 0x129e261832e8933)) (q (w 0xcba286c8991451 0x13145588d5901c6 0x14d608b84c28a23 0x226a2afc2d713b5) (w 0x2941de45b980b6 0x21dc13d40a586ae 0xe04139867303ca 0x9ee593827a8bcf))))) (q (q (q (q (w 0x16e231bc3811785 0x40413745b9809e 0x11a623485a88c9f 0x19ae08e811b065d) (w 0x1f2a351c3d11105 0xc3a35ec7cd00b6 0x215a02ac05700aa 0x26f403646e58c56)) (q (w 0x128c1ab83628e3f 0x217444e43578e12 0x128e235889e86c7 0x1c8e204872d0985) (w 0x5a267c4cf0041 0x2e9467243e787ce 0x1d5e2b286f68ea7 0x129a1f1c3e30b6d))) (q (q (w 0x6643e744a78cd6 0x19e420185948ebb 0x80e31082028b2b 0xbac17781090fd5) (w 0xb34180808f0662 0x4040f18bae8ec3 0xcba3bac331136e 0x221c2df477b822e)) (q (w 0xf0c2cb47898aba 0x157400b801d0042 0x1dec1f843c38ac2 0x1dec08983f08ef7) (w 0x1e3e57b806c8ef7 0xe6217cc2f900d9 0xf5c40e479384d6 0x1e8e00b8ac88f3b)))) (q (q (q (w 0x1806010801d0c01 0x1b823d4c72d0a15 0x1ea2370c4030e5a 0x170457a425b84b6) (w 0x1cb60fc8d410442 0x1e8a07dc0fb00d9 0x9a405747a3803a 0x1ea62f581e31b36)) (q (w 0x1b2170c2e1099d 0x2e4c272435586aa 0x151c61186f6899f 0x54440f47c18a7a) (w 0xeec66783b68faf 0xeee21f844c876f 0x11323f0c52f1029 0x8fc27547e384b2))) (q (q (w 0x12dc1e884d7103a 0x58c085423f8196 0x206460385a10a46 0x13542d04163904e) (w 0x173c324868702c6 0x208403682ed047e 0xc8435b801916aa 0x19b436c88a50e02)) (q (w 0xb3c40a82eb0382 0x14fc1628993114a 0x19bc33686870b42 0x209c40c87010dfa) (w 0x58e32586490c3e 0x1b6436b86f90e9d 0x206417585cd04ca 0xd743578649104e)))))))) (q (q (q (q (q (q (w 0x58c35689bb0f7e 0x8fe30f85a70306 0x8c43378b390d21 0x192c1c88827047e) (w 0x58c35689bb0db2 0x285c162423f8c3e 0x1b6411f84930d0e 0x58e40c81630dae)) (q (w 0x58c11fc0371041 0x1f820b1c4d10d32 0x1efc132cabf0fee 0x14f428b8cb109ce) (w 0x127460385a10306 0x207c26280371042 0x31e0b1881d018e 0x24ac273826500d9))) (q (q (w 0x160460385a10a7a 0x58e28b84c5093a 0x1efc0b181831851 0x30c48341639962) (w 0x1e3433b42659836 0xc86247859b0e92 0x139a1edc58107b5 0x171c0fd8723157e)) (q (w 0x306c48386cf0e6a 0x124e28b84c50c22 0x130c26bcabf1561 0x1b416683070202) (w 0x1cd40fd88f90706 0x135a0fdc517098a 0x35aa261c517098a 0x135e529844d0ac2)))) (q (q (q (w 0x1412191c4ab0645 0x11246bc850b00c2 0x3b403644498232 0xb6e16d806c81db) (w 0x13ae3378b350d21 0x225a282cde9073d 0x1c242794523809e 0x233c2f9898889e7)) (q (w 0x18a44d7459b9a4a 0x7360e6806c8b9b 0x1b2391c8d300d9 0xbec03642f785ee) (w 0xc5e18b806c85f7 0x1b21a5c34b00d9 0xbfc03640f581ea 0x3fe17280fe85ff))) (q (q (w 0x1b2070c0e100d9 0x3c403640e981d2 0x3f607e806c81e3 0x1b20e9c1d300d9) (w 0xb6403642d785ae 0xd461a8806c85b3 0x1b20eac1d500d9 0x76c03641d983b2)) (q (w 0x78617281e083b7 0x1b21b0c36100d9 0x2664036474f93a2 0x1f2617287c88f1b) (w 0x1b23f0c9cf00d9 0x289c03647e994c6 0x1fc64c0806c8fd7 0x1b23f9ca9900d9))))) (q (q (q (q (w 0x29f403647f5952a 0x201e540806c9003 0x1b2406cad100d9 0x2af4036480f94ee) (w 0x204e5b9806c9023 0x1b2416cb5500d9 0x2d74036460d8c1a 0x396072806c905f)) (q (w 0x1b2418cc6500d9 0x249c03648359892 0x20e662a806c906f 0x1b241dcca900d9) (w 0x6bc036483d99c6 0x5060a0806c835f 0x1b241fc92b00d9 0x243c03646098c12))) (q (q (w 0x210e5f1806c9083 0x1b2207c40f00d9 0x2bac03648579616 0x21f64d2806c90f3) (w 0x29a20efc1df00d9 0x190c036487f85ca 0x5860b0806c8c87 0x1b201dc03b00d9)) (q (w 0x35a4036417782ee 0x220e5f3806c9103 0x1b2442c9cb00d9 0x298403648879196) (w 0x2266561806c9117 0x1b2452c8f100d9 0xb946c248bb97e2 0x2326584806c917b)))) (q (q (q (w 0x1b2345c68b00d9 0xb945564197832e 0xd9617283649197 0x1b21cac2e50729) (w 0x21ac03648cd98c6 0x1c96392806c90d7 0x1b22ffc5ff00d9 0x2a4c036426d84da)) (q (w 0x98e131806c91a7 0x1b2192c32500d9 0xb941a4405f80be 0xd262b4806c85cb) (w 0x1b227cc4f900d9 0x157c03645378a6e 0x21e043806c8abf 0x1b2052c0a500d9))) (q (q (w 0x138c03642c7858e 0xdf61be806c89c7 0x1b21abc35700d9 0x115403641b7836e) (w 0x80e101806c88ab 0x1fea036c5cd00d9 0x223a1f0c3e112d6 0x1da46a2456992fe)) (q (w 0x21cc45183d707a6 0x137425d84e1005e 0x35c38c83a3049e 0x114435e8465088a) (w 0x223c39e853d0aca 0x5a46b744458032 0x1aac467861f010a 0x1c0c337866d0e02)))))) (q (q (q (q (q (w 0x1c2c213893682d3 0x1c2c3fc89368b9b 0xe8c35e48d7888a 0x173446b833706ba) (w 0x1cf444787f9088a 0xbca222c1a90032 0x2272179c0d91a92 0x14c40ab45cd8032)) (q (w 0x145426284ce82af 0x235e07989fa899f 0xbe246fc1530c05 0x329c5d448e5884e) (w 0x21e2473c6631ab2 0x1afc17d4879834e 0x23e616388a691e3 0x5ce0b98175060d))) (q (q (w 0x5d607580df0859 0x366a1dbc709076d 0x8ae1158cbf067e 0x182420785f11645) (w 0x23fe430881f01ea 0xcdc1a087570f99 0x10bc258809a8eaf 0x3ac03e88e1086a)) (q (w 0x4e0cc80130022 0x268a04dc3611085 0x227213cc27504f2 0xdc409f851b19ee) (w 0x182442683370be2 0x23fc07a81411062 0x2314426442f903e 0x23fc07a81411062)))) (q (q (q (w 0x10be40f842f0306 0xe7a418c831103d 0xb2c1b883051bf2 0x220403882f7109a) (w 0x1f340c384e303aa 0xcdc40f883101da 0x4d407687cc9087 0x210c4da8183030e)) (q (w 0x47a462c6090be2 0x2132271c4e30f1a 0x17408a821b09ea 0x18242f888c509c6) (w 0x17640f884303aa 0x111444e80c1111d 0xd5441844e38f9a 0x17443084e301da))) (q (q (w 0x15741b1405d885e 0x132426387a2885f 0x1bac68187f0898f 0x9941d6844c89c7) (w 0x205a1d6cc1b120e 0x223401b81831582 0x182665887bf107a 0x14542618c09182d)) (q (w 0x7ec49c88248987 0x20ac26185710706 0x2afc09c41fb8c12 0xfcc2868825120a) (w 0x1b4c08c8571186a 0x14540fd88151416 0x216a0fdc6091056 0x1efc3d08817053e))))) (q (q (q (w 0x7ec0ce81a70352 0x2ea0fdc6091056 0x124c1d686cf0232 0x14540fd8c1b185e) (w 0x12c38e41fb8fae 0x124e2c08846875b 0x130e40c882707b5 0x1e360fd86099042)) (q (w 0x1e8e0a88cb1103d 0x1f5e08b8c871929 0x1ae447b8bed1779 0x13946228abf0fae) (w 0x280c1e384c509ce 0x1e340b1882b0a2e 0x54440f81fb1042 0x20843d187bf0ac6))) (q (q (w 0x1274346416383f6 0x1efa0fdc6190cce 0x1bd4213835d1376 0xdc41081fb0c8e) (w 0x207451486d50d5a 0x205a0fdc81f02c6 0x207402d81fb1b5e 0x60c4da41fb82c6)) (w 0x146412c833709ae 0x130c410870718a2 0x58c40e805b103e 0x3c6c1fb1056)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,32040223829836485148057604),(3,67),(5,901254202360083727371750375444),(6,2474706541639984282934696663859250),(7,1769950938648330244),(9,72543814309101011777683589),(11,119860593524869),(12,15101075639),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(24,117661972627560),(27,15101255873),(29,8412706195643724701748),(30,14228693133),(34,59243416400319521383055493),(39,1744983),(42,104465886683271),(45,712789),(46,125908443381812),(47,127008962437172),(51,292768063861006357),(54,8523427202929331085364),(60,1035947775090065607),(61,32644391690834856225513489),(65,123708816728197),(66,34155991781795849612804132),(67,8301998709602427519028),(69,2150168173686488538573141751021585),(70,53330676457501),(71,1491011),(72,4442283510990026350577335271522436),(77,11946663988),(78,1130522268155822230),(79,1966243),(81,7637744768020833730696),(82,9445818439363231744052),(83,62870636630557474967060496),(87,74357793388417197140197542),(89,2150170652589545835751205056823317),(91,8560329705974398378119),(92,1008885487811174433),(93,9076811514592278274198),(94,8523395679932775022742),(95,71335183677961896652873934),(96,6510256157),(97,1085494519158989007),(98,1108009767845683378),(99,477895634218035709086056300597),(102,262463237855265752723526688774),(105,1335399),(109,262472608247997001149398294557),(110,3099179117818564100100),(112,10000425012),(114,756691059061342260),(115,118761551274131),(116,117107988783156),(118,10537312308),(120,10000310324),(122,14295408692),(123,200118431785009),(124,126458132963433),(125,14295474228),(126,117107988668468),(127,7822122130718134927413),(130,126458937974886),(131,6308716599),(133,262471399174598936929398964252),(135,486445941139406933),(145,77379960309449737796894870),(148,9076798001593970114721),(155,609136323133350497794323972231),(160,1031424931324395572),(161,7895909078422180773973),(166,68010194893611054184792209),(167,4990022472861050969603798968434708),(168,1376343),(169,1573027),(171,121508518396059),(172,131948576833633),(173,1153040266158547149),(176,1126032413094551604),(177,1745064),(180,18777495625972224795035747974415597621),(181,62126769496081),(182,508967238012248081),(185,30239925477403),(186,923326994590113926),(187,1107986123714625588),(189,77379554463065167384281233),(190,1080969476504428688),(194,279805884492008677734298812444),(203,117110606282804),(208,15436791910),(209,80273342496855),(213,71939609662750368669941926),(215,81922609545268),(216,77681453772975111538917512),(217,56631627399206),(218,14647178704324095262724),(219,12617670708),(221,1153027619291455648),(222,14295523380),(223,9445863501752281194665),(228,1315079681447600132),(229,1315106069726666756),(230,95119098552372),(233,92919806599220),(234,125905424130100),(236,125905692565556),(237,125905155432500),(238,6912925761),(239,8412674662199995695156),(240,1026915284114505781),(243,77380144817350844600459284),(245,1324087980348203014),(246,1324114368627269638),(253,990884284582387806),(254,9076838540037728886919),(255,1126029663510569148),(256,819750800968704134),(257,6936484734004196188212),(258,8486430124843791212694),(259,1035927981732978822),(260,7382745153),(261,262472305979671133941301526556),(263,279808000370424893023302664236),(265,72544257076034364935536773),(268,972894630453682326),(276,62128715710511),(277,1182078347344515516690720959719303668396343302),(278,594280135487963904101013758100),(279,8781695141208258961583),(280,32038895677780574146494492),(282,50583239294995),(283,12819284141),(284,4169432579004164341805),(285,7382458423),(286,3984965149812410785837),(287,118210453373024),(288,14647097636781151133702),(289,468429892758446116),(290,102266259734690),(298,9445818460808271995045),(299,105016045478050),(300,1153045214363582679),(301,4990047236500196750747869191258280),(302,1040453574143418566),(303,990910679572848773),(304,918838238302544004),(305,8449626719135353315380),(306,1085485721589186665),(310,8449478085502699847732),(311,3691421718),(313,30239925592079),(315,8194355953691415560143200380420102),(316,61026586763311),(317,4058562949632722518030),(320,7896071254737473208368),(324,74357793388417197140459718),(326,127005875388551),(328,17614380549984726189074495716402249772),(330,4362461201),(332,2150173129678587115110931150110740),(338,62128917176382),(341,3914977999496187675971710406951044),(342,1085493417231130786),(343,1085469776657268881),(346,869296994543485073),(348,1107986123714617407),(352,118758464290951),(353,794641),(354,279807395833728110513388732462),(355,1085485170893176884),(356,9076770979996205637767),(360,819740900598399009),(361,32989308706842),(363,12282388532),(364,12550823988),(365,12013690932),(368,9076816011044274528403),(369,77378188899537874798141508),(370,77380144826437217954365493),(371,1567305453124837404),(376,743126927422144532),(377,46733271146501),(378,53332622827552),(379,103366039732276),(380,103366039601204),(381,97867541938228),(382,860288146155643045),(383,103365100077108),(385,1085493419378909353),(391,104465886920854),(395,1107989974219931700),(396,1085494519159038164),(399,7181353014),(400,20272998828069695564858565632446791746),(401,1085491220154351821),(402,8449455543861774262324),(403,117660629762112),(407,131951194325124),(408,35737819324438),(409,968374537145360519),(410,5192915901399372249449100794413210),(420,968374536339898420),(421,106115557187636),(422,77378373722804218773110941),(424,12685107252),(425,103915527094429),(426,106115556941876),(427,1085488469428854836),(431,103914653884478),(432,12684861492),(433,15034138720),(434,7084410015748688412725),(437,123705862881296),(438,7969961814378866196590),(442,123709353918621),(445,2150158270771006118244576951386156),(446,7785390790849267400756),(450,8188207151),(451,869299743725289634),(453,64080337249461892902092932),(455,7084369465202650300469),(457,15053034108739421585474),(458,127000036171829),(459,2292184664061653044444680373518352),(462,436895897461628957),(465,382838957366747165),(467,609136020865042665324292497545),(468,8892402627798036652240),(470,15089756444153048276996),(472,963883583311110295),(475,1085473625820381344),(476,55313890766044538136477759),(477,119860593229901),(479,80273342496835),(480,32039855016569794759639046),(481,8302030248547539886145),(483,1153054010456604885),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(490,42539859947085276503592313269042782261),(493,58280626372673),(495,633900866870234222474936459426),(496,454910295165534213),(497,40878324962258861050386903628388638853),(498,414377898989232148),(499,1031444175261311109),(501,125358554316997),(502,116561924366468),(503,125358017388676),(504,69823657410009289765077124),(506,2150187977402165231818591191613446),(509,824215913326452823),(510,1085488469428781218),(512,12027736550504854511622),(515,4169459615997977272337),(517,123709890871380),(518,126457663250566),(519,1008923427472744500),(520,1080989267780247616),(521,60477502054422),(523,67626475364429),(524,7584096348),(528,141303418191936),(529,6510313552),(530,121510330744928),(531,12953559092),(532,15053020595190753755202),(533,9261301474976778084557),(534,923326993851793540),(535,121510397911136),(536,40878649520431437027892218338399928488),(537,932334193106534532),(539,1062970470955860062),(540,986377388634980484),(541,2292174757820739149429402396712989),(542,72544330867513709645316279),(544,125358687723606),(545,74357830281905344559308966),(546,1013427578131193942),(547,1031430430090666036),(548,8486502191785355698344),(550,119860593524904),(551,127556302217379),(552,1013431426556215382),(554,1085494519158644788),(555,55531042029576),(557,954863736451006548),(558,100615448461398),(560,8892344074404938121361),(561,121510195667029),(564,436901396831920160),(565,15301640279),(566,896314743211597958),(568,65289927250916526080376887),(570,9445818439365111021737),(571,10810269458237556883522),(575,990895282651799685),(580,819740898450915381),(581,72846562295392469364818062),(585,794683),(588,2292174756914044807241926277783596),(589,12953346100),(593,15302574180),(595,594281042293027106009832898692),(598,262463237633904823839481896966),(599,77380144848943670346776751),(601,8302034753247350751377),(604,125359358812256),(607,125354795409436),(608,122105677222671446914318380),(609,11275083841),(611,117112150016204),(613,1013429219948675141),(615,69219305198682468769243342),(619,633898146196763218805878227104),(625,4888645092304447207052646332776500),(629,549501283926147119),(632,619036514732201521058603835425),(633,132505916678317),(634,97311141625911),(635,56630687834167),(636,9076694401207132921908),(637,144296838723723621971026709771024144056324),(638,1085495068646285488),(639,454892702778236933),(641,1035946126090887302),(642,34155991754766555199963168),(645,999917878962077846),(646,508963939410493510),(648,8855450584058429087878),(657,7181361236),(658,1013427024684040328),(659,118209782268051),(660,4021840609816753848364),(663,972895729294246023),(666,1040450275608510599),(667,972894626695389236),(668,72846488508415075014803616),(669,35738289086493),(672,468430992672677956),(679,508966138433511469),(680,292764215503224854),(682,3911124121526621863942),(687,117110270623796),(689,14831853597),(692,117661971939383),(695,8265145769249046364316),(697,544758907138963734133501657220),(699,53332421115933),(701,8855500128052712046780),(703,6510207008),(705,486445941273698389),(707,508963939410231334),(712,126454307037212),(714,8892375605649576943782),(715,981902380739707084),(717,3800466180030908055591),(725,1126023616867565729),(726,1126032413833306332),(727,50583239761940),(728,508963939410296894),(732,16107044951),(738,62129320009798),(742,963876435411075158),(744,62128917241885),(746,9445746396616023728321),(755,468430989786759215),(758,1130522268155428926),(760,963863238788849750),(763,4169432591651031146543),(764,3837386691973973835783),(765,14362673237),(766,382843356084346909),(767,141304089706548),(768,131956026753228),(769,65289927088805083517845558),(772,15033761857),(773,8892357587952733921380),(774,1026939476591665204),(778,59380540940356),(794,67077591801911),(795,56628540227631),(797,125358688600164),(799,53332018831392),(800,74356059173766546995822742),(801,12282208308),(802,8560329690577946525758),(806,8892362086604223291561),(807,10133889077),(808,1639371844329504812),(809,1639370194458083372),(811,117661972824128),(812,1085493419445690537),(817,1085497267669606588),(820,6308683798),(821,1080982120351064196),(826,3837386691972967055367),(827,13503566162689428013134),(832,131957436039342),(833,131957436039345),(836,508958440375697457),(837,10537295924),(839,508966138500620335),(842,269902968825057839341090422788),(843,1112515566226948150),(844,14363033768),(846,999917878962077875),(849,1062977070776754213),(852,571997517233665424539738456211),(861,131957436039359),(862,117661972529180),(870,1013428127551504567),(879,9076816018191838306487),(880,40878608940755437874423799932333244584),(881,1040455223410811063),(882,8892371075658583146658),(898,129757473153181),(902,57733181517058012800630920),(904,1751936540138848260),(905,436900846605959197),(906,1751958533056086060),(907,1787965337157812228),(908,414377898519330836),(909,1823994134176776196),(910,1842008532686258180),(911,77380476912842898412945460),(913,106114818744372),(914,64986884071750421441593396),(915,85771571437601),(916,549496335654051908),(917,2271773491464582780496249394085892),(918,4706091021331335800389771000062020),(919,3350811),(921,3219749),(922,8523409190731657134287),(924,3350821),(926,117661972742198),(927,30830043577577798159613956),(928,3350823),(929,1769972931565568044),(930,14352044320389790793794),(931,1783483730447679532),(932,14499618272979467206722),(933,1819512527466643500),(934,1842030525603495980),(935,103366375276596),(937,2292174757820923607862940237471776),(938,3350833),(939,633896635039470614642577350709),(940,6752183933051188600926),(941,3350845),(942,1008894836948598812),(944,262468980400491885850469367826),(945,3318087),(947,72846082648514208632062006),(948,14942340130748496445506),(949,14610298737421724516418),(950,972895730301067430),(951,131951865176092),(952,3318109),(953,32946918338680239438708780),(954,574474001885821943890972172341),(955,80273342496875),(956,138000991436894),(957,72544072572557683257000068),(959,1026900988382969956),(960,954843394345042004),(961,864771401797632064),(964,77380107919436072361828512),(966,8449599670042885865537),(967,56823350899569048402034740),(969,292768064666460199),(970,963850593599782998),(971,819735405523927094),(972,1035908187637710950),(974,116559507660869),(975,8560329707622524969126),(980,40878629223165041525598741597971079174),(981,1044962119425319062),(987,6510313501),(989,35738289045533),(990,279806488954909476201370763292),(992,77379960187826151659118677),(995,869296994543542434),(996,100067571884085),(1005,1044961022799651021),(1007,468429892288651341),(1008,118211795779636),(1009,77379554463065167317532840),(1010,117660629925952),(1011,123314344747336099095494722),(1012,9445579689203983745076),(1013,140749368041524),(1014,1008886589873487968),(1015,8449622214436684669076),(1016,103915527094324),(1017,1107986125392363572),(1018,1031422181135917108),(1019,418865005472260125),(1021,454892702778163205),(1022,62129320009773),(1023,995401077208121372),(1024,124807187562548),(1025,5192893616968946868773949726392482),(1027,124805576818740),(1028,9445818456959444779153),(1029,382843355278901268),(1030,824251650474549300),(1031,9445602249538553413684),(1032,963868736682508340),(1033,968378385771446324),(1037,972865490509766791),(1044,8412728726289265606860),(1046,106115154346036),(1047,9445723861022412013620),(1049,62129319977047),(1050,887312490618208308),(1051,1153058958325850164),(1052,1013430876733325364),(1053,118207835955252),(1054,123709488275508),(1055,120960709206068),(1056,135802303709236),(1059,770107),(1060,3837377668281373466660),(1066,1008885488952279121),(1067,972895727750635572),(1069,4362469405),(1070,15033172055),(1077,569510754977818516934074892340),(1080,887309742778802308),(1082,47833118335026),(1083,468430989786751023),(1084,1013428673146036276),(1086,972894628842987572),(1087,954848892909838389),(1088,1031427681043161140),(1089,8301904116968561213492),(1090,123706400809012),(1091,72543666505466491178221620),(1092,74357498236005668240351430),(1093,1153042463839125556),(1094,132506252386464),(1100,9113736533434378256436),(1106,11007139892),(1111,851280389426561052),(1115,1026942217787015196),(1117,132506520461364),(1118,71335183677961893565497397),(1121,1157525167309324342),(1123,35738154885149),(1124,16577175604),(1125,8892371100948692795445),(1126,9445818454207444041780),(1127,6308913214),(1128,8892371081156141301896),(1129,9076662876008936013876),(1130,3837386676579804168214),(1131,1031445275444158597),(1132,1071984270166614182),(1133,67077793439806),(1134,5838921781),(1135,65289927223913072338960438),(1137,67624126308374),(1138,106114818670644),(1139,1085491219684565180),(1140,9445795936212126179476),(1141,34088551882774),(1142,32989040254996),(1143,83017490423861),(1144,135800693096500),(1145,132506655170724),(1146,15436906601),(1147,140754066178268),(1148,963876430646263860),(1149,2271904730338006202848682145497134),(1150,508967237945262128),(1152,1085495068914892996),(1153,8523220012051395698710),(1154,8523368657785120546951),(1155,15302197353),(1156,67076518060087),(1160,292763115857379348),(1161,30240126828564),(1162,9445764411011915595933),(1164,131953610006582),(1165,1153054011127726268),(1166,140753327587507),(1167,1080945831702069300),(1168,262470492037476332793191841836),(1169,4362469393),(1170,7748474768760792842387),(1172,18777495598732707710884520402922766365),(1175,896276805966422114),(1179,9445723863772801810592),(1180,62129319952446),(1181,972894631594533012),(1184,1153054010523623612),(1185,32039153918684608174850087),(1186,15034212557),(1187,418870503634346005),(1188,3837377684226439815245),(1190,1004349450711711764),(1192,125357211328576),(1193,963858837386477632),(1194,1026940575633997924),(1195,88521222914112),(1196,53332018872397),(1197,98531291680774055686422596),(1200,6308978750),(1202,116010759012502),(1203,123709756727450),(1206,106115557081250),(1207,16039788606),(1208,6510313551),(1211,140750441808029),(1212,1107986124788383891),(1213,35738154885168),(1214,35737819299878),(1215,712759),(1217,972865490979455109),(1222,4362469408),(1223,6510092336),(1226,972894631594369157),(1227,32989040255012),(1230,126457663250599),(1231,1044961022799618212),(1233,34088551882790),(1237,3984965149813551693844),(1238,3984965149814021595204),(1242,4362567712),(1243,35737819324454),(1245,436895898602479645),(1247,1026926273861558336),(1248,62128917282848),(1250,62128917299217),(1251,55531511914578),(1254,1026920776303419446),(1260,1044961022798503973),(1262,554002134774620228),(1263,508962288934977606),(1264,7121298999746992775313),(1266,51681409032214),(1269,6308741171),(1272,47833118335014),(1273,6715317457704702353462),(1274,30240126844950),(1275,8560320698775009263749),(1276,9076770979996205498463),(1279,68916815471344631917691028),(1281,141298519375936),(1282,594278926303732231058777817224),(1284,67077793103919),(1285,122060220833975),(1289,14831853600),(1291,7382745135),(1292,972895731307806868),(1294,8188051521),(1295,8187994177),(1296,869299744127860879),(1300,67077793439838),(1301,74357461319966529617059902),(1302,12886466733),(1304,972895730301067411),(1305,468429892288282644),(1306,53331481591837),(1307,8412580035474758303764),(1309,1107994922022486151),(1310,6752017294917106384983),(1311,33551491928950896100589612),(1313,123709488275604),(1314,1126020865739563173),(1315,118211795378312),(1316,77379554490089513994952849),(1318,414377900465856583),(1320,14429905059),(1321,77380144799408473029337248),(1324,118757994446981),(1325,8560320698774942154901),(1330,116561924366501),(1334,55531042127892),(1336,1153058959735431356),(1337,1080990368634101844),(1343,508963937061052424),(1346,549710667369743580851375718438),(1349,8781690636508180562086),(1351,554003234286264358),(1357,495453140528439334),(1360,508963939410493478),(1365,4169432590551519699012),(1368,1013428677710069908),(1369,1085473625350619296),(1376,35737684934685),(1382,508942496181780497),(1386,125356540239926),(1387,125358553505876),(1388,62129185644621),(1389,77380144799411771899838671),(1391,62129655119889),(1393,51681207705638),(1399,9445858986605231325346),(1400,8707854090377985540253),(1401,508963939007627272),(1404,9076766473646993752159),(1405,382843355748802580),(1407,869298093987987519),(1408,6510305342),(1409,123314603042287727034376258),(1414,490942942623146004),(1416,53332421550148),(1417,53332421550112),(1421,7382769726),(1422,7382769719),(1424,118210252169382),(1425,1013427027099943048),(1427,3691388975),(1429,508960089911697440),(1431,16107995241),(1433,999917878962151559),(1434,8187682863),(1435,972895729294246024),(1436,6308634671),(1437,33853944744784538091667500),(1438,131951059804241),(1439,4132561606655657517102),(1442,468430992672219143),(1443,468430992672809039),(1445,1080943081916432416),(1446,54429986775062),(1451,1157525167309062198),(1452,468429892825489444),(1453,118760477474949),(1455,876638),(1456,6308765755),(1457,8523265057398753345686),(1461,108312969494662),(1466,756683909819277361),(1468,972895727079120967),(1470,1126029664315736221),(1471,62129319985231),(1472,1085497267333898397),(1474,7382483003),(1477,981902380337037398),(1478,2150168177918171692144604718940204),(1479,50583642480708),(1480,106113677393948),(1481,1031444175731146949),(1482,549710667369743584149977751590),(1483,8412688192243149996164),(1484,508963937866604583),(1485,126456722956352),(1486,67074370428967),(1487,62128715882575),(1489,12684107808),(1490,14942340134597927993410),(1491,14610298741271156064322),(1496,3984965149814424215629),(1497,2292184663457042605729569818902594),(1501,35737819299862),(1502,130307430326404),(1506,463906499438460975),(1510,972895729294057607),(1511,10847149425139122552871),(1512,15089819494550180372486),(1513,88255422209552704338296836),(1515,119859250946199),(1518,436900846606229533),(1524,1126032413363544284),(1525,1013428677709955220),(1526,1153058959735431388),(1529,999917878961823879),(1530,1067443828376248418),(1533,8892375604549394137252),(1536,1067410293070250052),(1539,62128917299232),(1541,7382507579),(1543,609136020532996765652402487430),(1544,74357424381469331744276614),(1545,16108011625),(1546,62129319977025),(1549,15436415081),(1551,118757994430599),(1552,62870636653085369849487496),(1554,1126025815689494701),(1555,8302025731202809610400),(1556,7584096288),(1557,7584096285),(1559,16107503721),(1561,720662262109577349),(1562,9076770979996407218326),(1564,33853944744784538091667493),(1565,1153054011127783612),(1567,55531511914516),(1573,135252212474006),(1576,1085493419378966716),(1581,436884902009823261),(1582,436884901674262557),(1583,4362510365),(1587,1126029663510429853),(1590,382841706011574301),(1593,87970997665813),(1594,6510329873),(1595,1130525566757953671),(1597,126456051867702),(1598,60477300727830),(1602,9076770979996205965462),(1604,74357203029548196576247958),(1605,7121168344774156394517),(1606,972894631594926228),(1607,132506252386497),(1608,100066832949311),(1610,9076798002144061571207),(1611,122608030015634),(1613,1013428677844263047),(1614,720662262109503621),(1616,1085495068914892964),(1618,508963937866866736),(1622,292763116192899092),(1623,118761551708317),(1624,14430150813),(1625,508963938873499696),(1629,121506840191070),(1630,1013431976379072695),(1631,2028404388097684947838993942331398),(1634,55530706485316),(1635,14905446628856040955950),(1640,4362567709),(1641,8486515706432528638086),(1643,468429893161099300),(1644,53332622811168),(1647,12684107805),(1655,1085473625350619281),(1656,123160269398222),(1658,609134207402548785637947490454),(1661,9076798001593970114583),(1667,761196308023378055),(1672,792726454156722215),(1674,2150158272886700134584118252052486),(1675,468430992873914404),(1678,508967238012510256),(1686,999917878961954963),(1687,77379960327461936544841884),(1689,140753327849651),(1692,118211661512887),(1693,549710667369995814319500083332),(1694,549501284194779215),(1703,1008892638194090080),(1705,9076870068535266394151),(1706,1071983720276615337),(1709,9076870068535266394247),(1710,123705863176220),(1713,972894627567829125),(1715,1108003718115508390),(1718,118757994422408),(1720,743151119899574357),(1721,74357719601440902302277839),(1723,972894628238917765),(1724,8191327264456335212694),(1725,62128917299265),(1728,508942496182009901),(1729,508967238012370989),(1733,743151120033816661),(1734,1315079681447600149),(1735,3394583752918373408805),(1736,88255274473445787856699396),(1738,74357129229051205103435926),(1740,995408780232728640),(1741,32040297616812779986280454),(1743,57180980633668),(1744,1819512527936544812),(1747,5839003703),(1748,981897982155915292),(1751,62129319952449),(1752,1153058956178202789),(1755,454899300049502253),(1757,32038895677780574146437148),(1759,508942495712141344),(1760,79792941377658211776118788),(1762,1067410293070004260),(1764,792729753027379335),(1773,14905446628856040898589),(1774,1080989269927731296),(1778,14942245543610643791878),(1779,382841706145816605),(1781,14905446626656480772125),(1782,7584096273),(1783,262470492295757778017409187846),(1789,6715317451105015078933),(1790,292764215905984532),(1791,15089945617330784911409),(1792,8560329635047307460663),(1794,116562259910788),(1796,70126147164285704071454740),(1797,62129789829200),(1800,17614238568165740544017971682778382365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2689477 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ac60d80370061 0x1e8e3c6881702c6 0x1f043ebc7b70f7d 0x20ac32a8a031702) (w 0x1f060b1881d102e 0x7ec3c687a31042 0x1e3625b84de83f7 0x8a23d1c65f0899)) (q (w 0x1c1c2dd422986ee 0xb9414188cc86ef 0x1f6c38384fd0752 0x1c1c3f185c70c4e) (w 0x16c40f80c30a32 0x20940b1881d0fba 0xf6c3e0428383f6 0x206441382831042))) (q (q (w 0x19b400642838d0a 0x3637a84370daa 0x92c172c249132d 0x1a4c33682791242) (w 0xd7400686470d1a 0x26ec2d087bf0a7e 0x41c410849d12b2 0xc440c8827006e)) (q (w 0xea61668163103a 0x8ac6cd80b11bf9 0x8a45b08373009a 0x209c16689e512fa) (w 0xa0c41585c91032 0x93c57d443783f6 0x134c26a84991226 0x12ec24e85a10a8a)))) (q (q (q (w 0x205c01b83a91042 0x172440c8827086e 0xa0c4158c2f0062 0xea60fd8163103a) (w 0x9142ed81fd0511 0xb640ec86f50812 0x1c8c45285ff064a 0x24dc2a387bf01da)) (q (w 0x301c24e81830b42 0x1f7401b84271042 0x30bc01886cf0b8e 0x58c40e82831056) (w 0x20aa21bc1fb104a 0x10dc40b82831af6 0x100c1dd874889a7 0x7b405d860f0e76))) (q (q (w 0x1b5c332866d03c6 0x1c0c5718101009a 0x32444f282291212 0x205c26988210a32) (w 0x209c18083a9086e 0xc436785c71032 0x58c141882b185e 0x36020f6c1fb104a)) (q (w 0x19b40068921066e 0x8a438189eb119e 0x197c1bc87010dae 0x2ec2268b61087e) (w 0x206441385190dc6 0x46441586cf0b92 0x30bc01881ed102a 0x58c0fd88250506))))) (q (q (q (q (w 0x35ec410400d902e 0xa0c4158817001a 0x1de41ad8c24801b 0x205408c800d16c6) (w 0xa0c617803103da 0x7ec41281630fba 0xc624e8e0a801b 0x205a0f6c5810019)) (q (w 0x314165803712fa 0x1b3c2e3865f089a 0x7ee0f18821102a 0x197c12286df0899) (w 0x1b3c2e387dd0cc2 0x181c0f681fb045e 0x1b3c2e386050806 0x128403280a683f7))) (q (q (w 0x20ac61784150836 0x804218827d050e 0x18141f986071ab6 0x29c28c8d2c814f) (w 0xf40218b6b1c0a 0x7ec2f085e307a2 0x20840b1800d0ae2 0x1b3c2e38d5b03da)) (q (w 0x10e4658c50807b 0x8cc34686471179 0x5342db8681091a 0x205c0b687a1034e) (w 0x20ac6178519006e 0x171c00685710086 0xf433281ed1042 0x34ec05d82628087)))) (q (q (q (w 0x205c20484130202 0x146401b825b0dc2 0x199436785c70fba 0x342b8805f102a) (w 0x10c01e81ed1042 0xe642f684f0807b 0x141437d81190a32 0x1e845ba84a102da)) (q (w 0x69c1f1877a8087 0x10c36781190a32 0x184400685710fba 0x205c01e86271056) (w 0x17e2c088208087 0x17a021c00d0086 0x10e00680430032 0x1c2c06287a30ded))) (q (q (w 0x78c3078403084e 0xc1c18586650596 0xe0c41088eb18fa 0x1b3c2e3800d0b02) (w 0x17e0808043102a 0x140406282630ef5 0xb2c0f1860f0806 0xcc4183830b0cca)) (q (w 0x17c40b8c910826 0x342b887dd0202 0xf431386cf0b8e 0x1efa02fc043102a) (w 0x15ec2ba83610876 0x34ec32f85191042 0x10242018263089a 0xb2c0f180c50c1e)))))) (q (q (q (q (q (w 0xc1c185866508e6 0x1f7441384130662 0x171c00685711032 0xf4313882b0d9e) (w 0x205c648805f102a 0x176c41740a78086 0x1efc1b080ed0dee 0x1c3c2ba857d0876)) (q (w 0x3440c88271042 0x98a0a6c8171056 0x142c1f880bb0806 0x15c43ee814d0a32) (w 0x189c36785c7001a 0x17c0218815007a 0x1b545be870e80bf 0x1a3c50489150c8e))) (q (q (w 0x32fc115833704d2 0x194c347414d8b92 0xce46cd83d30f16 0x23b46fe84df0e72) (w 0xc05884bd1b22 0xb3402687bf029a 0x29c02f89b71bce 0x172440c87dd104e)) (q (w 0x1844313882b0bd6 0x20540b1881d007a 0xe02188171922 0xc0068581047d) (w 0xf63af895a8007 0x2922021c5190965 0x1e8202fc8170e16 0x23f424684a10086)))) (q (q (q (w 0x6d2053c667049a 0x107c20a8027097a 0xf4c24b84e109b6 0x1d1c3a685290726) (w 0x15c440c8827014e 0x29e0b1881d0c36 0x24843d0854f00bd 0x1a3424684970942)) (q (w 0x15c440c8827014e 0x161441086670c36 0x20942e4800d0b02 0x17e006858b0006) (w 0xdfc41286671709 0x13ac5cc8a8e814f 0xdc40b414d8cce 0x206424b87730d1e))) (q (q (w 0x208411388250c36 0x17c2c585850b02 0x17240068003014e 0x186c053805f029a) (w 0x105202fc003104a 0x79a053c3d3092a 0x6d606b8c6d0d6a 0x14242da842b00f1)) (q (w 0x23dc36d85190d86 0x7b4410870717d2 0x20ac00685710caa 0x10a2001c00300be) (w 0x2a3a006c5850b16 0x1a6202fcb3504d6 0x1efa001c1630006 0xdc40f407999a2))))) (q (q (q (q (w 0x79e0b1881d00b6 0x1ae436184830251 0x20ac53886550d4a 0x1e844c68293053e) (w 0x163c0c185b3034e 0xc2b08553089a 0x58c40e805b103e 0x32f4648839e8253)) (q (w 0x1e8423c8b750322 0x135c0bd85bd1056 0x154c226858f0252 0x207c28c80030ac2) (w 0x4a60b1881d00b6 0x209433281e31515 0x40423884130616 0x32f428588151922))) (q (q (w 0x207402d881f0a32 0x1124648419182c6 0xfcc20188250b62 0x1c1c4158c2f0322) (w 0x1e419b85190252 0x11342c781e7102e 0x16c40f85610aa6 0xc0b1881d0f7e)) (q (w 0x394023855480f3 0x58c40e88270196 0x133408d851281cb 0xf4c23b41298da6) (w 0x64601781cb0976 0x1364d1804d11d5 0x1e6001856500f1 0x1e4410853d0831)))) (q (q (q (w 0x14f421141ed8006 0xc03c882103f7 0x280c15686a48403 0x80424683db102e) (w 0x20643ee88270cca 0x20840f6882b0caa 0x29342fa420180f2 0x160437e86ab0d5a)) (q (w 0x8040fd8163103a 0x1e4410853d04ca 0x7b441580c3104a 0xc2ac856d089a) (w 0x58c40e805b103e 0x13844b8819083db 0x1c641f2824f1376 0x209c0f687bf01ae))) (q (q (w 0xc29e85c91032 0x58c40e80791042 0xc29e87d68323 0x18c20f6c0791042) (w 0xfb42f0824503fa 0x76436482d9064a 0x280c38486e703b6 0x203c17f87231192)) (q (w 0x1f7426188170336 0x25c40c880e506c2 0x14f40b180791042 0x7b42ac856d089a) (w 0x1d2401e40038006 0x1e624e87bc807b 0x1d1c53682410c85 0x8a45cf8c910096))))))) (q (q (q (q (q (q (w 0x302c381841f082a 0x1e7433684911b3e 0x207400188230c42 0x396413881902c6) (w 0x1b5c5c785210df9 0x1a343488297058a 0x34438e41919816 0x173c014869517a6)) (q (w 0x181439985c119ae 0x256c367875f0eca 0x6443328667104a 0x107c20a804b07e6) (w 0x58c40e8819104e 0xc411862109de 0x24841bc89608323 0x10c2b88b610452))) (q (q (w 0x128441087a10aca 0x644246849d092e 0x1e7440c882701ca 0x208c0b186850c66) (w 0x71445240e58006 0x39432585d70382 0x208c31081630f3a 0xd5417f40e58006)) (q (w 0x10520ecc0cb0382 0x127457987e7075a 0x76406880371042 0x1ac469e8a6d0056) (w 0x173c08785d70d56 0x20743ce8819104e 0xc411862102c6 0x1a520ecc0e5102e)))) (q (q (q (w 0x31c2be8ba70482 0x206441385cb0052 0x208c3248163103a 0x1ca43b540c78006) (w 0x202c2e982410d56 0x192440c8827018e 0x1054579804b1622 0x208c310879d093a)) (q (w 0x31e0b1881d0006 0x208c121853d0075 0xee0b1881d0006 0xec0e080ed05fd) (w 0xd743828821018e 0x39440b81d90c8e 0xee00188230c42 0x1c42063c0d907c1))) (q (q (w 0x29c398841f0096 0x12f459d81c90fbe 0x271c12980a78056 0x2c444d689710486) (w 0x1ce46c685d681cb 0x7662a287e71676 0x1b543558c010de9 0x7b6129823c83b7)) (q (w 0x1d140ec87850015 0x14f42a281db0e52 0x7660f683371622 0x3960ec80e509c1) (w 0x1ca20eccd8f0485 0x175c2e98b3b0d56 0x1ca459d85ce83f7 0xba426f86ad0d62))))) (q (q (q (q (w 0x3940ec854503f6 0x256a072cb1103da 0x173c3af86ab0642 0x151459d87490b06) (w 0x1944120878683db 0x1aac20a85cf07f2 0x15140f68729091e 0x25c44a48b3a83f7)) (q (w 0x21240e281fb135a 0x13bc40c882715f6 0x207400188231622 0x29c4e341c582c6) (w 0x2c444d6897109c2 0x7b40ed8728814f 0x7b658880a70a7a 0xf639483210079))) (q (q (w 0x173c08786ab0a8a 0x7b2087cb110b06 0x1aac01e41ed84a2 0x174c68b824316b2) (w 0x7141b0810f03da 0x209c4838b1101ca 0x208c3ce84ef1032 0x58c40e803b0006)) (q (w 0x39612c84d6807b 0x20ac383819d0a32 0xee01e88210076 0x115a01ec003120d) (w 0x2f4c00080290802 0x10a43a487390ebe 0x63588cd70976 0x58c40e803b0bf5)))) (q (q (q (w 0x251c59f89aa8077 0x14f42a588cd04d2 0xcdc19d878f0d0a 0x60c1bc89b510b6) (w 0x205c2fe851901ca 0x1f743ce803d03ce 0x58c40e80031046 0x54440f803b0f7e)) (q (w 0x94406b80a681cb 0xf40878243187e 0x39441085470f3a 0x58c40e8819104e) (w 0xec3df80031046 0x280a01ec68502a2 0xf2053c03d0d0a 0xf605386090e0e))) (q (q (w 0x5ec29e86eb0405 0x12843d081a70086 0x11942c78191091a 0x17f428c86331056) (w 0xec3df803d0f3a 0x58c40e80031046 0x54440f84c31042 0x3962a983c2814f)) (q (w 0x12840b6866d0321 0x1e744158151103e 0x58c00186331046 0x822087c03d185e) (w 0x10540c8846f1b3e 0x18cc4158151103e 0x208c01e8c2f0f3a 0x216a001c1630006)))))) (q (q (q (q (q (w 0x10c2b883790d12 0x43c3d08003091a 0x130c41080a701ca 0x54440f803b0f7e) (w 0x2082001c03d1056 0x58c40e80370182 0xc40b8151103e 0x2502001c03b0f7e)) (q (w 0x16c222403b8ac2 0x8dc1da403d89a2 0x1c2c2ae85d48087 0xdc4bf8444814f) (w 0x312053c0a701cb 0x392062c9670f92 0x27c613410f991e 0xf4205810f0352))) (q (q (w 0x2420a8c0a7006e 0x131c15a8ab101c6 0x56c25a82610c02 0x146c3c485bf11ae) (w 0xd3c1ae896d01ca 0x6a401e840b02a2 0x29c087809f006e 0x11f46b9403d8e16)) (q (w 0x29e16d88e48123 0x68a072c1d305fd 0xbe417f82db03a6 0x366a087c05b035e) (w 0x27c42a883430676 0x434463818709ee 0x1fa2086c10f008e 0x5461eb878f05c6)))) (q (q (q (w 0x54444788970219 0x18ec31188850d7a 0x20e2086c03d0cae 0x4342ae86f30d86) (w 0x236c3368000821b 0x251c0ed8a6d0dfe 0x80c35e853d0a96 0x228c45383d7110a)) (q (w 0x188c1b9897f111e 0xf404786570c76 0x6180810d0e0e 0x15740cb86cb1071) (w 0x231c35e40018002 0xcdc01e804f064e 0x436000805b06c2 0x43443088c70f99))) (q (q (w 0x41b08337007a 0x32c65687cc8003 0x132c4478beb06ea 0x24ea086c3d107ae) (w 0x3bc633851b0d86 0x1a543e68337111e 0x191c4518cad05da 0x17c4317821e82b7)) (q (w 0xa0426487070526 0x157428d8ab111d2 0x62c07b8dc082c7 0xda4390839b0732) (w 0x3443c58747001e 0x58c4478bd10482 0x32c27d82e903c6 0x191c0e081c702b6))))) (q (q (q (q (w 0x43430a8d170a82 0x17ac2e18bc50cea 0xb346db8301011e 0xf431187e50002) (w 0x115a07bc8a30946 0x1e4a024c04900a2 0x23c024873f06de 0x1ac22b415b8602)) (q (w 0xb9c1cf84010316 0x1df41b7826b0e42 0x1cfc00781d90eca 0x26dc024815b17a2) (w 0x23c6f380c701a2 0x1f9408685990602 0x3e166803d0c46 0xba4024cdc50de9))) (q (q (w 0x1346cd406b866e 0x58e026873e82b7 0x23c140837304d6 0x5ee01e87e50602) (w 0xb3400480b107e9 0x240e3817a8013 0x1b0c4db806b132e 0x223c2ae851b1562)) (q (w 0x228c6db80cb001e 0xf431187e5021a 0x22341164009859a 0x159428d80ef09ce) (w 0x1304453400f833a 0x15343838d9f0ee2 0x191c22587570416 0x138435884bb0b9e)))) (q (q (q (w 0xce4007888f14da 0x32b417687cd066e 0xc04047810d0012 0x41668db70b32) (w 0x128c01e86230fca 0x1f9443a80f71146 0x416684a30c46 0xdf2000c003007a)) (q (w 0x20e412f84ed10e2 0x5b2004c55f01ea 0x2e744d1400f8cce 0x1c34188406b8702) (w 0x3de0a080028163 0xa086c1d10005 0xa0a0c5c70cb2 0x2204001416d8c5a))) (q (q (w 0x6460fb800282f7 0xeb20d1c6170b05 0x9e20f8415004e 0x212a0e2c3a30f89) (w 0xf9c5fd41c793e6 0x1dc00141d1802e 0x1eb402d87ae80ef 0xf400c884c83b3)) (q (w 0x7b60c387cc83cf 0x21320fbcd550005 0x1b5450e41fb8002 0x79c430870717da) (w 0x7b62b281ec83fb 0x15c40f3886103fa 0x6d433e87f08403 0x12941d082930d4a)))))))) (q (q (q (q (q (q (q (w 0x1fe42b284510f9a 0x1c1c32a81e710c2 0xa4c4c641b5866e 0x19540f388610a72) (w 0xddc2b881fc8413 0x1b6c1048b8b0956 0x1c1c44781b517da 0x6d41818002836b)) (q (w 0x12ac1008376836b 0x62c3d741fd836a 0x7f45c58539055e 0x1fe45f686db0dba) (w 0x19540f388610e0e 0x21840da81ed036a 0x26d443041b583ce 0x6d40c1833703ce))) (q (q (w 0x11440df8002836b 0x1c1c0da8c5114e2 0x6fe3158002836b 0x227c63686b514d9) (w 0x6d4446888f01ae 0x67456087cc83db 0x146c44680090306 0x16641c887f9085e)) (q (w 0x260da8001109a 0x7f64da833702a1 0x60c0ce87cd1582 0x188c0fe42018c46) (w 0x227c004888f0e0e 0x190c3e68187036a 0x7f60da8001109a 0x2c418a807508b9)))) (q (q (q (w 0xd4c0e0881f03de 0x1bdc47b8d331092 0x159444f87f90eae 0xc0e086e48163) (w 0x191c0d185d70342 0x7f40f687cd0162 0x188c38387f90402 0x223c1eb8001109a)) (q (w 0x260da889f0012 0x23e2058c40f0005 0x6d602e889f0c3e 0x7b61638c2b114d) (w 0x21340e083830109 0x7b43e68643114a 0x17444f81b5000e 0x2162c082c7114e))) (q (q (w 0x204408f887d03bd 0x2c8c09c8c1f0a6e 0x173404384450a36 0x174042889d12a6) (w 0x55c41d40858722 0x20d41e483550696 0x3d43f0883f037a 0x30d42138840810f)) (q (w 0x3d408b813b00b2 0x2c8c058411f8a2e 0x131408f8087132a 0x21e04280f50a2e) (w 0x2c6078842705fd 0x2c408fc1d30005 0x6d611280028163 0xa0dec0e50005))))) (q (q (q (q (w 0x38405341cd839a 0x21401b87ed014f 0x1c400140b18162 0xa0efc13d03a7) (w 0x33c463b41ed83f2 0x22a20fec91b14e2 0x187420281fd02a2 0x25142b7883683fb)) (q (w 0x22aa100c50b013a 0x1c24100840903fa 0x21aa0fec4271122 0x277c454800303aa) (w 0xfcc204805900c2 0x1ea030c4a10036 0x1b5c490854b07a6 0x1c04336866f053a))) (q (q (w 0x191c1c1868d15be 0x15bc40986f5109e 0x15c44a283ab108e 0x184285809d0402) (w 0x7f445884a10c4a 0x1c2138891115a 0x2e441c88957022e 0x21405881a50f62)) (q (w 0xf5c68b4061810e 0xc03688a880f7 0x7f630e86231156 0xbfc0e0861d00f5) (w 0x7560ea800280f7 0xbfc03d82099152 0xbe203dc8ab084e 0xa3c04c42258d92)))) (q (q (q (w 0x7b403181370c1e 0x10240d28427044a 0x4bc099807b0d9e 0x21c448811700c2) (w 0x1cb2030c0850162 0xb641eb82f7042a 0xc03687c71152 0x6c0fe83b303a6)) (q (w 0x83a03dc4271122 0x1a4432586490a86 0x128456f87cf0406 0x111c3d880ed1152) (w 0xaec09a88b10636 0xc03882bd0f8e 0x187421383b30526 0x6c003807b1156))) (q (q (w 0xbda03dc891022e 0x111c16c88a91b16 0x26411b82448133 0x26600183010036) (w 0x86c30781370d05 0x4de0fc88d11002 0x4dc0f6c1c11465 0x1b409a88a90196)) (q (w 0x1b3c204800300e2 0x1ec08b80991156 0x82204cc89103fa 0x74c09a80cb1466) (w 0x372400141378382 0x45c04c827f026e 0x26644881fd00f6 0x4d406581ed0e9d)))))) (q (q (q (q (q (w 0xd2413680571152 0x6c0fe8099109e 0x18403d8891022e 0x109c04280870162) (w 0x6a428c81de80c3 0x214058811700c2 0x1ee069880480c3 0x21e07082db05f5)) (q (w 0x4d408c849d10b1 0x29204ccb3d034a 0x1edc3ec40a58e12 0x90c3d640b1893a) (w 0x4de31185a9093e 0x224c3e885810e25 0x1c2415e8977026e 0x60c2cc840f1176))) (q (q (w 0x70424d80a5034a 0x1b0c36d8c8883bf 0x20dc09781210d72 0xb6438f41219116) (w 0x86c17b82850d8a 0xed4090853d03be 0x109c24d8709014a 0xaf40308599010a)) (q (w 0xf2c10041218006 0x4cc24d80a70e12 0x1664207819b024e 0x292038c07500e2) (w 0x18404280710936 0x221a038c1210006 0x45c683412181da 0x29c21380e5065e)))) (q (q (q (w 0x226c61587ca81cb 0x29b403687d0824f 0xe0c49c88cf0fa6 0x49c2a387d90b02) (w 0x45c39281c7084e 0x39406580f1065e 0x29c29e809f0242 0x1f62036c599081e)) (q (w 0x103c09385471852 0x1b40cd81830b32 0x60c0d28b4a80db 0x2c421140a780da) (w 0x29cc68e40b181da 0x2c407241219136 0xc038806d014e 0x1fca030c061010a))) (q (q (w 0x86c001406d8232 0x2160f9800280e3 0x6f2053c1a51035 0x1b1417c40b181e2) (w 0x49e02d806081cb 0x13c2dc85d10f95 0x16c03084ef06c6 0x43c00141bd80c2)) (q (w 0x66c07d851d183e 0x3ee03084ef037a 0x6a417f81b91105 0x3ec0d48882821f) (w 0xcba07dc2ff0372 0x6f660f813f006a 0xbfc07d81b90149 0x13c09b846a8373))))) (q (q (q (q (w 0x29c429e84ef06c6 0x70407287090de6 0x6940c180fb05fe 0x109c08780610372) (w 0x6401e884a81f7 0x3d4030805b021f 0x31d43d6413781f6 0x15e448f80a5034a)) (q (w 0x3d444880d31066 0x16c030813701f6 0xb5c14640a580c2 0x212c4bf806081a7) (w 0x6bc052889501a6 0x18609380fb01ea 0x30ac5ab83c710b1 0x2bba052c84f0f86))) (q (q (w 0x2940d8830f0712 0x6a410c807b0722 0x164c6788533027a 0x6a464a82c9190a) (w 0x1ec3018117027a 0xb0c3d240a5948e 0x6a405286d3109e 0x180c08b813d014e)) (q (w 0x180a052ca4700f6 0x29207dc79714a2 0x29652380fb0a6a 0x3ee37783af0de9) (w 0x177c093c2210005 0x2fcc07d8bbd0bb2 0x139408b813d18ee 0x4de63a87b481f7)))) (q (q (q (w 0x19340d8cb3d0b49 0x2c0451f80030a92 0x41c0038383163a 0xe442f381070462) (w 0x2d7c1278061059a 0x4dc03088ed1226 0x15c429a894507de 0x29c29a80a501f2)) (q (w 0x32c09e81a90306 0x3ec27281170276 0x18c0f189a281f3 0xf1c2c98405090e) (w 0xe0c49c88b10e12 0x4f40d485351156 0x4de2b88061022e 0x1bb419a83671345))) (q (q (w 0x78c0d8870907be 0x11ec35c86bf00c6 0x33c46428405090e 0x6a40c180a70036) (w 0x4dc2b88061027a 0x86429681550a7a 0x4dc07c8a47022e 0x155c00e4063814a)) (q (w 0x18c59980fb0ace 0x29618e8b8480c7 0x372053c2b704cd 0x61c01140dd8056) (w 0x1af207cc0f101c2 0x146c28c80fb830e 0x8c039879a826f 0x4fc08881870316))))))) (q (q (q (q (q (q (w 0x1ce0c18139183e 0x454160834901f5 0x4dc03980f501f2 0x1fb2039c6430306) (w 0x63c05c40f9831e 0x63c40688208173 0x45408880f901e2 0xccc00140f980e6)) (q (w 0x4de03b813481f7 0x63c05c87cf01da 0x60c03980f9030e 0x2e616b80fa80e7) (w 0xea07cc1f50005 0x13c39e403b8e0e 0xf6c44840fb909a 0x6c6316890082ab))) (q (q (w 0x6600c803d0f2d 0x113a0dcc21f0005 0xc03d81530c56 0x54e1e4807b865e) (w 0x268a0efc6950345 0xef41b3812d1a22 0x704176833708ea 0x1c2400182bd1226)) (q (w 0x32c03082cd065e 0x7b60e08912825b 0x145c301812d1431 0x1ec0a9804f0f2a) (w 0xb340658cac825b 0x32c43018a190046 0x1e0c03d81530a2e 0x13c3ca412d825a)))) (q (q (q (w 0x7ca096c12d03e7 0x4b60a9812d0fc2 0x1dfa0f9c1b10005 0xcbc31180030362) (w 0xf6a0d8c153079e 0x8a0fac3bf0eee 0x1c2415e89770182 0x1e0419781f50f06)) (q (w 0x1e620fcc003025a 0x1b3c3bf86470346 0x143c04e8bed0246 0xcc401181010aca) (w 0x1e0c28c86031bce 0x7e43f687070032 0x1e041e683cb065e 0x10b421c812d0b2e))) (q (q (w 0x1fb200cc07b0866 0x16c291412383ea 0x7e00f807a83eb 0x30ca03dcc8b00c1) (w 0x312c32041f98332 0x80628d851083fb 0x2ca04fc09f0ef5 0x18e447d40b3878a)) (q (w 0x83e14582aa8413 0xf7a02fc27100bd 0x1bb427142158e12 0x87e30c8a3c8437) (w 0xa110c3c50931 0xacc00142258562 0x73e0e78002844f 0xa115c2bb0005))))) (q (q (q (q (w 0x18a4001422d857a 0x8ce15f8002845f 0xa11bc2a90005 0x1d4001423d854e) (w 0x1be037800280eb 0xa108c2110005 0x7c400141ef83de 0x75e0eb800283e3)) (q (w 0xa10bc2170005 0x874001420d841a 0xe1118002843b 0xcdc1b088c70045) (w 0x146446f81510032 0x10e42cb832f0e0e 0x1dfc00f842d0866 0x1843c1812d0f02))) (q (q (w 0x1e0a011c1b10032 0x8c00c80610246 0xcbc0a983cf03e6 0x8e11680028033) (w 0x48e42280f90f05 0x62096c2d7032d 0xd601a81518a4e 0x359a0a8c07502a1)) (q (w 0xfdc0ef41978da6 0x89c11b82448363 0x7bc13f830e83bf 0x8444bc801883e7) (w 0x2a2108c07503a6 0x178a029c0ad00a6 0x62054c5c7045e 0x4566b6813d022a)))) (q (q (q (w 0x28aa111c1d30031 0xc3c18a83670d92 0x1b440c889030202 0x3ea11fc589044f) (w 0x72a126c23f11ba 0x37c00c41cb8056 0x34e41648c1084a7 0x96e08c86d3061e)) (q (w 0x15c4355892f0a15 0x24e437f825f8202 0x986333838311d6 0xc3a131c1d300c5) (w 0x81208ec0f9023a 0x1b4c2628c35190a 0x4040e98524840b 0xcfc6c0426591d6))) (q (q (w 0x9b603b813c84d7 0x16da138c0d90e7d 0x9bc427427d9112 0x2492137c1010232) (w 0x464102414b8296 0x9fe03a8d62840b 0x27da140cc0f1869 0xa0e11785c703ae)) (q (w 0xdb42b881e31729 0x18a142c6670eb2 0x18e2628011179a 0x98e00884c504c5) (w 0x65c00182dd03bd 0xa3e65687ce851b 0xa7649c8b790b61 0xa3a153c3e90fc1)))))) (q (q (q (q (q (w 0x1fd2147c0cb1a9e 0x75417d42a981e2 0x4566bb81148557 0xa02157c4811339) (w 0x6440a84281898a 0x183416d82aa8563 0x6d410381268557 0xc5417e8002840f)) (q (w 0xee42d842b3861e 0x6fc00142b58cce 0xb448942b78322 0x21c00c402d805e) (w 0xbe0e98075042e 0x1e7a10bc1790735 0x49a15dc191045e 0x83412a42b38566))) (q (q (w 0x6442818d2e841b 0x247422f831501f2 0xe1c279865d014e 0x464369822d076a) (w 0x9561168976814f 0x5600a801b003d 0x68c68b85411871 0x7340da401b8b86)) (q (w 0x7e0f88057048a 0x782021c35b0085 0x78c001821d00ea 0x200c18c891a80af) (w 0x74c15841a38caa 0xabc69642b7856e 0x54400c82af9462 0x4ce0e980750266)))) (q (q (q (w 0x25b40fe820d014d 0x1b4c08c825503de 0xe1c1d28db0814f 0xc5459080710d8a) (w 0x4643698133014e 0x68a053c22d1566 0x110a0d1c2ad0c4e 0x872106c1bf010a)) (q (w 0x8400c42ad8382 0x154c00bc017003a 0x13f4532401d8ac2 0x1b040ef85e11942) (w 0x5448d8bed0656 0x2e3a010c16d0caa 0x2b6a00dc01b0a86 0x300435042bd8b1e))) (q (q (w 0x19ec10682370b82 0xa1c04b42bf837e 0x14644048b330356 0x25e2c784030916) (w 0x1a92087c10f10bd 0x6dc3c141ab83be 0x30ec65041df8162 0x5b40ea85e8850f)) (q (w 0x7e00f821c8587 0x436330810d0bc5 0xb1e0e980750031 0x38446942c985be) (w 0x1bc03841118222 0x1dc610406f81f2 0x4de065813685c7 0x9a173cdff0851))))) (q (q (q (q (w 0x8e2013c0d109b2 0x1e420f42398496 0x138426f80290976 0x23c06c802d1226) (w 0x75431740798602 0x1802001c0710006 0x14c05580810126 0x24e00e802080a7)) (q (w 0x46400c82c71939 0x4240f488d485f3 0x1a453f42fd87fe 0xc0e0cd898280d3) (w 0x2aaa18dc1890f95 0x1864453431d87ba 0x1c2190c05b0342 0x2782186c30d04ae))) (q (q (w 0x114c25843258456 0x1fc05680a304ce 0x46415882b28147 0x8bc2e380b70322) (w 0x146408c8d7884cf 0x64446c8196864f 0xcbe25580168657 0x296c12282d905f5)) (q (w 0x171c22a81d5041a 0xbda199c1bf002a 0x11a449442f785b2 0xc04047854717ba) (w 0x1a8c27043359656 0xb6c64b434b85de 0x200452d42d985b2 0xd3e030884485b7)))) (q (q (q (w 0x219218bc119062d 0xcdc0ff435580c2 0x1394065845911da 0x376a0ffc567191a) (w 0x145c102435b90ee 0xda62ab8016840b 0x10344ce80590005 0x1660cf8a048007)) (q (w 0x27a0cfc1d70369 0x3cc00c436d8a2e 0x1dc523813f01e7 0xdbe28b81830e4e) (w 0xdde1a08cb10f9d 0xdf60c781890f89 0x30a41c4c3db10d9 0x291403843a582b2))) (q (q (w 0x2d40a443a9858e 0xd9c044818102fe 0x1dc1158325140a 0x169c2148b3d0e5e) (w 0x1604249857f0c7e 0x30a444d88c106ba 0x57428f84350b32 0x1f1205ac3a50336)) (q (w 0x60631f85470ea6 0x17c14d8c0b1c21 0x217c44a8a730f96 0x5642be81810242) (w 0x60624e85a9180e 0x1a40d8c3ff0361 0x2ecc15083d70b8a 0x199c0a68d1d1b06))))))))) (q (q (q (q (q (q (q (q (w 0x1f9c3e98755004e 0x1a624e863f0a8e 0x171454d823b179d 0xe4c3b989210e82) (w 0x17c0188d830a92 0x48444a8a730f96 0x6041c8857d00d2 0x56424e8c070b52)) (q (w 0x226c06087d88063 0xc628f803100bf 0x171c42c81ed0bc9 0xf4445c8267045e) (w 0x151c06b84e1187e 0x1b3c614889b0fb2 0xc600380b50062 0xb1c20e83f30251))) (q (q (w 0x1214307406980ca 0x65c4b286c90a26 0x100c36781190322 0x44c06f814a816b) (w 0x91403e8019099a 0x2ac056809500fe 0xf6c436822b00a6 0x123459e80770332)) (q (w 0x5446085810b4e 0x17a029c0071852 0x5c029805f9852 0x8ac1c440318062) (w 0x1dc0408199015a 0x16042d3848d167a 0xc40038c291182 0x149c163403180be)))) (q (q (q (w 0x14e0df8191051a 0x95202fc0eb0031 0x25643480818e12 0xe7a090c1190269) (w 0x1da45c68da11672 0x19dc1ff85f88253 0x92417586af0d66 0x24441d08bd109b2)) (q (w 0x10a42d18129067e 0x169c24787690f22 0x782094c63f1626 0x1bc146818182da) (w 0x48406f80190246 0x8cc0cc8077108a 0x36ec4764123802a 0x40c0a441ed9226))) (q (q (w 0x48c1c1866902fe 0x2ac03e807f0112 0x1dc0cc8233015a 0x204249815d0f4e) (w 0x4a42d3848d1626 0x127c24784290e5e 0x18fc2c08b5f0b4e 0x1c01886851626)) (q (w 0x22644b83da80fb 0x1f4044808110bd 0x22203ec031000e 0x28841de408990de) (w 0x69438480ab076e 0x1f1403b82330157 0x4a4246849f0f36 0x16045af85a70e26))))) (q (q (q (q (w 0x1f40188685000e 0x2343e54129802a 0x234055885e811b 0x127c3d680770466) (w 0x542c085a7091a 0xc603e80310252 0x1dc0fc82530241 0xc4c16f82f880fb)) (q (w 0x1ed2046c6d3023a 0x1f60c880f900fa 0x11e2aa80470031 0x2ae06580df01d6) (w 0x18f431c8635063d 0x5260c780308253 0x9c2f2823905e1 0x1f9c2e38921045e))) (q (q (w 0xa94428866f10a6 0x27ac0b487031272 0x11fc192838b06ce 0x124c3d280770456) (w 0x211445788591bda 0x151429f853d02ba 0x219c133886482ff 0x2d7c436875902d2)) (q (w 0x1c0436c81190da6 0x1f429383a88467 0x91c1128359147e 0x14f40c68233070e) (w 0x1c0c3bc85450a7e 0x2341b387010db2 0x542ce81830232 0x2d7c2cf818302fe)))) (q (q (q (w 0x17a03ec0310b3a 0x1c03e405f81be 0xe0c152407d8292 0x244c127834682ff) (w 0x9e3ad802711da 0x40403b8c7303d9 0x2c7433487b904f2 0x1f9c0c1817f031a)) (q (w 0x167c2ce8107004e 0x9e4381417f82ba 0x5fc03e42338702 0x16745af8149000e) (w 0x7e4091407d8062 0x46404687a7145a 0x2040c18845031a 0x1f401881490247))) (q (q (w 0x40c13881ec80fb 0x9e43388ae3009a 0x41c58e83830cd2 0x9e08380270fce) (w 0x167c2ce8b5f00fa 0x524018800702ba 0x21b403b809880fb 0x168424e8123167a)) (q (w 0x13bc18f80ab0b02 0x13468a409992e2 0x12541c181ed1602 0x168408382330157) (w 0x25c4003815d0b02 0x2540ac40998132 0x524018807d0132 0x2d640e080a280fb)))))) (q (q (q (q (q (w 0x224c08582110f5a 0x3094152832b031a 0xd7444d8a73044a 0x63c42f8ab3070e) (w 0x16743bc87030cca 0x5740c185990a7a 0x464369886f112e 0x25600a83671602)) (q (w 0x16843d6848d05c5 0xe1c1128581031a 0x23404a818f10be 0x25600a81830232) (w 0x7b43d68101026d 0x225c0c1818d0cd2 0x63c2c08233020e 0x57401880951096))) (q (q (w 0xd9c0b4407d80fa 0x99c59087d10926 0x1f643ac87d30322 0x151c3e281191566) (w 0x5436980070a7e 0x3fc15c88ce812b 0x2b4065803909ba 0x1b4c08c80770242)) (q (w 0x60c393837d0456 0xc7c04a85a1091a 0x1604168818309de 0xe6018807d031e) (w 0x167c2ce87d5004d 0x524180808f0fee 0x9e018807d0072 0x8cc2d0848f0155)))) (q (q (q (w 0x16045af80db020e 0x5240138301011e 0xc403e831b0072 0xc63678266804f) (w 0xacc09080f900bd 0xc7c1ed40398da6 0x1f600384ef00bf 0x25648c80811089)) (q (w 0x1b4c4a882671735 0xd343848c128133 0xe1c0e982250562 0x2640cd808d0072) (w 0x9c30880950232 0xd410e4039802a 0xe603e8038806b 0x195403ec10d15e1))) (q (q (w 0x164401887c2812b 0x68a018c39d097e 0x189400a884516ae 0x28e56a891918f6) (w 0x1b4c6098267165d 0x5438480a68157 0xadc0558599015b 0x28c04c80ab045a)) (q (w 0xc601380390062 0x13bc01cc12907b5 0x2660188301011e 0x30c00a8d990129) (w 0x171c367886d041a 0x18444a88b9b0c4a 0x2b8a04ac0270132 0x2c741c186651aa6))))) (q (q (q (q (w 0x28e2e380998b02 0x18446098b2f0d9e 0xc401380950102 0x13844ec8912812b) (w 0x1dbc2e3854701ae 0x2ae3088c13165e 0x151c06b86550695 0x41e30888f50b22)) (q (w 0x184405180c1097d 0x1b3c16680ab020e 0xb3404a80ab020e 0x8a018c0270062) (w 0x22442f822d006a 0xd62e38191016e 0x171c01a80991095 0x187444d88950d9e))) (q (q (w 0x18440188ad70c4a 0x2941184027804e 0x19542e3807c8063 0x1c5a01ac015037e) (w 0x54029407d8206 0x22608288aa80a7 0x2561b988ef0539 0xd9204cc1d70371)) (q (w 0xaf400b40a3945a 0x296383832304b2 0x133a055c1a704d9 0x248205bc58d0b1e) (w 0x2e6413d40c18b16 0x912082c38104e6 0x541a94107802a 0x48e00a896c8217)))) (q (q (q (w 0x10ca09bc0150fe1 0x545594149802a 0x5fe00a838682b3 0x33ba0c7c01507f9) (w 0x545b141b9802a 0x84600a857283f3 0x1aa2118c0151199 0x5412b4239802a)) (q (w 0x91e00a84f8848b 0xeda10ac0150429 0x540ba4253802a 0x86e00a821a82eb) (w 0x7a12ac0150619 0x540d5401f802a 0x68e00a81a28357 0x29200ac015014d))) (q (q (w 0x29e28a855d016e 0x1ac1a2833d0009 0xb3406b83a305de 0x35c2d78920800b) (w 0x15d42be833d068a 0x95e07182c680d7 0x146426285350401 0x4ec23680708403)) (q (w 0x5f6163817d0812 0x1c4091803f041d 0x6ec12983bd026a 0x6ee11681a500ee) (w 0x1792031c0630a05 0x643638b5b03ae 0x163c5998c851a5a 0x75e28c81190da6))))))) (q (q (q (q (q (q (w 0xb1a04bc679012d 0x37e09e813901be 0x326a03ec10900f9 0x163c13e420f8a32) (w 0x250a129c6cf0806 0x156c00b426d9816 0x321205bc58f016e 0x1620a4c149022e)) (q (w 0x41c5eb828b086a 0xc9403f8135065a 0x1660cd80770456 0x64418a82c90565) (w 0x3ca03fc6d1037e 0x5b404c40e381c6 0xbac06682ee8133 0x3ce01e886c819b))) (q (q (w 0x4560d380770229 0x69e5f686c11941 0x41616682790209 0x1f32115c8c107b5) (w 0x1b3c34b4271809e 0x1f6c048801684e7 0x2462e3822f018a 0xc7c31a803d10d1)) (q (w 0x218213cc63d0c72 0x5e4119427b83ce 0x5cc1cd427d9b7e 0x9f46cd833905a6) (w 0xdcc5dd826b009a 0x5a20b9c2cd12fa 0xde442387010dae 0x9f6356829882d3)))) (q (q (q (w 0xa2e45580271141 0xa364488027111d 0xa863d880270f5d 0x8215bcc5f10cd) (w 0xa1a010c7070632 0x13c087428782da 0x2e9417a87688573 0x244a164ca350aee)) (q (w 0xb22127c8ed049e 0x1c1ed42d1832a 0x2fc2ab818e85c7 0x30c2e38655041a) (w 0x33ea05fc6cf037e 0x78c35389f508f6 0x1b3c2ca86790806 0x1c2405f81a2831f))) (q (q (w 0xcc410b8908817f 0xb944bd41a386e6 0x17b40ff4217867e 0xdcc05385151052) (w 0x159c1b441ff898a 0x265c0e588ec85cb 0x22604487d28397 0x285a178c37f1709)) (q (w 0x58c4d142f58b02 0xb3c19e82ec82c7 0x24841628406859f 0x1bf405986b685f3) (w 0x2272059c2f90dae 0x43c44842f984f6 0x19245d8868c861b 0xdcc0ad89b68637))))) (q (q (q (q (w 0x78c2b8864482b7 0xc8e1b989b70eea 0x22b20fac1f51145 0x16c15c432584f2) (w 0xaf401d80168573 0x1c1c12c85650216 0x1c5439881ca8217 0x1102018c23b0062)) (q (w 0x72e47a8b2f00a6 0x120c45383b100fd 0x1b440fb82bb04ce 0x1c1c05380928657) (w 0x68445588bf03ae 0x189430881cb0656 0xd8c00482f88127 0x15c44b7869e8013))) (q (q (w 0x5c05284ab0cb6 0x9641b98097003a 0x146401b870712a2 0x24c56a8b2f0c22) (w 0x29e47a84b90882 0xb820e5c009114d 0x14d407180190fde 0xa0c0a084c5020e)) (q (w 0x171c10680c30a32 0x163405b40c38d9e 0x37a05bc28306da 0x30c01041418c9e) (w 0x181c332823a8043 0x26dc02681e30f52 0x21b4061c373042e 0x844608859006e)))) (q (q (q (w 0x1bd2010c6cf0b8e 0x265c19b83770632 0x41c43181c10dba 0x195405f810d11e6) (w 0x84458884f041a 0x18442e381cb0d9e 0xada049c0a70126 0x2284053c089006e)) (q (w 0x62049c0931156 0x44c08b82c70606 0x1894049410d81be 0x14d40718a428127) (w 0x1f0a106c519098a 0xf5c2fe82bf0216 0x1464428884b0e0e 0x13d215bc0530d9e))) (q (q (w 0x5c01d84fd066e 0xc8c08084030176 0x146410682b70662 0xade04981bf0d9e) (w 0x712170c0371089 0xafc01d810b066e 0x96443289bf002e 0xb84106810f006e)) (q (w 0x1b3c28c8707012e 0x42e04982b700a6 0x5c29d80830fb1 0x149c05d8367094e) (w 0x64408c8965061e 0x71636785190dc6 0x2c9c11981791319 0x226c08180c70e7e)))))) (q (q (q (q (q (w 0xcc402687d91962 0x21641b989b718be 0x2cda0e2c007038a 0x21b2106c52f0562) (w 0x42c45c81c5006e 0x317c044410b8396 0x72c08580a6838b 0x1c7400682328217)) (q (w 0x31c3ef81030e7e 0x32c414683d7198a 0xc8c02687cf07e6 0xdcc4db8c5f0662) (w 0x24c0df88ad000e 0xade4558053109e 0x10c1c180571345 0xadc431822d0842))) (q (q (w 0x22a402981bf109e 0x72c08588ab1162 0x117403a89828087 0x3ac0f0405381be) (w 0xb1c0f9813500e2 0x28b416e82df071a 0x82a02bc30f062a 0x37e003824316b2)) (q (w 0x114149892303b1 0xfac06f81c100e2 0x1174092812b0106 0x5a42c5858500ae) (w 0x674029851b111e 0x1b440c88c5f0f9a 0x79c17c88a3000e 0xd8c0fd8363113e)))) (q (q (q (w 0x42e02180931142 0x65c3b6817d061d 0x64408c85270156 0xa5413b41258a32) (w 0x1d8c02587a517a2 0x256c20f80450eca 0x12340e083eb13be 0x37c03a808301d6)) (q (w 0x162c2c2809f0b6e 0x212c4e681690ae2 0x1f0c658819d0aca 0x1464003885118be) (w 0xe4409280930252 0x42c0e280430d0a 0x1140948172808b 0x6a410640458086))) (q (q (w 0xdea025c519024a 0x8841c281631b3e 0x152c2a186ad097a 0x35c270824f146e) (w 0x2194166800709fe 0x125c0064083937e 0x58c38e8233020a 0xe0c02688eb0206)) (q (w 0x804087808300f2 0x1a1402582e1000e 0x1140498279006e 0x219a041c0430216) (w 0x42c0228083006e 0xa841a0875c808b 0x60c28b8acd0736 0x102414781210276))))) (q (q (q (q (w 0xb1c1b386bb087a 0x149c18782cb0d92 0x64408c80b5032e 0x5cc42740838d0a) (w 0x22b408580430106 0x62041c0451156 0x10f40388409039e 0x1b2435d82c7044a)) (q (w 0x65c590852703f2 0x2d60c88119016a 0x38c5cb826f04fd 0x37e28b84c504c6) (w 0x29b46cd86ad0709 0x1344d1824f059e 0x1ee5c8838300f6 0x12ec11083850521))) (q (q (w 0xb3c53686ad15b2 0xf5c00380d7049e 0x12ec57c8220824b 0x29b420484b715b2) (w 0x22b40658d4f049e 0x29fc3d8412b8d9e 0x4d2032c06500ee 0x1ec09287cf0256)) (q (w 0x22441eb806504de 0x218c05a884f01be 0x22b445588a90106 0x10c342810b008a) (w 0xcac01040438126 0x29c0e54021845e 0x8602181cb0042 0x2bc33f83b10f55)))) (q (q (q (w 0x1b440c881f70576 0x5ca022c5c7045e 0x2284022884d1146 0xbe402180210d0a) (w 0x37ec70485fc808b 0x1961c887c3071e 0x102428381750271 0x16dc1298289002e)) (q (w 0x314032819d0aca 0x8bc28c884b0122 0x2dc2e3804b0d9e 0x1b3c11781290186) (w 0x1e3439a40658b8e 0x267c2f2801707a2 0x171c28c89130382 0x15c4119816280f7))) (q (q (w 0x35743ff85b70706 0x1ec06880d901ae 0x14640038091018a 0xb842e386cf045e) (w 0x19405b810f0096 0x10c0108685008a 0x1140538045006e 0x110c18c80348043)) (q (w 0x1f3c0f188b11962 0x22b462f89b702e6 0x99c42785c7045e 0x10c1b188ab0d9e) (w 0x2fc45840358042 0x218c02183631156 0x164a022c021006a 0x27c00c8c850472)))))))) (q (q (q (q (q (q (w 0xa0c28b84c504c6 0x12025c6850d9e 0xfb426f80250d5a 0x7044cf85e507a2) (w 0x162e480d71226 0x40c057826902c5 0xe0c4d188eb03c6 0x12c448800500f2)) (q (w 0xd443180450d0a 0x171c133884f04de 0x22b4455822f0d9e 0x24c021802106c6) (w 0x861ca8005800e 0x4f201ac4ef01f5 0x682021c13904ae 0x8600284ef0042))) (q (q (w 0x4ea022c31f05c5 0x38c025c1190562 0x82032c517120a 0x11602785eb008a) (w 0x1ee17580dd05d9 0x20e28b84c50179 0xce40ad82751635 0x25f4026812900f6)) (q (w 0x844758c5d042e 0xdcc16684d10bd6 0x432022c04f008a 0x66c08640918a2e) (w 0x38c2b184e68127 0x13143e28535014f 0x844308cb10a2e 0x2be02780450bd6)))) (q (q (q (w 0x63c1e380e313fd 0x145c2628263017e 0x8b404082710e12 0x1eba05ac0af037e) (w 0x5bc2c08c7500b2 0x16642b5835d02e2 0x3bc02785eb0042 0x66c04880af0336)) (q (w 0xdbc6144091815e 0x9c43ec851704c6 0x17ac01080b50122 0x9d41044091815e) (w 0x268c58085490afe 0xe0c58e87b70312 0x2d63428021000e 0x24205bc5eb0122))) (q (q (w 0x229c2f580211856 0x29a05bc0b7009e 0x2dc28b84c504c6 0x24405785eb0042) (w 0x218403288448123 0x8c03a845c80cb 0x24403281bf00fe 0x8e0c88045009e)) (q (w 0x1ebc0b8805902dd 0x634077856b06ba 0x30ac60382710306 0x21342c08023114e) (w 0x1942f580210b32 0x8e022804f0122 0x8b41638b6b0369 0x321442c8113037e))))) (q (q (q (q (w 0x139c3e182e51856 0x38c0258cb109d2 0x145c262826304e6 0x1942f580210046) (w 0x8e022804f0122 0x1c0fa83db0cad 0x11601185eb0042 0x8c2f58021004e)) (q (w 0x20405a86bc8097 0x16601185eb0096 0x36c1d1854700d5 0x66c0a04065800e) (w 0x127408280650d7a 0x25fc14688a70c4a 0x12c28e805903ea 0x8c2f580210b32))) (q (q (w 0x8c2f58021004e 0x50c0cd80528097 0x223c42685810a3a 0x842cc8045049a) (w 0x9c02580230bd6 0x862f580210046 0x66409a801308b9 0xb8a009c0ef0ad6)) (q (w 0x11602780239146 0xdd4073826502a5 0x94171889d0a36 0x1ec19c874700fa) (w 0x85c198804d04e2 0x1c430837318be 0xb3431b88a309a2 0x12e010804f1142)))) (q (q (q (w 0x170c18d8b7f0165 0x18dc003803103da 0x1874333823b059a 0x1660c982c88063) (w 0x360c3a583970062 0x1c333849d0476 0xc630e82cd0c6e 0x19a43d781010375)) (q (w 0x1c24040858118ea 0xe4417c8031114e 0x228445184d10096 0x1eba018c04f0042) (w 0x146c08a88a7001e 0x3ec022889d0012 0x13c450861d0062 0x30ac3e6400f8042))) (q (q (w 0x6e403b8013114e 0xbe42c08c750f5e 0x13c007886104f6 0x2b8a007c03101f6) (w 0x25fc07d40138b36 0x11630e83fa8063 0x195c01081dd0341 0x114186404b801e)) (q (w 0x12c1c881a100b6 0xc6010800f0062 0x90414c40238046 0x1ab436b8b470e8e) (w 0x236c49c8c0b0d56 0x8c00488a70cce 0x18dc10b88a3000e 0xdcc02688a1059a)))))) (q (q (w 0xc44478de70042 0x2c74004404b801e 0x26dc02583210bde 0x3c01888a1111e) (w 0x614526404b8042 0x250c3568297029a 0x161c2d8826b11b6 0x1c62f83791b5e)) (q (w 0x302c02588a3111e 0x8c00488a70cce 0x8400780311142 0xc841ed80088047) (w 0x223c01080070046 0x8e00780311146 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,125359426814007),(1,8855473096557933756468),(2,56081536172085),(3,67),(4,132505513230422),(5,901254202360083727371750375444),(6,1837526928459399234),(7,14363041845),(9,3800466180030908055607),(10,77380144821930869212586167),(11,14631420108),(12,9798992004),(13,2271887398270724926806616072273949),(14,15101305038),(15,8560127016499953066036),(16,1892405),(17,14361829429),(19,118211727859765),(22,37936842579973),(23,15637487668),(24,14362009653),(26,12214526006),(27,15101255873),(28,53332085850177),(29,132506252320956),(30,15101075511),(33,118761551298710),(34,100612226949207),(35,44130662833801567939444756),(36,75565981140040666950696996),(38,34088551882759),(39,1744983),(41,972878135564673110),(42,104465886683271),(43,4990037321191416655215065509838901),(44,14942340134595981451281),(45,712789),(46,125908443381812),(47,436896447284650038),(48,1581108),(49,8486475169637701525687),(51,292768063861006357),(52,8191322743261434282064),(54,1108003718115483700),(55,824255499839086727),(56,96768164659336),(57,100609676443681),(58,1122437),(59,1187977),(60,279806489250021333340371779589),(61,25389656059914327735590918),(62,1787965339640979460),(64,16174817437),(65,1040453574143418518),(66,15503581351),(67,11007057972),(68,126450683084828),(69,2150168173686488538573141751021585),(70,7932955736240360235158),(71,1491011),(73,118761685786781),(74,534855080903521156723378675765),(75,9445818460258180980943),(76,8892362064610836152453),(77,11946663988),(78,1130522268155822230),(79,8855477608954795319428),(81,864796144500441141),(82,8892344075504718643415),(84,129757876101284),(85,123709554868369),(86,8892366594602031390903),(88,12617556020),(92,118209782014004),(93,9076811514592278274198),(96,262472003637472708848689463340),(99,55531041890309),(102,262463237560104336745761579014),(105,127005875036212),(109,262472608247997001149398294557),(112,10000425012),(113,14295408774),(114,138001326964788),(116,117107988783156),(118,10537312308),(120,10000310324),(121,1080987613143760951),(122,14295408692),(123,125906363514932),(124,12282290311),(125,14362787894),(126,117107988668468),(127,7822122130718134927413),(131,12483674284),(135,123709285892160),(136,1107991073731534900),(142,118210252169351),(143,11074052148),(144,968374535937228936),(145,12953559214),(147,127554490237064),(148,7181353025),(150,117110606323764),(153,1035946124077441161),(155,12685000756),(164,74356907868128919269032068),(165,7748474770410060284051),(166,508963939410378799),(167,4990022472861050969603798968434708),(168,968374536339792006),(170,8265096166422635626561),(171,121508518396059),(172,132504104657056),(176,1126032413094551604),(181,62126769496081),(182,16175145189),(187,1107986123714625588),(189,125906699345972),(191,106115691372716),(192,8892380076810255237173),(200,15503646887),(203,118209782366374),(207,1044961019443609733),(208,15436791910),(209,549474892694085685),(211,9445818460808205271204),(213,9445818464107209818298),(215,81922609545268),(216,32040334703977153670840324),(217,56631627399206),(218,127555161325704),(219,12617670708),(220,132504104657041),(222,8855410023620544725138),(223,16175145191),(227,7822239228153448603702),(228,1315079681447600132),(229,117655261151318),(230,11611185204),(232,72846340952475784269037701),(233,1122439),(234,15369281588),(235,8560320698225388019895),(236,117661972430864),(237,8117414136789093621828),(238,6912925761),(239,864794491541258292),(245,1324087980348203014),(247,12282355879),(248,11745419399),(254,9076667379610174193814),(255,596755108945965916275926818869),(257,6936484734004196188212),(258,1035946126090944695),(259,8560325178182092259462),(263,123709488226439),(264,66498890031611783012221060),(265,72544257076034364935536773),(266,9224457534121304514753),(267,35737819324461),(268,972894630453682326),(269,72846340916441489759248436),(270,127555161342116),(271,824220861128753239),(273,9799016580),(274,12953460909),(275,127005874700375),(276,62128715735087),(277,1080925489730175041),(278,16174817457),(279,15638257893),(280,1153054010523369524),(282,50583239294995),(283,16174686383),(285,7382458423),(286,11879702673),(287,15503646807),(289,468429892758446116),(290,12819341489),(291,1107994922022248500),(298,7047507517102942773384),(300,1153045214363582679),(301,1035946675980976311),(302,1040453574143418566),(303,534855081272483060347640209431),(304,65289926868105609951502389),(305,972895731307782279),(309,508942496181952557),(310,272378847796733870283373772839),(317,123709420126272),(318,2494998853555024430297012144144404),(319,118761551216773),(320,74357424381469331945603206),(322,65289927183382873306366055),(323,1153054011127464100),(325,8486511196778003087413),(326,1008922870535585845),(334,65289927034743744034037822),(338,62128917176382),(339,1031442526463107124),(340,125906027847732),(341,972894627433701428),(342,127555161341989),(343,8486475169635688046739),(345,9076843019995104592008),(346,6752183933051188600902),(348,15100207168),(350,77380144799410672119767247),(352,118758464290951),(353,1085497267937902644),(354,279807395833728110513388732462),(355,1196169),(356,14942340134595981475869),(360,14942340134595981746205),(361,32989308706842),(363,12282388532),(364,122607560253492),(365,70126147101300737210228788),(368,1013428125872685110),(370,14832804046),(371,2292174755704676234238833057022001),(376,901179),(377,46733271146501),(378,7382769711),(379,103366643712052),(380,117654187327552),(381,97867541938228),(382,57181517307911),(383,103365100077108),(390,116554675683392),(395,1108003718585311284),(398,4169432590551519764557),(399,7181353014),(402,7181434966),(403,1013431976378949798),(407,1085491219885859022),(408,35737819324438),(409,9076883578784258359348),(410,2292174757820739180954049361215517),(420,968374536339898420),(423,100059853537332),(424,12685107252),(426,125351036977204),(427,1085488469428854836),(429,8194355954599474983920025418997789),(431,103914653884478),(432,12684861492),(437,123705862881296),(439,7933059304186637459489),(443,67707778957690430441365557),(446,105563586043937),(459,2292184664061653044444680373518352),(465,382838957366747165),(467,609136020865042665324292497545),(480,32039855016569794759639046),(490,42539859947085276503592313269042782261),(493,58280626372673),(503,125358017388676),(520,1080989267780247616),(521,60477502054422),(523,67626475364429),(530,121510330744928),(557,954863736451006548),(560,8892344074404938121361),(561,121510195667029),(565,15301640279),(580,819740898450915381),(585,794683),(598,262463237633904823839481896966),(599,77380144848943670346776751),(638,1085495068646285488),(641,1035946126090887302),(645,999917878962077846),(646,508963939410493510),(659,118209782268051),(667,972894626695389236),(682,3911124121526621863942),(692,117661971939383),(699,53332421115933),(707,508963939410231334),(725,1126023616867565729),(726,1126032413833306332),(728,508963939410296894),(732,16107044951),(755,468430989786759215),(758,1130522268155428926),(763,4169432591651031146543),(773,8892357587952733921380),(794,67077591801911),(795,56628540227631),(801,12282208308),(811,117661972824128),(817,1085497267669606588),(820,6308683798),(821,1080982120351064196),(837,10537295924),(846,999917878962077875),(862,117661972529180),(870,1013428127551504567),(906,1751958533056086060),(907,1787965337157812228),(909,1823994134176776196),(910,1842008532686258180),(917,2271773491464582780496249394085892),(926,117661972742198),(928,3350823),(929,1769972931565568044),(931,1783483730447679532),(933,1819512527466643500),(934,1842030525603495980),(935,103366375276596),(940,6752183933051188600926),(944,262468980400491885850469367826),(947,72846082648514208632062006),(948,14942340130748496445506),(949,14610298737421724516418),(950,972895730301067430),(967,56823350899569048402034740),(989,35738289045533),(1008,118211795779636),(1010,117660629925952),(1013,140749368041524),(1014,1008886589873487968),(1017,1107986125392363572),(1021,454892702778163205),(1022,62129320009773),(1023,995401077208121372),(1024,124807187562548),(1027,124805576818740),(1046,106115154346036),(1053,118207835955252),(1054,123709488275508),(1055,120960709206068),(1066,1008885488952279121),(1067,972895727750635572),(1069,4362469405),(1070,15033172055),(1084,1013428673146036276),(1087,954848892909838389),(1100,9113736533434378256436),(1106,11007139892),(1115,1026942217787015196),(1121,1157525167309324342),(1123,35738154885149),(1127,6308913214),(1129,9076662876008936013876),(1133,67077793439806),(1137,67624126308374),(1139,1085491219684565180),(1142,32989040254996),(1144,135800693096500),(1146,15436906601),(1156,67076518060087),(1164,131953610006582),(1180,62129319952446),(1185,32039153918684608174850087),(1186,15034212557),(1187,418870503634346005),(1190,1004349450711711764),(1192,125357211328576),(1194,1026940575633997924),(1195,88521222914112),(1208,6510313551),(1213,35738154885168),(1215,712759),(1222,4362469408),(1223,6510092336),(1233,34088551882790),(1238,3984965149814021595204),(1242,4362567712),(1243,35737819324454),(1247,1026926273861558336),(1248,62128917282848),(1250,62128917299217),(1262,554002134774620228),(1266,51681409032214),(1276,9076770979996205498463),(1285,122060220833975),(1289,14831853600),(1292,972895731307806868),(1295,8187994177),(1300,67077793439838),(1302,12886466733),(1306,53331481591837),(1309,1107994922022486151),(1311,33551491928950896100589612),(1313,123709488275604),(1321,77380144799408473029337248),(1324,118757994446981),(1336,1153058959735431356),(1337,1080990368634101844),(1346,549710667369743580851375718438),(1351,554003234286264358),(1360,508963939410493478),(1382,508942496181780497),(1386,125356540239926),(1387,125358553505876),(1391,62129655119889),(1393,51681207705638),(1407,869298093987987519),(1408,6510305342),(1409,123314603042287727034376258),(1414,490942942623146004),(1422,7382769719),(1424,118210252169382),(1427,3691388975),(1431,16107995241),(1435,972895729294246024),(1438,131951059804241),(1442,468430992672219143),(1443,468430992672809039),(1446,54429986775062),(1481,1031444175731146949),(1483,8412688192243149996164),(1485,126456722956352),(1487,62128715882575),(1489,12684107808),(1497,2292184663457042605729569818902594),(1510,972895729294057607),(1513,88255422209552704338296836),(1530,1067443828376248418),(1541,7382507579),(1545,16108011625),(1546,62129319977025),(1562,9076770979996407218326),(1567,55531511914516),(1581,436884902009823261),(1583,4362510365),(1594,6510329873),(1598,60477300727830),(1602,9076770979996205965462),(1616,1085495068914892964),(1618,508963937866866736),(1623,118761551708317),(1624,14430150813),(1625,508963938873499696),(1629,121506840191070),(1630,1013431976379072695),(1635,14905446628856040955950),(1641,8486515706432528638086),(1643,468429893161099300),(1644,53332622811168),(1647,12684107805),(1656,123160269398222),(1658,609134207402548785637947490454),(1678,508967238012510256),(1703,1008892638194090080),(1710,123705863176220),(1720,743151119899574357),(1729,508967238012370989),(1733,743151120033816661),(1738,74357129229051205103435926),(1741,32040297616812779986280454),(1747,5839003703),(1748,981897982155915292),(1751,62129319952449),(1773,14905446628856040898589),(1774,1080989269927731296),(1778,14942245543610643791878),(1781,14905446626656480772125),(1783,262470492295757778017409187846),(1792,8560329635047307460663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2689477 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x229c06d80810d79 0x1c1c185811272 0x8445088a3111e 0xc401182f90cae) (w 0x31d40ec404b801e 0x19632b88a70372 0x1440f587411605 0x2a8417a83970dae)) (q (w 0x199c4e28a290a1a 0x1c2c0849300ca 0xbe401088a11146 0x3ec00780310046) (w 0xc4450861d0096 0x70c38b400f8042 0x28fc08184ad0ed6 0x15dc66c804d0ce2))) (q (q (w 0x160458e84930cd2 0x32c43e2837d0706 0x21a442282cd0c6e 0x84007800710ce) (w 0x3c27780070072 0x239c130886c8047 0x290c06588ed066e 0xc628b884510c6)) (q (w 0x40465881ff0fb1 0x13403d83770662 0xdcc62f8331012a 0x1428b84d1059a) (w 0x1222025c00f09de 0x14018804b1962 0x8e00784ef0046 0xc60118027001d)))) (q (q (q (w 0x226c383825907a9 0x17cc31a404b80f6 0xa426f841b0d5a 0x331c174871b005a) (w 0x62c3954051800e 0xbcc4da83990db2 0x25402540658346 0x1f2c4488519033a)) (q (w 0x85c032404b859a 0xcc40818373009a 0xdcc02689b700a2 0x4a419881030ec2) (w 0x13bc00282cd0bce 0x1444da4065801e 0x1d840328daf02f2 0x4a401181030096))) (q (q (w 0x179c4db833118be 0x13bc0188005059a 0x12e0078373009a 0x9642df82bd0ecd) (w 0x14642788591186 0x250c2db848d0299 0x161c1358c0b0ae2 0x1443338daf0b62)) (q (w 0xde43e18565033a 0x13bc094800518be 0x12c007884f0a32 0xcbc2df404b8062) (w 0x9646ae87ff14a6 0x2192028c8630a32 0x704143871b018e 0xe8c25683371bd6))))) (q (q (q (q (w 0x21b4081870700a2 0xe0c1308307009a 0x218c28c8869000e 0x13bc00282cd0bce) (w 0x12c42f8845001e 0xe2011c0310046 0xc600784ef000e 0xc4025c61d0009)) (q (w 0x2e6c011800f09de 0x852011c0230042 0x123459e8a710dce 0x14c42d283291726) (w 0x2864064853d02ae 0x60c35f84e7172e 0x864140801900ee 0x1b5413f813b0086))) (q (q (w 0x160418387010202 0x131416680210706 0x9c28b826301c6 0x3a018c023001e) (w 0xdc3e740518126 0x8b40b682ac80cb 0x22b44588b97095a 0x9fc02180e30352)) (q (w 0x3c00384c504c6 0xa1c3fd88a880d7 0x22c46f587090e36 0xbbc0e08037115a) (w 0xc341d180d7066e 0x78c080810300d6 0x9844d18307009a 0x179c1c880070706)))) (q (q (q (w 0x1942778005059a 0x360a01bc00f00a2 0x1c5c0068747092e 0x1e449c823b0e3a) (w 0x1f3c04088b10cce 0xa3445685e7000e 0xdc17e85170a32 0xc1c08184ef000a)) (q (w 0x13600782cd0706 0x150c2a584670ed1 0xa4270841f0836 0x35c6f5871b005a) (w 0x40c02680cd0746 0x1c1c182fd060e 0x22b400282cd0bce 0xdc28b8519051a))) (q (q (w 0x1430e800f09de 0x8c018800f09de 0xdbc50984e68053 0x13141318cb101c6) (w 0x3c01180270a2e 0xb4170884e805b 0x3c01183910052 0x8f42ee806e8047)) (q (w 0x3bc1c683ef035a 0xacc16e894509ca 0x3e451d8cf10422 0x30d413f8c850266) (w 0x10c28182051416 0x16640138517098a 0x8c08c86d30042 0x28b40c04029801e)))))) (q (q (q (q (q (w 0x22c4016c0710566 0x2b3414980f9023a 0xde43d880eb1a9e 0x6740cc813b131a) (w 0x14c0c1813312ae 0x464369802109de 0xc6014800f0046 0x3e4159816d00ad)) (q (w 0x46436981211a9e 0x47201bc00f0046 0x1b4c00880f9005a 0x4600780230232) (w 0x52c18981ef0719 0x1b4c16f84cd0a4e 0x1c46c588a8805b 0x5b40cf40438132))) (q (q (w 0x6cc17481b0809b 0x13445485c319ae 0x1fb4012804303c6 0xe6c1498011005a) (w 0xdc0c1812f131a 0x8c180831f0232 0x145c44884ef000a 0xa428c886306f2)) (q (w 0xb201bc00f0062 0x8c08c82c70262 0x78c6ca402d801e 0x1d642c383f30ae2) (w 0xb401b88b1056a 0xc428c886306f2 0x1401181190da6 0xb600784ef0052)))) (q (q (q (w 0xc64318c5f0f9d 0xaf464284630fa1 0x1c1c6d487cb14e2 0x17b419b803b11ce) (w 0x317c3cd818b0736 0x2ac36980bb06f2 0xde011800f0232 0xacc051869b0cc5)) (q (w 0x3e408e801110fe 0x3c01181190da6 0xc9c669876c8023 0x5b40eb81d08087) (w 0x13842a5801a809b 0xfc02689bf10ca 0x217c02182af01fe 0x8400380110a06))) (q (q (w 0x1b4c05d84ef000a 0x32c34280290f8a 0x3c01181190276 0x841d382c68023) (w 0x3c01181190da6 0x6c01b80108037 0x46014802d0062 0x26343cd829f0fb1)) (q (w 0xa14436403798be 0x2cdc0c18011006e 0x8c08c80ab0036 0xc400784ef000a) (w 0xc428c8029005a 0x46014800f005a 0x3c27780290095 0x18c01340118022))))) (q (q (q (q (w 0x44011800f0042 0x2cdc1d580148053 0x3c01088b104b6 0x54200ac0110046) (w 0x545e682c7055e 0x13bc0148005050a 0x3c01181190042 0x6a400d8b36800b)) (q (w 0x560088023001e 0x840564005800a 0x14640088023001e 0x1bfa00dc00f000a) (w 0x4841b380cb04fa 0x1c0ae819b011a 0x199c1468301063e 0x4643ac85850b16))) (q (q (w 0x13bc145801b1162 0x9c00880230042 0x3c00285190a2e 0x198402082128053) (w 0x1b240bf862f0032 0x65c59082b30a4e 0x8c08c86d30042 0x145c43f801b0022)) (q (w 0xb6014800f000a 0x48c37f822515fd 0x78c0f78a8f03fa 0x4643698121005a) (w 0x22c433380110046 0x13bc010828b0036 0x1428b80270a32 0x152c586402d801e)))) (q (q (q (w 0x12840a7868d1766 0x35c01681a50f62 0x1b4c00380290f9e 0x162c2b88667051a) (w 0x22c408c87590b0a 0x84277828b0036 0x145c01380110046 0xa600780050a32)) (q (w 0xa403b885500d1 0x6c45887590ae2 0x146428b828b004e 0x46401084ef000a) (w 0x18a002c00f0046 0x1874145401b8a2e 0x3c27780210036 0x1600280110046))) (q (q (w 0x3c00285190029 0xaac4788148800b 0x131428b80f503aa 0x20fc1728005054e) (w 0x13c02e400f800a 0xe7a007c005001e 0x461688c5b06b6 0xdcc20981010539)) (q (w 0x1641cb40158cce 0x53411d8d830e96 0x69a00dc49d0cce 0x140ea870702da) (w 0x8e002805c8043 0x874093824500a9 0x8dc00f402781f2 0x7c07080188053))))))) (q (q (q (q (q (q (w 0x4dc1a88041046e 0x32841618801100e 0x140b681d50caa 0x6403a8206803f) (w 0x4dc17b8106805b 0x6d409387eb03e2 0x4da018c00503a6 0x1d40588127010a)) (q (w 0x21c0188019005a 0xcec1734031800a 0x34741cd85750a92 0x65438182a50b52) (w 0x1f2c539849d06e6 0x23c44b889b1096 0xfe0ca8334806f 0x22fc3ec81950021))) (q (q (w 0x105c5d9401186e6 0x1274152866711b6 0x10401f87d28083 0x461b98b010022) (w 0x15dc51a849d1765 0x21644b88667032a 0x440e388530f86 0x3c2e480370252)) (q (w 0xc4308822f011e 0x7c38781d5114a 0x4600285990722 0x4dc1a880290059) (w 0xccc6508801010e 0x5b40ea800f1132 0x1be4182401f800a 0x11a014c6af151e)))) (q (q (q (w 0x1406580f101c2 0x140308860807f 0x1f1400d88668083 0x189401888a5045e) (w 0x21a41a7808f03aa 0x1c3c002806110da 0x4400f859900c2 0x7c40934011800a)) (q (w 0x184411780368037 0x3c02d8031114a 0x7c387800503aa 0xde1c880110b32) (w 0x3c030805b10bd 0x4601b8011000a 0x1400782db05fd 0x6416582a8806f))) (q (q (w 0x1408081170612 0x229407681bc8087 0x141b04047800a 0x3c00f889a8097) (w 0x14600282fa809b 0x382029c00505fd 0x140744055800a 0x16600280f080af)) (q (w 0x72202ec00501f9 0x1416b4063800a 0x1a6002835080cb 0x1f82035c0050e9d) (w 0x1409b406f800a 0x1e600287f280eb 0x20b203dc0050f1d 0x1441d407f800a))))) (q (q (q (q (w 0x236002883e8103 0x190a048c00510ad 0x140b04093800a 0x2660028176812b) (w 0x1a2a051c0051149 0x1411840a7800a 0x2be00288d2815b 0xd22059c00517a5)) (q (w 0x1412340b5800a 0x2ee0028536816f 0x20f205ec00506ad 0x1410140bf800a) (w 0x31600281ae8187 0x3d2063c00501d9 0x1443c40c9800a 0x26e002809a8197))) (q (q (w 0x752066c0050435 0x1403040d1800a 0x35e00281b680c3 0x34a06cc00501c9) (w 0x1408f40d3800a 0x1ce002807281b7 0x1b206ec0050399 0x14043406d800a)) (q (w 0xbe002802e810f 0x3da06fc00502f5 0x1409640e1800a 0x2c600280b081c7) (w 0x77a072c0050221 0x1405c40e7800a 0x3a600282a88173 0xa075c00506a9)))) (q (q (q (w 0x141a74003800a 0x3be002831681db 0x6a002c00505b1 0xdc016807503a6) (w 0xe7a00dc0d1010e 0xb61b9897b02ca 0xb545a38b451bdd 0xc1457186b30d6a)) (q (w 0xa4c03881e30616 0xdcc2a18947005a 0x8d46f284e081e3 0xa4c4bd80671bb6) (w 0x78c0f281e900e2 0x15c454240f586e6 0xc1457180430d66 0x21c1b980f101ea))) (q (q (w 0x6c01780f301a2 0x146405187d91826 0x8c00f88b11182 0x17ac008808f01a2) (w 0xda026c04d00b6 0x2a411780310dd2 0x13445f803781a2 0x1294066401f803e)) (q (w 0x1c1c0108287003a 0x213c42c816d01a2 0x161a00fc01f0022 0x22ac01780f101ea) (w 0x1f3c01b80310c4a 0x23c06880a30e1e 0x22b400788910d0a 0x1844318373003e)))))) (q (q (q (q (q (w 0x27e446740218022 0x304c00a4031896e 0x8428c8685112a 0x43c01b800f003e) (w 0x31f2026c021001e 0x2a638186ff04be 0x8433385190706 0x33600f86851826)) (q (w 0xb419b803f00a5 0x10c055403f92f6 0xa7c03887b503c6 0x34404385190526) (w 0x13746598b9e8087 0x10c0168067007e 0x22400d8373005e 0x304c19280cd10ce))) (q (q (w 0x13bc00f86850022 0x134010803d01a2 0x3a400c401b806e 0xfcc285869d022e) (w 0x1bfc2b886ab0bea 0xb4a010c6671272 0x253404f402d828a 0x9601280d507b2)) (q (w 0x150c25d81470a55 0x3292017c6d70b0a 0x3c2b4403f8922 0x10c02d80228087) (w 0x8f4038401b8036 0xdc43dd404380ee 0x214c1bc8020809b 0x3440438919006e)))) (q (q (q (w 0x1464076801f0d0a 0x46008801b109e 0x199c2d8826d0b0d 0x3c008873c803f) (w 0x5b401340118036 0x344007889b018a 0x6e00880e101be 0x6c02d81970045)) (q (w 0x37c032807503de 0x2e8c06f401b8022 0x952010c01100e6 0x1e4188866b0066) (w 0x1d4369806503de 0x4406f80e101a2 0x195a00dc01b0d0a 0x344008800f00fe))) (q (q (w 0x6aa007c01b0042 0x1bb40d6867d0952 0x4fc03a80690dd6 0x13145cb80bb0162) (w 0x3c04682e50192 0x462628517195e 0x23c008822b10d9 0x218445183da8023)) (q (w 0x2e5a008c08f0022 0x1f3c46383370162 0x131406485171962 0x44427889d10c6) (w 0x55442f4011801e 0x23c00888970037 0x1c180805e8023 0x17406d80508043))))) (q (q (q (q (w 0x8601080108047 0x6402b811b015d 0x1b4c03280b90046 0x84448889d0047) (w 0x8c43040218022 0x46008802110be 0x14f4658837d1381 0x33d40414021811a)) (q (w 0x145c04684c50d9e 0x860108010804f 0x8a414d81091b35 0x19a42498c1515c6) (w 0xce1b98581131e 0x4401088971096 0x213445180328043 0x972010c0110042))) (q (q (w 0x40420189e50ae2 0x544558027084a 0x1a146ee808d0a2e 0x213c448889d001e) (w 0x2772010c0110042 0xe0c38085a50d0e 0x21941be8581163a 0x23429e8cb1001e)) (q (w 0x62013c06f07a2 0x9c4224033822e 0x3c342841110c6 0x44010885f10c2) (w 0x6a010c0230023 0xc0418f802110de 0x2e8c071401b8022 0xf6c44e402180e6)))) (q (q (q (w 0x6c43088730047 0x460088301063e 0x12200dc08f0071 0x1ec06c81c10a7a) (w 0x9e063804b0146 0x1e142a589470015 0xcdc19d871500f6 0x216c4638b270496)) (q (w 0x22a41eb80270f9e 0x213c0078373115a 0x6c00788a90c46 0x34484400b8022) (w 0x1d3429e854b03b6 0xa5c19b833b0186 0x1f3c42d88c70536 0x377445483d7004e))) (q (q (w 0x213c094800f0d0a 0x2c008808f0036 0x25444df80268017 0x2c008800f10ca) (w 0xb240af82d2801b 0x9a439887370e2a 0x94419b807500c6 0x26b403d8c3f0056)) (q (w 0x21944a889bf0486 0x218c3e2854710d2 0x2114047800d001e 0x41a005c0110016) (w 0x204029832d01ba 0x1d4058801900aa 0x1b4c03680ef0172 0x8a005c00b001b)))))))) (q (q (q (q (q (q (w 0x2c43088731146 0x46404c400b80c2 0x6e007846a8023 0x4a011c04f0015) (w 0x15e4277865706e6 0x3802009c0230016 0x195c44a8373037e 0x4c027800b09de)) (q (w 0x2c2dc800b00b6 0x13bc02280fa8027 0x14406d845a804f 0x64436880c5062a) (w 0x19401381a101a6 0x16c27780fb009e 0x2f2009c0130016 0x25fc42581591976))) (q (q (w 0x4c2bc805b0b72 0x682009c0230016 0x3ec277821f044e 0x2c277857912fe) (w 0x217400540138026 0x2843d9400b8026 0xf0420a841b10b6 0x40c2f987d10156)) (q (w 0x238c01480950202 0xdcc45a86d50dae 0xf443282fd0ce2 0x1c6a009c00f0016) (w 0x15540678ddb01aa 0x60c29e88b70736 0x24242b885bd014a 0x19c433982fd0026)))) (q (q (q (w 0x96405488930c16 0x21ec2cc8519017e 0x21941b98707116a 0x227c007800b007a) (w 0x17ac47a800f1172 0xd7c01d4013801e 0x744aa860b0b7e 0x1c1c28c809704b2)) (q (w 0xdcc00988b3001e 0x22e4005803d10ca 0x72009c00f113e 0x4405680b70d9a) (w 0x1b4c005870700da 0x227c00988510047 0x4e00d800f1172 0x2200dc0bf114d))) (q (q (w 0x2c2cc801b017e 0x294002816e8013 0x31c053819d008e 0x14642b2804b0136) (w 0x5c1078018800b 0x6e01d80b101ae 0x1c1c4638259066e 0x1428c889b0f96)) (q (w 0x1c1c12c801a804f 0x74230401b8a32 0x60c0c58a530f36 0x6c19b88c70736) (w 0xa600285190e0e 0x4f42d580030a15 0x83c08b81d30bda 0xcdc05880d70032))))) (q (q (q (q (w 0x1f6402688c70526 0x1428c83730052 0x296411140038016 0x22c151402b827a) (w 0x1d442a5807d0ae2 0x1d0c03d8025013e 0xcec1eb80b10e8e 0x231c59383370686)) (q (w 0xa400187d9009a 0x14640098373004e 0x24003800b000a 0xe0058599064a) (w 0x13f447a8097002d 0x6c12c8075046e 0x3c28c86110e0e 0x2c001800f165e))) (q (q (w 0xe00585990396 0x8c00d8cdf0f85 0x2162004c00b000a 0x72c0018009001a) (w 0x12ba001c00b0b32 0x1c1c00e86ed094a 0x1b542d6400980ea 0x15c400b87010cb6)) (q (w 0x8dc00480a5057a 0x146412c801b00ea 0x8c17083830016 0x184436800b0e0e) (w 0x369c001c0030082 0x1bc45fa806a8013 0x1b5435583370e0e 0xd40398a1f136a)))) (q (q (q (w 0xc009800b0012 0x13bc03087e48013 0x2b5a004c0030012 0x24007805b009e) (w 0x1843e240098006 0x5e03088688027 0x6e00780010e79 0xe00485b90005)) (q (w 0x104c3d781010155 0x199c0058acd002a 0x2004c0030c26 0x2aa00ac00f017e) (w 0x1e6c04880cb0066 0x1464002816b06d6 0x2c00180150036 0x213400287c2802b))) (q (q (w 0x200ac00b002a 0x35c0194001801e 0x1ecc19b80cb0156 0xde40018acd136a) (w 0x6e007800b0a32 0x14640c383790011 0x16ac04f40098016 0x2ac2f6813d0f6a)) (q (w 0x2c400c811703a6 0x2b344da833701ae 0x14641bc80030d0a 0x6c004801d8016) (w 0x60c3800b0002 0x2626d816709bd 0x216c1a18297003d 0x213456a89b5003a)))))) (q (q (q (q (w 0xde40018001063e 0x600a800f030e 0x32f404e85ab0581 0x1d402c80b70032) (w 0x1b400880e5016a 0x2c28c86d30232 0x1ac3588d708023 0x26d41eb83370012)) (q (w 0xc3128021111e 0x443e6889f00e6 0x3c00080930722 0x4604e85aa8003) (w 0x24e4178831d0181 0x199c2e185f70ffa 0x561c180030c3e 0x2407381170061))) (q (q (w 0x260058519066e 0x102404f80110055 0x39c06b80b1022e 0x2c28c80030d0a) (w 0x1f45a680b28023 0x6638a87470e62 0x6432582490bad 0x661c18003164e)) (q (w 0x175c3d381c10085 0x9a401f82c515be 0x4403a80850032 0x26fc0128009005a) (w 0xbc00a88670d9e 0x1442f80130706 0x2c01e8519017e 0x187c00b80070d0a)))) (q (q (w 0xe00780eb0006 0x9ec001800d01d9 0x774000c0010016 0xe000800b0572) (w 0x3ea002c97f0001 0xc0d08005047e 0x109de 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h60 h62 h63 h64 h76 h79 h92 h100 h122 h126 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2689477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4002,(R u1 Z3 1),(R u1 Z3 1)⟩,Z983,Z1791,Z2630⟩,⟨⟨Z288,Z4090,Z288,Z288⟩,(R u85 Z1158 85),(R u101 Z1995 101),(R Z2856 u127 127)⟩,⟨Z512,Z1341,Z2205,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R u15 Z749 15) u143 143),(R u63 Z1571 63),(R u63 (R u15 Z2392 15) 63),Z3773⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4025 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1039 u92 92),(R u37 Z1873 37),(R u36 Z2659 36)⟩,⟨⟨Z372,Z4126,Z372,Z372⟩,(R Z1203 u20 20),(R u36 Z2030 36),Z2907⟩,⟨(R u76 Z592 76),(R u21 Z1458 21),(R u37 Z2278 37),Z3352⟩,⟨Z818,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4045,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1069 85),(R u37 Z1906 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1228,(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨Z618,Z1512,Z2333,Z3506⟩,⟨Z883,(R u37 (R u1 Z1666 1) 37),Z2488,Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4069,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1110 85),(R u101 Z1941 101),(R u126 Z2797 126)⟩,⟨(R u76 Z488 76),(R u121 Z1280 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u126 Z3188 126)⟩,⟨Z683,(R u126 Z1545 126),(R u126 Z2369 126),Z3645⟩,⟨Z934,Z1732,(R Z2588 u122 122),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1016,Z1811,Z2643⟩,⟨⟨Z300,Z4094,Z300,Z300⟩,(R u85 Z1168 85),(R u101 Z2000 101),Z2869⟩,⟨(R u15 Z529 15),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2217,(R u126 Z3305 126)⟩,⟨(R u15 Z781 15),Z1584,(R u63 (R u15 Z2401 15) 63),Z3816⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4029 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1045 21),(R u37 (R Z1888 u5 5) 37),Z2677⟩,⟨⟨Z403,Z4133,Z403,Z403⟩,Z1215,Z2047,Z2911⟩,⟨(R u76 Z598 76),(R u85 Z1481 85),(R u37 Z2290 37),Z3412⟩,⟨(R u76 Z822 76),Z1641,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3904⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4052,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),(R u37 Z1911 37),Z2765⟩,⟨Z455,Z1232,(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨(R Z643 u5 5),(R Z1525 u62 62),Z2344,Z3522⟩,⟨(R Z904 u20 20),(R u101 (R u65 Z1692 65) 101),Z2541,Z3948⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4073,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1129,(R u37 Z1960 37),Z2812⟩,⟨Z495,Z1305,(R Z2167 u122 122),(R u126 Z3199 126)⟩,⟨Z699,Z1554,Z2373,Z3663⟩,⟨Z956,Z1758,(R Z2593 u122 122),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1025,(R u36 Z1819 36),Z2647⟩,⟨⟨Z332,Z4115,Z332,Z332⟩,Z1180,(R u36 Z2017 36),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u76 Z541 76),(R Z1389 u92 92),Z2221,Z3317⟩,⟨Z791,Z1606,(R (R Z2431 u79 79) u127 127),Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4036,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),(R (R Z2698 u100 100) u124 124)⟩,⟨⟨(R u1 Z408 1),Z4137,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1219,(R Z2058 u100 100),(R u57 Z2926 57)⟩,⟨(R u76 Z606 76),(R u85 Z1490 85),(R u101 Z2311 101),Z3488⟩,⟨(R u21 (R u1 Z836 1) 21),Z1652,Z2475,Z3909⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4057,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),(R u101 Z1933 101),(R Z2777 u62 62)⟩,⟨Z469,(R u57 Z1245 57),Z2117,(R u121 Z3040 121)⟩,⟨Z663,(R u126 Z1533 126),Z2356,Z3546⟩,⟨Z922,Z1712,(R (R Z2563 u58 58) u178 178),Z3953⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4082,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1133 21),(R u37 Z1971 37),(R u63 Z2823 63)⟩,⟨(R u76 Z499 76),(R (R Z1313 u58 58) u154 154),Z2188,(R u126 (R Z3206 u122 122) 126)⟩,⟨Z723,(R u15 Z1559 15),Z2382,Z3670⟩,⟨Z968,(R Z1762 u100 100),Z2610,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4020 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,(R (R u36 Z1841 36) u164 164),(R u60 Z2652 60)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4119,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1196,Z2025,Z2897⟩,⟨(R u76 Z548 76),Z1393,(R u76 Z2256 76),Z3322⟩,⟨(R u76 Z814 76),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2435,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4041,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1064 85),(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1224,(R u57 Z2067 57),(R u121 Z2935 121)⟩,⟨(R (R u76 Z614 76) u92 92),Z1501,(R u101 Z2322 101),Z3496⟩,⟨(R u85 (R u65 Z862 65) 85),Z1656,Z2484,Z3914⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4061,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),(R u101 Z1937 101),Z2792⟩,⟨Z479,(R u121 Z1268 121),Z2135,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z669 u69 69),Z1540,(R u126 Z2365 126),Z3602⟩,⟨Z927,(R u36 Z1727 36),Z2579,Z3957⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4086,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1144 21),(R u101 Z1985 101),Z2838⟩,⟨Z503,(R (R Z1337 u92 92) u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u63 Z3226 63)⟩,⟨(R u15 Z731 15),(R u63 (R u15 Z1563 15) 63),(R u63 Z2388 63),Z3746⟩,⟨Z972,(R u36 Z1772 36),(R (R Z2618 u59 59) u179 179),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4003,(R u1 Z5 1),(R u1 Z5 1)⟩,Z984,Z1808,Z2639⟩,⟨⟨Z291,Z4091,Z291,Z291⟩,(R u85 Z1159 85),(R u101 Z1996 101),(R Z2858 u127 127)⟩,⟨(R u15 Z524 15),Z1358,Z2207,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z777,(R u63 (R u15 Z1572 15) 63),(R u63 Z2394 63),Z3774⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4026 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1040 u92 92),(R u37 Z1874 37),(R u60 (R u36 Z2661 36) 60)⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,(R Z1205 u20 20),Z2031,Z2908⟩,⟨(R u76 Z593 76),(R Z1470 u157 157),(R u37 Z2281 37),Z3357⟩,⟨Z819,Z1634,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3901⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1073 85),(R u37 Z1907 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z446 65),Z4155,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1229,Z2086,(R u121 Z2940 121)⟩,⟨(R u15 Z619 15),Z1514,Z2336,Z3517⟩,⟨Z900,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3945⟩⟩,⟨⟨⟨Z139,Z4070,Z139,Z139⟩,(R u85 Z1111 85),Z1957,Z2802⟩,⟨(R u76 Z489 76),Z1282,Z2161,(R u126 Z3192 126)⟩,⟨Z684,(R u126 Z1546 126),Z2370,Z3649⟩,⟨Z936,Z1755,(R Z2589 u122 122),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4007,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1018,(R Z1813 u100 100),Z2644⟩,⟨⟨(R u15 Z308 15),Z4095,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1169 85),Z2009,Z2875⟩,⟨(R u15 Z530 15),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2218,(R u126 Z3306 126)⟩,⟨(R u15 Z785 15),(R Z1600 u79 79),(R u63 (R u15 Z2402 15) 63),Z3817⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4030 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1046 21),(R u101 Z1889 101),Z2680⟩,⟨⟨Z404,Z4134,Z404,Z404⟩,Z1216,Z2051,(R u57 Z2923 57)⟩,⟨(R u76 Z600 76),(R u85 Z1482 85),(R Z2299 u173 173),Z3415⟩,⟨Z823,Z1642,Z2465,Z3905⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4054,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),(R u37 Z1913 37),Z2766⟩,⟨Z459,Z1235,(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨Z650,Z1527,Z2347,Z3524⟩,⟨(R Z906 u20 20),(R u101 (R u65 Z1698 65) 101),Z2548,Z3950⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4074,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u21 Z1130 21),(R u37 Z1961 37),Z2813⟩,⟨(R u76 Z496 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2168 u122 122),(R u126 Z3200 126)⟩,⟨Z700,(R u15 Z1556 15),(R u126 Z2374 126),Z3665⟩,⟨(R Z957 u20 20),(R Z1759 u100 100),Z2594,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4017 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1027,(R u36 Z1824 36),Z2648⟩,⟨⟨Z333,Z4116,Z333,Z333⟩,Z1182,Z2019,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u76 Z542 76),(R Z1390 u92 92),Z2222,Z3318⟩,⟨Z792,Z1608,(R (R Z2432 u79 79) u127 127),Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),(R u101 Z1894 101),(R (R Z2699 u100 100) u124 124)⟩,⟨⟨(R u1 Z415 1),Z4141,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1221,(R Z2059 u100 100),(R u57 Z2927 57)⟩,⟨(R u76 Z609 76),(R u85 Z1493 85),(R u101 Z2316 101),Z3489⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1653 u92 92),Z2476,Z3910⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4058,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),(R u101 Z1934 101),(R Z2778 u62 62)⟩,⟨Z476,(R u57 Z1248 57),Z2122,(R u121 Z3041 121)⟩,⟨(R (R Z665 u69 69) u79 79),(R u126 Z1536 126),(R u126 Z2358 126),Z3547⟩,⟨Z923,(R u36 Z1723 36),(R (R Z2565 u58 58) u178 178),Z3954⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4083,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1141 21),(R u37 Z1972 37),(R u63 Z2824 63)⟩,⟨(R u76 Z500 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u126 (R Z3207 u122 122) 126)⟩,⟨(R u15 Z725 15),(R u63 Z1560 63),Z2383,Z3703⟩,⟨Z969,Z1765,Z2613,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4021 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1036 u92 92),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u36 Z2653 36)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4120,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1197,Z2027,Z2898⟩,⟨Z554,Z1447,(R u76 Z2262 76),Z3325⟩,⟨(R u76 Z815 76),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2437,Z3896⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1065 85),(R u101 Z1901 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1225,(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨(R (R u76 Z615 76) u92 92),Z1503,Z2325,Z3500⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1657 u92 92),Z2485,Z3941⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4065,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R u126 Z2793 126)⟩,⟨(R Z480 u12 12),(R u121 Z1271 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R (R Z670 u69 69) u79 79),(R u126 Z1541 126),Z2366,Z3604⟩,⟨Z929,(R u36 Z1728 36),Z2580,(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z262,Z4087,Z262,Z262⟩,(R Z1154 u151 151),(R u101 Z1986 101),Z2839⟩,⟨Z504,(R (R Z1338 u92 92) u122 122),(R (R Z2196 u59 59) u171 171),(R u63 Z3231 63)⟩,⟨(R u15 Z736 15),(R u15 Z1565 15),(R u15 Z2389 15),Z3747⟩,⟨Z980,(R u36 Z1773 36),(R (R Z2619 u59 59) u179 179),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4004,(R u1 Z6 1),(R u1 Z6 1)⟩,Z985,Z1809,Z2641⟩,⟨⟨(R Z296 u69 69),Z4092,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1166 85),(R u101 Z1998 101),Z2859⟩,⟨(R u15 Z525 15),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2211,(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨(R u15 Z779 15),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z2398 15) 63),Z3810⟩⟩,⟨⟨⟨Z35,(R Z4027 u20 20),Z35,Z35⟩,(R Z1041 u92 92),(R u37 Z1878 37),(R u60 (R u36 Z2664 36) 60)⟩,⟨⟨Z401,Z4128,Z401,Z401⟩,Z1213,Z2045,Z2909⟩,⟨(R u76 Z595 76),(R u85 Z1475 85),(R u37 Z2284 37),Z3359⟩,⟨(R u76 Z820 76),Z1635,(R (R Z2459 u64 64) u176 176),Z3902⟩⟩,⟨⟨⟨Z87,Z4050,Z87,Z87⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨(R u65 Z447 65),Z1230,(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨(R u15 Z621 15),Z1517,Z2340,Z3519⟩,⟨Z901,(R u37 (R u1 Z1677 1) 37),Z2511,Z3946⟩⟩,⟨⟨⟨Z141,Z4071,Z141,Z141⟩,(R u85 Z1112 85),Z1958,Z2806⟩,⟨Z491,Z1288,(R Z2164 u122 122),(R u126 Z3193 126)⟩,⟨Z687,Z1547,(R u126 Z2371 126),Z3651⟩,⟨Z954,Z1756,(R Z2591 u122 122),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4008,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1019,(R Z1814 u100 100),Z2645⟩,⟨⟨(R u15 Z309 15),Z4096,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1170 85),Z2011,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u15 Z531 15),Z1384,Z2219,Z3310⟩,⟨(R u15 Z786 15),(R (R Z1603 u79 79) u127 127),Z2409,Z3820⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4034,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1049 21),(R u101 Z1890 101),Z2686⟩,⟨⟨Z405,Z4135,Z405,Z405⟩,Z1217,Z2052,(R u57 Z2924 57)⟩,⟨(R u76 Z602 76),(R u85 Z1487 85),(R u101 Z2304 101),Z3446⟩,⟨(R Z827 u79 79),Z1646,Z2471,Z3907⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),(R Z1931 u166 166),Z2769⟩,⟨Z465,(R u57 Z1239 57),(R u121 Z2106 121),(R (R u121 Z2945 121) u122 122)⟩,⟨Z651,Z1529,(R Z2353 u62 62),Z3525⟩,⟨Z920,(R u101 (R u65 Z1703 65) 101),Z2560,Z3951⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4075,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1131 21),(R u37 Z1969 37),(R u63 Z2814 63)⟩,⟨(R u76 Z497 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2169 u122 122),(R u126 Z3204 126)⟩,⟨Z719,(R u63 Z1557 63),(R u126 Z2375 126),Z3666⟩,⟨(R Z959 u20 20),(R Z1760 u100 100),Z2600,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4018 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1028,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u60 Z2649 60)⟩,⟨⟨Z336,Z4117,Z336,Z336⟩,Z1190,(R u36 Z2022 36),Z2888⟩,⟨(R u76 Z546 76),(R Z1391 u92 92),Z2250,Z3319⟩,⟨Z793,Z1609,(R (R Z2433 u79 79) u127 127),Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1061 85),(R u101 Z1895 101),Z2700⟩,⟨⟨(R u1 Z417 1),Z4142,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,(R Z2060 u100 100),(R u57 Z2928 57)⟩,⟨(R (R u76 Z612 76) u92 92),Z1496,(R u101 Z2317 101),Z3491⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1654 u92 92),Z2482,Z3911⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4059,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),(R u101 Z1935 101),(R u126 Z2790 126)⟩,⟨Z477,(R u57 Z1251 57),Z2124,Z3105⟩,⟨(R (R Z666 u69 69) u79 79),Z1538,Z2359,Z3551⟩,⟨Z924,(R u36 Z1724 36),(R (R Z2566 u58 58) u178 178),Z3955⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4084,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1142 21),(R u37 Z1974 37),(R u63 Z2826 63)⟩,⟨(R u76 Z501 76),Z1331,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u126 (R Z3209 u122 122) 126)⟩,⟨(R u15 Z727 15),(R u15 Z1561 15),(R u63 Z2385 63),Z3742⟩,⟨Z970,(R u36 Z1770 36),(R (R Z2615 u59 59) u179 179),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4023 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1037 u92 92),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u60 (R u36 Z2655 36) 60)⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,Z1198,(R u36 Z2028 36),Z2903⟩,⟨Z558,(R u21 Z1449 21),(R (R Z2270 u100 100) u124 124),Z3327⟩,⟨(R u76 Z816 76),(R (R Z1630 u64 64) u160 160),Z2439,Z3898⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z440 65),Z4149,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1226,(R u57 Z2074 57),(R u121 Z2937 121)⟩,⟨(R (R u76 Z616 76) u92 92),Z1506,Z2329,Z3501⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1658 u92 92),Z2486,Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4066,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),(R u101 Z1939 101),(R u126 Z2794 126)⟩,⟨(R Z481 u12 12),(R u121 Z1274 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 (R u121 Z3138 121) 126)⟩,⟨Z671,(R u126 Z1542 126),(R u126 Z2367 126),Z3613⟩,⟨Z930,Z1729,Z2583,(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z284,Z4088,Z284,Z284⟩,(R u85 Z1156 85),(R u101 Z1987 101),Z2842⟩,⟨Z505,(R Z1339 u122 122),Z2198,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R u15 Z747 15) u143 143),(R u63 Z1566 63),(R u63 Z2390 63),Z3749⟩,⟨Z981,(R u36 Z1774 36),Z2625,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4005,(R u1 Z7 1),(R u1 Z7 1)⟩,Z988,Z1810,Z2642⟩,⟨⟨(R Z298 u69 69),Z4093,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),(R u101 Z1999 101),Z2862⟩,⟨Z528,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2214,(R u126 Z3304 126)⟩,⟨(R u15 Z780 15),Z1580,(R u63 Z2399 63),Z3813⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4028 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),(R u37 Z1879 37),Z2674⟩,⟨⟨Z402,Z4129,Z402,Z402⟩,Z1214,Z2046,Z2910⟩,⟨(R u76 Z596 76),(R u85 Z1478 85),(R u37 Z2287 37),Z3384⟩,⟨(R u76 Z821 76),Z1636,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3903⟩⟩,⟨⟨⟨Z88,Z4051,Z88,Z88⟩,Z1076,(R u37 Z1910 37),Z2753⟩,⟨(R u65 Z449 65),Z1231,(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨(R u15 Z622 15),(R Z1524 u62 62),Z2342,Z3521⟩,⟨Z903,(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3947⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4072,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1128,(R u37 Z1959 37),(R u63 Z2811 63)⟩,⟨Z492,Z1296,(R Z2166 u122 122),(R u126 Z3198 126)⟩,⟨Z690,Z1553,(R u126 Z2372 126),Z3661⟩,⟨Z955,Z1757,(R Z2592 u122 122),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4009,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1022,(R Z1815 u100 100),Z2646⟩,⟨⟨(R Z323 u5 5),Z4114,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1171 85),(R u36 Z2016 36),(R (R Z2881 u64 64) u184 184)⟩,⟨Z532,(R Z1388 u92 92),Z2220,(R (R Z3315 u124 124) u127 127)⟩,⟨(R u15 Z787 15),(R (R Z1605 u79 79) u127 127),Z2413,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4035,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1053 21),(R u101 Z1891 101),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨Z406,Z4136,Z406,Z406⟩,Z1218,Z2057,(R u57 Z2925 57)⟩,⟨(R u76 Z604 76),(R u85 Z1488 85),(R u101 Z2310 101),Z3449⟩,⟨Z830,Z1648,Z2472,Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1081 21),(R u101 Z1932 101),(R Z2774 u62 62)⟩,⟨Z466,(R u57 Z1242 57),(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨Z654,(R u126 Z1530 126),(R Z2354 u62 62),Z3545⟩,⟨Z921,(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u58 58) u178 178),Z3952⟩⟩,⟨⟨⟨Z173,Z4081,Z173,Z173⟩,(R u21 Z1132 21),(R u37 Z1970 37),(R u63 Z2815 63)⟩,⟨(R u76 Z498 76),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2170,(R u126 (R Z3205 u122 122) 126)⟩,⟨Z720,Z1558,Z2377,Z3668⟩,⟨Z967,(R Z1761 u100 100),Z2601,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4019 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1031,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u36 Z2650 36)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4118,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1191,(R u36 Z2023 36),Z2889⟩,⟨(R u76 Z547 76),(R Z1392 u92 92),(R u76 Z2253 76),Z3321⟩,⟨Z797,Z1620,(R (R Z2434 u79 79) u127 127),Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),(R u101 Z1896 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z429 u137 137),Z4143,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1223,Z2064,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 Z613 76),Z1500,(R u101 Z2320 101),Z3495⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1655 u92 92),Z2483,Z3913⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4060,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R u101 Z1936 101),Z2791⟩,⟨Z478,(R u121 Z1265 121),Z2126,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R (R Z668 u69 69) u79 79),(R u126 Z1539 126),(R u126 Z2361 126),Z3601⟩,⟨Z925,(R u36 Z1726 36),(R (R Z2567 u58 58) u178 178),Z3956⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4085,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1143 21),(R Z1983 u167 167),Z2829⟩,⟨Z502,(R (R Z1336 u92 92) u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u126 (R Z3210 u122 122) 126)⟩,⟨(R u15 Z730 15),(R u63 Z1562 63),(R u15 Z2386 15),Z3743⟩,⟨Z971,(R u36 Z1771 36),(R (R Z2616 u59 59) u179 179),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4024 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u60 Z2658 60)⟩,⟨⟨Z363,Z4125,Z363,Z363⟩,Z1202,(R u36 Z2029 36),Z2906⟩,⟨(R Z564 u79 79),(R u21 Z1456 21),Z2276,Z3328⟩,⟨Z817,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2450,Z3899⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1068 85),Z1905,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z441 65),Z4150,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1227,(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨(R (R u76 Z617 76) u92 92),Z1511,Z2330,Z3505⟩,⟨(R u85 (R u65 Z875 65) 85),Z1659,Z2487,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4068,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),(R u101 Z1940 101),(R u126 Z2796 126)⟩,⟨(R u76 Z486 76),(R u121 Z1277 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z672,(R u126 Z1544 126),Z2368,Z3644⟩,⟨Z932,Z1730,Z2586,Z3983⟩⟩,⟨⟨⟨Z287,Z4089,Z287,Z287⟩,(R u85 Z1157 85),(R u101 Z1988 101),Z2851⟩,⟨Z510,(R (R Z1340 u92 92) u122 122),Z2201,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R u15 Z748 15) u143 143),(R u63 (R u15 Z1569 15) 63),(R u15 Z2391 15),Z3756⟩,⟨Z982,(R u36 Z1775 36),Z2626,Z4001⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
