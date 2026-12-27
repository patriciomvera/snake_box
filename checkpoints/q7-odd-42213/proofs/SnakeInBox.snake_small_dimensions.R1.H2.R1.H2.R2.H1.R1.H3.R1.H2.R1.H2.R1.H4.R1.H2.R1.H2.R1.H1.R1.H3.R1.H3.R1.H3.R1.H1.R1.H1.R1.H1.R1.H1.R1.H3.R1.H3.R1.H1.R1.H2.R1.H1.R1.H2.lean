import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2711032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548666662936) (lf 57349) (lf 57349)) (lf 1324087979878400006) (lf 1794253) (lf 2056371)) (node (node (lf 112710479126669) (lf 125356405981236) (lf 112710479126669) (lf 112710479126669)) (lf 16040452263) (lf 1744981) (lf 3449251)) (node (node (lf 47832446984199) (lf 2031846) (lf 47832446984199) (lf 47832446984199)) (lf 4228358203) (lf 14832853149) (lf 3391803)) (node (lf 12819062935) (lf 35738356260897) (lf 8781695141208057757862) (lf 3342701))) (node (node (node (lf 4630585349) (lf 10470015004) (lf 4630585349) (lf 4630585349)) (lf 792726454291169416) (lf 14832738501) (lf 140754200363224)) (node (node (lf 13892968591) (lf 12214845494) (lf 13892968591) (lf 13892968591)) (lf 106114751766673) (lf 1761367) (lf 3211543)) (node (lf 118209782145159) (lf 35738221977645) (lf 14967070935) (lf 3408201)) (node (lf 10805813401) (lf 1597507) (lf 1007723) (lf 3187075))) (node (node (node (lf 2617434119) (lf 15302156388) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 100949364644900102929432590) (lf 1711436585126035516)) (node (node (lf 82814444134824463330082835) (lf 15302418532) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1482805) (lf 14564384921) (lf 3244321)) (node (lf 118757994471560) (lf 106115557138589) (lf 17248755921) (lf 3391829)) (node (lf 12953329817) (lf 55531042021381) (lf 139104127393965) (lf 83572547584016))) (node (node (node (lf 1677860873) (lf 1597608) (lf 1677860873) (lf 1677860873)) (lf 1433647) (lf 663569) (lf 14093884496544365527102)) (node (node (lf 29138736029701) (lf 16644735060) (lf 29138736029701) (lf 29138736029701)) (lf 1396149973036711974) (lf 14698569883) (lf 3309867)) (node (lf 51131384569877) (lf 69823350956087) (lf 55531981545509) (lf 3293533)) (node (lf 10773348923200854310916) (lf 963883583311200390) (lf 1657385143260282928) (lf 9664708624)))) (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 1794243) (lf 1126035161941164210)) (node (node (lf 918828891648401540) (lf 138550545711156) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715618958) (lf 1531274456545771540) (lf 3383707)) (node (node (lf 118207768879251) (lf 2031851) (lf 118207768879251) (lf 118207768879251)) (lf 12819341499) (lf 16980353237) (lf 3350935)) (node (lf 855771900466610318) (lf 11806208975238779502624) (lf 1908841) (lf 3441009))) (node (node (node (lf 9463472261) (lf 12080930868) (lf 9463472261) (lf 9463472261)) (lf 1044931881915957384) (lf 14832738445) (lf 8389615675)) (node (node (lf 82209907429036952849072140) (lf 117660629778496) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1466419) (lf 1540278906820018198) (lf 3473689)) (node (lf 18143619751945) (lf 68723839311917) (lf 1827023) (lf 3539273)) (node (lf 10805780625) (lf 811075) (lf 2056427) (lf 3416479))) (node (node (node (lf 11208302727) (lf 1335403) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 14027448463) (lf 141304224653501)) (node (node (lf 12013756563) (lf 1597547) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125476) (lf 136903762026649) (lf 3178789)) (node (lf 1270064576834273307) (lf 139101174472861) (lf 1153043565163249824) (lf 3539285)) (node (lf 319523) (lf 125907840311429) (lf 8523735119) (lf 98965710602256))) (node (node (node (lf 84122371432581) (lf 1884328) (lf 84122371432581) (lf 84122371432581)) (lf 4228243495) (lf 1728595) (lf 17249018049)) (node (node (lf 46732801187861) (lf 15436791894) (lf 46732801187861) (lf 46732801187861)) (lf 11437260579116744491030) (lf 51133398294557) (lf 3375413)) (node (lf 85837127663781805736230924) (lf 11732417495893935570990) (lf 13134550210374361710628) (lf 3318163)) (node (lf 99517145063557) (lf 7047012361) (lf 1007699) (lf 11275534360)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 6241755205) (lf 16577781975)) (node (node (lf 1216014783430647814) (lf 13087719478) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4362477613) (lf 119311307530437) (lf 3293455)) (node (node (lf 100615582834823) (lf 16913465468) (lf 100615582834823) (lf 100615582834823)) (lf 12550824091) (lf 16980353181) (lf 3473729)) (node (lf 999903581619536014) (lf 141300197728433) (lf 136904835915945) (lf 3539313))) (node (node (node (lf 13221601413) (lf 1597475) (lf 13221601413) (lf 13221601413)) (lf 876591) (lf 5436465223) (lf 16980598971)) (node (node (lf 6493974569610265067656) (lf 16644571200) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959873587) (lf 8191327264458147414166) (lf 3244315)) (node (lf 1261025489527685128) (lf 95509714830349899919622172) (lf 14967054545) (lf 3260747)) (node (lf 1319057) (lf 1859779) (lf 7315693613) (lf 3539325))) (node (node (node (lf 13355901063) (lf 16912449571) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 16040845519) (lf 1139548160517701820)) (node (node (lf 29138736029715) (lf 16913031292) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136010772) (lf 6376104027) (lf 3211559)) (node (lf 14698127515) (lf 139100905906333) (lf 1859683) (lf 3473751)) (node (lf 1368227) (lf 1630279) (lf 131407344681134) (lf 13087408144))) (node (node (node (lf 756683911430455428) (lf 16912810108) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449468943) (lf 6107619411) (lf 3195139)) (node (node (lf 83418980840616371454885892) (lf 14362329174) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 105015642742935) (lf 68725718556701) (lf 3506485)) (node (lf 990879889489084556) (lf 106115691372719) (lf 130307497435301) (lf 3309923)) (node (lf 125906229502117) (lf 12101532530699875680264) (lf 679987) (lf 10201096216)))) (node (node (node (node (lf 873787397950718084) (lf 15436316700) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824393) (lf 100344827939109294114897932) (lf 1153058410315186392)) (node (node (lf 13892722831) (lf 15436529718) (lf 13892722831) (lf 13892722831)) (lf 97318524493969) (lf 120960776315090) (lf 3522835)) (node (lf 118209782145171) (lf 35738222026805) (lf 69825364451415) (lf 3227973)) (node (lf 35736342732817) (lf 1153027620231151776) (lf 136355080077480) (lf 3506547))) (node (node (node (lf 1543577607) (lf 14228414548) (lf 1543577607) (lf 1543577607)) (lf 1433763) (lf 7449731143) (lf 1711436586065690716)) (node (node (lf 7674638256168252850312) (lf 14228676692) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 9076798001593970114710) (lf 3490077)) (node (lf 972865490711134344) (lf 103916399665309) (lf 17248788697) (lf 3490125)) (node (lf 106113677893777) (lf 6778691653) (lf 110016824868412175078228012) (lf 3441023))) (node (node (node (lf 1140924423) (lf 12080971828) (lf 1140924423) (lf 1140924423)) (lf 15906218149) (lf 1712209) (lf 1720444884832075870)) (node (node (lf 46732801122323) (lf 125358553464916) (lf 46732801122323) (lf 46732801122323)) (lf 103366241173668) (lf 104576584825608357357961242) (lf 3162411)) (node (lf 1286173) (lf 1564735) (lf 1876069) (lf 3440987)) (node (lf 29140078338053) (lf 12027664488512300269574) (lf 7449747505) (lf 15436218384))) (node (node (node (lf 42333143965709) (lf 12080144436) (lf 42333143965709) (lf 42333143965709)) (lf 11879702671) (lf 14295916691) (lf 3293443)) (node (node (lf 30238247673863) (lf 138553766936676) (lf 30238247673863) (lf 30238247673863)) (lf 1107986125593821334) (lf 105181121517887267174711324) (lf 3424567)) (node (lf 10805797015) (lf 12819292335) (lf 1062975421309026468) (lf 3424613)) (node (lf 8412526040113556504708) (lf 647245) (lf 2023635) (lf 125354526933016))))) (node (node (node (node (node (lf 155655) (lf 10201579544) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 1695939) (lf 1859795)) (node (node (lf 95118293049477) (lf 15436513332) (lf 95118293049477) (lf 95118293049477)) (lf 12819226767) (lf 51132995624981) (lf 3482023)) (node (node (lf 10256632912558071889926) (lf 16913318012) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 4094124083) (lf 121510733455517) (lf 3277117)) (node (lf 14966546583) (lf 35738221944865) (lf 9076843046387410583718) (lf 3285391))) (node (node (node (lf 2483134469) (lf 1376291) (lf 2483134469) (lf 2483134469)) (lf 1044931881915957412) (lf 15906480325) (lf 2056315)) (node (node (lf 927837190414786694) (lf 12885450816) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751733905) (lf 52232641372183) (lf 3375385)) (node (lf 1253401) (lf 35738221977629) (lf 1827035) (lf 3424585)) (node (lf 10805813393) (lf 565315) (lf 1941739) (lf 3219847))) (node (node (node (lf 4765048839) (lf 1884195) (lf 4765048839) (lf 4765048839)) (lf 3288702989) (lf 14027448519) (lf 141304224768237)) (node (node (lf 10403111059) (lf 1884227) (lf 10403111059) (lf 10403111059)) (lf 33538661834789) (lf 136903762043033) (lf 3277089)) (node (lf 1269787) (lf 139101174472885) (lf 17248755873) (lf 3424597)) (node (lf 12953329809) (lf 97926681115943859833552900) (lf 1067481769849749676) (lf 85771570872336))) (node (node (node (lf 9739988966106397196292) (lf 14228455508) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3288719399) (lf 14027448465) (lf 17249050873)) (node (node (lf 46730922074117) (lf 138552693194836) (lf 46730922074117) (lf 46730922074117)) (lf 1396149973036711958) (lf 9224371956933029675162) (lf 3326251)) (node (lf 51131384569869) (lf 69823350956079) (lf 57731139018789) (lf 3342685)) (node (lf 99517413531813) (lf 1035941177349128326) (lf 1657385142991847472) (lf 85772107743256)))) (node (node (node (node (lf 1335429) (lf 100066027552796) (lf 1335429) (lf 1335429)) (lf 127004935774343) (lf 1053962173398220994) (lf 16712130791)) (node (node (lf 918828892453732493) (lf 12080627764) (lf 918828892453732493) (lf 918828892453732493)) (lf 1450033) (lf 1531270608053633044) (lf 3178761)) (node (node (lf 10268893319) (lf 16912449643) (lf 10268893319) (lf 10268893319)) (lf 12685107355) (lf 14832803997) (lf 3375425)) (node (lf 999887088542466190) (lf 1441187619047604256) (lf 860261) (lf 3457393))) (node (node (node (lf 11074084997) (lf 12214255651) (lf 11074084997) (lf 11074084997)) (lf 1044931881915941000) (lf 15906480269) (lf 8523833435)) (node (node (lf 82209907429036952849072136) (lf 125357211287616) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3691421747) (lf 1540282755446259734) (lf 3490073)) (node (lf 10330320810210796666888) (lf 68723839311901) (lf 14967070935) (lf 3162443)) (node (lf 12953329817) (lf 1614019) (lf 1941613) (lf 3441021))) (node (node (node (lf 13355786375) (lf 1925283) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 14966972615) (lf 1153060609606910172)) (node (node (lf 14161240211) (lf 2031683) (lf 14161240211) (lf 14161240211)) (lf 1387141674136125460) (lf 16711884953) (lf 3227941)) (node (lf 1270064576834265106) (lf 103915996946589) (lf 1153043565163184288) (lf 3359063)) (node (lf 417827) (lf 125908377182341) (lf 8523735087) (lf 100065222246416))) (node (node (node (lf 92918464454789) (lf 1376363) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 5839167571) (lf 141304157634752)) (node (node (lf 46732801122309) (lf 14362173526) (lf 46732801122309) (lf 46732801122309)) (lf 105015642841255) (lf 68725718605853) (lf 3391797)) (node (lf 121506840682651) (lf 11732696719620923932718) (lf 13134568224772871192612) (lf 3514795)) (node (lf 125906229469349) (lf 5436383241) (lf 1007667) (lf 98966247473176)))) (node (node (node (node (lf 1597575) (lf 116558702215196) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 7315497029) (lf 16577781943)) (node (node (lf 9731956871) (lf 116560447045686) (lf 9731956871) (lf 9731956871)) (lf 4362477585) (lf 121510330785989) (lf 3457297)) (node (node (lf 118207768879239) (lf 2031742) (lf 118207768879239) (lf 118207768879239)) (lf 16845856923) (lf 121510330736797) (lf 3506497)) (node (lf 1318945) (lf 141300197728417) (lf 136904835899561) (lf 3359091))) (node (node (node (lf 13221798021) (lf 1335363) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 6376005711) (lf 16846119099)) (node (node (lf 7674566190327676371080) (lf 138551351017536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691405331) (lf 9076798002144061571222) (lf 3293467)) (node (lf 1261025489527668744) (lf 106115557187765) (lf 17248805081) (lf 3293515)) (node (lf 1581217) (lf 1613893) (lf 8389501005) (lf 3359103))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 14966972559) (lf 1153060608667254972)) (node (node (lf 46730922074131) (lf 1032259) (lf 46730922074131) (lf 46730922074131)) (lf 103366241173668) (lf 6241869907) (lf 3227943)) (node (lf 12550627475) (lf 7084401006900703232156) (lf 13060772240729089523746) (lf 3490135)) (node (lf 1466531) (lf 5839118407) (lf 7449976881) (lf 116557896908816))) (node (node (node (lf 756688309946753158) (lf 1376382) (lf 756688309946753158) (lf 756688309946753158)) (lf 91277957943850287122137102) (lf 5839151123) (lf 3227907)) (node (node (lf 1237015) (lf 15436906596) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 68725718491165) (lf 3522869)) (node (lf 990895282853224602) (lf 12953575607) (lf 1062977070778040516) (lf 3342691)) (node (lf 125906229436549) (lf 1477237857080344584) (lf 1666398938913718322) (lf 13087473688)))) (node (node (node (node (lf 1089541) (lf 10469859356) (lf 1089541) (lf 1089541)) (lf 128104447402121) (lf 14027432133) (lf 140754200477928)) (node (node (lf 113811198713999) (lf 12214689846) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783057) (lf 118761551708356) (lf 3178773)) (node (lf 12282159239) (lf 35738222026781) (lf 69825364418639) (lf 3342661)) (node (lf 35736342700049) (lf 9445602264933595480224) (lf 893035) (lf 3539315))) (node (node (node (lf 2617319431) (lf 14362001443) (lf 2617319431) (lf 2617319431)) (lf 1532079) (lf 5302181903) (lf 1711436586065690684)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 14564384981) (lf 3522845)) (node (lf 118757994471574) (lf 139100906021045) (lf 14832836769) (lf 3359055)) (node (lf 10805813393) (lf 5704818693) (lf 139104127590605) (lf 3473791))) (node (node (node (lf 1677795335) (lf 12215189558) (lf 1677795335) (lf 1677795335)) (lf 12684992653) (lf 663631) (lf 1720444884832075838)) (node (node (lf 15944596496389) (lf 15436775508) (lf 15944596496389) (lf 15944596496389)) (lf 12617949348) (lf 16846135515) (lf 3195179)) (node (lf 33537051025429) (lf 35738356244535) (lf 59930430972003) (lf 3490139)) (node (lf 55528894341157) (lf 127008023109831) (lf 7315726385) (lf 9664552976))) (node (node (node (lf 9887797121270329483268) (lf 13087703092) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040468655) (lf 14698602707) (lf 3326211)) (node (node (lf 47830433718279) (lf 15301853284) (lf 47830433718279) (lf 47830433718279)) (lf 1107989974220062870) (lf 12839492372788570325020) (lf 3473719)) (node (lf 12819112087) (lf 864796144299327662) (lf 1062977070777794724) (lf 3457381)) (node (lf 1368103) (lf 12175328519692063703106) (lf 2023603) (lf 15436283928))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10940022812) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 1794255) (lf 1859763)) (node (node (lf 112710479093893) (lf 12080472116) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 51132995510293) (lf 3514795)) (node (node (lf 10268893331) (lf 1884286) (lf 10268893331) (lf 10268893331)) (lf 4228341787) (lf 139103053766813) (lf 3211583)) (node (lf 12819062927) (lf 1441187619047702576) (lf 9076870068535266164902) (lf 3375473))) (node (node (node (lf 2483200005) (lf 1376419) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 13758931085) (lf 8523849851)) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (lf 864788446912544936) (lf 1540282755446358086) (lf 3408153)) (node (lf 18143619768341) (lf 68723839311925) (lf 14967038159) (lf 3457353)) (node (lf 12953329821) (lf 581699) (lf 1958123) (lf 3375485))) (node (node (node (lf 9597689991) (lf 1884323) (lf 9597689991) (lf 9597689991)) (lf 4094009381) (lf 14966989007) (lf 141304224768189)) (node (node (lf 12013723795) (lf 1884355) (lf 12013723795) (lf 12013723795)) (lf 33538661834773) (lf 16711885013) (lf 3293473)) (node (lf 1270046982634954770) (lf 106115557073053) (lf 1153043565163249872) (lf 3473749)) (node (lf 1335331) (lf 125908377247941) (lf 1135037413930401964) (lf 10939924496))) (node (node (node (lf 92918464454791) (lf 14362673238) (lf 92918464454791) (lf 92918464454791)) (lf 4228259887) (lf 14027432081) (lf 141304224751809)) (node (node (lf 46732801155093) (lf 14228111444) (lf 46732801155093) (lf 46732801155093)) (lf 1396146124410372118) (lf 1810525) (lf 3522863)) (node (lf 85837127663781805736280084) (lf 69823216705591) (lf 13134568226422340206660) (lf 3211615)) (node (lf 95119098552453) (lf 4765294601) (lf 1657384043480219696) (lf 10200834072)))) (node (node (node (node (lf 1597573) (lf 105563585773596) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 1679437) (lf 16712130775)) (node (node (lf 918828892453707908) (lf 105565330604086) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622097) (lf 12544200348022960848916) (lf 3244301)) (node (node (lf 12282175639) (lf 1032299) (lf 12282175639) (lf 12282175639)) (lf 16845873339) (lf 16980353229) (lf 3408193)) (node (lf 999903581619568790) (lf 1441187618913386528) (lf 136904835916005) (lf 3482023))) (node (node (node (lf 13221568645) (lf 12215148598) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 8707854109071898083468) (lf 8523833403)) (node (node (lf 114908697059469) (lf 15436611648) (lf 114908697059469) (lf 114908697059469)) (lf 3959857203) (lf 119311441649815) (lf 3522841)) (node (lf 1261025489527685140) (lf 68723570810925) (lf 14967038159) (lf 3195211)) (node (lf 1319065) (lf 1630403) (lf 8389501029) (lf 3473789))) (node (node (node (lf 13355835527) (lf 2031651) (lf 13355835527) (lf 13355835527)) (lf 7315234829) (lf 16040714439) (lf 1153060609606910140)) (node (node (lf 945853788618670227) (lf 2031811) (lf 945853788618670227) (lf 945853788618670227)) (lf 1387137825643986964) (lf 1117012018962530456) (lf 3309861)) (node (lf 10537361555) (lf 139100905971885) (lf 1153043564894748832) (lf 3408215)) (node (lf 811043) (lf 954875284410613892) (lf 7449731119) (lf 105562780467216))) (node (node (node (lf 92919001325701) (lf 1925288) (lf 92919001325701) (lf 92919001325701)) (lf 4228243471) (lf 6107603027) (lf 3162371)) (node (node (lf 83417800140907063963435012) (lf 16644751446) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 105015642841239) (lf 68725718556749) (lf 3424565)) (node (lf 103914386186381) (lf 106115691405495) (lf 13134568226422339960868) (lf 3195235)) (node (lf 125905424130181) (lf 1477237857751449668) (lf 811091) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 7315628109) (lf 16577650871)) (node (node (lf 113809185431687) (lf 117659958689846) (lf 113809185431687) (lf 113809185431687)) (lf 11215908654132681342992) (lf 121510599237829) (lf 3522833)) (node (node (lf 12282159251) (lf 16912466044) (lf 12282159251) (lf 12282159251)) (lf 9224227824150620029082) (lf 139103053717661) (lf 3522881)) (node (lf 18143888220177) (lf 869299194305052832) (lf 136355080093924) (lf 3391859))) (node (node (node (lf 882795696314450053) (lf 1597603) (lf 882795696314450053) (lf 882795696314450053)) (lf 1433773) (lf 7449747535) (lf 1135045110511911098)) (node (node (lf 7674638247921714299016) (lf 12885934144) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282405043) (lf 9076770979996205891734) (lf 3326235)) (node (lf 119307280507017) (lf 106115557187741) (lf 14967054497) (lf 3342667)) (node (lf 106113677893785) (lf 5704884293) (lf 8389500973) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 1032227) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992677) (lf 16040714383) (lf 69827243663455)) (node (node (lf 29139004465171) (lf 1597566) (lf 29139004465171) (lf 29139004465171)) (lf 12617949362) (lf 6376087635) (lf 3309863)) (node (lf 14698111123) (lf 9298023808194401697964) (lf 15504023779) (lf 3539287)) (node (lf 1859747) (lf 5839052807) (lf 7449944145) (lf 117657408552976))) (node (node (node (lf 756688309946753156) (lf 100067638165556) (lf 756688309946753156) (lf 756688309946753156)) (lf 11879702695) (lf 14430150867) (lf 3252619)) (node (node (lf 30238247673875) (lf 15301697636) (lf 30238247673875) (lf 30238247673875)) (lf 1107989974220161190) (lf 12839352759550854397980) (lf 3359031)) (node (lf 8117414157133615939724) (lf 12953575599) (lf 1062977070778040484) (lf 3375461)) (node (lf 6641602578041397330052) (lf 1477237857751449608) (lf 2056439) (lf 116558433779736)))) (node (node (node (node (lf 1409359877) (lf 16644276252) (lf 1409359877) (lf 1409359877)) (lf 128104984289445) (lf 14832771277) (lf 140754200477912)) (node (node (lf 11745222791) (lf 16644489270) (lf 11745222791) (lf 11745222791)) (lf 106114751766697) (lf 120960574963908) (lf 3227925)) (node (lf 14429642887) (lf 68723839311931) (lf 1576312102422495310) (lf 3342663)) (node (lf 1297054836503805968) (lf 1153027620231053472) (lf 909419) (lf 3252619))) (node (node (node (lf 4764803079) (lf 14362632278) (lf 4764803079) (lf 4764803079)) (lf 1053944579064430754) (lf 7449862223) (lf 1711436586065559612)) (node (node (lf 1204243) (lf 14362894422) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 136903762043093) (lf 3178785)) (node (lf 118757524684936) (lf 139100906021021) (lf 17248788689) (lf 3457359)) (node (lf 12953329821) (lf 6778560517) (lf 139104127590573) (lf 3506559))) (node (node (node (lf 13745036271621) (lf 12886278208) (lf 13745036271621) (lf 13745036271621)) (lf 15906349229) (lf 663629) (lf 1720444884831944766)) (node (node (lf 29139004497941) (lf 14227955796) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 14832853147) (lf 3244331)) (node (lf 51129505521685) (lf 69823350956091) (lf 57731139264549) (lf 3178845)) (node (lf 55528894275589) (lf 127007486173319) (lf 1657385143260479568) (lf 15771762704))) (node (node (node (lf 86321394720901) (lf 116560312827956) (lf 86321394720901) (lf 86321394720901)) (lf 12819226791) (lf 14430134419) (lf 3350935)) (node (node (lf 47832447000599) (lf 1884267) (lf 47832447000599) (lf 47832447000599)) (lf 9076653868811560468630) (lf 14832853205) (lf 3506487)) (node (lf 14966595735) (lf 1581121) (lf 9076870068535266394310) (lf 3506533)) (node (lf 30239724199943) (lf 1695949) (lf 2056419) (lf 10201423896))))) (node (node (node (node (node (lf 1106053) (lf 11275567132) (lf 1106053) (lf 1106053)) (lf 100616656707719) (lf 1925327) (lf 1728691)) (node (node (lf 112711552966797) (lf 16644472884) (lf 112711552966797) (lf 112711552966797)) (lf 16040452239) (lf 1531274456545771588) (lf 3547567)) (node (node (lf 100615582834835) (lf 2031723) (lf 100615582834835) (lf 100615582834835)) (lf 94905178124558541550665754) (lf 14832804045) (lf 3277119)) (node (lf 14966841499) (lf 1441187619047702560) (lf 9076870067985174806694) (lf 3408241))) (node (node (node (lf 4630814725) (lf 12080021539) (lf 4630814725) (lf 4630814725)) (lf 1044928033423917192) (lf 15906611405) (lf 8389615707)) (node (node (lf 26940249612297) (lf 116561118134336) (lf 26940249612297) (lf 26940249612297)) (lf 864788446912544912) (lf 1540282755446358038) (lf 3424537)) (node (lf 18143619768329) (lf 35738221912093) (lf 1827031) (lf 3490121)) (node (lf 1319069) (lf 680003) (lf 1925347) (lf 3391869))) (node (node (node (lf 10134560903) (lf 1925155) (lf 10134560903) (lf 10134560903)) (lf 3020201997) (lf 16040730831) (lf 139105067180221)) (node (node (lf 14161207443) (lf 1925187) (lf 14161207443) (lf 14161207443)) (lf 33538661720085) (lf 14564368537) (lf 3326241)) (node (lf 1270064574820999186) (lf 139101174472877) (lf 999920078052524192) (lf 3490133)) (node (lf 303139) (lf 117111747289221) (lf 1957999) (lf 11275468816))) (node (node (node (lf 92919001325703) (lf 15302197348) (lf 92919001325703) (lf 92919001325703)) (lf 7449485359) (lf 114912791199888) (lf 17249050817)) (node (node (lf 46731190509573) (lf 125358687682646) (lf 46731190509573) (lf 46731190509573)) (lf 1396149973036613654) (lf 68725718605909) (lf 3211569)) (node (lf 85837127663780156267462668) (lf 69823216672815) (lf 13134568226422340206628) (lf 3277151)) (node (lf 125905692598437) (lf 5436399625) (lf 1007715) (lf 10939990040)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 6241787981) (lf 16712130743)) (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (lf 4362477615) (lf 1531274456545656852) (lf 3211535)) (node (node (lf 14429659287) (lf 1925246) (lf 14429659287) (lf 14429659287)) (lf 12819325083) (lf 14832738461) (lf 3440961)) (node (lf 999903581619568782) (lf 141300197744817) (lf 128108608659625) (lf 3506545))) (node (node (node (lf 11074117765) (lf 12886237248) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 1695823) (lf 16980599003)) (node (node (lf 114910844559503) (lf 12885778496) (lf 114910844559503) (lf 114910844559503)) (lf 3557187603) (lf 9076798002144061571270) (lf 3195163)) (node (lf 1261021641035644936) (lf 68723570810909) (lf 14967087321) (lf 3244363)) (node (lf 12953329809) (lf 1728707) (lf 7315693645) (lf 3506557))) (node (node (node (lf 11208417415) (lf 2031779) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 13893165199) (lf 1153060609606779068)) (node (node (lf 15944596496403) (lf 16912449603) (lf 15944596496403) (lf 15944596496403)) (lf 11363464594523139899412) (lf 1794139) (lf 3326245)) (node (lf 12550643867) (lf 139100905971869) (lf 1153042465383121056) (lf 3424599)) (node (lf 1351843) (lf 1026932878448541828) (lf 131407143362735) (lf 9664225296))) (node (node (node (lf 92919001391241) (lf 2031784) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 5704933395) (lf 3187075)) (node (node (lf 83418980732527781374738436) (lf 138552827412566) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 100617327796375) (lf 51132995575837) (lf 3473717)) (node (lf 846764701413228684) (lf 12953575611) (lf 128108474179749) (lf 3228003)) (node (lf 99517413499013) (lf 1477224662940811272) (lf 811059) (lf 105563317338136)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 7315496973) (lf 141303956185305)) (node (node (lf 11745239183) (lf 125356540198966) (lf 11745239183) (lf 11745239183)) (lf 106114751783081) (lf 990910679573217476) (lf 3490067)) (node (lf 14429642899) (lf 1548349) (lf 1826911) (lf 3547567)) (node (lf 35736342732825) (lf 1153027620231151792) (lf 128108541542568) (lf 3473779))) (node (node (node (lf 1105927) (lf 14227767331) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 6375989319) (lf 2072701)) (node (node (lf 7674638256168252850316) (lf 14227767363) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 9076798002144061472918) (lf 3440925)) (node (lf 87971199107208) (lf 139101174472891) (lf 17248805073) (lf 3457357)) (node (lf 10805813401) (lf 6778626117) (lf 68726792429645) (lf 3408255))) (node (node (node (lf 1122313) (lf 1335422) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 8781650092566125265038) (lf 69826438225983)) (node (node (lf 46731190509587) (lf 117661971955796) (lf 46731190509587) (lf 46731190509587)) (lf 12148162724) (lf 6376087579) (lf 3326247)) (node (lf 981886983818403986) (lf 9298023808194401632412) (lf 8634112179769926238370) (lf 3359067)) (node (lf 1351717) (lf 47834057990151) (lf 7449944113) (lf 125353990062096))) (node (node (node (lf 1155085) (lf 105565196386356) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 14698586323) (lf 3260675)) (node (node (lf 47830433718291) (lf 16644866148) (lf 47830433718291) (lf 47830433718291)) (lf 1107989974220161174) (lf 12839492372788972978204) (lf 3408183)) (node (lf 990895282853224588) (lf 12819325111) (lf 1044961022799544484) (lf 3391845)) (node (lf 8412490009117514285188) (lf 1477237857751433224) (lf 2023651) (lf 117657945423896)))) (node (node (node (node (lf 2483101701) (lf 138548935098396) (lf 2483101701) (lf 2483101701)) (lf 128104447385737) (lf 15906513101) (lf 136905708339416)) (node (node (lf 13892706439) (lf 138550679928886) (lf 13892706439) (lf 13892706439)) (lf 97318390276241) (lf 120960776315076) (lf 3277077)) (node (lf 14429905047) (lf 68723570860085) (lf 1576329145188302926) (lf 3375433)) (node (lf 1297071879269613584) (lf 1153027620096835744) (lf 876643) (lf 3449251))) (node (node (node (lf 1543626759) (lf 15301640227) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 7449731087) (lf 14020088513050138345532)) (node (node (lf 1543675923) (lf 15301640259) (lf 1543675923) (lf 1543675923)) (lf 6863008549520194945170) (lf 16711885015) (lf 3211553)) (node (lf 972865490711134344) (lf 106115557138605) (lf 17248788641) (lf 3375445)) (node (lf 10805780625) (lf 55531042086981) (lf 130307497500845) (lf 3539327))) (node (node (node (lf 1677795333) (lf 1376323) (lf 1677795333) (lf 1677795333)) (lf 15906218125) (lf 5436448785) (lf 1720444884026638398)) (node (node (lf 46731190542357) (lf 15772319828) (lf 46731190542357) (lf 46731190542357)) (lf 34638307680279) (lf 14967070875) (lf 3260715)) (node (lf 51131384602653) (lf 35738356211759) (lf 59930162520101) (lf 3277149)) (node (lf 10773132750418740527108) (lf 127008023044231) (lf 1657385143260479536) (lf 16644177936))) (node (node (node (lf 95118293082253) (lf 117659824472116) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 8043744303020015894674) (lf 3416479)) (node (node (lf 47832446984211) (lf 1925350) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 16980353243) (lf 3522871)) (node (lf 10403111055) (lf 35738356260913) (lf 9076870068535266394278) (lf 3539301)) (node (lf 1324083581831888902) (lf 1679555) (lf 2056403) (lf 16644243480))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc8c32885151039 0x17ec17d4917862e 0xd2c16d42f385e6 0xad417b41ef83de) (w 0x24660f482da85f7 0x129a48dc6250cb9 0x95c0b7491d88d6 0x17a4243491f84aa)) (q (w 0x1eac3a289218c72 0x1de43bd86810d06 0x16b41dc858b0ada 0x248e2f4865c8d07) (w 0x14a40c8805108ad 0x1dda492c27704f6 0x249e3c387778f52 0xb2a494c4250111))) (q (q (w 0x24b6155892b81ca 0x1d2a497c34105a9 0x24ce38f89318f6a 0x1a8c49ac7b50de9) (w 0x24de155812d05c6 0x1ea43d3493981ca 0x19bc36481e09277 0xe5249ec0050cda)) (q (w 0x18142bf42198432 0x3f4096493f8bf6 0x250e49886a29283 0x1840988945894e) (w 0x19742f582e2928f 0x1a0434287b90dfa 0x102a4a4c74f0ea6 0x129a4a5c5290a46)))) (q (q (q (w 0x17fc24c494d8be2 0xaac171494f8c96 0x254e235848892a3 0x624aac7b50f65) (w 0x12da4abc1050216 0x1e1a258c4b10bf2 0x37416544b79276 0x256e2f8832312b3)) (q (w 0x257633186691165 0x8f24afc1ad027d 0x89a4b0c36f06ea 0x1ed439f496383d6) (w 0x6cc458474b8e96 0x1bb43cf86b692cb 0x1a243c985f292cf 0x25a63d4870c8f27))) (q (q (w 0x122a4b5c7a30e59 0x1e7c376496d8e96 0x25c63c285e292df 0x1d024b9c9350dd1) (w 0x25a437549758f52 0x25e6312865892ef 0x1adc4bdc79f0e85 0xb3235bc169091a)) (q (w 0x25f63a386850de2 0x19624bfc5270965 0x260e25289818bd2 0x19724c2c6250cb5) (w 0x2626312898786c2 0x1aba4c5c7b50e15 0x1c2c1c546af8f46 0x40a4c6c7b30d12))))) (q (q (q (q (w 0x24d438541038d42 0x263e0f1823c8d43 0x8f24c8c5fb05a9 0x6840c54993853a) (w 0x265e15582cc932b 0x1ae24ccc7b50f09 0x1da439946b98d0a 0x266e11983fb0dc2)) (q (w 0xbe24cec60d0c39 0x183c30e499f840e 0x268e15c82d49343 0x10fe21d843f1305) (w 0x193a4c1c1e305b5 0x19f437149a58686 0x11d424c46e38466 0x26a61a7864e934f))) (q (q (w 0x12624d5c6310479 0xad416a49ad8a2a 0x26c6127823c935f 0x624d9c7a90dd5) (w 0x1bc2466c84f119a 0x26de3a389b58ed6 0x26e6155897d0915 0x26ee3bd878d0e89)) (q (w 0x624dec5690916 0x53406649bf829a 0x16124e1c2bd1383 0xb524e2c2090c26) (w 0x80c17949c7869e 0x262e4c587b29393 0x1d1a4c6c98d0cbd 0x26dc24549cb8ed6)))) (q (q (q (w 0x273e1b982f6939b 0x27460e781d1044d 0x4e24e9c5ab0ca5 0x94c11e49d5836e) (w 0x17e430382f893af 0x276e2f8848a93b3 0x1eca370c6e10465 0x277632d89999332)) (q (w 0x129a4efc5111351 0x6d40a049e19246 0x22e441c895693c7 0x20b430a82f892af) (w 0x271a4f2c1d103a6 0x41c00c49c7856a 0x279e46a88a10222 0xb924f4c6a1070d))) (q (q (w 0x1eaa344c6890dea 0x1e7c3d546f592de 0x27ae37a863c92df 0x25dc16549ed85a2) (w 0x27c63c385e493df 0xb844f9c9350f49 0x27d631283610c7a 0xb824fbc36105c1)) (q (w 0x1e9a4f4c36113d2 0x27ee1c389f992d2 0x18224fec4230b89 0x1a1c3d849ff8c66) (w 0x280e2f882ca9403 0x1ee43a7c79f0e9d 0x281e305861e940b 0x18ea504c79f0e45)))))) (q (q (q (q (q (w 0x1be2500c6ff1402 0x282e3dc86f98f3e 0x19ca506c65d05c2 0x283e00286dd0f3a) (w 0x15cc2bb82590b89 0x94c12c822a9423 0xd3411e4a138b8a 0x285616a833b8676)) (q (w 0x285e33f87a70c79 0xb5a50cc7a50c75 0xf2c508498f931e 0x287615582c89437) (w 0xb5a50fc3170c75 0x1ea43904a21856a 0x14142714a238e82 0xd841c54a2582a2))) (q (q (w 0x28a62dd8574944f 0xb82515c31705a9 0xd3c16d4a2d8556 0xcf41a8823c945f) (w 0x62c187837a9463 0x19f433d437b8322 0x15dc12989fc8cf7 0x19f60f585750456)) (q (w 0x8f24fec5ed0ac9 0xb5c16a837704aa 0x1822519c2b505f6 0x1dac3a94a358576) (w 0x129451bc6fd0ea7 0x28ee15d823c9473 0x186a51ec3611459 0x189431e4a3f8c16)))) (q (q (q (w 0x290e1dc88aa9483 0xe6a1f0c3ad07c1 0x16b444b4a45862e 0x292623584a4948f) (w 0xe1a4fdc9fb0c79 0x29361658a4b92ee 0x18ea527c0e512a5 0xc941c68a5193f2)) (q (w 0x295651b82e494a7 0x203a52bc5b50c75 0x1c9a52cc7cf0346 0x174c31d47278ed6) (w 0x1ab634386ac94b7 0xe7c1ce834512c1 0xcd41cc4a5d834a 0x297414e823d12c2))) (q (q (w 0xee42434a5f834a 0x298e06f880894c3 0x123c532c97b0f55 0x15dc2d583b30c72) (w 0x17a42444a678aea 0x1a143d587470c7a 0x1a1637686f10d02 0x19ce33a86730009)) (q (w 0x122233ac3171259 0x1eac2f886810e86 0x1a06342863d0596 0x27fa376c14f0319) (w 0xee4440474388f6 0x394192868093ff 0x104e209863894d3 0x7441068a3b05ed))))) (q (q (q (q (w 0x29b615a82d294d7 0x8f237fc6870dfd 0x53c0ba4a6f840a 0x265e072899694e3) (w 0x8ca343c6870de5 0x1a141654a0f941e 0x394539c5eb0d0b 0x8ca534ca69064a)) (q (w 0x299424446dd8dba 0x159253bc63914eb 0x1cbc1fd4a798bce 0x29ee199823c8e5f) (w 0xd2e1a583390479 0x263a53ec9f90c81 0x263e2d48601061a 0xfb23c5c78d0f15))) (q (q (w 0x138a53fc3b90b16 0x1ea43524a8182a2 0x1ddc3904a838dd6 0x2a1e12a82d4950b) (w 0x1c92544c0e50599 0x2a2e35487258f1a 0xafa531c0e514c5 0x1f40bb42bf8192)) (q (w 0x2a3e387838a951b 0x1f1a548c14f0629 0x16f42ba4a9380c2 0x2a5e2f5865c952b) (w 0x1254cc9750d49 0xb52336c66f0cda 0x24c4374466f8696 0x25044a184a89537)))) (q (q (q (w 0x12a24a1c46b01fa 0x3f41558a9d94aa 0x122454c812c953f 0x1222551c0f31543) (w 0x72c5444aa59532 0x82442e4aa7838e 0x2aae0a8840a9553 0x1c3c353c79f0d4d)) (q (w 0x1d02557c12d155b 0x17ac32c474192d2 0x2ac602f813292d3 0x15da559c4e50931) (w 0x17c42544ab58796 0x18941b089fa956f 0x2ae6070813293f7 0xf8255dc4bd0c3d))) (q (q (w 0x5340b94abd80a6 0x2b0603f80b6957f 0x2b0e16585eb0c79 0x19fe33f86eb0f4e) (w 0x4b435589b50595 0x5cc03e89be8dd7 0x4c224ac49502ee 0xf2c24f47a79516)) (q (w 0x26fe23c89c2936b 0x2b0a554caa91119 0x187a561c7af0de2 0x130c30f4ac58992) (w 0x1dac3be856c958f 0x2b2e03480b29593 0x1a12566c15102e5 0xb22342c32f01d2))))))) (q (q (q (q (q (q (w 0x16b431c4a4b9496 0x2b4623a84b2959f 0x2b4e18983110c11 0x2b562da832d0c75) (w 0x25ae1fd896b0ec9 0xe221aac30b06a9 0x28dc2544ad78526 0x29ee19f8a7a946f)) (q (w 0x188256cc25506ad 0x25cc1654adb8996 0xe2c35082e692e7 0x6342278aaa8d43) (w 0x252e1d6894b0322 0x15dc555c4230ae9 0x2b7e265861e95bb 0x250a570c3b3093d))) (q (q (w 0x121a571c0df032e 0x2b961dc864114ca 0xe32557caaf0719 0x1a12573c32b032e) (w 0x1ed43ba468589e2 0x2bae08682f695d3 0x2bb619784f10d01 0x1de416685ef0acd)) (q (w 0x1eac38b879f0de6 0x299431e46f38f62 0xcbc07484f112a6 0x27764ee85de95df) (w 0xe741cc829b14f5 0x267625f899c95e3 0x1934300824f05a5 0x11841fa4af384a6)))) (q (q (q (w 0x2bde04b80b895eb 0x1eca57cc4f10911 0x131430e47b395d2 0x160a57dc66915d3) (w 0x2bf6305858d0aaa 0x267257fca2307ed 0x25bc3bc4b018cd2 0x2c0e2b6863b12df)) (q (w 0x12ba582c525095d 0x244a583c47b0a42 0x2c2e31e8b098c4a 0x1d2e48e874b0911) (w 0x2c3619a83450479 0x18f2587ca430915 0x189453ac4f114ea 0xe7a589c0df1623))) (q (q (w 0x2a2c0954b15837a 0x14c17c4b1787ea 0x75c16d4b1980a2 0x2c7622685d09637) (w 0xfca542ca8507e5 0x15542bf49339266 0x2c863cf8788963f 0x2c8e0a0802b05ad)) (q (w 0xe741cf83711619 0x2c9e532863e964b 0x2ca61df85b7091a 0x178a3bcc79f0ef1) (w 0x1dac3be479f87ce 0x2cb64dd85649657 0x1532597c5ab0c99 0x149c2a64b318a2e))))) (q (q (q (q (w 0x148428085489667 0x2cde2d6863a966b 0x2c0a59cc3d10b0d 0x15b2581c3b90b5a) (w 0x2b243a34b3b87d6 0x1e343bd47478b5a 0x182c2c6861e8ef7 0xb541848ad89593)) (q (w 0x2c843914ad985ae 0x258413a839c8e47 0x2582590c33f14f6 0x2cf61cc839f0542) (w 0x258414d80970511 0x2cf419f8a7b1642 0x2cfe30082d49643 0x121c2728b418c9e))) (q (q (w 0x1804597856c9687 0x2cbe16d82d503ae 0x2d160fd83d10b05 0x12a25a3c20d05e9) (w 0xdb411e4b4988d2 0x2b4625d8ad09697 0x5ca5a6c02b05b5 0x11ac4744b4f829e)) (q (w 0x9dc4d84b5191b6 0x2d4e02585829363 0xb5416d82b71361 0x12dc2f24b55873e) (w 0xb42bb4b578c72 0x2d6e1c88af696b3 0xfda5aec60505a5 0x11841fb4b5f8766)))) (q (q (q (w 0x2d8e30282d696c3 0x2d5a33dc67b0009 0xd641cc4b578c4a 0x84417c4b65862e) (w 0x2da6278882096cf 0xd5a5b5c0970321 0x7cc16b4b6d8476 0x2dc614082f496df)) (q (w 0xad417d827d05f1 0x2dd630982fa96e7 0x502543ca8705ad 0x1c5c38a4b778a7e) (w 0xbcc13f81908e2b 0x2dee0d68b7986f2 0x5da5bec4610bc9 0x2dcc5194b7f805e))) (q (q (w 0x2dce33489a09467 0x2cae2b68b2b0d55 0xe725c0c46b1625 0xbd25c1c1b312c2) (w 0x1d1c2454b85809e 0x2e1e28484988e8f 0x2e261a383370479 0x1d2a5c5c0e915f1)) (q (w 0x171c2c3474b88d6 0x2e3e016849a971b 0xbca5c8c5f90282 0x18945814b9386e6) (w 0x240c1958818972b 0x192c2fe8578972f 0x18042d1864c9733 0xd0c1cc82d516aa)))))) (q (q (q (q (q (w 0x2e6e1dc88f896ab 0x95e017825703ed 0x95a494c0311251 0x16a431a4257839e) (w 0xf8e1d683e28b53 0x11fa2abc3b10aad 0xeac1e6447f875e 0xf3e1d583ce879b)) (q (w 0x852109c1d10425 0x16942e8421583a2 0x170e2d185c28ba3 0x7da2e2c5a30b89) (w 0x73c0fa41f7839e 0x7e60e781f883eb 0xafa31ac60f05f5 0x183c30d42bf8622))) (q (q (w 0x2aee3068aba973b 0x2c724d8c1cf1361 0x166c2dc4b1d8b4a 0x8060e482008b73) (w 0xf0a0ffc1c903fd 0xe941ec43c38746 0x77e0e381de87b3 0x7822a9c59f0aa5)) (q (w 0x215c4f341e1838e 0x2bae3078aea93cf 0x29aa579c34d15e5 0x168c5094a6b8c26) (w 0x284e0748aec8b47 0x2cf24a5c1a71295 0x162c5ca4aed835e 0x2ca62768b28967b)))) (q (q (q (w 0x2c2a21fc51b087d 0x162c5814b0b8cd2 0x2c860d78b209607 0x125213cc2791249) (w 0x71c49e44958756 0x19e633c8004924b 0x12338c6710009 0x1a5c06040058cee)) (q (w 0x30634c80c08cef 0x8ca34bc6d90465 0x1b7c11946998db6 0x9ce37282728467) (w 0xfea183c701060d 0x1cb41fd46d98e56 0x1b7e39883fa8db7 0xfea372c73307f5))) (q (q (w 0x1ce420c43fb8e6a 0x106639b84188e03 0x1102395c73b0881 0x1d5c26c44418e7a) (w 0x1cc63ad84d88e5b 0x154a26cc75909b1 0x1dcc2a947338ede 0x1cde3b685528e6b)) (q (w 0x17ca2a9c7710aa5 0x1e6c2f947398f2a 0x1cf63cc85f28e77 0x1caa2f9c7970be5) (w 0x1ed4396472b8f6a 0xc1e3d483068e5b 0x1a4a39cc7a90e71 0x1e3420c46938f1a))))) (q (q (q (q (w 0x11063c684408833 0x19da355c76b0d55 0x1dac38046778ed6 0x1cc63b587308e03) (w 0x1a5235dc7170d75 0x1c5c06046958e2e 0x9ce38b82728183 0x1b6234bc7a10d2d)) (q (w 0x1e8c33846d98f42 0x1a663d186988ce3 0x1cda36dc7a30db5 0x1e7434e47178f46) (w 0x1b2e3ce86ca8d3b 0x1c62369c79d0da5 0x1e7439947198f3a 0x163c180048e67))) (q (q (w 0x1b7a119c7830465 0x1da434846df8f06 0x1ace3b486b28d23 0x1d82362c7690d89) (w 0x1da433c47378ed2 0x1b963b486e48cf3 0x1ad2367c7090d9d 0x1c2436b46b58e12)) (q (w 0x1b1e38486c68daf 0x62201c4030031 0xeac00c43af875e 0x1c2641880188757) (w 0x623abc8c90031 0xeb400c43a18742 0xec61d88018875b 0x621ffc3ff0031)))) (q (q (q (w 0x218400c44098812 0x1d6e46080188eb3 0x623b0c8b90031 0x234400c4769914a) (w 0x1db646a80188ed7 0x623b7c8bd0031 0x231400c47719122 0x1e0e3f980188ee7)) (q (w 0x623c6c87b0031 0x204400c47958fa2 0x5e00b840a8033 0x102a3cbc8350815) (w 0x4c205400d801a 0x102e42587968027 0xafa2abc1d50aad 0x71438442bf83a6))) (q (q (w 0x1d5e42487568e13 0xec21d0c8330741 0x73439a43b183aa 0x154e0e685528e6b) (w 0x1cca38bc1cd0e2d 0x20943ac4733839a 0x1d6e420875a8eb3 0x1da23b0c8390ec1)) (q (w 0x214c3b54769905e 0x1db642b876c8ed7 0x1dc23b7c83d0edd 0x21143b94771905a) (w 0x1e0e3f387828ee7 0x1e523c6c8290f19 0x201400c47958f8a 0x1e5e53582f28033)))))))) (q (q (q (q (q (q (q (w 0x125233ec5930cf9 0xab450744958346 0xac0fb4799855e 0x23323cdc2d7150e) (w 0x24240068013002e 0x1e8630985828f3b 0x1bfc17147a38412 0xbd23dac7bf0f53)) (q (w 0x97432747c595b2 0x108c2ff87d18b86 0x14244a78499093e 0x201615c82d68fe7) (w 0x16b45be481183d6 0xf54339482f8526 0x20c625384ab08e6 0xb5a41ac3b911f5))) (q (q (w 0x2022424c2b503d2 0x192a425c3250656 0x11e41d547d18fa2 0x444083875890a7) (w 0x21ee4a4891c90c3 0x224608881070f19 0xe6414d82a11695 0xdc41ce48a5873e)) (q (w 0x22945c4829b1173 0x161c2e3865a917b 0xb8a460c5fd0c46 0x95c0bb48c58552) (w 0x37c24748c985b6 0x235654c848e91a3 0x276c165493d8266 0x26aa4a7c9b312ea)))) (q (q (q (w 0x26ae329864f04a6 0xb52340ca730d01 0xa6c11e49db856e 0x3d43394a0f8542) (w 0x14ac23d8a2494d7 0x45c0664a258c5e 0x3360a682b908fa 0x3d4539c2b305c5)) (q (w 0xad408f89ce9697 0x1a7a4e7c89d0c2a 0x10940464005800a 0x2e5639183f696fb) (w 0xb825cfc0cf0cf1 0x4c3b64ba18bd6 0x2c23b6c90f001a 0x20fa5d1c09300fe))) (q (q (w 0x2e960e381cd0ace 0x1592535c0f914d5 0xea445f88cf0b5a 0x18ec4854ba78746) (w 0x2cda5d4c59b0b42 0x238c46c8bab8c4a 0xdac1198706975b 0xc41e7436b8602)) (q (w 0x2ebe0bb849d084a 0x18f25d8c5a10c71 0x4744664bb38c52 0x99c32d4bb5822e) (w 0xe8c2434bb784ca 0x2e845db4bb9874e 0xcea132c26504c6 0x2e860e885a50502))))) (q (q (q (q (w 0x2eca5d8c59b1761 0x29e431c4bb3863a 0x1600280f09777 0x2ef61a18341103d) (w 0xb8a5dfc343135d 0x10542b64bc18bde 0x33c27c4bc38822 0x1b7c339875f01a6)) (q (w 0x180432744f98e5e 0x167432c4bc585b2 0xc5c1c34bc78b42 0x29e653c863a9793) (w 0x12c25e5c20d05f9 0x47c17e4bcd81e6 0x166c2cf8564979f 0x2f4e316865a97a3))) (q (q (w 0xe1a5eac46d090d 0x4ca5ebc6a70e1e 0x18c43284aad955a 0x1aa439283f697b3) (w 0x2f764aa865c97b7 0x1b825efc96f0ac9 0x10841e74be186ce 0x245f1c4990936)) (q (w 0x75c18b8a6c97cb 0x2fa600683ce97cf 0x2fae24c849b0842 0x1db2528ca51070d) (w 0x12623b6c90f002e 0x29ea487c475097a 0x2bb45908af1050a 0x73c1694aed835e)))) (q (q (q (w 0x24d41714af183a6 0x29f41c64b218e16 0x84a53ec3290b6a 0x2fb62c1857d0502) (w 0x155a547c6a7151d 0x136c2d445578b4e 0x2fbe23e83ae89b7 0x5da462c6ff1189)) (q (w 0x25c05b4bf18102 0x2d1e1bc8b4697e7 0x17425fac0930161 0x16c0984bf7888e) (w 0x2fee06f8af897f3 0x2ff61db85b70ac9 0xf3a5ffcbb9116d 0xe8c1f64c018846))) (q (q (w 0x16c1ec4c03874a 0x24821ecc3f707da 0x24ec4ba85b7077e 0x2e401480b6980b) (w 0x302620d879c980f 0x77a605c20305e9 0xc9431d4c0d8492 0x3046063847e981f)) (q (w 0x2dc05c80290119 0x30561b083869827 0x6340c582830145 0x305e39c87b68147) (w 0x277260cc6630c39 0x30624eec5ad0c4a 0x127a60dc4cb0c1e 0x1e6c0a04c1d8a12)))))) (q (q (q (q (q (w 0x2d9e3098b66983f 0x2e562308b95105d 0x3086260810f12fd 0x15ea611c06908cd) (w 0x1245a94c258b56 0x2e365c6865e96a7 0x285e3128a170f6d 0x2472613c6650c39)) (q (w 0x1a44304c299262 0x12cc22583e29857 0x12d6306847d096a 0x30b6019856f03ed) (w 0x30be09d80470281 0x7da618c10f0275 0x266a0fbc2d7150e 0x197421c85cb0c5a))) (q (q (w 0x24c44aa84a50cbe 0x30d623b849c9867 0x30de2c685550ae5 0x18d25b8c28516e1) (w 0x2e1615a860f170a 0x186a468c3b911a1 0x196261cc60b0b1a 0x3ec33d4c3b8b92)) (q (w 0x1cbc1fd883101ee 0xf4c21f872a987b 0x10fe4aa89310b92 0x592395c9990bb9) (w 0x12ec4d349998286 0x30fe0308b60934f 0x218a614cc290d45 0x9d410a4c41898a)))) (q (q (q (w 0x311638f83f49887 0x122a623c5090ca5 0x312e1dc8c49965a 0x122a45ec1c31179) (w 0x60c0b849fd93fa 0x1354244417d82fa 0x3f425444d589a2 0x313e2aa8608989b)) (q (w 0x234a628c2ab0595 0x19a42a44c5386c2 0x235646a812c98ab 0x315e278819713f5) (w 0x233c45188d30656 0x5444078c1918aa 0x126445b888f02f2 0x137430684df0966))) (q (q (w 0x1b40a04c5989c2 0x31760a8880e98b7 0x1fc262cc4bf18b1 0x18342708c591842) (w 0x316626284989843 0x18941b085d50cb5 0x198c45188d3119e 0xfcc22c854b0cd2)) (q (w 0x17561d183a507de 0x64c2ea81290915 0x1c943a689750746 0x31343a987bd0ea2) (w 0x31722eac3a5074e 0x316445b812d01be 0x22dc2ea84e109ba 0x137426f84e118b2))))) (q (q (q (q (w 0x31343aa86ad01fa 0x138645d83a5074e 0x196a62cc0df1285 0x50252dc38514b6) (w 0x10140d685471846 0x1fc426e84df0802 0x13764478c2109c2 0x308427084cb0fe1)) (q (w 0x5541d044df911e 0x15220aac4df09ba 0x25ec24344dd835a 0xe9c1d28c4c89bf) (w 0x198c26584dc89c3 0x2ee62788bb889bb 0x642610c9b70595 0x131c24c4c23850e))) (q (q (w 0x317e62688ba98bb 0xb6a0aac1551195 0x246442f4c6183d6 0x31961e58be898c7) (w 0x319e1d383a50951 0xb2a634c1e910bd 0xd243294c6b81d2 0x31be0d5813a98db)) (q (w 0x1272638c14d101d 0x31a41d04c738ae2 0x31d628a865098d3 0x1d5263bc6cb03c1) (w 0x107c6324c798f52 0x15242a78c1d0a52 0x192c1858157034e 0x142424c85ff0c9e)))) (q (q (q (w 0xe844638663098a 0x12343a0838698cb 0xe8c1d380e90646 0x1d0616a8878891b) (w 0x1b440ff448d891a 0xe9c311879298f7 0x107c0064c7d8752 0x137463fc54f0a52)) (q (w 0x24b2640c6630996 0xe8c1d380e5139a 0xfc42c588be939b 0x15c015871f1732) (w 0x3409c8c7d0836 0x14a40c1864b08b2 0x132c26e8c810a9e 0x21e415589cd0fe2))) (q (q (w 0x55c0d38511069e 0x231c1d283170616 0x152209cc6630746 0x2dfc16c418398fe) (w 0x1bfc17182ab10f2 0x22ec07e84e10eaa 0x32043f88183097e 0x194c4698361034e)) (q (w 0x4e433188c70a22 0x65c06f88d48307 0x132c45d87f101fa 0x12321f8c3a3097e) (w 0x153423187cf0332 0x13941f8852906c2 0x37c030893c891b 0x6b40d887f10f9e))))))) (q (q (q (q (q (q (w 0x1434006848d0326 0xc4c469864f09ca 0x4e40c1880f02ae 0x231c63288b70cc6) (w 0x232c0aa888f0746 0x277a09cc8a30742 0xd3c63141838cc6 0x4e415f831102ae)) (q (w 0x217a09cc3a102aa 0xe7c1cc827714be 0x1994463883302d6 0x9dc4d5416b8692) (w 0x5ac0d28a5d0732 0xd2433288c71066 0x31f439f848a82d7 0xaac1d183a701ca))) (q (q (w 0x232c0b581388623 0xc4e231854c82d7 0x1994246c1b30731 0x2356343877e89bb) (w 0x13724e6c1ab0731 0x5ac0ab830b061e 0x4e646581550272 0x275a0b5c4cb18dd)) (q (w 0x20cc1cc839f04ee 0x19340a981b3118e 0x198c327430b8cca 0xc4a419c50d09bb) (w 0x64c0cc87cf0a52 0xb2c4b381648f9f 0x21e4155832301d2 0x203c45b87cf05aa)))) (q (q (q (w 0x139433185110a12 0x137626e80c90286 0x139428883f1101d 0x198c262864f116e) (w 0x228c419801709ba 0x22da185c8c70616 0x132c26287f115c6 0x1ba416543f1874a)) (q (w 0xc8c07484dd8f26 0x1d041d483a70556 0x1d045c388b68e83 0x3240658c7107e2) (w 0x19743d9856487e3 0x194c2d585bb117e 0x14942c480170a1a 0x12fc25986190a2e))) (q (q (w 0x231c33183f11176 0x30c06583a90746 0x22da1f8c8d306c2 0x1d0626283118622) (w 0x1fc43a08b870621 0xc4616a887902d6 0xc423a0c4bf12fd 0xfc445180c30196)) (q (w 0xc2c06485f50c46 0x6a403781368193 0xc2e0d6813a8353 0xfc606183118996) (w 0x1d023e7c60b0c31 0x30c06587418c1a 0x1c5462983869067 0x31343aa8197062e))))) (q (q (q (q (w 0x5341d383a5101e 0x2e1a419c8331176 0x253c3a648c7898a 0xe8c46388b709c2) (w 0x1d0445d48c781ba 0xd0c4078879118e 0x1fc441988a30692 0x30c064831707e2)) (q (w 0x55444781390196 0x108424d40c99196 0x5e40a040cb8932 0xb40a04139827a) (w 0x5e6590838682ab 0x15c45d893318cd 0x4ec09c80f3021e 0x132c1d183a5035a))) (q (q (w 0xfc6334861c8273 0x187c3a0c60b1185 0x231e2c484cb1067 0x259e26586690c41) (w 0x217a09cc8c70271 0x2b245d348c78b22 0x4e4465497f9186 0x5345b783a08273)) (q (w 0xaa4155880f10f2 0x1ddc39c8bb9174e 0x22dc626874d12ea 0xe9425f84c51176) (w 0x233c31283a9074e 0x116452c85468743 0x1c941f98c0300c2 0xe9c1d28c4d0ea2)))) (q (q (q (w 0x231c46149d78746 0x22ec306861f13bf 0x275e1d0815913ae 0x25fc1c387150efd) (w 0x233c0cb83610656 0x228c0d98c5494b3 0xe844eb880f14b2 0x1d063a0861c93af)) (q (w 0x272c45f8a61116d 0x203c3be8ac90a16 0x228c52c897f1186 0x275c27287410cd2) (w 0x1f3a1d0c3a1074e 0x13942a347418b1a 0x4e41d087f093af 0xe8644788cb0192))) (q (q (w 0x25fc52cc4bf18bd 0x1edc3dc87770e9e 0x233c1d383a51312 0x1d343bb8ba692ff) (w 0x186c45d858d094a 0x25fc4518669133a 0xe8428b88c30c16 0x1fc446583a7074a)) (q (w 0xe86064888f0272 0x187c30684e11175 0xe9c1d28a5892ff 0xe9c155873c933b) (w 0xb5a52cc6250752 0x2ee4407814d18d2 0xaa441984c5116e 0x18941d483a70e72)))))) (q (q (q (q (q (w 0x21e43a689750b12 0x25fa419c75314b2 0xe84419899d0b12 0x4e43f880c9119e) (w 0x25b2064c88f1196 0x22ec45b84e101ca 0xe8c1d384bf098a 0xe862c68ba68273)) (q (w 0x12ca064c0c911a5 0x12f4419c4af00a2 0x2b1a4b6c60d08ea 0x183430f497f8c1a) (w 0x296608e84b8933b 0x297e30684bf0c3d 0x2b1e51483cd0aed 0x17724efc9df14bd))) (q (q (w 0x281a493c565124e 0x182c30e4a5f918e 0x2dfe0d3854895c7 0x2e6626581390fe1) (w 0x37c407834f1685 0xe9c09c88790916 0x1d344ba88cf0746 0x4e626587f109c2)) (q (w 0xe8c1d380e50915 0x182c463861a974f 0x217c1058962918f 0xfbc2c58057117e) (w 0x22fe1d183a507da 0x22fc32d85d90715 0x1c5439287bd0baa 0x1d543a8875310f2)))) (q (q (q (w 0x13843128b9906c2 0x1fc446988cf1146 0x198c3348539116e 0x185c26284cb0a66) (w 0x22ec0648a5f118e 0x4c2064c88f13be 0x32446144e180c2 0xd6404781908193)) (q (w 0x185e4b08394811f 0x1ce213cc2790171 0x65c1c348bf8556 0x258e0858136918f) (w 0x277e272850b17fd 0x5ca064c0c91195 0x21e440781bd0682 0x122c5d384e501be))) (q (q (w 0x22dc1d183a717fe 0x2ffe23c84989733 0x300e111827d0739 0x15da629c25f0b89) (w 0x30842454c5f8aaa 0x319620d854e98c7 0x107c24b85ff0c95 0x6b42a74c678836)) (q (w 0x31be040817498d3 0xb8a52bc32914ad 0x31f61558c7186c2 0x11842f14c7f81fa) (w 0x9742e24c818526 0x232c52f88c29907 0x321627f87d094bf 0x3052643c5910c3d))))) (q (q (q (q (w 0x1c5429988d30baa 0xe941d38c4d0eaa 0x131445b84bf1176 0xe822eac4cb0fe2) (w 0x1ddc2ea861b0b12 0x203c4ef88c30c16 0x31343a689751772 0x12fc45d83a5074e)) (q (w 0x22dc46784cb0fe2 0x69c0b98317098a 0x203c5cc89df1146 0x25d406488cf1772) (w 0xe941d38c4d0e9a 0x1fc444784bf1176 0x297c26288b70996 0x198c09c40c99196))) (q (q (w 0x22ec45b80c90c6e 0x232c52f84bf098a 0x1e2c2f040c9911e 0xe8654c812e8273) (w 0xbe22eac47b0965 0x82411345e1857a 0x223e307861e901f 0x179245bc1b70275)) (q (w 0x152a45dc6510b56 0x43418549df88b2 0x3245ccc4cb14bf 0x82417c4bb99196) (w 0x322615482ca982b 0xc52645c1b7026d 0x7ac510415382a6 0x323e0728940991b)))) (q (q (q (w 0x1d82648c94d05c9 0x237c009800d002e 0x12cc1ef8bee91bf 0x5c25f7c6110962) (w 0x1742649c50f0102 0xadc1694c9584f6 0xa5c4c94c9783d6 0x326630982f49327)) (q (w 0x15fc2c0861107c1 0x105426883fa9937 0x28d63098a34993b 0x327e1b283671335) (w 0x7d230cc4c50c31 0x15543d14ca18066 0x8f45188bd89947 0x364075867a97b3))) (q (q (w 0x55e1878156994b 0x24d407e894d05c5 0xc2411e430f9262 0x32a608682f2994f) (w 0xbe01780290441 0x62a3ccc7990595 0xa7c112415782ae 0x328a655c06b03ca)) (q (w 0x31dc36e4ca38b1e 0x32b6305884298ef 0x214442a86250e75 0x3f417286630dfe) (w 0x11ac0e681cb0392 0x1c2403688228393 0x502384c047020a 0xc4438484cb035a))))))))) (q (q (q (q (q (q (q (q (w 0x32be64688228e13 0x71417a82031429 0x32c630782b5108e 0x2852659c5911085) (w 0xad40e2884706f2 0x7146588822838b 0x211e5eb812c838b 0x16b459b896f1749)) (q (w 0x1894657883f0b16 0xc5c0e2885110aa 0x208a0e2c2b505aa 0xdc46054a158b22) (w 0x285650a8842974b 0x267a5ebc3b90ad1 0x71c5eb41218242 0x2d1a0e3c83f039a))) (q (q (w 0xde4179483f8c26 0x714426499f8406 0x2c7e1068b1e838b 0xb5a4c0c981094d) (w 0x170c3264b478c0e 0x32b430d4bd78a1a 0x32b4659861a995f 0x295652a84a69963)) (q (w 0x208a65ac1f11529 0x196a658c84d1962 0xf3265bc3611416 0x32ee0168cb98846) (w 0x183425f8a150c3d 0x32fe1a08c60997b 0x20da42ac62510a9 0x187c3f284c50392)))) (q (q (q (w 0x32bc421860b15be 0x20ec0e2882b142a 0x21543c941c5997a 0x20ae2fd82d68393) (w 0x326a421c1ad1861 0x185a42ac5810886 0xccc64b46178356 0x32f60ca8132995f)) (q (w 0xf820e2c1c51099 0x330e2bf8cc1889a 0x33160888067026d 0x1e8a663c50b0931) (w 0x107c2b94cc99986 0x333623484989997 0x32b4667c4c50c3d 0x285441b884d195b))) (q (q (w 0x1c244264a15909a 0x334e15d82f499a3 0x71441386e9154d 0x11ac0e681cb0392) (w 0x72650a8cd10fca 0x72e215825f0b85 0x328c2aa858f1985 0x1f920e6c2090c26)) (q (w 0x7144138aa70e12 0x7243318850838b 0x193a0e4c84d1962 0x17e424c47098a22) (w 0x209e18b82c88fcb 0x2bda428c5ff0939 0x11142a74a158532 0x2a9e3158738888b))))) (q (q (q (q (w 0x2a4257bc613163d 0x26dc2444b1f8576 0x208c6598cac9963 0x7244ce883a995b) (w 0x16242c981c69967 0x32ca0e3ccad106e 0x71c0e4883b097e 0x71e377877b1046)) (q (w 0x71c65681c5106d 0x12ec5c341c5909a 0x16a430441c788ea 0x72656982bf02a2) (w 0x154a15fcbb90fe1 0xea439945538752 0x1cd61d487348e67 0x314a1d4c3a90e2d))) (q (q (w 0x2e9c15f47178856 0x208e20e8c668fe3 0x48241bc60b189d 0x6ec64941218c2a) (w 0x21362cd8c9c9077 0x3012417c58b105d 0x3c25a4ad389da 0x2e9e14b8c02896b)) (q (w 0x230245ec6671179 0xa4453e48c18bea 0x2e562c58b9494fb 0x1d221fc51b087d) (w 0x1612039c073000e 0x2f9203ac5810bee 0x116c21f458188f2 0x71406d8b9e887f)))) (q (q (q (w 0x2f142ff8c728b0b 0xd3c28a864f0ca6 0x12740198c00973f 0x26a45e286530bfe) (w 0x5da5dcc515069e 0x2f9632981cb8396 0x22d4410892f1115 0x1ccc36e492f8bf6)) (q (w 0x1964125826f0602 0x1ef45d886391236 0x1d343a9893b0e72 0x11ac15980ff123a) (w 0xc0436e4c01838a 0x246c32c824b04de 0x24ec3de8bb10c72 0x404254874d0ea6))) (q (q (w 0x1a6c34e866d07aa 0x1a760e282dd0192 0x246c125830117c1 0x24ec3de8bb10c72) (w 0x2f860e2874d0ea6 0x2f1c31c824b0db9 0x1ce43c987b70f4a 0x71416f830106ce)) (q (w 0x3b40ad87309807 0x1ce45d882c507f6 0x19743db87bd1276 0x12941e987351806) (w 0x19cc33c867b17c2 0xb74064810101fa 0x512162c1c50d3a 0x172437284d902b6)))))) (q (q (q (q (q (w 0x2ec448d86590602 0x2f8449d87bd0d66 0x24743a687530e9e 0xb740648c01058a) (w 0xed41dd83b908d6 0x19ec39a879282b7 0x246c1ea80ff05be 0x24c44aa84a5094e)) (q (w 0xb160e282dd0192 0x1cfc31e815b0911 0xee41dd82c50f4a 0x16b439a415b88d6) (w 0xd9c125873d0dc6 0x18e431e82df0602 0x1ebc253891b178e 0x1cfc4e5893112aa))) (q (q (w 0x714235815b090e 0xb160ee82cc82b7 0x11ac1dc8aff090d 0x18bc28289a885bf) (w 0x24d44988c908a0b 0xb3446a85688d3b 0x235626685488e63 0x88a4d4cc290259)) (q (w 0x299457c4aff8b26 0x2ec62f585f10c7a 0x15be019856f079d 0x147a5f0c0f7094d) (w 0x15923b2c6db0eca 0x30062f683b70b5e 0x300e07f82b305c9 0x25d42768413090d)))) (q (q (q (w 0x1a6c07644139276 0x4ea076c1c50cda 0x7040a04c058212 0x5c3ca4c29898e) (w 0x1e563ee8013001a 0x3b2222c4450a91 0x3b607e80ff0202 0x178a3eec5110ca1)) (q (w 0x30ea131c26304d6 0x2c841c24c3b8bd2 0x329a590c3610556 0x5c40b9828304b6) (w 0x1602141c18d132a 0x146432c49959022 0x6c40c54c538c56 0x146428d899a98cf))) (q (q (w 0x1c541c24c73838a 0xab44954c918f62 0x1194231800c9257 0x19b60e2866c9927) (w 0x19ea338c1c50ce1 0x714339467b838a 0x19e60e286788ce7 0x1b8a370c1c50dc1)) (q (w 0x71436e46e3838a 0x1a5e0e286968dbb 0x8ca34cc1c50d31 0x7144184233838a) (w 0x266e0e2899a9063 0x1227cc1c509f1 0x7141b54005838a 0x29ae0e28a6a86d7))))) (q (q (q (q (w 0x30f2619c1c51865 0x71464f4c3d838a 0x1e660e28798993b 0x31da64fc1c51949) (w 0x164c44741c5838a 0x16442c988f298ef 0x187c3058898994b 0xedc2b24ca7911e)) (q (w 0x1b540ff4cad9336 0x19e43704cb38cf2 0x33562c8888e99a3 0x15fa66bc93f05f1) (w 0x33662aa82090b1e 0x336e3df8715070d 0x197a66ecb9d1141 0x12fc60c4cdf8a36))) (q (q (w 0x338e305890499c3 0x37c672c0fd1351 0x33a633d83fa99cf 0x12ca58acb0d1629) (w 0x46623e86150232 0x11f6114802b0445 0x1a12675c6010c95 0x5da676caef0bd6)) (q (w 0x29ba677c25f04ba 0x33c603a8a6f83a2 0x13d2542ca850ac9 0x249227ac6d90eba) (w 0x33ce16482cb004a 0x33d61ea8c9f0e69 0xd4a081c6710205 0x28ea67bc2350476)))) (q (q (q (w 0x183c17982f70406 0x31ae1918c6a9477 0x305267cc3b519d1 0x181418a4c158c26) (w 0x3f417143158bfa 0x184c66c4cfb8556 0x33fe02583e099fb 0x34062bf80530af9)) (q (w 0xfb2681c5a70b4a 0xf7c52c49df93be 0x341613581fe94b3 0x4ba683c3e10b0d) (w 0x16d44cd4d098d5a 0x25a64b482ca9a17 0x1a72686c0430ce5 0x17c46264d0f81fa))) (q (q (w 0x32842b94d1185ca 0x1ccc39c4ca18aea 0x345618b82d89a27 0xf8268bc50b0a95) (w 0x15f430f8d19897e 0x242430585911a06 0x21b42d384070b4a 0x16964ec84b2880f)) (q (w 0x92e122824b0acd 0x23fa2d3c9770709 0x3cc17e4407880e 0xaa4164486d86b2) (w 0x47c4ec84b891ff 0x24262fd82d28973 0xb22681c05307c5 0x11ac6244d1b83ae))))))) (q (q (q (q (q (q (w 0xb4268ec0e50772 0x1dec2b24d1f83ae 0x348e1e784969a43 0xb82692c0e5129d) (w 0x16bc4cd42e18552 0xe322d8c5b11a4f 0x25343da4aad955a 0x3f44c487b59292)) (q (w 0x2994530494986c2 0x2cda694c639129b 0xee42454c919922 0xb2a696c0e51a57) (w 0x3d40964d2f862e 0x15a460685649a63 0x3941dc894e981b 0xee42738bd49a67))) (q (q (w 0xaf408a89c097ab 0x129269ac4791383 0x18e269bc4311876 0x19ea69cc62709a2) (w 0x18ea69dc0f701f6 0xe1269ec629063e 0x344269fc3290522 0x344607e803d0076)) (q (w 0xac46a0c6990da1 0x103c2f24d4383fe 0x10cc21b83ec9a8b 0x2b4608f8ad09a8f) (w 0x2b426a4cd4103fd 0xd743704ad18c2a 0x11ac2094d4b86c6 0x199c2888c6c9a9b)))) (q (q (q (w 0x35460fd82e69a9f 0x19ca6a9c06d026d 0xb41e64d558202 0x35660fc82249aaf) (w 0x10ce21e84330bc5 0x13da6adcd4b19bd 0x34aa3afc6df0ebe 0x14444644d5d88d6)) (q (w 0x2f541fd4d5f869e 0x358e1ea8d618cf6 0x196a314c6290c75 0xf940974d6586c2) (w 0xf96235848b0952 0xfec6b3c3d50cf5 0xcc411987029ad3 0x1c0e1e983fa8663))) (q (q (w 0x146c3128d4d07f5 0x76c1684d6b8a32 0x11ac6964d6d8642 0x18a618e86289a5b) (w 0x35be1dd83d319d1 0x35c61a18667073d 0x8f26b9c2110b05 0xbe41b6837103a2)) (q (w 0x33a26bac40705ee 0x35de07384e909de 0x35e62d0859f0f25 0x10c621884390bb9) (w 0x35c26bdc3b507f5 0x18ac1fd4d7d8382 0x10e632f865d0872 0x1cd26bfc5cb0cbd))))) (q (q (q (q (w 0x1526c0c67b1ac2 0x2efc3f64d838126 0xf4c36c4d858fd6 0x1b6620884f70eba) (w 0xf4c3aec6e50aa5 0x16e620a85b89b0f 0x362627684e70e5d 0x2426bdcd7b090d)) (q (w 0x144440d426d84da 0xed41ea8d6e9b17 0x1d7c20a8d449adf 0x1e4a219c43309a2) (w 0x3fc33b4d458586 0x2f0c26884f68cef 0x35de06b8d769787 0x7d2539c0ff14e5))) (q (q (w 0x101c11e4d8d8b7a 0x25862038960847b 0x1e5a50dc4071435 0x101c5194797880e) (w 0x29762038a5c9467 0x28c233ec4070cf9 0x101c1a54a31880e 0x28462038a108697)) (q (w 0x2c3253dc40714f5 0x101c4a54b0d880e 0x2c962038b249297 0x2e0a4d8c4071361) (w 0x101c5c44b83880e 0xcee203833a9713 0x2292006c4070019 0x101c4d548a5880e)))) (q (q (q (w 0x283e2038a0e9357 0x5a009c4070025 0x101c5f54017880e 0x2fa62038be897d7) (w 0x2bb2337c4070cdd 0x101c45e4aed880e 0x264e2038992917b 0x324a5ecc40717b1)) (q (w 0x101c1414c93880e 0x185e20386168507 0x2c5251dc4071475 0x101c6784b15880e) (w 0x101e2038a6e99e3 0x2fe15f80bf0205 0x40e09d81050ed5 0xbca537c00d0f19))) (q (q (w 0xd7c3704d8f8236 0x364664e876486bf 0x29ba6c9c20314f5 0xfd2537c0170026) (w 0xdd41ce405980b2 0x32bc6308a7b1326 0x365e4c983949b2b 0x5c3ac4d9992c2)) (q (w 0x18c45eb4d9b801a 0x2bcc4c989ab195e 0x2bce1a18d71052e 0xe7c1cc836d1325) (w 0x2e244c988b897af 0x64245ccbd7066e 0x55e085809f02ae 0x35c643a80e50fd9)))))) (q (q (q (q (q (w 0x12a2320c3250c81 0x17ac1644d9d807a 0x368637187349b3f 0xe126d1c58f18bd) (w 0x9061648cf30482 0x369618c83210dc1 0x27fa6d3c32b100d 0x1f0a6d4c4870ab2)) (q (w 0xf5425447c38336 0xb5a6d6c1011b57 0x1faa6d7c1d3039e 0x298e53187e301d2) (w 0x1f4420f81a70a95 0x3943fc4db18c96 0x2042e14db39102 0x36d60bb865100fe))) (q (q (w 0x5026dbc29300c5 0x16b42b64db980de 0x36f60f58da29b77 0x36fe26884ed0ec9) (w 0x2c26e0c1a714c5 0x5dc0bf8a310532 0x2c26e1c07d02e2 0x328c4414dc5812e)) (q (w 0xa440f04dc787a2 0x372e1c184329b93 0x1fc6e6c14f0479 0x373e518817702e6) (w 0xdde1bc83770479 0x2226cbc14f1b2d 0x78c6da86510856 0x31840bb82db0c02)))) (q (q (q (w 0xd3c6dac91905aa 0x122c6b784a49ba3 0x2fe07580be9ba7 0x28b26eaccef0ca1) (w 0x9543294dd783fe 0xa0e0a682829bb3 0x376e19081db0591 0xd42dd85bd0115)) (q (w 0x22e640819c806b 0x24926cdc0131b35 0x8f26eec0270642 0xf04674436d86da) (w 0x378615a8c149bbf 0x28c45a7cb4f0479 0x379613481fe9bc7 0x2002601cc0314e6))) (q (q (w 0x5ca6c2c7ef1b0a 0x36b433d4d979b2e 0x37a606980e31bcf 0x5cc6ccc14f1b31) (w 0x34c0718d669bd7 0x10a415180889acf 0x25846f5816f072a 0x199c57940899b32)) (q (w 0x2bce4ba8d2a8853 0x26926c7c2071b1d 0x22e24d2c343167e 0x35d26f5c6670366) (w 0xb6c4c881e3021a 0x19ec6bd4ded856a 0x19c4b14d779aee 0xa0e082828292c7))))) (q (q (q (q (w 0x35e07380d71aed 0xe7c073c29d12c1 0x264c5c149cd939a 0xcde1a383371aef) (w 0x37be3338d7b939a 0x10a21b6c37106d9 0xeec67c437195e2 0x34c071867a95e3)) (q (w 0x6426f8c48b19f3 0x4543c14df3850a 0xcec1bb8d8f1392 0x200442489af150e) (w 0x122a4e4c2b50fce 0xe8c5784df595e2 0x37de20783ec8747 0xa0a6fcc5cb0cb5))) (q (q (w 0xe41f94dfb802a 0x37fe1bb8ca89bfb 0x2a9a700c40f07ed 0x7ac62f4aa78e6a) (w 0x328c58e8cd898bf 0x21146f54cd98c26 0x37ba701c8ad1206 0x9241644def835a)) (q (w 0xddc376823c9c0b 0x381e5db83848ddb 0x3752704c5cb0bbd 0xbf41bc83771462) (w 0x308a6eac5fd0c0a 0x1e8c2bf8b1d06f2 0x3ac3398d889847 0x122c2438e0b81b2)))) (q (q (q (w 0x383e39a87389c1b 0x384634c870506d1 0x197a709c24503c1 0x2a9a70aca2d1a0a) (w 0xeec1dc8af10cf6 0x385e28d8af0954f 0x19865168d050cc1 0x2c94682c2971619)) (q (w 0x6d60da8bd797ae 0x2e2c278832f164d 0x221c1a589ae964f 0x4345bc813b0996) (w 0x87c0a04e19836e 0x29044a688f69c37 0x221c278832b191a 0x1f1270ec4cb103a))) (q (q (w 0x387452f47c5856a 0x73c51088289c3b 0x387c70c8e1c9c3f 0xd2c1bb8c0a9c33) (w 0xad430782d5150e 0x46c08a88cc9817 0x26441bb82fa9c43 0x2de41a582db03c6)) (q (w 0x388e4248c0b1c42 0x1eac440897b1b51 0xc5c1288a4115fe 0x20c0b8816f09ca) (w 0xbd41bb8181123e 0x46c08a878d0c1e 0x36a6104888295ff 0x69c70f846b15fe)))))))) (q (q (q (q (q (q (q (w 0x30544414e25910e 0x145c0d38e231c4a 0x330c2c14e279c3e 0x38a64418cc38b22) (w 0x183c08d88870942 0x2c742bf4e2b910e 0x38be2c88e2d8b06 0x145c7158b791106)) (q (w 0x18146d488870c1e 0x387c0d38e231c4e 0x37c3ff4e278a2e 0x8243b94e2b903a) (w 0x1f140f4811b022a 0x38ac3078a211466 0xdf470f8e2714c6 0x11ac28b8e190c6e))) (q (q (w 0x38662c888828f8b 0x389e4448663173a 0x387c0d38e23110e 0x38845bd833a9c63) (w 0xad416a89111c56 0x45406f801896f7 0x2dec57586351392 0xb5c1bb81e91b1e)) (q (w 0x222231ac2b5150e 0x2bae4438a631836 0x1f147188e1f0c6a 0x16b454246358a2e) (w 0x8a42a883d100ae 0x24142c8857f19e2 0xbd413b883511f6 0xd2c19c820316e2)))) (q (q (q (w 0x244c30782d5150e 0x160a3e2c2b5191a 0x132c09d4a859632 0x302c4894b71836e) (w 0x33c62c9861e96f7 0x2dee70f8b7b1115 0x279c41080df1005 0x28840f482dd1466)) (q (w 0x222c4f3c9130c1e 0x18d670f863516f6 0x21247108de11201 0x302e70f8c0a96f7) (w 0x363e5c281150031 0x18dc5208ad909e2 0xb5418b8a2103d2 0x183c70f8a33056a))) (q (q (w 0x306c3b54ad986fa 0x15a2088c111020e 0x32122b4c8f91736 0x155c3048c110802) (w 0x15a43318b9d0b22 0xad424086230bce 0x37c6c74c118c1e 0x304432e89c906b2)) (q (w 0x32342508ad90222 0x24ec51081e903ae 0x1ddc3a987bd1816 0x28cc079891d0e9a) (w 0x18d45bd860f1c3e 0x18141778e288223 0x183c250811b1c4a 0x3ec33c49c9910e))))) (q (q (q (q (w 0xd646d482f295b3 0xf4c6b088809817 0x247425280fb1b8e 0x1ee44ba8d4d0e9e) (w 0x38c605891b0f6e 0x27245b887eb01a6 0x21e431a846b0c4a 0x221c7138111110e)) (q (w 0xa1458e46358222 0x11ac70e8aea9393 0x446088863514c6 0x18d64e387c51229) (w 0x155c30480c7075d 0x222c31a89e68aaf 0x37b2088ce1f0222 0xdcc7158ca91b26))) (q (q (w 0x18d64b288b11c46 0x45417a8d930ed1 0x28cc15a811b06ee 0x288416a8a8703d2) (w 0xad428b86350c1e 0x78c7108d748c6b 0xd0416d89911232 0x299456747c5856a)) (q (w 0x323447b89e794c2 0x20742788bbf1222 0x2efc48886250f8a 0x19723e2c46b1162) (w 0x24741ac87530f7a 0x80c31280f305ea 0xd041a588b31466 0x22ce15a82d5138e)))) (q (q (q (w 0xd644068d9305e9 0x189431e891b09e2 0x20324e3c317056a 0x271c6c280df177a) (w 0x1d4c49d87bd021a 0x28cc079891d0e9a 0x1f1430782d51166 0x387c16e82b50c6a)) (q (w 0x6943348bd68c6b 0x5aa459c8770f8b 0x316c44849c7821a 0x298c0b584cb0382) (w 0x18d444388771166 0x2e9453d416b9c3e 0x183c16a88b50c6b 0x5ac44582b51226))) (q (q (w 0x1d7a088ce1f0222 0xcac53a416b8822 0x1e435b48918c4a 0x2e5203cc4ef077e) (w 0xdda35bc3b900c2 0x155a459c2b5150e 0xbd41018209131e 0xb540f488b3170a)) (q (w 0x183c15a8c8d1442 0x28ca2abcdaf16f6 0xad42ab82f903a2 0x18d22abcb7b0c1e) (w 0x5ec57f4635856a 0xbc441483511112 0x20a4235837705da 0xbb62ab88871116)))))) (q (q (q (q (q (w 0x164449f827b08f9 0x8f408d878d1106 0xaf42ab88871052 0x386411142f18576) (w 0xbd4178825504a2 0xbb42ab88870c1e 0x28c4712888884ab 0x20a412a820305de)) (q (w 0x9562ab888b0aae 0x5ec3c6808302dd 0x46c08a83770302 0x95612a85571052) (w 0xbd4302811b1c51 0x221c30784a104aa 0x9562ab8da90aae 0x1e8a176c6630e11))) (q (q (w 0xbcc2c8893f1392 0xbc630782f90c0a 0x9542ab88871106 0x389a12ac5571b52) (w 0x2024445846b1122 0x155c443811104aa 0x16443348b9c8223 0x44443b88871106)) (q (w 0x164451f41118aae 0x155e0f38a9484ab 0x1f7c41784b7166d 0x81448044b78532) (w 0xc5c1a584b70442 0x23340f4891900da 0x12de42781050216 0x1f7a384c6370cd5)))) (q (q (q (w 0xb7c23188b380c2 0x140428784590f3a 0x1c242a4854d09ca 0x1ffc26689490a2e) (w 0x128424081a7096e 0x290216fc37d0c4a 0x12de19584f1129a 0x35ac3a98de90915)) (q (w 0x11ac37b86fd12ea 0x41408588cc8e13 0x272627889e6931f 0xb7c40e4a75903a) (w 0xb7e44e846b096e 0xd0448c89830111 0x11ac53a884f0113 0xb7c45889650c4a))) (q (q (w 0x15c5ca42df8222 0x24660d481370fbe 0x16b42a484e515c9 0x18dc23583170cd6) (w 0xb8c15482d506fa 0x3f44a485170e12 0xee448c87ff099a 0x69c1b084a10902)) (q (w 0xb7c088889d0192 0xb7c25b881c85bf 0x69404442df88d6 0x29d416f88b1109e) (w 0x1e7216fc46b0c4a 0x1d9248cc46308ca 0x24c4393891d1a8e 0x1dd43be84ed09ce))))) (q (q (q (q (w 0x260e1dc8dbb0d06 0x11ac2458a991281 0xb7e16f891294eb 0x2442146c28d0711) (w 0x23254cc1931ba2 0x2e4058802f08ca 0xd3404b8299040a 0x78c203402f8676)) (q (w 0x180431888c105a6 0x196c2e581fe9183 0x15942f785e705d2 0xbc46086510b56) (w 0x1d9439783610da6 0x24746a383d11202 0x1c943bd8dad0952 0x1d1437f893112aa))) (q (q (w 0xee424587490e7e 0x1ffc037884f08d6 0x13a40cc81970fbe 0x2a6440e815d09de) (w 0x230627289110326 0x1d7a54cc5290f39 0x69c6da4aeb877e 0x13944888aff869e)) (q (w 0x36b406b848a96f7 0x1c34498843f12ea 0x24025c2c46b0e16 0x2ef64278ba5805e) (w 0x6b414987df00de 0xd845c28388977f 0x207418b8bbf170b 0x9c46404bbf8772)))) (q (q (q (w 0x10fc3c580a91336 0x1d2439f87450d2a 0xc9c18d81630916 0x11841498b8502c2) (w 0x2a627484ef08d6 0x6a416d81e9131d 0x2efc05487df02c7 0x244c40e84e90772)) (q (w 0x29cc68682e684e3 0x1d94397893506c2 0x4b421b83c10d46 0x1ffc62c8ce714ea) (w 0x13bc27482711c56 0x24444608b7b103a 0x664054891284e3 0x20741dc81a90fbe))) (q (q (w 0x3f43ff81ad1ba2 0x324272827101e6 0x58a138c911113a 0x6b46e8806f177a) (w 0x14642e58d268d2b 0x32042f283270636 0x10fc3c58389123a 0x1cfc3a287151262)) (q (w 0x11ac53084610e92 0x23061b082930332 0x1a5440e89130fbe 0x6b444e80c91ba2) (w 0x2dee1b089128d2b 0x58a5c2c8c11225 0x2e143ef806f005e 0x240434a8511103a))))))) (q (q (q (q (q (q (w 0x6b4427889d0192 0x1f7c02b8b60805f 0xbc07981a9026e 0xee453087450e4a) (w 0x9c4488846b035a 0x38ac0cb8aa0805f 0x2bfa0b1c7ff103a 0x1ffc07e81630a22)) (q (w 0x22742358271005e 0x38ac423402f9222 0x9c63ff8317069e 0x10a234ac2930fbd) (w 0x10a6458884f12ca 0x44416f8911005e 0x1ce437b82e8805f 0x36b42548d8703fe))) (q (q (w 0xb7c689874c85bf 0x262216fc6250da6 0x362428d891d140a 0x13b4235836105be) (w 0xaa4130891309ce 0x213c16d82d70696 0x13c440e88f703d6 0x2bfe3a983e485bf)) (q (w 0x1bdc37e89750d56 0x227406482de970b 0xea61d48c7a85bf 0xb5a5dec51901ad) (w 0xd8452087b1118a 0x22740f583171226 0x23dc0f582df05b6 0x4dc03688cc85bf)))) (q (q (q (w 0x6b440888c592c6 0x2efe07980fd0ffe 0x44447b889d05be 0x36b406b42df805e) (w 0x1e943d5893112f6 0x365418b8b0b1622 0x1464278846b18c2 0x2074278815b0a36)) (q (w 0x70448986250112 0x1945d140d7909e 0x10fc1e98c4482b7 0x2e8e65f88f69617) (w 0x2c2431e831705b5 0x13c457c89cb0f5e 0x11ac5d1881d1c56 0x32406b88f703d6))) (q (q (w 0xbc47b8111113a 0x1f7a06bc2df1162 0xb7e0d6884f174a 0x2a41d980350af1) (w 0x1b416f80a50332 0x20740d688c5131e 0x2d8c16d8811145e 0xd648888f703d6)) (q (w 0x24746d68bbd0911 0x1c34498843f12ea 0x66414983890e16 0x23144c7806d05be) (w 0x28bc40e846b035a 0xb6c18b83611022 0x244401a88f703d6 0xd644e80c91226))))) (q (q (q (q (w 0x22c465789931af9 0x244447b884f006a 0xb8c15482d2806b 0xd8428f40a984e2) (w 0x13a436f87670152 0x2e14673843709de 0x11ac0cb8c5902c6 0x2a671587ff103a)) (q (w 0x2a4458834305b5 0x22740648a2f006a 0xd648888f703d6 0x642054c5bd0479) (w 0x2a5411e427184ee 0x35c5df803485bf 0x44444e802f11ee 0x325c5ae82de805f))) (q (q (w 0x89c11582750676 0x35e4a6863c806b 0x2e5216fc4f10d05 0x10243ca851f8772) (w 0x100c1ff876b0ed2 0xd0415c805700de 0xb6c16b8141185e 0x132c0db8c5b1b5e)) (q (w 0xae4036801887ff 0x102616b8141185e 0x15e6033810b12bd 0x18944e481ad0811) (w 0x3482204c4cb08d6 0x29844f387450bce 0x208427887678b5a 0x102623583b90812)))) (q (q (q (w 0x17ec30f85911205 0x132c1ff840905ae 0x24bc5ca87e087ff 0x240c2ac8b3d106a) (w 0x187c3058991062e 0x50402b806f043e 0x75c2658159036e 0x30bc08280188813)) (q (w 0x132c16f81ad0276 0x6b44b181028033 0x7a420480190207 0xbc26583ff03ae) (w 0xb7e082875a8033 0xffe12e84230b89 0x31845b185770aea 0x2b7a204c1eb0b26))) (q (q (w 0x1e5616b85fb194a 0x1e52497ccb90ae9 0x4ea3cac02f0032 0x6b44a6c96305be) (w 0x1e540f581e90996 0xb6a00cc019005e 0x132c60c47958696 0x272616b85fb12bf)) (q (w 0x1f44325841f18d1 0x28be38a879093cf 0x26ee59789bb1685 0x2be6017895f0031) (w 0x2cbe32d85c70afd 0x3cc0df88c10fb1 0x87c272813d0282 0x198c265862113ce)))))) (q (q (q (q (q (w 0x226467188ad1032 0x182c2fa81110192 0x26441a78343005e 0x644e48af90032) (w 0x182c479421f805e 0x64017821f12be 0x2d8c3248574843f 0x274401a48c185b6)) (q (w 0xec4563403583d6 0x204401a806d00ce 0x120410f859303d6 0x1ec200cc019005e) (w 0x2cdc1b080fd0f52 0x240c45687fb0c4a 0xb6c16b83170552 0x20463348899043f))) (q (q (w 0x226410f833f1aed 0x36bc16d82d7056e 0x1843928b60843f 0x204410f49c98e8a) (w 0x23cc00c802f0222 0x81414c8222843f 0x1f2c40587951023 0x1fb444686b7096e)) (q (w 0x28fc334882d113e 0x7fc17447958b22 0x3b43f7822d06c2 0x1b5c0128cf903be) (w 0x36b41fd848b0d9e 0x1bfc498843f12f6 0x1eac27884ed09ce 0x2cdc06b87b10f4a)))) (q (q (q (w 0xee42358625167a 0x4a470084f881db 0xe1c07183d30a32 0x122c6d68c4d123a) (w 0x1c943a9870b14c2 0x1bec37e893512ea 0x3f41b082e30dee 0xee4076880112ba)) (q (w 0xb5c18b82a908d6 0x7ec11340ed85b6 0x11ac076879485d3 0x19a400c81110192) (w 0xbc10f8591147e 0x24ec242863c81db 0xb8c37b8b850e12 0xb6c16b83170552))) (q (q (w 0xd844a480fd0c4a 0x225c47c87f91156 0x164451f866901da 0xbc08880c9043e) (w 0x2da457240ed8032 0xb6c42b83170696 0x16b435b87e11022 0x19a44018915116a)) (q (w 0x11ac4828591147e 0x6401780ed11f6 0x33e407d8daa81db 0x10fc4e583fb0916) (w 0x139c3ba877d1262 0x291c341856d09da 0x11ac44f87ed1142 0xfea10fc3b90192))))) (q (q (q (q (w 0x10fc4e58dad1be2 0x1df427684e71262 0x1fec6dd86830eea 0x382227cc3b908d6) (w 0x25543c386d7976e 0x13b42738c3318e6 0xc7419487750eee 0x2cf46dd868306c2)) (q (w 0xee423587ef0b5a 0x33e41fd47958c4a 0x24c421f8dad105b 0x1a0c3ba84ed09ce) (w 0x1e541dc846b1b76 0x164451f86690e8e 0x32423584f90e8f 0xee400c802f0222))) (q (q (w 0x200c07e898289f3 0x6408880c909f2 0xb9c13181fe89f3 0x1dfc3bb86ff0f0e) (w 0xfec2d7845d0ada 0x19e41e985190daa 0x36b4626891d19f2 0x34c07e83b908d6)) (q (w 0x17bc2b4479581c6 0x1d3437f877705c6 0x17bc3d445698eaa 0x1e5424589bd0e92) (w 0x257448a83610ad2 0x3f44818591147e 0xee410f84f91002 0xbc08880c908d6)))) (q (q (q (w 0x87e07681d70032 0x24ca27cc6f705c5 0x32cc6d683d500b6 0xaa416a834b04c2) (w 0x11ac38482e705c6 0x7f4639456981fa 0x24ec69f82e71766 0x1d543a687150dfe)) (q (w 0xed46b78af1189a 0x146c28c8569090a 0x22445583611292 0x34c0718817034e) (w 0x22607e846b01be 0x196c02f85cb1965 0x24c44aa812f1b5a 0x3f43a4873f0d5a))) (q (q (w 0x1216684875483fb 0x35bc5788c4d00b6 0xb9c5a581fd0916 0x25245c2851b0a32) (w 0x28fc33488ab06c2 0x3f42358ca511e6 0x1fe447d80890c4a 0x32410f889711f2)) (q (w 0x73c00c802f0222 0x95444c408981da 0x329a10fc66301db 0x65c53a45698b22) (w 0x6cc1b8479581be 0x20621b8c8ad0686 0x1ea606f89bb069e 0xb8c17385eb03f9)))))))))) (q (q (q (q (q (w 0x1bfc07e83611696 0x24141b881fd8e92 0x11ac3fd87a90916 0x32433182550772) (w 0x6600c802f0222 0x87a1b8c60b190d 0x22401781110032 0x60c1a78b3e8033)) (q (w 0x198c12a88f2843f 0x6601780890032 0x317c33e8cbb0ae9 0x2260f585930aaa) (w 0x20ac30d86630811 0xbc00c859303d6 0xbe130823c8033 0xb6c15b81e30479))) (q (q (w 0x56a204c34b05aa 0x3444098415b853e 0x1ea62d98d0a8cfb 0x2dc44b181050f19) (w 0x20240d684cb18b6 0x259c43b888b096e 0x221c23588830b22 0x12de00c87eb1102)) (q (w 0xd844a4870905cd 0x2c4c404485781fa 0x25841cc8317066a 0x19a40d9829d1326) (w 0x8ac0fd885710ee 0x260e414846b044e 0x5a174c1d705d1 0x220a4e8c5010a1e)))) (q (q (q (w 0x3244c181d70e8e 0x21d470c888b0246 0x11ac44388890222 0x287c0b947478032) (w 0x5342b2877b0f5a 0x1ac171878d0bde 0x20243e4870900ca 0x1e541b086b71292)) (q (w 0x150c29c85ad10ee 0x220c12a83710cd2 0x32444586250e8e 0x44443a84b701fa) (w 0x221c444888113fe 0x2b2444144b78032 0x221c25b87eb0996 0x1346f947098032))) (q (q (w 0x38bc661857f00a2 0x220c305855515fa 0x215c40481fb034e 0x164c06484a10f2a) (w 0x44443a89490a2e 0x1d1e00c88871116 0xf8410285d10af9 0x300a42bc60b1986)) (q (w 0xdc5788cf9170a 0x155450883fd10ae 0x1cbc1fd86d31106 0x14643a383b3076a) (w 0x32425089490a36 0x1c2407e85931112 0x221c445811110ea 0x220a088c019096e))))) (q (q (q (q (w 0x21dc33484b784aa 0x44600c88870222 0x12da384cb2d090d 0x221c08884b78cc6) (w 0x7c1d040198032 0x9ac32d41118916 0x1d1e1318cb28743 0x177a42bc1510f39)) (q (w 0x4c221ac5e5086a 0x260e0308293151e 0x287e6d683d51265 0x32ca499c9331899) (w 0x2f6c0984a478076 0x2b1e1e68a10951f 0x260a57cc72507e9 0x14445bf49838336))) (q (q (w 0x2cfe0de8bd6965b 0x164c0f5882b0c35 0x1c261dc87089687 0x19341cc85bd12c1) (w 0x3832326c1b3066e 0x146c4ba87531b5a 0xb8c43d86f70dfa 0x26e25aec2ab06c2)) (q (w 0xfec3398c9f03ba 0x2dfe27384ed1b12 0xf4c4c48a051491 0x4045bf8b958a36) (w 0x11ac5ae4b7f81fe 0xee42358b7e96bb 0x2e8e1b18e0696ff 0xb446b681dd0f32)))) (q (w 0x1c343db87490d0e 0x36025d2c48b129e 0x159421883d501b2 0x1de43c584a90916) (w 0x1eac3d6893112f6 0x2c0c59b81dd0f4a 0x16b457284ed0772 0xbb388d6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,6235476935654773530676),(23,102266125434927),(26,9335097462316812542088),(44,12101532530699875262471),(57,92369178460297),(58,1071984270166769830),(60,2048733844561317598386226358026257),(68,76171514154727767595720873),(69,911210915631804241940024885272),(71,999887088273317903),(81,67102983767830900373586054),(84,9335119980315284979874),(95,25691666153874806527926278),(96,130869245464505973024653331),(100,1491011),(101,118761551708365),(102,118209647976595),(107,37783433323425292444385340),(115,869299743322611874),(118,1153058406019702838),(129,9298131883588127326332),(136,210474592166740587587016228869),(140,999917878961954963),(144,968374537145360519),(156,1914090322020401200),(169,9224227824150620029075),(170,972885832146034821),(171,549711271537550547573542109319),(173,6383334645811997974663),(177,614065413200738163195948572694),(181,307041169708493860410137002012),(188,19647332235249081641074710),(190,1004423673720004748),(193,1139548161389797533),(212,92919001432209),(218,77378373722800370482389145),(226,32040223829836485148057604),(227,16980304085),(228,623996137076612135549507182747),(229,8744783632612264771741),(230,8523427204028507168902),(239,1315079681447600132),(240,1315106069726666756),(247,99517413433477),(250,810742502202318980),(251,1026920232789540996),(252,1026919682631049348),(254,6916616137912360241075423207956500),(255,161631296610310),(256,161631833481222),(265,819750800968704134),(266,1035923583082487942),(268,58337681405923517195878537),(271,139104932503709),(281,1806001728584532012),(286,102266259734690),(288,435612606965043340591911241923478046261254),(293,13134550210374361653293),(298,140754200354985),(299,125355601207437),(305,1657381842846081063),(306,14094708658021262041135),(310,1216014784571498502),(312,8191151602079091572878),(313,130870278536229392593764366),(316,515045624710964332880672653447),(321,67103500285675462500491411),(326,96716463925156081618386961),(351,548888),(354,11363649242107861958661),(367,8412404431376664789092),(368,1396214294936739878),(372,1044928031409627173),(374,1139548161389854877),(376,9187518980837935988886),(377,104465886920854),(381,1107989974220185750),(387,126035017979635242799349786),(389,14496768150),(391,15237433991081979469849),(392,16711360662),(393,9445732883617715323025),(394,1022421581635739802),(408,307041168638452088749129302044),(411,9445872482560572203170),(413,1139514621721690274),(421,851279847053607069),(426,9298023808193998979227),(431,122105418783589787358388268),(437,38085074315869460290191404),(438,869299743725289634),(440,136904701575337),(443,105015642783906),(445,67102467358087024095707278),(464,14093884496541143916583),(465,32039855016569794759639046),(468,450414391649951750),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(481,11953940565911115702276),(486,116561924366468),(487,125358017388676),(492,812187197062818173496804802585),(496,117661570228358),(497,126457663250566),(498,846853755896435892686703214612),(504,136905708208321),(509,15053020595190753755202),(511,138554371514557),(513,932334193106534532),(515,1040433780048076967),(516,815247201408401565),(517,119860593524899),(521,15385147574503101579341),(524,128452353245149422426816524),(532,1139547057314668608),(536,1657384043480211527),(537,7464233775313929060768864492978204),(538,1657384043480211504),(540,8276168942867201469388755357417534),(543,227057674674255),(544,128452427041132916653998094),(546,1153042465383112864),(574,1044931881915957381),(575,981902380739747986),(578,1544748417559986184),(582,140750441922748),(586,537330359618613449152261136518),(600,999917878962077846),(602,9187514495383337353363),(603,1139547607003373620),(604,9076798001593164685478),(618,1531276106215890964),(620,126941712488478997090025498),(621,138555311235258),(622,36875853429412795251048468),(623,1896066026362781764),(624,1261025489527685137),(634,262471399174598936929398964252),(636,1873531533537984534),(642,1153060607526084765),(655,4612140928723358720008),(681,27112800355),(683,9335097462319832473769),(692,1121523315305160758),(695,128106796458149),(700,118758598451335),(704,125358822826131),(706,14942159953224739758086),(721,9298226493818341236872),(722,74357129233564150579642518),(723,1391648023146627120),(724,138555311210682),(728,269902968825080357342314709038),(732,13429788191944442880044),(737,130307430383788),(738,138554371571884),(744,16040706222),(746,9076798003793396162710),(752,1107986124788383891),(761,1909593318791725106),(779,7121289985950399873177),(780,1153058410315186389),(788,1711436585125814331),(794,74356059200793093166407842),(800,14020088505352482988085),(806,77380587633863378091712674),(816,63476925073653995944993503331922386950),(822,1751936540138848260),(823,815249400767201437),(824,1769950938648330244),(825,1787965337157812228),(826,11364045576467592421401),(827,1062178850868946647605405974547),(828,1823994134176776196),(829,1842008532686258180),(830,6937351691901245574968838457573383),(831,15385147558008749203476),(832,4612100396326377136148),(833,563005484933226532),(834,562996686222671901),(835,3547445),(836,1860016886029533206),(840,3318031),(841,3481873),(842,136349106053169),(843,1751958533056086060),(844,1769972931565568044),(846,15237433991081509568534),(848,19647332212727234408218646),(851,3449113),(853,3514649),(854,3547417),(855,3219739),(857,3318043),(858,3350811),(859,4612140928723358785553),(860,3514653),(861,3547421),(866,3318049),(867,3350817),(869,3252517),(871,3350821),(873,3252519),(875,115465993148859566548385839),(876,2515281262251981745013338680082460),(877,14499618272979467206722),(878,1783483730447679532),(879,14794766178158820032578),(880,1819512527466643500),(881,1842030525603495980),(882,14942340130748496445506),(885,18135842874288826065534996),(886,549700692219197857197966205078),(889,115154169283443240294711316),(890,3121461),(892,3449143),(895,3547447),(896,129661279064764051601522700),(897,123314344715807602564980802),(900,32644834507279763912695890),(906,3547457),(907,16913375373),(908,3252549),(913,3023177),(914,3481929),(915,3514697),(917,1724939137671037008),(918,124826092304153396034289690),(919,14610298737421724516418),(920,257522057164172478927826354196),(921,26643038307),(922,27381235811),(923,3318109),(924,1878068121400131634),(925,1945622115810689074),(926,1927607717301207090),(928,1153058409308528856),(929,9076816018191838306482),(931,911155303937126173494917251076),(933,3468402264857574031380),(935,3449175),(937,3514711),(939,80273342496875),(940,92368775725188),(941,1026900988382969956),(942,32040224014508261408079938),(943,307041169708493860410606764060),(944,954843394345042004),(946,38085074455495893286748226),(947,37782769240638638900527172),(948,864771401797632064),(949,1134987379439861884),(950,119860593524862),(951,963850593599782998),(952,819735405523927094),(953,126453636186244),(955,3416421),(956,3449189),(957,3481957),(961,684627416702812184),(965,3481969),(966,810728206269186100),(969,1860053722890649650),(970,26297272829391227653955609),(971,1040435979809554582),(972,51177427936563469212387987540404125700),(973,1026920232789541001),(974,136354073264332),(975,13577299091388610510857),(976,8560329705973257527462),(977,8560329705973257527465),(979,1481701871268839432),(980,309517956961044677848063229998),(985,3137893),(986,115759333124481663594061846),(993,5756032705080064180249),(994,9187347844052095877277),(999,1153058409375654104),(1000,9445872513899271258316),(1006,1139548160517439645),(1010,135804451750101),(1016,186922681524277),(1017,1153060608130351317),(1026,12148048019),(1031,8560329682331811217544),(1032,8560329677933764706449),(1041,9445872495206566863053),(1043,1387212592636117028),(1045,16577372324),(1046,2150158272886700134584116373004294),(1047,1657393389127606289),(1048,119998505593084561080893444),(1049,9076798002144061571207),(1050,125352781979717),(1051,9224493560170953719986),(1053,112710479200401),(1055,127005875388591),(1057,14497276057),(1059,19647332235236435579551764),(1060,100617462030469),(1061,810733703222796349),(1062,15053034108739421585474),(1064,138003474981060),(1065,7859263343234412232836),(1066,71939646596776409890603142),(1067,1117005970977038491),(1072,824251101054427268),(1078,9076622340864583655447),(1085,38386863152510234679238678),(1095,136904768684215),(1096,38388006841633956350369812),(1106,77378373745326065200660625),(1113,136349105725449),(1115,118757793144982),(1116,77380587377132908953485472),(1117,911200342696493439754925899824),(1118,1139516820879065233),(1119,15385134050509878386741),(1120,9482765992151152500900),(1122,9150346256868162322578),(1123,11806208975238779346969),(1124,68916889132202542184530077),(1126,136349240836228),(1128,12544240884268098887705),(1130,633900261706276086064218374296),(1135,981901280825409620),(1151,1387207095547764772),(1156,135802303979684),(1159,136903963369685),(1163,626473226892776360596723966005),(1164,136354073288849),(1165,1720444885033271358),(1166,1540282755446382614),(1167,779213455983091866),(1168,114860497212369227316109380),(1169,1720444882952806462),(1170,30225580658762184805892100),(1171,33249445004552116728627268),(1172,108313439240333),(1173,11363577188362718978073),(1174,11363577188362450542617),(1175,70126147164364328347664516),(1176,3383639),(1177,257517825333517032812936634376),(1178,3383607),(1179,18740379584583234373206036),(1180,25691961310803128658108438),(1181,3416445),(1182,27808430103891370167140360),(1183,1071984270166614182),(1184,10330568524683647590420),(1185,26297272838392927807021076),(1186,1265563178176757782),(1187,28412966863725374375903249),(1188,38388006882169101775986713),(1189,918843738142515350),(1190,68916741472670013709123684),(1191,15384967400829514850324),(1192,1396149973036736534),(1193,1531274456680013844),(1194,3383679),(1195,954847243776589908),(1196,11363464594523139842073),(1197,11363568183911840456729),(1198,141303955292224),(1199,139104933036185),(1200,106115691282594),(1201,92919471218823),(1202,16644317248),(1203,136904768495769),(1204,945879281988109298831693619220),(1205,12950091770787864870978),(1206,1121518367436087431),(1207,3121509),(1208,1855543526596149296),(1209,1400652473018236948),(1210,3416405),(1211,2629941),(1212,1720444885033402462),(1213,3449173),(1214,1535756613347213332),(1215,136904768675993),(1216,115465033918161135642271766),(1217,292768062317445137),(1218,1720444885033402430),(1219,14093884496543291547703),(1220,14093884498192558989367),(1221,3137857),(1222,38387453479834795660148768),(1223,136349710737540),(1224,16577429685),(1225,869296994543542434),(1226,972894629648474259),(1227,11363577185613537116185),(1228,85839452097665674579779604),(1229,262470492037476332793191841836),(1230,136904768684247),(1231,100617059377302),(1232,140754200232119),(1233,12617949331),(1234,1153060607593291957),(1235,14765711573),(1236,28412966877236173258014740),(1237,77380587498732848208527522),(1238,1139529467276443805),(1239,12617965749),(1240,105015844151461),(1241,3416373),(1242,1031445275444158597),(1243,2793781),(1244,25692699239113973116993556),(1245,5192923313020897742621741643612228),(1246,257522057164249056065618214932),(1247,959367336481177747),(1248,115461003124883),(1249,945856537599066259),(1250,8781695141206178586793),(1251,136902151168153),(1252,1535784652101591057),(1253,3514709),(1254,77378373745318368619266201),(1255,1117010918041362486),(1256,121509860581523),(1257,1153060607593250925),(1258,972863841443692680),(1259,999917878492004445),(1260,116010759012502),(1261,12617998517),(1262,38388006954236044078727216),(1263,812166045215010045213979230276),(1264,115465033918152339079282710),(1265,972883632921452680),(1266,118208439959606),(1267,77380587633862830148223129),(1268,38385793119740276106379296),(1269,1391681012522254396),(1270,37783433282875301464145940),(1271,1445688469291941908),(1272,1873556825594003504),(1273,3121463),(1274,314474552304843223513463930918),(1275,11437553318590417354790),(1276,3121473),(1277,38388006873149807557795872),(1278,881516070650823149021578166292),(1279,1026919676791791668),(1280,1400688211777126460),(1281,1387154318989631508),(1282,3137879),(1283,136904768807128),(1284,3449161),(1285,3137847),(1286,38387896201690914952200230),(1287,869296994543485073),(1288,9298203974172413624516),(1289,563017029335293981),(1290,7674633757517434462344),(1291,1724948484660625468),(1292,1855551774141546556),(1293,76170886956420413016080517),(1294,1387141674270367780),(1295,31435281412781740535119879),(1296,12282405028),(1297,2793801),(1298,139102919516317),(1299,11806488200064608370720),(1300,9335097462319832735908),(1301,12148162621),(1302,1396149973036736550),(1303,3023169),(1304,1139514621251829917),(1305,1107986125795115158),(1306,9224412492627606724791),(1307,1400667318371532822),(1308,1400671166997872710),(1309,75262642858011976906588310),(1310,11437553318590417379366),(1311,140754200363239),(1312,1711437685778513980),(1313,1026926273861558336),(1314,9445602264932790042685),(1315,2435177404754204631044),(1316,1540282755446382662),(1317,19647332235247982129479712),(1318,19647332235247982129446932),(1319,12544200349122673680409),(1320,37783433354935644885319712),(1321,37783433354935644281241632),(1322,28412966863738020437475350),(1323,1711436586065338413),(1324,9076838537839242788999),(1325,7748821399743546596138857521463356),(1326,1153027619291414685),(1327,14497013913),(1328,1531279404817883218),(1329,810733705034899477),(1330,3121493),(1331,4706086072895540145821421006397460),(1332,4612100396326712680473),(1333,14647012062339038109700),(1334,103366375415972),(1335,981897982156111924),(1336,8117414171977224265868),(1337,1396163717401862163),(1338,26297272829385728552280084),(1339,37783433354950489835978772),(1340,940942028867007175288410374204),(1341,869298644079460514),(1342,563000535318634528),(1343,1477236208819634246),(1344,9224371956933029675165),(1345,2531609),(1346,609136625549358419929361334407),(1347,12148162733),(1348,11363577184513824161817),(1349,2695449),(1350,8117414157133615865989),(1351,31435023095294520595759112),(1352,9224227824150620029085),(1353,92368640614409),(1354,9335097462319832473764),(1355,1720444882952634419),(1356,136354408906956),(1357,2810165),(1358,26297162157928486757777430),(1359,26297162157928486959104025),(1360,27808430166941764950343700),(1361,45640344274212864353574932),(1362,1265562078530912276),(1363,567612091668704335176004077678471114014726),(1364,1040437078246555702),(1365,8560320698774472663204),(1366,19647258394216945212882952),(1367,19647258394216945212899348),(1368,1261025489527668741),(1369,118761551708253),(1370,8560320698775009263749),(1371,1540278906014556182),(1372,10330415389651463372805),(1373,136904768676053),(1374,117661570228391),(1375,990895282853224595),(1376,62870636653085369849487502),(1377,15790975927630359339028),(1378,1121531562716471449),(1379,76170886956420412948971652),(1380,136904701681880),(1381,62870046267194771252543621),(1382,990912327162527901),(1383,1711436586065633372),(1384,122060220833975),(1385,1878069770868924493),(1386,1711436586065240109),(1387,11806208975238779371537),(1388,122406949266701350246432772),(1389,140754200363161),(1390,1044961022799618212),(1391,136905708339353),(1392,120960776314949),(1393,140754200355032),(1394,37782916814591228576940092),(1395,11806479192864883712025),(1396,140754200477909),(1397,20605184120176181888823585622546989084),(1398,1153027619626958993),(1399,4612235505416387600413),(1400,262470492295739758674184388614),(1401,1878056575655624724),(1402,1477237857079926792),(1403,8781695141208258961583),(1404,1914087021606387720),(1405,136905708183745),(1406,1121523316177813670),(1407,1062255322732092060519150829588),(1408,16711868609),(1409,4612235513112969052196),(1410,9076770979996205965510),(1411,1108005919353659590),(1412,16644022395),(1413,4685941416917597806600),(1414,869298643609600157),(1415,102767107247278954608328724),(1416,38388006841633956014825492),(1417,38388006841633956014825497),(1418,9445602257236074447005),(1419,257515709270439689015296950280),(1420,1107994922022486151),(1421,12617949221),(1422,16040648878),(1423,9224227824150620070045),(1424,38385793119740276307787798),(1425,7969808689242353901701),(1426,77378373722804218773110941),(1427,37783433354946641343717405),(1428,309521885785468468857410125844),(1429,10367556615365907218468),(1430,1153060607727698077),(1431,7748489605220487460358430080843838),(1432,1153040265822601311),(1433,1153040266292756640),(1434,9445719372819370082461),(1435,1711436586065633340),(1436,9076870067985174544455),(1437,107598382910851809831845897),(1438,4686036000206689370148),(1439,9445602261084029599901),(1440,1153060607593250997),(1441,1153058409173917865),(1442,9076843046387409543207),(1443,14161453220),(1444,1540347076876484630),(1445,1396149973036507155),(1446,103366240837765),(1447,66497856838297223435649181),(1448,126458200227923),(1449,9076843046387410083975),(1450,9445872482560035274912),(1451,38388006945228844220153904),(1452,8560320698771720708229),(1453,636364051456599911014700556424),(1454,172884213733421723996003864945103903039510),(1455,1477288986652835848),(1456,1477237856945709064),(1457,15235195044),(1458,1153027618216861757),(1459,1040432131183132807),(1460,702630819491717205),(1461,8191210148874247389329),(1462,9298023808193663434908),(1463,125906229543045),(1464,136899735003286),(1465,136903694753975),(1466,1040435979809628310),(1467,1157546614765854856),(1468,999899734335553686),(1469,136343804436535),(1470,887303695062114436),(1471,1416267478904474736522498512206264220466454551),(1472,38388006850642804537008153),(1473,1153027619291496610),(1474,11474266673745844420628),(1475,139102718173394),(1476,1139516821281816738),(1477,12544348966810663952413),(1478,7748489604918071411913246125047870),(1479,972894631594369157),(1480,9113664467040757555333),(1481,106115154362518),(1482,38388006850642805812371511),(1483,1135033560404074557),(1484,16711606425),(1485,1135032458745126981),(1486,140754200363191),(1487,9445872502353392214173),(1488,1139542110049312935),(1489,115464222261428487545389103),(1490,11602029736067659083385934140875356967766721724422),(1491,77379812613877415105822880),(1492,208924121587772),(1493,1711437685778587708),(1494,114857251049340193007632444),(1495,68916889244808477129572509),(1496,37782326446705681365180436),(1497,170161456337597891742584572389609395626006),(1498,136353871487108),(1499,1720444884831576111),(1500,9445872501803636400285),(1501,940942028867007175288410570820),(1504,1396170314471628822),(1505,7221399462647875081333182659067932),(1506,9445872497403912167588),(1507,210015244607582),(1508,1441255788969967648),(1509,74357461157846294518423702),(1510,999917878962077719),(1511,9076766462650871070886),(1512,1603340298196131908),(1513,1720444884026376251),(1514,1531292599561445461),(1516,76473265944715673285705885),(1518,1860056473280430142),(1519,14056905430107817787460),(1520,12617996332616565071891),(1521,1026939476592181380),(1522,77380587534779238151618717),(1523,100617461145637),(1524,1026940575633998021),(1525,8412697201091874013390),(1526,609136625549358428175966994566),(1527,69823657410009289765077124),(1528,8117490733720645378193),(1529,7674638264415596716172),(1530,6493974569610130817159),(1531,16040730798),(1532,1261025489527685127),(1533,12544348966810663755801),(1534,13134644787616005505101),(1535,120960776315027),(1536,1603338648727216205),(1537,11438305431822815879174),(1538,972895727750684819),(1539,7674638256168252850309),(1540,1117012568382750917),(1542,881501563393400308432514744324),(1543,14020088513050138124341),(1545,515044718053547161499015979150),(1546,1040432131183288470),(1547,1724945734069534770),(1548,139104933036248),(1549,139104932520089),(1550,139102718173380),(1551,68916741526723105849082009),(1552,1535760461839351828),(1553,40878466961410820929162956796408889494),(1554,1044961020786016365),(1555,1139547611432943809),(1556,117110941622408),(1557,6752265019837868286089),(1558,1049447026616762533),(1559,118757994471559),(1560,118761685516441),(1562,120960977641668),(1563,1121526065091354820),(1564,140754200355045),(1565,1720444882952806479),(1566,56826646987983072070380302455355416580),(1567,1477237856945774609),(1568,136903761657940),(1569,1035925232349929606),(1571,1153060608667197628),(1572,267426484283635822124312592404),(1573,32644834507279763442909204),(1574,12617964804669589348377),(1575,9224480049372071608498),(1576,1387141674270367764),(1577,1720444884026613847),(1578,9187478468785409106080),(1579,314474552046588806481530036249),(1580,26297272838392927807053849),(1581,972870438983245957),(1582,120960574963865),(1585,25692699239116721896177684),(1586,9445723876418326667424),(1587,999883789739106446),(1589,11363577191111095369757),(1590,9445872506202152771741),(1591,66498484090639526938230929),(1592,11437553318590417354774),(1593,2576128491667288936085707345477676),(1594,9335178530960543547549),(1595,1121522215793647785),(1596,1544768760739938326),(1598,11437553318590417379350),(1599,93696436884977388666396697),(1601,138554371571901),(1604,1387207095547764756),(1605,86321931665544),(1606,125906363785385),(1607,84628017489329076144701465),(1608,37783433323410447493726256),(1609,119860794368133),(1610,16040706225),(1612,1040435979809603750),(1613,71939646596776409689276550),(1614,2576128490155799620174094440783916),(1615,15089819494550180372486),(1616,71335183677961894102401192),(1617,1040457421293019305),(1618,136904835407972),(1621,8560068465856640852101),(1622,3969679664935341329451999059053977205614166060),(1623,1031430430090764457),(1624,1391662868097286164),(1625,2435177404754204606468),(1626,9335097462319832539309),(1627,11474446838077608960055),(1630,10330307299411780313096),(1632,131406002446470),(1633,616568497025439369822693802118),(1634,824251651280019591),(1635,118761551708317),(1636,4990047236500344315675665480597638),(1637,8560320698774741164228),(1638,120960776314963),(1639,136905708339413),(1640,262463237744553761983627837444),(1641,1107989974488637606),(1642,1121523315305275561),(1643,74357719601440899416244374),(1644,1040457420286312617),(1645,1724914395572043808),(1646,1153058409374793782),(1647,14093884489945752133694),(1648,139104933036247),(1649,16712130686),(1650,28412966877248818111520788),(1652,262470492037476332790507159556),(1653,1153060608667254963),(1654,562997787881807901),(1655,1067474069577007261),(1656,1121531562515169449),(1657,6247229765882061438279230744051718),(1658,247617931981227830882779701269),(1659,864795044384989340),(1660,15089819494548301324294),(1661,11437373172956055117849),(1662,1071983720276615337),(1663,117661570228361),(1664,9076870068535266394247),(1665,126457663250599),(1666,7121294490099581730973),(1667,609138438938087858917432672390),(1671,15237433991081509568537),(1673,15386372553602752987186),(1674,99517749035069),(1675,9445732881968514990237),(1676,1121515618052923526),(1677,1387199398966370354),(1678,267426484283635823224025423897),(1679,1387199398966370324),(1681,68916889258320926755881092),(1682,15384967400829514850329),(1684,37783433354955438108090450),(1685,1531279404348096532),(1686,12544240881519320014873),(1687,1387212592636117012),(1688,10330424396850718212115),(1689,15385039467769401614361),(1690,117110270566547),(1691,115465033918152339079438415),(1692,1711436585126060123),(1693,15089828501747556081668),(1694,1711436585125765173),(1695,1441220604597878829),(1696,1328620168083259436),(1697,32038563591344653896835078),(1698,124826092322162294972129317),(1699,1477237858758156356),(1700,3910970977696532979718),(1701,14905541226988472623148),(1702,15385147574503235821645),(1703,139104060186781),(1704,1396207697866973206),(1705,761196308224721029),(1706,119989097627488584571437060),(1707,116561924366473),(1708,4706083583113257583045430704406660),(1709,8195039304452742415694799407947820),(1710,1531279404482338836),(1711,9335079421529151504541),(1713,3791296842547986086240167315699566371089301508),(1714,14093884496544365289527),(1715,123615875171909663994355733),(1716,2150158273491163044394182490865668),(1718,11363649248705133256724),(1719,262470492369558261266127536146),(1720,6715425574331791884309),(1721,74357498236005667501957255),(1722,9076667379610442629270),(1723,9445602262733498425506),(1724,227056332455986),(1725,77380587377125211902312601),(1727,1720444882952634415),(1729,7305658333200229924999),(1731,262473515126851682402793218114),(1732,119688268305299409180672066),(1733,139103052849180),(1734,76473302878739515617616004),(1736,2150170653798250262905154383044652),(1739,544751954966973244472474992797),(1740,477901681024119832446565064859),(1741,119860593524904),(1742,12617964804666367746055),(1743,1387176309222187044),(1744,3911160158018880258092),(1745,1040457421158686884),(1746,14905446628856040955950),(1747,756690507694350397),(1749,1540278906819624967),(1750,1540278906819895303),(1751,1482915),(1752,77380587633862830282473629),(1753,8412526029114077519893),(1755,79791502391984684257034244),(1756,972870438983245969),(1757,13134644787616005259300),(1758,1040457421158785193),(1759,311998672742916423160309596226),(1760,810736453813968917),(1761,42041297915283468525894343825541890181),(1762,6494042131851214160008),(1764,10773348934746531733508),(1765,500916249291749022644785462703051310899228),(1766,783720904035377307),(1767,76472675441733133845897361),(1769,465562772287832854860998648845845125038098),(1770,42041825401551738299404656301013442710),(1771,93702597984902519279960070),(1772,9445872506202152607909),(1773,11363649248705133297709),(1774,2028411816040262799992341643018246),(1775,17614319690375003757757909580850020358),(1777,76472675441738631538278557),(1778,161632437460998),(1779,1012738318503120915944402206724),(1781,1139516820879122594),(1783,1139516819939541145),(1786,56494339979131811446129343966883233798),(1787,12101532537847171039300),(1788,1720444884831682607),(1789,8191345248616529993875),(1790,12101532525202182955015),(1791,824253300950188185),(1793,1035928530951569472),(1794,11363685274753373192237),(1796,13577375654783513657391),(1797,2535563671855448907461402336337926),(1798,56494725384528362084999568864028565510),(1799,15386422093198654062642),(1800,32038895686787773938122796),(1801,1315106070867517444),(1802,7748648080280028675760707540000774),(1803,21103644603739338064692769609220243462),(1805,8597155608787969900697),(1808,136351724003460),(1814,9076843046387410387110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711032,get4 s2711032 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711032 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1c25484311ac5 0x1df43bb89311396 0x159406c80eb0eea 0x13b45d985e71892) (w 0x16b423583b915ca 0x24742188dbe95cb 0x1bbc498878b0952 0x1d925d9c2cb0dd2)) (q (w 0x1e2c254891d0862 0x11ac3d287ad1262 0x303c2f58bb2977b 0x394192846b177a) (w 0x6453484e709da 0xfec2e685de9767 0x76c3cc8d3b051e 0x1bcc343878b03ba))) (q (q (w 0x173607d87b10f5a 0x2b922efc37d0cd5 0x640d6813b01e6 0xc9409182bf0996) (w 0xa3c7044bbf8032 0x266c1eb84a497af 0xab45eb879918e6 0x16c09743d78596)) (q (w 0x1a94605c0fb17b7 0x11ac1dc8d33174a 0x2fc1ea8dfc9823 0xee457280d716fe) (w 0x25ec3f88a0908d6 0xc9459b80e50f56 0x640728803017f 0x200c2e68bbc9867)))) (q (q (q (w 0x35b427383c107ae 0x30cc53b8b290916 0x24c44bd878b0fe2 0x1e943d587ad0d0e) (w 0xc942358b370f62 0x31222e6c0190b5a 0x189440180e5106a 0x2efc2d685cd0bce)) (q (w 0x2fa3f8c01908d6 0xf5a05fc0190c4a 0x1bcc6b684e703ba 0x1e2c05f86811652) (w 0x1e943d686871262 0x11ac3128b370f62 0x16b40648019064a 0x6b462d8102817f))) (q (q (w 0x2e6c24541038996 0xf5e16586f11396 0x39448a88cf1821 0x17ac1eb46f38032) (w 0x64072846b0de6 0x177c3f881031002 0x1bce2e3807487af 0xe04481865b0412)) (q (w 0x11ac254812d07a2 0xbc610482f0906b 0x1ab449889551069 0x240c3a4873f0b22) (w 0x3942358b9b0916 0x26f46a2873e906b 0x2f5c36e4b298916 0xb34162855f0ce6))))) (q (q (q (q (w 0x1d142f786870f16 0x2ca407b80fb0e92 0x11ac5cd88350916 0x20040728915119e) (w 0xc842ef87f10206 0x20d600c83d70632 0x12a414785cb0f3d 0x10fc3c5899b025e)) (q (w 0x1d142d786ad1262 0x122c62487490e7e 0x394467846b1736 0x179c08188010032) (w 0xfea3cfc9150c56 0x16bc21f8bbd9a76 0x1cc4624873f03ba 0x233c2358b9b0916))) (q (q (w 0x179c315879f01ca 0xc8418c88350bd6 0x40c400891507ae 0xf5e00c85df0fe2) (w 0x1e2c4968dcb0911 0x1bec0cb89b312ea 0x33ec49c887b0dee 0xf5c44f836101fa)) (q (w 0x11ac081880101ca 0x1fc448a88cf0032 0x41c3ad43d78bbe 0x6dc62d8b71185e) (w 0x3a46d988170996 0x316c4a641078582 0x224440b84cb036e 0x9440ba473188d6)))) (q (q (q (w 0xbd41bb81810106 0x1d6c661847d0c0a 0x82417881150236 0x23cc652860f1082) (w 0x29a4272875b8942 0x205c39887f9034e 0x6447d81071122 0x316c16f479f88d6)) (q (w 0x36cc5b889630996 0x174c60747f1834e 0x1ec432d8385106b 0x26cc34389550e1a) (w 0x205c3f882cb0dd2 0x225c15583611426 0x6419282c10f3e 0x33ea3cfc8fb0c4a))) (q (q (w 0x224607e87f1970a 0x1e7c47c48cf86c2 0x23121ebc5df07ae 0x30923cfc84f0506) (w 0x24ec6928c0f0766 0x1a1c68f8939864a 0x39419287550e9a 0x284e0cd87de929b)) (q (w 0x1b410d85e11199 0x1ce210dc137198a 0xed428d85190eba 0xb8c5ae887b0dee) (w 0xd8431282ab08d6 0x14e429982828bc3 0x69c427813b118a 0x24741e987648507)))))) (q (q (q (q (q (w 0x139c37489310952 0x11ac34082cb09da 0x39414187fe8ebb 0x1c5434382408ecb) (w 0x29042738af096bb 0x2d743a487b11c1a 0x178408080ff172a 0xaac192846b06c2)) (q (w 0x1aac4e583e49737 0x309637486f11262 0x8246614c33925a 0x317e3078555188b) (w 0x3186250811b0ff6 0x6c33d82af09b9 0x46c65183fb0ee6 0xf4c1ea8d87022a))) (q (q (w 0x15644a684a907a2 0x11ac0798625064a 0x29a427384ed01ca 0x12a2634c0190b26) (w 0x31a463dc3a5129a 0x11ac44784cb18c2 0x189407985930032 0x41462d877098c3)) (q (w 0x1dc60d384cb0216 0x15d42118cef0b89 0x22640eb85550aee 0x29a461284e505a2) (w 0x69c3b887ed1ae2 0x164c1608aef1016 0x3242f080f3064a 0x156400c862518c2)))) (q (q (q (w 0x1554482477181e6 0x16ac16881d70aea 0xc942c98bb3184a 0x317a5d9c01901ca) (w 0x200a630cca300a2 0x164c44784cb1766 0x2b225d9c8d301e6 0x200c4828c698996)) (q (w 0x2284155875d01ca 0xc943b888d31766 0x303a3aec0f30032 0xecc2d5848b14ca) (w 0x4ba3b8c5770aea 0x7c4a788d38d4a 0xbc43fd4bb3804e 0x2ece5d98ce89903))) (q (q (w 0xb441e983d5055e 0x13b427384a90596 0x394534894d184a 0xc942c9846b1902) (w 0xafa4a6c6250032 0x64235894d18f6 0x32024a6c6250b26 0xfda63dc01901ca)) (q (w 0x146c2ec812715e2 0x246c32d8385070e 0x1edc30282f706b2 0x24e43b8870d0e42) (w 0x1a04273862508d6 0x176607d80f7064a 0x73c0f383771475 0x6430785930bb2))))) (q (q (q (q (w 0x230a2eccc7b1902 0x17664a685d905e2 0x132c2ec82f11209 0x202a2ecc593111e) (w 0x3245cd8aef16e2 0x1a062ac80190c4a 0x22640eb85550ee1 0xc942358c2505a2)) (q (w 0x272c6fa49398c4a 0xb4437486f1087e 0x22642aa877103ae 0x139c49c80f701f6) (w 0x2e6c3f68d7114d2 0xc942ac82c108d6 0x1dc631280c90032 0x2d7464f87350e75))) (q (q (w 0x35c415583610202 0xc94160846b01b2 0x296a49cc6250192 0x26cc3d887bf0e1a) (w 0x40407f82cb16ba 0x189419282ab06c2 0x164c3408770929b 0x28ee07e8c328d03)) (q (w 0x2dc44018a5b81ca 0x228415586851042 0xc943ae85d90d02 0x17662ef83d70032) (w 0x128408d8c5f1205 0x41462d876a8d03 0x1d760d384cb0216 0x1d7440080e51709)))) (q (q (q (w 0x1bdc4d98c6b103e 0x227c155836105c6 0x245400c80f30d02 0x132c56489028d03) (w 0x1dae17889028ebb 0x233c44f46818d02 0x1d7440080e50d02 0x642ef85d9122a)) (q (w 0x82448043d787ae 0xb242af863a8bb3 0x177e4d9893b0e72 0xeb2340cb7f01ad) (w 0xec54e475d9632 0xb2a40fc3d5143e 0x2d743df48cf984a 0x2d760fd82e49633))) (q (q (w 0x2dfe57782831039 0x30ce6cb818102e5 0x81447b81ed0441 0xc5c1c88b0d15ca) (w 0x316c29c89011866 0xafc00c8aef103a 0x18940e0884f0246 0x244c4c7806d01e6)) (q (w 0x22c4489862516fe 0x316c3b44b7f8032 0x132c0d6810b020a 0xc5c61947698cd2) (w 0xee43b38ae509ca 0x1d9e079801908d6 0xc441eb876916fd 0x2402188c3d716fe))))))) (q (q (q (q (q (q (w 0x46c3b388f7039a 0x6f442788cb0942 0x244c3128aef103a 0xba44cb47698032) (w 0x2e14612858f05ca 0xba615580e511ee 0x4bc3718e0f0d49 0xd945bfc367065a)) (q (w 0xba467d892d00ae 0x24043b38b85184a 0x11ac3b4889d0556 0x39442788cb01e6) (w 0x2bbc40e81bd0ffe 0x1d9e00c89130c4a 0x22c23b4c6ff19f5 0x1d9e18883d70ece))) (q (q (w 0x3122619c5911159 0x290c2a88c7b8b5a 0x2aa462f8cc31156 0xb7408d860f115a) (w 0x33ea554c46b0942 0x139c37f843f193a 0xcb43a4873f09da 0x2b945878a7718bf)) (q (w 0x228c23585590b5a 0x5da451c62501ca 0x75c2ba8b0f8e2e 0x24b44cb8539062e) (w 0x3094640cac90aaa 0x223445688a31156 0x20340d38c331552 0x22d431280e515de)))) (q (q (q (w 0xf5c00c80f30fde 0x139c4cd4aa98cd2 0x2aa43b34c8589da 0x317c24547678622) (w 0x16b41dc8ae514ee 0x2aa631280e508d6 0x1cd402b873911a5 0xcb40eb86e3044a)) (q (w 0x265c1b2836703f6 0x163c67d82e5125a 0x2aa447b8b85184a 0x232c072846b1202) (w 0x234e00c82ab0c4a 0x326a572c5d91725 0x86429480450ba2 0xba42c7818d0312))) (q (q (w 0x240447b8d99062a 0x264c14b8391071e 0x3f44698aa9053a 0x20740de8ae5113a) (w 0x213c465801915de 0x2c4a022c9130c4a 0x9c0884219865e 0x44634b86c903c2)) (q (w 0x11645880450ffd 0xc5633482f11159 0x22ac6128c811159 0x69c07288a31866) (w 0x22d42358219101a 0x3f400c83d70cd2 0x19a43f78315111a 0xc443b383d7008a))))) (q (q (q (q (w 0x1144ae8910808b 0x9a41b5404587ae 0xc5636286e08623 0xdae4c9838f19a5) (w 0x24021ebccd91201 0x19c46682bd182a 0x6dc34bcd53026e 0x18940868aef103a)) (q (w 0x1bda3b3c0191222 0x11ac2f082e30bbe 0xd841558625064a 0x11ac3408b9a8bbf) (w 0x22742ef8625064a 0x6448888cb0ece 0x178645887ff1226 0x66c03082931559))) (q (q (w 0x11943b3c7df0d03 0x152422285230f3a 0x2b9609184cd0a9e 0x3364589c37905f9) (w 0x69c5724b938412 0x1394278881d1737 0x114250848114d2 0x17840728911064a)) (q (w 0x20722f0c0191162 0x18944278aef14ba 0x207419a89cc98bf 0x189462f8aef1326) (w 0x1ffc48981c1109e 0x6402289110bc2 0xb8c0308b7e98bf 0x2e1417f87df125a)))) (q (q (q (w 0x2aa44c982a3184a 0x213c465846b11a6 0x64155862501ca 0x207459f889d01fa) (w 0x213c23589130432 0x178448880450032 0x43444e42ff98be 0x46c3078c448bc3)) (q (w 0x2cfe12a88ac91a7 0x1fc251dc3251475 0x164c5ce47f186c2 0x200c31285cc96ff) (w 0x41c3984c45977e 0x6462287f911f6 0x41c5cc87ee820f 0x1cc62c88620820f))) (q (q (w 0x11417f8b7f020d 0x32941dc8c7a820f 0x18845df8ca49733 0x2efe17f80450996) (w 0x1fb42ef80bf1271 0x24e615f80191006 0x24e42ef80bf1299 0x645df88030fda)) (q (w 0x30cc31040bf857e 0x41c05f87ef0996 0x200205fc2ff008a 0xbfc05f81078206) (w 0x17342f38c48817f 0x173623585ad0772 0x173440b81a70eb5 0x48c5348ced09ca)))))) (q (q (q (q (q (w 0x318a2e6c01901ca 0x16b41dc8c490bde 0xbfc5bf85cc8bbf 0x11459f80bf008a) (w 0x11ac2ef45cd85fe 0x177e00c832501ca 0x225c2c987711141 0xc9409182ff14b6)) (q (w 0x228a2efc5df0032 0x177c44688b501fa 0x1d6e00c85cd017e 0x33ec17282690221) (w 0x2e1418f832d132e 0x3f43ad8a5b184a 0x17342ef888d0556 0x6405f80e508d6))) (q (q (w 0x318c2f58c10817f 0x240a088c0e508d6 0xe043b445cd84aa 0x296c2458a750e92) (w 0x177e072846b0772 0xbfc02280bf0b99 0x1d6e2c9861a817f 0xc46172832d0621)) (q (w 0x1da602285cd05fd 0x20644e68d0514b9 0x21142358625164e 0x1fec0e085ad120a) (w 0x2fc022801904aa 0x1f1440c477185fe 0x2062451c255108a 0x2aa4482493984aa)))) (q (q (q (w 0x2c9c451889901fa 0x2e6446185ad0bce 0x2fc3b880e508d6 0xbfc2c88019008a) (w 0xcd41b783989147 0x253623e81f8866b 0xe7411a827d174e 0x6f419a8993162a)) (q (w 0x86449c427d8582 0x24b213ec46b04fa 0xaac07e8cfb0622 0x22843a486870dfe) (w 0x64072846b0916 0xcd63058cc28623 0x440e881d5108a 0x228c5ce831104fa))) (q (q (w 0xdf402284a10772 0x1dc42ac82ff017e 0x259c3fd427d8032 0x2fc13e8ca504aa) (w 0x1882188c04505fe 0x86440b47718b26 0x866420846b0f8a 0xb8c18b83590919)) (q (w 0xaac07e8b8514b6 0x39410c88970f8b 0x9543e288988433 0x2fc022821916fe) (w 0xc44072827d05fe 0x95448240bf8032 0xbfc02280bf0433 0x6b410d40458ed2))))) (q (q (q (q (w 0x15642ca8613021a 0x3a43b2881c817f 0x24fc58e87a28437 0x37fc60a82350c0a) (w 0x213c08685d91202 0xbfe1e886f284fb 0x2fe3ff80bf04f9 0x20742198dc30d29)) (q (w 0x25d43c58c6b14c2 0xb8c37b86fb1366 0x3cc4c7813510f6 0x232c022863708d6) (w 0x6b41b082ab109e 0x22c1c5427d8032 0xa3c2e586bd0117 0x29cc6d68cb30cda))) (q (q (w 0x1bfc498878b147a 0x1cfc3a283230e2a 0x122c63181dd0e92 0xaac1dc846b1372) (w 0x9f462d431186c2 0x86c40e898f0a22 0x199c45881ad01d2 0xc4402289130032)) (q (w 0x6433389131162 0x22743ff88cb008a 0x2de41eb40bf817e 0x336414282f284fb) (w 0x1656480820919fa 0xa9a34ac7ff021a 0x89c1158a95040a 0x24046e185550b1e)))) (q (q (q (w 0x1bdc4d98c6b103a 0x263c09a82e303da 0x22c4155884f01e6 0x249400f83f2826b) (w 0x318c3a283210e4a 0xa9e15589b90916 0x24c41fd8a731bcd 0x1ba41dd83b5126a)) (q (w 0x20741918c6b18c6 0x11ac28d85190506 0x86c1b082ab1196 0x25543688e148507) (w 0xeec3748671126a 0xd8415589b9059a 0xf3400488c48d7b 0x1af40eb85771452))) (q (q (w 0xa0c43d810101fe 0x86c48085550b1e 0x23dc465846b0902 0x199c45881ad06c2) (w 0x316a10dc019008a 0x31ac40e8511026a 0x263c17186f71366 0xd840d6821b01e6)) (q (w 0x23dc02286671162 0xfd209ac0190556 0x4d43ff421b8076 0x2fc47b8695113a) (w 0x11741fd40bf9226 0x172c0454135993e 0x32cc38a878b051e 0x261c50687bf0f76)))))))) (q (q (q (q (q (q (q (w 0x22e33986c106c2 0xa0e37b87b71c29 0x16e420786550bb9 0xfec24383210e72) (w 0x35bc1208cf50f02 0x1c2c6d684a9193e 0x1bf449a878b0ea6 0x18dc23582e30df6)) (q (w 0x146c1b082ab008a 0x3644ba89b30a32 0x1c8c2ee45b98032 0x1054207865507da) (w 0x1cd41fd84870e72 0x4042518c9f15e2 0x146c155846b0b72 0x6406c89750a32))) (q (q (w 0x12241da875e8b73 0x25d42dc86958916 0x146c022863708d6 0x4d415346f38a32) (w 0x36b42518af107da 0x1c843a682e314e6 0x146c28c86f30dee 0xd8400c82ab08d6)) (q (w 0x1eec3c58262826b 0xd8451e8e151966 0x1792131c6710da2 0x1c943c583f71b6e) (w 0x105420782630df6 0xaac55383fb090e 0x19b43458c9f12ea 0x28e413142a781d6)))) (q (q (q (w 0x11ac153845b07a6 0xd8443d80ff0202 0x18ac141801901d6 0x3ac338808b0da2) (w 0x3fc08080190556 0x86a131c36110f6 0xf543a88a9d0e4a 0xc840f0421b9b5a)) (q (w 0x1222141c2cb059a 0x25d4635848b15d6 0xefc6ef42a79366 0x122436c84a88de7) (w 0x25d43a98c6b0916 0xb8c37b86fd1366 0x179236cc2ab08d6 0x31e448e47238f16))) (q (q (w 0x1d9633388b08ea3 0x17942f185cb0b61 0x29fc251812d0706 0x14440d3854708b2) (w 0x207435687250f16 0xc8c18c87490e8a 0x13341dc81110916 0x232c23584a10902)) (q (w 0x1d9428b80e50246 0x146428d8019017e 0x2e923b4c0451226 0x1e062f785eb1652) (w 0x2f5a3e2c2af0de6 0x19cc1fd86dd0b5e 0xc6434382c50cf6 0x122c63187490642))))) (q (q (q (q (w 0x367409746f38de6 0x210607d86a50e9a 0xf44451cca31201 0x1a5249cc4a9118b) (w 0x227449c874d12ea 0x232c31b846b026a 0x6405f876501ca 0x11448985190a36)) (q (w 0x2eca34ac76911ee 0x58c16882af09de 0x232c0ac832318d6 0x309434a80e50246) (w 0x2fc3b280e508d6 0x244c28c851b0032 0x19e46a54695808a 0xb2c6ee8a88939b))) (q (q (w 0x17c5de4a0d81ca 0x1c941f683f308ba 0x11ac578848b0e8a 0x184c5c94a3981ee) (w 0x1a542518a3894ff 0x6405f80e51196 0x1a5648985190a36 0x1b3c1688dc9155d)) (q (w 0x5ac1fd8323032e 0x25d424584890822 0x407d8841184a 0x146c28c87690d2a) (w 0x232c31b846b1226 0x2fc022876501ca 0x1cdc6ad46958032 0x1d960b584f70b92)))) (q (q (q (w 0x11ac48e8af30e99 0x2a2600c80e50ed3 0x1f1415387870de5 0x1c34148838c8de7) (w 0x31ac52689b31a96 0x1d8c27b8323032e 0x12241e08d3b0cf2 0x3dc072846b0916)) (q (w 0xdfc2f144f781f6 0x1e2c1658d3719be 0x1d14343893112aa 0xfe427b87490e7e) (w 0x3dc07d86f30b92 0x11431b80e51512 0x9ca1bfc46b0032 0x352c21d8201051e))) (q (q (w 0x1b446b684a50dc2 0x19c433c86870e9e 0x19641e087bf0f72 0xdfc2f582ad0f02) (w 0x18dc23586f30b92 0x3f400c80e5008a 0x80654480fb01ee 0x35b416289cd0cb9)) (q (w 0x1d2439f868712aa 0x3ec07b80e51a5a 0xee43c042738c56 0x2a2407d820104e6) (w 0x80600c80e508d6 0x1d942e4832112d1 0x1ef4245841102d6 0x1d343a9819712ea)))))) (q (q (q (q (q (w 0x24743a589a9184a 0x12920b5c0e508d6 0x122c39f8931118a 0x64072846b141a) (w 0x199c458820111ee 0x232c34a80451226 0x3f444e80fb01ee 0x272c6e94273817e)) (q (w 0x11ac37486f11262 0x24021bfc0e51196 0xdfc13982a914fe 0x3cc07e80f7113a) (w 0x23dc00c863702d6 0x244c33388b10402 0x232c05f8695008a 0x240467e889c82d7))) (q (q (w 0x18ac62989870b8e 0xf44451889c84e7 0x1d3c1f284a501fa 0x1edc3dc86ad12ea) (w 0x23dc0b582730f7e 0x199c48988b10402 0x394465804508d6 0x2fe34a8019017e)) (q (w 0x144428b810d0f3d 0xa4c590416b836e 0x2f0c1fb82c700c6 0x25d43bb872514c2) (w 0xd8417186f70df6 0x19b43b1868b1226 0x2274155821b193e 0x152c22c83b902d6)))) (q (q (q (w 0x3ac40e8511036e 0x6423580d901d2 0x2fc46580450c6e 0x1a5a10dc5170ffe) (w 0xdfe0d68273821a 0xb3e4de85ef059d 0x13e21bfc37f0ffd 0x146c28c8361054e)) (q (w 0x227448982ab08d6 0x18dc00c821b06fe 0x22c210dc8cb008a 0x1ffc42782a79bde) (w 0x244c3a38a3c86ff 0x1ca439386ff0f1e 0x227422c810107da 0x6dc0b583b90a96))) (q (q (w 0x3a4075881d0a22 0x128c28b88cb01b2 0x1f7c14f8dfe87cb 0x88414583890332) (w 0x207419182cf03ae 0x15c1ac854b0a22 0xfb41f982f308b2 0x1c5434387250bb2)) (q (w 0xee424587490e8a 0x3cc28b884f08d6 0x1ffc1bf83e50946 0x207428889de859f) (w 0x318c3a283230e4a 0xaac1dc83898916 0xf940d682cf113a 0x11ac1bf821b0946))))) (q (q (q (q (w 0x1ffc05f80450032 0x6dc139421b8a2e 0x31f444e80e9103a 0x244c48e87550dfe) (w 0x1da410d87ff0032 0xd245f242738436 0x704074881d0a22 0x11413982a6859f)) (q (w 0x98a139c7ff109e 0x2274131c01901d2 0x86c46589130d2e 0x3cc074881d036e) (w 0xdfe00c87ff04e6 0x641bf82cf1161 0x15643ff80bf008a 0x30543028b8c859f))) (q (q (w 0xbcc48083590c26 0x255425285d907a2 0xee4245873f1262 0xdfe079891308d6) (w 0x16ac62485e70cc1 0x255433886530da2 0x1cfc0ee83170dfe 0x122c4dc8c630e92)) (q (w 0x14441dc83610556 0x10e452443e59196 0xf0449889550cf6 0x31ac63186e9077e) (w 0x3fc1f2881d0646 0x227415583610202 0x64235891306fe 0x86c05f88cb008a)))) (q (q (q (w 0x11415382cf04e6 0xd7a10dc7ff109e 0x6ac6bd427386b6 0x31f42dc86f6859f) (w 0x2074465816b113a 0x1143ff821b01d2 0x1b620b5c9130032 0x244c1adc51906c2)) (q (w 0x232c31b85e106bf 0x227428b827c86ff 0x86c47b87ff035a 0x640b5837f06be) (w 0x1143ff88cb0c6e 0x2de41eb88f682d7 0x3cc44e81ad0a2e 0x3a409a891284fb))) (q (q (w 0x1ffc10d827d1196 0x244a1afc16b0032 0x272c26a8af10a36 0x19e436682830de2) (w 0x6b41af83890776 0x9f4155810101fe 0x11ac28b816b0946 0x1ffc05f88cb0032)) (q (w 0x1ffa0b5c0450436 0x165444e427d8bc2 0x2dec3a8427d84fa 0x232c131435f8556) (w 0x86c47b816b04fa 0x318c18b817686ff 0xe261e683b30062 0x163c0eb8a290aee))))))) (q (q (q (q (q (q (w 0x120448086bd0aaa 0x11447b88cb08d6 0x318a1dfc0190556 0x75c19185770766) (w 0x1af440e85550b1e 0x11ac1bf83bf1202 0x3fc08082ab1196 0x9f43ff835f035a)) (q (w 0x6410d88f702d6 0x3a46588c6a82d7 0xd7e2728511103a 0xaac1af816b1225) (w 0x23dc00c846b04fa 0x26aa0b5c0450436 0x5ac153421b852e 0x5ae3ff884f008a))) (q (q (w 0x145c13ec4cd1659 0x2fc153c4a10902 0x804022816b0246 0xdfe0b588cb1226) (w 0x24ac6a5828d0dc5 0x1aac4d987131ada 0x65c19180e50d4a 0x4cc02e8d3a851b)) (q (w 0xfec372828d025a 0xc8c072846b00f2 0x17628c851b032e 0x26435d899918cd) (w 0x12243ce80f30e92 0x139427f850d02c6 0x1743ef81b111aa 0x11ac25084810a2e)))) (q (q (q (w 0xc8c07281231196 0x244c100881d032e 0x6405f88cb008a 0x9f202ec16b06fe) (w 0xc5c5cd40798246 0x148c3ce85bb0ca6 0x128424080790a52 0x640b580e5017e)) (q (w 0x114288805d11ee 0x1a8c498893880f3 0x23dc072846b025a 0x28e20b1c81d032e) (w 0x128c07d80e51196 0x244c28d851902c6 0x5ac44e805d00f2 0x6c43ef41638032))) (q (q (w 0x12842408ae50d02 0x9f6072881d0646 0x5a400f82471249 0x1a1c35d813305a2) (w 0x139424487490d5a 0x26a407b80fb04fa 0x2fc465846b02c6 0x64191805d01ca)) (q (w 0x5ac03c881d032e 0x1e609182a680bb 0xe043aa86871259 0x394672891d0ea2) (w 0x323a0b1c0fd0556 0xaac0cb8c6b1506 0x207403c816284fb 0x2fc022805d04fa))))) (q (q (q (q (w 0x11202ec01902d6 0x174458884f1bd6 0x128424088d480f3 0xa360d985170246) (w 0x24b415183591489 0x1bfc34387df19f6 0x122440e8749032a 0xa3427285111542)) (q (w 0x3f4072846b0366 0xc041228330851b 0x24b44cb826902be 0x1d5437f868705ca) (w 0x339448e874b0ea2 0x227415580fd051a 0x2fc022863700f2 0x22c400c816b01ca))) (q (q (w 0x18c1fb407980ba 0x2984219840f0526 0x1c943c583fb0d16 0x1bec64f866d12ea) (w 0x11ac63e881f0dee 0x146428d80450c6e 0xee407580d90556 0x18e00c80e9026a)) (q (w 0x1e205fc0fd06b5 0x31f20afc0450cc6 0x4043aa816b8dfe 0x306c44c42a79b5a) (w 0x121c22e875e8663 0xdfe39f871f07da 0xcc21dfc4cb0a99 0x11403c833184aa)))) (q (q (q (w 0x9543fd43c182be 0x57c03c83c107af 0x2f5a1e0c01901ca 0xfb465987270f1e) (w 0x24d422e85af147a 0xee464f837f07f6 0x18c09a81010946 0x11431b846b0782)) (q (w 0xafc07580e901b2 0x146428d801901ca 0x4d619883d680c7 0x57c03c804504c6) (w 0x18c00c80e5057e 0xee433d873480c7 0x98e63184dd0776 0x179205fc0bf02c5))) (q (q (w 0x116409683318706 0x194c2a580f70b56 0x210428881a70de6 0x25d440c86ad0f16) (w 0xc5c19187490e8a 0x230c1dc81110916 0x11ac5bf825511e6 0x57c03c80450c6e)) (q (w 0x9521bfc01900c6 0xdfc44c807902be 0x4d428c851b0a2e 0xdfe022807902be) (w 0x95447988c30401 0x3b40af807916fe 0x1e4022837f026a 0x2b6c1eb40ed82be)))))) (q (q (q (q (q (w 0x1e41888ca5026b 0xb74064806302be 0x6405f80ed0032 0x32403180450c6e) (w 0x57c10c80ed05ba 0xecc53a404580f2 0x75c1c085fd0aee 0x164c4cb8cfb0c9e)) (q (w 0x23ec6128b85062e 0x39428885df14b6 0x18e07e827d1042 0x9544568845059d) (w 0x57c12a87fb02be 0x39e0738398817f 0x19d2076c1a514ba 0x13943aa864f0d0e))) (q (q (w 0x394235874b094e 0x39e073839e8403 0x39a10cc1b3066e 0x296c18b80e78366) (w 0x6405f88ad108a 0x226205fc15f04aa 0x2fc12a86371c06 0x182c4af40bf82be)) (q (w 0xdfe43487e9066f 0x12221e0c34905d9 0x25840c643d792fa 0x7ec1e88a9c87cb) (w 0xdea1f9c57f0afa 0xfe62e7845108aa 0x186c51f860f1131 0x10ee05f837e8867)))) (q (q (q (w 0x26ea26ac0bf10e5 0x14ec5a044f78772 0x2fb229dc34316aa 0xa0457e45959982) (w 0x219a2dcc5d107c2 0x25d44cb848b0ac2 0x1d343a9873d0d0e 0x80448e86230eaa)) (q (w 0x39423580fd0556 0x7fc0ed8d408ac3 0xb944cb836506ce 0x1d2437f868719f6) (w 0x11ac1dc848b103e 0x176615580fd01ca 0x2fda242c4851239 0x152c57e857d0502))) (q (q (w 0x254c25484e507a2 0x1a9435189751262 0x1554072846b025e 0xd9c1d4873c8bbf) (w 0x156431187530076 0x24742428a550ea2 0x39423585610402 0x712100c2ab01fa)) (q (w 0x17c1b28367048a 0x16342ef8cfb132e 0x17644338b85184a 0x80428b81b314b6) (w 0x394332885b01fa 0x1f1c4e4848a8403 0x209443388bd0772 0x11ac100861b0b1a))))) (q (q (q (q (w 0x80643480e50cca 0x2164412853b0c39 0x10ec05f82010cca 0x182c05f88688403) (w 0x2fc42e84d50402 0x80662588f4817f 0x21aa1d4c4cb184d 0x11ac62588f50eb6)) (q (w 0x394332859f0b36 0x269221dc3a90ffa 0x21aa26ac0df1b16 0x135462588f51686) (w 0x19942cf859b08d6 0x22121d4c3a90ffa 0x2fc45783a90876 0xea430588fc8753))) (q (q (w 0x2a4411e40bf817e 0x265c2b1848a8753 0x1d543a6868712ea 0x39423580fd123a) (w 0x4bc1f48c4c8877 0x1d2439f86ad1262 0x186a26ac3b90916 0x158605f85890cc6)) (q (w 0x21a22b1ca83025d 0x182c3fd8845059e 0x13522ecc5610cca 0x3f41e0881901be) (w 0x17d405f846b1132 0x17642b0860f0c16 0x23cc3268868817f 0x199430585f5108a)))) (q (q (q (w 0x182c4568561017e 0x36342bb40bf8ac2 0xb3c43743c18ae6 0x199c05f884f0ffe) (w 0x13562c588f6859f 0x2bda2b0c04f0b05 0x15c17445d984f6 0x3f4146843b090a)) (q (w 0xa36483807901ca 0xea2174c9651171 0xea630982fd041a 0xe6a174c2e91139) (w 0x384c496421b8436 0xa34480443b932e 0x21bc17482cf017e 0x199c05f884f110e))) (q (q (w 0x22c405f886f0852 0xddc1d440bf817e 0xb3e3098cd6851b 0x2a5a174cb1f0479) (w 0x7ec17f43a99316 0x129407d8e1685ff 0x10a66b7846b0952 0x5ba2efc51b0ebd)) (q (w 0xddc3cb45e184be 0x193633c8da48bc7 0xba2054c6310151 0xba632885bd06ee) (w 0x198615780f7119d 0x194a33ac41f0fa1 0x2a6518864f0152 0x194a33ac6750c95))))))))) (q (q (q (q (q (q (q (q (w 0x1a2e518823d0b82 0x16e234ac20d1625 0x2bdc17e85cf0236 0x1634305820d06f2) (w 0xf061e683c08b73 0x15fc2be821107c1 0x241e046978ba2 0x28d434b840508fe)) (q (w 0x16f42dd8cf706a6 0xd4e2aa864b0c9e 0xf062de8dd91529 0x52236ccc93180d) (w 0x3dc060891d09ae 0x2f5c6d286b30cf2 0x194c3c085ab058a 0x1a1c498878b1082))) (q (q (w 0x1d144ba83170632 0x122c08887490e7e 0x2fc235858b0772 0x30461c88668183) (w 0x217c43581590a22 0x442060c8730fd2 0x26640c541118772 0x366c3a480990d76)) (q (w 0x13fc286852f12a6 0x8f20a4c1b109ca 0xf0430086310b72 0x15542c6860b06a6) (w 0x139455181488317 0x44443387410316 0x9f4340885b0f8e 0x3044038323032e)))) (q (q (q (w 0x11ac25084810fd2 0x217c412886b06fa 0x219a060c0bf10e6 0x1d0442d85890622) (w 0x48c2658c1b0f9e 0x2fc439885f0182 0xe450f40c190d2 0x145c04583b90ea2)) (q (w 0x219c15583610c46 0x216c4f385490b12 0x14440db87cf0e82 0x217c23584cb1836) (w 0x1fa406c80eb017e 0x21a4074880701ca 0x25c2045c8730182 0x30622d843f0b92))) (q (q (w 0x22a088c28f1b49 0x1444054408b8cc6 0x22e04588588153 0x184c1bb8bcb17b1) (w 0x62e1d48a4c8293 0x1a5213ec08b10dd 0xecc4a743118c26 0xd842d382ca86a7)) (q (w 0xa1c68343a98556 0x2df204ec0a1013a 0x183467044d78062 0x14be2c58c0089ff) (w 0x169225cc6150971 0xacc33b45a58c2a 0x10266d784088567 0x2ec22d3cdaf1465))))) (q (q (q (q (w 0x3c0ab45b989e2 0x55e2cd87a8801f 0x2722d8c59b0b61 0xc601409d84fe) (w 0x14ee333853a8cef 0x10e234ac45b1615 0x17dc6ea4439874a 0x1aee0058dc28bef)) (q (w 0x2ba428484c50fc9 0x2e7c5dc46f38cc6 0xace23982b28e6b 0x210a0adc1a302b5) (w 0x101400747478982 0x8663338218801f 0xba221ccbc70871 0x7542fb42e99462))) (q (q (w 0x1aee0d186ba8bef 0x29223a5c4430af9 0x24c44aa867b0872 0x21ec385810101fe) (w 0x13da21cc361070a 0x1634433883f0676 0x11ac3318a3f0b12 0x21a442d82b5104a)) (q (w 0x16ec2318d9a89ef 0x144428286530a96 0x24d46a84505869e 0x25041e886a315fa) (w 0x1414403819718b2 0x219c28b87c70362 0x3f4695887b1306 0xd8442f846b03fa)))) (q (q (q (w 0xdfc27b80bf0cc6 0x7f6045887310d2 0x18e05f80631115 0x17f431885570479) (w 0x167c39d44f785d2 0x33ec1ad86ff0b42 0xd8423582ab02c6 0x58e07e82dd0192)) (q (w 0x1142cd859f0401 0x33745bf85890403 0x2fc23588a10cc6 0x1d465e880448a0b) (w 0x18e282866300c5 0x257a282c58b0089 0x7f4031880319c6 0x66c030813280c7))) (q (q (w 0x285429881908ebf 0x15fc5a98051050a 0x81404b833515fa 0x14c60d885550c16) (w 0x8023b1c6630865 0x80623585890b26 0x18dc3b18163096d 0x1d423b1c0bf0402)) (q (w 0x34ac3a2877b0b16 0x1d4605f846b0772 0x18c3b186630269 0x18e05f81fd0402) (w 0x4d60f588c11685 0x198c12a875111e5 0x7f41008063026a 0x184c6114063817e)))))) (q (q (q (q (q (w 0x180417e41358412 0x148c54c41fd8bea 0x63405088568403 0x1f742dd82010322) (w 0x13dc101837903fa 0xc8c40e8511034e 0x172050c84f062e 0x2a6c21444f78b16)) (q (w 0x98c63182cb0c56 0x28417e86610552 0xf841bb80370236 0x33f42aa844d0aae) (w 0x128430982091946 0x162442788cb08d6 0x244c48380bf00ba 0x1d44480806311ee))) (q (q (w 0x18c3ff827d110e 0x18dc0b189128853 0x22720b1c0bf00c6 0x221c3ff81630852) (w 0x155c2f1416380c6 0x162c47b89010aaa 0x16240b1884f021a 0x241c05f827d00ba)) (q (w 0x13dc13e442980c6 0x13de03180bf120e 0xd6e1b0835b10f5 0x12046d18a290711) (w 0x14642ef43898aaa 0x26e41eb86bd076a 0x11ac0ac838903ae 0xd6c08080ff0556)))) (q (q (q (w 0x266a1c4c637017e 0xa3c315862d087e 0x98c37483b50522 0xc8c6358c630752) (w 0x4044808389103a 0x18dc489835b01fe 0x241c02e85891196 0x2fc1af84f711ee)) (q (w 0x221c214889d0556 0x9f40b181ad08d6 0x64437416380c6 0x98e16089070b16) (w 0x9f61bb8b6b0dd9 0x36f401a8a291aad 0xd6e2aa81eb006b 0x162448085550069))) (q (q (w 0x23dc437805d03d6 0x58c483848104c6 0x4b201ac063017e 0xd6c480405d832e) (w 0x18e2c4858b11ee 0x201a0b1c18b070d 0x87c0c5c7e901be 0x98e231854a843f)) (q (w 0x22e045821f0069 0x22e045812306fd 0xdea10fc5cb1319 0x8042a5427184e2) (w 0x118c3ce435b834e 0x22e045886e86bf 0x24d449886a70cf9 0x14121bdc70b0e1e))))) (q (q (q (q (w 0x162c6d9437f8ffa 0x39404588850032 0x14c43e44389806a 0xd8444189830e82) (w 0x3f41c480a91116 0x642c48b9d1ae2 0x128407288851052 0x298c33180bf0116)) (q (w 0xdfc05f4389806a 0x200a1bfc3890116 0x103421c43d78712 0x252c14985171b4a) (w 0x1443e081910cf2 0x2742988285006e 0x8142bf83350b06 0x1fec30585550e82))) (q (q (w 0x2a413083d7034e 0x2e746b8837f0ff2 0x11406c80eb0b12 0xafc3f387fd0fd6) (w 0x128405f86630712 0x27601a8a630116 0xdfe2c488fd0089 0x16742cf8c170cb5)) (q (w 0x362c4f343898b42 0x164c2fa80e9008a 0x2b6c60c84b70b12 0xd405f86630996) (w 0x206204ec08b013a 0x17d40c187fb01be 0x95401a8adb0c36 0xdfc045809d0cc6)))) (q (q (q (w 0x22c05f866304aa 0xa4414786e2813b 0x26cc38582408307 0x369451e86f7126a) (w 0x19e41b082ab1966 0x9066f18261054e 0x732153c5cf07c1 0x162c47b889d198a)) (q (w 0x11ac12041cd9202 0x3ac06c884f1196 0x24042aa85570a22 0x7342c4858b11ee) (w 0x1ffc074881d036e 0x22c483807901ca 0x221c05f84a1006a 0x18c04e8913013a))) (q (q (w 0x241c045848100f2 0xd8442d4035813a 0x1e61358cb280c7 0x31f2045c5fd0c9d) (w 0x2514096409d81e6 0x1b820e6c0f3017f 0x2fa10fcd4b043e 0x87a05fc47301ee)) (q (w 0x1e6210fc3190642 0x9066b682d103ba 0x186210fc111043d 0x118c2a3426b8cc6) (w 0xf5e23c89ac86ff 0xd4214c6f310c5 0x12de28a8c6c8873 0x13de1cd829b1355))))))) (q (q (q (q (q (q (w 0xbe221cc43910dd 0xbf20e9c1d303a2 0x4441c545df8552 0x2ca088cd4b070e) (w 0x5fe0a8817f1926 0x186629480990321 0x2e722efc3590bbd 0x177c1c346618b22)) (q (w 0xbc445889170596 0x177e10486130e2a 0xbf41ac81631225 0xaa42f881cd02c7) (w 0x9dc11e41cd8596 0x19f6331866084ef 0x15fc3d183111639 0x184c327808b0c02))) (q (q (w 0x184c0e646bd8412 0x2732376c67d0412 0xe341c3805f0522 0x26cc355870d0266) (w 0x11943e847518de2 0x4d42a585fd0aaa 0x1d4437647638362 0x3ec07b88cb120e)) (q (w 0x2fca376c67d1226 0x1d9651880810532 0x1bb43b4c197103a 0x1d8c28b820108ca) (w 0xc5c34087df0362 0x2384284884f0d7a 0x19f407988871162 0x1ab455c4781806a)))) (q (q (q (w 0x197433c87bf00be 0x7f40b18359043e 0x232c48386010c46 0xc5c3a881cc82c7) (w 0x232c48381630c9e 0x2fdc22185868f1f 0x6c419187668f3f 0x1e7c1ad854b103a)) (q (w 0xc441bb85c10f3a 0x194c300862f03fa 0x213c309864f0116 0xe344c58df88117) (w 0xb2c14783630bd6 0xc5c3cfc7510482 0x184c3c785170116 0x238428488cb120e))) (q (q (w 0x1a2a3c7c913006a 0x180431882010622 0x22e427864f0116 0x207404583510bc5) (w 0x163c47b878f032e 0x3cc07b80fb0f02 0x22c4443884f0412 0xd433e88e10a12)) (q (w 0x9044ad8daa8117 0x1a944d981cc8d17 0x11943b481cd825a 0x6c43b185170402) (w 0x1af418b86810fbe 0x142442782090c26 0x1af601a867d11c2 0x1d8e10486131991))))) (q (q (q (q (w 0x12723b4c1971039 0x180c2aa87d1078e 0x46c71087630bfa 0x22c444384a10d7a) (w 0xd433e88e10a12 0x69c5f246bd8116 0xc8c34547818a12 0x1e2c5eb8781103a)) (q (w 0x1a8c35489b31262 0x244c46589070d4a 0x142432985ab11ee 0x2072345c03511c2) (w 0x2384345805d0f02 0x11742ee468b806a 0x31cc3c585b10f03 0xa4428c851b0cae))) (q (q (w 0x734354836306ba 0x241c0968847155e 0x1ac058478f9196 0x25c4cf8e2100fa) (w 0x65c40e8a310532 0x1a043ef81b10f1e 0x163c47b868b062e 0x22c35e89130b12)) (q (w 0x22c442782090c26 0x1d8a045c67d110e 0x17de10480070bee 0x77455c83bd1655) (w 0x245c33c85ab00be 0x232c4838163043e 0x1c8c35441638b16 0x1f7c3af829308c2)))) (q (q (q (w 0x245c14685ab02b6 0x207442785fd0c0a 0x8d46ac421f8646 0x2d4c1ee8b1d192a) (w 0x233410f857f0f46 0x69c4df858b0bee 0xc8c050881d11ee 0x142444382090c26)) (q (w 0x285434b40a18cfa 0xbf430c85370c0a 0x56c032837704fa 0x184c4df85f7119a) (w 0x6c4284884f0412 0xe1c5178bd6843f 0x16ac1ac858b0482 0x155432882fd11ee))) (q (q (w 0x145c09a85fd0c0a 0x20740cb87510dda 0x1a043ef81b1043e 0x3cc07b80fb0142) (w 0x241c10486130942 0x244c47085091196 0xa3601a867d110e 0x17f42aa81cb122d)) (q (w 0x207408d81a70ec6 0x19f444383230142 0x181409a40a18a12 0x7341ac851705fa) (w 0x87c40e8197108e 0x238410486130942 0x19f434087df0362 0xf8403a41cd806a)))))) (q (q (q (q (q (w 0x15041fe8a150ba2 0x155432884990b86 0x32ac03585fd0c06 0x73408d8e210ec6) (w 0x28434087df0362 0x142410484a1051a 0xd433e888711c2 0x17ac3df8df88143)) (q (w 0x90416585df06c6 0x33643a888f7051b 0x3ec40e8cf7032e 0x12840e6821f01ee) (w 0x192448988cb120e 0x238434087df0c8a 0x22c40508317110e 0x1da20e6c0350cfa))) (q (q (w 0x162c50a878f1462 0x155424c88f70a82 0x38843b1806b0c06 0x6c40e680f30236) (w 0x28418b86810fbe 0x213c10486130942 0x221c45888e10a12 0x28601a867d1226)) (q (w 0x36940a78083005d 0x6c33c817302ee 0x118457c86a8805f 0x9f20e6c75f00c2) (w 0x128c0e687df02b6 0x178a0e6c84f0a2e 0x66c3ef821f82b6 0x23340e681630bbf)))) (q (q (q (w 0x184c07b80fb005e 0x213c46589070412 0x23dc2c489130a12 0x20744df81a70b1e) (w 0xd433e88e10646 0x20c1bb81fc805f 0x58e0e581770ca2 0x103433c8c73017d)) (q (w 0x16ac2e182c517ae 0x7f417e89170552 0x213c465890706ee 0xc8447b803511c2) (w 0x9b405540bf8632 0xa4c030898308c2 0x1a4405f815b0fbe 0x1a4c3c587130222))) (q (q (w 0x1aa435589b3087e 0x241c09686a50d46 0xdc191881d0642 0xbc0b188cd0bbe) (w 0xc8c40e81a7137e 0x142442782090c26 0x163c2c4891311c2 0x2332017c0350cfa)) (q (w 0x8244df8163043e 0x163c284867d109e 0x3ec3cf40bf8362 0x20740cb878f01ee) (w 0xbc34087df017e 0x232c48382090c26 0x23dc2c4891311c2 0xbe01a867d0b1e))))) (q (q (q (q (w 0x5dc328803110a1 0x2fe28481a70396 0x20740cb83230f1d 0xbc0798e21017e) (w 0x244c47082090c26 0x19f42c788f70b12 0x267c518402f806a 0x1d441464163909e)) (q (w 0x65c3c780f701f6 0x8243098163103a 0x244c47088cb120e 0x19242c788f70b12) (w 0x22c401783170c8a 0x207207bc0350cfa 0x1e3c03581970d76 0x1f7c07b80f31c42))) (q (q (w 0x23dc01783170d02 0x184c05085890b1e 0x22c447085090412 0xd433e8913110e) (w 0x1644135402f8116 0x2274449808b8c16 0xbe21c8035005e 0x862050c6650cc1)) (q (w 0x952050c0a1109e 0x28444e80f78cca 0xe1a017c439005e 0x2860cb805d10da) (w 0x2820b1c2911a95 0x2ad2050c3231912 0x204a0e6c55503da 0x1e8a0fec5090a22)))) (q (q (q (w 0x203a10fc3b1075a 0x45410f837703ca 0x108c24e41e58236 0x181c67587a31296) (w 0x28c41bb83110c0a 0x5fa136c50906a2 0x1b820bfc07d034e 0xe32146c31b064e)) (q (w 0x1c020b1c38702c6 0xc462d783b708ba 0x1366238862b09b1 0x314c1fd85af0f01) (w 0x11c4297872e8b5f 0xf3a2efc4a71062 0x37e432645e38836 0xb341c085eb055e))) (q (q (w 0xd64548438185a2 0x8f451883850c86 0xaa416182910152 0xa0c0f085751022) (w 0x19b41c086c903ae 0x2a62aa85570ab2 0x31cc27d814509b1 0x117435987370dca)) (q (w 0x16ac5eb85e51b4a 0xc8418c83830ca2 0xa0e01a8637062e 0x4440b1822d1b49) (w 0x22ea116c6790223 0xb2a161c3170706 0x181464c4321855a 0xf442e383590b0e)))))))) (q (q (q (q (q (w 0x129c25589811246 0xe06309893112aa 0x248c2e38b390949 0x19f43ff44d98cbe) (w 0xbe21c802f0fda 0x260221cc4731965 0x31bc2e142ff85fe 0xa6411e8bd9029e)) (q (w 0x2afc46644fb853e 0x2fc27d82210416 0xb2c166831703ae 0x163c42787df103a) (w 0x9aa2e1c5090b22 0x2f405445f78c16 0x8ac10584fb119a 0xc5c0eb8a8d044e))) (q (q (w 0x241c0c982cb059a 0x20742fb884f0a12 0x1efc2e185f70fbe 0x24d437f89b30e16) (w 0x32463e805d0dee 0x4bc02b82ab05ba 0xbc07e812d0326 0x2a404588b08153)) (q (w 0x103423188de8153 0x37e428b8c730a96 0xbb4311862f130e 0xb3418b8319048a) (w 0xaac16e80c90596 0xd84331803511ba 0x7f440989b30f7e 0x31f402e86f70dfe)))) (q (q (q (w 0x2a447088a70fa6 0x16c02f80610326 0xd407e812f025a 0x22c45340a9805e) (w 0x24d463e80bd9162 0x3f401a80a90d46 0xd9c21c40a9805e 0x24c4187869d094e)) (q (w 0x89e07e82dd0192 0x2392176c5911225 0xd417689130bee 0xd7c05d40a98152) (w 0x2584317825f0b82 0x199c27b8c470c9e 0x197212fc509109e 0x2382176c6ff0f7e))) (q (q (w 0xaca12fc03504be 0x25c659818f0286 0x89c172851712c2 0x98437486f1126a) (w 0x97c1a38b891a5e 0x32442787df0546 0x4bc02b82ab05ba 0x18407e812d0326)) (q (w 0x3f4097805b00be 0x86a12fc66704aa 0x33ec1ac89651a5e 0x1a9435189b3126a) (w 0x213c1be82ab04be 0x199c12a88e10a12 0x2a407b8913006a 0x22c43e402f805e))))) (q (q (w 0xbe01a802f110e 0x21ba054cc7d1225 0xbe01a802f0852 0x1ffa10dc0430955) (w 0x16443f4425f805e 0x182c01a87f504d6 0xbe017825f04d7 0x110c2338c93079d)) (q (w 0x188c597425f8836 0x161a159c5f50bfa 0x97c2038be9088e 0x2f942a583510836) (w 0x17f42ff862f093a 0x152c5f28675067a 0x12fc1a70a12 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,207993875794555023565875363844),(6,119860593524869),(7,8191286701821307068551),(9,119860593524871),(11,119860593524883),(12,6235476935654773530676),(23,9335092931777203462164),(26,16979255381),(34,6235476935654773530689),(44,12101532530699875262471),(46,10330469431197724491796),(49,819747499681521727),(57,92369178460297),(58,1071984270166769830),(60,4095474443380611661828),(68,76171514154727767595720873),(69,1139547610426286249),(71,999887088273317903),(78,11437661439067005837365),(80,435612610616322763330503279049835930656788),(81,67102983767830900373586054),(84,11438098254145329209366),(94,9335092938375414054976),(95,9335079439122679701637),(96,572014333119815728),(100,1491011),(101,118761551708365),(102,118209647976595),(107,37783433323425292444385340),(115,1153027620096778402),(118,9445602263832808669341),(123,1139547610426122409),(129,1135044006637674620),(131,1135044006637436952),(136,122113314269300151913193504),(140,999917878961954963),(144,968374537145360519),(154,574474002033427413438683152534),(156,1914090322020401200),(164,42041622587359222097037507720914378902),(169,9224227824150620029075),(170,972885832146034821),(171,37782953658532082238308398),(173,779215654804922503),(175,9482387620504831451221),(177,122113314269300151913250848),(181,15975452360722967076886),(188,19647332235249081641074710),(190,1004423673720004748),(191,5792975780109901430917),(193,1842030526073356337),(197,756690509506453525),(212,92919001432209),(218,77378373722800370482389145),(226,32040223829836485148057604),(227,16980304085),(228,623996137076612135549507182747),(229,8744783632612264771741),(230,8560329707623531487365),(233,135252212474006),(239,1315079681447600132),(240,1315106069726666756),(242,574474000741979680196495859848),(247,99517413433477),(250,810742502202318980),(251,1026920232789540996),(252,1026919682631049348),(254,139103052660764),(255,161631296610310),(256,16644825292),(265,819750800968704134),(266,1035923583082487942),(268,139101174309026),(269,12617996332613679366151),(271,574474000446768720772995268740),(275,1022576859312876600806198001668),(278,53171695959879536681135821328010493956),(281,1806001728584532012),(286,102266259734690),(288,51177428023221085793878941840464576518),(293,13134550210374361653293),(298,140754200354985),(299,125355601207437),(303,5192923330552167359954118470082717),(305,9445732885816738578577),(306,14094708658021262041135),(309,9335174024608042639384),(310,348491185268498705278587152941694886060182),(312,67102467358088673363148942),(313,14905446628856175190060),(315,860289795288826018),(316,515045624710964332880672653447),(318,549700692145365843807141281937),(321,172796459857308192477362131881788112583857345550643398837876785170),(326,14905446628856040898589),(339,8818584116408188526726),(345,115461677083684206663426110),(351,548888),(353,7464553207369673880156789126176801),(354,11363649242107861958661),(359,8781695141205171814550),(367,8412404431376664789092),(368,1396214294936739878),(372,626473226191728011716364353693),(374,1400689311288639550),(376,1121523313090568342),(377,104465886920854),(381,1107989974220185750),(383,63477573957288180182837350397078986774),(387,126035017979635242799349786),(389,14496768150),(391,15237433991081979469849),(392,1932099771653791756),(393,9445732883617715323025),(394,1301598570319036460),(400,1387141674538803220),(408,111225160369684151410335777),(410,75264155684703894810968198),(411,139104932913305),(413,1139514621721690274),(421,851279847053607069),(425,15385471813333629181972),(426,9298023808193998979227),(429,9445849979407117680797),(437,636375536251859229494211821730),(438,869299743725289634),(440,136904701575337),(443,105015642783906),(445,97019507005258390101475335),(447,8191345279406211072145),(448,1022608294668062850242652594198),(452,572015982051573810),(464,14093884496541143916583),(465,32039855016569794759639046),(468,38385793119740276307787796),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(479,9445854484106256318617),(480,77380587552798587014054061),(481,11953940565911115702276),(486,116561924366468),(487,125358017388676),(491,1139529467276009619),(492,812187197062818173496804802585),(496,117661570228358),(497,126457663250566),(498,67102504206532578171371670),(504,136905708208321),(505,40878588658345834222172338505426288662),(508,72241841050086835198623894),(509,15053020595190753755202),(511,138554371514557),(513,932334193106534532),(515,1040433780048076967),(516,99517480640669),(517,119860593524899),(521,15385147574503101579341),(524,128452353245149422426816524),(536,1657384043480211527),(537,140754200363062),(538,1657384043480211504),(541,762659319474357768217977626628),(543,227057674674255),(544,128452427041132916653998094),(546,1153042465383112864),(574,1044931881915957381),(575,981902380739747986),(578,28412966877232324765974536),(582,140750441922748),(586,537330359618613449152261136518),(600,999917878962077846),(602,9187514495383337353363),(603,9445872506201683009693),(604,999917328065290406),(618,16644866153),(619,108313439338637),(620,63477573991950504935607605853692813374),(621,138555311235258),(622,36875853429412795251048468),(623,1896066026362781764),(624,1261025489527685137),(634,262471399174598936929398964252),(635,5192923322692747408753945948192913),(636,1873531533537984534),(639,16980582615),(642,6235476934005506089025),(655,4612140928723358720008),(663,195719848419405),(664,5050894465311410020939791206785169),(669,1139530015689842850),(681,27112800355),(683,9335097462319832473769),(688,74357498236005667501695111),(689,1391626030229389320),(692,1121523315305160758),(695,128106796458149),(700,118758598451335),(704,125358822826131),(706,14942159953224739758086),(714,4990064567963310287404147288637574),(721,9298226493818341236872),(722,8191327264456335212694),(723,135252212621462),(724,138555311210682),(727,555404300916011506268322936294008110563394),(728,32946955232168386186657838),(732,4612068857384486019092),(738,138554371571884),(742,1153060059783438460),(744,16040706222),(746,9076798003793396162710),(748,8560329707621518287023),(751,59157582658987022389330033718050603012),(752,8744603462786767626394),(753,125358352932996),(761,1909593318791725106),(779,7121289985950399873177),(788,1711436585125814331),(794,74356059200793093166407842),(800,14020088505352482988085),(822,1751936540138848260),(823,815249400767201437),(824,1769950938648330244),(825,1787965337157812228),(826,9445872513899271258321),(827,1396277518533058579),(828,1823994134176776196),(829,1842008532686258180),(830,1139547610426040489),(831,15385147558008749203476),(832,292766962805800977),(833,563005484933226532),(834,562996686222671901),(835,3547445),(836,1860016886029533206),(841,3481873),(842,572014333119815688),(844,1769972931565568044),(846,15237433991081509568534),(848,19647332212727234408218646),(851,3449113),(853,3514649),(854,3547417),(855,3219739),(858,3350811),(859,4612140928723358785553),(860,3514653),(866,3318049),(867,3350817),(869,3252517),(871,3350821),(873,3252519),(875,115465993148859566548385839),(876,8043573137642443882629),(877,14499618272979467206722),(878,1783483730447679532),(879,14794766178158820032578),(880,1819512527466643500),(881,1842030525603495980),(882,14942340130748496445506),(885,18135842874288826065534996),(889,16980582613),(890,3121461),(892,3449143),(895,3547447),(897,123314344715807602564980802),(900,32644834507279763912695890),(906,3547457),(907,16913375373),(908,3252549),(914,3481929),(915,3514697),(917,1724939137671037008),(918,124826092304153396034289690),(919,14610298737421724516418),(920,1153058409308422313),(921,26643038307),(922,1153060607123431581),(924,1878068121400131634),(925,1945622115810689074),(926,1927607717301207090),(928,1153058409308528856),(929,9076816018191838306482),(931,1761433),(933,74357719601440902302277839),(935,3449175),(937,3514711),(939,80273342496875),(940,92368775725188),(941,1153058410315161769),(942,74356280534697629862477956),(943,1261043631469527057),(944,954843394345042004),(945,70126220951341721758015622),(946,5131964674744637221160028231409809),(947,9150233614644433592340),(949,9298280510073485836412),(950,119860593524862),(951,963850593599782998),(952,1153058409174204585),(953,126453636186244),(955,3416421),(956,3449189),(957,3481957),(961,684627416702812184),(965,3481969),(966,810728206269186100),(969,1860053722890649650),(970,26297272829391227653955609),(971,1040435979809554582),(972,51177427936563469212387987540404125700),(973,1026920232789541001),(974,136354073264332),(976,8560329705973257527462),(977,8560329705973257527465),(979,1481701871268839432),(985,3137893),(986,115759333124481663594061846),(993,5756032705080064180249),(999,1153058409375654104),(1000,9445872513899271258316),(1006,1139548160517439645),(1010,135804451750101),(1016,2576081446922669791276703806570516),(1017,1153060608130351317),(1026,12148048019),(1032,8560329677933764706449),(1041,9445872495206566863053),(1043,1387212592636117028),(1045,16577372324),(1046,2150158272886700134584116373004294),(1047,1657393389127606289),(1048,119998505593084561080893444),(1049,9076798002144061571207),(1050,114852565098908380782043185),(1051,9224493560170953719986),(1053,112710479200401),(1055,127005875388591),(1059,19647332235236435579551764),(1060,100617462030469),(1061,810733703222796349),(1062,15053034108739421585474),(1064,138003474981060),(1065,7859263343234412232836),(1066,71939646596776409890603142),(1072,824251101054427268),(1095,136904768684215),(1096,26297272802364132197343252),(1106,77378373745326065200660625),(1113,136349105725449),(1115,118757793144982),(1119,15385134050509878386741),(1123,11806208975238779346969),(1124,68916889132202542184530077),(1126,136349240836228),(1128,12544240884268098887705),(1129,75264155684703895750516887),(1130,633900261706276086064218374296),(1135,981901280825409620),(1151,1387207095547764772),(1156,135802303979684),(1159,136903963369685),(1164,136354073288849),(1165,1720444885033271358),(1167,779213455983091866),(1168,114860497212369227316109380),(1169,1720444882952806462),(1171,33249445004552116728627268),(1172,108313439240333),(1174,11363577188362450542617),(1175,70126147164364328347664516),(1176,3383639),(1177,257517825333517032812936634376),(1178,3383607),(1179,18740379584583234373206036),(1181,3416445),(1182,27808430103891370167140360),(1183,1071984270166614182),(1184,10330568524683647590420),(1185,26297272838392927807021076),(1187,28412966863725374375903249),(1188,38388006882169101775986713),(1190,574473093641755076055350427813),(1192,1396149973036736534),(1193,1531274456680013844),(1194,3383679),(1195,954847243776589908),(1196,11363464594523139842073),(1198,141303955292224),(1199,139104933036185),(1200,106115691282594),(1201,92919471218823),(1202,16644317248),(1203,136904768495769),(1205,12950091770787864870978),(1206,1121518367436087431),(1207,3121509),(1209,1400652473018236948),(1210,3416405),(1211,2629941),(1212,1720444885033402462),(1213,3449173),(1215,136904768675993),(1217,292768062317445137),(1218,1720444885033402430),(1219,14093884496543291547703),(1220,14093884498192558989367),(1221,3137857),(1223,136349710737540),(1224,16577429685),(1225,869296994543542434),(1226,972894629648474259),(1227,11363577185613537116185),(1229,262470492037476332793191841836),(1230,136904768684247),(1231,100617059377302),(1232,140754200232119),(1233,12617949331),(1235,14765711573),(1238,1139529467276443805),(1239,12617965749),(1240,105015844151461),(1241,3416373),(1242,1031445275444158597),(1243,2793781),(1248,115461003124883),(1249,945856537599066259),(1250,8781695141206178586793),(1251,136902151168153),(1253,3514709),(1255,1117010918041362486),(1256,121509860581523),(1257,1153060607593250925),(1258,972863841443692680),(1259,999917878492004445),(1260,116010759012502),(1261,12617998517),(1262,38388006954236044078727216),(1264,115465033918152339079282710),(1265,972883632921452680),(1266,118208439959606),(1268,38385793119740276106379296),(1269,1391681012522254396),(1270,37783433282875301464145940),(1271,1445688469291941908),(1272,1873556825594003504),(1273,3121463),(1274,314474552304843223513463930918),(1275,11437553318590417354790),(1276,3121473),(1277,38388006873149807557795872),(1278,881516070650823149021578166292),(1279,1026919676791791668),(1280,1400688211777126460),(1281,1387154318989631508),(1282,3137879),(1283,136904768807128),(1284,3449161),(1285,3137847),(1287,869296994543485073),(1288,9298203974172413624516),(1289,1116971876787429401),(1290,7674633757517434462344),(1291,1724948484660625468),(1292,1855551774141546556),(1293,76170886956420413016080517),(1294,1387141674270367780),(1296,12282405028),(1297,2793801),(1298,139102919516317),(1299,11806488200064608370720),(1301,12148162621),(1302,1396149973036736550),(1304,1139514621251829917),(1307,1400667318371532822),(1309,309511307094160943655860510740),(1312,1711437685778513980),(1313,1026926273861558336),(1315,2435177404754204631044),(1317,19647332235247982129479712),(1318,19647332235247982129446932),(1319,12544200349122673680409),(1320,37783433354935644885319712),(1321,37783433354935644281241632),(1322,28412966863738020437475350),(1323,1711436586065338413),(1324,9076838537839242788999),(1326,1153027619291414685),(1327,14497013913),(1328,1531279404817883218),(1329,810733705034899477),(1330,3121493),(1331,4706086072895540145821421006397460),(1332,4612100396326712680473),(1333,14647012062339038109700),(1334,103366375415972),(1335,981897982156111924),(1336,8117414171977224265868),(1337,1396163717401862163),(1339,37783433354950489835978772),(1340,940942028867007175288410374204),(1341,869298644079460514),(1342,563000535318634528),(1344,9224371956933029675165),(1345,2531609),(1346,609136625549358419929361334407),(1347,12148162733),(1349,2695449),(1350,8117414157133615865989),(1351,31435023095294520595759112),(1352,9224227824150620029085),(1353,92368640614409),(1357,2810165),(1359,26297162157928486959104025),(1362,1265562078530912276),(1365,8560320698774472663204),(1366,19647258394216945212882952),(1368,1261025489527668741),(1369,118761551708253),(1370,8560320698775009263749),(1371,1540278906014556182),(1372,10330415389651463372805),(1373,136904768676053),(1374,117661570228391),(1375,990895282853224595),(1376,62870636653085369849487502),(1377,15790975927630359339028),(1378,1121531562716471449),(1379,76170886956420412948971652),(1380,136904701681880),(1381,62870046267194771252543621),(1382,990912327162527901),(1383,1711436586065633372),(1384,122060220833975),(1385,1878069770868924493),(1386,1711436586065240109),(1387,11806208975238779371537),(1388,122406949266701350246432772),(1389,140754200363161),(1390,1044961022799618212),(1391,136905708339353),(1392,120960776314949),(1393,140754200355032),(1395,11806479192864883712025),(1396,140754200477909),(1398,1153027619626958993),(1399,4612235505416387600413),(1402,1477237857079926792),(1403,8781695141208258961583),(1405,136905708183745),(1406,1121523316177813670),(1407,1062255322732092060519150829588),(1408,16711868609),(1409,4612235513112969052196),(1410,9076770979996205965510),(1411,1108005919353659590),(1412,16644022395),(1414,869298643609600157),(1415,9298226487220197654685),(1416,38388006841633956014825492),(1418,9445602257236074447005),(1419,257515709270439689015296950280),(1420,63638818702590945100217602004863827974),(1421,12617949221),(1422,16040648878),(1424,38385793119740276307787798),(1425,7969808689242353901701),(1426,77378373722804218773110941),(1427,37783433354946641343717405),(1432,1153040265822601311),(1433,1153040266292756640),(1434,9445719372819370082461),(1435,1711436586065633340),(1437,107598382910851809831845897),(1438,4686036000206689370148),(1442,9076843046387409543207),(1443,14161453220),(1444,1540347076876484630),(1445,1396149973036507155),(1446,103366240837765),(1447,66497856838297223435649181),(1448,126458200227923),(1449,9076843046387410083975),(1451,38388006945228844220153904),(1452,8560320698771720708229),(1453,636364051456599911014700556424),(1454,1396207697397170198),(1455,1477288986652835848),(1456,1477237856945709064),(1457,15235195044),(1458,1153027618216861757),(1459,1040432131183132807),(1460,702630819491717205),(1462,9298023808193663434908),(1463,125906229543045),(1464,136899735003286),(1465,136903694753975),(1466,1040435979809628310),(1467,1157546614765854856),(1468,999899734335553686),(1472,38388006850642804537008153),(1473,1153027619291496610),(1474,11474266673745844420628),(1475,139102718173394),(1477,12544348966810663952413),(1479,972894631594369157),(1480,9113664467040757555333),(1482,38388006850642805812371511),(1483,1135033560404074557),(1486,140754200363191),(1488,1139542110049312935),(1489,115464222261428487545389103),(1491,77379812613877415105822880),(1492,208924121587772),(1493,1711437685778587708),(1494,114857251049340193007632444),(1495,68916889244808477129572509),(1498,136353871487108),(1499,1720444884831576111),(1501,940942028867007175288410570820),(1504,1396170314471628822),(1506,9445872497403912167588),(1508,1441255788969967648),(1510,999917878962077719),(1511,9076766462650871070886),(1512,1603340298196131908),(1513,1720444884026376251),(1514,1531292599561445461),(1515,13577375654783513796655),(1517,1261021641035644935),(1518,1860056473280430142),(1519,14056905430107817787460),(1520,12617996332616565071891),(1521,1026939476592181380),(1522,77380587534779238151618717),(1523,100617461145637),(1524,1026940575633998021),(1525,8412697201091874013390),(1526,609136625549358428175966994566),(1527,69823657410009289765077124),(1528,8117490733720645378193),(1529,7674638264415596716172),(1530,6493974569610130817159),(1532,1261025489527685127),(1533,12544348966810663755801),(1534,13134644787616005505101),(1535,120960776315027),(1538,972895727750684819),(1539,7674638256168252850309),(1540,1117012568382750917),(1541,1261055726097432583),(1542,881501563393400308432514744324),(1543,14020088513050138124341),(1545,515044718053547161499015979150),(1546,1040432131183288470),(1548,139104933036248),(1550,139102718173380),(1551,68916741526723105849082009),(1552,1535760461839351828),(1556,117110941622408),(1557,6752265019837868286089),(1558,1049447026616762533),(1559,118757994471559),(1560,118761685516441),(1562,120960977641668),(1563,1121526065091354820),(1564,140754200355045),(1565,1720444882952806479),(1566,56826646987983072070380302455355416580),(1567,1477237856945774609),(1568,136903761657940),(1569,1035925232349929606),(1571,1153060608667197628),(1574,12617964804669589348377),(1575,9224480049372071608498),(1576,1387141674270367764),(1577,1720444884026613847),(1578,9187478468785409106080),(1579,314474552046588806481530036249),(1581,972870438983245957),(1582,120960574963865),(1584,75264155698214694632628375),(1586,9445723876418326667424),(1587,999883789739106446),(1588,136904701681817),(1592,11437553318590417354774),(1593,2576128491667288936085707345477676),(1594,9335178530960543547549),(1595,1121522215793647785),(1598,11437553318590417379350),(1599,93696436884977388666396697),(1601,138554371571901),(1602,2535563671855448907461402672087084),(1605,86321931665544),(1606,125906363785385),(1608,37783433323410447493726256),(1609,119860794368133),(1610,16040706225),(1612,1040435979809603750),(1614,2576128490155799620174094440783916),(1616,71335183677961894102401192),(1617,1040457421293019305),(1622,3969679664935341329451999059053977205614166060),(1623,1031430430090764457),(1625,2435177404754204606468),(1626,9335097462319832539309),(1627,11474446838077608960055),(1630,10330307299411780313096),(1635,118761551708317),(1637,8560320698774741164228),(1638,120960776314963),(1639,136905708339413),(1640,262463237744553761983627837444),(1642,1121523315305275561),(1644,1040457420286312617),(1645,1724914395572043808),(1647,14093884489945752133694),(1650,28412966877248818111520788),(1652,262470492037476332790507159556),(1654,562997787881807901),(1655,1067474069577007261),(1656,1121531562515169449),(1657,6247229765882061438279230744051718),(1659,864795044384989340),(1660,15089819494548301324294),(1661,11437373172956055117849),(1663,117661570228361),(1664,9076870068535266394247),(1665,126457663250599),(1666,7121294490099581730973),(1671,15237433991081509568537),(1673,15386372553602752987186),(1674,99517749035069),(1675,9445732881968514990237),(1676,1121515618052923526),(1677,1387199398966370354),(1678,267426484283635823224025423897),(1681,68916889258320926755881092),(1682,15384967400829514850329),(1684,37783433354955438108090450),(1685,1531279404348096532),(1688,10330424396850718212115),(1689,15385039467769401614361),(1690,117110270566547),(1692,1711436585126060123),(1694,1711436585125765173),(1695,1441220604597878829),(1697,32038563591344653896835078),(1699,1477237858758156356),(1700,3910970977696532979718),(1701,14905541226988472623148),(1702,15385147574503235821645),(1703,139104060186781),(1706,119989097627488584571437060),(1710,1531279404482338836),(1711,9335079421529151504541),(1714,14093884496544365289527),(1715,123615875171909663994355733),(1716,2150158273491163044394182490865668),(1718,11363649248705133256724),(1720,6715425574331791884309),(1721,74357498236005667501957255),(1722,9076667379610442629270),(1723,9445602262733498425506),(1724,227056332455986),(1727,1720444882952634415),(1729,7305658333200229924999),(1732,119688268305299409180672066),(1736,2150170653798250262905154383044652),(1741,119860593524904),(1743,1387176309222187044),(1744,3911160158018880258092),(1747,756690507694350397),(1750,1540278906819895303),(1752,77380587633862830282473629),(1756,972870438983245969),(1757,13134644787616005259300),(1758,1040457421158785193),(1760,810736453813968917),(1762,6494042131851214160008),(1766,783720904035377307),(1767,76472675441733133845897361),(1771,93702597984902519279960070),(1773,11363649248705133297709),(1777,76472675441738631538278557),(1778,161632437460998),(1787,12101532537847171039300),(1788,1720444884831682607),(1789,8191345248616529993875),(1794,11363685274753373192237),(1797,2535563671855448907461402336337926),(1800,32038895686787773938122796),(1805,8597155608787969900697),(1808,136351724003460),(1814,9076843046387410387110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711032 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33621a3c01307c1 0x9b21afc80b19ee 0x213c2c781cd1c42 0x14409a426d913a) (w 0x163c2aa8ca30ec6 0x15fc2268346826b 0x127420383c50b06 0x17d42ff86310c5e)) (q (w 0x97a1a3c58f0aaa 0x97e2848db10bea 0x8040a483c71c41 0x22743008509109e) (w 0x14242ff8647093a 0xbf444e414986a2 0x5c42fc8607030e 0x108c215849d02fa))) (q (q (w 0x101c0a4864b0fa2 0x14d45f28351067a 0x5263f9850904be 0x5f635188b30261) (w 0x3742ac81491039 0x3740a48816830f 0xd7c1a3864e8293 0x163c28485550782)) (q (w 0xd1c136864e84bf 0x163c28485550782 0x3740c3814904be 0xd1a0a4c4a1005e) (w 0x37440341878a12 0x4c00b83aa84bf 0x9b61e583c50816 0x2fa400b83af0939)))) (q (q (q (w 0xcf62058013001a 0xd4470814910dd 0x3ec092822c8293 0x35a2116c0d101c2) (w 0xd1e1fb83f5076e 0x21c3ee83cf10a1 0x378c05f81cb02ee 0x87a043c1a71462)) (q (w 0xe9c25240bf822a 0x54436c4351874a 0xa6413e818f1c42 0x8d40d3884f012e) (w 0x8b4098435f86f2 0xd1c39487150d5a 0x1f7c0cd846100c2 0x23dc043858b06be))) (q (q (w 0x146428d81a7026a 0x34407084a10a2e 0x232c483803503fa 0xe9606e881d109e) (w 0x80405b8425093d 0xa641af85370a66 0x30f21afc1a7012e 0x2a3c4988471076e)) (q (w 0x5f6030817d128e 0x1a3c34980910155 0x3ec11686710e22 0x118403080c102fa) (w 0xd7c3ef819b0526 0x23dc043858b04c2 0xd40fe80d101c2 0x207442788cb120e))))) (q (q (q (q (w 0x9b424f409181ba 0x1d8c1ee85330a46 0x15542c78ca3026a 0x7f425081a70122) (w 0xe9406e881d006a 0x524017889d1162 0x46c15385828123 0x20fc5bc8605127e)) (q (w 0x152060c613041a 0xf7404f82110236 0x1fc13683ab00e6 0x5dc55f849d0106) (w 0x28c46f185ff0c5e 0xf2c1d5405585d2 0x181c15e811b093a 0x15602a883f16f2))) (q (q (w 0x1542cc80c1010d 0x20fc0434055834e 0x26b424f860704da 0x15429985290a46) (w 0x7f4250882504be 0x216c017803501ba 0x238202ac0910292 0x61a02ac055006a)) (q (w 0x6f43278be50b7a 0xdb427b40739a9e 0xd240bb8cef1252 0x193c2ff849d037a) (w 0x20741a48515096e 0xd444e884f11c2 0x199c02a802f01ba 0x2a0202ac88700aa)))) (q (q (q (w 0x20e28a862f08ee 0x18b418386b5028d 0x117463983fb0632 0x21c1a38ddb04c2) (w 0x1454427890711ee 0x26cc01a88e1103a 0x2042043c51b0a32 0xacc6f182831a36)) (q (w 0x21c2aa858f0aae 0x241c15582dd0192 0x26cc37c8515109e 0x1bec3c587250dee) (w 0x1bfc3df851b034e 0xd4470881d18fa 0xd8407e89830fbe 0x23344138abe810f))) (q (q (w 0x2854408806503ae 0x15540e685571bc6 0x21c2c4858b11ee 0x26cc28a884f0556) (w 0x20c48c81a70dee 0x238440e8c7d0a2e 0x3f44c187df006a 0x285402b813106c2)) (q (w 0x1aac28b80831232 0x1f7c0d38dcf040a 0x31f437e83611306 0xd4470851501fa) (w 0xd844f0884f103a 0x1bfc3df86fd0ea6 0x21bc45880fd18fa 0x221c06880e101ba)))))) (q (q (q (q (q (w 0x1ca02ac055005e 0x128428a83490cce 0x2074437803511c2 0x15601780dd00aa) (w 0x3f434e821b044d 0x15444340739262 0x224a041c08b00ab 0x15401a80830cfa)) (q (w 0x13143a087f28107 0x22e02a80878cc6 0x20e041803510c6 0x81429882b30ce9) (w 0x278428b8dcf0a96 0x1f4c3a987bf0376 0x31f44c186fd0dfe 0x3dc05e87cf06c2))) (q (q (w 0x20e407e84a10b22 0x7f443180350cc6 0x374409808300aa 0xbe0458035005e) (w 0x15401a808710f9 0x21c489802f805e 0xbe017803511ca 0x118402c40558ffe)) (q (w 0x146423884a680b3 0x19b434d80ee8107 0x9ac02a4087857e 0x114c2a34055805e) (w 0xf2c649833d1596 0x11dc24f83c70062 0x297a045c4c70932 0xa4c3e34091898e)))) (q (q (q (w 0x3060488054817b 0xc2a077c0930165 0xe2a09ac055098e 0xa4c2308b210586) (w 0x1f7c3c5870b0b16 0x22c37d893511ee 0x233405483610796 0x14240d68913113a)) (q (w 0x11e42ff8c1d01e6 0x22e02a84c7170e 0x2a620d84470025 0x154060810b0115) (w 0xf2c3f9408b826a 0x307445888cd0cce 0x42c2638b8708f2 0x221c09a80550116))) (q (q (w 0xd4470808b8de6 0x132c1b888628183 0x15401a808b0182 0x30623b84968117) (w 0x3142011c02303c1 0xbd209ac12d1506 0xfd20a3c5f90c0e 0x2d742c141498f4e)) (q (w 0x61e0ca84e082fb 0x33ea0f0c2b119a1 0x327417141fd92e6 0x89e20583ae8437) (w 0x8b605b825b1825 0x326212dc2510549 0xa44139425f8422 0x31d2135c38d070e))))) (q (q (q (q (w 0x177a0e5c5150396 0x3fc6aa427387a6 0x9ae146826a81ff 0x5f61e884a302f9) (w 0xa0e07080d10cf5 0xa9620f841b0ae5 0x1f1a050c0dd0141 0x161414642a78362)) (q (w 0xb0e2398be0851b 0x65c02e858504d5 0x15f455e857e85d3 0x9ce13984aa860f) (w 0xc2e2c28ab10cf1 0x89219ec57105b1 0x18c439434784f6 0xd26379886e80c7))) (q (q (w 0x77434c83190591 0x376c0ff8cb30da2 0x28b453982e30202 0x40615586ff0d0e) (w 0x2f420eec4ff120d 0x47c25842c98772 0x241c25f88fd07b6 0x2fa218cc89b11d6)) (q (w 0x12641e383cb09fa 0x11d44b6849b0eae 0x1624447435f897e 0x18e43d587790592) (w 0xe9625f85a10b36 0xf063bc858b0591 0x22121e3c1bd18a9 0xfd618b89af064a)))) (q (q (q (w 0xfd45d483c10f55 0x13c440d83c7115e 0x242c25f83a509ca 0x16945648d02874b) (w 0x23d408f84bf0962 0x4641af88dd074a 0x226c4758907097e 0x149c47581dd0632)) (q (w 0x47c17b411991d6 0x280c24441dd86b2 0x362427580868633 0x21e15f86730e5e) (w 0x25543d888350cb5 0xb2c1d486e90d0e 0x151a1afc6250556 0xdfa1d2c52309fa))) (q (q (w 0x105c03d437f8a52 0x15f4029821280f7 0x17ec54842138afe 0x1bd431f43a98bea) (w 0xcbc07484f10596 0x1aac4e58afe8783 0x3a46108b8a878f 0x1004202846687eb)) (q (w 0x105e4db8d2a8817 0xbf2214c1b111a9 0xd443f405380a6 0xd4432443990fa) (w 0xd4476447390c6 0xc4e2928312896f 0x76098801d0259 0x1386194831d18e5))))))) (q (q (q (q (q (q (w 0x1a9c5a5801d0cf5 0x13de385870f126a 0x13ee1368507092d 0x14c61d683af095d) (w 0x14d61b086251921 0x14de44a80351125 0x15da2abcbdd0e15 0xa1416745718b1a)) (q (w 0x161611a820d0f2e 0x236c08682f110c5 0x6f458683988b83 0x79403587608b87) (w 0xd644c187d30236 0x19a430288a705ea 0x1644104825511a6 0x183c41c80f311b6))) (q (q (w 0x218c2e087f50942 0x177c17888da8bbf 0x45417845df90c6 0x177e43185df11b6) (w 0x7f22d1c02d0b45 0x16443ac41fd8556 0x2c00a88450bef 0xe1230cc97f0022)) (q (w 0x4419a462b864a 0x21143ac81d503a2 0x543f3884f0c32 0x37da30cc0110016) (w 0x105427a462d8822 0x14764b5851c8c5f 0xf8a244c46f0911 0x73c56e46318886)))) (q (q (q (w 0x1b9c14a464383aa 0xd945e946458d32 0x192e1b381568c93 0xed61da85b31241) (w 0x127a326ca9b1899 0x74471646518a16 0x746305823903aa 0x7420eac41d0a91)) (q (w 0x4400580150bee 0x4400580150ee6 0x8e627e854883a3 0x1076149819b0719) (w 0x23322fbc50b134d 0x54005801103a2 0x461638dba8017 0x9f20e8c9d30ac9))) (q (q (w 0x139c31e465f823e 0xb8c02d81e08cc3 0x1be4098801d1696 0x13b41da41e18d4e) (w 0x34c0718678876b 0x15f414085d08ccb 0x2c0446642818b06 0x19f604b8b0c8ccf)) (q (w 0x125a345c4bb092d 0x76c6cf468f8a16 0xa02348cad5065a 0xeb41d8860b0b22) (w 0x1d643b9800b0806 0x15b41638a788807 0x25d43bb893b1a56 0x1b5c4cd46978772))))) (q (q (q (q (w 0x15f410485988d37 0x131c32845878b0e 0x194620188cc8b33 0x12a2359c5211065) (w 0x332c50846b58bd2 0x352c6bf86e08d77 0x17a42f387088d7b 0x19c2376c6390db3)) (q (w 0x33ec00246f981a2 0x1616e80c914e6 0x1936235864d1259 0x32e065856f0935) (w 0x15be23184650ed9 0x24541fac32f07e9 0x9aa380c03508d6 0x127a135c0f50616))) (q (q (w 0x1124058430b8066 0x2a0c09844498176 0x2c32384c0fd143a 0xc9452547238536) (w 0xac5bb830a8e53 0x297468280ec8e6f 0x35d415d823c8ea3 0x16c02081308eaf)) (q (w 0x15862b08bec8ec3 0x1d8e28985030019 0x1da630883db1609 0xc2c28384fd0019) (w 0x1dce2aa87a08edb 0x1e0606e832f05a1 0x5da0d0c1a11bf5 0x7421aac17106aa)))) (q (q (q (w 0x349424583170bda 0x17520e8c9750eee 0x15542b845218a42 0x14ae295826c8ae3) (w 0x4ea2eac5030931 0xd0c641478f8992 0x65c06e8a4c8f3f 0x10f432d47a18556)) (q (w 0x1044aa80871312 0x13cc385802501aa 0xe1c3948a4d02f2 0x189415589e913f6) (w 0x9619583610f42 0x126424d853f02a9 0x126401688528083 0x142c2cc8c2f0282))) (q (q (w 0x32c16b4087836e 0x4ec61783ab018a 0x31624c849b0a7e 0x30bc616853f093d) (w 0x11e41d78a8705ae 0x102062c0c50c0e 0x1060628737168e 0x23426b842b0af5)) (q (w 0x343c5a284aa811b 0x29ba062c0fd1262 0x285c4c440cb89fa 0x6442c40d59096) (w 0x11942318a6e82ab 0x132c1b888588857 0x1b6469444d79106 0x29442f581788e53)))))) (q (q (q (q (q (w 0x1e9e00c887c8e6f 0xb3a3d4c5c91909 0x16162568585163a 0x2fbc08e81170a61) (w 0x14c61b08874822f 0x10e23e0c4ff1111 0x10e644487c10de6 0x21623e0c5270a91)) (q (w 0x1e9c43f47c58e62 0x1e9e44284bf098a 0x15d42bb84230b45 0x162c44045a383da) (w 0x1ed63da891a8f9f 0x2f7a3eec151031d 0x162c5308acf0bda 0x1f9e44089ff0b5a))) (q (q (w 0x1c8e59287231149 0x220c33484bf0f89 0x162c0aa47c5910e 0x2ba461c887d1102) (w 0x220c3058669110a 0x5563e2887f110e 0x1f1602f805b0ce5 0x1fce08f81a50319)) (q (w 0x203e1ca867d031d 0x183425e8475095d 0x20460d1818e895f 0x207e18b8a8d1095) (w 0x197a042c0850859 0x1084065442d8346 0x11d43b4849b121e 0x140c54040cb9106)))) (q (q (q (w 0x32e06588868843 0x29c232fc093016d 0xa6e14d8a0f161a 0x32e06584bd110d) (w 0x20963bb893b14f1 0xf32413c2850ba1 0x27f2419c031084a 0x1ddc4ba83b90b5a)) (q (w 0x352c20a86e4906b 0x196c31d863d0a36 0x25543d88c5312f2 0x20fe31286e90d0e) (w 0x9da37cc0e10df1 0x4ba13bc30904a2 0xa1417e48419526 0x210e309820d15ee))) (q (q (w 0xc2615a830905a9 0x31e18480c716e9 0x31c304830d135d 0x31e15a85550c26) (w 0x7c42ba825d05b1 0x8f408a884283e3 0x155400a80c703e2 0x8445424015856a)) (q (w 0x31e15a85550c26 0x54063821f0eb1 0x5600582b516de 0x31e2bb8ab50755) (w 0x31e06381f30ca1 0x87e30983df1ae5 0x21c440384f10c71 0x163c2c6886e8613))))) (q (q (q (q (w 0x319a00ac015061b 0xeb21d5c1510a46 0x10142e843ad822a 0xd43fb48538b52) (w 0x118c05a48578fea 0x3a42dc486d8132 0x9b42b945b98d0a 0x228e23583f490f7)) (q (w 0x219225bc4b711c1 0x37e427048b980aa 0x1c546a687bd070a 0x18943aa874d0ea6) (w 0x35942eb80189177 0x1e9437f895518fa 0x189429a8b370f62 0x2f5c69c899a8baf))) (q (q (w 0x70c18948bd9312 0x231606e8cbc9183 0x233e1718de505c9 0x19b4332846f1a55) (w 0x16c02f86c90d9a 0x34c07186728cdb 0x9bc4bc46c99b12 0x141c3ce426f9236)) (q (w 0x28dc17348d589fa 0x73248bc46b01fa 0x93403d41cd8b1e 0x9362938ad080f7) (w 0x258a48ec2c10031 0x11ec35949258356 0x1a3e262868e88f7 0x2752359c615179d)))) (q (q (q (w 0x11dc210492b898e 0x45e30881168843 0x16e23f9c3730fe5 0x68c13e45b9865e) (w 0xa6e0dc829a84fb 0x161a418c3511061 0xd4413945878c26 0xd462c585ae84e7)) (q (w 0x22220e8c0e503a1 0xd522d7c80101ca 0x194249cc71719de 0x5440a68945801a) (w 0x36f40f5892e928f 0x8d45b6492f8aaa 0x189c268863c9297 0x4c407c8cf8929f))) (q (q (w 0x33e4698495b8266 0x256c02f805b0cf6 0x14441a7817692b7 0x25a63128ace92c7) (w 0xb8a4acc32f12b1 0x5d2180c3030602 0x2584586830380fe 0x336c6b2496b86ea)) (q (w 0x36424b6c19706c2 0x313467d84a7086e 0x25c607e89351262 0x25ce1a086690731) (w 0x75629381d51665 0x334328807d12c5 0x53463349638376 0x236c379890092fb)))))))) (q (q (q (q (q (q (q (w 0x1f024bfc8e9006a 0x12fc3318511034e 0xb2a3e0c90112fe 0x25fe15582e316ca) (w 0x4ba11cc5230471 0x26060308c3f1516 0x240a4c4c58b02bd 0x40c438498d86e2)) (q (w 0x3f43b5889e8207 0x23bc43881031002 0x22242d787f08ed7 0x15542d1892f0b5f) (w 0x57c48a858b11f2 0xbc412a889f12ba 0x21c448589030b22 0x1dac47181031002))) (q (q (w 0x13144c6410391de 0x40e43881030ed7 0x21c22e6c5cd10e1 0x16bc44f476b8ed6) (w 0x15542d188d3125e 0x240c2c4858b11f2 0x48c3b588e302be 0x40c07988711216)) (q (w 0x23bc2e6891512ba 0x36e2081c871020e 0x12fc4c64107837e 0x289a081c8710206) (w 0x63a2d7c19b0526 0xb6a061c1910186 0x25cc1cf89db1362 0xe7e1f08280831f)))) (q (q (q (w 0x138e0a8850109c5 0x7ac65789930445 0x1dae08189108b9b 0x2fb41fe8007158d) (w 0xd523f8c5550502 0x30dc2ba883303ce 0x3392400c5551272 0x22265c2894302fa)) (q (w 0x23e62aa85a3125d 0x2d1a481c60703ed 0x2d82485cb8f0056 0x19a40c749158e42) (w 0x2c1a0c7c1bd0682 0x25e249cca6f07c6 0x13b4694494398e6 0xac40bc45b78b6e))) (q (q (w 0x3f41bd495d863a 0xf448b80f086f7 0x3f4098812d0076 0x2ada000c0010006) (w 0x24c417382e30086 0x1a7c00086a3126a 0xe1c147832b0466 0x25741bd8d3f0716)) (q (w 0xa3c6a4400181fa 0x34fc01ec38b0077 0x1aac49a871305ce 0x21dc4ae88850d46) (w 0x62078c43902aa 0x1c2c49a800507d2 0x257442c803b0716 0x3c400e812d0262))))) (q (q (q (q (w 0x21d407e88850002 0x55443b83290656 0x2adc17140058872 0xf201dc9351262) (w 0x2574002803b0e16 0x21d407e88850002 0x10e40aa88770652 0x151c23b842a800b)) (q (w 0xf6262850b0932 0x1994161887d0a2e 0x1b843a981bb0ce6 0xa3c37e87c90dba) (w 0x1435082e70526 0x257443c884b0652 0x4078812d003a 0x21d407e8439110a))) (q (q (w 0xfea002c15510ee 0x24ec2d98437129e 0x13dc528830f0076 0xe1c2f5870b0e1a) (w 0x2214000800502f2 0x55443b843910f2 0x3522000c87501fa 0x24d44aa82e71bf2)) (q (w 0x2bf41e740058c4a 0x304028804f1106 0x151c232842b0756 0x24c00384c50a16) (w 0x82c57e88808183 0x3c61e888830b16 0x6423588bb0952 0x252428b80c110fa)))) (q (q (q (w 0x21d407e8879110a 0x1f240c9843910b2 0x40cb88090336 0x12a2060c15510ee) (w 0x3f423589491176 0x2ffc40f878c8467 0x21dc21c84c50a16 0x359c097430f82aa)) (q (w 0x8cc1da83e907f6 0x1464187887d0032 0x221406089490a36 0x216443a80fd10f2) (w 0x66c3e481930872 0x21dc1c181971012 0x1a8c3d2800102aa 0x11ac6d642338e7e))) (q (q (w 0xc3c498800510fa 0xe0c44580c10466 0x3f4442831d0652 0x1f240c9843910ea) (w 0x40cb88090336 0x20b2002c15510ee 0x1bdc5c283d51a9a 0xcd40fd82e7122e)) (q (w 0x128443c88830aaa 0x142eb88810c4a 0x146c42c888501fa 0x21dc21c89490a32) (w 0x2862119c87502aa 0x30407885db0076 0x21d407e86250466 0x221442c8019000a)))))) (q (q (q (q (q (w 0x2522002c88b0872 0x21f4445803d0a2e 0x65c3e48809000a 0x21d400081930336) (w 0x60aa88770872 0x442c8cd51105 0x31843e74005898a 0x64441803b85e2)) (q (w 0x4002887d10b2 0x128426b87eb110a 0x16298888a8003 0x40aa887719aa) (w 0xec002403d9106 0x21dc441803d0f4e 0x216400084a102aa 0x1eac23484de8003))) (q (q (w 0x13940b786390392 0x20cc1e485ab1906 0x15c42ba88010766 0x18dc0d3811703da) (w 0x12fc2c9888f0c1a 0x24e2002c8830aaa 0x10ac232846308f6 0x20a429380048077)) (q (w 0x32c43e84390c4a 0x443f88591116 0x13c44fd400582aa 0x20244258c56807b) (w 0x164c4478875000a 0x1fac0aa887710b2 0x32c43e84bf09ae 0x10e4000887f1116)))) (q (q (q (w 0x1f9c5328968800b 0x5c2060c8810c4a 0xec0a8811700fa 0x149c0d885470856) (w 0x139427888091052 0x220435b87c90182 0x1fac0aa8877000a 0x10e425f860d09ae)) (q (w 0x21fc44580cb10fa 0x107c2bd40018002 0xee46982f0800b 0x17c33685ed1819) (w 0x65c060c1331a56 0x3c602f83f68197 0x77a0aac0f917b5 0x444341c98cda))) (q (q (w 0x8ce5ad8a7a8003 0x2178ca7b0001 0xd0c000430f995e 0xe0e1de85648687) (w 0xed62838c65092d 0x236220fc5f90b4d 0xa6c6e2442b8d0a 0x118c13c4437961a)) (q (w 0x10e62818acc84f3 0x327224bc3751619 0x194226bc9231876 0x3f44bf44df820a) (w 0x256454188c48a07 0x138e29184e28a63 0x175e0de850b0a91 0x6260c684530311))))) (q (q (q (q (w 0x126024804705e5 0x1782229cd3d1335 0x176e48f857504ba 0x178631589f9181d) (w 0x2b2426284bf0a6d 0x15d40f98ca08c57 0xff450885c5079a 0x15f411a820f07c2)) (q (w 0x7ce2aa82130afe 0x202a107c0510321 0x24bc00088010b72 0x19a42a185390b46) (w 0x18ac44f858d0aaa 0x216c56484c51126 0x288c24745a39872 0x19b62e087f48c57))) (q (q (w 0x286c1e58427186d 0x109e2c68555136a 0x1a1616580d119e5 0xea34fc5c51941) (w 0x82463b8ca30b0a 0xe7a2c2c58d0aaa 0x9640fa83fd000e 0x182c61b85711422)) (q (w 0x2b220fac58d0aaa 0xf240064259897e 0xf262f58c0e873f 0xbac61c85430321) (w 0x16a430482eb85de 0x1a7c004823708fe 0x1014227844b079a 0x131468c81f507fa)))) (q (q (q (w 0x15fc108857d002a 0x2b242aa860b0b1a 0xbbe2268d188423 0x214c23f82eb106d) (w 0x1a7c56382370012 0xff4202845108aa 0x182c2c18281041a 0x131400a858d0aaa)) (q (w 0x3284211869e8013 0x7d40048b1d046a 0x84400a858d0aaa 0x262d182591592) (w 0x2b2400484cb1171 0x262d1801504b2 0xd520fac6f5181d 0x1614004420d834e))) (q (q (w 0x12b401d40098b46 0xbd417986050f46 0x164444782090c16 0x114410484b88077) (w 0xec1428b1d104e 0x22a44c488aa8423 0x93c1bb4237915e 0x1814005827705a6)) (q (w 0xec1428b1d0f46 0x2c443f1424f8b22 0x1f0c42342eb9006 0x5cc53182eb0b72) (w 0x6040f283b100d6 0xd64235811b022a 0x9dc3028c1501e6 0x14e42a1803b0016))))))) (q (q (q (q (q (q (w 0x40c0008325111e 0x177c2c88b9d0cc6 0xbae2c8888f098a 0x23c42d686250bc1) (w 0xa2c01d835905d6 0x16445ce86630206 0xc0c3eb42eb8002 0x260c40b818106ee)) (q (w 0x23643fc88fb1702 0xd6419282eb11ce 0x9dc3028c1501e6 0x40c262803b0016) (w 0x2e7429c85430cc6 0xbae0008591111e 0x93c1758237114d 0x2c305836b098a))) (q (q (w 0x1e8c4478b9d0412 0x2401d8285163a 0x2fa108c2110b22 0x84423e8229008e) (w 0x181460a82090016 0xec1428b1d0f46 0x181460a810d0b22 0x16441428b1d0f46)) (q (w 0x65458b40478076 0x1f342c580dd08c2 0xbac3f788ab101a 0xa4543816f0002) (w 0xddc3ae805700d6 0x4540c0817b03ca 0x824005836b04ee 0x43407983d1173a)))) (q (q (q (w 0x1644447803b095a 0x11f41d640298c16 0x1644104800b0052 0x15fc167893f00a2) (w 0x182c1048047138a 0x1942014c5910012 0x1bb201dca8d157e 0x162c394404794ca)) (q (w 0x2c5440540bf8b5a 0x70c1518ba7164e 0x15943e581d70bce 0x1c843bd8c3f1b76) (w 0x22346ae88350e8a 0x1dac0228d710b5a 0x11ac48e801902be 0x225429b858b0772))) (q (q (w 0x132c25f88930fda 0x226c2c8800b098a 0x15a40148009112e 0x57e60582408053) (w 0x216a0bdc4650a9d 0x1043f441818052 0x2c4d0860b0c3e 0x21720e1c1810052)) (q (w 0x5020f2cae90cd2 0x1f1c0df878f1856 0x2eac3d6878b105e 0x79419287e910e6) (w 0x60430581c30002 0x1ebc53c41bf8052 0x70e3a289cb0ef6 0x2eac3d5897b1ab9))))) (q (q (q (q (w 0xee40e18d5c83cb 0x21940f288728423 0x79619280290e8e 0x15c034851f0f8d) (w 0x6dc5b8814110c2 0x1fa40f280e9100e 0x6040df866d0052 0x2cf40db8b6883cb)) (q (w 0x8a60008b230d06 0xc5c1148b3d1005 0x288416a81f703ae 0x8a600082b50cda) (w 0x8a2120c3290dc5 0x6fc014800903ca 0x271c42e41bf8302 0x1fa40c081bf0052))) (q (q (w 0x6dc60f41bf8052 0x240df886683cb 0x132c3f441bf8052 0x6fe01481bf0453) (w 0x12fc432858b0421 0x7d416542118b5a 0x93e19285f10bd2 0x162c1dc81c31a55)) (q (w 0xf2416541c38b5a 0x39412781c284ef 0x57a165c5ad064a 0x16b4192858b17ae) (w 0x2194439885f10d6 0x1ab4343878b049a 0x21ca167c7b10f5a 0xb3e19282cf1756)))) (q (q (q (w 0xbae231846517d1 0x246c2538ad91a95 0x76c17585470a2e 0x217c435858b1b76) (w 0x1e944aa89310766 0x10743e387ab0ef2 0xc945d587b10e2a 0x11a423b8873034e)) (q (w 0x243c24c849f10ca 0x142c16780e101a2 0x219c1658863098a 0x118441a89f083b7) (w 0x229414587c70b16 0x217433481bd164a 0x16b40ed800b062e 0x24014818110ce))) (q (q (w 0x2452167c1bf01ca 0x1f1c69983b91526 0x6f431087230b12 0xb3c42e82110cd2) (w 0x60443381db0016 0x6fc07280090052 0x217457d88628423 0x2430581db0422)) (q (w 0x76e0df81810052 0x2884285830b03ed 0x2cf20fbc2b5098a 0x288416a81d7062e) (w 0x46c5b34211856a 0x219c1088872859f 0x76c00081f710c6 0x76e01481810012)))))) (q (q (q (q (q (w 0x16b4278804711a1 0x7de15a82ce808f 0x1ebc2b68be70c7d 0x23443a289cb0ef6) (w 0x218c1dc84f10db2 0x21b405e8ae68423 0x1db44a5825b0e2a 0xb543cd87b104ae)) (q (w 0x1d64195863b1442 0x21cc0fb885d0c4a 0x844262858116e6 0x219c40385ad0b16) (w 0xa40c08009056a 0x7de0ed81bf0c6e 0x1a1c432828f02bd 0x1ec4529824d0d5a))) (q (q (w 0x21743128bab032e 0x182c574866910e6 0x219c2d6885f10d6 0x846403832f01ba) (w 0x84212bc4c516e5 0x6fc01481810012 0x260fb800103b6 0x2440385b910c5)) (q (w 0xa40ed81f70002 0x204c01a88148013 0xa427f84728303 0x40c1a480090206) (w 0x1c0a004c0290012 0x177c46b402999f2 0x76e1a987b6837f 0x23ea0fbc7630931)))) (q (q (q (w 0x243448e858b11f2 0x23c42c880350902 0x19a40de85028423 0x1bc44968325116a) (w 0x1c041e388210dfa 0x132c40180fd01ca 0x415580350ed6 0x84647880090422)) (q (w 0xdc212dc6690e61 0x96a108c8730422 0xdc443942cf897e 0x84610884bf05d7) (w 0xbaa16cc2b905b1 0x84610888e5098a 0x88a175c66904a9 0x12ba111c205052e))) (q (q (w 0x2eea194c3db0a5a 0xd262d687771276 0x3b21a9c0fd00b9 0x9a452340ed961a) (w 0xdae26f813a86ab 0xeb63fa84c506e1 0x25542bf85c71ac9 0x29044fa87a503f6)) (q (w 0x182c56f43b18c4a 0x112e3fa83c98b22 0x182c2258ac50759 0x2b5422943ad8b22) (w 0x182c334861a8897 0x13c436c8b26889f 0x402228c58b0b5a 0x1cec38687b71746))))) (q (q (q (q (w 0xaac16e80c9117e 0xd84312832508d6 0x156c0fa8a1c8203 0xc9431281010aba) (w 0x8441b08389008a 0x2415583ad08d6 0x41c3ea40458002 0x132c10885350526)) (q (w 0x11419280090fee 0x31a440b40458002 0x30bc16f41018fc6 0x6dc5b88ac918b6) (w 0x13946e08800820f 0x7d63fc85550762 0x12042c8860b020e 0x24155863705d6))) (q (q (w 0x3a40808211064a 0x7d2083c3ad0002 0x164430581070996 0xaac31b82eb0902) (w 0x40410883250012 0x4061d6800101d2 0x844080836106bd 0x11400083250012)) (q (w 0x1fdc28287f8808b 0x11456f80890ffa 0xeb424085910c16 0x2b2411b40458c6e) (w 0x1143f78adb0996 0x11617583ad0b22 0x11408183c910ad 0xdc2022c3ad0902)))) (q (q (q (w 0x3592022c045097e 0x17742f3878512aa 0xd1c2bf4101924e 0x1a5a083c407047a) (w 0x16b41a488350906 0x19a457141f58b16 0x1fa2114c0450452 0xd8442e42df808a)) (q (w 0x8a402280090422 0x16b41dc8824868f 0x92e1258cac8713 0x3428686750a89) (w 0x12c425983db0bfe 0xc5c29a43ad97de 0x100c0348b4d017a 0x79461781410572))) (q (q (w 0x2fa034c4cb036e 0x1eac3bc85650bda 0x201c18484f1017b 0x218c2d683b900d2) (w 0x18742c4804110ce 0x1894004860b15be 0x11430c83370206 0x10616f84cb1592)) (q (w 0x64c37f809d0275 0x16b459b8a510f62 0x443383250c4a 0x242658ac90082) (w 0xb7c1a383370206 0x8a442e8211008a 0x1ec45d54041808a 0x6ac61840458d0e))))))))) (q (q (q (q (q (q (q (q (w 0x11dc2ea40698986 0x6ae5558570813b 0x218a0f2c2d50001 0x37c53b42298772) (w 0xcac5c042d589e2 0x36006822685bf 0x1d62113cda710e1 0xc2c5a3430986e2)) (q (w 0x2ffc184830b8932 0xdc44818be28613 0xc262c68309000e 0x187a19bc6070679) (w 0x2942184c60b0612 0x18c40385ad032e 0x217219ec85d10ce 0x2113c33d044e))) (q (q (w 0xb7411343098612 0x142c1b880410012 0x142408182110c4a 0x20dc11d84da867b) (w 0x19442ca82b90426 0x155400482dd0c16 0x15841fc42138b1a 0x1da41098d0107ba)) (q (w 0x109c508849304da 0x14fc19e85550b1a 0xdc400482dd0c16 0x84e284850709fa) (w 0xb741088625044d 0x40c1b880410012 0x84c284850b0e82 0x89e00989448427)))) (q (q (q (w 0xc2430583f10425 0x140411342138002 0x89a184c50f13a2 0x6ec0bd4017802e) (w 0x2cd4189801682f7 0x25a2113c1bb02f6 0x17ca05ec5ad017a 0x2322189c5650ef6)) (q (w 0x194a19ec389062e 0x1c4c2d580631792 0x17b435586630aca 0x122c060810309ca) (w 0x25d43bb8835091e 0x162400482dd0192 0x219c114804110ba 0x84c1b888630b1a))) (q (q (w 0x1a943af82a68183 0x2174091818b0182 0xdc4109804110c6 0x357c08142a7834e) (w 0x104431885d0d6e 0xdc42c688670426 0xcf21a3c2a70002 0x357c081834909ca)) (q (w 0x84c11488630b12 0xdc4153858d10ce 0x10c41f642a78002 0xd263c3872108b6) (w 0xfec273846d017d 0x16b41a483d908ba 0x89a1d8c71d0e42 0xec408186630a22))))) (q (q (q (q (w 0x1f1c15386a512b6 0x2416e80c9068e 0x104431886b0b12 0x163443382130452) (w 0xeb2153c4a106e2 0x40c29086630a4e 0x256c02e83b101e6 0x62c40380c10d4a)) (q (w 0x48c064860b054e 0x162400482dd0016 0x104431885d10d6 0x163443382130452) (w 0x261a060c4a106e2 0x3243db83490a3a 0x13b419e818b85ba 0x189405e84e509ce))) (q (q (w 0x258c08185ad0422 0x1f1c2938117000e 0x64c0cb819b100e 0x2c00484a10182) (w 0x218c42e886b0b12 0x219c10982290082 0x30600083710b1a 0x1d341738dad03fd)) (q (w 0x40419e85cb0dee 0x36242a386d308b2 0x18c4a48b950a2e 0x162416e80c90422) (w 0x13942d680fd10d6 0x1f1c0dd846b017e 0x219c3ca88070d6e 0xdc400480410b1a)))) (q (q (q (w 0x304432847310e2 0x217443188670452 0x41b882130b1a 0x5c403e846680c7) (w 0x281a060c007128e 0x18e30583f100c6 0x4062c685550355 0x113402688270321)) (q (w 0x1fc40f982ef00a2 0x198c2a185330112 0x2416e860b1872 0x12fc2c680630002) (w 0x164430d408980c6 0x64625f8062822f 0x35746268dad0051 0x25d4569893117aa))) (q (q (w 0xb7406486a50d46 0x1b24530402988d6 0xf541e9846b1aba 0x17ac51580d68357) (w 0x1b546c488cf0552 0x38c06986650ce6 0xf4c23580fd0002 0x6ac3a486ff07aa)) (q (w 0x2416e80c90082 0x16b419881c281a7 0x250409783e907ce 0x6ac3a2878b01a6) (w 0xa423582dd0192 0xa6004804101fa 0xe2449982450391 0xb74064858b1b76)))))) (q (q (q (q (q (w 0x357407183b90eee 0x3f4254874d12ea 0x24020802908d6 0xaa40eb8d148053) (w 0x24ec39c856b1752 0x166c1dc846b0eee 0x842069c59f0b42 0x167406987b71aca)) (q (w 0x18dc00080290b42 0x8dc30d40298012 0xa442e860b0b22 0x36ec18b8b1a8053) (w 0x162c1dc87770712 0x13b4273818b01a7 0x162c2d68625017a 0x23ac45483b90422))) (q (q (w 0xa600080090052 0x198c01a811710c9 0xa630580290206 0xb8c6d68df91a85) (w 0x1d343db8d3f05ce 0xd84312870d0dee 0x1b8c130840881af 0xfec2a987390562)) (q (w 0x24ec2098a570dca 0x2e5428c881701ae 0x844312894905be 0x23d400082dd0192) (w 0x1dac004804101fa 0x239c433846b006a 0x64404480291156 0x1b3c52b81de8053)))) (q (q (q (w 0x159c06b83fb1276 0x3242f785f117fa 0x16b4312858b05ba 0x17bc2d6858b0706) (w 0x35e2f880d70eee 0x171c297855107e5 0x2f5c6b288bd0496 0x1efc5d68a570c52)) (q (w 0x1bfc3bb893b0f16 0x35c17186f70df6 0x25242d6851b0a32 0x40c2c5862506c2) (w 0x164430d86630422 0x235c46c80fd10c6 0x64401488a711ba 0xb74064860b0112))) (q (q (w 0x22a2014c0410012 0x2fe41744089897e 0xb74064870d0d4a 0x131401440d7832e) (w 0x63c403402980c6 0x4014866904aa 0x954620806281c7 0x210208bc0290cd2)) (q (w 0x2fec3a486ad15da 0x38c08b846b01be 0x40c020800901fa 0x19a400582550a76) (w 0x219403180010052 0xa43348b0104aa 0xee42c580bc8053 0x36009800c80c7))))) (q (q (q (q (w 0x55a009c58b008d 0x192c32d40478b92 0x3243d787bd0c72 0x272c324862505ba) (w 0x842071c73f12aa 0x45e2e380090c92 0x1f420c5c3230f41 0x1f5432786750eca)) (q (w 0x1c343db85af0566 0x60428881a703a2 0x11cc41e858b0316 0xbc47388d70772) (w 0x7ec1b081230582 0x164407b808913ee 0xaac33184c508e6 0x10409182c1005e))) (q (q (w 0x742044c0090052 0xee424784e50b16 0x198c26288d701ca 0xa4160802f11ce) (w 0x1bdc4ba80410246 0x30e2017c2110112 0xbe25f802f0cc6 0x17c55c8a830589)) (q (w 0x1bf4355812e8113 0x226070808881ef 0x38b2017c02f15c5 0x7ec6a4818184c2) (w 0x139455288408317 0xbe331802e831f 0x31f20c8c1970049 0x3120d5c625196e)))) (q (q (q (w 0x24b4374893502fa 0x237a0e1c2ab0c9a 0x148433481d51182 0x229c46b87d3097e) (w 0x8bc1828dd68393 0x1b4403d81670296 0x29ac338868d0d62 0x17a423683c10776)) (q (w 0x72427883f5091e 0x3d407c8193032e 0x14c4097813301e6 0x37416e80c90c16) (w 0x1aac3748935065e 0x256437889cb0d72 0xa4155802f0206 0x28b203dc0410012))) (q (q (w 0x52c11783051966 0x49c53581650d62 0x37416e80c901f2 0x1ae43748935065e) (w 0x49e15589590de2 0x49c172835512a1 0x123c236846f0042 0xb7406484f107ea)) (q (w 0x272c374893501ba 0xa415589590de2 0x842010c0410012 0xb3c4538197004a) (w 0x8446e88d710c6 0xa4017810300f6 0x218a010c0410012 0x9b45f4407b84b6))))))) (q (q (q (q (q (q (w 0x243c24d84fd0a0e 0x22a2093c4750ed2 0x239c3a086690322 0x1ec409388eb1756) (w 0x2415589590d0e 0x84014832f0082 0x131401781030422 0xca40fb40218042)) (q (w 0x88a0a5c475097a 0x8d41028297129a 0x1114234818e82cf 0xf6c5e687691182) (w 0x2cd40ea8d9b0a4a 0x10401480e5037a 0xb3c4038669097e 0x12fc3348740831f))) (q (q (w 0x52c2f1854e8323 0x12fc23a850b0d1e 0x52c25f807a8297 0x204a03dc669037a) (w 0x64425f807b024e 0x67c4ad407b831e 0x1b6c1fd8c3f0d7e 0x1a9439084ed09ce)) (q (w 0x7d4031814b8692 0x229c521858b0b5a 0xb7406488af1156 0xc94072835e831f) (w 0x4940b5419186c2 0x2eb40b5ca510f62 0x64446c85ad06be 0x18940c7832506c2)))) (q (q (q (w 0xbc08180410012 0x49c108807b0052 0x1ee0108259097e 0x21942c8816701d9) (w 0x8440a883d0582 0x30e403d80290cd2 0x64410841278cd2 0xa4004802f11de)) (q (w 0x49c45488d70082 0x5ac1af418f80f6 0x84431283611756 0xc9402080090b5a) (w 0x22a401788ef0052 0x2c620b5c07b024e 0x171c1af865b01a2 0xdc680862506c2))) (q (q (w 0x16344da876f0422 0x2ffc0b588e70aaa 0xc940c7850b098a 0x32430581271152) (w 0x10400482ab05ba 0x1ec4778021102a 0x3142010c029005e 0x37e203dc63b0dea)) (q (w 0x49e1b385cb0e56 0x52435180430d11 0x3e607c805b0262 0x17742f282670dc1) (w 0x24ec3c586911a7a 0x16b437b86fb1366 0x39e33480e68293 0xa418b8325115e))))) (q (q (q (q (w 0xb943b08cb282d7 0x1ec406886ff0d5a 0x21ac0b58ba900f6 0xb7406485a10462) (w 0x2407e802f0556 0x63e02080210052 0x1bdc0a483eb1049 0x1be433c86d1119e)) (q (w 0x324098812d00b6 0x2242c585ad05ba 0x189c4b841c98556 0x2cdc1db85e903a3) (w 0x26cc49d88250d22 0xb7406486a50d46 0x7220eac58b0b5a 0x3f40ea812d01a2))) (q (q (w 0xb941348d488393 0x24dc09686a3126a 0xe155800301a2 0x1ad4297845b0895) (w 0x32cc1ea8dad01f2 0xb9413982691a72 0x24ec49a893119f6 0x32435286a30eee)) (q (w 0x162c2d680fd05ba 0x2cea07cc2ab0112 0x233c37b81490eee 0xb1c37c86790da2) (w 0x3e4098812d00b6 0x724196831f0006 0x3242c58089031e 0x8407e82ab05ba)))) (q (q (q (w 0xa400580090082 0xd840bc40038b5a 0x5262628ac881f3 0x218c0e4c0e51111) (w 0x219c2aa858d0292 0x3f401482ab0c16 0x75600480410042 0x72607e82ab0391)) (q (w 0x314408b832d0d31 0x1a9435189b312aa 0x233c36886f9025a 0x9a419a857f006e) (w 0x182c67d82e503f6 0xa415582dd0192 0x10401080fd0942 0x77e2aa85910012))) (q (q (w 0x1ad456a81810db9 0x2bf42bf83d1022e 0x24ec30585910aaa 0x1bfc3df87530dee) (w 0x16c09680d10ce6 0x7416e80c90262 0x7540ef86fd0d56 0x2407e80290006)) (q (w 0x203208bc0410042 0x131412d84990a16 0x60423c86508303 0x19a43ad41cd839a) (w 0xc940e688a703e7 0x15d20e6c0290c16 0x8fc0eb81010b8a 0x82c0e68cf3143a)))))) (q (q (q (q (q (w 0x4b402d80d1022e 0x26cc35589590262 0x7240ef86f70dfa 0xaac16e80c90c16) (w 0x8400480fd005e 0xc0ea85910082 0x1ea080c5550052 0x16840c7816b01c2)) (q (w 0x10401480090b36 0x22ac07c8210822f 0x39446c84c504b6 0x3f401482ab026a) (w 0x3e600480410042 0xc5c19280e71155 0x75408b810101f2 0xe00180290016))) (q (q (w 0x206c262850b1999 0x1e9406e88dd1af2 0x5ac5d4807b0386 0xbc15580410c16) (w 0x166c01480090042 0x15542c680e78b42 0x3e600588f510d6 0xb040b3866901d9)) (q (w 0x2802076c5910052 0x2c8463f81ab0ba6 0x40631280fd064a 0x3b4574842b102d) (w 0x182c08088ab0cd2 0x10400480290556 0x219c108800b0042 0x45e01b833481db)))) (q (q (q (w 0xcb418f83671b41 0xf1c0e188910e7a 0x3f415580e508d6 0x52445341678c4a) (w 0x24305821102ce 0x155402080210052 0x182c0f9418f8b1a 0x6ac0a488628357)) (q (w 0x24014860b02ce 0x16342aa80410042 0x40410841498422 0x3b40a4818f02cf) (w 0x84014800901f2 0x74437440ed8082 0x3241278c5100f6 0x59c01440f985ba))) (q (q (w 0x52602080210012 0xf1c37b86f112fd 0x3f4072846b0d2e 0x139c1968970831f) (w 0x2fc0e1873f09da 0x324072846b1a56 0x59c45340bf85ba 0x182c22780bf02cf)) (q (w 0xa401080410012 0x70c46e41ab81da 0x2430581ab02d6 0x104010800b0052) (w 0x6040be8b4882d7 0x37437f8931018a 0x2eac03d87b10f4a 0x16b407e82ab0c16))))) (q (q (q (q (w 0x844080862501da 0x2402080290042 0x7ec08b818a818b 0x45e01084a10c16) (w 0x33fc00381f9020d 0xcd411a823b0b9e 0x182c71685830afe 0x8425080290582)) (q (w 0x2b8461f41078016 0x41c105803b0f9a 0x45c17286fb0e4a 0xcb418f880d0a16) (w 0x4040628317065e 0x1314073825b0422 0x3f401482ab02d6 0xc0c9800b0012))) (q (q (w 0x162c2ac80410042 0x333c43140c581da 0x104004860b017e 0x21ac07680210052) (w 0xf1c3be40bf818a 0x8a4431856501ca 0x8407e860b199e 0x16b401480090082)) (q (w 0x2fc2a880ed0b16 0x266c1ea862c818b 0x34f44b483671a92 0x1eb467d82e50d22) (w 0x1bfc343843f0e4e 0x1dd43be877b08e2 0x3242b283130efe 0x16b407e82ab05ba)))) (q (q (q (w 0x1ea073c6250b16 0xecc24d4107865e 0x84408088af01ce 0x10400484c504b6) (w 0x180c07680210052 0x39e06280bf0aa2 0xa402081670011 0x31407382eb0042)) (q (w 0x162c05f85511a3a 0xa401080ed0b5a 0x63c43140bf8082 0xa40208009098a) (w 0x31633485910042 0x175a073c0dd020d 0x38403988630a2e 0x2eac03d87a501ca))) (q (q (w 0x16b431280e7100e 0x127c20d80168203 0x142c11c854f088a 0x1ca083c0e510c6) (w 0x21044c086a3077a 0x145c00b84650f8e 0x175c11c854f088a 0x45e2c580fd0a16)) (q (w 0x16dc27389710e7d 0x218c05e846b1a56 0xcb408381170452 0x189407388070202) (w 0x32433480c50422 0x64c004802905ba 0x16b402080210006 0x217443580ed0b16)))))))) (q (q (q (q (q (q (w 0x40c05f85910292 0x381431d4003805e 0x18945294009865a 0xa62858bfe8043) (w 0xbe15583611499 0x5ea020c60d160d 0xd0400040bd8a1e 0x3160018868817f)) (q (w 0x10ea038c0710281 0x2a42076c6790d9a 0x4061a082b706de 0x4ba083c93b12d1) (w 0x208bc05f01c2 0x6144b541498572 0x59e4b082a11582 0x20b5c1e30001))) (q (q (w 0xb5c000417b85a6 0x6060f7800082fb 0x20c2c2fb0001 0xcfc000418b8666) (w 0x6ae16d8000831f 0x20e1c1e90001 0xadc00041c9856a 0x74619c8000839b)) (q (w 0x20eac1eb0001 0xd3400041df869e 0x7a6536800083c7 0x20f5c5a70001) (w 0x288400041ef8696 0x7de5a6800083e7 0x20fcca870001 0x2c8c00041ff8676)))) (q (q (q (w 0x84e5b780008423 0x2111cb630001 0x3340004229939e 0x8be3cd8000819b) (w 0x2118c9af0001 0x2e840004237978a 0x91633780008477 0x2127caed0001)) (q (w 0x26440004255991a 0x96e39a800084b3 0x2133c9950001 0x2dd400042699212) (w 0xa9e31a80008543 0x2159c9a30001 0x32d400042b59056 0x22e160808a856f))) (q (q (w 0x35202ac2c100a9 0x1e7c00040d58582 0x31e06380008573 0x20f8c1f10001) (w 0x17340004015802a 0xb1e5a38000858b 0x2167c8490001 0x8cc00042d39216)) (q (w 0xb5e20f80008467 0x83216cc2d90001 0xcdc000420d8582 0xb6e18580008583) (w 0x2069c0d30001 0x40400042df900a 0x40600188da8003 0x1b5c22542eb91c2))))) (q (q (q (q (w 0xbee21e851c85df 0xc2e312865b1236 0xb92189c0611189 0x86443240f781ee) (w 0xd44744329907a 0x9fc05c433185d6 0x9fe0f781bb04ea 0x21a199c2230aed)) (q (w 0xc741204087898e 0x2ac047838a8483 0x26cc49d8276811f 0x1a7417f84aa8157) (w 0x92a13bc9551262 0xc0428c86571782 0xbfe01a876a8497 0xc62180c0031161))) (q (q (w 0x2eba18cc9b312ea 0x77c28a81cb0bfe 0xaac19181788397 0x5e42f5896c866b) (w 0xad430e417986c2 0xce600188e8866f 0x47c44e433b91da 0x11e423b800c867b)) (q (w 0x14e0288052801b 0x2fc219fcc830355 0x1ec456a43418a26 0xd1e3128687107e) (w 0x35fa1a5c0e50ebd 0x11ec1f1434d86c6 0x10630684bf0082 0x1021a7cced05fd)))) (q (q (q (w 0xba020c003080a 0x37c06543558646 0x316062886e8197 0x14a41314297852e) (w 0xd8e3b880c484c7 0x213c1b7c2190189 0xdbe41c836e86e3 0x866062800b0431)) (q (w 0x1d2a164c2c911e9 0x70c0d54383888e 0xc37983308717 0x1ffa1d6c4b70663) (w 0x142432785ff18ba 0x8da1d8c331075a 0xb8c2f7856703ae 0x2edc02d828c85c7))) (q (q (w 0xd4c09888c7144e 0x1bfc355870b0f7e 0xb7406486fd126a 0xf060cb836101fa) (w 0xd4c3b082650519 0x1ab44aa88c7144e 0x3243bf87750e2a 0xd84173819705ba)) (q (w 0x1354171426581fa 0x20741b083c104ca 0x241c45888f71226 0x193c311825b01fa) (w 0x142462385ab11da 0x12dc1d883310432 0x198c25b425b8662 0x181c62e426584b6)))))) (q (q (q (q (q (w 0x1d84174428d83ca 0x32437f86ad05ce 0xf02171c19705ba 0x16c41a8824b0caa) (w 0x1d544f0851b0a32 0x1e243dc877705c6 0xa3c0f086e301ae 0x231c51383270636)) (q (w 0xd8407e82dd0192 0x7403c40d7832e 0x1e2c1738a7306a2 0x24d44aa843f0d4e) (w 0x1c3c388837b09ee 0x3f416e80c90e16 0x65c06b801d86c2 0x1f7c0d881cb103a))) (q (q (w 0x135407e83611306 0x241c45888f71226 0x142414688ed0ffe 0x86412d866304ca) (w 0x65c00e88c680f3 0x23dc489881d06c2 0x1bcc3ff89071162 0xc5c01a82eb0432)) (q (w 0x7619d807903be 0xb6c5ff8579075d 0x1e628484c718ba 0x6b410889570275) (w 0x12dc265895f0bf6 0x74091861900f2 0x240200ec33b006a 0x15448040358116)))) (q (q (q (w 0xcec379803480ab 0x7606283ad003a 0x1e63ef81a90189 0x24d44aa83a11459) (w 0x267c122408b86ce 0x388206bc1c9109e 0x233206bc0d7059e 0x6a6062806b00ca)) (q (w 0x3120e5c2550189 0x2acc31e41e183ce 0x846313866083cf 0xb12104c2090189) (w 0x8662c7830f080e 0x9164ba893b1241 0x92e26081c118b5 0x1cca037c06f0189))) (q (q (w 0x303c108872f0abe 0x24ec6a688bf143a 0x11ac19286251366 0x117c05383ee8423) (w 0x1b0439783a3033a 0x261c07f85190946 0xe1c1c28c7d1b5a 0x1bdc390874d0f6e)) (q (w 0x3ac06c82110e1a 0x1894577846b064a 0x29e192835f172a 0x31206cc1c30189) (w 0xe2c06240eb8456 0xcec12580c481ff 0x7046028666833b 0x5ac06241c38982))))) (q (q (q (w 0xcec0ce81c28423 0x70e03380c4833b 0x164c062413f827e 0x82e10580c48457) (w 0x4fa0eac1d50189 0x67408981c10982 0x19c32841138676 0x4fe11080c480cf)) (q (w 0x7920cec2050189 0x33c406242058c02 0x264c0a481528443 0x24944b086170ca2) (w 0x73c102816b0716 0x19a0a9c0c50356 0x30a4263826705a6 0x135410c890080cf))) (q (w 0x19c47089070032 0x63c08986690016 0x35da00cc0c502a6 0x19e0c5818f109e) (w 0x259c2658e1b066d 0x31400c80670382 0x1982a6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1126006022265348148),(1,2040039),(2,8560320689428623818916),(4,114859316620756203868667949),(5,163),(6,117112150016204),(7,8191286701821307068551),(8,881451090740431381171326590997),(9,563005484463005721),(10,127008962437172),(11,14631420108),(12,12953264180),(14,139103523487799),(16,38388006945207401125904416),(17,1315106069726666765),(18,314474552821352054828417941533),(20,118761551274131),(23,38385793119740276307656724),(26,139104864624693),(29,8117414157133615865990),(30,314474552046588806481530060829),(32,16711901399),(34,1391682112235282492),(35,314474553006017673191443873838),(36,104465886683271),(41,9076694405056833142919),(42,1139547055367839797),(44,1477237857079926791),(46,10330469431197724491796),(49,572025878931538005),(52,136903627645081),(55,10268844169),(56,65288193085858804527054980),(57,124826276771591381934350340),(58,1071984270166769830),(60,136349710729232),(61,37783433354932895636430868),(65,1540300897656692758),(66,71334740861516989099909253),(67,117108861280409),(68,3726481021159518445573),(69,15237582629110666403887),(70,70126146921143557438939268),(71,435606627913749038533710390117724133138440),(72,14295687321),(78,120411020501149),(80,53175367506875337320618076055888175129),(81,67102983767830900373586054),(83,172884213733421723995930073463560170020888),(84,1076480171736342663),(85,126035128867268016761905172),(94,1153040265621250193),(95,106115556941876),(96,66498631745681099364475013),(97,999903581619511438),(98,168),(99,574473397570477062181033656372),(100,1491011),(101,3969995475882552868664083485722946913886773273),(102,118208037281844),(105,1878069770868924468),(106,386275680263920817619081814069),(107,1116993324244508724),(108,11074052148),(113,844313494799583576927473614903),(115,37783433354930146722947097),(117,127555161325704),(118,51177306289149382257757807293560307716),(119,7674566190327542120583),(120,12101532530699741110277),(123,16624574865259053319356424),(124,1393943594504709493734384810976815550986133524),(127,12617556020),(128,16711843924),(129,16913473660),(131,1878070871991296092),(136,122113314269300151913193504),(139,1261037034399776773),(140,7181353014),(144,968374537145360519),(147,38387896264764401157333039),(154,18135916674775919785852948),(156,1914090322020401200),(159,96768164659336),(163,116011228913830),(164,12013690932),(165,38000436514197980927632599303772730987024253943833),(170,1261038133911388167),(171,37782953658532082238308398),(173,779215654804922503),(175,3434695894438987097817200238263217387271823380),(177,122113314269300151913250848),(179,544756488549490770724594622609),(188,2576138386119663353243921593606166),(189,103366039732276),(190,11946721332),(191,5792975780109901430917),(192,95118292983860),(193,1842030526073356337),(194,1107989974219931700),(195,1261023840260243473),(196,932349587209011350),(199,106115557072948),(200,38388006841624609830641689),(206,15503581351),(208,999920074092650643),(212,136349240926345),(213,12617809972),(218,77378373722800370482389145),(223,1121513969188003924),(225,10268778631),(226,32040223829836485148057604),(227,16980304085),(228,12282388532),(229,15369429044),(230,12550823988),(232,103916399468596),(233,135252212474006),(234,15369281588),(237,14131093216321379672084),(238,1108003718115508287),(239,139100905775156),(240,15369347237),(241,139100905906228),(242,12617924660),(243,114855922816211791863824444),(244,103366375276596),(245,135252212367412),(247,851275997957562420),(248,8560320698772660527156),(249,12282265652),(250,15385147562958229372981),(251,103363288014900),(252,11946795060),(254,26296424243129542303227924),(255,1139514621251829812),(256,16644825292),(260,15503646887),(261,15503515783),(262,76170444067899767201562677),(263,8191250689517230866567),(264,11611185204),(265,125906027847732),(266,1035923583082487942),(269,421971238626555051005072979392653101989910),(271,8560329705974398378119),(272,136905708314840),(273,15235055668),(275,9445723876418997428369),(276,1117010918040322100),(277,16712016101),(278,515044718533180521813973803150),(279,1026918582850756660),(280,12617965620),(281,5213094309532466412485631802409012),(283,9445872497403912028212),(284,1153041915627348128),(285,1139542110049198132),(286,102266259734690),(288,15089999660526313381934),(290,15385147566806989971524),(294,14430150839),(295,1153027618351751220),(299,136903493427383),(300,16577429556),(303,1040435979809603719),(305,1153042464778748049),(308,135802303840308),(309,3568500365629460897857599763771208290642616326),(310,1031444175731146949),(311,1720444885033271343),(312,67102467358088673363148942),(313,881516675039932465394288345092),(315,1022608598670229526448183894038),(316,62568368246138522636976263),(318,67102135271651103778979985),(319,515040184249637175666559483956),(320,9076843046387410649286),(321,15089733919008555704326),(331,12953460911),(333,66498041319243261519470732),(336,1040435979809374260),(338,1044961022799651021),(339,74356059200793092361044020),(345,12617670708),(346,16577232948),(347,9335097462319832473652),(348,1067465274826399796),(351,548888),(352,8744788131264694026292),(353,1540282755445891091),(355,14161313844),(356,1603406818850963541),(357,4612140928723359014937),(359,100616656429108),(362,37783433354946641343520793),(363,116010758881332),(364,103365100068916),(367,11007057972),(368,1396214294936739878),(372,435607954788752551008007783661828038639622),(373,1736788),(374,1400689311288639550),(375,285881051003123926041949482156814941409744711217332277),(376,869298643609600052),(377,104465886920854),(381,33551602631941034418470978),(383,8322211925),(384,15503720512),(385,66497856833787026402918545),(387,74357719601440902302318798),(388,14832746653),(389,7748194943147759566609713067475006),(390,15638257893),(392,1932099771653791756),(393,1261037034668236817),(394,1301598570319036460),(396,15384998935372755279892),(400,1387141674538803220),(404,139102583791702),(409,1044961020786016308),(410,19647332212729982784610326),(412,16711860310),(413,1753174),(414,136353871487030),(415,1135037411916808244),(416,7859236316688711655569),(417,139101174472756),(419,51344007512730298545539453113579569205),(420,1873556825593995332),(421,10330559522983360274449),(422,1720444882952658991),(423,47834460495901),(426,38385793097221177249865748),(429,9445849979407117680797),(431,314474551308705532734266056724),(433,140754200338648),(437,972865490711003268),(438,869299743725289634),(439,139102449573972),(440,16980574401),(443,105015642783906),(447,990910679170154641),(448,1022608294668062850242652594198),(449,9076843046387410673871),(452,15385147564608570695740),(463,1031444175261311109),(466,986407079945830560),(468,1112493574183149725),(469,986374640124436622),(471,950348591616016516),(474,9445705860370885353632),(479,9445854484106256318617),(481,11953940565911115702276),(483,15827698275141298602004),(486,116561924366468),(487,125358017388676),(491,1139529467276009619),(496,117661570228358),(498,67102504206532578171371670),(509,15053020595190753755202),(511,138554371514557),(517,14698553488),(523,1391667815899611156),(524,128452353245149422426816524),(526,1441187618913198097),(528,1126021967331893405),(532,633900261706276086064218308753),(534,67103315912816914985099409),(537,140754200363062),(538,1657384043480211504),(539,4462608014786254092587878518456456),(540,986405429000274077),(541,762659319474357768217977626628),(543,227057674674255),(544,128452427041132916653998094),(546,1153042465383112864),(548,7637744768020833730696),(552,4612140928724499865629),(578,28412966877232324765974536),(580,1531274456545263635),(582,140750441922748),(586,537330359618613449152261136518),(587,869299744127860893),(600,999917878962077846),(602,9187514495383337353363),(603,139104865665236),(618,16644866153),(619,63473212927221098099349964316182241324),(620,63477573991950504935607605853692813374),(622,36875853429412795251048468),(624,21104029996757999467943174895263260718),(625,137453652033693),(634,262471399174598936929398964252),(636,1873531533537984534),(637,69219046926248289211367629),(639,16980582615),(654,32040039506532928642973762),(656,1108005919353659542),(661,8449613206687674122437),(664,37780887443024900887027720),(666,38388006913682204204130352),(667,1139528367697477686),(683,1445725307562344510),(689,1391626030229389320),(695,119860794368126),(704,125358822826131),(707,74962182506742967994728631),(716,117111142981785),(722,8191327264456335212694),(727,11806488200064608182289),(731,4612235513112969232461),(732,68725181423645),(736,1121512867729973332),(737,9445602264932655841437),(738,138554371571884),(744,16040706222),(748,8560329707621518287023),(749,70126147164342885387837594),(763,14430150813),(780,1335320),(788,1711436585125814331),(789,1481734860644581396),(791,269902968529932455462302138396),(792,126457864577158),(800,14020088505352482988085),(801,127558718431395),(802,32038895664264827462058000),(808,9798992004),(815,7674638256168252833927),(818,14942245541958624911366),(822,1121512867729408024),(824,1769950938648330244),(827,1396277518533058579),(828,1823994134176776196),(829,1842008532686258180),(830,7121294481852439077007),(831,15385147558008749203476),(832,292766962805800977),(834,6247229765882061438279230744109062),(835,3547445),(837,990910129817403588),(841,3481873),(842,572014333119815688),(845,34897455101275552120306189277820489666574837825580),(851,3449113),(853,3514649),(854,3547417),(855,3219739),(857,968378385771675814),(860,3514653),(861,9298203974172413665476),(862,1000371008844310887168813252652),(866,3318049),(867,3350817),(869,3252517),(873,3252519),(875,115465993148859566548385839),(878,1783483730447679532),(879,14794766178158820032578),(880,1819512527466643500),(881,1842030525603495980),(882,14942340130748496445506),(885,18135842874288826065534996),(889,16980582613),(892,14499438108649850052614),(895,3547447),(900,215419702752330945951726510088),(906,3547457),(907,16913375373),(908,3252549),(914,3481929),(918,124826092304153396034289690),(919,14610298737421724516418),(921,26643038307),(923,309517653216830649460676886550),(929,9076816018191838306482),(931,1761433),(935,3449175),(936,1153027618821652637),(939,74356059173766546995822742),(944,1261029338288168967),(947,9150233614644433592340),(948,1040450275608510671),(949,2064508),(953,8560329707622524969126),(955,3416421),(956,3449189),(960,11363757328497979400217),(961,684627416702812184),(965,3481969),(969,1860053722890649650),(971,1040435979809554582),(972,51177427936563469212387987540404125700),(974,136354073264332),(980,21104030009140724628202379155176013868),(985,3137893),(986,38388006882169101574660118),(992,16980426909),(994,1787965337627672585),(1006,8191340761509778399374),(1010,135804451750101),(1017,8191322748762079862938),(1031,4503172834296305406182343509754001),(1032,8191210138978240045198),(1041,9445872495206566863053),(1042,126035128867289459990233148),(1043,16040706239),(1047,1657393389127606289),(1048,14648255077280829849604),(1049,14228693133),(1053,112710479200401),(1057,70126220964835477874401430),(1062,15053034108739421585474),(1064,138003474981060),(1066,71939646596776409890603142),(1067,1139528367697231896),(1078,932341889620869256),(1085,71335183677961896652873934),(1095,136904768684215),(1096,26297272802364132197343252),(1105,4612077878327770497053),(1113,136349105725449),(1115,118757793144982),(1123,11806208975238779346969),(1126,136349240836228),(1127,11438305414230294315014),(1128,12544240884268098887705),(1130,136354274648270),(1151,1387207095547764772),(1159,136903963369685),(1164,136354073288849),(1165,1720444885033271358),(1172,108313439240333),(1173,959353042561581192),(1174,11363577188362450542617),(1176,3383639),(1177,257517825333517032812936634376),(1178,3383607),(1179,18740379584583234373206036),(1181,3416445),(1182,27808430103891370167140360),(1185,519972560685200637016364630313066043916332),(1187,927853683961716870),(1188,38388006882169101775986713),(1192,1396149973036736534),(1193,1531274456680013844),(1194,3383679),(1196,11363757328498918924313),(1200,106115691282594),(1202,16644317248),(1203,136904768495769),(1204,1711437685778587740),(1206,314473646274561299195126587417),(1207,3121509),(1210,3416405),(1211,2629941),(1212,1720444885033402462),(1213,3449173),(1214,8191061516341776359566),(1216,3837229025851619835921),(1217,292768062317445137),(1218,1720444885033402430),(1221,3137857),(1223,136349710737540),(1227,11363577185613537116185),(1230,136904768684247),(1238,1139529467276443805),(1241,3416373),(1242,1031445275444158597),(1243,2793781),(1248,115461003124883),(1249,945856537599066259),(1251,136902151168153),(1253,3514709),(1259,999917878492004445),(1260,116010759012502),(1262,38388006954236044078727216),(1265,972883632921452680),(1266,118208439959606),(1269,1391681012522254396),(1270,37783433282875301464145940),(1271,1445688469291941908),(1273,3121463),(1275,11437553318590417354790),(1277,38388006873149807557795872),(1282,3137879),(1284,3449161),(1285,3137847),(1288,9298203974172413624516),(1289,1116971876787429401),(1294,1387141674270367780),(1298,139102919516317),(1299,11806488200064608370720),(1304,1139514621251829917),(1309,309511307094160943655860510740),(1312,1711437685778513980),(1319,12544200349122673680409),(1320,37783433354935644885319712),(1322,28412966863738020437475350),(1323,1711436586065338413),(1324,9076838537839242788999),(1326,1153027619291414685),(1327,14497013913),(1328,1531279404817883218),(1331,4706086072895540145821421006397460),(1332,4612100396326712680473),(1333,14647012062339038109700),(1339,37783433354950489835978772),(1342,563000535318634528),(1350,8117414157133615865989),(1359,26297162157928486959104025),(1366,19647258394216945212882952),(1369,118761551708253),(1370,8560320698775009263749),(1373,136904768676053),(1375,990895282853224595),(1377,15790975927630359339028),(1379,76170886956420412948971652),(1383,1711436586065633372),(1386,1711436586065240109),(1387,11806208975238779371537),(1391,136905708339353),(1395,11806479192864883712025),(1396,140754200477909),(1399,4612235505416387600413),(1402,1477237857079926792),(1408,16711868609),(1409,4612235513112969052196),(1412,16644022395),(1414,869298643609600157),(1415,9298226487220197654685),(1416,38388006841633956014825492),(1426,77378373722804218773110941),(1432,1153040265822601311),(1435,1711436586065633340),(1447,66497856838297223435649181),(1448,126458200227923),(1449,9076843046387410083975),(1451,38388006945228844220153904),(1452,8560320698771720708229),(1455,1477288986652835848),(1456,1477237856945709064),(1464,136899735003286),(1468,999899734335553686),(1472,38388006850642804537008153),(1473,1153027619291496610),(1475,139102718173394),(1480,9113664467040757555333),(1483,1135033560404074557),(1489,115464222261428487545389103),(1493,1711437685778587708),(1495,68916889244808477129572509),(1498,136353871487108),(1515,13577375654783513796655),(1525,8412697201091874013390),(1529,7674638264415596716172),(1530,6493974569610130817159),(1539,7674638256168252850309),(1540,1117012568382750917),(1543,14020088513050138124341),(1548,139104933036248),(1556,117110941622408),(1559,118757994471559),(1560,118761685516441),(1562,120960977641668),(1565,1720444882952806479),(1566,56826646987983072070380302455355416580),(1567,1477237856945774609),(1569,1035925232349929606),(1575,9224480049372071608498),(1576,1387141674270367764),(1577,1720444884026613847),(1581,972870438983245957),(1582,120960574963865),(1592,11437553318590417354774),(1593,2576128491667288936085707345477676),(1599,93696436884977388666396697),(1601,138554371571901),(1602,2535563671855448907461402672087084),(1605,86321931665544),(1610,16040706225),(1614,2576128490155799620174094440783916),(1625,2435177404754204606468),(1635,118761551708317),(1647,14093884489945752133694),(1652,262470492037476332790507159556),(1655,1067474069577007261),(1661,11437373172956055117849),(1673,15386372553602752987186),(1675,9445732881968514990237),(1681,68916889258320926755881092),(1689,15385039467769401614361),(1690,117110270566547),(1699,1477237858758156356),(1700,3910970977696532979718),(1701,14905541226988472623148),(1710,1531279404482338836),(1714,14093884496544365289527),(1718,11363649248705133256724),(1729,7305658333200229924999),(1732,119688268305299409180672066),(1750,1540278906819895303),(1757,13134644787616005259300),(1766,783720904035377307),(1777,76472675441738631538278557),(1797,2535563671855448907461402336337926),(1800,32038895686787773938122796),(1808,136351724003460),(1814,9076843046387410387110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711032 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x312033c0031209 0xaac4514113854e 0x5ae3a880c482a7 0xc42281b50189) (w 0x20620c5c0031132 0x19a40c581b58006 0xcbc2358b108317 0x640c580e9039f)) (q (w 0x62c4e388a08317 0x20820a9c01902a6 0x2114334815302d6 0x2bbc40c41538006) (w 0x6400188450ea2 0x31433481530c4a 0xc08484b482a7 0x1a419d41098986))) (q (q (w 0x1a20a9c15300d3 0x1a6175815305fe 0x6cc62d8c2f06d5 0x79a0a9c0690992) (w 0x13ec00b416b9276 0x3c23180708317 0x1114294850b077e 0x8e40a985970316)) (q (w 0x19a457485f91722 0x132400181c112ce 0x316c062400f80d2 0x1a6082810b0ca2) (w 0x2542038c4c90281 0x66403c410b85da 0x43452f84cb103a 0x1240fc837680f3)))) (q (q (q (w 0xad40c241538392 0x23340c0802b06ee 0x322c16b89c302a6 0x48c30c810d16e2) (w 0x183c0f5402b80f2 0x72409080c480f3 0xddc0ad80c48243 0x7dc0bf816e82a7)) (q (w 0x1e43ff415b80fa 0x119418480c082df 0x5fe04b8c0708c6 0x45408d82750ca2) (w 0x1f411780b28317 0x388448c80d70426 0x51c2fa860f09c6 0xde404b818b05ea))) (q (q (w 0x56c328418b8392 0x2c08a811b03de 0x3120adc1930316 0x46c08a8783059e) (w 0xc3ec41158056 0x56c08a819b0fbe 0x56e10380c4822b 0x4540cd80790fbd)) (q (w 0x5be08a802b02de 0x233203cc11500f1 0xddc0f781810566 0x23320c5c84f06f2) (w 0x85462189c302fe 0xa8417980d70bf2 0x96206bc18b030a 0x614179804904fe))))) (q (q (q (q (w 0x24c1d5891902a6 0x5bc03c884f01ae 0x1ffa024c193022a 0x7a203cc81d032e) (w 0xc3fd40d78422 0x456015804900f2 0xc08a81971031 0xae015804900f2)) (q (w 0xdfa024c2250189 0x6c413141158362 0x5be57782fe82a7 0x1d5a0bfcb8105fd) (w 0xc2c3418583a6 0x31e00580c68317 0x9e201dc1a30075 0x162c1c4409b8136))) (q (q (w 0x11e2e5804683a7 0xd7a055c3250155 0x18945d141e7864a 0x7de1c9823283d3) (w 0x203a0fcc1af086d 0x39444841af835e 0x81e1d384d6840b 0x312109c29d0189)) (q (w 0xa8c0624215853e 0x85e10b80c48433 0x312112c2990189 0x1b4062421d843a) (w 0x1ae03580c480db 0x312032c0650189 0x7b406242038406 0x7b60ea8576818b)))) (q (q (q (w 0x8be30982090b05 0xbca119c32513f5 0x80c586424b8412 0xdcc4f282f3072a) (w 0x214212ac2dd023e 0x32ca12cc12916be 0xb32021c043022e 0x7e070812f003e)) (q (w 0x96e23280c10ca1 0x2c443680bb0126 0x37409a40b18a16 0xc943ff881d00f2) (w 0x1994244867884c7 0x241c00188fc84cb 0x9d604b881084cf 0xc3fd800f1159))) (q (q (w 0x9e623a868a801f 0x32cc44e83d1153d 0xdc130825f0502 0xc1c3288b0d050a) (w 0x11a423c81bd02ee 0x127440e85f90c0e 0xff406e80e101a2 0x141c13c88ed0c86)) (q (w 0x1c5c26387ff1196 0x75406285730b76 0x16241e285550aee 0x86405d425f898a) (w 0x4bc0c980571166 0xb3437886ab025a 0x1e5a130c2ab01fa 0x8bc1b683e100a2)))))) (q (q (q (q (q (w 0x227412f826080a3 0x23b432183fd00a2 0x131c3ff850704f2 0x75c2df8717054a) (w 0x15cc2dd857703aa 0x13141e285890aaa 0x3f4106826284bf 0x9fe48882638ffe)) (q (w 0x209c1a388ff00a5 0xc1c1f085c71226 0x9fc44e8613045e 0x244412f8301064a) (w 0x1c5c2df81d703aa 0x15542b985770b76 0x23b4483858907fa 0x232c28383c504f2))) (q (q (w 0x131448084c5098e 0x1f7c4598af480a7 0x9fe23087de84bf 0x197a142c4c51201) (w 0x8945f9428d8536 0x244c14980208533 0x12c02680b50fbe 0x15541fe822f07c2)) (q (w 0xdf413140b5861a 0x325418342639222 0x98c44e8613016a 0x16ec38b85bf1222) (w 0x21ec15281ed0b56 0x155447683fd061a 0xa14200850704f2 0x2d61e284c5098e)))) (q (q (q (w 0xa3418b88b30e11 0x11e41d781bd02ee 0x98406e849d103a 0x75c0628051113a) (w 0x15dc2dd87170b7e 0xc3443d82a503da 0x213c1fe80b51162 0x141c1e2827911da)) (q (w 0x100426284c70ffe 0x24ca05ac2850aaa 0x160c38d83d10786 0xebc01b820b0cf6) (w 0x12742fc846908f2 0x120409480e101a2 0x190421a84f4806f 0x1e2c3d882910c4e))) (q (q (w 0x65c19280f900f6 0xb3445886ef0d0e 0x1204155803704c2 0x232c476884f120e) (w 0x22c40598a12806f 0x1441f0804b009a 0x244401b889d045e 0x1c5c2df81d7018a)) (q (w 0x7b42bb85ab0b76 0xff4186887b054a 0x213c1e28559081a 0x2d40c985550802) (w 0xf1413c87ff050a 0x14c26284c70a0e 0xe542a18396806f 0x14e29383e4809b))))) (q (q (q (q (w 0xf3c3c985590e65 0x1b74212803108d2 0xc5c18f81770932 0x15541868574816b) (w 0x4a60368c2881f3 0x1362117c1c30ca1 0xbcc17c83590c0a 0x184c104838101e6)) (q (w 0x2aea130c9551262 0xf1424f42638456 0x31455a42798a26 0xf2142c30d0aaa) (w 0x8ac447403d8656 0xa76101823c851b 0xd84053c0a705fd 0xa8618f8320853f))) (q (q (w 0xb42151c06517e9 0xdbc45342a78ac6 0xb3e0f08574858b 0x1b432842d18b7a) (w 0x78c06b42d38386 0x60e0c183fa81af 0x2ce03e806b0165 0x5a0f1c06f0281)) (q (w 0x197c05c8081012a 0x11942318016812b 0x194216bc0950173 0x6dc0a042db80d6) (w 0xe7414b85c285c7 0xee40fa42e7837a 0x41608282d283eb 0x15d42bb8423067d)))) (q (q (q (w 0xbb62aa830d03aa 0x2ea17cc1cd02f5 0x68e0d1807f042a 0x7b42d583b30489) (w 0xae40d542158aea 0x7542ba85770846 0x360a122c555061a 0xf7c1058065023a)) (q (w 0x1661ea80588573 0xb6a187c1cd0e85 0x9ac174406580ca 0x16746b2811884d7) (w 0x47c0c241198b42 0xa720c2c213052e 0xbdc179823f0576 0xaee0338912853b))) (q (q (w 0x227416dc0031131 0x4643d982c885d3 0x1ab434380a08233 0x60c55640a18e2a) (w 0x1cbc15782ad0f8a 0x186a18dc9ef0593 0xa746a543218456 0x14aa14ec00b06b2)) (q (w 0x53432843318a5a 0xcfe00187c0866f 0x151c258815b0c61 0xbaa0adc11f0b4a) (w 0xd4e2728351921e 0xe1a1afc22b1339 0xc0ad436b8aae 0x22620adc4bf0a4e))))))) (q (q (q (q (q (q (w 0x69c0ad87fb0322 0x1042b7436f8006 0x26cc386841d0fc2 0x56c2a388a1125a) (w 0xc9429381a71006 0x5020adc36f097e 0x56c0db810905a6 0xd4c19f8103097e)) (q (w 0x13fc081414189ca 0x56c278881882b7 0x50400184e506a2 0xd460e388e08283) (w 0x5ac38643538282 0x19ac11387df083a 0x1ffc1be84e50c4a 0xc9447084bb08ea))) (q (q (w 0x244c0a083531222 0xcf404742278282 0x1aac34987130b5e 0x2d64024408f8d52) (w 0x38b432885d9018a 0x18541868555043e 0x25f4328421f8412 0x1942059c0b3176a)) (q (w 0x6ec22482d700fa 0x20400b42d780ca 0x6ec48c82d70176 0x50448040bb80ca) (w 0x69c29380b285af 0x1940d1823c8167 0x2040ba814d029e 0x25c04c8a31002e)))) (q (q (q (w 0x69c15c89190166 0x23a040c00b144a 0x66c149834b08c2 0x69c04087df1166) (w 0x139416b80818a4e 0x23e0a087ff044e 0x10b40a8807f02e1 0x6443ef889d1232)) (q (w 0x149c0d3854b0d02 0x1ffc11380e509ca 0x23c3358911064a 0x244c005837d0282) (w 0xbf2047c7470282 0x93444e40b38412 0x9341aa889c8323 0x20743ff80dd00f2))) (q (q (w 0x151c48c87668337 0x1c3c353834a844f 0x89c0d887df083a 0x227430a811f0a42) (w 0xc8c0cd88e1005e 0x20743ff80dd00f2 0x504272808f0a4e 0xaf44218e2c8337)) (q (w 0x82410f830d0aaa 0x47c30a88f71202 0x2074191802f113a 0x1e6461d8416805f) (w 0xa3c01c805f1a8e 0x17409986e50522 0x1c843db8111071a 0xee4699870d0d4a))))) (q (q (q (q (w 0xbc06e83230b16 0x12ec47084e909de 0x1e446589070336 0x23c40e87ff01ba) (w 0x1d1c0a089130282 0xe600188ac805f 0x2402013c0270785 0xcb464e405d8412)) (q (w 0x86a047c135126e 0x26cc49d89350012 0x1f1409886a50d46 0x224535808f01a2) (w 0x22639782ab0c4a 0x2a3403e806b03f1 0x952068c00b034a 0x6e41814135834a))) (q (q (w 0x184452c4141868a 0x9c07082cc8337 0x11d455940278786 0x13c447081b98976) (w 0x22c41b88911103a 0x1c9412f421b805e 0x125c49682750dde 0x2c0b98317161a)) (q (w 0x89e365843a843f 0xcb43c886dd0d0e 0x189403d85dd063e 0x18407b425581ca) (w 0x1b1c0fd808f033e 0x36241fd858314d6 0x139c072842f07b6 0x3de30882ab09da)))) (q (q (q (w 0xc7c19687a904a9 0x15ec2d5807b024e 0xf4410f8151073e 0x155418680f70502) (w 0x6c06289010c22 0x1894465890709ca 0x6f40ac83711222 0x2384072802f1162)) (q (w 0x87e48981b90ab2 0x9562aa83fd158d 0x14e02981410145 0xa041ef8651029a) (w 0x155418680a384aa 0x87c5da89010c22 0x22c40de837109ca 0x87e00581b9005e))) (q (q (w 0x29ac0c6801b066d 0x240404782b901e6 0xfec0b386c7033e 0x118422d87df1b12) (w 0x241c272821f08b2 0x3940de81591196 0x6e447084ed09ce 0x22c41b889111226)) (q (w 0x3732047c00b005e 0x47c3f98b790426 0x6f4047889d026a 0x23e005802f1162) (w 0x102c233839f0009 0x5440fc8174800b 0x1448c807d00d6 0x1600580c5037a)))))) (q (q (q (q (q (w 0x8f418b82970729 0x16ac2df807b12c2 0x5444a3839f010a 0x14c0058007029e) (w 0xa040028547095a 0x1894465890701ee 0x238407281591222 0x18442c489130372)) (q (w 0xdc40de89010aaa 0x23c272802f1162 0x16005801b000e 0xdcc08f82130f2d) (w 0x2ed40514007826a 0x1554003889d000a 0xdc427289010c22 0x6e401788b1037a))) (q (q (w 0x1ffc10d808f0b12 0x22444e40058016 0x1b1c10c819f026a 0xd2461f83fb0fbe) (w 0x13541dc81f50e42 0x56446589071162 0x139c47b85ad11c2 0xdc448888e109da)) (q (w 0x6e4002802f1162 0x149c3ff89130436 0x1e1dd80f0800b 0x59c026867d016d) (w 0x2c14d81bd0a8e 0x1362e587a88037 0x2c592821306d9 0x1ae580800480a7)))) (q (q (q (w 0xe203ec4bf06bd 0x16002802f00d6 0x140e084c11862 0x48c007802f1162) (w 0x4d2002c02f000a 0xbe44e8615030a 0x2d3a035c9eb18a1 0xcb436e40858016)) (q (w 0x1ac0c8408f863e 0x14051c9130c4a 0x244419787ff01ba 0x207205bc81d06e2) (w 0x23841b889110b72 0x3c62fb80b7816e 0x123c04783bb044d 0x1a8c4d989750116))) (q (q (w 0x1894072806b0d4a 0xeec315800681ef 0x118409780f501da 0x55446587df1166) (w 0x992003c8e101ca 0x272c370848f0776 0x39437486f10116 0x67c36286cc826b)) (q (w 0x39400f812d0876 0x22c18a401f8556 0x123c099873f033e 0x3d407683bb00be) (w 0x3940aa8135003e 0x24042aa8a66803f 0x7c05280070b12 0x4d44cb81d711ee))))) (q (q (q (q (w 0xcb403180f702aa 0x1894072806b063e 0x232c45883711222 0x23843ff8005120e) (w 0x2dc0ac8913005e 0x8f2003c8b101e2 0x2c4b0401f8016 0x2de0058a5c805f)) (q (w 0x1252076c00b03dd 0x2c17840f18016 0x3de0058b0c81eb 0x7fa096c00b1705) (w 0x2c1bb41358016 0x6460058de2830b 0x6ba0dcc00b04f9 0x2c0fb41af8016))) (q (q (w 0x7de005849683df 0x93a0b3c00b02cd 0x2c04341f98016 0x1460058050810f) (w 0x44a0ffc00b05cd 0x26dc132400b8016 0xe34148828f0f32 0x44e18c870d0222)) (q (w 0x4cc02d805f1226 0x71c47083190d4a 0x1e44658907000a 0x207419187ff01ba) (w 0x2c244f64133800e 0xc1436e86cb0046 0x5a45738387051e 0x29f435c870d02ca)))) (q (q (q (w 0x4cc4888ac30cfe 0x1e448380050ab2 0x207419187ff01ba 0x17c0894023800e) (w 0xd441dc893d00b6 0x1e44658907000a 0x207419187ff01ba 0x44e48988f7000e)) (q (w 0x244416580a311c1 0xc8c01188f70226 0x1c002881d01ba 0x184448040238ffe) (w 0x1ffc04089008147 0x244c00380230a22 0x29a4470408186a2 0x20448885f70227))) (q (q (w 0x1ffc00380050046 0xbc1cc40078e8e 0x8e05b81a50426 0x23ca040c4bf000d) (w 0x183460c40b78b16 0x13e2099c0070102 0xd84035816b024a 0xc9415586250466)) (q (w 0xc58088ad120a 0x93444c412588ea 0x1fec0818003024a 0x1404081330006) (w 0x18c46d4125800e 0x7fa0b2c90511e6 0x592029c1bd00a6 0x40c30680030442)))))))) (q (q (q (q (q (q (q (w 0x1c0998081000a 0x43c09e4005824a 0x1408482d30986 0x17044494005800e) (w 0x16d421f8c9c800f 0x256407381fd0dd2 0x189406e84eb09e6 0x83c1f040818556)) (q (w 0xa0441385d1050e 0x2afa084c383060e 0x67440e88cd01ee 0x22cc03a85310416) (w 0x54c22384430fbe 0xc3414283711222 0x2061978080821f 0x43c2fa84e304d9))) (q (q (w 0x1554002854b0212 0x9d4494410f861a 0x5cc0b8802f01ee 0x33bc16740f78bb6) (w 0x27c22b85cf003e 0x544328879d07ba 0x150407b814d029e 0x28441008491021e)) (q (w 0x1554142830d006e 0x7dc0ff409f86e2 0x9d400f40f78046 0x5440a08633005e) (w 0xd6c3ce846709c6 0x384039410f8402 0xc5c5d5807b0f4a 0x18943da83590736)))) (q (q (q (w 0x209203dc5ad01fa 0x260439087770022 0x3f43ef88b316c2 0x462d6800511da) (w 0x1c7c00480591a91 0x29541b287a50dd2 0x146426987b500e6 0x10441de812709ea)) (q (w 0x18943ef801108c2 0x23b404080fd0556 0x16b44658907000a 0x1447688b30d2a) (w 0x119423b810e8023 0x1ec28b854b0172 0xdc448888ed02a6 0x1f72039c219000a))) (q (q (w 0x2afc01d80bb0126 0x6c0b681ae8077 0x14cc2a081670076 0x1354008821900e6) (w 0x1204480809f11ee 0x207415584e5099a 0x244c1b889110102 0x241c00288ed0ffe)) (q (w 0xa94100401b9196 0x1d201dc54f0a92 0x102c23380a90886 0x1ce2aa86bb054a) (w 0x1cc2a382790401 0x1ce4da80290ca2 0x11dc27185f50211 0x86405d8523074a))))) (q (q (q (q (w 0xc34328820b00e6 0x26d448080290aaa 0x2444040881d09ca 0x14476891306e2) (w 0x250a039c8cb120e 0x1ef43788009009a 0xd9c1b283c70f5e 0x238410280e509da)) (q (w 0x189448388cb00e6 0xaac48983711222 0x2600288ed01fa 0x2ec3ce814d1075) (w 0x100423b8d2280e7 0x864068811500e6 0x207427284810022 0x23b41b889110102))) (q (q (w 0x23dc4658907000a 0x1ebc177401189aa 0xd243c387b700e7 0x13b427381f5078e) (w 0x4447080e50772 0x2447b84d50b5a 0x232c07e89650036 0x1ffc00288ed120e)) (q (w 0x22c41b889110c4a 0x173c02840099226 0x824716857f046a 0x462aa830d0c26) (w 0x256200dc0051202 0x4fa022c32f008a 0xc401681770722 0x2074029849d0066)))) (q (q (q (w 0xbcc1548e21008a 0x24441b982f5028e 0x23dc48987ff06e2 0x4aa018c2090c26) (w 0xce3ef88b3032a 0x1e1c3db89cb00e5 0x139c0fa8d5d0692 0x238407283b909da)) (q (w 0x13542d689010062 0x22744b2801b11ee 0xdc448886250012 0x23b448989071196) (w 0x1ffc00288b109ca 0x33ec50589848013 0x23b402a89108037 0xb244ac4045800a))) (q (q (w 0x146192819701ba 0x65c02889770221 0x62a028c6e509ea 0x17741f685c707a2) (w 0x17f40848589061a 0x2464309800d09c6 0x31fc3ef889d02a6 0x1bfc504878b083a)) (q (w 0x1eb40d3835b0e2a 0x303c40e87b10f56 0x105420884f3081e 0x145c2688051081a) (w 0x189427289071196 0xc941be86370cd6 0x238400288ed1226 0x2bc05680b0801b)))))) (q (q (q (q (q (w 0xd6448c80650fba 0x255420e891b0fbe 0x69c69a835b0e2a 0x20743d887a50402) (w 0x103420a84f3181e 0x2274192862509ca 0x14e00288ed1292 0xec1ee80370f39)) (q (w 0xa141868773119a 0x1e9201dc2090aaa 0xec47b8bab04c2 0x69c1be86370cd6) (w 0x244c4a4889d1a6a 0x14426784eb103a 0x232c470800d00a6 0x23b419284e5120e))) (q (q (w 0x19ac48087ff000a 0x24022837d0c6e 0x2f4100400d9226 0x1a0440e87df0852) (w 0x1204072816f099a 0x19ac31284e5001a 0x244c192837d0c6e 0x1143ff800511da)) (q (w 0x17c4342400d8012 0x110425584a5007e 0x23b446583d308b6 0x1d3c52b8b37000a) (w 0x1edc3dc87bb1276 0x172428d834712f2 0x1141928625001a 0x1ffc48388cb0012)))) (q (q (q (w 0x2600288ed1226 0x65c06e831b0221 0x4444e400d8dca 0xfe32b8cfb0077) (w 0x38462882a106d1 0x1c1c137891b187a 0x11841f740518dbe 0x10c3e28761033e)) (q (w 0x19dc4678959004e 0x3f467d836705ca 0x22c4008889d0556 0x1a1c35686ff1202) (w 0x1b4c3d58a090f62 0x1b7c361872f0e32 0x1e9421f89071196 0x23dc00288ed1226))) (q (q (w 0x128c09740278902 0x18402c825f0506 0x1447688cb014a 0x1eac50487b10d5a) (w 0x142c04c822c8087 0xe7446a853d0a0e 0x8641b98031072a 0x224073819e8063)) (q (w 0x10c3ef8031113a 0x1a1c458805112ca 0xfec4aa89310f62 0x241c46586df0d86) (w 0x2431e87a5087e 0x23b43ff89130c4a 0x16b42c58559000a 0x1ffc4808027008a))))) (q (q (q (q (w 0x244c02286250c7a 0xfc2ee40278012 0x244c22e85b31162 0x71201fc00511da) (w 0x28741b280e1048e 0x10640358cfb06ce 0x284400883b3113a 0x1447689070b12)) (q (w 0x1a1c37f87ad0c6e 0x244c312863d0f62 0x155422e85b3081a 0x3f413b404391ee) (w 0x23b41868011113a 0x10c01f80519226 0x1e943d886ff1162 0x189431e87ad0f16))) (q (q (w 0xfe47b80051226 0x1b9c44e86f900d5 0x16c14a89650062 0x30fc1fb82430fbe) (w 0xedc18886d716ae 0x117401f85590b16 0x22c446580270b66 0x1e944aa87ff1202)) (q (w 0x1eb43c587ab1412 0x114312863d0f5e 0x2382013c0091226 0x1eac4bd8027149e) (w 0x1ffc00288ed0c7a 0x244c02286250012 0x32742e5801a804f 0xcb418f851b18e6)))) (q (q (q (w 0x20c450289788037 0xd9c08b85c9011e 0x14408586a3193a 0x4444e80fd0036) (w 0x189447689071196 0x1448088b11226 0x1143ff88f7065a 0x1e2c34d401b804e)) (q (w 0x1e943d68955087e 0x6c2c585ad159e 0x2447689071196 0xc7c00289130c4a) (w 0x6e0228027065a 0xaac045809f0169 0xc340088a11113a 0x189431b8005120e))) (q (q (w 0x142c0de832d1226 0x24042aa832f103a 0x16cc31c87a5081a 0x243ff89130c4a) (w 0x30fc3224011808a 0x13541db8b570dae 0x28243c5801111ee 0x1e943d587ad12aa)) (q (w 0x6c2d9845d0c72 0x244c3128009120e 0xcb418f87ff1162 0xea008c045004e) (w 0x1cfc023843f01c6 0x18c4a98a7711ee 0x4447080e508d6 0x1ffc4658027063e))))))) (q (q (q (q (q (q (w 0x1894004800511da 0x24044588913008a 0x5140ec87808023 0x384438286af0ce2) (w 0xc1407e80fb06d2 0x20c161891b04de 0x1a1c49889550e5a 0x241c46587b10f4a)) (q (w 0x23b423885190c4a 0x344c047401b800a 0x42c04183670e9a 0x146431282ab01fa) (w 0x18f447b803b08e2 0x1ffc483801b12d2 0x22c402286250012 0x23b400889131202))) (q (q (w 0x55c5ab4011800a 0x162412c82a10306 0x2e421085fd0212 0x58c2858d1708b2) (w 0x232c00686e5103a 0x18dc1be866b120e 0x7a43d58a090d0e 0x31fc44e861312aa)) (q (w 0x1e9421f81130dfe 0x1c5420e87df0362 0x23b41928a410f62 0x2c2006c913000a) (w 0x23dc145831100ee 0x4242c4830d16ae 0x19405c84210bfa 0x28440e8d351a2e)))) (q (q (q (w 0x18dc1be866b0412 0x1bfc63f889d0c26 0x1f7c3d781b10226 0x29043d88715083a) (w 0x244c00288ed064a 0x36006845d0b66 0xdc0708d6d11ed 0x153c61e86e50d7a)) (q (w 0x246446a840d06ba 0x148c29482011236 0x241c465800d0a2e 0x1a1c31b837d0cd6) (w 0x10fc08989551262 0x10743ef81b10f4a 0xc9452087b10e2a 0x36489800511da))) (q (q (w 0xdc0c586050165 0x62410088d50a9e 0x3cc1ac83d1031a 0x246c25285c70286) (w 0x314c39680831232 0x34267851908e2 0x19ac31281130362 0x2554498863706fa)) (q (w 0x1c5420e87df0f4a 0x1bfc63f889d0c26 0x244c1928a410f62 0x24480800511da) (w 0x2600887ff008a 0x213412481e90dc5 0x2ac4aa87130542 0x1a8c35589b30cfe))))) (q (q (q (q (w 0xc9409782a70d4a 0x2904317863a801b 0x84c00f40118c4a 0x7044c7813a8037) (w 0x9e4588129098e 0x73c47640318012 0xdc448880e9000a 0xc447089131162)) (q (w 0xc344804031903a 0x84c042403781d6 0x31401b82970722 0x298201bc137131e) (w 0x25ec6d6848b1c16 0x74c1a487ab0e9a 0x13541dc85ad1756 0x11ac48388cb11ee))) (q (q (w 0xda01dc00511da 0x14cc29c81a105a6 0x22c400480f70382 0x263c03689e2806f) (w 0x2445881c10276 0x1edc36b8c84807f 0xc7c19683490f0e 0xee42d6806303ea)) (q (w 0xdc47b84d50076 0x238444e89071196 0x244898625004e 0xfc45883711222) (w 0x246423340278062 0x14242a784451046 0x35405c8b308063 0x79c0cc815d0fbe)))) (q (q (q (w 0x8e40188911004a 0xd8440e81ad120e 0x19aa018c009098e 0x29c4708031006a) (w 0x23b409189071196 0xd84004800506fa 0xc644e80271226 0x8e42a784451811)) (q (w 0xb4c4c7892a806b 0x19ac00e83d7136a 0xdf444e8005006a 0x142c26381b7004e) (w 0xc600480310b32 0xc4470829f1225 0x48c47689071196 0x240028027113a))) (q (q (w 0x2eac4f98c70804f 0x9c04888e08063 0x92c48040358012 0x240138373021a) (w 0x3a45888912806f 0xdc458832508d6 0x14476803505fe 0x240868c8a806b)) (q (w 0x1744ec4037804e 0x43401b82d31382 0xd440e8009004e 0xe144c589848013) (w 0x24441b888b0804f 0x960cc8024806b 0x3ac2ba82130b89 0x374040806a806f)))))) (q (q (q (q (q (w 0x1c201dc625065e 0x14474403f80de 0xb12021c0090006 0x10c17f80458de6) (w 0xea023c0090206 0xe7410c87e10fb6 0x19a418986eb0326 0x7f41ac80fd0556)) (q (w 0x37462886f10d56 0xb6c00188ad065e 0x10c00480470192 0xbfc02281028077) (w 0x11ac22888fa808b 0x95c19081bf02fe 0xcbc30780050cd2 0xe400440478012))) (q (q (w 0x240218045008e 0x3c00440398076 0xd8448240398072 0x65c44c80fd066a) (w 0xe402180090006 0xbfc37981be8077 0x2400280458206 0x1a1c0af40478086)) (q (w 0x2ac3d8828f0d4a 0x24142d68bab0042 0x236c262828d11e6 0xd3c00188c311fa) (w 0x240cb80dd0646 0xe401d80470086 0x7426583628043 0x198c379853710ae)))) (q (q (q (w 0xee00280090206 0xfc3ec80251209 0x22641a788db035a 0xec00188fd0ff6) (w 0x8419d80390012 0x2d442284025800a 0xa3447980910cda 0x2400187fb0996)) (q (w 0x840128047000a 0x140da8008800b 0x86034813a800b 0x24081833f0009) (w 0x1884115801c804b 0x215c00384cb0cc6 0xe608d8650800f 0xc456866901ed))) (q (q (w 0x2ba201dc009000a 0x142c26286690fca 0x31fc4f98010807f 0x24144a485190a36) (w 0xc940ac800311fa 0x10c24082dd0192 0x9401d8009000a 0x10940d1820c8023)) (q (w 0x27424f80b9002e 0x10743ec811500ca 0x24145d587b10e2a 0xc44c828d11e6) (w 0x1314014850b0c6e 0x1401d8325007e 0x4601280090022 0xc00880870ff5))))) (q (q (q (q (w 0x22008c0050012 0x2262008c0110202 0x9a014c0e51476 0x6e414e823f009a) (w 0x60c3e2800d01e6 0x1ccc26e82ad055e 0xc9428d8d890dca 0x139c27680e508d6)) (q (w 0x3631282cb14d2 0x17c56a834d0f31 0x1ebc3de86f100b6 0x39419283c7090a) (w 0x76c2bd40278c4a 0x5d41ac825d0cba 0x68c032814d031a 0x3cc0dc81e100fe))) (q (q (w 0x1504312800d004e 0xa3421989050a66 0x8ac01482dd0c1e 0x1a0447987d9034e) (w 0xc46188fd0596 0x29a427280e5064a 0xec00280090022 0x2262006c043004a)) (q (w 0x23f415f829f021a 0x6dc09d89050ff6 0x4400187fb0996 0x1401d8043001a) (w 0xca445440058012 0x3616288e28013 0x6a004c00911dd 0x66c3284011852e)))) (q (q (q (w 0x960c286b28037 0x1efc27684e70615 0x10e41a08016804f 0xb1c2848c5c8053) (w 0xee3b5800503aa 0xfe00f8005061d 0x52416c8647189d 0x181c0bd4043800a)) (q (w 0x11e00281df135a 0x11d41e583310035 0x14613189108037 0x6a029c2631201) (w 0xc3407c81ed0086 0x11d405180530aaa 0x14131805103aa 0x644032809a8037))) (q (q (w 0x11c55f80f10052 0x140d8850903be 0x2e1c2a080ee8053 0x8dc1608065119a) (w 0x6c428481d505b2 0xa8c42a4043800a 0x67411282990b8e 0x10c18b813502f2)) (q (w 0x3e4014881d011a 0x5444e828503aa 0x155418682b703da 0x260c3ef80050362) (w 0x1400a889d06c2 0x10c01480788087 0x3f41b089830fbe 0xc3444e81ed056e))))))))) (q (q (q (q (q (q (q (w 0x1ffc4808555002a 0x244400d88ed0076 0x22c4489800503aa 0xa60ea81aa8037) (w 0x244400d80050686 0x6a01dc1030037 0x4f200dc03b0de6 0x19440e1813f009e)) (q (w 0x7341ab83cb04a2 0x5f404382df0936 0x18dc26381ab058e 0x1ffc00281d50036) (w 0xec00c87fe8077 0xffc2bb403b800a 0x6c31b830d01f2 0x33a2021c00503aa))) (q (q (w 0x10c5874047819e 0x6c31b855501f2 0x1262027c00503aa 0x11d4480876911aa) (w 0xb7a028c8ed0976 0x171c09c4053800a 0x1d435484610526 0x19402581310fbe)) (q (w 0x31c105804900ae 0x108c2e282d904a6 0x3e402181ed0b56 0x18dc4808555061a) (w 0xec07e81d50036 0x2402025c00500a2 0x64c03c850b009e 0xee01d81230096)))) (q (q (q (w 0x108c1348b53006d 0x3e402181ed018e 0x6c31b8555061a 0x240400281d500a6) (w 0x240201bc03b1162 0x1401b889d002a 0x15d41e28c82802b 0x6c31b83330446)) (q (w 0x75411581ab000a 0x85200ac005002a 0x1bdc170401b800a 0x6e002801b02f6) (w 0xde00281d105f1 0xa201dc0050355 0x140bd4029800a 0x12e002817c8087))) (q (q (w 0x792027c0050301 0x140c74051800a 0x15600281c880a7 0x77a02bc0050399) (w 0x140f5405b800a 0x17e00280ec80bb 0x3d2030c00503e5 0x1409a4069800a)) (q (w 0x1b6002822880d7 0x8c2038c0050199 0x1411d4073800a 0x1de00282b280eb) (w 0x7c203dc0050569 0x14163407f800a 0x20e00281ee8103 0x7e2000c0050001))))) (q (q (q (q (w 0x1405f4085800a 0x22600280d2810f 0x7b2045c0050665 0x140ea408d800a) (w 0x660028018811f 0xaa048c00501b1 0x14108402b800a 0x26e00280ca8133)) (q (w 0x3fa04ec0050395 0x1406b409f800a 0x28e00281208143 0xbb2005c0050015) (w 0x1412240a5800a 0x207403c803c800b 0x29e18088ac807b 0x9c2054c08700a1))) (q (q (w 0x1f448040938126 0x7c02b80428157 0x67401f8016803f 0x18442be857f07b6) (w 0x1d40ce801e807f 0x38b413d8048803f 0x2444168803f003e 0xf34016861100fa)) (q (w 0x5404785750846 0x2ac2aa830d011a 0x6c37f8026803f 0x241c458836113ee) (w 0x38b415481fb11c2 0x1714641823500fe 0x234211801f0c6e 0x184418680050aea)))) (q (q (q (w 0x23c03e80ab0aaa 0x1625080c9002a 0x6e4538b0111c1 0x7e4568b011201) (w 0x5425b80a51201 0x118c1844027800a 0x145c2a685490fbe 0x25243358983034e)) (q (w 0x13341be8361007a 0x12dc3b580fd0246 0x22a016c8ed11c2 0x1f6402f82991066) (w 0x541b089831032 0x5fc05380fd011e 0x15043fd833b05d6 0x88456f86690a86))) (q (q (w 0xa403d83170642 0x23c01380030456 0x244c002c005002a 0x1bc112813e802b) (w 0xa60cc8ad6804f 0x1600280670029 0x194408e80930129 0x16c28880b9151a)) (q (w 0x149c0388065144a 0x1417440158362 0x185402e4005813a 0x244025403d823e) (w 0x19440278184807f 0x15408f807105ee 0x772021c0a30c2a 0xe52024c61500aa)))))) (q (q (q (q (q (w 0x12e04381a5005e 0x14027c00311e5 0xee04c803a80b7 0x144794065805e) (w 0x6600c87fe80cf 0x12e043803b0095 0x8626381ad0041 0x1cc012820300d5)) (q (w 0x2232012c0550142 0x13f45f5406b807a 0x12ec23a87690932 0x13ac17d406f800a) (w 0x27ec4b6836b09e6 0x1e4195807386c2 0x232c48386250246 0x1ca03ac89d103a))) (q (q (w 0x1ce1958625032e 0x8ba03dc0210ffd 0x27c4c78c8b00ee 0x1f600e889c80ef) (w 0x14da03fc607175d 0x760818005003a 0x2a200cc0191161 0x14043850b00fe)) (q (w 0x1742c0803880ff 0x183c02a84c5007e 0x121c0b0848a8073 0x2363a3833a8117) (w 0x2343fd408f8ffe 0x351a046c08f0006 0x1aa4103851d0e4a 0x26c04584ef09d2)))) (q (q (q (w 0xee4193808d11a2 0x23e0aa826a8117 0x25d43bb89550115 0xa3c04786a50d46) (w 0x238446380df144e 0x54037881d00f2 0x48c1be85af0fbe 0x1dac48388f70192)) (q (w 0x234480889d06c2 0x5440e408b800a 0xee461f809b0fbe 0x2824353806f11c2) (w 0x1c3438789750eee 0x2341be89010116 0x143b588f70192 0x5600288f70b16))) (q (q (w 0x152a03ac0750119 0xae4038815304b6 0x18c48084e50a4e 0x19ac2d787df0376) (w 0x238447b837d0c6e 0x132038c0050bee 0x261452b89690c52 0x1c2c38689551276)) (q (w 0x1c4026c5ad0c4a 0xd8403a85f711c2 0x5447b8907113a 0x56002808d0192) (w 0x2072012c76b004a 0x124528832b0086 0x23dc2d686250056 0x5600a8025000a))))) (q (q (q (q (w 0x6d2012c0050231 0xd8444c402b8bee 0xac0cb832b14a2 0x189400180670b5a) (w 0xae00a808d02b6 0x149c0d380b913ad 0x16bc40c87d902ca 0xbac012804d00e6)) (q (w 0x1624020800306c2 0x56c30684bf0c3e 0x2264002808d002a 0x54001802b00ce) (w 0x23b400ac03d0192 0x9a00ac0150672 0x5401a402583ae 0x2600a800902b6))) (q (q (w 0x1447b8b011155 0x22c4001801e804f 0x2240a5402b802a 0x6c1dc801300c6) (w 0x227400f84d500de 0x2340158b01120e 0x5401385ad0192 0x1aa004c0050012)) (q (w 0x2c04036401b85ba 0x2400a82dd0036 0x560de807e8013 0x337a004c0090675) (w 0x23da00dc0090b92 0x1f200fc005009e 0x1400484a10de6 0xc01087fa804f)))) (q (q (q (w 0x3041e7402180f6 0x152c05c8465186a 0x25243ef851702a6 0xd8428581a71306) (w 0xae002800901fa 0x207403c832b14a1 0x227433583610056 0x1dac2d6862506fa)) (q (w 0x84091801f004e 0x36ec4b78baa8057 0x1440eb8589062e 0x181c04083b30c3e) (w 0x142c663849f0bf2 0x65c39b403d898a 0xd8407e8819172e 0x22643b585ad0012))) (q (q (w 0x840158003007a 0x7e00f80270ed6 0xbfc3b5800711c1 0x1f7a003c0090942) (w 0x20bc581819d004a 0x24043c3831700be 0x1ffc312808900ee 0x7c00388f711c2)) (q (w 0x13c40314021800a 0x23dc4708021103a 0x86002801f000e 0x132c1718105116d) (w 0x9601080030ff6 0x1fec26581ad03c5 0x2e5c02680290fb2 0xd8413388db1032))))))) (q (q (q (q (q (w 0x226400180070c6e 0x84001802500ce 0x2272003c01f0192 0x7c00484a1005a) (w 0x128400e4021800e 0x162c4ee401d8012 0xc7427081830b96 0x146428d826706c2)) (q (w 0x60a012c0091292 0x9429a80310562 0x25242db851b0a32 0x16c13388db16a2) (w 0xc00484a101fa 0x1c06488990c4a 0x7c010801d0006 0xd4379800c800f))) (q (q (w 0x3600482ff0ed6 0xe54008805700a1 0xc5c4b2803b005e 0xe5200ec0071162) (w 0xef4023401f80ca 0x2d840198059076e 0xa2404b87df1166 0x246c00d85c70a32)) (q (w 0x23dc4838009130a 0xca00dc005033a 0xa24139809701b6 0x23dc48385c70cae) (w 0x6a2010c0050012 0x1f7c04180970186 0x177428b845908c2 0x4b400d80210cb2)))) (q (q (q (w 0x1a4029819d06ea 0x23dc2d68625003e 0x560028015103a 0xa2c10c827f0bc9) (w 0x1447b85ad002a 0x1de43c589650b16 0x1ab449889551412 0x1ec43d287ab0f5a)) (q (w 0x324480801d1756 0x6407e88f7001a 0x1c4588009113a 0x85c7164015800a) (w 0xea401b85fd043a 0xa5c008838f0002 0x21c01189010096 0x238423582d5103a))) (q (q (w 0x22c447b85ad002a 0x3431280090032 0x41a000c005000e 0x61c22286a509ca) (w 0x8e41da87d9002e 0x2ba42fc81b3010a 0x22b401e86691032 0x2400780fd11e6)) (q (w 0x13140018007001a 0x416d80050002 0x4c07b88188023 0x29c33488f311b6) (w 0x14001800d001e 0x600380010022 0x24043098e2100b9 0x1e0008055007e))))) (q (q (w 0x1c00484a10089 0xe4003400d8002 0x182007c0050002 0x2f5c1208b0303ae) (w 0x139c1a4878707f6 0xee404485b7016e 0x230c47981650b5a 0x34312800304ce)) (q (w 0x128400081bf08d6 0x140048007001e 0x2c1b9848c8007 0x4003860f0cd2) (w 0x15d8003014e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h51 h56 h58 h59 h64 h74 h79 h92 h100 h112 h120 h122 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2711032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3938,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z960 u20 20) u51 51),(R u101 Z1891 101),(R u121 Z2941 121)⟩,⟨⟨Z288,Z4042,Z288,Z288⟩,(R u85 Z1168 85),Z2117,Z3333⟩,⟨⟨Z532,(R (R Z4151 u51 51) u60 60),Z532,Z532⟩,(R u21 Z1449 21),(R u112 Z2359 112),Z3591⟩,⟨(R u79 Z762 79),Z1609,Z2643,Z3817⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3960 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1036 u92 92),(R u101 Z1936 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u79 Z346 79),(R Z4064 u127 127),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1222,Z2170,Z3424⟩,⟨Z558,Z1511,(R u112 Z2409 112),Z3653⟩,⟨(R u79 Z804 79),Z1659,(R u37 (R u21 Z2720 21) 37),Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4002,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),Z1983,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z429,Z4088,Z429,Z429⟩,Z1288,(R u112 Z2256 112),Z3471⟩,⟨(R (R Z617 u74 74) u92 92),Z1538,(R u112 Z2478 112),Z3708⟩,⟨(R u112 Z822 112),Z1732,Z2799,Z3895⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4021 u20 20),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1129,(R u56 (R u36 Z2030 36) 56),(R Z3237 u59 59)⟩,⟨⟨Z473,(R Z4121 u60 60),Z473,Z473⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2320 101),Z3524⟩,⟨Z690,Z1560,Z2551,Z3747⟩,⟨(R Z906 u20 20),(R Z1813 u100 100),(R (R u56 Z2883 56) u64 64),(R Z3917 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3944,(R u65 Z21 65),(R u65 Z21 65)⟩,Z971,(R u101 Z1898 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z296 u69 69),Z4048,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1180,(R (R Z2140 u44 44) u58 58),Z3341⟩,⟨⟨Z542,(R Z4157 u60 60),Z542,Z542⟩,(R u85 Z1475 85),(R u112 Z2367 112),Z3613⟩,⟨(R u79 Z771 79),(R Z1630 u64 64),Z2647,Z3828⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3984,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1040 u92 92),(R u101 Z1940 101),(R u57 Z3112 57)⟩,⟨⟨Z377,Z4069,Z377,Z377⟩,Z1235,(R (R Z2194 u44 44) u59 59),Z3436⟩,⟨Z576,Z1515,(R u112 (R u79 Z2417 79) 112),Z3660⟩,⟨(R u79 Z808 79),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2746 85) 101),Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4007,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),(R u101 Z1988 101),Z3199⟩,⟨⟨(R u65 Z449 65),Z4093,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1310 u28 28) u58 58),Z2265,Z3488⟩,⟨(R (R Z642 u5 5) u15 15),Z1542,(R u112 Z2484 112),Z3715⟩,⟨(R u21 (R u1 Z842 1) 21),Z1757,(R u56 Z2814 56),Z3901⟩⟩,⟨⟨⟨Z178,(R (R Z4027 u20 20) u51 51),Z178,Z178⟩,(R u21 Z1140 21),Z2064,(R u112 Z3309 112)⟩,⟨⟨Z478,(R Z4126 u51 51),Z478,Z478⟩,(R Z1367 u59 59),Z2336,Z3563⟩,⟨Z697,(R Z1574 u15 15),(R Z2565 u58 58),Z3756⟩,⟨Z923,(R u36 Z1828 36),(R u57 Z2924 57),(R Z3922 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,(R u37 Z1910 37),(R u121 Z3039 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4052,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u56 Z1197 56),Z2145,Z3388⟩,⟨⟨Z546,(R Z4165 u60 60),Z546,Z546⟩,(R u85 Z1490 85),(R u112 Z2371 112),Z3617⟩,⟨(R u79 Z775 79),Z1647,Z2682,Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3990,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1052 21),(R u37 Z1959 37),(R u121 Z3138 121)⟩,⟨⟨Z400,(R Z4076 u60 60),Z400,Z400⟩,(R u57 Z1248 57),Z2218,Z3445⟩,⟨(R (R Z590 u28 28) u44 44),Z1524,(R u112 Z2466 112),Z3666⟩,⟨(R u112 (R u79 Z812 79) 112),(R u101 (R u65 Z1704 65) 101),(R u56 Z2766 56),Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),(R u101 Z1998 101),(R Z3209 u122 122)⟩,⟨⟨Z462,Z4100,Z462,Z462⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2278 37),Z3500⟩,⟨(R u79 Z648 79),Z1546,Z2488,Z3721⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,(R (R Z2856 u120 120) u127 127),Z3905⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4032 u20 20),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1145 21),(R u57 Z2076 57),Z3319⟩,⟨⟨Z484,(R Z4132 u127 127),Z484,Z484⟩,Z1384,Z2348,Z3569⟩,⟨(R Z719 u74 74),Z1584,Z2586,Z3773⟩,⟨Z927,(R u36 Z1841 36),(R u57 Z2928 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3954 u51 51),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1021,Z1931,(R Z3099 u122 122)⟩,⟨⟨(R u79 Z335 79),(R Z4058 u51 51),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1214,(R (R Z2166 u74 74) u122 122),Z3410⟩,⟨Z554,Z1501,Z2394,Z3635⟩,⟨Z791,(R Z1655 u92 92),(R (R Z2699 u100 100) u120 120),Z3840⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3996,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1065 85),(R u37 Z1970 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z404,Z4082,Z404,Z404⟩,(R u121 Z1271 121),Z2222,Z3456⟩,⟨(R Z613 u74 74),Z1532,(R u112 Z2473 112),Z3677⟩,⟨Z817,(R u36 Z1726 36),Z2778,Z3883⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4017 u20 20),(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1109 85),Z2011,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,(R (R Z1339 u74 74) u122 122),Z2299,Z3517⟩,⟨Z671,Z1553,Z2541,Z3737⟩,⟨Z900,(R Z1791 u51 51),(R u56 Z2869 56),(R Z3911 u51 51)⟩⟩,⟨⟨⟨Z262,Z4036,Z262,Z262⟩,(R u85 Z1158 85),(R u121 Z2100 121),Z3325⟩,⟨⟨Z520,Z4146,Z520,Z520⟩,(R Z1391 u92 92),Z2354,Z3575⟩,⟨(R u79 Z751 79),(R u79 Z1596 79),(R Z2592 u122 122),Z3778⟩,⟨Z934,(R u37 Z1873 37),(R u121 Z2937 121),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3939 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,Z967,(R u101 Z1894 101),(R u121 Z2942 121)⟩,⟨⟨Z290,(R Z4043 u51 51),Z290,Z290⟩,(R u85 Z1169 85),Z2124,Z3335⟩,⟨⟨(R Z533 u15 15),(R Z4152 u51 51),(R Z533 u15 15),(R Z533 u15 15)⟩,(R u21 Z1452 21),Z2362,Z3602⟩,⟨(R u79 Z763 79),Z1620,Z2644,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3981 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1037 u92 92),(R u101 Z1937 101),Z3105⟩,⟨⟨(R Z349 u69 69),Z4065,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1225,Z2188,Z3432⟩,⟨Z565,Z1512,(R u112 (R u79 Z2412 79) 112),Z3654⟩,⟨(R u79 Z805 79),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4003 u51 51),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1079 21),(R u101 Z1985 101),Z3186⟩,⟨⟨(R u65 Z443 65),(R Z4089 u51 51),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1293,Z2259,Z3472⟩,⟨Z618,Z1539,(R u112 Z2480 112),Z3710⟩,⟨(R u112 Z823 112),Z1737,(R Z2802 u120 120),Z3896⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4023 u20 20),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1130 21),(R u112 Z2046 112),(R u112 Z3302 112)⟩,⟨⟨Z474,Z4122,Z474,Z474⟩,(R (R Z1364 u28 28) u59 59),Z2325,Z3525⟩,⟨Z691,Z1562,Z2557,Z3749⟩,⟨Z920,(R Z1814 u100 100),(R (R u56 Z2884 56) u64 64),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3945,(R u65 Z22 65),(R u65 Z22 65)⟩,Z972,(R u101 (R Z1904 u69 69) 101),(R u121 Z3027 121)⟩,⟨⟨(R Z297 u69 69),(R Z4049 u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1182,(R (R Z2141 u44 44) u58 58),Z3351⟩,⟨⟨(R u79 Z543 79),Z4158,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u85 Z1481 85),(R u112 Z2368 112),Z3614⟩,⟨(R u79 Z772 79),(R (R Z1631 u28 28) u64 64),(R u56 (R u36 Z2659 36) 56),Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3985,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1041 u92 92),(R u101 Z1941 101),(R u57 Z3117 57)⟩,⟨⟨Z378,Z4071,Z378,Z378⟩,(R u57 Z1239 57),(R (R Z2195 u44 44) u59 59),Z3437⟩,⟨(R Z587 u44 44),Z1516,(R u79 Z2421 79),Z3661⟩,⟨(R u79 Z809 79),(R u101 (R u65 Z1692 65) 101),Z2753,Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R Z3205 u122 122)⟩,⟨⟨(R u65 Z450 65),(R Z4097 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1311 u28 28) u58 58),(R u112 Z2268 112),Z3491⟩,⟨(R (R Z644 u5 5) u15 15),Z1543,(R u112 Z2485 112),Z3716⟩,⟨(R u21 (R u1 Z847 1) 21),Z1758,(R u56 Z2815 56),Z3902⟩⟩,⟨⟨⟨Z179,(R Z4028 u20 20),Z179,Z179⟩,(R u21 Z1142 21),(R u57 Z2067 57),(R (R Z3312 u120 120) u127 127)⟩,⟨⟨Z479,Z4127,Z479,Z479⟩,Z1378,Z2339,Z3564⟩,⟨Z701,(R Z1577 u15 15),(R Z2566 u58 58),Z3763⟩,⟨Z924,(R u36 Z1831 36),(R u57 Z2925 57),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3950,(R u65 Z27 65),(R u65 Z27 65)⟩,Z983,(R u37 Z1911 37),(R u121 Z3040 121)⟩,⟨⟨(R u79 Z331 79),Z4054,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u56 Z1202 56),Z2148,Z3395⟩,⟨⟨Z547,(R (R Z4166 u60 60) u127 127),Z547,Z547⟩,(R u85 Z1493 85),Z2373,Z3618⟩,⟨Z777,Z1648,Z2688,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),(R u121 Z3150 121)⟩,⟨⟨Z401,Z4077,Z401,Z401⟩,(R u57 Z1251 57),Z2219,Z3447⟩,⟨(R (R Z591 u28 28) u44 44),Z1527,(R u112 Z2467 112),Z3668⟩,⟨(R u112 (R u79 Z813 79) 112),Z1712,(R u56 Z2767 56),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),(R u101 Z1999 101),(R Z3210 u122 122)⟩,⟨⟨Z463,(R Z4101 u127 127),Z463,Z463⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2281 37),Z3501⟩,⟨(R u79 Z656 79),Z1547,(R Z2511 u51 51),Z3722⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1770 36),(R u56 Z2863 56),Z3907⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z4033 u20 20) u127 127),(R Z192 u100 100),(R Z192 u100 100)⟩,Z1154,(R u57 Z2080 57),Z3321⟩,⟨⟨Z512,(R Z4141 u51 51),Z512,Z512⟩,(R Z1388 u92 92),Z2349,Z3570⟩,⟨(R Z720 u74 74),(R u79 Z1585 79),(R Z2588 u122 122),Z3774⟩,⟨Z929,(R (R u36 Z1842 36) u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3927⟩⟩⟩,⟨⟨⟨⟨Z35,Z3955,Z35,Z35⟩,Z1025,(R u101 Z1932 101),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z336,Z4059,Z336,Z336⟩,Z1216,(R (R Z2167 u74 74) u122 122),Z3412⟩,⟨(R u79 Z555 79),Z1503,Z2399,Z3641⟩,⟨Z794,Z1656,(R u37 (R u21 Z2710 21) 37),Z3841⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3997,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1066 85),(R u37 Z1971 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z405,Z4083,Z405,Z405⟩,(R u121 Z1274 121),(R u112 Z2250 112),Z3458⟩,⟨(R (R Z614 u74 74) u92 92),Z1533,(R u112 Z2474 112),Z3680⟩,⟨(R u112 Z818 112),(R u36 Z1727 36),Z2796,Z3884⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4018 u20 20),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1110 85),(R u56 (R u36 Z2017 36) 56),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z470,(R Z4117 u51 51),Z470,Z470⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u101 Z2310 101),Z3519⟩,⟨Z677,Z1554,Z2542,Z3739⟩,⟨Z901,Z1808,(R u56 Z2872 56),Z3912⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4037,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1159 85),(R u121 Z2102 121),Z3327⟩,⟨⟨Z521,(R Z4147 u127 127),Z521,Z521⟩,(R Z1392 u92 92),(R Z2355 u48 48),Z3577⟩,⟨(R u79 Z756 79),(R Z1601 u127 127),(R Z2593 u122 122),Z3780⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),(R Z3933 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3942,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z969,(R u101 Z1895 101),(R u121 Z2943 121)⟩,⟨⟨Z291,Z4044,Z291,Z291⟩,(R u85 Z1170 85),Z2135,Z3337⟩,⟨⟨(R u79 Z539 79),(R (R Z4153 u51 51) u127 127),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u21 Z1461 21),Z2365,Z3608⟩,⟨(R u79 Z764 79),(R (R Z1628 u28 28) u64 64),Z2645,Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3982 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1038,(R u101 Z1938 101),(R u57 Z3106 57)⟩,⟨⟨Z353,Z4066,Z353,Z353⟩,(R Z1230 u120 120),(R (R Z2191 u44 44) u59 59),Z3433⟩,⟨Z566,Z1513,(R u112 Z2413 112),Z3656⟩,⟨(R u79 Z806 79),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4004 u51 51),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1081 21),(R u101 Z1986 101),Z3188⟩,⟨⟨(R u65 Z446 65),(R Z4090 u51 51),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1294,(R u112 Z2261 112),Z3473⟩,⟨(R (R Z639 u5 5) u15 15),Z1540,(R u112 Z2482 112),Z3712⟩,⟨Z830,Z1755,(R Z2803 u120 120),Z3899⟩⟩,⟨⟨⟨Z173,(R Z4024 u20 20),Z173,Z173⟩,(R u21 Z1131 21),(R u112 Z2052 112),Z3303⟩,⟨⟨Z475,(R Z4123 u127 127),Z475,Z475⟩,(R (R Z1365 u28 28) u59 59),Z2329,Z3543⟩,⟨Z694,Z1566,(R Z2562 u58 58),Z3752⟩,⟨Z921,(R u36 Z1822 36),(R (R u56 Z2885 56) u64 64),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3946,(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,Z1905,(R u121 Z3028 121)⟩,⟨⟨(R Z298 u69 69),Z4050,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1190,(R Z2142 u58 58),Z3375⟩,⟨⟨(R u79 Z544 79),(R Z4160 u127 127),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u85 Z1482 85),(R u112 Z2369 112),Z3615⟩,⟨(R u79 Z773 79),(R (R Z1632 u28 28) u64 64),Z2675,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3986,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),Z1957,(R u57 Z3118 57)⟩,⟨⟨Z383,(R Z4072 u51 51),Z383,Z383⟩,(R u57 Z1242 57),Z2205,Z3439⟩,⟨(R (R Z588 u28 28) u44 44),Z1518,(R u79 Z2426 79),Z3663⟩,⟨(R u112 (R u79 Z810 79) 112),(R u101 (R u65 Z1698 65) 101),(R u56 Z2764 56),Z3877⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4011 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1086 21),(R u101 Z1996 101),(R Z3206 u122 122)⟩,⟨⟨(R Z455 u74 74),(R Z4098 u60 60),(R Z455 u74 74),(R Z455 u74 74)⟩,(R (R Z1312 u28 28) u58 58),(R Z2273 u100 100),Z3495⟩,⟨(R u79 Z645 79),Z1544,(R u112 Z2486 112),Z3718⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1760 u100 100),(R u56 Z2816 56),Z3903⟩⟩,⟨⟨⟨Z181,(R Z4029 u20 20),Z181,Z181⟩,(R u21 Z1143 21),(R u57 Z2070 57),Z3317⟩,⟨⟨Z480,(R Z4130 u60 60),Z480,Z480⟩,Z1379,Z2346,Z3566⟩,⟨Z705,Z1580,(R Z2567 u58 58),Z3767⟩,⟨Z925,(R (R u36 Z1839 36) u44 44),(R u57 Z2926 57),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,Z985,(R u37 Z1913 37),(R u121 Z3041 121)⟩,⟨⟨Z333,Z4055,Z333,Z333⟩,(R Z1203 u20 20),Z2154,Z3399⟩,⟨⟨(R u79 Z550 79),(R Z4167 u127 127),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1496,Z2374,Z3619⟩,⟨Z788,(R Z1653 u92 92),(R (R Z2694 u100 100) u120 120),Z3835⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3992,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1060 85),(R u37 Z1961 37),(R Z3155 u127 127)⟩,⟨⟨Z402,(R Z4078 u127 127),Z402,Z402⟩,(R u121 Z1265 121),Z2220,Z3449⟩,⟨Z600,Z1529,(R u112 Z2468 112),Z3670⟩,⟨Z815,(R u36 Z1723 36),(R u56 Z2768 56),Z3881⟩⟩,⟨⟨⟨Z139,(R Z4015 u127 127),Z139,Z139⟩,(R u85 Z1107 85),(R u101 Z2000 101),Z3225⟩,⟨⟨Z465,(R Z4102 u127 127),Z465,Z465⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u37 Z2287 37),Z3505⟩,⟨(R u79 Z657 79),Z1548,(R u121 Z2516 121),Z3724⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1774 36),(R u56 Z2865 56),Z3908⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4034,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1156 85),(R u121 Z2093 121),Z3322⟩,⟨⟨Z515,Z4142,Z515,Z515⟩,(R Z1389 u92 92),(R Z2351 u48 48),Z3572⟩,⟨Z721,(R u79 Z1587 79),(R Z2589 u122 122),Z3775⟩,⟨Z930,(R (R u36 Z1843 36) u44 44),(R u121 Z2935 121),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3958 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1028,(R u101 Z1933 101),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R u79 Z343 79),(R Z4062 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1219,(R (R Z2168 u74 74) u122 122),Z3415⟩,⟨(R u79 Z556 79),Z1504,(R (R Z2404 u15 15) u48 48),Z3651⟩,⟨(R (R Z799 u15 15) u48 48),(R Z1657 u92 92),(R u37 (R u21 Z2716 21) 37),Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3998,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z406,Z4084,Z406,Z406⟩,(R u121 Z1277 121),Z2252,Z3469⟩,⟨(R (R Z615 u74 74) u92 92),Z1536,(R u112 Z2475 112),Z3684⟩,⟨(R u112 Z819 112),(R u36 Z1728 36),Z2797,Z3885⟩⟩,⟨⟨⟨Z152,(R Z4019 u20 20),Z152,Z152⟩,(R u85 Z1111 85),(R u56 (R u36 Z2023 36) 56),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z471,Z4118,Z471,Z471⟩,Z1341,(R u101 Z2311 101),Z3521⟩,⟨Z684,Z1557,Z2545,Z3742⟩,⟨Z903,Z1810,(R (R u56 Z2880 56) u64 64),Z3913⟩⟩,⟨⟨⟨Z284,Z4039,Z284,Z284⟩,(R u85 Z1166 85),(R u121 Z2106 121),Z3328⟩,⟨⟨Z522,(R Z4148 u51 51),Z522,Z522⟩,Z1393,(R u112 Z2356 112),Z3578⟩,⟨(R u79 Z757 79),Z1606,Z2641,Z3782⟩,⟨Z953,(R u101 Z1889 101),(R u121 Z2939 121),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3943 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,Z970,(R u101 Z1896 101),(R u121 Z2944 121)⟩,⟨⟨Z293,(R Z4047 u60 60),Z293,Z293⟩,(R u85 Z1171 85),(R (R Z2138 u44 44) u58 58),Z3339⟩,⟨⟨Z541,(R Z4156 u60 60),Z541,Z541⟩,Z1470,(R u112 Z2366 112),Z3610⟩,⟨(R u79 Z766 79),(R (R Z1629 u28 28) u64 64),Z2646,Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1039 u92 92),(R u101 Z1939 101),(R u57 Z3111 57)⟩,⟨⟨Z370,Z4068,Z370,Z370⟩,(R Z1232 u120 120),(R (R Z2193 u44 44) u59 59),Z3434⟩,⟨Z570,Z1514,(R u112 (R u79 Z2415 79) 112),Z3658⟩,⟨(R u112 (R u79 Z807 79) 112),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2745 85) 101),Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1082 21),(R u101 Z1987 101),Z3193⟩,⟨⟨(R u65 Z447 65),Z4092,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1305,(R u112 Z2262 112),Z3475⟩,⟨(R (R Z640 u5 5) u15 15),Z1541,(R u112 Z2483 112),Z3713⟩,⟨(R u21 (R u1 Z836 1) 21),Z1756,Z2806,(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z175,(R Z4026 u20 20),Z175,Z175⟩,(R u21 Z1133 21),(R (R Z2060 u100 100) u120 120),(R u112 Z3306 112)⟩,⟨⟨Z477,Z4125,Z477,Z477⟩,(R (R Z1366 u28 28) u59 59),Z2335,Z3546⟩,⟨Z696,Z1571,(R Z2563 u58 58),Z3754⟩,⟨Z922,(R u36 Z1825 36),(R u57 Z2923 57),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,(R u37 Z1907 37),(R u121 Z3029 121)⟩,⟨⟨Z300,Z4051,Z300,Z300⟩,(R u56 Z1191 56),(R (R Z2143 u44 44) u58 58),Z3384⟩,⟨⟨(R u79 Z545 79),(R Z4161 u127 127),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u85 Z1487 85),(R u112 Z2370 112),Z3616⟩,⟨(R u79 Z774 79),Z1641,Z2677,Z3831⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3988,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),Z1958,(R u121 Z3137 121)⟩,⟨⟨Z389,Z4073,Z389,Z389⟩,(R u57 Z1245 57),Z2217,Z3443⟩,⟨(R (R Z589 u28 28) u44 44),Z1519,(R u112 Z2462 112),Z3665⟩,⟨(R u79 Z811 79),(R u101 (R u65 Z1703 65) 101),(R u56 Z2765 56),Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4012 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R u101 Z1997 101),(R Z3207 u122 122)⟩,⟨⟨Z460,Z4099,Z460,Z460⟩,(R Z1313 u58 58),Z2276,Z3496⟩,⟨(R u79 Z647 79),Z1545,(R u112 Z2487 112),Z3719⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1761 u100 100),Z2851,Z3904⟩⟩,⟨⟨⟨Z184,(R (R Z4031 u20 20) u60 60),Z184,Z184⟩,(R u21 Z1144 21),(R u57 Z2074 57),Z3318⟩,⟨⟨Z481,Z4131,Z481,Z481⟩,Z1381,Z2347,Z3568⟩,⟨(R Z718 u74 74),(R u79 Z1582 79),Z2583,Z3769⟩,⟨Z926,(R (R u36 Z1840 36) u44 44),(R u57 Z2927 57),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1016,(R u37 Z1915 37),Z3095⟩,⟨⟨(R u79 Z334 79),Z4057,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1213,(R Z2164 u122 122),Z3408⟩,⟨(R u79 Z551 79),Z1500,Z2382,Z3620⟩,⟨Z789,(R Z1654 u92 92),(R (R Z2696 u100 100) u120 120),Z3839⟩⟩,⟨⟨⟨Z88,Z3995,Z88,Z88⟩,(R u85 Z1062 85),(R u37 Z1969 37),Z3158⟩,⟨⟨Z403,Z4081,Z403,Z403⟩,(R u121 Z1268 121),Z2221,Z3454⟩,⟨(R (R Z612 u74 74) u92 92),Z1530,(R u112 Z2469 112),Z3675⟩,⟨(R u112 Z816 112),(R u36 Z1724 36),Z2770,Z3882⟩⟩,⟨⟨⟨Z141,(R Z4016 u127 127),Z141,Z141⟩,(R u85 Z1108 85),Z2009,Z3231⟩,⟨⟨Z466,Z4114,Z466,Z466⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u37 Z2291 37),Z3506⟩,⟨(R Z669 u69 69),Z1550,Z2537,Z3733⟩,⟨Z883,Z1783,(R u56 Z2866 56),Z3910⟩⟩,⟨⟨⟨Z247,Z4035,Z247,Z247⟩,(R u85 Z1157 85),(R u121 Z2096 121),Z3323⟩,⟨⟨Z516,(R Z4145 u60 60),Z516,Z516⟩,(R Z1390 u92 92),(R Z2353 u48 48),Z3574⟩,⟨(R Z723 u74 74),(R u79 Z1591 79),(R Z2591 u122 122),Z3776⟩,⟨Z932,(R (R u36 Z1844 36) u44 44),(R u121 Z2936 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3959,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1031,(R u101 Z1934 101),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u79 Z344 79),Z4063,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1220,(R (R Z2169 u74 74) u122 122),Z3417⟩,⟨(R u79 Z557 79),Z1507,(R (R Z2406 u15 15) u48 48),Z3652⟩,⟨(R (R Z801 u15 15) u48 48),(R Z1658 u92 92),(R u37 (R u21 Z2719 21) 37),Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4001,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,(R u37 Z1974 37),(R Z3183 u58 58)⟩,⟨⟨(R u1 Z408 1),Z4087,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1282,(R u112 Z2255 112),Z3470⟩,⟨(R Z616 u92 92),Z1537,(R u112 Z2477 112),Z3707⟩,⟨(R u112 Z821 112),Z1729,Z2798,Z3886⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4020 u20 20),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1112 85),(R u36 Z2024 36),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z472,Z4119,Z472,Z472⟩,Z1353,(R u101 Z2317 101),Z3522⟩,⟨Z687,Z1558,Z2548,Z3746⟩,⟨(R Z904 u20 20),Z1811,(R (R u56 Z2881 56) u64 64),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z287,Z4040,Z287,Z287⟩,(R u85 Z1167 85),Z2112,Z3331⟩,⟨⟨Z528,(R Z4149 u51 51),Z528,Z528⟩,Z1447,(R u112 Z2358 112),Z3579⟩,⟨(R u79 Z761 79),Z1608,Z2642,Z3783⟩,⟨(R (R Z959 u20 20) u51 51),(R u101 Z1890 101),(R u121 Z2940 121),(R Z3937 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
