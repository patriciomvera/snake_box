import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2612989 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3959857203) (lf 123709890977949) (lf 3457393)) (node (lf 113261375774854) (lf 68723839311901) (lf 1071984270166999206) (lf 11275624488)) (node (lf 1946378259) (lf 14295801989) (lf 16712007864) (lf 16912449643)) (node (lf 26940786663461) (lf 6510223437) (lf 3514795) (lf 26940786663461))) (node (node (lf 13221568645) (lf 103915996881045) (lf 1826911) (lf 3408255)) (node (lf 29139004497941) (lf 103915996946589) (lf 1941739) (lf 2031779)) (node (lf 204817) (lf 13356277897) (lf 68726792364093) (lf 204817)) (node (lf 1417379) (lf 14698586323) (lf 3309867) (lf 1417379))) (node (node (lf 11208417415) (lf 12953526453) (lf 140202833862863) (lf 85772107743256)) (node (lf 117108257235077) (lf 17114325179) (lf 7449927727) (lf 117660629778496)) (node (lf 319523) (lf 1679437) (lf 1720444884831944766) (lf 319523)) (node (lf 8707709976289488437388) (lf 990909030104334484) (lf 3293515) (lf 8707709976289488437388))) (node (node (lf 10268778629) (lf 136902151184537) (lf 1892579) (lf 139648178307096)) (node (lf 10268893331) (lf 581699) (lf 1007699) (lf 123159530176596)) (node (lf 12148121765) (lf 5436465223) (lf 141304224751841) (lf 12148121765)) (node (lf 1450033) (lf 14832853147) (lf 3318163) (lf 1450033)))) (node (node (node (lf 1597573) (lf 1532083) (lf 139103322218709) (lf 3391859)) (node (lf 936845489248256136) (lf 106115557187765) (lf 16712016103) (lf 12886237248)) (node (lf 119859250946194) (lf 56630687883271) (lf 8389615707) (lf 139654889193596)) (node (lf 10920940888539839889416) (lf 123709085573265) (lf 3391763) (lf 10920940888539839889416))) (node (node (lf 11074183301) (lf 846776247694688404) (lf 6510338135) (lf 3539327)) (node (lf 46732801187861) (lf 9298010295745849426076) (lf 1941613) (lf 17046986878)) (node (lf 794641) (lf 114362498449544) (lf 1711436585126035516) (lf 794641)) (node (lf 1532067) (lf 14698569875) (lf 3473717) (lf 1532067))) (node (node (lf 22541666164743) (lf 12953526441) (lf 1843297) (lf 98966247473176)) (node (lf 117110136348821) (lf 4362592317) (lf 140203773452495) (lf 15772155968)) (node (lf 1368227) (lf 7315497029) (lf 140204578824383) (lf 1368227)) (node (lf 7449485359) (lf 1540282755446358038) (lf 3424597) (lf 7449485359))) (node (node (lf 11342585993) (lf 12685107355) (lf 127558517031076) (lf 105563585773596)) (node (lf 14429659287) (lf 1630403) (lf 679987) (lf 123159664394326)) (node (lf 1368103) (lf 7449862223) (lf 1157564759124410592) (lf 1368103)) (node (lf 3288703017) (lf 1810525) (lf 3490145) (lf 3288703017)))) (node (node (node (lf 1335443) (lf 33538661720085) (lf 139103322218653) (lf 3375485)) (node (lf 10403094675) (lf 139100906021045) (lf 136904835915945) (lf 14228414548)) (node (lf 990878240020267148) (lf 13893165191) (lf 17114833147) (lf 990878240020267148)) (node (lf 6789194545579406164104) (lf 15101206673) (lf 3490073) (lf 6789194545579406164104))) (node (node (lf 4764917767) (lf 12416508055) (lf 8523604059) (lf 10939924496)) (node (lf 117108257235091) (lf 8523358271) (lf 16980484301) (lf 16644374568)) (node (lf 6509797393) (lf 12175328519692063703106) (lf 1153060609606910172) (lf 6509797393)) (node (lf 12685025453) (lf 1531274456545771540) (lf 3408193) (lf 12685025453))) (node (node (lf 84122371432583) (lf 16711622825) (lf 1153045214564942032) (lf 116558433779736)) (node (lf 7822230220957885309074) (lf 141300197744817) (lf 1144045712696787118) (lf 14228676692)) (node (lf 29140078370853) (lf 14832738501) (lf 1153061708313116862) (lf 29140078370853)) (node (lf 12819243183) (lf 122060220809414) (lf 3359063) (lf 12819243183))) (node (node (lf 95117487743109) (lf 16845856923) (lf 13208364209916567371846) (lf 117658213859356)) (node (lf 1253401) (lf 1459208065340948484) (lf 2056371) (lf 139652339056726)) (node (lf 127005338443943) (lf 14027448463) (lf 3187075) (lf 127005338443943)) (node (lf 97318524493969) (lf 53332555767837) (lf 3408231) (lf 97318524493969)))) (node (node (node (lf 4630585349) (lf 11363464594523139899412) (lf 139103053652125) (lf 3506557)) (node (lf 14161240211) (lf 139101174472885) (lf 16712016041) (lf 15033720928)) (node (lf 237593) (lf 127007486173319) (lf 17114816699) (lf 237593)) (node (lf 8560118009301034123400) (lf 6107603027) (lf 3457321) (lf 8560118009301034123400))) (node (node (lf 13355786375) (lf 104465954128022) (lf 123710025195735) (lf 117657408552976)) (node (lf 86321931657349) (lf 140200686117051) (lf 1135037413930401964) (lf 139650057355316)) (node (lf 6510092313) (lf 1695939) (lf 1153060608667254972) (lf 6510092313)) (node (lf 11611185293) (lf 117112149942421) (lf 3342663) (lf 11611185293))) (node (node (lf 11342520455) (lf 101716973658265) (lf 140752589668560) (lf 10201423896)) (node (lf 47830433718291) (lf 1153027620231151792) (lf 1657385143260479536) (lf 2031683)) (node (lf 11611218085) (lf 14832738445) (lf 141304359002305) (lf 11611218085)) (node (lf 11745419407) (lf 6376104027) (lf 3490135) (lf 11745419407))) (node (node (lf 112711552966797) (lf 68723570860085) (lf 128108608413863) (lf 16644276252)) (node (lf 101165338640532) (lf 14295801989) (lf 137454121795762) (lf 139653010145376)) (node (lf 15503581351) (lf 16040845519) (lf 3326211) (lf 15503581351)) (node (lf 106114751733905) (lf 68725718556701) (lf 3178861) (lf 106114751733905))))) (node (node (node (node (lf 1106053) (lf 3557187603) (lf 139103053766869) (lf 3482023)) (node (lf 792713258540826760) (lf 33538661785629) (lf 1044962122311188646) (lf 12080021539)) (node (lf 102814874558611) (lf 1630279) (lf 140754200363192) (lf 17047576702)) (node (lf 22542605918217) (lf 6510223377) (lf 3547567) (lf 22542605918217))) (node (node (lf 10000375941) (lf 846777897163571364) (lf 69825498701915) (lf 3441023)) (node (lf 46731190542357) (lf 139100905971885) (lf 1958123) (lf 16912449571)) (node (lf 532505) (lf 15637995657) (lf 1711436586065690716) (lf 532505)) (node (lf 1532077) (lf 14295916691) (lf 3375413) (lf 1532077))) (node (node (lf 13355901063) (lf 12416622761) (lf 140202699612375) (lf 10200834072)) (node (lf 117110136316053) (lf 17114325167) (lf 8523735119) (lf 123158187999296)) (node (lf 417827) (lf 6241787981) (lf 1720444884026638398) (lf 417827)) (node (lf 1433647) (lf 120960574849172) (lf 3342667) (lf 1433647))) (node (node (lf 11342520453) (lf 136901614182553) (lf 15906414757) (lf 10469269532)) (node (lf 118207768879251) (lf 680003) (lf 1007667) (lf 15772319828)) (node (lf 11611185285) (lf 7449747535) (lf 141304224751809) (lf 11611185285)) (node (lf 26941189333009) (lf 16846151899) (lf 3375457) (lf 26941189333009)))) (node (node (node (lf 1204359) (lf 1466515) (lf 123709890928797) (lf 3252619)) (node (lf 936845489248239752) (lf 106115557187741) (lf 1908967) (lf 1597475)) (node (lf 1286173) (lf 12027736546106338197510) (lf 8389615675) (lf 1286173)) (node (lf 10920940892388331929608) (lf 15101206733) (lf 3522835) (lf 10920940892388331929608))) (node (node (lf 13221666949) (lf 846777897163456660) (lf 8523620447) (lf 83572547584016)) (node (lf 46732801122309) (lf 1564735) (lf 8389501005) (lf 98967321215016)) (node (lf 794689) (lf 127556637982856) (lf 141304224768221) (lf 794689)) (node (lf 1053944579064430754) (lf 8043744303020015894674) (lf 3506485) (lf 1053944579064430754))) (node (node (lf 22541666164741) (lf 12953526425) (lf 1585320401457348688) (lf 105563317338136)) (node (lf 117110136283269) (lf 1441187619047702576) (lf 140203773452463) (lf 16644571200)) (node (lf 1466531) (lf 7315628109) (lf 1153061709118554334) (lf 1466531)) (node (lf 4228243495) (lf 1540278906820018198) (lf 3473749) (lf 4228243495))) (node (node (lf 11342651529) (lf 16845873339) (lf 129757540286628) (lf 10469531676)) (node (lf 14429642899) (lf 1728707) (lf 1666398938913718322) (lf 15772336214)) (node (lf 56628003282983) (lf 14027448519) (lf 1157564759124410560) (lf 56628003282983)) (node (lf 4362477609) (lf 68725718605909) (lf 3514795) (lf 4362477609)))) (node (node (node (lf 1597587) (lf 1387141674136125476) (lf 139103053717709) (lf 3391869)) (node (lf 14161191059) (lf 139100906021021) (lf 2040041) (lf 14362001443)) (node (lf 990895282651873420) (lf 15503909063) (lf 16980599003) (lf 990895282651873420)) (node (lf 8560118009301034123428) (lf 1008921229322190992) (lf 3522841) (lf 8560118009301034123428))) (node (node (lf 9597689991) (lf 12819259543) (lf 69825364418639) (lf 105562780467216)) (node (lf 99516339626131) (lf 8523341883) (lf 16980484269) (lf 105565196386356)) (node (lf 6510092317) (lf 1695949) (lf 1153060609606910140) (lf 6510092317)) (node (lf 11879686285) (lf 1531270608053633044) (lf 3547567) (lf 11879686285))) (node (node (lf 9731907719) (lf 16711622809) (lf 123709958095056) (lf 117657945423896)) (node (lf 7822230220957885309060) (lf 141300197728433) (lf 7449976913) (lf 14362894422)) (node (lf 29139809902597) (lf 15906480325) (lf 1148555359906676926) (lf 29139809902597)) (node (lf 11879702671) (lf 122060220809366) (lf 3408215) (lf 11879702671))) (node (node (lf 95118293082253) (lf 9224227824150620029082) (lf 13208364209916567371814) (lf 123155772080156)) (node (lf 1261021641035644936) (lf 14295867589) (lf 1859795) (lf 126458870415456)) (node (lf 11342766215) (lf 14966972615) (lf 3227907) (lf 11342766215)) (node (lf 106114751783057) (lf 68725987057693) (lf 3424615) (lf 106114751783057)))) (node (node (node (lf 9463472261) (lf 1387141674136010772) (lf 9298167940976811344076) (lf 3539325)) (node (lf 7748434236364146507923) (lf 106115557073053) (lf 893035) (lf 15435874339)) (node (lf 237585) (lf 127008023044231) (lf 16846119099) (lf 237585)) (node (lf 8560118009301034107016) (lf 5704933395) (lf 3522857) (lf 8560118009301034107016))) (node (node (lf 10134610055) (lf 101167016493206) (lf 140202833862875) (lf 123154966773776)) (node (lf 99516339658901) (lf 12953575599) (lf 1957999) (lf 12885450816)) (node (lf 6510092305) (lf 1794255) (lf 2089087) (lf 6510092305)) (node (lf 15906218149) (lf 120960574963908) (lf 3162443) (lf 15906218149))) (node (node (lf 84122371432581) (lf 136901614280857) (lf 140752589652176) (lf 15771828248)) (node (lf 5838675991) (lf 1153027620231119024) (lf 1657385142991847472) (lf 2031811)) (node (lf 99517145063557) (lf 15906480269) (lf 141304358969569) (lf 99517145063557)) (node (lf 16040452263) (lf 6241869851) (lf 3539287) (lf 16040452263))) (node (node (lf 918828891648401540) (lf 35738221977645) (lf 127008828350631) (lf 138548935098396)) (node (lf 828746454143238280) (lf 1613957) (lf 17181909224) (lf 16644882534)) (node (lf 15503515783) (lf 16040714383) (lf 3350935) (lf 15503515783)) (node (lf 864788446912544936) (lf 105181121531399715726917660) (lf 3309933) (lf 864788446912544936))))) (node (node (node (node (lf 1204357) (lf 1482931) (lf 121510733455517) (lf 3539313)) (node (lf 936828446616682632) (lf 68723570810925) (lf 1908841) (lf 12080930868)) (node (lf 120407060603027) (lf 56630687948871) (lf 2056315) (lf 16913465468)) (node (lf 10920688686960707141640) (lf 15101206735) (lf 3383707) (lf 10920688686960707141640))) (node (node (lf 11074117765) (lf 846777897163571348) (lf 53332690001999) (lf 3473791)) (node (lf 46730922074117) (lf 139100905971869) (lf 1925347) (lf 16912769148)) (node (lf 794649) (lf 15637979273) (lf 1711436586065690684) (lf 794649)) (node (lf 1925293) (lf 14698602707) (lf 3391797) (lf 1925293))) (node (node (lf 13356032135) (lf 12416622745) (lf 1144037465621479630) (lf 10939990040)) (node (lf 99516339626117) (lf 1144019871287689390) (lf 8523735087) (lf 126456722931776)) (node (lf 811043) (lf 7315529805) (lf 14093884496544365527102) (lf 811043)) (node (lf 3288719399) (lf 1761367) (lf 3375445) (lf 3288719399))) (node (node (lf 92919001391241) (lf 9150449853405299277976) (lf 129757943185604) (lf 10940022812)) (node (lf 10268893319) (lf 811075) (lf 811091) (lf 16644735060)) (node (lf 12148056197) (lf 6375989319) (lf 141304224555201) (lf 12148056197)) (node (lf 3288719401) (lf 14967070875) (lf 3408225) (lf 3288719401)))) (node (node (node (lf 1335431) (lf 1482805) (lf 139103322218701) (lf 3449251)) (node (lf 82814444134824463330082835) (lf 139101174472891) (lf 15638257833) (lf 1597603)) (node (lf 121506572181645) (lf 14430101703) (lf 8523833435) (lf 121506572181645)) (node (lf 10920940892388331913224) (lf 14027432081) (lf 3375385) (lf 10920940892388331913224))) (node (node (lf 13221798021) (lf 12416606375) (lf 69825364451415) (lf 85771570872336)) (node (lf 86321931657363) (lf 69823350956091) (lf 8389500973) (lf 105564391079976)) (node (lf 4362313753) (lf 127557309087880) (lf 141304224653533) (lf 4362313753)) (node (lf 1417261) (lf 1744981) (lf 3522869) (lf 1417261))) (node (node (lf 22541666230281) (lf 16711688377) (lf 141302345490653) (lf 10201096216)) (node (lf 6641530511650192507012) (lf 106115691421873) (lf 1144045712696983758) (lf 138551351017536)) (node (lf 1859747) (lf 14832771277) (lf 1153061709118554302) (lf 1859747)) (node (lf 7449600047) (lf 1540282755446259734) (lf 3490133) (lf 7449600047))) (node (node (lf 6198790635083801870468) (lf 16845889723) (lf 129757942939812) (lf 13087506460)) (node (lf 14429642887) (lf 1859779) (lf 2056419) (lf 16644751446)) (node (lf 56627600613383) (lf 14966989007) (lf 1157564759124213952) (lf 56627600613383)) (node (lf 3288670225) (lf 51133398294557) (lf 3228003) (lf 3288670225)))) (node (node (node (lf 873787397950718084) (lf 1387141674136125460) (lf 121510330736797) (lf 3416479)) (node (lf 10403111059) (lf 106115557138605) (lf 16712016041) (lf 14362632278)) (node (lf 990895282651824268) (lf 14430036103) (lf 16980598971) (lf 990895282651824268)) (node (lf 8560081976655523119240) (lf 1728595) (lf 3375401) (lf 8560081976655523119240))) (node (node (lf 10134560903) (lf 12819161239) (lf 8523604055) (lf 13087408144)) (node (lf 117108525670547) (lf 8523341871) (lf 15906480301) (lf 13087703092)) (node (lf 4362280977) (lf 1679555) (lf 1153060609606779068) (lf 4362280977)) (node (lf 15906250925) (lf 12544200348022960848916) (lf 3178821) (lf 15906250925))) (node (node (lf 92919001325703) (lf 106115288703129) (lf 140752589668572) (lf 123155503644696)) (node (lf 1237015) (lf 869299194305118384) (lf 7315529777) (lf 15033172035)) (node (lf 99517413531813) (lf 13758931085) (lf 141304359002361) (lf 99517413531813)) (node (lf 16040468655) (lf 118211594469526) (lf 3424599) (lf 16040468655))) (node (node (lf 112710479126669) (lf 1548349) (lf 13208364209916567142438) (lf 126454307012636)) (node (lf 828746454143238280) (lf 1679557) (lf 1859763) (lf 16644833376)) (node (lf 15503532199) (lf 16040714439) (lf 3252619) (lf 15503532199)) (node (lf 106114751766697) (lf 68725718556749) (lf 3457383) (lf 106114751766697)))) (node (node (node (lf 10000343173) (lf 103916265447589) (lf 9298167940976811278492) (lf 3359103)) (node (lf 1220629) (lf 139101174472877) (lf 909419) (lf 1925283)) (node (lf 532509) (lf 8486466157489704943750) (lf 9372081034554964132026) (lf 532509)) (node (lf 10994736881380318609442) (lf 6107619411) (lf 3162411) (lf 10994736881380318609442))) (node (node (lf 11208351879) (lf 104465954029718) (lf 123710025162959) (lf 16644177936)) (node (lf 117108525703317) (lf 17114341567) (lf 8523735143) (lf 13087801408)) (node (lf 1335331) (lf 1794243) (lf 1720444884832075870) (lf 1335331)) (node (lf 15906349229) (lf 120960574963860) (lf 3244363) (lf 15906349229))) (node (node (lf 9731907717) (lf 106115288604825) (lf 1859683) (lf 16644243480)) (node (lf 47830433718279) (lf 1153027620096901296) (lf 1657384043480219696) (lf 16913031292)) (node (lf 12148088997) (lf 8707854109071898083468) (lf 141304358969537) (lf 12148088997)) (node (lf 16040583343) (lf 6376087635) (lf 3277149) (lf 16040583343))) (node (node (lf 918828892453707908) (lf 35738221977629) (lf 131407143297191) (lf 139648446742556)) (node (lf 101165338640520) (lf 14295867589) (lf 140754200363192) (lf 2031723)) (node (lf 8486285992611741450374) (lf 1712209) (lf 3416479) (lf 8486285992611741450374)) (node (lf 797232803100295312) (lf 123709890978005) (lf 3285391) (lf 797232803100295312))))) (node (node (node (node (lf 1335429) (lf 12148170899) (lf 123709890928845) (lf 3359091)) (node (lf 936845489248256140) (lf 68723570810909) (lf 7047274537) (lf 12885426211)) (node (lf 120409073885339) (lf 56630151012359) (lf 8523849851) (lf 17047683198)) (node (lf 10920940892388331929636) (lf 14027448465) (lf 3178761) (lf 10920940892388331929636))) (node (node (lf 13221601413) (lf 828761849185206420) (lf 69825498701911) (lf 3506559)) (node (lf 46732801155093) (lf 139100905906333) (lf 2056427) (lf 17046683683)) (node (lf 532497) (lf 127557309087940) (lf 1711436586065559612) (lf 532497)) (node (lf 1532079) (lf 14430134419) (lf 3424565) (lf 1532079))) (node (node (lf 1122313) (lf 16711622837) (lf 1144036915530088654) (lf 92369177608216)) (node (lf 117108525670533) (lf 1581121) (lf 69826438291535) (lf 12885778496)) (node (lf 1351843) (lf 6241755205) (lf 141304358985967) (lf 1351843)) (node (lf 4228259887) (lf 1540282755446358086) (lf 3391829) (lf 4228259887))) (node (node (lf 10268844169) (lf 12819341499) (lf 129757943185572) (lf 98966515908636)) (node (lf 118207768879239) (lf 1614019) (lf 811059) (lf 138552693194836)) (node (lf 6641602578041397330052) (lf 7449731143) (lf 141303956119745) (lf 6641602578041397330052)) (node (lf 26941055115281) (lf 14698569883) (lf 3473761) (lf 26941055115281)))) (node (node (node (lf 1597575) (lf 33538661834789) (lf 123709890863261) (lf 3187075)) (node (lf 10134659219) (lf 103916399665309) (lf 16712016103) (lf 14227767331)) (node (lf 846763051944411276) (lf 15503843527) (lf 8523833403) (lf 846763051944411276)) (node (lf 92919941079177) (lf 123709085556881) (lf 3408153) (lf 92919941079177))) (node (node (lf 7231862348606289805445) (lf 12819308711) (lf 6376087639) (lf 9663963152)) (node (lf 99516071190675) (lf 69823350956079) (lf 13429788191944845393964) (lf 13087604776)) (node (lf 4362313745) (lf 127557309071496) (lf 139104127525053) (lf 4362313745)) (node (lf 11879686309) (lf 1531274456545771588) (lf 3375425) (lf 11879686309))) (node (node (lf 9739988966106397196292) (lf 12416524441) (lf 141302345490641) (lf 13087473688)) (node (lf 7822122132367603810436) (lf 141300197744829) (lf 1076488969238724782) (lf 139650862661696)) (node (lf 1351717) (lf 15906513101) (lf 1153061709118423230) (lf 1351717)) (node (lf 11879702695) (lf 12617996332616565440534) (lf 3539285) (lf 11879702695))) (node (node (lf 86321394720901) (lf 12550824091) (lf 1892455) (lf 116558702215196)) (node (lf 963853893275631750) (lf 1613893) (lf 2056403) (lf 138552827412566)) (node (lf 11745435815) (lf 16040730831) (lf 3162371) (lf 11745435815)) (node (lf 106114751783081) (lf 68725987057749) (lf 3359079) (lf 106114751783081)))) (node (node (node (lf 1089541) (lf 1387137825643986964) (lf 139103053717661) (lf 3441021)) (node (lf 14161207443) (lf 106115557138589) (lf 1908905) (lf 15033172003)) (node (lf 516119) (lf 15503777927) (lf 17114816731) (lf 516119)) (node (lf 8560118005452542083208) (lf 5839167571) (lf 3408169) (lf 8560118005452542083208))) (node (node (lf 11208302727) (lf 104465954128038) (lf 8523604047) (lf 116557896908816)) (node (lf 117110136283283) (lf 12953575611) (lf 139104127393965) (lf 16644472884)) (node (lf 6509764625) (lf 1794253) (lf 1139548160517701820) (lf 6509764625)) (node (lf 12684992677) (lf 121510330785941) (lf 3227975) (lf 12684992677))) (node (node (lf 10268778631) (lf 136902151184565) (lf 1153045214564942032) (lf 126454038577176)) (node (lf 1677910035) (lf 1153027620231151800) (lf 1657385143260479568) (lf 15033983072)) (node (lf 95119098552453) (lf 15906611405) (lf 141304359002337) (lf 95119098552453)) (node (lf 12819226791) (lf 122060220711062) (lf 3473751) (lf 12819226791))) (node (node (lf 112710479093893) (lf 35738222026805) (lf 13208364209366475784230) (lf 10469859356)) (node (lf 84122707067016) (lf 1745093) (lf 1728691) (lf 138553498501216)) (node (lf 11745419399) (lf 13893165199) (lf 3293443) (lf 11745419399)) (node (lf 106114751766673) (lf 51132995575837) (lf 3506535) (lf 106114751766673)))) (node (node (node (lf 11074084997) (lf 101716973625493) (lf 9298154428528259072156) (lf 3383707)) (node (lf 46732801122323) (lf 139101174472861) (lf 876643) (lf 2031651)) (node (lf 794653) (lf 14027382981) (lf 2072701) (lf 794653)) (node (lf 1433773) (lf 14430150867) (lf 3244331) (lf 1433773))) (node (node (lf 13355835527) (lf 104465551376534) (lf 140202833862871) (lf 138548129792016)) (node (lf 99516071190661) (lf 140200686117039) (lf 7449927759) (lf 116561118134336)) (node (lf 303139) (lf 1053962173398220994) (lf 1720444884832075838) (lf 303139)) (node (lf 15906218125) (lf 117112082825364) (lf 3260747) (lf 15906218125))) (node (node (lf 92919001325701) (lf 136902151184553) (lf 13060772241828601151522) (lf 138548666662936)) (node (lf 5838659591) (lf 565315) (lf 1007715) (lf 17047249022)) (node (lf 11342749829) (lf 1695823) (lf 141304358772929) (lf 11342749829)) (node (lf 16040452239) (lf 16846135515) (lf 3293533) (lf 16040452239))) (node (node (lf 113809185431687) (lf 68723839311925) (lf 1071984270166999238) (lf 11274616867)) (node (lf 101165338624136) (lf 13758931077) (lf 17181909176) (lf 2031851)) (node (lf 1384489) (lf 6510223439) (lf 3449251) (lf 1384489)) (node (lf 1466419) (lf 139103322218715) (lf 3375473) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1502385c2050471 0xe5c1e4470d8a0e 0xae415f81aa8e1f 0x1c462af845a8573) (w 0x89203dc35500f5 0x17421aac29704aa 0x185430947138c3e 0x1c5e27a84808e2b)) (q (w 0x8a238cc4bd0a7d 0x9a4084471b82ba 0x1632088c111022a 0x2d400a42698e26) (w 0x1c761dd83bd0056 0x187238fc5110a61 0x150430887218c3e 0x1c8e28384350a4e))) (q (q (w 0x1c9621e830d07ad 0x1c9e36582630d59 0x1ca62b185610d85 0x1ca437b85670d99) (w 0x14442ac85348e57 0x174430f85c48e5b 0x1cc630a85b08e5f 0x1b32399c2610e4d)) (q (w 0x1b3a39ac55d0aaa 0x1c2639a87090ac6 0x1c9c399825d0d61 0x1cce28885348e4f) (w 0x13aa39ac61f0bc5 0x1152303c5850c0e 0x96c35847378abe 0x155427d473984b2)))) (q (q (q (w 0x1cf630685a68e77 0x1c1438385590d95 0x180c2eb47098e12 0x1264281473f8bea) (w 0x1d0630a85c68a07 0x125c23247438bca 0x1cd639a85d08e8b 0x16922f4c5eb0bd1)) (q (w 0xc4c1ea47478e62 0x192c12f865c8e93 0x17223a5c7270c8e 0x98c35b474d8c1a) (w 0x14ca355c7390d56 0x187c2d747398a22 0x1d460fa81aa8e9f 0x17fa3a9c2f30785))) (q (q (w 0x1d5e2f787558c3e 0x170224cc4990a01 0x67419885a10bc2 0x1d6e0b9823c8eb3) (w 0xef23aec20b0471 0x105419f475f882e 0x6bc0d54761880a 0x1d9630a85a48ec7)) (q (w 0x1b6e35086db0029 0x1d9e2e685eb0b55 0x8f2152c2a50449 0xb040d5476982de) (w 0x1d3e3a7861c8583 0x17ba3b5c5eb0b99 0x14342a0461f8c3e 0x1dbe27b823a8edb))))) (q (q (q (q (w 0x18722d0c5a10339 0x17bc238461d8eaa 0x52c11d45ef8b0a 0x81415247558292) (w 0x1cf639e8616854b 0x149a38ec7610e39 0x1dc610d87618e7a 0xf0a3b9c3df09f1)) (q (w 0x5420a82f3018e 0x1c741d083a3067e 0x1d4e20a87528e3b 0x3da3bac2f7077d) (w 0xd3c232477780ce 0x14ae29584f88ef3 0x165a398c7310c25 0x3fa3bdc5a50c2a))) (q (q (w 0xbdc234477d8172 0x1dfa3c0c14f0eff 0x197a3c1c3c30052 0xfa4209821b0ec2) (w 0x1d861df83bb013a 0xcbc1c6813b0c55 0x7c3bf478585e6 0x1404126864b0f0a)) (q (w 0x1e1e12385008f0b 0xe8c27c85050ec1 0x9f43c08785002a 0xbcc126822d0c96) (w 0x1404022814905d2 0x13a410a42f38c92 0x15fc2e885a7078e 0x149c30886170b0a)))) (q (q (q (w 0xa1c1f9809d084e 0x145c32f83bd0cc2 0xe84282851307be 0x141411684f88a0b) (w 0x1924179833f0742 0x140438e86410f0e 0xba4189830f0ca6 0x11e402281490606)) (q (w 0x1752179c65b08f6 0x1c7631185058c1a 0x14442a54761878e 0x1e16126864a8f03) (w 0x167c3c4c60b0ae5 0x6ec25c478b8002 0x6aa3c6c46508d2 0x16f2151c2910546))) (q (q (w 0x1e2619880010f12 0x89a3c7c3010f19 0x12c42324791840a 0xa4c15381aa8f27) (w 0xa9e2bd85788527 0x13e204dc2070135 0x17a422542078412 0x1c4c30845798c4e)) (q (w 0x148c269853c8af7 0x178c30886230896 0x17442ea85850afe 0x109c28383ef078e) (w 0x15742b186610cbe 0x17ac2ec45e9872e 0x1e5e02e832e8f2b 0xbc62b885b505e1)))))) (q (q (q (q (q (w 0x6aa2dac3310b76 0x4ac32545bb8412 0x194418986530bd2 0x1c32179c30305e6) (w 0x184431185270592 0x17442ea85850afe 0xfbc2838397078e 0xfc405483b08593)) (q (w 0x174623c84fa8b0b 0x141c29342f385e6 0x11a40a782168bab 0x15fc30b85228bd3) (w 0x6aa3ccc3b10b92 0x160c2c9479b8a32 0x199e05186668b27 0xec23a6c74d0c2d))) (q (q (w 0x185c2e6852709c2 0x169c2d5857f0b02 0x15d42b980008b03 0x15fc2e483b08ae7) (w 0x149c10a861709d2 0x93427e45758b02 0x169e1a485228aff 0x5240bc85bb0471)) (q (w 0x173610282228b93 0x6aa2cdc5830b35 0x160c2d6417182e2 0x16b63c5819c8b07) (w 0x1e4230bc1610b99 0x160410a478b848e 0x6723cfc4e30f3b 0x16f4198459f8b3e)))) (q (q (q (w 0xa2614481aa8b7b 0xa3e150828f0355 0x149a3d0c6c90cd2 0x171c30983af09c2) (w 0x180c30045c78afa 0x1e8e0db82248c03 0x199a3d2c0a7042d 0x91c2e64667814e)) (q (w 0x1ea6123870a8f4f 0x15023d5c4b308cd 0x15bc00047ad89c6 0x180c2cc45718ae2) (w 0x4178856e8b33 0x9a613483ca85e3 0x1e6a164c4270591 0x50c3d2456f894e))) (q (q (w 0x934280479b827e 0xbce09282f28f5f 0x15323d8c20904e5 0x138c29e47b38a22) (w 0x1ede12686c08f6b 0x11a2378c4290de1 0x184c29147b98602 0x138c29347bb8afa)) (q (w 0x169430987bd842a 0xc041e1457d8afa 0x184e17b83ba8b4b 0x1efe1d1820b09f1) (w 0x1ef630c85ab0f79 0x2123e0c2530a01 0x1f0417947c380b6 0x2a43ce42f388f2))))) (q (q (q (q (w 0xe7c1e9479d850e 0x9c413784f88f8b 0x12b4142852484df 0x1f1e23c87c084e3) (w 0x1f0a0ecc1d90105 0x1ac07f47c380de 0x96c28047c984c6 0xa2614a828884b7)) (q (w 0x13623e5c165044d 0x12d40b347cd8c3a 0xcbc2328469003e 0x114a3e7c38b05ea) (w 0xea427c83e307be 0xcfc18f82fb002a 0x140411687cf0f1a 0x1141748149061e))) (q (q (w 0x834381847b08f2 0x174417986f90ac2 0xd4c233447b82ea 0x1e1c35c470388d2) (w 0x1b0a23cc47908f6 0x1f1c32a855d0246 0xbcc2e884790ab6 0x11e61fc879c85e7)) (q (w 0x11ee21a82b10a81 0x14022e8c74d0a4d 0x137c2a246b98926 0x17441d8454588e2) (w 0x1e1e28383f90ba3 0xec23cec4bd0a79 0x187426d47c787f2 0x188a3e8c53d0f9f)))) (q (q (q (w 0x118424147d38c1a 0x6c40fe47d58912 0x1f5e16d82d703aa 0xf423ecc56709fd) (w 0xf523edc3a50872 0x1b6a3eec0eb074e 0x10fc2a747df81d6 0x10d438347e1857a)) (q (w 0x1c3c39783b08fc7 0x11d42f585f68e5f 0xa6c0d545d98bb2 0x11411d45f78516) (w 0xa436d47e58086 0x81411285cd011e 0x1fa61ba84d08fcf 0x1d5e26c875708e1))) (q (q (w 0x14023f5c4610901 0x75c0be448f891e 0x1fbe01b80fc8fdb 0x8ec11c87e50fd9) (w 0x89a3f6c0e907aa 0x1fc605f80ff003e 0xb6c16e82bb0bed 0x12f42ec83c68fe7)) (q (w 0x1fd61fc85268bb3 0x1fde206838b08b5 0x1f423e9c7d30be5 0x180c2fa47d18a0e) (w 0x180e07487548beb 0x100422a47ed8fda 0x3940be47f98872 0x8dc11c8149039e))))))) (q (q (q (q (q (q (w 0x1ff6030877c8ff7 0x1ffe07e801d01f1 0x8da400c1cf05b5 0xadc0d5480382f2) (w 0x201e15e8236900b 0xcb23f0c55f0fc1 0x12a4235406d80da 0x1d8e0e887629013)) (q (w 0x11a2405c0390905 0x75416d480d8042 0xa9e1538000901f 0x200615d8801046d) (w 0x1c8a162c2670589 0xb0c16047238562 0x20460ed82368583 0x81438581d70475))) (q (q (w 0xb1638582c503af 0x89a409c3170659 0xaac11e47a38f46 0x7b4319481582d2) (w 0xa041fc8722902f 0x73e0e7823c8503 0xf2240cc2c10e15 0x141c21a847b0e3a)) (q (w 0x814162822488f7 0x1c760f6862a858b 0x20a40dc2bd0e15 0x1e1a40ec037007a) (w 0x8da051c0a3072e 0x18342f9481f8082 0x183621084548be7 0x208614e828d0355)))) (q (q (q (w 0x208e0cf81a70551 0x1ece41081d50f65 0x73e15d81cf05b5 0x1832397c3970e5d) (w 0x12ac2da460d87d2 0x209e276846a904b 0x10d438648298a62 0x9e013807a9057)) (q (w 0x133203dc4a70a39 0xba418e44a78946 0x133625184ce863b 0x5f21d5c2eb0755) (w 0x128c268417d8292 0x12e625084b8899f 0x206a0b3c14702cd 0x51c3b144d18482))) (q (q (w 0x128e25187e88a3b 0x12ba1aac0bb06a9 0xb8418544af8936 0x117e24f845e8617) (w 0x1f6224fc6890f41 0x94424c425784ae 0xb4e16987b28ec7 0x23d0c49b1049)) (q (w 0x162404640018aee 0x2362c5808c8aef 0xcc20cec59d0339 0x170419845898b7e) (w 0xcc62e183308b17 0x13aa22fc5ed08bd 0x18542bb44eb8c12 0x13ae30a84ea8aef))))) (q (q (q (q (w 0x2322c8c5eb0b21 0x183c0ce408d8b66 0x167630585b6833b 0x162222fc60b08bd) (w 0x17842ef45898bfa 0x62f080008b67 0x522c5c5e10b15 0xbac00a43398672)) (q (w 0xb9e173801485d7 0x522dbc68b0029 0xbb400a42e985d2 0xcd619a801485db) (w 0x5219ec33d0029 0x1b4400a45bf8d5e 0x170e35e80148b83 0x522efc6dd0029))) (q (q (w 0x1b4c00a45e18dbe 0x17b632780148bd7 0x522fec6d70029 0x18d400a46098d6a) (w 0x5633680148c17 0xcfa009c013067d 0x2419f460f8d1a 0x3e007833e8013)) (q (w 0x16da19fc69d0c1d 0x534176413d827a 0x117e0a2845e85db 0x17022dbc6810b7d) (w 0x1a242e145bf8d22 0x170e35285de8b83 0x17aa2efc6a90bc1 0x19142f645e18d2a)))) (q (q (q (w 0x17b634c85fc8bd7 0x182a2fec6850c11 0x199400a46098c62 0x17262e4823c802b) (w 0x1e82166c2cd05a5 0xbe417542d385be 0x10241de83c30746 0x9f413f867a8c17)) (q (w 0x80c10085ac8c1f 0x86c10a81530c2b 0x3c00986da8c63 0xb9a31ac6ff0012) (w 0x1b6a327c0e501c2 0x120a336c0e501c2 0xb0411c468182ea 0xb3415f82da8d17))) (q (q (w 0x7dc40242bf9042 0xb3616e82d703e6 0xb5a346c2bb05b5 0xe643c442bf857e) (w 0x1e7c2ba43998736 0x5ac0b685ac8737 0x16b6288854e8aeb 0x1a460fb81f30355)) (q (w 0xcc2211c4230ed9 0xf5234ec37f0702 0x4fc0c346a589de 0x1a4431e46a98282) (w 0x12ba357c6a10dfe 0x17322fdc58b0bf6 0xc4419446b58482 0x3c00985c08d7b)))))) (q (q (q (q (q (w 0x17404546d18012 0x15642d646d380de 0x1b7603980828daf 0x150236fc2410471) (w 0x142c29342b38566 0x1e2607687de8edb 0x71e0e381c90a7d 0x72610282410449)) (q (w 0xa642e6479f8532 0xc4c23f47a18482 0x1b7e10286de8f67 0x1d223efc02d05cd) (w 0x51c3ef47e9873e 0x1b2636486d08fbf 0x1782368c01305d1 0x1bac0098009001e))) (q (q (w 0x20163c483d28dd7 0x206e18a80ed07a9 0x18d2412c7210a81 0xe7c1de482d8a26) (w 0x1c8425d8542905f 0x52c0a382229063 0x1b42111c665052e 0xba2332c30d062a)) (q (w 0x8419340b7816e 0x7742664021865a 0xf7e1ef807a8da3 0xc5618a80ed07ad) (w 0x892419c5070a79 0xcb2064c0c9051e 0xdbc267432d8606 0xd8c1b08470906b)))) (q (q (q (w 0x20de0b7823686c7 0x14ec23f82f30901 0x20e613f852485e7 0x13fa41dc38508b1) (w 0x43403e483d8ac2 0x2240d9802306b2 0x10241e14023810a 0x43615e82be80fb)) (q (w 0x202a0d9c0e901f1 0x157427f42bf806e 0x20fe18284749017 0x432420c0e907a5) (w 0x11f40be410d8ab2 0x3fa23ec04503b6 0x158c27f455980b6 0x3a43b783d49087))) (q (q (w 0x211602b82ea8edf 0x10ac423c4bd0a85 0xd407f48498562 0x143c3ac484b81f2) (w 0x150c2a08367098a 0x21363898721078e 0x213e05c805b01e9 0x2146244846108c9)) (q (w 0xf0a408c1dd1021 0x5ec3ea485385ee 0x81440f87a890ab 0x215e020817c903f) (w 0x1cfe1e6873f08e1 0x135a42cc49309f9 0x135e25e879d0c3a 0x1f2a30ec39f0775))))) (q (q (q (q (w 0x102429c485b818a 0x185e150861690bb 0x217e21e838508a5 0xf661ec83dd0761) (w 0xef21eec46109f1 0x1df2430c3bb0056 0x124c27d477d80be 0x169606385a490c7)) (q (w 0x2196264830f08fd 0x442433c37d08a5 0x11042a8407780ee 0x21a60dd81668223) (w 0x702435c29f0a69 0xcaa436c079096a 0x98c24c486f8626 0x45400d80f690e3))) (q (q (w 0x98427f401b8172 0x21d613080f890e7 0x13ea3e9c7d308e1 0x10c1e948778912) (w 0x153a43cc39f07a2 0x1d7a2a5c54b0da2 0xe2c22946d1817a 0x21f6061885290f7)) (q (w 0x1dd243fc1bf0971 0x118423448818746 0x221627785309107 0x136a443c1af0f55) (w 0x9fc109488983d6 0x1d261d387489117 0xf4a446c2f70c39 0x21a4232488f874a)))) (q (q (q (w 0x65a434c4f308d2 0x2c4440419782ea 0x224602b80fc9103 0x7ac165489381ca) (w 0x225e15e823c912b 0x89a44cc4090775 0xe43b7489b8186 0xbec327476f806e)) (q (w 0x227e24987c0913b 0x1ac07e48a18db2 0x22960dc81669147 0x1e46121815d0f21) (w 0x3c00480130b7d 0x7bc3a846e38dc6 0x229e01681668ea3 0xa9a454c4610d01))) (q (q (w 0x171a455c09f0156 0x4c2f545c787de 0x196e32d8009001e 0x22b61c2838b001d) (w 0x3d230ac6150429 0x123445448af80ce 0x77c1bd84cc9153 0x2006278880083bf)) (q (w 0x222e09f81431115 0x4f402d81290c5d 0x3e407f803501c2 0x18be2b382610d2e) (w 0x22c604e825301f1 0x1ae2459c3e90e5d 0x227c32148b5848e 0x22e607483d4916f)))))))) (q (q (q (q (q (q (q (w 0x1a6c45dc4bd08e5 0x22fe0f586a8917b 0xf02460c8b50d3d 0x5e43f548c385ee) (w 0x23163b780fc8fd7 0x1dd2463c1610f55 0x22fc33f48c9873e 0x233623087b29197)) (q (w 0x22ea467c4210f39 0x14f245dc1450282 0x198a468c507084e 0x27405e8219050e) (w 0x2304341813f0286 0x2304445868291a7 0x235e35c869e91ab 0x235c46cc24d0d3d))) (q (q (w 0x235e3b288d50d0e 0x235246dc55d09f5 0x156c34b48dd8eca 0x121409c88df89f6) (w 0xe5430948bf917e 0x141c2ea860707d2 0x5140a188bf0d4e 0x186c2d1827f0b2e)) (q (w 0x235c34f888b0b06 0x19fc34788c10d06 0x2364343869f04a2 0x190c129869e9117) (w 0xd3c197488b9116 0x22ee45d869a917f 0x124c34f888b0a01 0x227c34f488b8d3e)))) (q (q (q (w 0x2366128850091af 0x230434185a30f35 0x238e2ad84fa91c3 0x1dac1d883ef11bd) (w 0x1a9c249879b0b56 0x50c47086070a0e 0x1a0c0538397028a 0x222c46b86431182)) (q (w 0x1ac07a41438d3e 0x140e12885029117 0x2304341879b116d 0x22de129883c8f37) (w 0x50c351856109f5 0x15fe2b1857e91af 0x1a1a0a1c1430d46 0x235c34b81430272))) (q (q (w 0x50c3e086428287 0xdb422d41438926 0x50e0a1869e91af 0x1a5a27ec25109f9) (w 0x1a8c43185610272 0x1ae4126868711aa 0x1a9c18988ba8d2f 0x124c17b88db0656)) (q (w 0x6240f580470d0e 0x1a4c09f81410d52 0x16642d1861f0286 0x1f5234bc6970b52) (w 0x1a6c3f483130462 0x1a5c24284870a02 0x19fa34bc1430d26 0x125434b87e991b2))))) (q (q (q (q (w 0x210a34bc6970cfe 0x3a4458484384c2 0x1a5c32181430d26 0x1aa42cc85a90436) (w 0x210c34381eb04fa 0x1b4433184950cfe 0xe7c4608683027e 0x1a5c32181430d26)) (q (w 0x12544654663890a 0x1a8c24288dd0b2e 0x122445e45978cc6 0x5140a085a30c3e) (w 0x234c3174145890a 0x21cc40586a7028a 0x1a8c2cb868704c2 0x1f0434b86430cc6))) (q (q (w 0x4f20a2c6970c86 0x21543ee832b05f6 0x121c023869b0626 0x7ac3548185090a) (w 0x50c349813f0282 0x1fa409ec5a90b32 0x4f609e867f092a 0x124c09e87af0d0d)) (q (w 0x5143cd868e827b 0x38c3a4413d827a 0x50612580f8827f 0x1a7a0a1c4490ad1) (w 0x2284326413d827a 0x986172845e828b 0x207a172c35b10fd 0x126c2fd435b848e)))) (q (q (q (w 0x34400280d288bf 0x1ac4034863c81a3 0x1ac402c86da81a7 0xbc609e82f080b3) (w 0x13fa2cbc7670435 0xe4422d4599848e 0x149c3a687c68bf7 0x13e2317c4e309d2)) (q (w 0x32c05b46438a22 0xfac1d740b7877a 0x4f415382f10662 0xfd42d383ae8197) (w 0x15622d3c7150e82 0xb94017464d817e 0x10ae21586f08cc7 0x1c3a33fc8d708a9))) (q (q (w 0x1a0e1f7844b0e6a 0x1a1e1248175100d 0xf5a347c2050e35 0x150a349c0350072) (w 0xc4c3ed46978f9e 0x1434216853c8d37 0x36c21783c88d3f 0x16e62dc830a885f)) (q (w 0x15d2318c13d0c61 0x4f42b84575827a 0xe6609e83988ae3 0x15ca153c13d054d) (w 0x4f40004573827a 0x168609e85a08003 0x6722cfc13d0b3d 0x4f43ac419d827a)))))) (q (q (q (q (q (w 0x1a9e09e884c8d47 0x22aa30ac13d0c29 0x2b436d413d827a 0x1540b981988d53) (w 0x2b405c86da8da3 0x1c6e24588cc8de3 0x195a06fc0df0791 0x12342404735913e)) (q (w 0x161a3a4c46102ea 0x10cc2a145718ae2 0x1d3621385428b0f 0xf4a3acc2a70661) (w 0x19ba3b3c3a701d6 0x5c23cdc0a70142 0x9140eb41718292 0x1a4403880828f9f))) (q (q (w 0x58c236408380b6 0x173612185cc8fbb 0x8f4345816f0b75 0x2fc12287ca8b77) (w 0x154e16085528f97 0xbe41e1801d0651 0x10d406d83c88fd3 0x16f42ce830a903f)) (q (w 0x3f404780fe8617 0x210e28387188b3b 0x13fa426c59301e5 0x215c11c44ff849a) (w 0x1ed410a4857846e 0x16e615385b88f6b 0x21ce23388a708c9 0x69625284a1034a)))) (q (q (q (w 0x1fba250c0b901e9 0x92c0d944a58082 0x38c05880fa8367 0x21fe07480fc8fdf) (w 0x15d23a3c7470595 0x632450c2010406 0x15c402748a782a6 0x7ee0bf81fa809f)) (q (w 0x1a8a2b8c575030d 0x9440d244c18982 0x3e20d2c501048e 0x1d843ce48ab817a) (w 0x69624981a48ec3 0x210c3a7c74f0595 0x22ee1c884529163 0x1a8c28582790a49))) (q (q (w 0x22f6283879c8a17 0x1682460c09d0f21 0x169a156c2af055a 0xc8423645a7872e) (w 0x137c23943238646 0x234e25e879d1197 0x3ea46ac05f0941 0x69437f40fb8182)) (q (w 0x1bfe0558572834b 0x235e02480dd01e5 0x20ca2c3c2ad0b0d 0xd9e21983c706ce) (w 0x16262c485dd07f5 0x1e7c3d08029019d 0x236e026818c8bbb 0x16d246ec2df05e1))))) (q (q (q (q (w 0xf2c07983650032 0xecc1a3870f07b2 0xa9200cc3970762 0x8ea1b2c0bb048a) (w 0x92c44b43cb848a 0x92c15e823887b3 0x234c40a8846912f 0x237e0bd8482902b)) (q (w 0xadc15d81490355 0x23860d282390476 0x167a472c2050795 0x9ec10d41e383c6) (w 0x143c15948e782a2 0xecc1a382f08567 0xfac2de42f18762 0x79c0f1450f87ea))) (q (q (w 0x9ec13b857083c7 0x714027818883cf 0x5142b9859f03c6 0x13e0a28575030e) (w 0x22920c4c34909b9 0xcc20e2c46b004a 0x1b5a0c4c69d0312 0x54c2da41e3857a)) (q (w 0x8042ba84728693 0x8da239c4e70406 0x86a2b8c14b0292 0x153a141c1510506) (w 0x3942e14573857a 0x1a7625981668b3f 0x6aa15cc1a50571 0x6943c741ab834a)))) (q (q (q (w 0x17260d285c88daf 0xa3a149c1a50525 0x6943c6428f834a 0xa260d282888f1b) (w 0x1fca2fbc1a50bed 0x69428e478f834a 0xb060d282c08a3b 0xa8a3f9c1a51041)) (q (w 0x69440c42a3834a 0x1a2e0d2868a9033 0xb32004c1a50011 0x69434842cd834a) (w 0x3e0d2800e8d23 0x322009c1a50025 0x69408640c9834a 0x19960d28664821b))) (q (q (w 0x22b23a8c1a50ea1 0x6942a94821834a 0x20e0d280828aa7 0x16ea0b8c1a502e1) (w 0x40404641a5834a 0xb740fa82b8811b 0x51c113410185ae 0x1d4416d414b8296)) (q (w 0xadc3a842278572 0x1a3215cc2dd05ae 0xae414687f30ea2 0x16ee2468882851b) (w 0x19220ffc1ff09d5 0x13ae33386410152 0x1732149c2930e65 0xb0441b415d82ba))))))) (q (q (q (q (q (q (w 0x814150849f0ccf 0x199c147449f8d12 0x18aa333c68f0542 0x5cc1e5468d824e) (w 0xa2c14d82268797 0xa4a080c55f0202 0x92408042278aae 0x153c16182268517)) (q (w 0x1d6a113c5570a22 0xa5c0ae429381ca 0x1cce06a872e8587 0x6923a8c4970655) (w 0x3142f541a58582 0xf2a2f5c6410166 0x80c046475b840a 0x20de01a8190811b))) (q (q (w 0x157c15e81f505b5 0x1ac12780fc9107 0x23a615b81aa915b 0x23a2475c2730355) (w 0xb7c2da48e98576 0x1316262853e85bf 0x16d615181d10321 0xc143ce850d0b11)) (q (w 0x22a425187488a1b 0x1e3c0f785f691db 0x1e2c35041ef8572 0x1202342c1470d0a) (w 0x1c1a477c4830946 0x11b2333c2050cce 0x6c416046638cc6 0x1ada478c2370322)))) (q (q (q (w 0x230646088f38932 0x150247ac1dd0945 0x1c3c15587950c4e 0x5bc28380d5046e) (w 0xa5c14786cd058a 0x814112853b054a 0x1e8c47082c48a83 0x127c36748f7840a)) (q (w 0x140a24fc10b052e 0xd1c2c448f98aba 0x17d431388148b13 0x197247dc5d70f2a) (w 0x1e4405d88fd8246 0x57411085b491ff 0xa4c0b982810e0a 0x2fc05786db00aa))) (q (q (w 0x4b432e40558d42 0x19e43c880550503 0x185c160405591fe 0x31436d8173046e) (w 0x1a8410286670166 0x1b6a02ac0550e0e 0x2fc057866d0796 0x19e414082050f22)) (q (w 0x20dc077405580aa 0xa3c0b7823703a2 0x126402a40ef840a 0x2cc11080ee80ab) (w 0x33a077c3c502ba 0x33e047800301ca 0x1b2a110c15511d1 0x10d42a042c38586))))) (q (q (q (q (w 0x8143428225093e 0x3be05d80ee8797 0x1702111c2230d11 0xa3c0b987a70442) (w 0x3bc3d481d70476 0xf2c05980c50446 0x154102810b0586 0x141c4038706818b)) (q (w 0x9d4144852702de 0x1a3c077c6a1040a 0xfe43e3876b0c32 0x572110c79f0e0a) (w 0x1f1c3b5861901de 0x2fc2ee870507f2 0xeb404780cf0db6 0xe5c36586790442))) (q (q (w 0xa24474876881df 0x554470415d852a 0x1b2c077815d0b9a 0x31424c82050d42) (w 0x15647988c100aa 0x234a062c39708f5 0x175c3ca85f50c4e 0x1c5c47a868081df)) (q (w 0x8ec27a823d0922 0x94412186b682bb 0x18d202ac0550443 0xe3c31a42238802) (w 0x47c33c42438712 0x119c1a984b88587 0xa3c11543cb88d2 0x21342ed447b8176)))) (q (q (q (w 0x100420780128933 0x17d43138544893f 0x131c1e385d70f2a 0x88a263c3050866) (w 0x110431a4223881e 0x27439745418876 0x16d6188800e8a8b 0x1ac3be866d01f9)) (q (w 0xcbc1b5831c8b9b 0x5d40ae45dd8656 0x10cc182873e82bb 0x199e08e86788c2f) (w 0x18d22e6c8fd0b9a 0x93c47e46818716 0x1dac00c45cd8b9a 0x168c2d587130b22))) (q (q (w 0x16463b185cc8033 0x57c17d81970bb9 0x125c127866d01ca 0x15ec38745cd80d6) (w 0xba22bdc4270baa 0x12ec3a446898fca 0x1e7441986fb0977 0x10d438787950c4e)) (q (w 0x1c1c451850701aa 0x1c9c37a86cb0abe 0x1a3e2c8889f02fe 0x1a8a0cbc48d032d) (w 0x14f415982b50986 0x1c5431382711056 0x174c3ca83f507d6 0x29c21a870f0e5e)))))) (q (q (q (q (q (w 0xddc19442b38a0e 0x1c5e1598706856b 0x1cfe1fa83eb0d45 0x1c1c159c0db0565) (w 0x1b64365865d0abe 0x1da62c8876300aa 0x19542ae82b30df1 0x1da437a86d50d86)) (q (w 0xace2c880550d1e 0x1644159872b0e09 0x18f40fc86d28567 0x1a0c33c812906fa) (w 0x3543368429023e 0x1b56092865c8d1f 0x164436587050d1e 0x82c36d468f8566))) (q (q (w 0xaf444b829311aa 0x19740a1811f0cf2 0x1b2c159817f0e96 0xacc092868f0b22) (w 0x1a3e44f864a8287 0xacc09285910286 0x234426985228b23 0x189c3e486610a0e)) (q (w 0x2742e987950e2a 0x10ac397870f0d06 0x10ae1f783c501aa 0x574283879d0cad) (w 0x1e5431387c90cc2 0x10a4397870f013a 0x1a0e1f7855d04be 0x1e622dcc4c30b71)))) (q (q (q (w 0xe5c28388d109a6 0x21c40a144d387de 0x27c05580ca8ed3 0xc43a085a70762) (w 0x1e743b083050c42 0x19840ae85070cae 0x10ac34184290ed2 0x157412f8055072e)) (q (w 0xfbc0a281430b22 0x134c225415d8566 0x17143a087210bca 0x97e1f783970762) (w 0x50c0ae88710cbd 0x576213825e8287 0x50e15981250285 0x197412fc3c50b99))) (q (q (w 0xace32e824f1146 0x19e2215c6cb0246 0x110426644d383de 0x8242b9854d0d0e) (w 0xaf444182a90ade 0x9d405487870e0e 0x7bc15c86791046 0x7be38286a1041a)) (q (w 0xaa61d887430895 0x1d2c1cb81ef0de9 0x134a0f7c2c702fe 0x5fc3a586a1023e) (w 0x50c02a81ef058e 0x46433c41ef8856 0x36c36c87168233 0x134e21d86348573))))) (q (q (q (q (w 0xae408c86a10515 0x1540f7842b0e0a 0xae609286f48517 0x8ea0f7c1ef0516) (w 0x50c281428b81c2 0xc143ac414383de 0x97c45141ef8612 0xa4c16886d084bf)) (q (w 0x222c46a86a88527 0x164609586f48857 0x1c242b284270de9 0xec22d3c51f0d96) (w 0x161a2e6c3b30b12 0x16241fd84c30b66 0x130c13d87b48b0f 0xecc1a385890b0e))) (q (q (w 0x1e5409687410c4e 0x1c3c39780190ba6 0x1b2a00cc0a7072e 0x1bd42b285878246) (w 0xacc09282b30286 0xffc20686348567 0x16263fb86f4881b 0x110421d84b70c69)) (q (w 0x69420882270e3e 0x1ce2113c6a1049e 0x8cc11a84b311e2 0x10d438385ad0582) (w 0x93c336805f02be 0x1972119c4210d42 0x19741598233115a 0x27407f42338286)))) (q (q (q (w 0x211a25bc65d049e 0x15042d646838562 0x12cc34187070582 0xfa417788290962) (w 0x1a841cb872f0766 0x1e5431385d30e82 0x65c37d84b70e1e 0x1bd4336805f02be)) (q (w 0x150a25bc65d049e 0x189c34186fb0976 0x12ee158870f0f2a 0x19e429880a91165) (w 0x14440d282270966 0x1a8425b84bb0e0e 0x69632e824f0dea 0x93c0d280d51145))) (q (q (w 0x9d408a41a58cba 0x15411981a4844f 0xa320d2c1430566 0x5fc0d286cb0e96) (w 0x4ac15986a10286 0x112c1c086a6834b 0x1a8414642338846 0x5fc0d286cb0e96)) (q (w 0x69609182b30286 0x1a8412482b30519 0x6960a181a50d96 0x1a84146c2490519) (w 0x108e09186548567 0x158428f872b10e2 0x4ac25bc1a50286 0x12ec438864a8977))))))))) (q (q (q (q (q (q (q (q (w 0x4940a181a50ac6 0xec20a1c503096e 0x1c4c3b583c90c1a 0x12de1cb85a30b56) (w 0x1c841e480d51029 0x192a25dc7130c3e 0x1ae4431856304a6 0x16ae2b184fe8a07)) (q (w 0x18c224cc4990e1d 0x49428145ad8506 0x140c39488628a07 0x6de0db81668a07) (w 0x1194012852d0229 0x92c32e460d88d2 0x1cca343c5030d07 0x19e42e480a907e2))) (q (q (w 0xb7444388e88b93 0x203c3f546a785ae 0x1a9c14e87f311d2 0x1bec350848b08c2) (w 0x1282353c6870a06 0x82c36d84a180c2 0x1aa611e823902f6 0x1722368c1290c79)) (q (w 0x1bd4167829d053e 0x2e4306429d8aca 0x179411945c985f6 0xebc2e287410e42) (w 0x2b40844233872e 0x14dc08a81130a26 0x6e4177823307d2 0x6b425987ab08ca)))) (q (q (q (w 0x1aa415588e9056e 0x47c33c85c90cda 0x51414e84610916 0x1a1c37d86a10cba) (w 0x1c242b286f50b4e 0x6b6281851f0d4e 0x1bd4119c3650585 0x19740d686b70aca)) (q (w 0x11a20d6c5030d4e 0x11a214ec4650d3a 0x1202306c2fb02ca 0x57c2dd46878996) (w 0x1bf40d645bb85f6 0x227411d41ad8a06 0x14cc27684f108d6 0xaec28e84b302fa))) (q (q (w 0xb5c16e82b711d2 0x694350846f1126 0x1a7632e86830dfa 0x1e840b088e905ad) (w 0x1a740d646a78d42 0x4f40c4469d8a06 0xfa40f0872f075e 0x137c08a82d50c2e)) (q (w 0x2e4037816d0556 0x234c423869f0a7a 0x23ec2fa86270cda 0x12f438785d70f2a) (w 0x17fc37e81a50d62 0x12ec2e285850cf2 0x35407e413d872e 0x4a431e8067027a))))) (q (q (q (q (w 0x159437a865d028a 0x1c84469413d8d06 0x8cc35b41898c3e 0x159437a865d027a) (w 0xb540fc86d0827b 0x1e5431388470556 0x10ac16141e18dea 0xa4c0f083c901aa)) (q (w 0x121424386b10e96 0x1c242d386f5027a 0xe5c32e869d0aca 0x4f60d685030a3e) (w 0x8042ba81ef08ed 0x85404685f509ce 0x175c1fb83ed0506 0x1cbc25b80170bb6))) (q (q (w 0x73c06a866d0e1e 0x12f421a811f0dea 0x2a432e8145072e 0x1bf40d286b10d06) (w 0x2340868706811b 0x1fcc13a81ad0d06 0x1adc14f86790d42 0x236281813d0532)) (q (w 0x2342b2811f0de9 0x4f414f85030cf2 0x4360ea87ea811b 0x4f635885030565) (w 0x2320d2c29f0231 0x6b62b286f5024a 0x145447486af05b1 0xfa429c85350966)))) (q (q (q (w 0x1a8424c872f009a 0x23406d86b7014e 0x1cb20eac4350a06 0x108406d872f07d2) (w 0x75438380a703c6 0x756281808d0d6e 0x75412085030d4d 0x140c0d68503027a)) (q (w 0x4f40d2808c827b 0x5c4343408d8a06 0xbd43c9413d8356 0x140c04686ca82e3) (w 0x6960968672811b 0x6b643981af08cd 0x6e08a801b1149 0x19820d7c8e70c61))) (q (q (w 0x106429841d5913e 0x227c32341e18962 0x374024849883c7 0xf6c2bb85d28093) (w 0x36439780190792 0xabc31840198406 0x23206cc2cb11ce 0xc242ec41ef8246)) (q (w 0x232119c48702da 0xe5c00c42838256 0x195200cc08d0a3e 0x117a149c89f03de) (w 0xa7e44484d9068a 0x218c2b082830525 0x1804473829e8527 0x7ac2e785cb0b06)))))) (q (q (q (q (q (w 0x10cc21685cd053f 0xb5626587ea8567 0xd721a2c4bf0981 0x10641c683db80ea) (w 0x11521fbc4b105ea 0x10442fd441989a6 0x47409386790c7a 0xa0c37a85570dea)) (q (w 0x10ae1498707011a 0x86a0f3c21103cd 0x1bc407b442d8e8e 0x20b2190c3170642) (w 0x10442c485350cfe 0x20c42e2445f8dea 0xbbc19083b308fe 0x122c230829d0cda))) (q (q (w 0x94113842c8643 0xbec05c8469029e 0x118435b84110642 0xac432e86670916) (w 0x7ac1cb84350246 0x23421582830dea 0xaca012c2930d62 0x89e046851f072e)) (q (w 0x1714178804b114d 0x6402484bb0b2a 0x1974132812d044e 0x1b6437e82c7072e) (w 0x1adc046828303d6 0x1bec25e86b1090e 0x662158293004a 0xf1c34f8305053d)))) (q (q (q (w 0x121c2e287130e42 0x1f3434f4049897a 0x16cc2fc83fb095e 0x99615782ad033a) (w 0x11c0ce816b0315 0xc0c25783290bf2 0x141430083c709b2 0x188c312837d0b36)) (q (w 0x99442386970c52 0xecc1d882ef068e 0x9ec13b82270092 0x7ac28f839704fa) (w 0x67625e8487011a 0x1c4c390850d078d 0x16bc2d180d884cb 0xecc1d8834704ca))) (q (q (w 0xe5c11382330092 0x121c04681eb0a3e 0xd2421640d9897a 0x19c31e4227898e) (w 0xc0c1be812f0652 0x1c4c30083c71112 0xabc0d785a30b52 0xbbc1a383ed044e)) (q (w 0x8cc02483b30762 0x1b6437e851f072e 0x12f4243808d03d6 0x640ce80d9086a) (w 0x1bf414180250df6 0x10ac35b86b10db2 0x1eac01340198526 0x45407b801b00ce))))) (q (q (q (q (w 0x117c2e4829d0cda 0x27413a84610916 0x197414186f50822 0x640548679014e) (w 0x84a00dc2930d6e 0x16c439087650f5a 0x10d415882cb0b5e 0xf1c2dc8542804b)) (q (w 0x16bc389872101be 0x6c21a82b10596 0x7ac36c839708de 0x2ac046842b0d62) (w 0xa4c35b8019013e 0x108443388888037 0x16542cd81890c0a 0x9ec13b81e70aea))) (q (q (w 0x9e25e848703d6 0x4156874f108d 0x54421a81eb0466 0x6c37d8027004a) (w 0x19e414186f50822 0x6405480ab013e 0x1b6437e83970856 0x1ac404681eb0d6e)) (q (w 0xf9408440018526 0x2641f383aa8033 0x1d943d682148037 0xb2c2d785b10e42) (w 0x81c00d8272804b 0x8143e540278412 0x26617183988093 0x18ba06cc39d085d)))) (q (q (q (w 0x1c04140df87f2 0x4be170830a8107 0x32a0cec49d0689 0x158443b40998132) (w 0xa4c0f7865c8197 0x4127825e835f 0xcb2000c293035e 0xd9433341e7808e)) (q (w 0x2341498001035e 0xbec32780fc8003 0x13b43d5846b064a 0x23a428e84b30a66) (w 0x92c16e82d7056e 0x6be33f8418811b 0x10340f7c4411075 0x1bd42ab8589035e))) (q (q (w 0x4cc09c8640835f 0x84e47e86ca8267 0xa92113c8cb0e31 0x4f2119c6410bd6) (w 0xb0411b84f50412 0x774476413d82ea 0x1b9406586e084bf 0x14b401488528197)) (q (w 0x1dfc27d8465053a 0x1184065826585ee 0x32e00081390912 0x1f2139c3a10c69) (w 0xbdc3bf829d0052 0x1bd4014c4610916 0x32c00086e50272 0x1944244826480fb))))))) (q (q (q (q (q (q (w 0x4230807d0cba 0x32e2bf86be80fb 0x9de05a83a30ebd 0x32a13dc24d1079) (w 0x4244846104ca 0xc043c1407d80fa 0x99603e86d48197 0x1bd400080290dc9)) (q (w 0x4841c8863c8053 0x1bd42b2840908b6 0x994014427d8d96 0x124427e402980fa) (w 0x99624888d880fb 0xa413281390d95 0xa0c13286f48507 0x158403e42838052))) (q (q (w 0xa0e01482830b0e 0xae403ec56300f9 0x1a842b2828c8527 0xa4141829300fa) (w 0x97e12f874880fb 0x1972100c2010429 0xa6014807d04ca 0x13bc1d1886b0199)) (q (w 0x159420486130786 0x4c173407d85ee 0xc0417e833f001e 0x6343bd821a84cb) (w 0xbac06683c0831b 0xcfc0098009001e 0xeea141c4b104ca 0xe14228428d89de)))) (q (q (q (w 0xa7e1d086128527 0x9ce309829304e5 0x99414188851131 0xcfc17542838812) (w 0x13bc0f0800f0527 0xa0c44c82770b4a 0x19a20f0c40904ca 0xa3429a4283823e)) (q (w 0xa962da8328851b 0xf1c1e48031025d 0x4be05e83c28063 0xbdc0358497065d) (w 0xb2e24b877e8567 0x21a216ec00905d5 0xe419342e18182 0x7b446d4039865e))) (q (q (w 0xade15b87b085c7 0xbc60b2830108d5 0x11ec0f881d90321 0x194003806f02b6) (w 0x10fc1e841f184b2 0x202a12cc7e109de 0x18407d42fd849a 0xc2e40884cc81f7)) (q (w 0x1f62190c56110c5 0xb841dd4325849a 0xffc22a42e18786 0x1bb2196c5650872) (w 0xcb619683458b56 0xcb4000829f0dc9 0x15ca14fc5ab07fe 0x16ac372432d8876))))) (q (q (q (q (w 0x2174231828c868f 0x10242b287a10532 0xe141b987e8851b 0x10242b2827300fa) (w 0x159414681e10666 0x1f61a3827b053e 0x6e623381b910e5 0x1f603e80010689)) (q (w 0x18f20f0c04d01e5 0x116a139c27b0242 0x9cc14f82430aca 0x10f422c428d84f6) (w 0x9cc121828d081a 0x1f413d829f0aca 0x20ea03ec27b0cba 0x180c34a4273887a))) (q (q (w 0xa36204834684f7 0x1fcc0e780e90dd9 0x92c45b8565011a 0x413d800100fa) (w 0x23603e824b051a 0x1b8c00088b90dd5 0xb9c17482eb1132 0x19fc19f80130012)) (q (w 0x159444987f7011a 0x1f603e824b053e 0x23637580010dc5 0xf420e7c4f307a1) (w 0x16ba13dc2e905d6 0x1224234428d904a 0xa7e0f588b08533 0xd160a4814d0905)))) (q (q (q (w 0xd1e322889f0d41 0x21ea1a4c27f1129 0x27c37f4365881e 0xf0644f86448733) (w 0x12e40a681470e05 0x5340a381a108ce 0x4400386da828f 0x124c0a3414d801a)) (q (w 0x6860a685ab028f 0x1c00881390b81 0x5341e081a1001a 0x120447184a2829b) (w 0x1a620d0c4890faa 0x51e0a3814d0642 0x1b6a0a6c3fd0c25 0x340088007028e))) (q (q (w 0x48c45c865a800f 0xcd419c82e9067a 0x149a006c00705d6 0x111413d414787d6) (w 0x11fc0ed84ce84f7 0x1f6413d43c18906 0xce400686c9049a 0x14ec003833d066a)) (q (w 0xcf419a83390c6a 0x202c364427b800e 0xcd419e8339001a 0x934003827b0bbe) (w 0xcf419c800d0d92 0x3636d8007066a 0x18d413dc4930f19 0xce4173833d05da)))))) (q (q (q (q (q (w 0x147c00383350793 0xbb428f827a87cb 0xf9e00382e7066a 0xf9c2e184930539) (w 0x5fc10682e705da 0xeea14ec6db000e 0xf9e00382eb05ce 0xc9c19580690725)) (q (w 0xce417482e7092e 0xa742db8007066a 0x33403587508727 0xb9c1df83930816) (w 0x16dc10682eb05d2 0xa7600383e7053a 0x3414e808d0791 0x1c19c8335067a))) (q (q (w 0x8142958598853b 0x170c04686350776 0xbac17382ed07ca 0xcd419c833d001a) (w 0x23614e85fd000e 0xefa14ec7790f19 0x10440342ed8182 0x106102824109a2)) (q (w 0x23219ac0e50eb5 0x2084009833d8012 0x116c21d83938716 0xf262ad84550cfe) (w 0x86427184e90ba1 0xc9436742198b02 0xf9e24987ae87cb 0x17da1f6c2f710d1)))) (q (q (q (w 0xfb43ba43fb83e6 0x238410481aa87db 0xdd41bc83d68413 0x23c04a810e86f3) (w 0x4541f08108812b 0xf8612588c48213 0xa621ffc439111d 0xbe4176429988c2)) (q (w 0xbe6205845285db 0x1026366872b09fd 0x22206c49311c5 0x2322208c665061a) (w 0x103c03b4419811e 0x2e407b4077866e 0x10b63eb854c8857 0x1841c382b50f85))) (q (q (w 0x1acc0918648856b 0x10be35c824d113e 0xb62066c0030199 0xfec16642d98bee) (w 0x5fc35542cd8f1e 0x11061cf83d087f7 0x9ea222c42f0d6d 0x9ee3ba82f709e6)) (q (w 0xcec1b584410835 0xc0c2384455869a 0xf461ca84e507a2 0x118424581db0905) (w 0x76e25384cf0626 0x8ea22fc0611089 0x230a231c20b01d6 0xba223bc3a3016a))))) (q (q (q (q (w 0x110443c87c5011e 0x33600580cc8883 0x20ba248c5170a95 0x11061cf88610882) (w 0x1da24cc1dd099d 0x162a03bc0050172 0x149c21982ad0696 0x1a7c419853f0a4a)) (q (w 0x168c2c187210c36 0x7141ae42ad8a0e 0xd2e18b88de838b 0x120224ec3a90ee5) (w 0x89411782c10932 0x26a253c205004e 0x26e10282250462 0x5e43f581dd047d))) (q (q (w 0xdd413384a683bb 0x8142308483047e 0xe8c27781a30022 0x8c604b8093074e) (w 0x814133822f0449 0xa4410e83ca845f 0x68c23080270e16 0x25c1d383a309de)) (q (w 0x8bc1188480804f 0x9e2308093004e 0x9c27c856f11dd 0x69c0088461040a) (w 0x87c1e5421d8346 0x87404d808f0e16 0x9bc28a826b04da 0x11840d1802709f2)))) (q (q (q (w 0xa043654027840a 0x1e9c05780b30cf2 0x119c0de82290d6a 0x11840bc81ab02c2) (w 0x26e0138011040a 0x8fc27c85490931 0xdd4102808f0126 0x118404d84810906)) (q (w 0x119c0de8228811f 0x144c009409382c2 0xb2437640b382e2 0x1b9436586f50e0e) (w 0x1e3418f84510e0a 0xf7c19b83e3016e 0x13e4059856b00f6 0x90412380eb012e))) (q (q (w 0x6ac16a881103ba 0xc0c1ba808f0126 0x9c04d84830902 0x814230800b0022) (w 0xc640ee84ce8017 0x5ec24184810086 0x1782008c461040a 0x2c00885bf0002)) (q (w 0xba2008c4610c1a 0x5240bd80278c1a 0x2c230848108fe 0x6c15188ea811f) (w 0x190c28884cb0582 0x81423088c70022 0xd2c3ef4011811e 0xcdc25c878d08ce)))))))) (q (q (q (q (q (q (q (w 0x11842b784f90756 0x6e008800b040a 0x11a4015834b05cd 0x81423081610126) (w 0x128c24140978016 0x23e047846102f6 0x23c17483390781 0x25c00d800b08c2)) (q (w 0x119c17f84b88037 0x118400d816508d2 0x9a008c0970022 0x5e40ee84830086) (w 0x2c10284610022 0x1ee41734011800e 0xba40b2801b88d2 0x1184240847f02f6))) (q (q (w 0x9e00880070016 0x6e00d81650119 0x58404983b908d1 0x128c2a482c109f2) (w 0x120c02181dd047e 0x814230801b02f6 0x9c00880070016 0x6e18d88de8023)) (q (w 0x8a423382910971 0xb9c01587df05fe 0x594006402788c2 0x25c0d5802708d2) (w 0x814241834502f2 0x1184008801b0016 0x1a22005c0110626 0x81402482450516)))) (q (q (q (w 0x1ec19d84ce801b 0x9e20985368023 0x23a414481610d69 0x1e8c34582c48057) (w 0x4329407b840a 0x7ac40b408f8ca2 0x2e245800a8127 0x25e23c80a901bd)) (q (w 0x26e37280010dd9 0x1662059c3170119 0x30419c40b78ab6 0x73441940df8162) (w 0x165c1d941498e1a 0x20e0d1808282c3 0xaa0bcc5170659 0x3941f0402b8576))) (q (q (w 0x7361b68454837b 0x68204bc287012d 0x52c03d41a188c2 0x2140e9808080f7) (w 0x16ec046414b8116 0x162c26285a083bb 0x77610581dc843b 0x146c2fb8107056d)) (q (w 0x87e2af8456820f 0x8be17482eb1171 0x29602580a501e5 0xd44118c35710a1) (w 0x186030842a84cf 0x1022135c72b10c5 0x227c32f84490246 0x9be45a842e84db))))) (q (q (q (q (w 0x1042140c40b0b49 0xe840a6428986ca 0xa2e1368704829b 0x1bda148c1390cbd) (w 0x7f2151c28b024a 0xb5c0d8842d1002 0x3f20d8c2bd05b6 0x19ec42785c300a2)) (q (w 0x1c14126820b023e 0x106a028c28b0dee 0x43c08a810504ce 0x20742e1817d015a) (w 0x19ec42780730536 0x8ec15d81f7023e 0xeb4028823911c2 0xa2c37b8705049a))) (q (q (w 0x416056887480a3 0x8e6382824d0ffd 0x224a082c1050b85 0x412133c705049a) (w 0x19ea082c7050472 0x18fc13381050262 0x14614586f700a2 0x4a405c85590c7d)) (q (w 0x3842cf811f0cf6 0x1bdc382824d00a2 0x1b34151865f0516 0xa4444f870480a3) (w 0x146028828b0dee 0x14438287010285 0x2e6073889080a3 0x4161e383030781)))) (q (q (q (w 0x50e1f78397075d 0x64c0cb81b50645 0x22a4246813d02b2 0x157c0bc413d82ea) (w 0x6ac2b7820682f3 0x40416681b08327 0x73c3d941018abe 0x6c619d8490832f)) (q (w 0x73e1bb833f0821 0x65a103c5170a9d 0x91403d41978626 0x14fc1b4821c80f7) (w 0x4f412f421d8e1a 0x111209ec175046e 0x14437342398016 0x2d4046425f8dde))) (q (q (w 0x15c0464267818e 0x223a030c06101ee 0xff439b428b8886 0x4fc1d387ec8523) (w 0x228c3ff808d0416 0x111205cc0e90172 0xdc194413f8482 0x3ac0464045808a)) (q (w 0x38404640eb81da 0xdc01a823c8483 0x5ec23e806c806f 0x426084810e80db) (w 0x1942087c01d0671 0xc04118423d913e 0x122423080cb0dae 0x32e23087bf011a)))))) (q (q (q (q (q (w 0xf72118c4b910e5 0x6c3ef820b074e 0x15b214dc48908c2 0xd2c43b80cb0a8e) (w 0x1a3a151c48908c2 0x123a162c12b024a 0xb1616282c9849a 0x6ec0b3801f10dd)) (q (w 0x122400588510532 0xb5c17d80ea85af 0xb9e24488cc85b7 0x67c35285470945) (w 0x118423388730536 0xa6e43b800b0912 0x128a175c4230d85 0x238c11883c1033e))) (q (q (w 0xa6c1a982eb0ac2 0xb6c173887706f2 0x122423087c105ae 0xa6e16282c90016) (w 0x14036c08700d9 0xdec06584f90756 0x4442a822d0676 0x128c0d084cf106a)) (q (w 0x8c40cf81a3036a 0x123c230856105ca 0x21dc00584890f82 0x1ba4014856c800b) (w 0x161a980048023 0x133c41a837b00d9 0x6e4016819f0342 0x140d6846710e6)))) (q (q (q (w 0x1f0443b84610022 0x1600582c90912 0x85425484e31071 0x53c2c1861908ce) (w 0xecc0b085cf0ed6 0xb613f80a7072e 0x1ba401682a30dc1 0x156c37b86c30caa)) (q (w 0x1f0423080050e76 0x2c22282c90912 0x22fc3c6400590ee 0x59c00f848908c2) (w 0xa6400588510376 0xa42b086e8805b 0xf741f1845280db 0xba400983a9093a))) (q (q (w 0xbd417d830f063e 0x8b4008800708c2 0x120423f82f302f6 0x1b401682ef000a) (w 0x11843e08877091e 0x16164800b0912 0x81a005c26d0ded 0x1d7404640118876)) (q (w 0x1b600086e8805b 0x16162829b0009 0x1c09e834b03b9 0x1184244800504a2) (w 0x32e1298784800b 0x142a09ec43904c9 0x1b4370416184e2 0x446264811080db))))) (q (q (q (q (w 0xb720bdc2bf1025 0x6861c583851042 0xcf20d6c0090525 0x127c20081b9801e) (w 0x4c0dc41dd881e 0x3e00781ac8373 0x6b620184130371 0x156c1e481ef03b9)) (q (w 0x13741a1819c83df 0x102c23b420789b2 0xcbc1d181a0845b 0x8c617b814d0c26) (w 0x96c2ee800307d9 0x124c00283bf08be 0x169212dc88105ee 0x6d43ee4265882e))) (q (q (w 0xa4e14b8444836b 0xa5e002843b0361 0x1ac214cc5791179 0x1094225429b87ce) (w 0x2f43ba42a386fe 0xb1617b82e0857f 0xe6a05dc0bb0889 0x1ea422242c984fe)) (q (w 0x95612a844485af 0x1112150c2a10889 0x894222415582aa 0x91e1238444844b) (w 0x111214ac2950889 0x8a422240c38186 0x8ae11584448453 0x1112057c0af0889)))) (q (q (q (w 0x56c22240bf817e 0x916122844482b7 0x1112102c2050889 0x8340b3416582ca) (w 0xb6e3d3844482cf 0x1112147c28f0889 0x1f9c22242dd8f16 0xb9640c844485c3)) (q (w 0x11120ebc1d70889 0x1b7c22242e78fe2 0x7260e4844485d7 0x1112064c0c90889) (w 0x21f422242f386b6 0xc3e42d84448603 0x21a218bc89b0889 0x19342224319841a))) (q (q (w 0x34610680d08637 0x111218fc7cf0889 0x239422240498092 0xcb647b84448647) (w 0x13aa19bc3550889 0x17ac2224339841a 0xcfe23d8444867b 0x1112014c20d0051)) (q (w 0xbc422242338466 0x7c60f8844485e3 0x11120dbc20d036d 0x1042224335866a) (w 0x2de05b84448083 0x712015c02b0889 0x83406641c5841a 0x360068444819b))))))) (q (q (q (q (q (q (w 0x111212bc2570889 0x834162407b80f6 0x5460a8821a841b 0x86e20284150371) (w 0xe4a162c2c70f6d 0x1a6c0d84343870a 0x6c621f84590686 0x88c3fc868108b5)) (q (w 0x109c0c4422384e6 0x3040db846a8313 0x3061dd83c309e6 0xc9c066801d05d1) (w 0x8c442983a30342 0x760a6861305ee 0xff400984190e49 0x43a009c88d080e))) (q (q (w 0xbdc3ba83290d26 0xd0c208843d073e 0x101c1fe80070372 0x8aa009c013111a) (w 0x142066c0bf07f6 0xa1c3fa40518002 0x5063368140821f 0x6de10283370585)) (q (w 0x68c31e86af0db9 0xcec20f867e8457 0x1ae437642318666 0xcee44f86ec84e7) (w 0xba1a2c52f0971 0xbe0b1846b037e 0x1c8a077c0ef079d 0x6fe1f4870504fe)))) (q (q (q (w 0x1c1c0df860b0b21 0x154c42986ed0d96 0x37c17484f3005e 0x124c1ba831106e6) (w 0x117c17b8329065e 0x1c277839f1102 0x1c1c21a80ee837f 0x8dc06a81690df6)) (q (w 0x92c474827301f6 0x13dc2778553037e 0x124c242839f072a 0xdd4181832f0916) (w 0x37c174802f06e6 0x1c22f83290622 0x3be17b84f31102 0x59417883450451))) (q (q (w 0xba4429802f01de 0x13dc199831101be 0x1c22f832909e6 0x32017c2f71102) (w 0xe7c017831d008a 0xbdc194832f0916 0x36440800708be 0xc7402183b701ed)) (q (w 0xca4197848b073e 0xbc003845f05ee 0xa7c38340df9102 0xb0437d86b10e0a) (w 0xc74021823f0556 0x92c11d40ef8c1e 0x12d425880ef0d96 0x3406f81c5025e))))) (q (q (q (q (w 0x3c18e80450086 0xca4249848b005e 0x13dc17b82b3065e 0x117c1cf83a109e6) (w 0x1072006c881000e 0xb0c37a402f869a 0xbc10684930087 0x22041d0800d0342)) (q (w 0xd3c25c4045800e 0xb2c3a2815901bf 0x3be00684f305ee 0x4ec365824b01fd) (w 0x3c37a83870c7a 0x11405e875304b6 0x1c00681a108be 0x3bc1cf88810742))) (q (q (w 0x261b58008808b 0xcac1a7836b001d 0x13cc17b84970e8a 0x2204003845f0742) (w 0x5c400440ef801a 0x26279832b0632 0x6b41a780c1004d 0x9e1d084ef001e)) (q (w 0x19e2060c0c10a6d 0x105c37a863d0262 0x30627780c101f7 0x8dc12588490d95) (w 0x6243a681690556 0x4be39084f7097a 0x1c1c3c0813b0e11 0x7b426e85ff025e)))) (q (q (q (w 0x1ac437a86fb0c7a 0xdb406084a90676 0x122c013836f070e 0x147c00484850926) (w 0x117c1cf82f7008a 0x1c00681a106fa 0x2607788810742 0xbc19b813b0d95)) (q (w 0xe1c31e86f501f6 0x30c1a6825b001e 0x68407780090602 0x13dc1d0839f001a) (w 0xa92004c881000e 0xbdc0a684071042 0x220404680570c26 0x1af2006c00905da))) (q (q (w 0x227c021400f870e 0x2600482bf001a 0x3c22340278426 0x202426c402f80a6) (w 0x18f417181ed029e 0x18942cd8601005e 0x1ac425e879d0c52 0x122c24b85070df6)) (q (w 0xe42798707090a 0x108436d83bb0e22 0xbe4140840b045a 0x5341a1801305ee) (w 0xb1c13e87050dea 0x464004865d004e 0x3a013c0090cba 0x494013400f80a6)))))) (q (q (q (q (q (w 0x1162013c0090cba 0x16b2017c5410abe 0x11d42c1816d02d6 0x15f429385f10c36) (w 0x10e14384bd0a0e 0x1160c188a1042d 0x160c156861b04e1 0xd0c22840c18a0e)) (q (w 0x1ac409181e281df 0xf4207dc29b0d5a 0x4be25e84e1119e 0x18d20acc25d01f5) (w 0xce432841658872 0x1c84113416d8f36 0xf5a0b8c4bd0c3e 0x14240a341838512))) (q (q (w 0x18dc0008638828f 0x158c16288588313 0x68409c86c08343 0x1ba20d0c33b0ca6) (w 0x3ea0d0c1a10642 0xac175419b8336 0x6fe18d863c835b 0x38e07180e70db5)) (q (w 0x1b92073c14300a1 0x1242f64143804e 0x1bd416b82f301c2 0x72414a869911d2) (w 0xbcc12041b7836e 0x23a402481b705ae 0x6de0e482950d0a 0x3e20e2c23d0dc9)))) (q (q (q (w 0x95c12a80490cda 0x9544494049836e 0x12405f80af011a 0x6de47c80fa8093) (w 0x202087c507021d 0x7dc041808b06e2 0x1be2040c05b033e 0x3ea041c5670aba)) (q (w 0x206c11741c9892a 0x78e3f780f1068e 0x15c411b816f051d 0x4220b7c221040a) (w 0x68c1508073012a 0x195405b865c80e7 0x21fc33840958256 0x474122866f00aa))) (q (q (w 0x67c0aa8317067e 0x1560328245040a 0x7c40ad82dd0cf1 0x38408e808d017e) (w 0x9141a3805505ca 0x19e202ac095066a 0xb74478823502de 0x56c02f80cd01ea)) (q (w 0x3361228205017e 0x1ea07ac1270c11 0x33407a80e1015e 0x15408e8335058e) (w 0x1b6a02ac095068e 0x39412280b7037e 0x1ee04a812701c2 0x1fec11b81d910ad))))) (q (q (q (q (w 0x1bc039805b0582 0x19cc31d85ed0176 0x81407280e100f6 0x4740938245068e) (w 0x1ce095809500aa 0xc7c19184a502f9 0x254122805500e6 0x48c32040558246)) (q (w 0x108a03dc11d00e7 0x69432a40958256 0x47400a40b78266 0x152057c0bf015e) (w 0x16c31640558472 0x38408e8127002a 0x5607c884b01fe 0x2bc06784a50475))) (q (q (w 0x91410280150186 0x2ec12280f8802b 0xb9c0464015802a 0x3940708245040a) (w 0x4e431d4015802a 0x4ec32a405b8c56 0x5404a40af826a 0x2fe09186448177)) (q (w 0x3b432980c500a1 0x19840e28225067a 0x32406a810b0246 0x15405f828f040a) (w 0x9d414f40bf802a 0xcf4119822504da 0x1432b810b040a 0x222061c0fb0562)))) (q (q (q (w 0xbcc05f839103a2 0x23f4061803b006a 0x5405d81230cc2 0x5447e876300aa) (w 0xd400a868c806b 0x16540c340358246 0x53c24381eb02e2 0xa3c0b982db01f6)) (q (w 0x75c155833d02d2 0xb5c19686570476 0xd1c32e8661000a 0x42c00a8055040a) (w 0x5403d8123006a 0xd412388fc806b 0xbec15a4015802a 0xee2ad8296806b))) (q (q (w 0x41a02ac0af00b5 0x28c028405b8352 0x2be3aa82088147 0x3ea040c0030101) (w 0x7d407d40bb84c6 0x30e0ab80fa817f 0x3ea062c1f901f5 0x125c07d40c9891a)) (q (w 0x33e12880fa819b 0x3ea076c24901f5 0x1a407d406580ca 0x1ae03580fa80d3) (w 0x3ea02fc05f01f5 0x5d407d40f5849e 0x41e0af80fa81ff 0x3ea031c06301f5)))))))))) (q (q (q (q (w 0x5cc07d4109831e 0x4ce0c880fa8217 0x3ea09dc19901f5 0x5fc0b340fb832a) (w 0x55e0bf81fc82ab 0x10a0adc49b0439 0xd0c1934043890e 0x11940dd815482bf)) (q (w 0x3fc241415588d2 0x2ee05d850082cf 0x14020b4c0090d7d 0x1439a40cf819e) (w 0x41c17d866282df 0x59621e816482e3 0x201a0b9c3f70c79 0x59a0bac0ff01da))) (q (q (w 0x1c4c06c417d8606 0x22c019808681b3 0x3f4072808c8067 0xdc04640878b3a) (w 0x2b40464037810e 0x6cc3ff81bd015b 0x4ca0bfc0e90496 0x1dbc05640c38186)) (q (w 0x1ffc07480fd01f2 0x5ec010808c815b 0x122c23081db06de 0x2ea07cc3130e36) (w 0x232437040bb8392 0x18ea07ec09d014e 0xeec10d800f026a 0xe4361829d09e6)))) (q (q (q (w 0x218c24982f70aba 0x1bd406380b5011a 0x42c1ec40b58a3e 0x72406740c781ca) (w 0x42e1818042819f 0x92c001876f03c5 0x15b44314003873e 0x4d627981548267)) (q (w 0x202060c4bd0181 0x82c44b407180e2 0x2fc02f80c28103 0x13dc1058193011a) (w 0x5d406380ff09ea 0x9e4100405f82b2 0x13d406484808187 0x17c0ba80ff0996))) (q (q (w 0x206070808080bf 0x235a070c89f0de9 0x37606e830904d2 0x56602581530319) (w 0x124c17b81350775 0x5ee03e86be826b 0x12d40b182ff104d 0x44400881b882c7)) (w 0xc4c278830a8023 0x96407687e10aa2 0xc3c43f057a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,968391030826279047),(2,2040039),(3,163),(4,1745049),(5,138555176222816),(6,15101239449),(7,113812608000135),(8,9445881510652964077758),(9,15101255893),(10,532532),(12,122608030015634),(13,1044962122311327879),(14,574472188423296518668015566901),(16,127557309087877),(17,8154397711225463095432),(18,314465182133603519358027825172),(19,2031829),(20,1139537709519003701),(21,106115691200564),(22,855785094337577092),(23,9408956494008477647041),(24,6936846558568276579038940627583052),(25,936845489248239751),(26,932331444797317253),(27,855785094539001988),(28,127557309071495),(29,140204444491995),(32,140200685658164),(33,172884213733461340192954968409198559469588),(34,419245490406791950403391823703690264518660),(36,12953264180),(39,3300654586388159879863221498903696558469988356),(40,8322211925),(42,123155504037953),(44,1116972981131706408),(45,986394433817002141),(47,9408879915219538878504),(48,707149264204234898),(49,9195003944),(50,84122371432488),(52,9731907624),(53,10268778536),(54,1139533865390080096),(56,869289846107152517),(57,85772108046364),(59,1013422626637553797),(61,10470228033),(62,16980385985),(64,140200685805715),(65,1157562006384918624),(67,101165338525828),(70,9798992004),(71,1139528367697231896),(73,105562780344361),(74,15033630785),(75,68725181423645),(76,56494725384528361937416607972364173316),(77,139104865665236),(81,4685864854623078293529),(82,10330559509787341668357),(86,968375085491757206),(87,869295894830612630),(89,127006948868228),(90,631417127740462481896108720153),(91,123155772538945),(92,14429913241),(93,16711360552),(95,106114751766568),(96,51344007512729089509039374042147553333),(97,1387177408666705940),(98,106114751537192),(99,1148524018120319016),(100,15638257704),(101,136901613322264),(102,1908776),(103,2039848),(104,954848893111279669),(105,136348636086288),(108,227055258755097),(110,31133049957863237821300743),(111,138554371612844),(112,15033639008),(113,1117010915356762244),(115,1531277205459083332),(117,14429642884),(118,12953526312),(119,1153045214564942042),(122,12416393256),(124,139653480636562),(125,8560081975006121230376),(126,8265109671721878888469),(127,15503515688),(128,9408852893623251124381),(130,6937213028115049209506926433067090),(131,11074052136),(132,91820295004200),(133,270885868099063777334350192317433494347796),(134,127558852419759),(135,14020097521897116704797),(136,9445881510652964102334),(140,16644276249),(151,115465624610297608076582995),(153,1144052860529148096),(154,9187469457732225376297),(157,8560118009300832550952),(158,8302039254097997709509),(159,12953526324),(160,1116998820728832132),(161,2031700),(162,548888),(163,1711436583985127484),(164,1720444885033271343),(165,7674773355910401163398),(166,15101288661),(168,11363464594522804396052),(170,8560307171478016008233),(171,797232803100098601),(172,257509664014224383753630941189),(173,519972560685230348484112524615078029770796),(174,4686035998007800537108),(175,1044958823239434436),(176,517249969381982002508687944186045084901422),(177,138002468020357),(178,1117016417613045964),(179,1044962122311188520),(180,105563384610880),(182,954848893110493205),(183,16710942744),(184,9298203929636152320040),(185,1139547058925182992),(186,1148544911525953576),(188,140202833830081),(189,1139534415010627648),(190,1044962122310148136),(191,118210453282969),(193,68010268689594545257816214),(195,77380661308241986536874024),(196,1139528367697166352),(203,1071984270166966487),(205,8560118009300698333224),(206,33551491928950896100589612),(208,139104932773974),(213,102266259734690),(214,106113744945204),(215,140204713115744),(216,140754602959063),(218,1044942877569163397),(219,140204444229672),(220,14631420108),(227,1720444884831576111),(230,9298167940976609992911),(231,981902929958592655),(234,139654687866904),(237,139654017507534),(238,123709890871453),(239,16040902799),(240,10330361342607443001361),(243,127557308047369),(247,140204444491933),(253,864788446912544809),(255,1878099459092267090),(258,1466420),(259,61146678563865985976694842920517632044),(268,37782326446705681499455508),(269,121510330744989),(271,9408852909568586023105),(273,1153057859149947037),(277,74960522038528517447155728),(280,9445867996554674692252),(284,1892404),(286,136903425425432),(289,1117016417277452433),(291,16711622708),(300,1148541614467629249),(303,138552828133500),(304,26643054691),(306,139102516387973),(307,117108525670534),(309,136897519943744),(311,2039860),(315,139102516387987),(317,1135044009590882452),(321,105563586043968),(325,140202431144086),(326,1445725307562344510),(328,9408852909568518955201),(329,106115556941876),(332,38388006922706997926920272),(334,1135034664614502596),(335,38388006922689403593130025),(337,1585320401323089999),(339,1842008532686258180),(340,29319919527918515348176916),(347,1126006022332702874),(348,16644833305),(354,1121513967912951894),(356,4612100396326712680468),(358,9445602261633315610769),(361,4612176960270029594628),(362,140203303690415),(364,77378373754329416970027165),(367,3911115110478942609412),(368,9150431838455087546420),(369,10920940888539705581585),(373,106115623993396),(382,17114800321),(391,828760198508224564),(394,14899929223),(400,16980582625),(402,16711950529),(408,15053020595190753755202),(413,14362550358),(417,15101280465),(420,11806479192865823432745),(421,127558852821127),(433,13208337187768711651407),(434,123709957972125),(435,115465033918169381509677135),(460,14647097636781151133702),(492,1148524018992881814),(493,71334740861516989099909265),(498,1144051209650290752),(499,2040001),(511,123709756727446),(518,17114800353),(529,123155503644737),(544,999920077985456290),(561,118209849376915),(569,487302628465918862920328353238210247467012),(592,828748653367836805),(604,138554371571884),(619,38387896264764402701156432),(642,3449175),(647,119688268305299409180672066),(672,1148554259522642124),(674,5497553122913793253398),(695,1148555905367113890),(697,1153061709118423233),(698,2150190453584585897409895756611588),(701,314474552489432276285918773270),(702,15385147558008749203476),(705,3547445),(713,3547417),(717,3547433),(722,120960574529669),(725,16980582593),(734,14610298737421724516418),(739,15385147560759206117436),(746,1711437685778513980),(750,8560325195776425787526),(756,93095848417497919166758932),(759,15237506058024618049606),(761,3449191),(762,3481959),(763,869298643609600157),(768,3481969),(771,1860053722890649650),(778,51177427936563469212387987540404125700),(782,120960709206212),(783,3383655),(794,136354073264332),(819,16644276289),(822,136349710737540),(839,136902083084312),(840,869296994543485073),(849,262470492037476332793191841836),(855,1116998822943662096),(860,2039992),(872,16644178017),(873,936845490053587077),(874,16644243553),(877,136349240836228),(888,1116979029519540358),(902,1720444885033271358),(903,1540282755446382614),(904,1148541614803255489),(905,3383639),(906,3416445),(909,15973802199),(910,684626311486185496),(912,3383679),(914,123709488226454),(915,101715093749800),(919,3468402264857574031380),(920,3121473),(923,1148541614937571521),(926,3121461),(927,2535563671855448907461402672087084),(928,3416405),(939,33249445004553216240173104),(944,38387896242240905932324934),(947,14899929235),(949,3514709),(950,1711436584052031547),(952,37783433282875301464145940),(955,84122707067025),(964,136353871487108),(970,3514711),(971,1044949475913769093),(972,37783433354950489835978772),(974,1720444884832018526),(978,11363577184513824161817),(989,1878069772278399068),(990,15790975927630359339028),(1000,38388006954236043609112624),(1001,14130701413602044952646),(1004,136904298733752),(1005,123709756727494),(1009,139654620504151),(1022,101165607100549),(1025,1040435979876712623),(1026,1117014767808692356),(1030,1044959369370869893),(1039,1540300897388216345),(1049,1720444885033402462),(1053,140752589668559),(1055,108202919607636519172038694),(1056,122060220809369),(1057,1720444885033345086),(1071,123709823836367),(1072,120960574963845),(1073,2097401),(1074,1148545463832297679),(1078,7564011843719496237213),(1087,118209849270408),(1094,14765711573),(1097,12349284487),(1103,2039961),(1109,959367886237016214),(1111,828746454143238289),(1117,123709958094993),(1118,1720444885033345118),(1124,14430150804),(1128,14093884498193632993367),(1131,10330568516986596392967),(1134,342311506039324676),(1137,140204444549345),(1140,106115691282594),(1143,9371990951566763212966),(1150,16644243521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612989,get4 s2612989 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612989 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x11c20c6c0f510fd 0xe240dc418f860e 0x1e40e04191871e 0x40607681008327) (w 0x3d4043c7fd010d 0x3340b840f580d6 0xfac290820682e3 0x16f42558528832b)) (q (w 0x2e20ccc50f028e 0x12fc0c7419f81da 0x12ac16984df11ba 0x171c0a385290a4e) (w 0x61a0a3c71507de 0x61e2af8259061a 0x66a0c7c2fb0bb9 0x232034c0c500d2))) (q (q (w 0x204063819f031e 0x1a2035c0cd00d6 0x38432a4069819a 0x5d427a8166818f) (w 0x17e003805e82cf 0x17402987670119 0x2e612580b880a7 0x7ea0c0c1810f49)) (q (w 0xa2c0c1418f83a6 0x63c0424183887e 0x67e1a48014831f 0x66a0d2c2790ed9) (w 0x66e03180cd020e 0xa0a016c0eb0059 0x94c05641a98256 0x158404a40ad81d2)))) (q (q (q (w 0x4f621e813c8367 0x156c01d843f01dd 0x4ac05684228077 0x227c04a40ef8642) (w 0x6ee158829e812b 0x48c32b41bd84fe 0x19820dfc005037a 0x6fc01d81c18246)) (q (w 0x4ac077800b07d2 0x25606780ad012a 0x2234328812d0cdd 0x3be190800a815b) (w 0xfe403941bf816e 0x4ac1f480ad037e 0x4f430e4073812a 0x1ca056c441012b))) (q (q (w 0x4f647e8073913e 0x434083880d01f5 0x118400d88ef011a 0x210200dc0ff0192) (w 0x2743bb40fb874a 0x1c1c1588421004a 0x10fc0b2807701c6 0x7ac09e812b0dea)) (q (w 0x7ec019402580e6 0x6437881a3034e 0x9d408981150122 0xfa409e82c7004a) (w 0x59403a84390486 0x66039812b0dea 0x4f400c80650319 0x96093863c8033))))) (q (q (q (q (w 0x90a00cc0730032 0x64229802501f6 0x4ac03986f5027a 0x3a40c1401987d2) (w 0x643334025800e 0xfbc366401980e6 0x192a019c6bf0d86 0x642d586c3024a)) (q (w 0xfa4446803280cb 0xa140a840338032 0x1de21b86a280e7 0xce03283e70065) (w 0x6e00d80ff08c5 0xcc032c6d50de9 0x24602d86348067 0xe7c1f488611009))) (q (q (w 0x1c1433c83f90dca 0xcc00c86cb00fa 0x1b941f48094813b 0x1b2c03e870507f2) (w 0xcc33c809d0032 0x11b405f80de813b 0x23408382fb0336 0x33418a84530ece)) (q (w 0x1b2c03e83e901da 0x21b205fc0330032 0x23a416782d10212 0x18c02c802d08c6) (w 0xd0c17a8039065e 0x59421c8223019a 0x1c00c86cb01da 0x2fe019809d017e)))) (q (q (q (w 0x1da06fc0070201 0x62c03980c302d6 0x136c302859b0b06 0xdf402681ed0fa2) (w 0x18f405383eb07ea 0x9c45d86e508a6 0xfa437d84bd090e 0x2fc32e86d90dfa)) (q (w 0x64365807d0e0a 0x1cf406140778066 0x7a426a86a302c2 0x65a071c50703ca) (w 0x1dc42f848b03b6 0x1de019870707d2 0x7b425483db0c79 0x12f428387d109ae))) (q (q (w 0x60423a40fb890e 0x38c1b1836109ce 0x38e24384bd014e 0x65410a815908e5) (w 0x1cc06180fb01c6 0x18942c185f30c02 0x121c3ce86290c46 0x76c38d86fb097a)) (q (w 0x29c1f5838b05ea 0x59404a83410dca 0xfa403b8421087a 0x2fc32e86d90dfa) (w 0x1b2c03e87050a0e 0x1c1c04e80330032 0x1dc2af81b080ef 0x1de01980190d96)))))) (q (q (q (q (q (w 0xc9403b4095819e 0x1124077409d8066 0x2b600380ac817f 0x11a4254845d0ead) (w 0xcbc181801f08da 0x17ba00fc2fb0042 0x1f6c22e85ff0606 0xdf41a1829d09b6)) (q (w 0x7e24982fb003e 0x24c3b38315011a 0x1b1425e84871176 0xec367851f000a) (w 0x11742f44021817e 0x57c181847109ce 0xbd42c185f30926 0x22f40dc86290c46))) (q (q (w 0x84210843d0872 0x2fc05686bf014e 0x192c3628487097a 0x6404a809d0d9e) (w 0xcc03b803b000a 0xc046402187d2 0xe7c1de88610162 0x1b2c01083e90dca)) (q (w 0x5fc33c40038032 0x1bd400183f10067 0xe01080190d96 0x1c141fc80130dc9) (w 0xc00c86cb00fa 0x6436580210066 0x262001c021113e 0x46432e40198e82)))) (q (q (q (w 0x1c941ff81b88043 0x11b40da84b88067 0xb401dc0cd0336 0x10841558365062a) (w 0xed417788bd1086 0x186c2c1821509d2 0x149c3b58621029e 0x141c3de857d0ee2)) (q (w 0xbec083803a80ef 0xd9418a8767011a 0x12a408481928077 0x148c23182d111d2) (w 0x18c38a8059005a 0xbd419780390c42 0x10840b2844f0f3a 0x1bec03b82750076))) (q (q (w 0x8411180cd0036 0xc383850701da 0x29c365807d0e0a 0x197403280130dca) (w 0x61c032401b800e 0xb603181708043 0x6e36580210035 0x15ba010c0070355)) (q (w 0x1c2fb403b800e 0x18e003869080b3 0xaa03bc0070599 0x1c00e402b800e) (w 0x25600381ac803b 0x1b92003c00705b1 0x1f43828013012e 0x10dc169409780ca))))) (q (q (q (q (w 0x4bc3ce83b50862 0x16343a0861f0e42 0x73a04cc5070b1e 0x1bc042832900b6) (w 0x1b4c029806303e6 0x1eea029c3650722 0x18f40f0858f0132 0xbec37d848700a6)) (q (w 0x23407c80d5002e 0xd9418a87670066 0x88c2af87070a0e 0x197400986e5014e) (w 0x19e4001807d0e0a 0x15d2029c065012e 0xb8c0c580d702a6 0x1d431e804d03c2))) (q (q (w 0x148c25484d506ba 0x160c38a80c300e6 0x18a431085930b36 0x1bec24380fb117a) (w 0x113c0ed82f50e36 0x108421e8165089a 0x157c383850700a6 0xc04b86790446)) (q (w 0x1f438286d90dfa 0x19400986e5014e 0x23f4365801b0cba 0x4c05c86ca8027) (w 0x13633c811d0037 0x14e37a812b0035 0x3a4019812702e5 0x4c02682230ad6)))) (q (q (q (w 0x94029801b058e 0x4e009804d00a6 0xac42ea87310691 0x4a00dc00b04fe) (w 0x73401c4025819e 0x1b3201cc21b04ce 0x124c01c404d849a 0xe644682f71192)) (q (w 0x14e09283e70c95 0xc94362405b84d6 0x19600286f300c7 0x7c04983910f2d) (w 0x7e249848705f6 0xc0c21087d31179 0x13cc25e83d507a6 0xcc17a815508ba))) (q (q (w 0x934361801f01d6 0x121c28f86b90926 0x1be200fc065097a 0x14c02d801f07ca) (w 0x4ac00fc0250026 0x6c0d988628067 0xcc00980250006 0x6e00f81c1003e)) (q (w 0x1b0a00fc2fd0c95 0x7c092840d05fa 0x2da012c139003f 0x2c16486e10072) (w 0x218c20680fd0aaa 0x7a012c025003e 0x103432a401f8256 0xc00d8025003e))))))) (q (q (q (q (q (q (w 0xe009889f0026 0x4e38280270135 0x1f8c376401b8006 0x141440f401f8006) (w 0x7c012c8bd0c46 0x1c1c01386e5072e 0x92019c0030dda 0x10cc3b04025886a)) (q (w 0x7fc2e94039860a 0x23bc01882bb1006 0x98407680ff086a 0x141c37e86d90b7a) (w 0x1bec23080c90e0e 0x1bb401386e5072e 0x5f41e340538006 0x10cc41986230a0a))) (q (q (w 0xe5c1fa80530986 0x1bb401384610dca 0x1bec06487070006 0x197400d86cb0066) (w 0x14c1f5814280a7 0xe5c01240538036 0x16e01386e5004b 0x1cfa019c0330df5)) (q (w 0x189c06180730292 0xc42ed87950b06 0x1c1c37e86d9003e 0x1bb41cb80a708de) (w 0x1b941f583f50006 0x1414082401f804e 0x130c21988330c46 0x1b941cb801f06be)))) (q (q (q (w 0x1bb4013848b08c2 0x14c01987070006 0x7e47e865d0036 0x235c0c2804b054d) (w 0x80c10788ef01fe 0x71c13081cb0c0e 0x16f4198815b0386 0xd9c0d285270d46)) (q (w 0x1c8430c84610916 0x1dac2c9859b0e26 0xec425685cf0b8a 0x1b9405383970f32) (w 0x197437e86d9004e 0x141c00f80030dda 0xc637d87070036 0x1b9405383970f31))) (q (q (w 0x1bb401884ab004e 0x141c00f865d0006 0x1712018c7070036 0x1b9405383b101b2) (w 0x1974018839d004e 0x7e00f80030dda 0x6c00f805b0cb9 0x7e38380030dda)) (q (w 0x4ea018c0c902cd 0x3fc07680d3018a 0x3ca019c63d0192 0xd72025c3cd03ce) (w 0x52a029c079096a 0x40c03a86db00ba 0xec0108157056e 0xd2c003805900a6))))) (q (q (q (q (w 0x118424582d505ea 0xaf42af80110222 0x19e406f81790686 0xa438283e907f2) (w 0x1bd4365801f0df6 0x1bb401386e50daa 0xb405940078006 0x5d401880d10416)) (q (w 0x58c0aa402d81be 0x36c02540318076 0xbd401885730842 0xb4230848b05aa) (w 0x173c2e285930e26 0x29c1cb80070762 0x441a180270dca 0x1b5437a855f02f2))) (q (q (w 0x1bb437d8029057a 0x1b2c00f865d0006 0x67441f82de800f 0x30c03983b3008a) (w 0x1d042fa80a501e6 0x174c2eb85930b06 0x36c210870f0bb6 0x37c1a18487043e)) (q (w 0xfac37a867902f2 0xe5c1f783f907ea 0x4c01386e5014e 0x197437e86d907d2) (w 0xc37680070d96 0x1abc0444011803e 0x15cc2a8851903be 0x3cc31e8421008e)))) (q (q (q (w 0xd0c06d81210e5e 0x1b5437a855f02f2 0xe5c1d885cf0b26 0x4401386e5014e) (w 0x1b2c003846f057a 0x7c32e80030dda 0x1a431e400791fa 0x2a410c814f0262)) (q (w 0x4601386e507de 0x4e09480770c79 0x1aa00fc4490ad2 0x19e400f802980be) (w 0x6c28f86cb0022 0x1a008c0070e4e 0x15ec383401f8496 0x17d40a3402d87de))) (q (q (w 0x1b9445586788063 0x1bb42a288ae8077 0x27c01840458dca 0x121c39785d30bae) (w 0xc37686fb0e1e 0xe34048403187de 0x219416a814b0042 0x1c401884610916)) (q (w 0x19b4072801700de 0x19e4094863d008a 0x1b941f7802d023e 0x1bb42148007004e) (w 0x1b4200bc01f0006 0x1b2c003801700ce 0x662008c0110036 0x1dac2f286190546)))))) (q (q (q (q (q (w 0x5e1f780e70b8e 0xea00fc01f0d95 0x1c32010c3ef07e6 0x149c3088721022e) (w 0x109c00d85070042 0x1c00186ed0e0e 0x8600f801101aa 0x5dc05781290455)) (q (w 0x12840468057007a 0x2041ec811f0cf2 0x4406a86cb000e 0x4a008c021003e) (w 0x147c22485690496 0x4400d82870cf2 0xda009c0070d96 0x92c04082bd0ffa))) (q (q (w 0x6c14386790026 0x4600886cb000e 0x4e283828d033d 0xca008c12b0021) (w 0x1c8445e86fb0236 0x1c1c08784350c22 0x1bb401386e500a2 0x1c07a86790006)) (q (w 0x199a00dc0070052 0x6c365800701ea 0x101c1c787108037 0x15041488190803f) (w 0x26a00fc01f005e 0x46c31e4021801a 0x19b403040298cf2 0x26c1328277017a)))) (q (q (q (w 0x1ff43788140805b 0x49c365824b1126 0xc631e80070052 0x4437a80030041) (w 0x10c37d4021800e 0xca419783030916 0x1ef43b583b505de 0x1b941cb80a907f2)) (q (w 0x843828287001a 0x6c37e86d90cf2 0xe4400186ed0e0e 0xc403380110dea) (w 0xb43824021800e 0x4a016c0070006 0x21c12586cb0562 0x6c010802d086a))) (q (q (w 0x19c00186ed0e0e 0xca2009c0070062 0xd440a58085007e 0x1c44017823106b2) (w 0x19c1c8801f0abe 0x7c08e86ca803f 0x1c33c8029035e 0x7e00980110dea)) (q (w 0x157c39b883b03b9 0xe2c20787108043 0x8a010c0210a82 0x19b2011c6f100fe) (w 0x77401180f7006a 0x22a011c0670722 0x1d417a8053031e 0x19c01188bb0a82))))) (q (q (q (q (w 0x7c01080310722 0x4437a80070036 0x5a432540078026 0x4e44f86588023) (w 0x1a00dc0090cbd 0x32c35c401f819e 0x8e00486568043 0xa600383e70351)) (q (w 0x38405b83e70d85 0x194a014c0070052 0x2fc003402d8676 0x1f62018c029005f) (w 0x1c00186c1058a 0xd605186ce8067 0xfa4367810b064d 0x7417b88e30686))) (q (q (w 0x1b1435d8493029a 0x28407886c7000a 0x1c1d683250022 0x140314011803e) (w 0x238c01a86be803b 0x841438493064a 0xa400380110066 0xfe416440118062)) (q (w 0x4b401140358152 0x6ec0ea4023800a 0x10340118287025a 0xc40088029000e) (w 0xd411e4023803e 0x440188023025a 0xc940034011800e 0x19a4006807a8047)))) (q (q (q (w 0x3600880290046 0x56406e80730c29 0xabc44f864102da 0x238c33e80c1053e) (w 0x3433783970926 0x9fc00f81eb090e 0x19dc01186690062 0x4433886750cd6)) (q (w 0x1c00280030052 0x460d086ee801b 0x8e20b82650269 0x1ae2014c007001a) (w 0x1c00f8029009a 0x1dc09b81888063 0x1afc11e8563049a 0x3401886e70dc2))) (q (q (w 0xc003801100a2 0xa6014801e8063 0xc201ac5a50269 0x8c00540378272) (w 0x7c0068037000e 0x2c014801a8017 0xc409c86e08017 0x1c00880510016)) (q (w 0x227c047401b8006 0x14400586e70036 0xbc00180070022 0x4dc00786328017) (w 0x86c20a827b04ce 0x147c1f382f7006a 0x1c006800b003e 0x2d409940118272)))))))) (q (q (q (q (q (w 0x147c01a841504f6 0x34005801f0022 0x8400383e7000e 0x3c02a4011800e) (w 0x86c20a827b04ce 0x2428f82f7006a 0x34003801f0022 0xd400f40098016)) (q (w 0x34004840b000e 0xc09286e88013 0x1dc090863a801f 0x1b0c12680250106) (w 0x3c09286f30dc2 0x2c0068007000a 0xc2400c40058012 0xa643b086210702))) (q (q (w 0xe4468809f0156 0x141c25e815d084e 0x192a007c3ef072e 0x3c0ea81b70176) (w 0x2411e801302de 0x2c0a28003005a 0x166c0274011800e 0x5c2e782790422)) (q (w 0x12b425588dd01ce 0xe64055809f090e 0xf1c26e8309028a 0x178c2f387130c02) (w 0xe0c21482a90896 0x32c03b871d0c56 0xe5c006889f0aba 0x4c00781d507de)))) (q (q (q (w 0xc0168009047a 0x5bc243800b028a 0x31c008868f000e 0x48c001c007000a) (w 0x1409580c6800b 0xc9435f40038006 0x160018009000e 0x1b3a004c0330005)) (q (w 0x741928025081a 0xc00380050016 0x1600380210012 0x6f40b740098246) (w 0x3c0f781d4801f 0x1c002801f0012 0xe001800b001a 0x6000817b00d9))) (q (q (w 0x16001826f004d 0x812003c003027d 0xc17040098006 0x3600182ea8017) (w 0x102007c003061d 0xc01540118006 0x5e00182388027 0xa4a00cc003048d)) (q (w 0xc024401b8006 0x7e0018094803b 0x1ae2001c0030029 0x7436540158032) (w 0xae400cc65d0006 0x1e240078118803b 0x1bb40098007001a 0x6400180090d96))))) (q (q (w 0x1b9401286fa8013 0x74224800104be 0x5c0028009078a 0x462000c0190006) (w 0x1c008800b0036 0x438386cb003e 0xa80190006 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h36 h44 h56 h58 h59 h60 h64 h91 h100 h108 h114 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612989 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1242 57),Z2359,Z3829⟩,⟨(R (R Z352 u69 69) u79 79),Z1516,(R Z2642 u123 123),Z3982⟩,⟨(R u15 Z619 15),(R u114 Z1758 114),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4158⟩,⟨Z990,(R u56 Z2025 56),Z3337,Z990⟩⟩,⟨⟨(R u65 Z65 65),Z1331,Z2382,Z3882⟩,⟨Z471,Z1543,(R u101 (R u85 Z2736 85) 101),(R Z4012 u60 60)⟩,⟨(R u16 (R u15 Z782 15) 16),(R u100 Z1848 100),Z3178,(R u16 (R u15 Z782 15) 16)⟩,⟨(R u85 Z1061 85),(R u121 Z2096 121),Z3524,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1421 91),Z2416,Z3918⟩,⟨Z500,(R u91 Z1592 91),(R u56 Z2813 56),Z4069⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,(R (R Z3234 u59 59) u64 64),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1128,(R Z2168 u122 122),Z3668,Z1128⟩⟩,⟨⟨(R u100 Z182 100),Z1439,(R u121 (R u114 Z2516 114) 121),Z3939⟩,⟨(R u91 Z541 91),(R u37 (R u1 Z1672 1) 37),(R u57 Z2924 57),Z4115⟩,⟨(R u114 Z927 114),(R u37 Z1959 37),Z3302,(R u114 Z927 114)⟩,⟨Z1182,(R u101 Z2311 101),Z3756,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 (R u91 Z1274 91) 121),Z2367,Z3835⟩,⟨(R Z404 u80 80),Z1527,(R u114 Z2675 114),Z3988⟩,⟨(R (R Z670 u69 69) u79 79),Z1785,(R u57 Z3111 57),Z4167⟩,⟨(R Z1013 u28 28),Z2046,Z3403,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1339 u122 122),(R u15 Z2389 15),Z3886⟩,⟨Z478,Z1551,Z2753,Z4016⟩,⟨(R u16 (R u15 Z786 15) 16),(R (R u100 Z1866 100) u108 108),(R (R Z3184 u58 58) u64 64),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u85 Z1069 85),(R u121 Z2109 121),Z3568,(R u85 Z1069 85)⟩⟩,⟨⟨Z149,(R u91 Z1425 91),Z2435,Z3923⟩,⟨Z504,(R u16 Z1609 16),Z2849,Z4074⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1911 37),Z3252,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1133 21),(R (R Z2193 u44 44) u59 59),Z3710,(R u21 Z1133 21)⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1481 85),(R (R u114 Z2591 114) u122 122),Z3946⟩,⟨(R u91 Z548 91),(R u101 (R u65 Z1698 65) 101),(R u57 Z2928 57),Z4124⟩,⟨Z936,(R u37 Z1972 37),(R Z3311 u120 120),Z936⟩,⟨(R u56 Z1195 56),Z2329,Z3762,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1305,Z2371,Z3873⟩,⟨(R u65 Z437 65),Z1533,Z2682,Z3996⟩,⟨(R Z719 u80 80),(R u100 Z1798 100),(R u121 Z3132 121),(R Z719 u80 80)⟩,⟨Z1036,(R u100 Z2055 100),Z3437,Z1036⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1375 91),(R u15 Z2398 15),Z3899⟩,⟨Z489,(R u15 Z1563 15),(R u114 Z2796 114),(R Z4031 u60 60)⟩,⟨(R u16 Z792 16),(R u37 (R Z1888 u5 5) 37),(R Z3205 u122 122),(R u16 Z792 16)⟩,⟨(R u85 Z1104 85),(R (R Z2140 u44 44) u58 58),Z3615,(R u85 Z1104 85)⟩⟩,⟨⟨Z172,(R u91 Z1429 91),(R Z2482 u108 108),Z3929⟩,⟨Z508,Z1641,(R Z2856 u120 120),Z4082⟩,⟨Z894,(R u101 Z1936 101),(R Z3262 u123 123),Z894⟩,⟨(R u85 Z1157 85),(R (R Z2217 u108 108) u123 123),Z3716,(R u85 Z1157 85)⟩⟩,⟨⟨Z285,(R u85 Z1493 85),(R Z2615 u59 59),Z3951⟩,⟨Z565,(R (R Z1735 u36 36) u50 50),(R u121 Z2941 121),Z4132⟩,⟨Z969,(R u101 Z1988 101),Z3318,Z969⟩,⟨Z1214,Z2342,Z3786,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1313 u58 58),Z2375,Z3878⟩,⟨(R u65 Z450 65),Z1539,(R u100 Z2693 100),Z4000⟩,⟨(R u16 (R u15 Z778 15) 16),Z1810,(R u121 Z3144 121),(R u16 (R u15 Z778 15) 16)⟩,⟨Z1040,(R u57 Z2070 57),Z3512,Z1040⟩⟩,⟨⟨(R u65 Z118 65),(R (R u91 Z1390 91) u123 123),Z2409,Z3908⟩,⟨Z496,Z1583,(R Z2803 u120 120),Z4049⟩,⟨(R u16 Z796 16),(R u101 Z1894 101),(R Z3210 u122 122),(R u16 Z796 16)⟩,⟨(R u85 Z1108 85),Z2152,Z3651,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1434,(R (R Z2486 u80 80) u108 108),Z3934⟩,⟨Z516,(R Z1656 u80 80),(R (R u56 Z2881 56) u64 64),(R Z4097 u60 60)⟩,⟨(R u114 Z922 114),(R u101 Z1940 101),Z3294,(R u114 Z922 114)⟩,⟨(R u85 Z1167 85),(R u37 Z2278 37),Z3722,(R u85 Z1167 85)⟩⟩,⟨⟨Z293,Z1507,Z2630,(R Z3958 u60 60)⟩,⟨(R (R Z614 u80 80) u108 108),(R u100 Z1753 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4140⟩,⟨(R u91 Z980 91),(R u101 Z1998 101),Z3327,(R u91 Z980 91)⟩,⟨Z1225,Z2348,Z3810,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1245 57),Z2361,Z3830⟩,⟨(R Z400 u80 80),Z1517,(R Z2644 u123 123),Z3983⟩,⟨Z650,Z1765,(R (R Z3104 u108 108) u122 122),Z4161⟩,⟨Z992,(R u56 Z2031 56),Z3339,Z992⟩⟩,⟨⟨(R u65 Z66 65),(R Z1336 u122 122),Z2385,Z3883⟩,⟨Z472,Z1544,(R u101 (R u85 Z2742 85) 101),Z4013⟩,⟨(R u16 (R u15 Z783 15) 16),(R u100 Z1854 100),(R (R Z3179 u58 58) u64 64),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u85 Z1062 85),(R u121 Z2100 121),Z3563,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1422 91),Z2420,Z3920⟩,⟨Z501,(R u91 Z1597 91),(R u56 Z2814 56),Z4070⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1907 37),(R (R Z3236 u59 59) u64 64),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1129,(R (R Z2169 u108 108) u122 122),Z3670,Z1129⟩⟩,⟨⟨(R u100 Z183 100),Z1440,(R u114 Z2586 114),Z3941⟩,⟨Z542,(R u37 (R u1 Z1677 1) 37),(R u57 Z2925 57),Z4119⟩,⟨(R u114 Z928 114),(R u37 Z1961 37),Z3303,(R u114 Z928 114)⟩,⟨Z1188,(R u101 Z2316 101),Z3758,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 (R u91 Z1277 91) 121),Z2368,Z3854⟩,⟨(R Z405 u80 80),Z1529,(R u114 (R u100 Z2676 100) 114),Z3990⟩,⟨Z671,(R Z1788 u36 36),(R u57 Z3112 57),Z671⟩,⟨(R Z1014 u28 28),(R u100 Z2048 100),Z3410,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1340 u122 122),(R u15 Z2392 15),Z3895⟩,⟨Z479,Z1553,(R u56 Z2767 56),Z4017⟩,⟨(R u16 (R u15 Z787 15) 16),(R (R u100 Z1868 100) u108 108),Z3187,(R u16 (R u15 Z787 15) 16)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2112,Z3569,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z155,(R u91 Z1426 91),(R (R Z2456 u44 44) u64 64),Z3925⟩,⟨Z505,(R (R Z1628 u28 28) u64 64),Z2850,(R Z4076 u60 60)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1913 37),(R Z3258 u123 123),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1140 21),(R (R Z2194 u44 44) u59 59),Z3712,(R u21 Z1140 21)⟩⟩,⟨⟨(R u100 Z187 100),(R u85 Z1482 85),(R (R u114 Z2592 114) u122 122),Z3947⟩,⟨(R u91 Z554 91),(R u101 (R u65 Z1703 65) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4128⟩,⟨Z943,(R u101 Z1985 101),(R Z3312 u120 120),Z943⟩,⟨(R u56 Z1200 56),Z2335,Z3763,(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1310 u28 28) u58 58),Z2372,Z3874⟩,⟨(R u65 Z441 65),Z1536,(R u114 (R u100 Z2687 100) 114),Z3997⟩,⟨(R Z721 u80 80),(R u100 Z1799 100),(R u121 Z3137 121),(R Z721 u80 80)⟩,⟨Z1037,(R Z2061 u120 120),Z3439,Z1037⟩⟩,⟨⟨(R u65 Z115 65),(R u91 Z1379 91),Z2399,Z3903⟩,⟨Z491,(R u15 Z1569 15),(R u114 Z2797 114),Z4035⟩,⟨(R u16 Z793 16),(R u101 Z1889 101),(R Z3206 u122 122),(R u16 Z793 16)⟩,⟨(R u85 Z1105 85),(R (R Z2141 u44 44) u58 58),Z3620,(R u85 Z1105 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u91 Z1430 91),(R (R Z2483 u80 80) u108 108),Z3930⟩,⟨Z511,Z1647,(R u56 Z2862 56),Z4084⟩,⟨Z897,(R u101 Z1937 101),(R Z3263 u123 123),Z897⟩,⟨(R u85 Z1158 85),(R (R Z2219 u108 108) u123 123),Z3718,(R u85 Z1158 85)⟩⟩,⟨⟨Z287,Z1496,(R Z2616 u59 59),Z3952⟩,⟨(R (R Z589 u28 28) u44 44),(R u100 Z1749 100),(R u121 Z2942 121),Z4134⟩,⟨(R u91 Z970 91),(R u101 Z1995 101),Z3321,(R u91 Z970 91)⟩,⟨Z1216,Z2345,Z3787,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1314 u28 28) u58 58),Z2376,Z3879⟩,⟨Z455,Z1540,(R u37 (R u21 Z2710 21) 37),Z4003⟩,⟨(R u16 (R u15 Z779 15) 16),Z1811,(R u121 Z3150 121),(R u16 (R u15 Z779 15) 16)⟩,⟨Z1041,(R u57 Z2074 57),Z3515,Z1041⟩⟩,⟨⟨(R u65 Z125 65),(R (R u91 Z1391 91) u123 123),Z2411,Z3909⟩,⟨Z497,(R u91 Z1584 91),Z2806,Z4065⟩,⟨(R u16 Z797 16),(R u101 Z1895 101),Z3211,(R u16 Z797 16)⟩,⟨(R u85 Z1109 85),(R (R Z2164 u108 108) u122 122),Z3661,(R u85 Z1109 85)⟩⟩,⟨⟨Z178,Z1436,(R (R Z2487 u80 80) u108 108),Z3935⟩,⟨(R u15 Z519 15),(R Z1657 u80 80),(R (R u56 Z2884 56) u64 64),(R Z4098 u60 60)⟩,⟨Z923,(R u101 Z1941 101),Z3296,Z923⟩,⟨(R u85 Z1168 85),(R u37 Z2285 37),Z3724,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1511,Z2636,Z3959⟩,⟨(R Z615 u108 108),(R u114 (R u100 Z1754 100) 114),(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4151 u60 60)⟩,⟨(R u91 Z982 91),(R u101 Z2000 101),Z3328,(R u91 Z982 91)⟩,⟨(R Z1230 u120 120),Z2353,Z3816,(R Z1230 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u91 Z1265 91) 121),Z2362,Z3832⟩,⟨(R Z401 u80 80),Z1518,Z2647,Z3984⟩,⟨Z651,Z1782,Z3105,(R Z4165 u60 60)⟩,⟨(R Z1010 u28 28),(R u100 Z2042 100),Z3341,(R Z1010 u28 28)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1337 u122 122),Z2387,Z3884⟩,⟨Z474,Z1545,(R u101 (R u85 Z2745 85) 101),Z4014⟩,⟨(R u16 (R u15 Z784 15) 16),(R u100 Z1860 100),(R (R Z3180 u58 58) u64 64),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u85 Z1064 85),(R u121 Z2102 121),Z3564,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1423 91),(R Z2432 u79 79),Z3921⟩,⟨Z502,(R Z1603 u79 79),(R u56 Z2815 56),Z4072⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1908 37),(R Z3237 u59 59),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1130 21),Z2170,Z3707,(R u21 Z1130 21)⟩⟩,⟨⟨Z184,Z1446,(R (R u114 Z2588 114) u122 122),Z3942⟩,⟨(R u91 Z546 91),(R u37 (R u1 Z1678 1) 37),(R u57 Z2926 57),(R Z4121 u60 60)⟩,⟨(R u114 Z929 114),(R u37 Z1969 37),Z3306,(R u114 Z929 114)⟩,⟨(R u56 Z1189 56),(R u101 Z2317 101),Z3759,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1288,Z2369,Z3861⟩,⟨Z429,Z1530,(R u114 Z2677 114),Z3992⟩,⟨Z715,(R u100 Z1796 100),(R u57 Z3117 57),Z715⟩,⟨(R Z1015 u28 28),(R u100 Z2050 100),Z3432,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R u91 Z1369 91),Z2394,Z3896⟩,⟨Z486,Z1557,(R u56 Z2768 56),Z4019⟩,⟨(R u16 Z789 16),(R (R u100 Z1869 100) u108 108),Z3198,(R u16 Z789 16)⟩,⟨Z1076,Z2117,Z3570,Z1076⟩⟩,⟨⟨Z158,(R u91 Z1427 91),Z2464,Z3926⟩,⟨Z506,Z1634,(R Z2853 u120 120),Z4077⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1933 101),(R Z3259 u123 123),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1144 21),(R (R Z2195 u44 44) u59 59),Z3713,(R u21 Z1144 21)⟩⟩,⟨⟨Z188,(R u85 Z1488 85),(R (R u114 Z2593 114) u122 122),Z3948⟩,⟨(R u91 Z558 91),(R u101 (R u65 Z1704 65) 101),(R u121 Z2939 121),(R Z4130 u60 60)⟩,⟨Z946,(R u101 Z1986 101),(R Z3314 u120 120),Z946⟩,⟨(R u56 Z1201 56),Z2336,Z3769,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1311 u28 28) u58 58),Z2373,Z3875⟩,⟨(R u65 Z443 65),Z1537,(R u114 Z2688 114),Z3998⟩,⟨(R Z723 u80 80),(R u100 Z1800 100),(R u121 Z3138 121),(R Z723 u80 80)⟩,⟨Z1038,Z2064,Z3508,Z1038⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1384 91),(R u15 Z2401 15),Z3905⟩,⟨Z492,(R u15 Z1573 15),(R u114 Z2798 114),Z4037⟩,⟨(R u16 Z794 16),(R u101 Z1890 101),(R Z3207 u122 122),(R u16 Z794 16)⟩,⟨(R u85 Z1106 85),(R Z2142 u58 58),Z3632,(R u85 Z1106 85)⟩⟩,⟨⟨Z175,Z1432,(R (R Z2484 u80 80) u108 108),Z3931⟩,⟨Z512,(R Z1653 u80 80),(R u56 Z2875 56),Z4085⟩,⟨Z920,(R u101 Z1938 101),Z3291,Z920⟩,⟨(R u85 Z1159 85),(R (R Z2220 u108 108) u123 123),Z3719,(R u85 Z1159 85)⟩⟩,⟨⟨Z288,Z1500,(R Z2619 u59 59),Z3954⟩,⟨(R Z612 u80 80),(R u114 (R u100 Z1750 100) 114),(R u121 Z2943 121),(R Z4138 u60 60)⟩,⟨(R u91 Z971 91),(R u101 Z1996 101),Z3322,(R u91 Z971 91)⟩,⟨Z1219,Z2346,Z3789,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1325,Z2379,Z3880⟩,⟨Z459,Z1541,(R u37 (R u21 Z2716 21) 37),Z4008⟩,⟨(R u16 (R u15 Z780 15) 16),Z1817,Z3155,(R u16 (R u15 Z780 15) 16)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),Z3517,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R u91 Z1392 91) u123 123),Z2413,(R Z3915 u60 60)⟩,⟨Z498,(R u91 Z1586 91),(R u56 Z2811 56),Z4066⟩,⟨Z830,(R u101 Z1898 101),(R (R Z3232 u59 59) u64 64),Z830⟩,⟨(R u85 Z1111 85),(R (R Z2166 u108 108) u122 122),Z3665,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1437,Z2488,(R Z3937 u60 60)⟩,⟨Z521,(R Z1658 u80 80),(R (R u56 Z2885 56) u64 64),Z4100⟩,⟨(R u114 Z924 114),Z1957,Z3297,(R u114 Z924 114)⟩,⟨(R u85 Z1170 85),(R u37 Z2287 37),Z3746,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1512,Z2639,Z3960⟩,⟨(R (R Z616 u80 80) u108 108),(R u114 Z1755 114),(R (R Z3100 u122 122) u123 123),(R Z4156 u60 60)⟩,⟨Z985,Z2011,Z3331,Z985⟩,⟨(R Z1231 u120 120),Z2356,Z3823,(R Z1231 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1271 121),Z2366,Z3833⟩,⟨(R Z403 u80 80),Z1519,(R u56 Z2654 56),Z3987⟩,⟨Z654,Z1784,(R u57 Z3106 57),(R Z4166 u60 60)⟩,⟨(R Z1011 u28 28),(R u100 Z2044 100),Z3351,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1338 u122 122),Z2388,Z3885⟩,⟨Z475,Z1546,(R u101 (R u85 Z2746 85) 101),Z4015⟩,⟨(R u16 (R u15 Z785 15) 16),(R (R u100 Z1865 100) u108 108),(R (R Z3181 u58 58) u64 64),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),Z3566,(R u85 Z1066 85)⟩⟩,⟨⟨Z141,(R u91 Z1424 91),(R Z2434 u79 79),Z3922⟩,⟨Z503,Z1606,Z2823,Z4073⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1910 37),Z3239,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1131 21),(R (R Z2191 u44 44) u59 59),Z3708,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z185 100),(R u85 Z1475 85),(R (R u114 Z2589 114) u122 122),Z3944⟩,⟨Z547,(R u101 (R u65 Z1692 65) 101),(R u57 Z2927 57),Z4122⟩,⟨Z930,(R u37 Z1970 37),Z3309,Z930⟩,⟨Z1194,(R u101 Z2320 101),Z3761,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1293,Z2370,Z3866⟩,⟨(R u65 Z434 65),Z1532,(R u100 Z2681 100),Z3995⟩,⟨(R Z718 u80 80),(R u100 Z1797 100),(R u57 Z3118 57),(R Z718 u80 80)⟩,⟨Z1018,Z2052,Z3433,Z1018⟩⟩,⟨⟨Z87,(R u91 Z1372 91),(R u15 Z2395 15),Z3898⟩,⟨Z488,Z1562,(R Z2778 u50 50),Z4021⟩,⟨(R u16 Z791 16),(R (R u100 Z1870 100) u108 108),Z3204,(R u16 Z791 16)⟩,⟨(R u85 Z1103 85),(R (R Z2138 u44 44) u58 58),Z3614,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z163 u36 36),(R u91 Z1428 91),Z2469,Z3927⟩,⟨Z507,Z1636,(R Z2855 u120 120),Z4078⟩,⟨Z883,(R u101 Z1934 101),(R Z3260 u123 123),Z883⟩,⟨(R u85 Z1156 85),(R Z2196 u59 59),Z3715,(R u85 Z1156 85)⟩⟩,⟨⟨Z284,(R u85 Z1490 85),Z2594,Z3950⟩,⟨(R Z560 u79 79),Z1712,(R u121 Z2940 121),Z4131⟩,⟨(R u91 Z967 91),(R u101 Z1987 101),Z3317,(R u91 Z967 91)⟩,⟨Z1213,Z2341,Z3784,Z1213⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1312 u28 28) u58 58),Z2374,Z3876⟩,⟨(R u65 Z447 65),Z1538,(R u114 (R u100 Z2689 100) 114),Z3999⟩,⟨(R u16 (R u15 Z730 15) 16),(R u100 Z1801 100),(R u121 Z3143 121),(R u16 (R u15 Z730 15) 16)⟩,⟨Z1039,(R u57 Z2067 57),Z3509,Z1039⟩⟩,⟨⟨(R u65 Z117 65),(R (R u91 Z1389 91) u123 123),(R u15 Z2402 15),Z3907⟩,⟨Z495,(R u91 Z1580 91),Z2799,(R Z4047 u60 60)⟩,⟨(R u16 Z795 16),(R u101 Z1891 101),(R Z3209 u122 122),(R u16 Z795 16)⟩,⟨(R u85 Z1107 85),Z2150,Z3645,(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 Z176 100),Z1433,(R Z2485 u80 80),Z3933⟩,⟨(R u15 Z513 15),(R Z1655 u80 80),(R (R u56 Z2880 56) u64 64),Z4086⟩,⟨Z921,(R u101 Z1939 101),Z3293,Z921⟩,⟨(R u85 Z1166 85),(R (R Z2221 u108 108) u123 123),Z3721,(R u85 Z1166 85)⟩⟩,⟨⟨Z291,Z1501,(R Z2620 u59 59),Z3955⟩,⟨(R (R Z613 u80 80) u108 108),(R u114 (R u100 Z1752 100) 114),(R u121 Z2944 121),Z4139⟩,⟨(R u91 Z979 91),(R u101 Z1997 101),Z3325,(R u91 Z979 91)⟩,⟨Z1222,Z2347,Z3791,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1328,Z2380,Z3881⟩,⟨Z469,Z1542,(R u37 (R u21 Z2719 21) 37),(R Z4011 u60 60)⟩,⟨(R u16 (R u15 Z781 15) 16),(R u100 Z1845 100),Z3158,(R u16 (R u15 Z781 15) 16)⟩,⟨(R u85 Z1060 85),(R u121 Z2093 121),Z3521,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u91 Z1393 91) u123 123),Z2414,Z3916⟩,⟨Z499,Z1588,(R u56 Z2812 56),Z4068⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R (R Z3233 u59 59) u64 64),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1112 85),(R (R Z2167 u108 108) u122 122),Z3666,(R u85 Z1112 85)⟩⟩,⟨⟨Z181,Z1438,(R Z2511 u50 50),Z3938⟩,⟨(R u15 Z530 15),(R u37 (R u1 Z1666 1) 37),(R u57 Z2923 57),Z4102⟩,⟨(R u114 Z925 114),Z1958,Z3300,(R u114 Z925 114)⟩,⟨(R u85 Z1171 85),(R u101 Z2310 101),Z3747,(R u85 Z1171 85)⟩⟩,⟨⟨Z333,Z1513,(R Z2641 u123 123),Z3981⟩,⟨(R (R Z617 u80 80) u108 108),(R u114 Z1757 114),(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z4157 u60 60)⟩,⟨Z989,(R u56 Z2019 56),Z3333,Z989⟩,⟨Z1235,Z2358,Z3826,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
