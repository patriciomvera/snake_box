import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2721055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966247473176) (lf 57349) (lf 57349)) (lf 3288703013) (lf 15906513101) (lf 62129856946257)) (node (node (lf 10268844169) (lf 13087703092) (lf 10268844169) (lf 10268844169)) (lf 11289668610479358230546) (lf 8117540287063797563540) (lf 2023639)) (node (node (lf 99516071190661) (lf 16913186902) (lf 99516071190661) (lf 99516071190661)) (lf 1135011022429913260) (lf 138553297944780) (lf 3187075)) (node (lf 106113677861009) (lf 13758931077) (lf 1108016365720846534) (lf 3350935))) (node (node (node (lf 1409359877) (lf 1376284) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 16040730831) (lf 1153054011731837136)) (node (node (lf 13892968591) (lf 12885688384) (lf 13892968591) (lf 13892968591)) (lf 99517816152213) (lf 135804653068487) (lf 17114816731)) (node (node (lf 17593863946260) (lf 139653278580836) (lf 17593863946260) (lf 17593863946260)) (lf 1564859) (lf 140202699579599) (lf 3293453)) (node (lf 125906229469349) (lf 15503909063) (lf 1958123) (lf 3342667))) (node (node (node (lf 1006706695) (lf 1376291) (lf 1006706695) (lf 1006706695)) (lf 12819226767) (lf 16174948559) (lf 2007251)) (node (node (lf 5570207763) (lf 15302418532) (lf 5570207763) (lf 5570207763)) (lf 4094124083) (lf 16711884953) (lf 69827243663423)) (node (node (lf 119859250946194) (lf 16913399920) (lf 119859250946194) (lf 119859250946194)) (lf 35738289045536) (lf 15504023779) (lf 3326245)) (node (lf 127004935774343) (lf 972891882010476680) (lf 139104127590605) (lf 3309933))) (node (node (node (lf 13745036271623) (lf 12886278208) (lf 13745036271623) (lf 13745036271623)) (lf 132503030849705) (lf 14295916691) (lf 16712114357)) (node (node (lf 15944596496389) (lf 14227865684) (lf 15944596496389) (lf 15944596496389)) (lf 35738221977645) (lf 9224371956933029675162) (lf 141304359002361)) (node (lf 122058542678158) (lf 565315) (lf 1062975421309026468) (lf 3260721)) (node (lf 385069) (lf 1925327) (lf 140203907735783) (lf 98965710602256)))) (node (node (node (node (lf 548871) (lf 116558433779736) (lf 548871) (lf 548871)) (lf 7315234853) (lf 14832738445) (lf 508967238281003088)) (node (node (lf 9887797121270329483268) (lf 125356405981236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532083) (lf 9003002018649834291348) (lf 140754200477940)) (node (node (lf 810731505810817156) (lf 876640) (lf 810731505810817156) (lf 810731505810817156)) (lf 69823350956079) (lf 69825498701915) (lf 3260675)) (node (lf 417827) (lf 125908377247941) (lf 1108016365720617126) (lf 3293509))) (node (node (node (lf 2483200005) (lf 1597468) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 16040845519) (lf 1153054011731607728)) (node (node (lf 44531361882121) (lf 15772155968) (lf 44531361882121) (lf 44531361882121)) (lf 1098981675319574692) (lf 1108004270019068102) (lf 139105067180221)) (node (node (lf 88520954912905) (lf 136354877866086) (lf 88520954912905) (lf 88520954912905)) (lf 17114325167) (lf 1144036915530088654) (lf 3178773)) (node (lf 125906229436549) (lf 127007486173319) (lf 62129722662989) (lf 3342673))) (node (node (node (lf 1543626759) (lf 1597475) (lf 1543626759) (lf 1543626759)) (lf 1450033) (lf 14027432081) (lf 2023635)) (node (node (lf 10403094675) (lf 1925187) (lf 10403094675) (lf 10403094675)) (lf 8254906427) (lf 6241869907) (lf 69827176546366)) (node (node (lf 51131384569877) (lf 17047715966) (lf 51131384569877) (lf 51131384569877)) (lf 141300197744829) (lf 59930162520101) (lf 3260711)) (node (lf 15503515783) (lf 118761216049288) (lf 9298240007368015970476) (lf 3309935))) (node (node (node (lf 92918464454791) (lf 14362673238) (lf 92918464454791) (lf 92918464454791)) (lf 97318390276241) (lf 1744981) (lf 16443547861)) (node (node (lf 46730922074117) (lf 15772319828) (lf 46730922074117) (lf 46730922074117)) (lf 11658630518499585654812) (lf 51133398294557) (lf 141304358969537)) (node (lf 35736342732825) (lf 1614019) (lf 1892455) (lf 3195187)) (node (lf 876591) (lf 1679437) (lf 140203907735727) (lf 117657408552976)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 5436465223) (lf 141303419363565)) (node (node (lf 112161729912964) (lf 131953475846196) (lf 112161729912964) (lf 112161729912964)) (lf 33538661834789) (lf 52232641372183) (lf 140754200461528)) (node (node (lf 954862087250813060) (lf 2064480) (lf 954862087250813060) (lf 954862087250813060)) (lf 12953575611) (lf 69825364451415) (lf 3350935)) (node (lf 55528357404677) (lf 56630687948871) (lf 66528037642343) (lf 3227975))) (node (node (node (lf 10000343173) (lf 15301640220) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 62128917192783) (lf 1007667)) (node (node (lf 114908697059465) (lf 139650862661696) (lf 114908697059465) (lf 114908697059465)) (lf 1098981675319459988) (lf 136903762043093) (lf 9445872513900345131228)) (node (node (lf 118757524668552) (lf 16108052592) (lf 118757524668552) (lf 118757524668552)) (lf 35738356260913) (lf 53332555735073) (lf 3227927)) (node (lf 1368103) (lf 14564253893) (lf 13429734148749316948012) (lf 3178845))) (node (node (node (lf 2582715319200744800263) (lf 15301640227) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 35737416605713) (lf 5839167571) (lf 2056371)) (node (node (lf 14161240211) (lf 16107724912) (lf 14161240211) (lf 14161240211)) (lf 12685107355) (lf 6376087579) (lf 141304358887615)) (node (lf 3394471143134332141580) (lf 141300197728417) (lf 486445941139456068) (lf 3195179)) (node (lf 97318121824393) (lf 745539) (lf 62129856897103) (lf 3219847))) (node (node (node (lf 11342520455) (lf 1376363) (lf 11342520455) (lf 11342520455)) (lf 106114751733905) (lf 46734747664404) (lf 16712130791)) (node (node (lf 46732801187861) (lf 139652204838996) (lf 46732801187861) (lf 46732801187861)) (lf 139100906021045) (lf 51132995575837) (lf 141304224686273)) (node (lf 53330676293661) (lf 1613893) (lf 61029808136231) (lf 3244349)) (node (lf 1433773) (lf 6241755205) (lf 131407143362735) (lf 15771762704)))) (node (node (node (node (lf 1597587) (lf 136349643374616) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 7449731143) (lf 141303419347153)) (node (node (lf 13892722831) (lf 12885450816) (lf 13892722831) (lf 13892722831)) (lf 32988906012692) (lf 51682885550102) (lf 13946306040904549089338)) (node (node (lf 1252047976952643590) (lf 15772450916) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 17114341567) (lf 12913288357382577635406) (lf 3293449)) (node (lf 99517413531813) (lf 12027736546106338197510) (lf 909419) (lf 3195211))) (node (node (node (lf 11074117765) (lf 16107044892) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 53331750395921) (lf 67076786634802)) (node (node (lf 7674638256168252850312) (lf 14362894422) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16510238886) (lf 136903762043033) (lf 9335178535360133824700)) (node (node (lf 1270064574820999186) (lf 2064619) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 292768064666468384) (lf 53332488618016) (lf 3277083)) (node (lf 96218610196615) (lf 14564335813) (lf 132507057823917) (lf 3318163))) (node (node (node (lf 13355835527) (lf 16643981347) (lf 13355835527) (lf 13355835527)) (lf 11215908654132681342992) (lf 5839151123) (lf 9224480056518695862450)) (node (node (lf 29138736029715) (lf 2064579) (lf 29138736029715) (lf 29138736029715)) (lf 1548349) (lf 14832853147) (lf 9445881521099733975230)) (node (lf 14966841499) (lf 9445602264933595480224) (lf 130307497681061) (lf 3326251)) (node (lf 792726454291169416) (lf 1794253) (lf 69826438291535) (lf 83572547584016))) (node (node (node (lf 92919001325701) (lf 2064552) (lf 92919001325701) (lf 92919001325701)) (lf 8855301943827497320592) (lf 121510330785941) (lf 17114783959)) (node (node (lf 83418980840616371454885892) (lf 14362173526) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 139100905971885) (lf 139103053766869) (lf 1157564759124345024)) (node (lf 53330676293649) (lf 11953868503918561476612) (lf 495453140528185382) (lf 3211583)) (node (lf 1925295) (lf 6241755149) (lf 8855513644349823500462) (lf 139647641436176))))) (node (node (node (node (node (lf 155653) (lf 105563317338136) (lf 155653) (lf 155653)) (lf 4094042157) (lf 14832738501) (lf 62129856946225)) (node (node (lf 11342585993) (lf 116560312827956) (lf 11342585993) (lf 11342585993)) (lf 1482931) (lf 9003002018649834406036) (lf 2039929)) (node (node (lf 117108257235077) (lf 139652339056726) (lf 117108257235077) (lf 117108257235077)) (lf 1135012671898681516) (lf 138553297895628) (lf 3195139)) (node (lf 105563922038928) (lf 15369674949) (lf 1108016365720846502) (lf 3178821))) (node (node (node (lf 2483101701) (lf 12080021532) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 14966972615) (lf 1153054011731837104)) (node (node (lf 927837190414786694) (lf 125357211287616) (lf 927837190414786694) (lf 927837190414786694)) (lf 103915996881045) (lf 9076798002144061571270) (lf 17114816699)) (node (node (lf 13745371906056) (lf 15435915366) (lf 13745371906056) (lf 13745371906056)) (lf 17114325179) (lf 14967038159) (lf 3326221)) (node (lf 125905424130181) (lf 14430036103) (lf 1925347) (lf 3178833))) (node (node (node (lf 1543577607) (lf 12080021539) (lf 1543577607) (lf 1543577607)) (lf 16040583343) (lf 14027448465) (lf 2007219)) (node (node (lf 1812127763) (lf 15435874371) (lf 1812127763) (lf 1812127763)) (lf 8254890043) (lf 1117012018962530456) (lf 69827243532351)) (node (node (lf 33537319477269) (lf 139654083887216) (lf 33537319477269) (lf 33537319477269)) (lf 35738154827808) (lf 1053968771944571074) (lf 3162407)) (node (lf 11745419399) (lf 114362498449544) (lf 139104127590573) (lf 3342701))) (node (node (node (lf 13745036271621) (lf 1376323) (lf 13745036271621) (lf 13745036271621)) (lf 106114751783057) (lf 14698602707) (lf 16980549861)) (node (node (lf 29139004497941) (lf 125358553464916) (lf 29139004497941) (lf 29139004497941)) (lf 35738221977629) (lf 1810525) (lf 141304359002353)) (node (lf 122058542629006) (lf 581699) (lf 1099004218327990436) (lf 3309873)) (node (lf 368675) (lf 1794243) (lf 132507192058063) (lf 105562780467216)))) (node (node (node (node (lf 286739) (lf 117657945423896) (lf 286739) (lf 286739)) (lf 7315365933) (lf 15906480269) (lf 508967238281003056)) (node (node (lf 95117487743109) (lf 126455917625396) (lf 95117487743109) (lf 95117487743109)) (lf 1466515) (lf 1761367) (lf 1153058410315284696)) (node (node (lf 954846693886673028) (lf 1925216) (lf 954846693886673028) (lf 954846693886673028)) (lf 1432179870104240174) (lf 53332690001999) (lf 3293443)) (node (lf 811043) (lf 125908377182341) (lf 9076870067985174806694) (lf 3342661))) (node (node (node (lf 4630683653) (lf 14227767324) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 16040714383) (lf 1153054011597390000)) (node (node (lf 44533509398537) (lf 131954281152576) (lf 44533509398537) (lf 44533509398537)) (lf 1098981675319574676) (lf 1108007568621101254) (lf 141304224653533)) (node (node (lf 87971199090824) (lf 16913317990) (lf 87971199090824) (lf 87971199090824)) (lf 2089151) (lf 53332690051153) (lf 3227925)) (node (lf 810742502202318980) (lf 127008023044231) (lf 62129722662957) (lf 3162451))) (node (node (node (lf 2617434119) (lf 14227767331) (lf 2617434119) (lf 2617434119)) (lf 35737416622097) (lf 16174948497) (lf 2023603)) (node (node (lf 12013707411) (lf 1597547) (lf 12013707411) (lf 12013707411)) (lf 4501284810151336230938) (lf 8255152219) (lf 69827176415294)) (node (lf 2213753419977885646860) (lf 106115691323553) (lf 55531981545509) (lf 3309863)) (node (lf 1035923583082487942) (lf 647245) (lf 9298226494919463764140) (lf 3342703))) (node (node (node (lf 9731907719) (lf 1376352) (lf 9731907719) (lf 9731907719)) (lf 132503030833321) (lf 51132995510293) (lf 16443547829)) (node (node (lf 46732801155093) (lf 131955623329876) (lf 46732801155093) (lf 46732801155093)) (lf 11658617006051033448476) (lf 53332555767885) (lf 141304358904001)) (node (lf 53328528777241) (lf 1630403) (lf 61029942616135) (lf 3227955)) (node (lf 483363) (lf 5436448837) (lf 132507191861423) (lf 9664462864)))) (node (node (node (node (lf 1597573) (lf 10201423896) (lf 1597573) (lf 1597573)) (lf 11879686285) (lf 6376005711) (lf 132507192107217)) (node (node (lf 1216014783430656015) (lf 136351522422836) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 29140480991253) (lf 51682885648454) (lf 2056315)) (node (node (lf 47830433718291) (lf 17046683744) (lf 47830433718291) (lf 47830433718291)) (lf 140200686117051) (lf 69825364418639) (lf 3178761)) (node (lf 55528894275589) (lf 56630687883271) (lf 66528037642341) (lf 3293511))) (node (node (node (lf 11074084997) (lf 15435874332) (lf 11074084997) (lf 11074084997)) (lf 4058562945784431820814) (lf 53331750412305) (lf 811091)) (node (node (lf 6493974569610265067656) (lf 14227767363) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12752142502) (lf 119311441764505) (lf 9445872513900345131196)) (node (node (lf 118757994471560) (lf 16643981419) (lf 118757994471560) (lf 118757994471560)) (lf 35738356260897) (lf 53332622934096) (lf 3277079)) (node (lf 1324083581831888902) (lf 14564335815) (lf 13429720636300764741676) (lf 3277149))) (node (node (node (lf 9597689991) (lf 15435874339) (lf 9597689991) (lf 9597689991)) (lf 62126769446957) (lf 6107603027) (lf 1859795)) (node (node (lf 945853788618653843) (lf 16643981379) (lf 945853788618653843) (lf 945853788618653843)) (lf 12819325083) (lf 4501428942933745877018) (lf 141304358756543)) (node (lf 3394471141484863324172) (lf 869299194305052832) (lf 486445941139456036) (lf 3244331)) (node (lf 97318121808009) (lf 12175328519692063703106) (lf 62129856897071) (lf 3277179))) (node (node (node (lf 84122371432581) (lf 1925288) (lf 84122371432581) (lf 84122371432581)) (lf 132504104607913) (lf 50583239688212) (lf 16712130775)) (node (node (lf 46732801122309) (lf 14362083414) (lf 46732801122309) (lf 46732801122309)) (lf 106115557138605) (lf 12839366271999406669900) (lf 141303956250817)) (node (lf 35736342700049) (lf 55531042086981) (lf 495453140528414790) (lf 3277117)) (node (lf 1532077) (lf 7315497029) (lf 140203773255855) (lf 131951059927056)))) (node (node (node (node (lf 106662426886276) (lf 16912678936) (lf 106662426886276) (lf 106662426886276)) (lf 12684992653) (lf 7449862223) (lf 141303419347121)) (node (node (lf 113811198713999) (lf 13087801408) (lf 113811198713999) (lf 113811198713999)) (lf 29140413874196) (lf 119311441748167) (lf 17114833147)) (node (node (lf 1253401) (lf 131956697071716) (lf 1253401) (lf 1253401)) (lf 12953575599) (lf 140202699612375) (lf 3326217)) (node (lf 95119098552453) (lf 14430101703) (lf 876643) (lf 3244363))) (node (node (node (lf 11074183301) (lf 16643981340) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 62128917192721) (lf 2023669)) (node (node (lf 7674638256168252833928) (lf 786499) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16510337190) (lf 16711885013) (lf 9445872510601273245884)) (node (node (lf 12550627475) (lf 17046683755) (lf 12550627475) (lf 12550627475)) (lf 35738289143856) (lf 1859683) (lf 3178789)) (node (lf 127005338443943) (lf 14027366537) (lf 139104396091597) (lf 3342687))) (node (node (node (lf 13356032135) (lf 2064419) (lf 13356032135) (lf 13356032135)) (lf 11216124826914795126800) (lf 102157552558725185994768402) (lf 16980582645)) (node (node (lf 46730922074131) (lf 17046683715) (lf 46730922074131) (lf 46730922074131)) (lf 35738222026805) (lf 14967070931) (lf 9445881521099197104318)) (node (lf 104464343318670) (lf 1153027620231053472) (lf 130307497435301) (lf 3178801)) (node (lf 92919873962120) (lf 1925325) (lf 69826438291503) (lf 9663905808))) (node (node (node (lf 10268778629) (lf 17047027838) (lf 10268778629) (lf 10268778629)) (lf 1466419) (lf 121510599237781) (lf 2089207)) (node (node (lf 99516071190675) (lf 15772336214) (lf 99516071190675) (lf 99516071190675)) (lf 864795044787683500) (lf 139103053717709) (lf 1157564758855909568)) (node (lf 10805780625) (lf 11953940561512599404548) (lf 495452590436827174) (lf 3277119)) (node (lf 1925307) (lf 3984911095072614285324) (lf 9372026984762365821102) (lf 10200776728))))) (node (node (node (node (node (lf 286725) (lf 10201096216) (lf 286725) (lf 286725)) (lf 7315267629) (lf 15906480325) (lf 62129856716849)) (node (node (lf 11342651529) (lf 117659824472116) (lf 11342651529) (lf 11342651529)) (lf 12550840499) (lf 9002984002601856041108) (lf 141303956283609)) (node (node (lf 117110136316053) (lf 15301640288) (lf 117110136316053) (lf 117110136316053)) (lf 1564735) (lf 1826911) (lf 3227907)) (node (lf 303139) (lf 14295801989) (lf 1071983720075411622) (lf 3227973))) (node (node (node (lf 4630585349) (lf 12885426204) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 16040714439) (lf 1085498367919390896)) (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 134702322458773) (lf 999917878962176198) (lf 16846119099)) (node (node (lf 17593863946248) (lf 15772467302) (lf 17593863946248) (lf 17593863946248)) (lf 17114325179) (lf 17114587351) (lf 3162383)) (node (lf 99517413499013) (lf 15503777927) (lf 2056427) (lf 3211601))) (node (node (node (lf 2617319431) (lf 12885426211) (lf 2617319431) (lf 2617319431)) (lf 16040452239) (lf 132505178595473) (lf 2056439)) (node (node (lf 3422740499) (lf 15436636262) (lf 3422740499) (lf 3422740499)) (lf 4228341811) (lf 1794139) (lf 69826438225983)) (node (node (lf 51129505521685) (lf 16913465464) (lf 51129505521685) (lf 51129505521685)) (lf 106115691421873) (lf 1876069) (lf 3211559)) (node (lf 15503581351) (lf 118760544960648) (lf 139104127393965) (lf 3211631))) (node (node (node (lf 1188959098322862084) (lf 1597608) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 132504104607919) (lf 14430134419) (lf 16980549845)) (node (node (lf 46731190542357) (lf 126458065109076) (lf 46731190542357) (lf 46731190542357)) (lf 35738221912093) (lf 53332555817045) (lf 141304359002305)) (node (lf 1318945) (lf 680003) (lf 9003074083391570215076) (lf 3326257)) (node (lf 876589) (lf 1925339) (lf 132507192058031) (lf 13087408144)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201333784) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3984766962290204639244) (lf 8707854109071898083468) (lf 508967238012370992)) (node (node (lf 112711552868493) (lf 12080472116) (lf 112711552868493) (lf 112711552868493)) (lf 12550824083) (lf 52232641470535) (lf 136905708437720)) (node (node (lf 954862087250813074) (lf 16107044960) (lf 954862087250813074) (lf 954862087250813074)) (lf 1432213954964701230) (lf 69825498701911) (lf 3318163)) (node (lf 1351717) (lf 8412670172895966150788) (lf 62129454243941) (lf 3162439))) (node (node (node (lf 4630814725) (lf 14362001436) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 8781650092566125265038) (lf 1007715)) (node (node (lf 44533509529617) (lf 136352327729216) (lf 44533509529617) (lf 44533509529617)) (lf 1098977826827436180) (lf 1108007568553951430) (lf 141304224653501)) (node (node (lf 972865490711117960) (lf 139653412798566) (lf 972865490711117960) (lf 972865490711117960)) (lf 17114325167) (lf 53332690051105) (lf 3277077)) (node (lf 1026915284316102788) (lf 8486466157489704943750) (lf 62129722466349) (lf 3227987))) (node (node (node (lf 4764917767) (lf 14362001443) (lf 4764917767) (lf 4764917767)) (lf 62126769446959) (lf 1080978823360118928) (lf 2056419)) (node (node (lf 14161191059) (lf 1925315) (lf 14161191059) (lf 14161191059)) (lf 12819341499) (lf 6376087635) (lf 69826371108926)) (node (lf 3394345040695296950284) (lf 141300197744817) (lf 57731139018789) (lf 3326247)) (node (lf 97318121824421) (lf 745549) (lf 1957999) (lf 3252619))) (node (node (node (lf 92919001325703) (lf 15302197348) (lf 92919001325703) (lf 92919001325703)) (lf 106114751766673) (lf 50583239802948) (lf 16443416757)) (node (node (lf 29139004465157) (lf 136353669906516) (lf 29139004465157) (lf 29139004465157)) (lf 106115557187765) (lf 53332555767837) (lf 141304224751857)) (node (lf 35736342732817) (lf 1728707) (lf 61029808365639) (lf 3277107)) (node (lf 876603) (lf 6241787981) (lf 140203773452495) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 15771828248) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 7449747535) (lf 132507192107185)) (node (node (lf 9731956871) (lf 16912908340) (lf 9731956871) (lf 9731956871)) (lf 33538661720085) (lf 51682885648406) (lf 8523833435)) (node (node (lf 47830433718279) (lf 126459138850916) (lf 47830433718279) (lf 47830433718279)) (lf 12953575599) (lf 12913153249393756520526) (lf 3211529)) (node (lf 10773132750418740527108) (lf 12027736550504854511682) (lf 1925227) (lf 3342663))) (node (node (node (lf 13221568645) (lf 876572) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 62127843434513) (lf 811059)) (node (node (lf 7674566190327676371080) (lf 14228676692) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 135252682358950) (lf 16711885015) (lf 9445872513900345000124)) (node (node (lf 972865490711117960) (lf 16644923512) (lf 972865490711117960) (lf 972865490711117960)) (lf 35738356162593) (lf 53332622934048) (lf 3293463)) (node (lf 1324114368627269666) (lf 14027382921) (lf 139104396091621) (lf 3342685))) (node (node (node (lf 11208302727) (lf 1925155) (lf 11208302727) (lf 11208302727)) (lf 62125695672337) (lf 5704933395) (lf 1859763)) (node (node (lf 1220629) (lf 16644595832) (lf 1220629) (lf 1220629)) (lf 16845889723) (lf 14967087323) (lf 9445881521099734106334)) (node (lf 12819112091) (lf 1153027620231151792) (lf 468429893160960036) (lf 3260715)) (node (lf 792726454291169416) (lf 1695949) (lf 69826572574799) (lf 3309947))) (node (node (node (lf 92918464454789) (lf 16107503728) (lf 92918464454789) (lf 92918464454789)) (lf 132503030800529) (lf 121510599237843) (lf 2040055)) (node (node (lf 83417800140907063963435012) (lf 125358687682646) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 139101174472885) (lf 12839366271999406604316) (lf 1157564759124410608)) (node (lf 53328528744465) (lf 46734412128261) (lf 495453140528414758) (lf 3309885)) (node (lf 1925293) (lf 5167947789) (lf 9372026984762366017742) (lf 136349106503696)))) (node (node (node (node (lf 1089541) (lf 139648178307096) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 14027448519) (lf 132507057660081)) (node (node (lf 11745222791) (lf 116561118134336) (lf 11745222791) (lf 11745222791)) (lf 270245118056103956) (lf 122610110881991) (lf 16980599003)) (node (node (lf 18143619768341) (lf 136354743648356) (lf 18143619768341) (lf 18143619768341)) (lf 140200686117039) (lf 14967070935) (lf 3178765)) (node (lf 125905692598437) (lf 15503843527) (lf 1007723) (lf 3260747))) (node (node (node (lf 13221666949) (lf 2064412) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 12396644407632502292496) (lf 2056437)) (node (node (lf 1204243) (lf 1597536) (lf 1204243) (lf 1204243)) (lf 135252682358950) (lf 14564368537) (lf 2089087)) (node (node (lf 14698111123) (lf 17047576702) (lf 14698111123) (lf 14698111123)) (lf 35738289143840) (lf 6913040483) (lf 3227941)) (node (lf 11342766215) (lf 14564237449) (lf 139104396091565) (lf 3162467))) (node (node (node (lf 891803995215036551) (lf 17046683683) (lf 891803995215036551) (lf 891803995215036551)) (lf 106114751783081) (lf 14430150867) (lf 16712114405)) (node (node (lf 29139004465171) (lf 17047249022) (lf 29139004465171) (lf 29139004465171)) (lf 35738222026781) (lf 14967070875) (lf 9445881518900173848766)) (node (lf 122056529363086) (lf 1153027620096835744) (lf 1099008066820260036) (lf 3211569)) (node (lf 96768366002312) (lf 1695939) (lf 110620845065368920025317422) (lf 9663963152))) (node (node (node (lf 11342520453) (lf 105565196386356) (lf 11342520453) (lf 11342520453)) (lf 3959857203) (lf 121510330671253) (lf 16577781975)) (node (node (lf 117108257235091) (lf 131955757547606) (lf 117108257235091) (lf 117108257235091)) (lf 1135012671898730676) (lf 121510666338508) (lf 1157563659344281792)) (node (lf 12953329817) (lf 14295867589) (lf 131407143526567) (lf 3309887)) (node (lf 128655344124076) (lf 14027432133) (lf 9372022478413690945710) (lf 10200834072))))) (node (node (node (node (node (lf 155655) (lf 13087473688) (lf 155655) (lf 155655)) (lf 4094009381) (lf 15906611405) (lf 62129722499121)) (node (node (lf 9887652997286160605188) (lf 12080382004) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12148170899) (lf 9003002017000365523092) (lf 1153058410315284696)) (node (node (lf 117110136283269) (lf 15435874400) (lf 117110136283269) (lf 117110136283269)) (lf 69823350956091) (lf 53332690034775) (lf 3252619)) (node (lf 319523) (lf 15369543813) (lf 1108012517094375590) (lf 3260741))) (node (node (node (lf 4630618117) (lf 548892) (lf 4630618117) (lf 4630618117)) (lf 3288719375) (lf 13893165199) (lf 9445818464107209818288)) (node (node (lf 26939175837705) (lf 12885778496) (lf 26939175837705) (lf 26939175837705)) (lf 846776247694688404) (lf 1108007568621101266) (lf 141304224768221)) (node (node (lf 17593863929864) (lf 131956831289446) (lf 17593863929864) (lf 17593863929864)) (lf 1564847) (lf 17114587343) (lf 3211535)) (node (lf 125906229502117) (lf 127008023109831) (lf 1941613) (lf 3260753))) (node (node (node (lf 4764803079) (lf 548899) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 16174948557) (lf 2023651)) (node (node (lf 5570224147) (lf 876611) (lf 5570224147) (lf 5570224147)) (lf 4228341787) (lf 6376104027) (lf 69827176546398)) (node (node (lf 51131384602653) (lf 139654620758136) (lf 51131384602653) (lf 51131384602653)) (lf 106115691421857) (lf 59930162520133) (lf 3227943)) (node (lf 127005338427527) (lf 118761216065672) (lf 8855504637150434525356) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 14228455508) (lf 84122371432583) (lf 84122371432583)) (lf 106114751766697) (lf 8043744303020015894674) (lf 16980549813)) (node (node (lf 29138736029701) (lf 14227955796) (lf 29138736029701) (lf 29138736029701)) (lf 33538661785629) (lf 53332555816989) (lf 141304358969585)) (node (lf 18143888220177) (lf 811075) (lf 1099008066820014244) (lf 3162419)) (node (lf 483375) (lf 1053962173398220994) (lf 140203907735759) (lf 116557896908816)))) (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 1695823) (lf 508966138500743216)) (node (node (lf 94567664820356) (lf 15772057652) (lf 94567664820356) (lf 94567664820356)) (lf 1482805) (lf 47834326425623) (lf 140754200477912)) (node (node (lf 954862087049461892) (lf 16643981408) (lf 954862087049461892) (lf 954862087049461892)) (lf 12953575611) (lf 69825498701903) (lf 3326211)) (node (lf 55528894341157) (lf 1630279) (lf 66527500755045) (lf 3211591))) (node (node (node (lf 9463472261) (lf 786460) (lf 9463472261) (lf 9463472261)) (lf 4228243471) (lf 1712209) (lf 1007699)) (node (node (lf 2951623176328392572936) (lf 16913006656) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 9002857884217955877012) (lf 14564384981) (lf 139104127525053)) (node (node (lf 118757994471572) (lf 16107044971) (lf 118757994471572) (lf 118757994471572)) (lf 1581121) (lf 53332689952801) (lf 3211543)) (node (lf 1026919682631049348) (lf 14027382981) (lf 13429734148749317144652) (lf 3277139))) (node (node (node (lf 4765048839) (lf 786467) (lf 4765048839) (lf 4765048839)) (lf 62125695688721) (lf 1728595) (lf 2056403)) (node (node (lf 12013756563) (lf 16107044931) (lf 12013756563) (lf 12013756563)) (lf 12685107379) (lf 8255168603) (lf 141304358887647)) (node (lf 3394471143134332141588) (lf 141300197728433) (lf 59930162274341) (lf 3162411)) (node (lf 92919941079177) (lf 745551) (lf 69826572574823) (lf 3187075))) (node (node (node (lf 10268778631) (lf 15436415078) (lf 10268778631) (lf 10268778631)) (lf 132504104607917) (lf 50583239802900) (lf 17114800375)) (node (node (lf 46731190509573) (lf 16913170516) (lf 46731190509573) (lf 46731190509573)) (lf 139101174472891) (lf 53332555702301) (lf 141304224751809)) (node (lf 53328528777233) (lf 1859779) (lf 56631493189671) (lf 3309875)) (node (lf 10994736881380318609442) (lf 7315529805) (lf 140203773452463) (lf 9664552976)))) (node (node (node (node (lf 1597575) (lf 131951596797976) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 6375989319) (lf 132507191877809)) (node (node (lf 11745239183) (lf 139650057355316) (lf 11745239183) (lf 11745239183)) (lf 32988906012708) (lf 47834259308566) (lf 8523833403)) (node (node (lf 1252013892092182534) (lf 15301697636) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 1581247) (lf 12913288357932669026382) (lf 3227913)) (node (lf 10773348923200854310916) (lf 12027664488512300269574) (lf 893035) (lf 3162443))) (node (node (node (lf 10000375941) (lf 1925148) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 62128917192781) (lf 679987)) (node (node (lf 7674638256168252850316) (lf 14362001475) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16510337202) (lf 14564384921) (lf 9445872513899808129212)) (node (node (lf 1269787) (lf 2064491) (lf 1269787) (lf 1269787)) (lf 35738221944865) (lf 53332622835744) (lf 3326231)) (node (lf 11745435815) (lf 14564253833) (lf 132507057823949) (lf 3211615))) (node (node (node (lf 13355786375) (lf 16107044899) (lf 13355786375) (lf 13355786375)) (lf 62126769446929) (lf 6107619411) (lf 1728691)) (node (node (lf 15944596496403) (lf 2064451) (lf 15944596496403) (lf 15944596496403)) (lf 9224227824150620029082) (lf 16846135515) (lf 9445881521099734106302)) (node (lf 14966841505) (lf 1153027620231151776) (lf 486445941139210276) (lf 3309867)) (node (lf 96768366002340) (lf 1679555) (lf 69826572574767) (lf 3342715))) (node (node (node (lf 9731907717) (lf 16644374648) (lf 9731907717) (lf 9731907717)) (lf 132504104607889) (lf 119311307530389) (lf 17114783975)) (node (node (lf 83418980732527781374738436) (lf 126458199326806) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 139101174472877) (lf 12839352759550854397980) (lf 1157564759124410560)) (node (lf 53330676293657) (lf 55531042021381) (lf 468430992672604198) (lf 3326269)) (node (lf 1532079) (lf 7315628109) (lf 9372026984762366017710) (lf 16912613392)))) (node (node (node (node (lf 872488965) (lf 286748) (lf 872488965) (lf 872488965)) (lf 15906218125) (lf 14966989007) (lf 141303419117745)) (node (node (lf 13892706439) (lf 117660629778496) (lf 13892706439) (lf 13892706439)) (lf 32988905898004) (lf 122609976631495) (lf 16980598971)) (node (node (lf 18143619751945) (lf 16913301604) (lf 18143619751945) (lf 18143619751945)) (lf 17114341567) (lf 17114587355) (lf 3195149)) (node (lf 99517145063557) (lf 13893165191) (lf 1941739) (lf 3293515))) (node (node (node (lf 13221798021) (lf 17046683676) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 12396716465226540220432) (lf 2007267)) (node (node (lf 1543675923) (lf 15301640259) (lf 1543675923) (lf 1543675923)) (lf 4228358203) (lf 136903762026649) (lf 69827243663455)) (node (node (lf 14698373275) (lf 136355548954736) (lf 14698373275) (lf 14698373275)) (lf 292768064666468384) (lf 106993846205060452603936802) (lf 3309861)) (node (lf 15503532199) (lf 118761216065732) (lf 132507057627309) (lf 3178861))) (node (node (node (lf 1122313) (lf 12080971828) (lf 1122313) (lf 1122313)) (lf 97318524493969) (lf 14698586323) (lf 16712114389)) (node (node (lf 46732801122323) (lf 117661971955796) (lf 46732801122323) (lf 46732801122323)) (lf 33539064504349) (lf 14698569883) (lf 9408965512754617893054)) (node (lf 122058542678170) (lf 1597507) (lf 1099008066820260004) (lf 3244337)) (node (lf 96768365985928) (lf 1794255) (lf 110621361578709332567638062) (lf 11275468816))) (node (node (node (lf 92919001391241) (lf 12080144436) (lf 92919001391241) (lf 92919001391241)) (lf 3557187603) (lf 9003002018649834406084) (lf 2023655)) (node (node (lf 117110136283283) (lf 136353804124246) (lf 117110136283283) (lf 117110136283283)) (lf 1135012671898730668) (lf 138553297944788) (lf 3162371)) (node (lf 12953329809) (lf 15369609413) (lf 131407143297191) (lf 3326271)) (node (lf 1417261) (lf 14832771277) (lf 1974385) (lf 11275534360))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x124a34cc59d0d31 0x20ea4a5c3910a16 0x192c15d494d85c6 0x190c15842b38566) (w 0xa0c15b42a7854e 0x253e22884948577 0xc4e189831d03f9 0x1ada4a8c62f0d95)) (q (w 0xa6235bc6bb0c7a 0x148425146bb81d6 0x3ac09049538cf2 0x158431f856692ab) (w 0x1c0439d81968ac3 0x28a2b3c00d0dfe 0x19542c140a3848a 0x173c36449578c96))) (q (q (w 0x192432786d492b3 0x257631b849492b7 0x120624486410901 0x1226332869b0d61) (w 0x129a4afc45108dd 0x192425549618cf2 0xe1424244a5894a 0x38c14c4963820e)) (q (w 0x1d224b2c63705c6 0x16d444447498f8e 0x25124b3c891112a 0x22824b4c6610cce) (w 0x25b6488896b8dde 0x7f24b7c6450d61 0x4ca18dc3110636 0x14f42b9497182fa)))) (q (q (q (w 0x224c25d888292e7 0x130425e88ec92eb 0x206425d880892ef 0x1304487497992ee) (w 0x12f4441497b901a 0x1a6c37286b492fb 0x2606082848292ff 0x260e37486e1115d)) (q (w 0x260c4a486ef1161 0x1a4431d868e9307 0x1a463e887988d1f 0x25fa4c2c69b0d69) (w 0x124a4c3c2f50cce 0x1b84347498988a2 0x263625e88e09317 0x22824c7c5910c19))) (q (q (w 0xc7c36c499192e2 0x265631984929327 0x25144a386e51159 0xcac15949979306) (w 0xada4cdc1bf1333 0x15724cec67b0656 0x12f444e499f8b6a 0x19f40df85869343)) (q (w 0x227c43088a50742 0x26961d085869347 0x22c24d3c681056d 0xe8425449a9933a) (w 0x26b631786c69357 0x11c24d7c37d08fd 0x6640ef49b188a2 0x1a6c35949b384ce))))) (q (q (q (q (w 0x26de141899c936b 0x19e429283a30955 0x260633689808957 0x6640d0891903f9) (w 0x26ee1d184a49373 0x24124dec69f05ad 0x1cbc08b49bf8b1e 0x208c082882a9383)) (q (w 0x271632582aa9387 0xd724e3c26703f9 0x169c35c49c984e6 0x1b1c18649cb89c6) (w 0x217a4e6c63104fa 0x22524e7c867020a 0x1a324e8c6610cb6 0x27564e889d38cea))) (q (q (w 0x1cd24ebc5b50d6d 0x1944359470d8e1a 0x199447647358c86 0x199444149d98cb6) (w 0x225c08288f093b7 0x276e33389da93bb 0x277e448810511d5 0xf4c3ab87b90f3d)) (q (w 0x17a40fe49e183de 0xbdc4f2c5a113c7 0x196c44949e785de 0x6f415c49e98cce) (w 0x3fc14382aa93d7 0x27be139835493db 0x1a3a4f8c3a30035 0xc1415b49f38dde)))) (q (q (q (w 0x27de17a86b493eb 0xc7c1ad49f98cce 0xb6435a49fb82fa 0x1c443ac49fd89c6) (w 0x1904254475983de 0x280633d82b693ff 0xc5c501c1bd0565 0x281e14582b6940b)) (q (w 0x7f2504c1bd00b9 0x1f343984a0b8d3e 0x28362e786cc8e63 0x129a507c2830555) (w 0xff41e34a1182ae 0x1c4439b4a13878a 0x7f250ac1170e6f 0x235400d4a17841e))) (q (q (w 0x12dc26088fe91ab 0x286e1d184a89433 0x287640b8593101d 0x6a50fc50d0a6d) (w 0x6dc1594a218516 0xc8e19181fc9447 0x289633786e10d11 0x27c2513c317056d)) (q (w 0x195c25449f186d6 0x28ae34a86ca9453 0x28b632486570571 0xce2517c69d09c1) (w 0x19ec15c433985c6 0x28ce31b84709463 0x7723abc75703dd 0x10942fe4a358382)))))) (q (q (q (q (q (w 0xe9451082b8946f 0x18aa510c1bf0cfe 0x125251cc5bd04d6 0x1a0415c4a3b92a2) (w 0x28fe13981dc947b 0x4b2520c65f0d19 0x6fc4344a438102 0x10bc02f83c8948b)) (q (w 0x29260df8866948f 0x14a2525c4050b91 0xe0c2b1452989ba 0x293e17187fa949b) (w 0x197c528c4bb0d19 0x295631b829894a7 0x294632f867114a1 0x17741e986910f89))) (q (q (w 0x1a6c36a4a578612 0x296e3e6870494b3 0x77a52ec00d0ea6 0x17262e482150432) (w 0x297e17882f903f9 0xf4c0068a5b0f35 0x298632886de94b7 0xab2531c7cd0f35)) (q (w 0x14342494a658506 0x29a60bc853894cf 0x157a535c5c10ab9 0x1a7c32c4a6d8b82) (w 0x1c443874a6f851a 0x85430d8a4a8e1f 0x6842af81df0ac6 0x11b431985508e23)))) (q (q (q (w 0xc8410b81fc9497 0xa0c15d82ad0556 0x29ce144865894e3 0x29d623683710ab9) (w 0x1fea53bc28903f9 0x3c42374a7982e2 0x29f63fd8a7b89da 0xa6a53fc6610d11)) (q (w 0x19c43444a81831a 0x2a1632d86889507 0x1882543c1770a69 0x1b5a544c629042a) (w 0x12ec3434a8b8656 0x188454485ca8d0f 0x2a3635181fc8b97 0x208a547c43b0a6d))) (q (q (w 0x10bc29c4a9181ca 0x1c1c382800c9527 0x1c1e21d85388e0b 0x19742ae4a9582ea) (w 0xa6c31b846e952f 0x2a6e1d088689533 0xd0254ec7590f95 0x29dc15b4a9f8492)) (q (w 0xa0c1544aa1838a 0x2a9616a86589547 0x7ba553c1bb03f9 0x18c414c4a5d94ba) (w 0x1d4e3a981ee9553 0x1542555c1bf10f5 0x1e6c1e94aad8c5a 0x2abe17681fc8f37))))) (q (q (q (q (w 0x2ac648f86e11241 0x11ca537c46514dd 0x39441c4ab389da 0x2ade01d82aa956b) (w 0xa6a55cc2170555 0x3ac5484abb81d6 0x2af62e1855e9523 0x209255fc37108e1)) (q (w 0x1b2a560c17702d6 0x1bfc0064ac38c62 0x6fc43c46ff8e02 0x2b16276846e8e03) (w 0x20f2563c16b1079 0x13b429a4ac981ca 0x2b3628689889597 0x2a32567c5050a69))) (q (q (w 0x62455d4a8d8b4a 0x5fc1a94ad1830a 0x2b56072882495a7 0xb5a56bc4ed1049) (w 0x299c5554ad98512 0x1c04370838f08a2 0xd0430285389557 0x2b760728ac495b7)) (q (w 0x29161d08aab1489 0x1b1a555c69b0dad 0x29143444adf8c62 0x1c06380865b0ce2) (w 0x208a522ca7b1049 0xc1c54e4ae1958a 0x1b1c36582310bba 0x2b8e1c58562953b)))) (q (q (q (w 0xada572c32b0dbd 0x39c0934ae78c86 0x1c063808a4895d3 0x21ea524c27b056d) (w 0x1962575c8690a1a 0x1b7a576c4610516 0x29443804aef864a 0x2bc6260868c8e03)) (q (w 0x13b44af4af38ce2 0x12fc5204af581e2 0x2be60bd813295ef 0x1eda57dc45d094d) (w 0x1464348c3d30d22 0x2bbe3518aee95fb 0x2bfe0bc81710fb5 0x2092580ca7b1071))) (q (q (w 0x29844ce4b0395ea 0x19843464a618656 0x2c1e0b88822960b 0xbfa557c2f3155d) (w 0x7cc1814b09842e 0x3c441f42fd85fa 0x2c2e2d3860a8607 0x4c4586c0d50531)) (q (w 0x18a42008622961f 0x197c258868c9623 0x2c5625188849627 0x125c58bc6330ae5) (w 0xd5c1318aae9633 0x170c1894b1b86b6 0x1a6c17a86b306ae 0x194410782a8963b))))))) (q (q (q (q (q (q (w 0x2e258fc2150d66 0x173c3634b21812e 0x2ade55b8aa29647 0x11942544b258506) (w 0x2aba594c681164f 0x15d2595c2f51272 0x6b41544b2d8a7a 0xae2597c1f3050a)) (q (w 0x10942fd4b3180b6 0x17642ed89e09667 0x2cde2a08582966b 0xadc59cc23b0395) (w 0x2ce259dc657145a 0x12a415c82b71662 0x2cf62e78b2c9673 0xc6a59fc62d0ae5))) (q (q (w 0x2d061ab835d04de 0x4ba5a1c38f0b15 0x1a325a2c1330062 0xb345844b478cba) (w 0xd6a584c2ad0556 0xbcc557831b046a 0xd74136831a9693 0x25c1234b4b86ae)) (q (w 0x2abc5a4831b04c6 0xad2123cb4b05e6 0xc6415a4b49838a 0xdc42aa4b4d8cf6) (w 0x2d462da86b2969f 0x2d4e47585cf11c9 0x161a50bc237142d 0xa1450b4b5580ae)))) (q (q (q (w 0xac61ae82ab0562 0x2c825abc1050909 0x19541544b59869e 0x19dc2c34b5b8c7e) (w 0x18fc32a82ac96bb 0x1c3e387800c96bf 0x5825b0c1c90571 0xca41914b63812e)) (q (w 0x2d9611f82b48647 0x19ec34d83290dae 0xaec11d82b896cf 0x1a7c0fe8b698506) (w 0x19fc5a44b6b8c8a 0x2dbe33f82ba96db 0xab25b8c3a5078d 0xc141594ab99572))) (q (q (w 0x1b345bac1b116e7 0x2de62e7860a96ef 0xad25bdc5cd0dbd 0x8f40b04b7d860a) (w 0xaca11ec3270566 0xc8c15d4b7f846a 0x2e0e29e85769703 0x29c25c2c6930d71)) (q (w 0x19ec5c04a7196d2 0xc6433d82ba9703 0xa0c5b38a5e970f 0x2e2e54686d69713) (w 0xab424283830359 0x2e3e0668658971b 0x2e462db837f0ab9 0x2e4e17b82ef03f9))))) (q (q (q (q (w 0x2e565c982391555 0xd6a5cbc6510dad 0xaca5bfc31516fe 0x17a45464b99862e) (w 0x1e125cdc6dd0db2 0xdec531c3d314c6 0x1ac43268564973b 0x7f419286d8973f)) (q (w 0x167c3594ba1951a 0xd5c15582b10ca2 0x191436e42b185ea 0x10ac05146db8db6) (w 0x17f62d085fc8147 0xeb22fac5a10be9 0x16842fc43ad86d6 0x17de2d085f68bf3))) (q (q (w 0x119a2a1c36f0a85 0xda41c6446786da 0x17ee2d085fa871b 0x28da2e3c59f0b8d) (w 0x198455146dd8b42 0x2e8e33a82ba946f 0x29fa532c66114c9 0x19cc5894ba58cea)) (q (w 0x2cce2d08b329627 0x16ca2d7c5970b5d 0x165c2d845b38b2e 0x6ce0c381b28b63) (w 0xa020dac1870369 0xd9422d42818312 0xdee1b0837a88b7 0xe521cbc363072d)))) (q (q (q (w 0xd8c1cc439586c6 0x6560c281948733 0xde22efc5990bbd 0x16642ee437986c2) (w 0x14fe2cd853e8bbb 0x28d20cbc185032d 0x198c5364a3580e2 0x29363348a4c94db)) (q (w 0x2b8a55ec6631579 0x19d45734ae38cd2 0x2d5e3368b5695cf 0x2c7a5cfc663173d) (w 0x19fc5504b1f85f2 0x17262cf85c89543 0x2cf25d3c17f1695 0x192459d4b3d8b1a))) (q (q (w 0x28861b58a209677 0x2cd25cac34f1729 0x5fc1234b358b32 0x1c463308710848f) (w 0x159a58ec6631639 0x1c2c0064567830a 0x1c0e381800c8e17 0x7ba006c7090019)) (q (w 0x1d440f747098e9e 0x7be3aa81ee8e9f 0xa023a8c76b0501 0x1da414047558eda) (w 0x1dae3b782808ed3 0xf4a140c7670501 0x1e641e947678f2e 0x1dbe3ce83d28edb)))))) (q (q (q (q (q (w 0xf4a3cbc79f07a5 0x1eb422d43d38f42 0x1e763d7845a8f33 0x14fa22dc7ab08b5) (w 0x1f4c34c453f8f7a 0x1e863eb86988f3f 0x1c9234cc7d50d31 0x1f3c3a147258f9e)) (q (w 0x1e363e7878c8e87 0xa02384c7cf0e11 0x1f3c3b342818f9e 0x116e3e7845a8ecf) (w 0x1c7a29fc7cf0a7d 0x1f44381471f8fa2 0x1d3e3e8874e8e07 0x1db23b4c7d10ed1))) (q (q (w 0x1f3438b476d8fa2 0x1cae3e6872a8e2f 0x1d1a39ec7cd0e79 0x1f343c247478f9a) (w 0x1e463e687908f0b 0x1e623a8c7cd0ea1 0x1f1c3c347998f9a 0x1d863e387608f0f)) (q (w 0x323d3c7c70f4d 0x1f1c0f7400d8f8e 0x1dbe3e3876e83df 0x1c8238cc7b90e31) (w 0x1ee43c447218f72 0x1e4e3dc87928f13 0x1e5a385c7b90e15 0x1e043bf47978f72)))) (q (q (q (w 0x1d063c087408eff 0x1c6a3a6c7810e99 0x1e043bb471b8f02 0x1c8e3c087228eef) (w 0x6a3b2c7810ec9 0xf7400d4781919a 0xdb61b6801a87bb 0x6a1b4c3690035)) (q (w 0x232c00d47ab9092 0xd7e1af801a8f5b 0x6a1b5c36b0035 0xf5c00d436f86de) (w 0xf8e1f1801a87af 0x6a3d7c8650035 0x22d400d47b99182 0x1f1e44d801a8f7b))) (q (q (w 0x6a3e6c8d90035 0x234400d47cf91ba 0x1f4e45c801a8fa3 0x6a3eac8c50035) (w 0x22f400d47d7900e 0x2126440801a900f 0x6a3f2c7e50035 0x641f3401b9052)) (q (w 0x4e00983e68033 0x2c9200bc01707cd 0x62c29f43e78cc2 0x20a63338b1e8a7f) (w 0x2e52432caa10565 0x1b9458e4345868a 0x226e3408b389103 0x20f245ac6350535))))) (q (q (q (q (w 0x9f452e48b985c6 0xcc0d648bd84fe 0x2352460c2ad1572 0x24d400980170032) (w 0x232e1718342918b 0x6fc466c67f0b0d 0x173c5bb8b2c91a3 0x237610e86b491b3)) (q (w 0x83c0d74a5d8b8e 0x2a860e08a3503b6 0x1a8c55c82ff0555 0xa1c1564b1d8ca2) (w 0xc8c5004b1f8342 0x3f408187ae964b 0x22442e7888a9673 0x2e5612b834096ef))) (q (q (w 0x22225d4c19f0559 0x250a5d5c8910b26 0x25025d6c9210b26 0x2c725d7c91f0b26) (w 0x164c475463d8c7a 0x164c4934b1d91c6 0x6f41b64bb18b1e 0x29743584bb3945a)) (q (w 0x2ed60df858294bb 0x2e4c1a2831d06b5 0x2ede18a835a868b 0xd141ab4bb984c6) (w 0x2eee2578484868b 0x2cbc142803b0551 0x20a411b81fd165f 0xac6158835d06ae)))) (q (q (q (w 0x296a5dec78306f1 0x11ca5dfc45508a6 0x171a5e0c4ed01ca 0xaa45e1c4070432) (w 0x191432586b30d6a 0x2f1e5198298978b 0x1adc35a82151415 0x2f2634d86d89417)) (q (w 0xac617a86670561 0xaac01d82190359 0x1adc35a86510552 0xa1459782aa9797) (w 0x9b413181fc965f 0x28ae2848a2a979b 0x2f3e218843707a5 0x2f3c5e8c6950d8d))) (q (q (w 0x2f562d4860897a7 0x2f425ebc64f0951 0x272c3074bd18a12 0x3439949cb8a72) (w 0x1f042d94bd98232 0xa0c5134bdb8f2e 0x11b25efc68117bb 0x142429a4be189ca)) (q (w 0x2f225f2c4e517c7 0x2f225f3c6790a4a 0x1a7c35a4be98cf2 0x2fb604c80b697d7) (w 0x2fbe17581ef0ee5 0x1b94292831f17d1 0x1cb6006872c97e3 0x155a5f1c4e717c5)))))))) (q (q (q (q (q (q (q (w 0x12bc2414bf386e2 0x2fde1cf83c097eb 0x23124a9c39b12a5 0x26d435a840709f2) (w 0x13ec4d74bf98d36 0x148c28e88c4935f 0x26bc34084a717f7 0x15ca5fec45d095e)) (q (w 0x300629e8bff8b9e 0x4c00b80190f8d 0x4c00b87ce9807 0x1b945e44c05927a) (w 0x3026271846e980f 0xd62605c5a70c11 0x1a5c1854c0d863e 0xc5c1a94c0f8efe))) (q (q (w 0x304e21b85389823 0x6140c5855310a1 0x305e06a8482982b 0x129260cc2bf0d91) (w 0x19e436f4c1b8a46 0x258e3368962983b 0x307e11282290d91 0x30861b2836108d9)) (q (w 0x308e11282290d99 0x49a612c6e51369 0xcac5f44c2781aa 0x1efc2d84c298dc6) (w 0x814615c5970ece 0x30be384875a985b 0x10fc3d1c7670f45 0x19f41d084a29863)))) (q (q (q (w 0x30d610285b09867 0xac1bc870f0f15 0x12bc2534c3786c2 0x1b8c52c4c3988ba) (w 0x30f61958bc89877 0x2fa261fc59b0aa5 0x1d443a94c418dc6 0x8fc52f4751858a)) (q (w 0x1cb407c4c438b42 0x1cb6026857681f3 0x311611482231659 0x2efa623c53d0aa5) (w 0x3084237847306e6 0x105c20d85729893 0x313617a883c9897 0x313e33382f5141d))) (q (q (w 0x1b62396c04b0e59 0x1a6c19586790a4a 0x1d7a628c8af1162 0xfac1bc475f8e0a) (w 0x31561f78c3498a7 0x154262bc5251291 0xbd45514c598a7a 0x2e1c4a44c5b8cce)) (q (w 0xf3421f4b8798b6 0xc641aa443f879e 0xfc41fb855698bb 0x36c06b84f698bf) (w 0x1e6c3b787050f66 0x318e18586c898c3 0xc6a5fac45d17e9 0x194435a4c658b7a))))) (q (q (q (q (w 0xfdc6164c67855e 0x30d43ac87c298d3 0x16643634c358b2e 0x1a5c3654c6b8b3a) (w 0x1b944554c6d860e 0x1bc44a14c6f8dc6 0x2522638cc6f1162 0x31c44a088af0dd6)) (q (w 0x31ce1fb855098e3 0x20e2633c66718cd 0xe842c04c758dc6 0x1cb263cc5e118ef) (w 0x169c3584c7b8a7a 0x14dc20a86c698fb 0x165c61f4c7f8a1e 0x32062a48638987f))) (q (q (w 0x1ee2641c03f06d1 0x31c2374c8581fe 0x5c3dc4c8781b6 0x11b2644c0130032) (w 0x12bc4d54c8b87d6 0x1a0415d4c8d88ba 0x324608387cc991f 0x324e33c85e10b11)) (q (w 0x300a64ac3050d95 0xfbc5254c039152 0x166c2a84c9787d6 0x1a5c3644c998b2e) (w 0xbe42de89b49937 0x1b8c4c24c9d8cce 0xdaa64fc667130b 0x31943154ca18032)))) (q (q (q (w 0x7142c14c6586b2 0x1b8c64e4ca38bca 0x4c00b87d2994b 0xd52653c8fb0032) (w 0x1dec1864ca9862e 0x3fc55c8b8c9957 0x2e364b1866d050e 0x1b6250dc6811435)) (q (w 0x1a6c3718c9d0646 0x32be63689e0995b 0x32c637583131735 0x9bc13283131715) (w 0x1f242ee4b8b8dd6 0x32d60bf83589967 0x9dc225817f18c9 0x11746194c658de2))) (q (q (w 0xe3c2524c33895e 0x160411f81fc996f 0x16f4326869f0b0e 0xf1a65cc6b70d6a) (w 0x111c4624cbb8742 0xf7c2804cbd8882 0x330634f86b2997f 0x1622661c4130a69)) (q (w 0x5c6414cc58bca 0x33261968b9a998f 0x332e28785090f2d 0x333628785090f35) (w 0x30125f0c45317c1 0x26d2602c93d0032 0x138c29a4ccf8dc2 0x2c6c1218aae99a3)))))) (q (q (q (q (q (w 0x91e0bf8ba7048e 0x9be137826503f9 0x12b258dcc9d0625 0x194c2c34c9d871e) (w 0x41c00d4cd3895a 0xe6c1d18ca099ab 0x6400b87d09943 0xfac2a84cd79262)) (q (w 0x336e07f836a99b3 0xf2266ec45d12c5 0x148c2514cdf8702 0xe341e24ce18736) (w 0x3fc66a4ce39426 0x150e2d1854299ab 0x33961e38035077d 0x1212673c38d077d))) (q (q (w 0x90c2fc4ce981fe 0xe0422483c099d7 0x11941b64ced80ee 0x16ec27d848899df) (w 0x33ce04b80b699e3 0x33d62f4832d0dad 0x17ea5a4c3271691 0x31141a04cf78842)) (q (w 0x33ee61088b299f3 0x14da67ec18d03b1 0x13c1cb4c4b9896 0x330e661853899ff) (w 0x762617cc2f04b5 0x10442b94d0180be 0x312e6258415882a 0x2da681c27b0c71)))) (q (q (q (w 0xd0a682c0b9005e 0x6dc15a4d0784a2 0xe840df8c929a13 0x342e28d84a29927) (w 0x31e2686c2090329 0x3a42394c798cf2 0x12e43454d0f86ee 0xf6427f4d118ce6)) (q (w 0xbd415544ff8a06 0x3439981168a07 0x345625d868e9a27 0x2dc05c802f0121) (w 0x345e0b88aca805f 0x24268cc5f90dad 0x2e410980370812 0x108c1d64037816a))) (q (q (w 0x84e03787ae8123 0x1026097813301f6 0x4d268dc3a11651 0x2aaa68ec07b0202) (w 0x16d43584d1f8cf6 0xc6433d83449a43 0x2e4c1378bb6868b 0x2d825a0cb4105de)) (q (w 0x17845c54b618cfe 0xb440a04b8b8cee 0x2d5602a8b5485a3 0x2082691c5b70c55) (w 0x164c43a4d2581e2 0x18546124d2790da 0x2aac2f48b9306aa 0x34ae02d82b29a53))))) (q (q (q (q (w 0xd120e1c1c30565 0x1b945554d2d8dca 0x2d063788b409a5f 0x1a2a698c0730269) (w 0x1a3a345c65b0dda 0x1bc1b64d338dce 0x34de0338af89a6b 0xf0a69ccb5f0ac5)) (q (w 0x1e0c1bd4d3b885e 0x28c36f4d3d8dfe 0x350655c81ac9a7f 0x21bc6a1c59110e9) (w 0x351e2e186b89a8b 0x10642eb869713c1 0x352624986cd0d96 0x160a69fc6511a7d))) (q (q (w 0x1a22380c5810e02 0x90c5b24d4b8dce 0x41c07f87ae96cb 0x353e37686889a9b) (w 0x7142f78b971699 0x354e124860a9aa3 0xd526aac0eb08dd 0x1bbc5424d57842a)) (q (w 0x356622e847e950b 0xd4a6adc4b50d19 0x2baa6aec17f179a 0x16342a94d5f97be) (w 0x13342374d618a7a 0x3ac2384d63898e 0x209a6b2c36106ca 0xd841b2847101ca)))) (q (q (q (w 0x35a62a086589acf 0x35ae23f803d0905 0x4826b6c16b0a71 0x35c60b58d6f81c6) (w 0x209a6b9c1770241 0x143468b4d7589da 0x27de37789f69aef 0x11c26bcc5e90db5)) (q (w 0x209a6bdc36106ca 0x33ea6bdcd7b01e2 0x22fa67dc8b31aea 0x7bc3cf4d758706) (w 0x35f61ce85808f3f 0xa9a6bfc6770bda 0x178436a4d818342 0xd8c5334d838cee))) (q (q (w 0x19f463b4d8586ca 0x362604288629b0f 0x362e00c801306bd 0x3c46c6c2e30531) (w 0x36461c184849b1f 0x6aa58fc66b163d 0x9cc4fd4d938432 0x2140984d958dd6)) (q (w 0x26ae33e89aa9b2f 0x230a2adc55b090d 0xe841e24d999706 0x367629386da9b37) (w 0x33946734d9f8bce 0x1a6c17b86b299cf 0x11c26d0c5c30cc6 0x15045264da381ca))))))) (q (q (q (q (q (q (w 0x369e6b388049b4b 0xcf26b3cd671165 0x1a6c67a4da985c6 0x36b60be83569b57) (w 0x290a258c4b1094d 0x2b3446d4a4382f6 0x5ec03f812a9b5f 0x63412481d89b63)) (q (w 0x36d66c481309b67 0x12c6339845d0961 0x356a6dbc6730d19 0x16d42af4db98ce6) (w 0x36f632d88d69b77 0x1b626dfc9891165 0x1572675c6d519d6 0x11745dd4dc18706))) (q (q (w 0x36463348d909777 0x12bc4d7c665135d 0x5d45474dc388ba 0x371e18d83529b8b) (w 0x26ea6e4c4410791 0xe941e24dcb8a46 0x34863318d209b9b 0xe942a081c116b9)) (q (w 0x36fe0828dbe96bb 0x120a6e7c2730c55 0xe0c2404c27984e 0x5c6c54dd1820a) (w 0x33062da8cc09b17 0x36426c5c8c91b15 0x15042b14dd388c2 0x2d463318b509bab)))) (q (q (q (w 0x16226ebcd7b1165 0xd7a6ecc67d0742 0xd8c2494ddb81fa 0x36f43464ddd86ca) (w 0x376e0818dda9b7b 0x1a3a6efc0851181 0x11043144de18dda 0x188a2f5c5eb1bc7)) (q (w 0x379e3158de58842 0x36aa395c72b0ee1 0x211c61747718dc6 0xb6419e4c2f918e) (w 0x49c52385389b57 0x11041c183be948f 0x5c419e4de98736 0x374625e8dd09bd7))) (q (q (w 0x129a6acc3831ab1 0x4ca6f6c4630a3a 0x1a0425382b702ae 0xe8c1af828b08ca) (w 0x129a6c4cd89078a 0x2acc4594def88c6 0x4c406a8103104e 0xd846c4807b1176)) (q (w 0x3626329855c9567 0x1542b1803306bd 0xacc32186550516 0x364c2ae4df1856e) (w 0x364e32086530ac6 0x4c42b180d51501 0x37c413d86430caa 0x236c33d832b133a))))) (q (q (q (q (w 0x22dc1b2836314ce 0x26dc46d4a819566 0x36fc1564df18a1a 0x19ac6f888630342) (w 0xd8c540887f0506 0x2a0645d8ab3116e 0x374a559c1bf03b5 0x1bc0994dbf81fa)) (q (w 0x2d1e33a8b469ba7 0x37c6464832310c9 0x67415c86430ac5 0x150433f81bf1be2) (w 0x6fc4314df390c6 0x361425b88b69beb 0x22ec6f988db1502 0x37de34082bc9be7))) (q (q (w 0x1a6c2da86e30d61 0x8b42ef4df98cc6 0x37f633d8ae49bf7 0x14142e68dff8d36) (w 0x15cc46b88db1c03 0xd941b18a670926 0x18442ae4e0386ce 0x190c32a86d90dbe)) (q (w 0x19ec195899d0ca2 0x299c24988db0a0a 0x1644467836506c6 0x12dc45d88b71c06) (w 0x37ce6f988c31502 0x234a701c1b10aed 0x2a065408df30982 0x36f26f9c65b0d19)))) (q (q (q (w 0x29026dec6750982 0x6fc6cc4a418cea 0x26644318d998362 0x234c2c98a6711b6) (w 0x22fc1b283631b7a 0x17845304dbd9502 0x19fc282850d11b6 0xd941b188c30926)) (q (w 0x6c44cc4a61919e 0xd8c5338b8311b6 0x2984702c58f06ca 0x1a3c3738dae94c3) (w 0xd8c57b88b30982 0x196c6a74daf8cea 0x29846d788d29a9f 0x2a0445f8dbd119e))) (q (q (w 0x190c042889a94c3 0x26ac6ed84850262 0x22dc22e84b31436 0x3546da4a8194c2) (w 0x22cc1b0836508e2 0x163c6fa88c29b5f 0x2a0425b8dae9b6b 0xf22530ca61116e)) (q (w 0x195c15b4a81810a 0x298653088ba9b5f 0xab26dec1bf0571 0x4c26edc1050cda) (w 0x2bda6fac035007a 0xd8c6cc4e078cea 0x382632a82b89b33 0xa6257dc68115f5)))))) (q (q (q (q (q (w 0x36641594e0b84f6 0x29841c188bf10c6 0xdf46c54d998656 0x1174253851d0a46) (w 0x236c53388b70d02 0x29841b283631b32 0x26d26c5c4bd1176 0x28842c34d579aae)) (q (w 0xae446188630caa 0xe1445f8db50b1e 0x298457b88d30706 0x163c6ba4d999b16) (w 0x19d433f88d31186 0x29866c58a611b32 0x35d6141866b0559 0x4ca530ca6119f5))) (q (q (w 0x377c0984cfb810a 0x298653088ba9b17 0x2ffe1b3836317fd 0x158c2ae82191be1) (w 0x8843cf4d998a82 0xa5c0fe82c305c2 0x232413d82890c72 0xd9c463884706ca)) (q (w 0x63410c8a0107a2 0xf4646d85630aba 0x17343cfc1b10af5 0x193432a86df057a) (w 0xf4433d836706c6 0xe0c1958d991186 0x124c2828a6711b6 0x19a445b836306ca)))) (q (q (q (w 0x20146b288b31176 0x232c41343d194c2 0xd7c0cd81d90492 0x17bc1d283b703fa) (w 0xa2414589570b0e 0x236c19582bd0caa 0x6fc45d817714ce 0xd8c1b288c90cfe)) (q (w 0x209e4318a61100a 0x18e408e82c90679 0x1d3c16d827d0532 0x8b40c781b30e8a) (w 0x163c5c185730aaa 0xf4445f88271186 0x211c1b28363092e 0xd9c1b08009118e))) (q (q (w 0x2645b8a61100a 0x267446d850d1175 0x22dc1b283630926 0x26004887f0506) (w 0xb5a1e8c2830571 0x12bc00448278276 0x211e0d08d748013 0x22cc6b2ca611b4d)) (q (w 0x68c1af40098012 0x281432a828b149a 0x299c46d83171402 0x22ec431836506c6) (w 0x2444c84af116e 0x2653088051ace 0x299c461899b11b5 0x12bc45b88bb1c0a))))) (q (q (q (q (w 0x22fc6b288b310c6 0x261b283630012 0xefc67284050719 0x4c00c87bc917f) (w 0x33ba6b3c8e9002e 0x19f425284a70756 0x366611c85fa99df 0x369e0d082850551)) (q (w 0x271a566c3911599 0x9840ee49c784ba 0x19fc15a4db58376 0x37c62608df29bbf) (w 0xe326f9c451092d 0x1602702c03d08fa 0x131c1e94e0d8cee 0x19f46464e0f87ee))) (q (q (w 0x29ce33f8a72991b 0x38462f086770b11 0x6ca709c03f0355 0x38562b98577045a) (w 0x1c3a70bc54111a1 0x1f5a70cc0df01e6 0x205400980170032 0x297c6a381fc9c37)) (q (w 0x5026a3c3270642 0xc8c68f4e1d85a6 0x387e16681fc9a3f 0x388635a86b1043a) (w 0x335e498801319ad 0x356245ec8bd0531 0x118c6854d598cd2 0x38740ae4d0b8cf2)))) (q (q (q (w 0x388e25e81349c3b 0x2040954e25810a 0x9fc0168d129c4f 0x344e2358299053e) (w 0x1d40cd826903b1 0x91421585f880eb 0x38a620883988857 0x214234cc7970d31)) (q (w 0x38ae2c78841108e 0x150c5c7c2d5171d 0x6f40df81fd0f56 0x198414188550332) (w 0x19d415c88410cea 0x297c15482ab07ce 0xa0c3308855064e 0x38b40d088409c5b))) (q (q (w 0x21541938a5f0552 0x38b65d186610506 0xcf2717c21103a9 0xc546844e31860a) (w 0x38b6716885a9c67 0x2ea271ac0d512bd 0x33725d4c66d020e 0x19fc5a44cdd895e)) (q (w 0x76c1908a169693 0x6f403682b303ba 0x215407d81010f56 0x10bc50f884e9c6f) (w 0x21409583c302ca 0x15542bb8371071e 0x21740c58185030e 0x38ac340884d0cf6))))))))) (q (q (q (q (q (q (q (q (w 0x211c428867f10a6 0x287e71688591c6e 0xa9c0ef82111c3d 0x387e42a819f00f2) (w 0x844715c08503bd 0x199c55782cd05fe 0x2da442a82ad054e 0x38de50f82830576)) (q (w 0xb4c538864101a5 0x1eac71b819903fa 0xaec5b488551c3e 0x287c14182b9037a) (w 0x3ec08087aa85a7 0x287c15c81bd05a6 0x150c55242d38506 0xa940cc81a103fa))) (q (q (w 0x199c42d42a590aa 0x5a402f8126943f 0x2abc108884503be 0xc840fe8a1f0552) (w 0x2154066881f054a 0x2da406a82d30ffa 0xa0c15c81bf0576 0x84450f8ab6854b)) (q (w 0xc40ef832103fa 0x6f415287ab033e 0x215415c8b690576 0x5a409042a58506) (w 0x14340ba85369c3f 0x10bc22587dd109e 0x173c42b82730c4a 0x30542ba85a70b9a)))) (q (q (q (w 0x21442c7818b030e 0x1ff471688590342 0x213433d885d05a6 0xa9433f88530d02) (w 0x62e18a8a22830f 0x21540c382a9155e 0x61e152863b0506 0x9243eec05f03bd)) (q (w 0x207c0b48343024e 0x211416987fd01aa 0x18ec15482d9030e 0x75a0c3c283054a) (w 0xc9c15942d3846e 0x3243d54851836e 0xc8415982d7037a 0xa8c0cc885103fa))) (q (q (w 0xa9432281870076 0x216a0c3c28310aa 0xaac428885514be 0x61e0c38283143e) (w 0xa9636f85050929 0x21023d5c1c5166d 0x26b424a4187830e 0x215e0d38abc90a7)) (q (w 0x216622e84af1b21 0x26b62f086771555 0x138c2d382d90d71 0x5e429c860f0686) (w 0x31da50fc2570876 0x138c2994aaf8a82 0x30563b7879c966f 0x29fa63bc5051645))))) (q (q (q (q (w 0x6ec66246e98dd2 0x2e362308b8c8377 0x369a662c17d1b8d 0x49a6e3c66b05da) (w 0x1b40954e2d82ce 0x38e62e686089c6f 0x121a71dc67514a5 0x207a71ec6690706)) (q (w 0x179c6f14e3f81c6 0x7041d285869bc7 0x207c17182969c83 0x614078829a9c87) (w 0x207c0c388430312 0x391e042812a9c8b 0xa6a609c4eb1825 0x61c42181850312))) (q (q (w 0x392e33a86889c93 0xa7a726c67515e1 0x394616c8e4f81aa 0x61c42182e3103d) (w 0x394e2f48b92903f 0x3da12fc25f1641 0x2c00282e90e56 0xd12002c1eb03c6)) (q (w 0x14d4286885d02fa 0x211400281490286 0x39143fe8855103e 0x62414b829b10b6) (w 0x213c0c38843030a 0x61c72188428017 0x14d207bc189030a 0x50c42e81e38a1a)))) (q (q (q (w 0x211400286e50292 0x18e2002ce4510b6 0xfb427b41498d2a 0xa5c07b800483d7) (w 0x624005884f1c92 0x160c38843030a 0x3922005c50d150d 0x140c388431c7e)) (q (w 0x10443178a66800b 0x19fc3d540f798fe 0x19ec18c8d2e830b 0xd1625a868e8313) (w 0x356a395c38f0789 0x2b4442547ab8cba 0x211625b89aa903f 0x1ff2425c3a11c2d))) (q (q (w 0x213425b84af103e 0x365c0c38843000a 0x1471f87fc800b 0x39240c3884301aa) (w 0x298440240059082 0x14fe1b3853e830f 0x333a3fec4031c09 0x181c62a48058cb6)) (q (w 0x21063728da0903f 0x3562421c6e31359 0x12f46df484d895e 0x1ba633786e8909f) (w 0x2e0a42ac4b71a35 0x163c596485b8b1e 0x26b62c78c7a90bb 0x356a380c6710e01)))))) (q (q (q (q (q (w 0x198c6604a618ce2 0x27de33089f695a3 0x37a24f5c68113d5 0x165c7074b21895e) (w 0x31563358da69707 0x30024e2c63b1389 0x1a6c31e4c018b1a 0x311e2c78c468c7b)) (q (w 0x2a825fec66517f9 0x18ec5e24aa1801e 0x2fe63328bf8978b 0x32b25edc59717b5) (w 0x199c5e54cad8cf6 0x2c6e3758b1a9797 0x32fa660c67f1aa1 0x1b946944cbf87aa))) (q (q (w 0x4340088110999f 0x161432385888023 0x4460388aa0821b 0x33022c2c3ed192d) (w 0xf467145898652 0x20c3fa4aa1878a 0x1c446a4c9790ee 0x66462d4cc190ee)) (q (w 0x139427583d29a53 0x319c327855a9aa3 0x331a2adc6b50d6e 0x64c14d4c678032) (w 0x34f60028d3c998f 0x1ada6acc5430cb1 0x1bb468a4da1880a 0x30f633d8c3c9a2b)))) (q (q (q (w 0x1b1c38585d70ead 0xa6c318827f04fa 0x369e00285ab0a9e 0x1412d8c2f0ebd) (w 0x1d7e48c8c8884b7 0x30be34d867b0cb1 0x32262de82f90d6d 0x12526dfc9b71291)) (q (w 0x141c22b8de98226 0xde43c187670dfe 0x6f40ed4e05800a 0x3c0874e0f80da) (w 0xe4452d410f802a 0x144a784930226 0x1db43db851694b7 0x38fe2d485508a2f))) (q (q (w 0x120a66dc10719b5 0x390e66d84870762 0x391633c84630959 0x3d20a0c14102c5) (w 0x3d600286ff0e52 0x4ba394c1011a61 0x35046ed4d3181f6 0x1b7a6a0c1050cda)) (q (w 0x2140ee4e498bde 0x4140be812e9cab 0x18ec6de4e57897a 0x8242d84e598c86) (w 0x1f9272dc5550aa2 0x1fc400b80130032 0x132426685329cbb 0x88c116860c9cbf))))) (q (q (q (q (w 0x39860df8b4c845b 0x1824306820517b5 0x39960b98d069cc7 0x154c1f985ab13c1) (w 0x1b1a733c0050aaa 0xe62734c6950a22 0x9f435d4e6b8f2a 0x18fc32984868d77)) (q (w 0x14dc1f685349cdb 0x1a2e339868a9cdf 0x2cd254ec0051539 0x1437f4b35800a) (w 0x36002800c8dff 0x2efa381c0050e05 0x143874bbf800a 0x1c1600287048e1f))) (q (q (w 0x1d5a385c0050e15 0x143ac4757800a 0x1d4e00287528eb3 0x1d3a384c0050e11) (w 0x140f7474f800a 0x31260028c4883df 0x32ba5ecc00517b1 0x144f04caf800a)) (q (w 0x1d46002875093c3 0x31825f7c00517dd 0x1407c4c61800a 0x30de0028c3681f3) (w 0x352261ac0051869 0x146894d49800a 0x22f600288bc9a27 0x772002c0051c31)))) (q (q (q (w 0x2cd270cc06d037a 0x1dbc3d94e71831e 0x1d5a73ac1eb1ce7 0x1d2c0d94e778e16) (w 0x9444f04e798e16 0x14dc7378e7b9862 0x39fe33a8d4e9cfb 0x7f2740c5411769)) (q (w 0x194434f82b9036e 0x83c3124e838c8a 0x1bfc3894e858432 0x1d1c0d94e8780ca) (w 0x144c3664e898ea6 0x312426586989d17 0x139429a46998c72 0x5c4034e8d8a0e))) (q (q (w 0x3a3e48580190026 0x3a462dd84470c41 0x1ffa749c70f07a5 0x10a470d4e9593de) (w 0x2c6c74a4e9789aa 0x2c6e17a86e5102a 0x2f242f684d51c35 0x101c37286771a5e)) (q (w 0xbd43338c25130e 0x34bc74b8bc89d2b 0x30944c384070dca 0x2e7274bc2f50cce) (w 0x14e4236894b086e 0xd64077854502ca 0x7c411c895f0b8e 0x204c0c388170bf2))))))) (q (q (q (q (q (q (w 0x114470d84c51022 0x13e43fd880d1012 0x101c27182f51c36 0x7f46e387fe9d33) (w 0xd5440a82150b8e 0x101c3728e990be6 0x202c17a8667184a 0x3a5c58d89870cf2)) (q (w 0x149c70d4b1b9d2a 0x1b9458d86db09aa 0x199c6128987080e 0x129a58dc31f05ea) (w 0x100c6d04e958d02 0x394e7298d2e9b43 0x3a5e0ee803303ad 0x3ac74cc0e31055))) (q (q (w 0x195c32482b69d37 0xa6401485669d3b 0x104c3044567852e 0x270274fc5d50d8e) (w 0x7dc17d49c18e06 0x80445e41f783e2 0x49c14f81150046 0xeac2c34ea18242)) (q (w 0x3d2751c67d0382 0x141c3cd4ea5817e 0x6dc53b4ea78a16 0x19d415982b714ef) (w 0xacc53b8b249d53 0x3aae19186de94ef 0x12026dec67f1b79 0x3ab61c28103097a)))) (q (q (q (w 0x24f2757c1bf0b15 0x1adc49c4eb1863e 0x19fc7404eb389c6 0x3ace2cf8eb29d6b) (w 0x168c2cf86691b81 0x4ba75bc9191b83 0x4cc40a4eb9820a 0x3af60df88729d77)) (q (w 0x3afe3cd87910731 0x5bc760c4ed0a71 0xfbc3d1843c9d87 0x1834734850d0a26) (w 0x16542e78b7910a6 0x19cc3d547a39192 0x32de65b85788f57 0x26c2762c0d9186d))) (q (q (w 0xdc447488fb01d6 0x3b262d081889d8f 0x5d429c4ecb9272 0x3a3c21d898e9d9b) (w 0xf841388e5d0492 0x24c42e783db07ca 0x3b2c49e887304e6 0xf6c25d84fc9cbb)) (q (w 0x1ac434783db87ca 0x397449a865b0dde 0x39762cf85a51272 0x160a765c43b0c19) (w 0x168c75ec67f1d7a 0x39744928ecf8b42 0x39ae3878e6a9cbb 0x2ed62d085a31769))))) (q (q (q (q (w 0x384c2ae4ed18cfe 0x281c3c04e138abe 0x3b5633b8d2e9da7 0x1e0276bc4e30a71) (w 0x4ca76cc0fb0202 0x3f40984edb8302 0x16942828ae49dbb 0x3241b54edf8b42)) (q (w 0xa0c6a04ee1807a 0x3b8e0b888369a83 0x7e448c89b90abd 0x26e62d1859f03f6) (w 0x129a772c2e3106d 0x19fc7574ee7945a 0x20da774c5a30b42 0x12443d14eeb82da))) (q (q (w 0x2564366862d0ae6 0x9d449885910b9e 0x3b3c49282490fe2 0x92477583408f47) (w 0x23ec3d18e5d1152 0x121a3d1cb730d02 0x138c2364b4f969e 0x1e8c33d893c9dd7)) (q (w 0x3bb613d82b48f47 0x24c2777c6631271 0x924217861f0c1e 0x397477288a88c3f) (w 0x1fc42178a689de3 0x167c2d082750c42 0xcea534ce5d1152 0x22a41248ef116e6)))) (q (q (q (w 0x3b8c1a1433b9cba 0x246433589b89de7 0x223c3d183d09deb 0x82c2a9433b8676) (w 0xb6455147a3840e 0x397445482490686 0x3ade2c78eb69def 0x20143708a7f05f5)) (q (w 0x39742cf81fb03ea 0x8c44f048058cde 0x3bee0c685529df3 0xcec49a88051271) (w 0x3bf633a83d0900b 0x354416d82e10eb1 0x14d414c85db0bb2 0xae4182827b0d9a))) (q (q (w 0x143444780eb0566 0x5dc25a88fb1dfa 0x3b3c49288c90b2a 0x23a472e88a91216) (w 0x24d4402893d0cea 0x130440a48058676 0x12ec19d8935100a 0x24e2402c33b126a)) (q (w 0x20144e98eff8cb6 0xad219dc33b126a 0x2041e348058c86 0x3c0e38787949e03) (w 0x21ca780c4b71e01 0x5dc1a0433b8676 0x5940bb8eba9e0b 0x18ec32582a89d77)))))) (q (q (q (q (q (w 0x242c0bb88149e0f 0x7440e54f09896e 0x7342af41d180aa 0x3c2e19d85a30b3e) (w 0x1d643e54f0d8cd2 0xafc3d182310bbe 0x5e42ff83430682 0x7e40fa87f104f2)) (q (w 0x106429e82490b2a 0x22a4485885b165a 0x3c3448c8eb71cba 0x6c4767892510e6) (w 0x19b455142798676 0xd0c16c8ee5111e 0x92425e881502ee 0x21cc72e88a9039a))) (q (q (w 0x123431c45df8676 0x1edc16482c50a32 0xb643b689e1067e 0x14e429b89cb098e) (w 0x92446485950b4a 0x10bc59685d30832 0x15442d485ab078e 0xf141b889390cca)) (q (w 0xe3c0fc81d10bbe 0x3974454890b10b6 0x24c419d81b11d6e 0x246429e827904ea) (w 0x3b3c49288731e1a 0x22a448585df1d76 0x7e476781d11cba 0xfdc61542798676)))) (q (q (q (w 0x14e429b8209098e 0xdc421785550aa2 0x177c0bc83c5078e 0x14f40fc81d11192) (w 0x1fc442d838f0bb2 0x2cb42e7893104ea 0x6c475b8e5d1152 0x9e478689190676)) (q (w 0x242c4398ecf124a 0x21cc7778f0a84f3 0x24c47598a688a33 0x163c124860f0c3e) (w 0x3b3c49285191232 0x27822efc42f1216 0x1654615861f8ba6 0x3bc477947b79192))) (q (q (w 0x3974454890b0492 0x29a6771890a8f97 0x1eda615ce5d1152 0x14e43d182bf09ca) (w 0x10bc61583430682 0x15541f983710786 0x7e40e88249188e 0x106429e827911d2)) (q (w 0x163c42d838f165a 0x246472e88a91216 0x6c476789250a32 0x177c1e147b78676) (w 0x7e40e883710a9e 0x146448c885b071e 0xcec0d88ecf124a 0x24e43338ef68bbf))))) (q (q (q (q (w 0x177c4d888fb1e12 0x23a40fc81d11542 0x22a442d838f04f2 0x249428c89191cba) (w 0x3543db81b11d9e 0x7343e5888f054e 0xb6477942798676 0x22a4485824904f2)) (q (w 0x119a13cc8731cba 0x196423b80cd1b72 0x19d44e9828314ca 0x7342d183e50b4a) (w 0xcec13c89350cc2 0x14660bb834288ef 0x4cc3208a1115cd 0x3b3c0e884b913a6))) (q (q (w 0x24d433a833b03f2 0x2a8409845df84f2 0x19d457b81f903a2 0x3b3c0de85df075a) (w 0x24d419d8b4707c2 0x9e449a84c104f2 0x9e477f893483a3 0xcee13c89351c96)) (q (w 0xf8613c84b51269 0x205423b8d55111d 0xf8447d845103a2 0x11de16c834287c3) (w 0xf8427189390d72 0x1a14124859f0b4a 0x5dc19d8279126a 0x74440a8e5d1152)))) (q (q (q (w 0x74425d88e883a3 0x7464858279126a 0x74413c89d31269 0x21cc13c89351dfe) (w 0x196c1ed86b083a3 0x1a3c2cf85a51272 0xcee0168e0484f3 0x39321edc1050555)) (q (w 0x2cf44dc43e18cb6 0x6c423380150396 0x16941418efd0cb2 0x24f432d83e503f2) (w 0x249437689310dc2 0x168413c890b0e02 0x23620e5c6750b46 0xddc52d41f98b1a))) (q (q (w 0x7e628681f887cb 0x7e448c8abf152d 0x11440e5888f01d6 0x122c33a8a5311d2) (w 0x168438089250b3e 0x24f437689310b46 0x242c1f088150dc2 0x36e447d41cb84f2)) (q (w 0x72e49c865b0396 0x190c50086d312c1 0x63414f42798c82 0x1e04033813287c3) (w 0x19e0c08d310e52 0x177e2d585a913c1 0x7442cf85a10c45 0xc5c1ad46d39262)))))))) (q (q (q (q (q (q (q (w 0x1ede01d81aa8e53 0x21723e5c6811871 0x1bc449c485b8362 0x284649888a91373) (w 0x1542532c0e7198d 0x1b1a54bc5551a1a 0x1b4a573c50f0bb2 0x124470a46d39422)) (q (w 0xf4a508c53d135a 0x26b477a4af78a26 0x3ac074888f18c2 0x72c49a88c90b2a) (w 0x2fd63328bf4967b 0x2fd447484eb1679 0x24e4092812701aa 0x168c6c3892509c6))) (q (q (w 0x11c44744b3d8b42 0x14f4340837b1872 0x4841cb80c71c2a 0x1d1c3c287910e0a) (w 0x23242ca8ccd18c2 0x23ec2878505098e 0x316448c4c2b8a1a 0xfc41fb88e91b82)) (q (w 0x18c0308c2b09d6 0x23ec6c38925167a 0x1fc4263850f0a1a 0x10bc22585390a6e) (w 0x168c2cf85a10c4a 0x5dc371893d03a2 0x30ae49889391216 0x2efc0028b9d08e1)))) (q (q (q (w 0x23a444784eb1aa2 0x24942c78eb71dea 0x361c3f8806300c2 0x168c2ca844b167a) (w 0x18940e589351192 0x23ec2cf85a103a2 0x14dc263850f0a1a 0x30ac312842f0a72)) (q (w 0x1b8c49e890b02ee 0x24c40e8859f0b42 0x1b4c43986231272 0x7442cf85a11262) (w 0x3ac5e346d3902a 0x30ae1838c9a967b 0x2f3a643cc8717b1 0x4744af4d0d8eb2))) (q (q (w 0x4543874e05929e 0x3b444924e5d8226 0x24941c78ee89d77 0x115c59184931dd3) (w 0x3bbe43986d30d2a 0x72c49a85911d75 0x1ada75dc8730da6 0x19f45da4ef185b2)) (q (w 0x2ed44394ef3924a 0x16446c389249def 0x72c49a85a30b42 0x3bfe5e785369dfb) (w 0x6cc454874d02ee 0x4540d8822b1732 0x173c31688530aea 0x3bbc76789251646))))) (q (q (q (q (w 0x205475d88c90b2a 0x1822777c6d31216 0x2f3c3068f09840a 0x13c74481b30e9a) (w 0x1a5c2ba85730456 0x2c8c2e7862d0d2a 0x23ec3408ef7124a 0x3aec46485951dde)) (q (w 0x26c2777c6d31216 0xe3c07483c106e2 0x124c08981150e0a 0x11444a784c30f36) (w 0x23242ca846909ca 0x23ec40a81cb1216 0x15cc027833a9e17 0x311c29e8b2d0aa2))) (q (q (w 0x72c49a88c90b2a 0x18143038dc11232 0x199435c82d90686 0x169447d8f0b11d2) (w 0x14d42718e6f0b3e 0x1fc40418431085e 0x5dc29b88730876 0xcee48586d3102a)) (q (w 0x1ae4785c667111d 0x94c1a182d905c2 0xcea786c59f0b4a 0x22a45da89250a4a) (w 0x24f433d86df1a5e 0x21cc2d085a51dde 0x2ed649c8ebb060a 0x1b5a777c4eb13c1)))) (q (q (q (w 0x16842d286790dca 0x2834764893c9e1f 0x3b3c492833b1152 0xcee3698bb51272) (w 0x278435c82db1e15 0x138c272843105b2 0x39bc19e8253049a 0x5dc78285350a6e)) (q (w 0x23242cf85950b4a 0x24e440a890b0da6 0x199435c4ecf976a 0xcf447484e305b2) (w 0x16940bb8ecf0a6a 0x24e440a890b0b3e 0x28347794ecf976a 0x3c3a779c6d310e6))) (q (q (w 0x22a4779893d063e 0x2ed449c833b1d9e 0x1694545433b9d76 0x2a2e49e867b0b42) (w 0x44c08a80250e1d 0x3b7a5dac121024e 0x3aee286893d0cf6 0x19642278add106d)) (q (w 0x168c2d286670506 0x3aec47d8681102a 0x1aec3ab4ecf8676 0x183466582d9049a) (w 0x14ac2758eb31e1a 0xcec464859509c6 0x1af437d881502ee 0xcbc36985ff0396)))))) (q (q (q (q (q (w 0x10dc0168bbe9d67 0x14e423784731532 0x165428785cf1d66 0x1a0477b89251192) (w 0x10c19d8ebb11f6 0x223c0758121024e 0x205436981771d9e 0x24f43408ae48b2b)) (q (w 0x169475d859511f6 0x165619d85050b42 0x6c432b8c9d0af1 0xc5c5cc85cf056e) (w 0x24f43408ef7124a 0x141475d8ec911f6 0x165445486d30676 0x23ea2cac90b1272))) (q (q (w 0x1f2a464c33b1d76 0x23a4464833b0a0a 0x3b1a19dc90b0b2a 0x37042ae888f1dfa) (w 0x164c48c8ef50cc6 0x168c2cf89390676 0x1b4c40a81cb126a 0xfb4307433b90e6)) (q (w 0x1656732806487db 0x1d5a180c30106a5 0x2562369c309060e 0x26b46f947cb967e) (w 0x232620c83d2902b 0x15e248cc74d0365 0x5e43f849398362 0x242c217844b0a6e)))) (q (q (q (w 0x7442cf85a10c4a 0x15d264ec93115cb 0x173c5918dc18c5a 0x3b440d889251d67) (w 0x3b1e485850d0566 0x25445068ee914cd 0x242c2868ec7060a 0x242c2868c9d1d8f)) (q (w 0xd6a64ec93d10e6 0x3b1c49881d11372 0x24f419d817d062e 0x24f664e88a910e6) (w 0x36c406a8ee50531 0x24f264eca1f0fe2 0x190c64e4ec7936e 0x21cc2d2899d04f6))) (q (q (w 0x22a4763888f0676 0x1af454586e31262 0x1bf22d2c93d1216 0x72c45485a515ca) (w 0x24f435e8a8b1d76 0x5f418045a59216 0x169418c8ec9136e 0xcec0e881fb03ea)) (q (w 0x8c42ba41f5927a 0x29a419e41fb8456 0x1a0415d83050603 0x4c215dc1f511f6) (w 0x1e0406a8079096e 0x9ec14581bd0532 0xcec43982b70566 0x223c0fa88fb0d02))))) (q (q (q (q (w 0x4c215dc3050576 0xaec45445a58206 0x20da15dc8a90602 0x189a180c90b02de) (w 0x10bc21d89311372 0x167c2d083010a6e 0x19a180c90b03a2 0x23ec18087f1096e)) (q (w 0x19e15d833b03ea 0x14d441b84ed11d1 0x4c40b284b30603 0x1e414c80d50256) (w 0xadc0de827b1da6 0xc1448586810566 0xcec43981f511f6 0x365a3c0c067111e))) (q (q (w 0x35419d87f1896e 0x5945658836927b 0x3ac415b49b99216 0x77a534c27b1586) (w 0xacc0de8ed300f2 0xc5c340833b03a2 0x29a449e829d031a 0x1e040fa88fb0d02)) (q (w 0xaec4398067111e 0x414771830080cf 0x23ec3f8890b0676 0xcec447887303ea) (w 0xa747728066853b 0x10bc1e040679152 0xaee25b8cfa853b 0x7d419d88fb1372)))) (q (q (q (w 0x2144b8430190e6 0x23a419d84b30f03 0x21cc0fa88fb0602 0x18dc53d406780ce) (w 0x1640ae43019b1e 0x12dc1d183c0927b 0x3b64239806d06e2 0x7d447d833b01aa)) (q (w 0xcec29c842f0fe2 0x5c443981f511f6 0x242c41b84ed1152 0x26e4180888e9373) (w 0x26e648588a9106e 0x21cc0fa82bb11f5 0x26e419d817d0676 0x29a60be82ba9373))) (q (q (w 0x26e447484b315f5 0x14140fa88fb0676 0x164c498406780ce 0x223c2178ef50c4a) (w 0x5c427683010a72 0x19c0e8859f0b42 0x21cc48581cb126a 0x5f472341f5906e)) (q (w 0x249451a8ed90b3f 0x24d40e88ef50b1e 0xcec43980670396 0x223a0e8c1f51152) (w 0x242c228883714f6 0x21ca0e8c8fb03a2 0x22a40e8833b14d2 0x3af449241d183ea))))))) (q (q (q (q (q (q (w 0x19c0e888e91d6e 0x16842d181cb126a 0x106c209860c80cf 0x7460b98b948397) (w 0x3a920fac2e50da5 0x3c0c714433b809a 0x1c3c1c984968837 0x1dd417545a19cba)) (q (w 0xd0c38582bf0f46 0x14f408e89ad0682 0xdcc639846c85d7 0x20de518883e8b47) (w 0x16740f687550c71 0x1d56265863883db 0x19240ac3931029 0x1ecc27a487382e6))) (q (q (w 0x2541d6488f8ede 0x109e1e180b9084e 0x39746b187b509e9 0xfc41b084970926) (w 0x22a6228846f08e2 0xe62474c4c30789 0x1ed447dc4f5079e 0x45472e81690f2a)) (q (w 0x23a402f8123024e 0x23a608d848b071e 0x1e543da88fb1151 0x49c08a8e5d02d2) (w 0x11c41f883610246 0x124a47dc45108de 0xcac421490b9c52 0x7b62cd81ec924b)))) (q (q (q (w 0x14d420884e50f35 0x114429b84931cde 0x35442c285389263 0x7b4498850b1d4e) (w 0x45472e8705001a 0x20820f6c17708a2 0xbd4412493581ca 0x22bc33f8bdc9373)) (q (w 0xec0854a8b9256 0x1d9a572cc4f18b6 0x13d445487b1082e 0x11bc23883f11ac6) (w 0x39746a848a988a2 0x14b4285812115f7 0x1b1a5cac45108de 0x3042639c6b90d26))) (q (q (w 0x18244974c9d85ea 0x38e671c86de9d4b 0x34f2758c3f11a79 0x945ce4eb7804a) (w 0x3aee24b8123082e 0x14b475ec025024d 0x1144238846f172a 0x253c6b18eba972b)) (q (w 0x1144237847107e2 0x2084276886a9d8f 0x14e2764c45108de 0xfac29c4ecf9916) (w 0x3b4e49a8ec89da3 0x1dca76cc2e3053d 0xa7a76fc2e903de 0x8c41854ee3828e))))) (q (q (q (q (w 0x1dae385876a9dcb 0xa7a774c1770a71 0x2322779c2e1031e 0x1b4c36586cd0996) (w 0x3bcc72e88c98e16 0x44c1f880eb06ee 0x11c4394ef5822a 0x397424b81230242)) (q (w 0x59c45448738e36 0x48c090804700ca 0xf4c38d8e5d092e 0x358c23783f10a26) (w 0x1144075847106ee 0x3bf653d88209def 0x217c781c86b08a2 0xe642b686389e17))) (q (q (w 0x3c361e784cb1cd2 0x1fea464c70f1191 0xc08b4f0f89da 0x61c6a88b9d0e6e) (w 0x3afa788c4e507e2 0x2c6c40e4f138832 0xada58dc8011036 0x2dd45064f158632)) (q (w 0x19c5b54b759d66 0x3c5e0e4858696d7 0x19143498c95056d 0x19c18d82b6992b) (w 0x16742cd86389e33 0x104420c86089e37 0x173c7348b9c9e3b 0x10644474f1f8722)))) (q (q (q (w 0x3c8636586cd0d2a 0x172791c5d70d99 0x313c4004f25812a 0x1a5c15f86ca9e4f) (w 0x3cae20885369e53 0xaf278ac67b1e29 0x19c68f4f2d8cf6 0x3cbe03383229a3f)) (q (w 0x16d42b04f319e5a 0x11bc75884709e67 0x132c16187a09d63 0x22546fc88908587) (w 0xcea3d0c8971112 0x253c23684930056 0x2f2219dc18708a2 0x1ac42e1867b0646))) (q (q (w 0xc8e03386630d36 0xc8c79ac6e31219 0x3cde3718c3c8647 0x275c16c83e1173d) (w 0xb344f14f398b6a 0x85c3238b9b14b2 0x16d43318f330aba 0x278e033869b16a2)) (q (w 0xfb25cdc6f11141 0x244a1f6c88f07ee 0x131c1f64f3b987a 0xc6460343ed8396) (w 0x3cf64518c078cf6 0x3cfe48986e51141 0x264a57bc51115ed 0x316c44349938cf6)))))) (q (q (q (q (q (w 0x3cea7a0c9111142 0x142c28989111e7e 0x1e2439f4f438a0a 0x1a6c4c94f4586f6) (w 0x15724c9c89710fa 0x191c2ae4f478c9a 0x21f437289929e93 0x170c0d54993912e)) (q (w 0x3d362a0855c9e97 0x222444589670cc6 0xc4e03383129e9f 0xc6a0fec06703f9) (w 0x19c432431b80ce 0x29c60338a7090cb 0x2202388c0670e21 0x19c2e5488180ce))) (q (q (w 0x285e0338a168b97 0x2e4a5d3c067174d 0x19c52f4b9380ce 0x2e860338ba094bf) (w 0x2e025c4c0671711 0x19c5924b8180ce 0x4e0338012964b 0x2d2a158c0670561)) (q (w 0x19c5054b4b80ce 0x2f360338bcc9417 0x6200bc067002d 0x19c632401980ce) (w 0x32b60338cac98cb 0x32c265cc0671971 0x19c6674cb180ce 0x91e0338246999f)))) (q (q (q (w 0x2e2a137c06704dd 0x19c5a04b8b80ce 0x34b60338d2c9683 0x3572650c0671941) (w 0x19c6a34d5d80ce 0x38860338e209a8f 0x33124e3c067138d 0x19c6334cc580ce)) (q (w 0x3aa60338ea898cf 0x2a9a755c0671d55 0x19c7294aa780ce 0x29de0338a769ca7) (w 0x2702033c0671d05 0x2032741c187017e 0x4c4244f5182fa 0x264e4c988949ea7))) (q (q (w 0x1f527aac0190f99 0x3d5e0098019002e 0xf4a769ced30ffd 0x308406d83730b42) (w 0x1144687846f08da 0x39861418e609eb3 0x3d6e412817f0fb5 0x3d644578e611255)) (q (w 0x3b4c40d85070a16 0xcac6ef4e619292 0x3d7e072883e9ebb 0x2b242374f6192be) (w 0x2b26730880d08a2 0x2252730c0f10ff5 0x206c2378f6381d6 0x200a564cac908a2))))) (q (q (q (q (w 0x20727b2c87d1aaa 0x217a7b3c8971aaa 0x36fc564859f1a4a 0x2092564c95f01aa) (w 0x22ba692c87d01e2 0xbcc1894ac99592 0xd5a6dfc35b06ba 0x9741338b2b0626)) (q (w 0x2ad440b4dbf9b7e 0xd846098b9c956b 0x6843358d389ed3 0x36040728c4c9a73) (w 0x3b4c06a891f1036 0x3dae564845108de 0x3db640680e5105d 0x2a447b7ce611001))) (q (q (w 0x3dbe7b58f6e9ee3 0x3d4e00c80171ea5 0xd5c1ae82670625 0x3dac5488f6e9ee7) (w 0x6742dc855e9ed7 0x3dae7b5895e9edf 0xc4c36c83511c8d 0xab4179864b0ca2)) (q (w 0x246c0d0866b1b02 0x169c71c4f758a0a 0x15941a4864b0ca2 0x19ac6c08b5f055a) (w 0x14bc6df891f0342 0xdc40158f6902ca 0x1144285850708da 0x36fe48880d50a0a)))) (q (q (q (w 0x3546df8d951ee9 0x2254078883c9b2b 0x2b247b588791b2a 0x6742dc85609593) (w 0xc0e18188969b2b 0x2b264af8ac91291 0x1b626dfc32b14ed 0x19ec195899d0ca2)) (q (w 0x36c469f81609c73 0x19ec71b832b133a 0x2b2656488ae9a7f 0x398271bc505180e) (w 0x3d8440e4e6181d6 0x643d74f619c6e 0x271c1ad4f698026 0x3dcc17b82ef0626))) (q (q (w 0x3dce0be8f6b8dca 0x5f443d8e351c8d 0x33140ce81de9c6b 0xc3e18789c6998b) (w 0x2eda7bac35d06ae 0x2ede1778b93138e 0x38dc71a4f759eea 0x2b544014e359ec2)) (q (w 0x3d8604183c49c6f 0x38de71a8e3712bd 0x2e827bbc70718e1 0xcb46bc4cf599ea) (w 0x192c1558f7994be 0x199c34d8ca519ea 0x3dec38388aa9ef7 0x5940bd87e31eee)))))))))) (q (q (q (q (q (q (w 0x3546928e471162 0x2b24282895f10c2 0x283a564ce371c6a 0x2e82692c6671712) (w 0x66420385c70ee2 0xa9c4da86b50c96 0x199c34d8d810556 0x27c70e81608ee3)) (q (w 0x38d456488a09b03 0x9461288c309593 0x20f2396c72d1c29 0x125a70ec8950602) (w 0x3974092870f008e 0x38d6228817701b6 0x252456489b71c39 0x38de04183c29c3b))) (q (q (w 0x3d527bbc1651c8d 0x1d5a7aac013002e 0x21ea7bdc2db05c2 0x3ac4434f7d936e) (w 0x38744884f7f901a 0x3e0629e85549c3b 0x3df27c1c1b903b5 0x3541558a5f10a2)) (q (w 0x3874141866712be 0x278e37189e29efb 0x3e1640b80eb1121 0x3e1e44480eb101d) (w 0x392633b832d1c91 0x3e2642f83011041 0x11ba7c5c5cd0db5 0x3dc44af43038606)))) (q (q (q (w 0x3e3e79b88909f1b 0x3c42828c751879 0x1b8c43a4c7592be 0x141463a8f8e9f23) (w 0x1c1e38387e098eb 0x217c69f817b02ca 0x3e4e0bd87da9f1f 0x3e560b285390876)) (q (w 0x3542828d3f1f11 0x31d47c780f11f2a 0x14144af80d51f1a 0x38747be888718eb) (w 0xb844f04d3f9592 0x3e3e078882e9f13 0x2b2463a895f1a7e 0x3df41818f7d1c3a))) (q (q (w 0x3a471a430388a2 0x31d64c388249593 0x327e3718f79193d 0x21aa69fcc0b0d61) (w 0x9d40ee4e1d9c8e 0x3de60d08dd49c6b 0x208a684cf2f1a11 0x3e564438f7d89da)) (q (w 0x3e5e4db8f7d0605 0x221a7ccc0610249 0x7f27cbc9b71f2e 0x7647cdc26104d6) (w 0xa6c13e8e669f3b 0x18342a78547049a 0x200c40b8e630c12 0x1b7c37286e30b9a))))) (q (q (q (q (w 0x206c34d8c3d0656 0x14142288471172a 0x3dc433d8d7b0a16 0xc0c263852b09d6) (w 0xfb22a3cf97051e 0x49c14f8323066e 0x940168f43120a 0x1414454888f06ee)) (q (w 0xfc448884c709c6 0xc8e45d845108e2 0xb8c465824d1d41 0x3cec7a18f3502d2) (w 0x244445d85050a2e 0x3dfc23883f10646 0x131c2288547101a 0xc8e7cb828f0606))) (q (q (w 0x9fc14c82db0d31 0x11c41bb853d0e0a 0x20cc5968e6287db 0x20e40d881bf0b9a) (w 0xcac37189990dbe 0x208441e869b187a 0x13b429584eb0cf6 0xc0c26385050a16)) (q (w 0xc8e191811b030e 0x5062fc83df0281 0x7cc0df828b0856 0x26644ce86df03e2) (w 0x3cec1958dbf0dc6 0x141428bc67b0d36 0xc8e191891110d6 0x151e43c8c0710c1)))) (q (q (q (w 0x1a6633581a11545 0x22a6193832103f9 0x20fa5cac53d1c29 0xc0c4898e6789da) (w 0x2c6c40143038646 0x13470289c08647 0x308424985350056 0x253c4af80bf08da)) (q (w 0x31d441e4b1b88a2 0x13b441184ed09c6 0x3af42384c219636 0x2b262288ac91cba) (w 0x2b2429b84111aa1 0xd8c3fd817718eb 0x13b4610894f0926 0x2c6e18184511636))) (q (q (w 0xc641aa826714ed 0x308417b8a769843 0x355440d83190dca 0xa3c76984511eca) (w 0x1e54714853694ef 0x49c0128e5d14b6 0x1144249811502ca 0x3a867b5883c9c0b)) (q (w 0x2aec452802d14b5 0x26a44cc827b037e 0x35ec2388e051d42 0x1fec075894f022a) (w 0x13b42728ed308a2 0xc0c58d8a7709d6 0x14dc02f829c9353 0x3cc741429d824e)))))) (q (q (q (w 0x124c026895f14ef 0xefa702c94f08a2 0x354400289b106e2 0x130c29b842f0822) (w 0x35ec23486830916 0x3a862288493071e 0x28c279ac3711ec1 0x3cd44d84f3b84f6)) (q (w 0x3a840bc87d914ee 0x122c2618ed31c0a 0x1341c784690d06 0x26a44a784510926) (w 0x3552750c3031636 0x124c750817718ea 0x2c6c4d4894f1af6 0xcea4d4c30308a2))) (q (w 0x1144237853502e2 0x3547bb85348677 0x10ec3f14b1b92be 0x3a860b7882098eb) (w 0x14d40be8e270fbe 0x114423780d510c2 0x1e6b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,14563614787),(5,4685909894469454929945),(6,1805979735667294212),(8,116560313385109),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,80273342496796),(23,62871669684270893737582734),(27,66800826099900788803485832),(51,139105066647721),(58,779215655408902277),(72,1035950524204638342),(81,131401304367238),(122,163423802254450952530827460612),(123,4685909891720273322016),(124,207993875794555023565875363844),(134,130857387475110),(135,116560313360519),(136,1040456870329131143),(160,4868370109736605151514842136461454),(164,572011034853392434),(194,130857387729071),(195,548888),(196,140204713033921),(197,12953444521),(202,1315079681447600132),(203,1315106069726666756),(217,161631296610310),(218,161635054764071),(221,9076883578782177681577),(225,12752117895),(229,508963938873499696),(232,508942496181723153),(241,572010485164728352),(245,12839352759550854438940),(246,1159776240518482691496475560653879871967215620),(247,1806001728584532012),(250,122106193731489567728967709),(251,105565801316527),(252,4685981958111746596951),(253,468430992672546863),(254,12483674284),(265,756688859836784772),(278,508963937866604583),(286,14899601568),(291,140750441848977),(296,18611342099260499994968268333807706157),(301,2271773491464582780496249394085892),(303,7674633757517434462344),(311,132504104681649),(316,1157565308410200279),(320,1751932144374407186),(334,534849946030915780637762986004),(338,631424986976139899957829845014),(339,103366241058964),(344,77380587534764394274947232),(345,1556646),(349,118208842694809),(353,1837537925454864445),(360,119859452272786),(361,860283747437953188),(373,90552450345192611225535608246246054535304870843531268),(382,138551351550132),(384,436895897461628957),(385,4649056945316288979029),(391,106115691323561),(393,140200686117036),(397,12953575596),(401,684616416888258584),(412,2398355981899418304541),(413,240188780772717486579781107736),(418,17181909207),(431,80273342496835),(436,108311694327940),(437,109411205955716),(438,116008275722372),(439,124804368744580),(444,1459212463857246212),(445,1459221259950268420),(454,1026937276964839556),(458,1468229559387799623),(459,1468220762757849094),(460,1468229558850871302),(470,1035945575865442438),(488,16510263462),(489,15053020595190753755202),(491,112709740839044),(493,9002970478057132277913),(494,113809252466820),(496,90713736257556),(497,120406322233476),(498,9683596973184652650833104695131647004783415599110),(499,136901815607429),(502,297082179317902340266756755650256759108570832909271046),(516,7969808683744795762820),(522,468430992672694351),(525,30830597092504843537399812),(531,569517103277352646072343863432),(533,131957436235919),(543,1513271053555212304),(557,14351972260597132320786),(563,981902380739747986),(571,103908211294240),(576,990910679573102740),(580,9445881522748330311893),(594,122060287959238),(597,140202229817479),(600,136904097587413),(639,16913244372),(641,9335151485721131761812),(651,9408979010354729173088),(652,436884902009765913),(660,1144036915261587611),(671,213861857525859),(673,15436906723),(675,140202632085568),(685,5192923329947630627136762545610900),(688,129757741613220),(691,247607957346947703477347958790),(706,468429892288651341),(708,1153061707843117231),(714,653651988001061487443703808004),(719,106114214731924),(720,1012666085185398941849200246788),(721,3837377684775725842509),(722,972894627769155717),(727,1639371844329701452),(728,1639371844329504812),(729,1639370194458083372),(739,1080994217999302828),(740,9298240007366002417800),(741,77380550699847784177729740),(750,13503521126143398363182),(751,2292182188181463838263381710028846),(757,1153054009650970799),(762,1144046262788341966),(763,1144046262788341934),(764,1080995317645164718),(765,1144046262788145326),(766,1144045712428351662),(783,18777597050402363529304283675741339692),(798,1148555906575147156),(835,1153058410315284693),(837,1139547611097399511),(839,17181909208),(840,12950091770787864870978),(844,125906699329705),(859,1153060608667254972),(861,382838957635182617),(873,14905541226988472623148),(877,1153061708313116862),(878,1144045712428294318),(884,140204444229813),(895,1751936540138848260),(896,1121527164602957921),(897,1769950938648330244),(898,1787965337157812228),(899,54406975053911631593898016),(900,1751958533056086060),(901,1823994134176776196),(902,3318039),(903,1842008532686258180),(904,636377351706831180215142916232),(907,3252489),(908,3318025),(909,3350793),(911,3219725),(912,3318029),(913,3350797),(914,3186959),(916,140750441808032),(917,118760410251335),(918,10847153946333888954391),(920,3252503),(922,1153060608666992819),(923,3350807),(926,3252517),(928,3350821),(929,3186983),(931,3252519),(932,3285287),(934,3350823),(935,1769972931565568044),(936,32038858743756181790359570),(937,1783483730447679532),(938,441403896880578610),(939,1819512527466643500),(940,1842030525603495980),(943,1026940575633997924),(944,3285297),(946,3350833),(947,14352044320389790793794),(948,1769946542883889170),(949,19949416080169151068422148),(950,14499618272979467206722),(951,14794766178158820032578),(952,633902378470167537138789589140),(955,3350845),(959,3350847),(960,118760209195161),(962,3252549),(963,3285317),(964,3318085),(966,3187015),(968,3252551),(969,3318087),(971,14942340130748496445506),(972,14647120165776485146642),(973,14610298737421724516418),(974,14757800630218742456338),(975,752161617823416390),(976,8117378109641878962228),(977,468429893160902701),(979,3285329),(981,16711983319),(982,80273342496875),(983,92368775725188),(987,810742502202318997),(988,1026900988382969956),(990,954843394345042004),(995,864771401797632064),(997,38387564232378275183771710),(998,138548264091780),(999,1143994578694602878),(1000,1080944183911415920),(1001,963850593599782998),(1002,1035908187637710950),(1003,684627416702812184),(1006,96768365985801),(1010,657604719426961424),(1016,118208842637460),(1022,125359158239381),(1026,135256373444774),(1027,80273342496864),(1034,4464575992130507022343),(1039,200118431785009),(1043,9224227824150620029075),(1044,1153060604975915181),(1051,97867675975708),(1056,1148557008569901229),(1057,1148557009375518910),(1058,127008023134361),(1059,125906229469332),(1060,810728206269186100),(1061,127008962699433),(1062,125908847091925),(1063,125908376821907),(1064,1433769),(1065,572017632124526614),(1066,127008022667411),(1067,1139536614974202029),(1068,125908511531156),(1069,752167665607172197),(1070,544996034964398118),(1074,15503704236),(1081,1012661249297580984451612180484),(1088,9408979014204630933664),(1095,262472305979671133941301526556),(1101,8486475169637500076200),(1108,1564844),(1114,54429382639636),(1116,138542827675701),(1118,2150098844208105591415719610859524),(1119,8744783630414852522182),(1120,73752887527039391577047177),(1122,1117012568181407864),(1124,1416241615450584450150274533054819426436694020),(1125,292763116058705949),(1126,127008761233574),(1128,127008761233577),(1130,1116972980930379896),(1132,4685981958661636661342),(1134,77380587633871627382128813),(1140,185594998984035244019824523843278817172103103168806916),(1149,2069043490357285992113836453330948),(1157,98531217857769513719308294),(1164,224853215207430),(1170,140204713058535),(1176,980480551227332701892322541600),(1178,92364681191445),(1180,752161617890566214),(1182,999908529421893767),(1189,463924093772251215),(1190,1116958682648125493),(1191,51682885672982),(1192,69825297276990),(1193,1148536666665402575),(1194,382835107532316694),(1195,130857387319462),(1196,572024230469492798),(1197,1153061708313116883),(1198,51682885394454),(1199,50583374045204),(1200,1148539965267435730),(1201,972894631594729605),(1202,373834506756661273),(1203,1067452075250319412),(1204,16443154552),(1205,1157564209166024768),(1206,141303955062848),(1207,9445872512251077689564),(1208,118760209064072),(1209,495453140528439366),(1210,977380083239649332),(1211,119307280253012),(1212,119305065365528),(1213,119305065463832),(1214,977380085454241844),(1215,9408979022452780179644),(1216,8117540287063797440665),(1217,141303955308608),(1218,9408979022454189686972),(1219,1148557007965921461),(1220,51682885673030),(1221,140204713124056),(1222,119307280056404),(1223,4464621033075656753200),(1224,972861641279144000),(1225,999898081778991156),(1226,54432134520902),(1227,141295700869184),(1228,2089126),(1229,17114652841),(1230,2089138),(1231,9335151512112632447172),(1232,977386682524008512),(1233,1017919075747807296),(1234,1108012517094514854),(1235,14429962418),(1236,5172390820788746621075516742623317),(1237,127008090284242),(1238,544992186538844167),(1239,1139529467276443853),(1240,47834460618772),(1241,869294245496037512),(1242,9445881522748867313852),(1243,2089141),(1244,1139514621720789020),(1245,122060287959175),(1246,9334908288592877338778),(1247,1026887242541228128),(1248,2435078316766309433348),(1249,689132662241525788),(1250,135802303979668),(1251,106115355779241),(1252,9445818439364976648352),(1253,42041906573270440252408935167459459104),(1254,96113661366432238636785710),(1255,756688860037677108),(1256,16712114228),(1257,16712106200),(1258,16711876660),(1259,9445872508951536042172),(1260,139104663568468),(1261,139104663273524),(1262,9371635122109512581172),(1263,8855126288044705611828),(1264,262470492037476332793191841836),(1265,9408979020804116955332),(1266,1148550412171165868),(1267,9408979020804787806397),(1268,139104663568436),(1269,118209446748295),(1270,1098995419684708499),(1271,9445818439365111021737),(1272,118210855846020),(1273,139104932790465),(1274,16510238783),(1275,9335178538107838931125),(1276,9445872513898734166197),(1277,1153061705292841113),(1278,9445872513900343959613),(1279,1108020213004820678),(1280,17114316978),(1281,12752068743),(1282,12953395335),(1283,16510337171),(1284,891805644482478215),(1285,77380587606836832189685934),(1286,572019281996005438),(1287,134153036538004),(1288,727945316943233637798139060247),(1289,118761014739080),(1290,1841985443277717510),(1291,105015844151461),(1292,119307280253014),(1293,118761685926023),(1294,8855464059666629992472),(1295,626473226744648405331644784657),(1296,127006949056644),(1297,12752117929),(1298,140204713124084),(1299,16510361778),(1300,1108004270018969779),(1301,69825498669118),(1302,1728678),(1303,9335052421375286984858),(1304,17114218662),(1305,46733808001044),(1306,127005405552775),(1307,136901815607460),(1308,9445872508950126370985),(1309,572008835561537558),(1310,14429864102),(1311,1085473624411127944),(1312,16711876821),(1313,118757524668561),(1314,7083986620203070390325),(1315,65289225819766613115871252),(1316,16510337075),(1317,3984965149814021595204),(1318,125909249728676),(1319,684582881582293016),(1320,16711999701),(1321,16712122581),(1322,45633759518740),(1323,172882053839387668386208036979474164097087),(1324,9445881522749001547998),(1325,1182079707477549035912689670677829907248103428),(1326,633901773896676373164203933900),(1327,139100905971886),(1328,136905574113495),(1329,11990861078954968186946),(1330,454892702778204165),(1331,572010484829143110),(1332,118210453381273),(1333,9335151505515361181892),(1334,1139536614974398628),(1335,76473634987712128721838227),(1336,135256306262164),(1337,9224471042172615540923),(1338,73753182891143736221933650),(1339,3136185196506557620230),(1340,684600474036609048),(1341,436895898602479645),(1342,5608247094306306170904),(1343,140754200477877),(1344,972891881876037785),(1345,140754200461543),(1346,139104933036225),(1347,436900847075991577),(1348,1153054011731607725),(1349,138550612639808),(1350,140204578291884),(1351,508960090515308561),(1352,98961750958101),(1353,114905475416096),(1354,508960090381033489),(1355,88255422209552704338296836),(1356,414377898519330836),(1357,127006949048406),(1358,2576168110887181895000463889670188),(1359,97311141642272),(1360,8412688191692588884104),(1361,134153036538020),(1362,74357940935336641831592114),(1363,1040433780048076967),(1364,67623992074260),(1365,9445881522749001547966),(1366,554002134774620228),(1367,1108016365720871127),(1368,1157562008733728868),(1369,127004935749768),(1370,1080947480969519125),(1371,1098981675319574661),(1372,1098977826827509908),(1373,382835108740366361),(1374,1139536614974136484),(1375,108307600261140),(1376,105559626096665),(1377,69825297104947),(1378,436895898602283028),(1379,138544974929945),(1380,8295745714558427387551783061757975),(1381,436900846605959197),(1382,4685936918815998386255),(1383,122602056810528),(1384,9445872508951535780027),(1385,869299194305052817),(1386,864737861994487829),(1387,864744461010903104),(1388,1126004373065261210),(1389,34156250018197383458308128),(1390,436895898602283033),(1391,69826371108915),(1392,6641264762434041053204),(1393,1031448573777313925),(1394,9335007370533055692946),(1395,572024229798355023),(1396,238708374114467845),(1397,1144031964371361887),(1398,9224480056518695886995),(1399,1148553160883421371),(1400,136905708437657),(1401,136905574113433),(1402,436896998315434013),(1403,123315119551120691188826178),(1404,118757524643976),(1405,17614238568164834107961725334996574212),(1406,311992929939422362203222278210),(1407,79171347292193),(1408,8854941611870869143605),(1409,7083986621302783344693),(1410,136905708208309),(1411,810701263603138593),(1412,76171329511625752231428244),(1413,1067415241476603952),(1414,81917643235378),(1415,7969682565356331638834),(1416,1153054011731583152),(1417,16711868629),(1418,609133602681335011797570863156),(1419,495453140528291910),(1420,4058752127208035762198),(1421,51082761019305484830302293),(1422,8855464092651978825812),(1423,1031423831812767891),(1424,1085493418707820751),(1425,572024230469492830),(1426,17114218668),(1427,1108004270018969747),(1428,118761685827731),(1429,106115557138606),(1430,495453140528439334),(1431,9003038032051945513128),(1432,135253286338695),(1433,1144046262788087982),(1434,314470321470415540720478142508),(1435,121502545199184),(1436,959359089875525766),(1437,126457998540934),(1438,382843355748802585),(1439,554003234286264390),(1440,139104395731104),(1441,9076870067985174544455),(1442,118757994471557),(1443,16711983320),(1444,15503605935),(1445,1153027620096704657),(1446,140200686010534),(1447,4949452701291341344343972727504932),(1448,9445872513900143747260),(1449,8855473099851636269140),(1450,1108012517093875847),(1451,7969952822025031950489),(1452,636364051456599911014700556424),(1453,124807187701924),(1454,1148544913941799047),(1455,124806717800596),(1456,15503605895),(1457,999903582626250897),(1458,135255970693295),(1459,1153061709319389359),(1460,16510263471),(1461,139105066721452),(1462,127006345150639),(1463,15503704245),(1464,1040450275138142343),(1465,1359935),(1466,572019282063188062),(1467,8855473082259450224692),(1468,4685981960860727042096),(1469,9408965512753543889007),(1470,135251876954175),(1471,140750441799840),(1472,17114243244),(1473,15053034108739421585474),(1474,9335151509363249086587),(1475,106115020128382),(1476,1153061709319479477),(1477,1148550411634352305),(1478,972894629648466067),(1479,609140252142192199291855085715),(1480,1099010815599329485),(1481,139101174472878),(1482,10847153946334090280966),(1483,9445881518900173586611),(1484,1581222),(1485,1157564208629153856),(1486,262473514794756239832709087236),(1487,77380587570812985120686244),(1488,9445881518899099713708),(1489,16711663797),(1490,17181909173),(1491,140750441906321),(1492,959366238378991749),(1493,8855464075059792781364),(1494,9372026978707803414633),(1495,1135039062794510441),(1496,1080990362527146085),(1497,116009819324548),(1498,123615875099849318895656980),(1499,9445872482560572203168),(1500,1153027619224289425),(1501,1098996520874180756),(1502,1747442840008957956),(1503,262468981064678267941168398340),(1504,436895897662758937),(1505,1080994217999442085),(1506,77380587620358628872519861),(1507,382843355748802580),(1508,9445881522749001416894),(1509,77380587534779238151790760),(1510,106115355779217),(1511,123314603042287727034376258),(1512,69826371133531),(1513,8275537589216073184804686313168962),(1514,4169459613798752714829),(1515,1130538760897487046),(1516,3173137230899041058820),(1517,32946918338680239438708780),(1518,16510361781),(1519,14429986997),(1520,53332421550148),(1521,572010485097168925),(1522,572010485097603104),(1523,1153061709319692478),(1524,9445881522747390746814),(1525,9445872510600199241915),(1526,7674777876553801015436),(1527,32038784983802034472189980),(1528,140204712845505),(1529,887268507200036900),(1530,1139531666433941652),(1531,7969930302377627287687),(1532,633902378470284644474674446456),(1533,1117015317564457080),(1534,1139547059596730488),(1535,572019282063188035),(1536,572019281996062790),(1537,981897982156210240),(1538,1144034165945630846),(1539,140204712902849),(1540,121501739794452),(1541,1067415241476603984),(1542,9445881489759759892640),(1543,15090008677071349866542),(1544,106115489988768),(1545,508960089911697440),(1546,2150158273189152981948456065581074),(1547,9003002018649834405909),(1548,572024230267822139),(1549,118761685901510),(1550,9408965508355497582782),(1551,69827176046639),(1552,1153061705292939433),(1553,69825296998447),(1554,9408979022453853921468),(1555,604181238061297200769406279688),(1556,1148557009375445207),(1557,69826370871355),(1558,33853944744784538091667505),(1559,9408979022453182972082),(1560,277330608654923736974124138512),(1561,127008492937429),(1562,33853944681723146380099628),(1563,3099395315889445421062),(1564,135254830145749),(1565,9408979023553701462238),(1566,140754603188446),(1567,58830852235300),(1568,9408979020803647135934),(1569,1139542110049312935),(1570,468430992873758767),(1571,544994935452770340),(1572,262473817100029646078455365636),(1573,3837386691975785865248),(1574,106115557138460),(1575,139101174407316),(1576,1153039714992767040),(1577,1459212464192790532),(1578,1031427681311695017),(1579,138553432137854),(1580,486445941273698372),(1581,139101174407332),(1582,1153061705292939440),(1583,468429892825489444),(1584,17614157431096058850378155918396276740),(1585,96114288681857373589422126),(1586,1139543209829433489),(1587,981897982156251301),(1588,33853944758301934177763377),(1589,8523702366),(1590,69825297129531),(1591,1157565308946219072),(1592,141295700803648),(1593,626471413061253009550160543838),(1594,7084198304779726364736),(1595,1004372544080191591),(1596,1148550411634622679),(1597,468430992873545735),(1598,9445872513900345000045),(1599,572024229395554336),(1600,4501496501875354517541),(1601,108312969494662),(1602,68916630846242718391238756),(1603,227806962269875428960164167684),(1604,9445872508950931742893),(1605,414377900465856589),(1606,15503909077),(1607,14429962421),(1608,9298118379386046660742),(1609,1148550411634532521),(1610,138000655704158),(1611,136348636741648),(1612,58830852235332),(1613,69826370846779),(1614,1139516820744962208),(1615,9408979020803647176885),(1616,981902929958592644),(1617,1108018014988288175),(1618,1148557009375109293),(1619,981902380337037398),(1620,140750441906352),(1621,1801509124409081902),(1622,1148557009375445173),(1623,21103644601263457654040081686669410348),(1624,9408947495606255362220),(1625,14905473675745324285998),(1626,9445602264933595480209),(1627,67103352950386161726840870),(1628,5192923330552647033851778346565820),(1629,1040450275608494216),(1630,1117025213370474616),(1631,16913244367),(1632,1116972981131706488),(1633,53332488609824),(1634,69218124462923470450401416),(1635,454892702778163205),(1636,77380661402831873436410028),(1637,122408425186410819356295234),(1638,119688342092277903713206338),(1639,77078356160953571847184574),(1640,121502545199136),(1641,9076838537839242690726),(1642,959366236432547868),(1643,1080983771162443888),(1644,3984965149814424215629),(1645,959376134184804486),(1646,118211795656837),(1647,972891882479747205),(1648,1108004270019068111),(1649,8412688191692588777604),(1650,118761216065669),(1651,8412688191693260423366),(1652,73752444949314404689027219),(1653,633902378359595187678180262094),(1654,972890232742617221),(1655,1040453574210543748),(1656,9445881522748665798861),(1657,7674638264415596716172),(1658,77380661420849022000414892),(1659,1144046262788169902),(1660,31435871794158843363450912),(1661,118758598508697),(1662,792726454290939941),(1663,1468220762757849127),(1664,792726454291169289),(1665,98414478770258),(1666,7674638256168252850309),(1667,292766964148076561),(1668,9408947460968484798633),(1669,1148538315999994054),(1670,2292174757820739162940200808988716),(1671,454914145603756037),(1672,1153058410180829337),(1673,1886474563802689492889026456379398),(1674,139104932995285),(1675,436900846606229533),(1676,5192928283521803777459651633201326),(1677,127008090284179),(1678,972877036053012613),(1679,1153061709319880876),(1680,9445872513900143747292),(1681,9445818459157528420528),(1682,1153061709319413908),(1683,1080989266169765993),(1684,1139516820744937641),(1685,13356220551),(1686,140204712665248),(1687,9408979023553499766974),(1688,972877036053012627),(1689,140204444623064),(1690,950343643813716100),(1691,118757524643975),(1692,1031432078955454612),(1693,108864805601361),(1694,30225949706249592599789572),(1695,5192923331761572758825936777707600),(1696,8412674663849263308932),(1697,1080956277666685031),(1698,1080990365681393769),(1699,76473782561666368001269941),(1700,172882219891445379294602827415091591757868),(1701,1148554810687914225),(1702,959366237707739270),(1703,139104933036273),(1704,123314344747336099095494722),(1705,797199263834407016),(1706,414377900465627161),(1707,633902378470266619079974944941),(1708,75566940623003356736667826),(1709,136905708437719),(1710,869299194305134737),(1711,9371815283689612124255),(1712,508966138433806372),(1713,52232909922324),(1714,696387),(1715,981901280825409620),(1716,75566940623003906559590578),(1717,9003002018649834406021),(1718,436899746758762521),(1719,238708374383042582),(1720,436878302859436054),(1721,436884899660742676),(1722,125906229428372),(1723,4685909891720541642781),(1724,9445881516150320775343),(1725,5704802357),(1726,1108016365720846543),(1727,140203236540623),(1728,8191336267255999774855),(1729,9445881521099398504670),(1730,69825498636355),(1731,130857387704535),(1732,1099008066820137156),(1733,73752887684667028473585812),(1734,292763116192899092),(1735,382841706011574301),(1736,1031443076219551892),(1737,8449559153044570308740),(1738,1085493417432424617),(1739,118758598451348),(1740,1144046262788145329),(1741,1040450275608395912),(1742,1153061708312993982),(1743,1153061708514320574),(1744,1153060606586691772),(1745,382851052866871321),(1746,127008962683044),(1747,1416251145849424461752769639370747920770973700),(1748,292768064196575261),(1749,103908211408928),(1750,1153027620231151769),(1751,16510509246),(1752,92919001415825),(1753,761199605617926181),(1754,1085494515534733448),(1755,136905573990615),(1756,16712106199),(1757,9335151512112632447140),(1758,15503605929),(1759,17114169513),(1760,554003234286264358),(1761,139102651064525),(1762,508960090515251217),(1763,1031430430090764457),(1764,1085486271345229960),(1765,118761685901447),(1766,1040450274332835975),(1767,9445818463005819019433),(1768,1031445275242569881),(1769,118757994471559),(1770,1099005318040944804),(1771,14227628085),(1772,130857387614374),(1773,959366238378950809),(1774,6308945987),(1775,127006345150630),(1776,139104932995288),(1777,1153061708514320560),(1778,9445818463005886242992),(1779,1153054011597381808),(1780,423386199231766547),(1781,436884902144081949),(1782,135254628827351),(1783,1108007568822436055),(1784,139104933036185),(1785,47834460635158),(1786,118760477499525),(1787,118210252128422),(1788,1148557009375502556),(1789,13503584177088541343783),(1790,140204511707358),(1791,140204713033950),(1792,140204711993439),(1793,752158319288533062),(1794,3468402264857574285336),(1795,16711852185),(1796,16510640294),(1797,98410317651988),(1798,1148548762367180998),(1799,92919739654279),(1800,1148550411634393254),(1801,73753182891143742128226472),(1802,10847153946333888954374),(1803,127008962560169),(1804,96768365895815),(1805,981897982155882520),(1806,87971199090784),(1807,292749920375586836),(1808,77380587633871626241040558),(1809,959354691829006472),(1810,959359640101134484),(1811,87971199090833),(1812,1468229559052197894),(1813,96768365985945),(1814,130618134431408136),(1815,6973648475517619568776),(1816,105007723020320),(1817,1107991623152033961),(1818,1085460430070096008),(1819,936857587298934929),(1820,17181958366),(1821,2040021),(1822,1031445275242807444),(1823,4169432590551519699012),(1824,1108012517094137991),(1825,73752592523266994566766726),(1826,1148539965468762310),(1827,92919471218836),(1828,1148555359436914863),(1829,17181909236),(1830,16712106137),(1831,81917643235364),(1832,103913848479780),(1833,77078356160951919358492861),(1834,96768366002329),(1835,117110941851801),(1836,16443564201),(1837,110016382124033658998849604),(1838,15089828501747556081668),(1839,53332421533776),(1840,83568588398613),(1841,2292184663457042605729569818902594),(1842,292766964148019217),(1843,1143983581094977621),(1844,69826371084375),(1845,30830486412040401280090116),(1846,1022438075987951764),(1847,53332622811168),(1848,21103746035597721608254844369900052517),(1849,12876304794493026664514),(1850,2150165702038314504837535380291612),(1851,262463237744553761983627837444),(1852,2435177404754204606468),(1853,152464114477142015958780054190553332850734),(1854,1248986026960085592082140470194289306891567136),(1855,16980582641),(1856,1108016365720871081),(1857,108099036849946628),(1858,1085498366040055973),(1859,2435051291319650533380),(1860,3910970977696532979718),(1861,572017631654699070),(1862,436899197473169440),(1863,119860593524832),(1864,1153060609002946765),(1865,262470492037476332790507159556),(1866,122060287959250),(1867,96768366002309),(1868,954809304047886357),(1869,116551789518869),(1870,1728702),(1871,4686022496006420889679),(1872,92365486563345),(1873,1040455773166313607),(1874,8854932610720404930640),(1875,119687567288493311217205314),(1876,136901949751465),(1877,9408965512754617893036),(1878,120960574496901),(1879,9076870067985174806697),(1880,247613700556306142509884555268),(1881,4685981958661636603942),(1882,130857387729065),(1883,30225949706249592599814150),(1884,972894629648400537),(1885,1182075624255299484123335678538351554777497620),(1886,310765968152494085),(1887,262474119257666047147430658054),(1888,436895898468089885),(1889,436895898468065297),(1890,25390246427783929545269254),(1891,262473514684107295087332081684),(1892,92364815900692),(1893,4169459613798484017169),(1894,436899746758729745),(1895,3579082728200118837280),(1896,436899746557763616),(1897,92369177993301),(1898,9408979019154983493822),(1899,121502545084448),(1900,292763115253374996),(1901,972883632652951688),(1902,972894627769245832),(1903,32038895677780574146494492),(1904,896324638145159302),(1905,3431333108283651366932),(1906,1432205708694642746),(1907,1108007568621101222),(1908,436899746759057433),(1909,121501739794500),(1910,135252682260531),(1911,17614238568165740802326436309092384812),(1912,1153060608667254845),(1913,454899300049461268),(1914,95042366040467542734908474590808709660651551459581975),(1915,21103644618596432220003676026472669209),(1916,2251609936497372893390938420232236),(1917,743153319124181090),(1918,756658069417115701),(1919,1010193228122421062065237540896),(1920,968388282382753937),(1921,92364815900725),(1922,436884902143983641),(1923,135802303979684),(1924,4169459613797343174701),(1925,98967321501781),(1926,6612379995671306050116424070217734),(1927,684600475916083224),(1928,17614299425298978765985462968905818118),(1929,274854729019115365490154291206),(1930,17114341554),(1931,1108012517094375559),(1932,135252883685548),(1933,7181320242),(1934,508966138500735047),(1935,172882219891467665237624486272266370826244),(1936,21103644606216427290403542375573471260),(1937,572019281391763503),(1938,891803995416363143),(1939,9334921779597931872280),(1940,69825297096763),(1941,436900846203625504),(1942,140200484683942),(1943,17114325164),(1944,140199679328422),(1945,1139543212245418148),(1946,415994098191579771180038135872),(1947,140204713058526),(1948,633901773564567414845756317716),(1949,17114120243),(1950,9408979013656820613184),(1951,1157564200911634496),(1952,90166396452916),(1954,1319609671501783044),(1955,1130537662728151236),(1956,1112523264218669252),(1957,76473302878739515617616004),(1958,1099008066954502340),(1959,76471790025011701868167220),(1960,106113677393944),(1961,981897982156111924),(1962,138553096519884),(1963,1035947774888738918),(1964,2150190464163941404825787998781465),(1965,88514981232656),(1966,140203236147366),(1967,1143983580289114133),(1969,1135006067848323093),(1971,76773431058011906800001106),(1972,981897982156013702),(1974,83569326858261),(1975,9003096601389706879145),(1976,98966247743509),(1977,1148557006153785497),(1978,1153060605781156000),(1980,9003051565391419973801),(1981,14905446628856040955950),(1982,810701265482457140),(1983,810731502253547541),(1984,468430992873914404),(1985,788222854529351815),(1986,8855247886883912065045),(1987,8412526029114077519893),(1988,17614096554156082120668584884350394414),(1989,1153061707239112815),(1990,810731501985128533),(1991,52782262820885),(1992,1157565308946677872),(1993,88520953921552),(1994,98962288320564),(1996,144128933447737351),(1997,132503634845865),(1998,8892168405978568753288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721055,get4 s2721055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cd47a1c4ed1041 0x18e279ac3031352 0xb0e387854b0586 0x2c6c2768f731079) (w 0x3d8618189a91e6a 0x297a7b2c5cd12e5 0x3a44359862b0472 0x3dae33385bb088e)) (q (w 0x3dde28f85271805 0x297c7cd85e90c4d 0x1ac435983ff05e2 0x3e5e333869b0b76) (w 0x3cd41818b1b1351 0xb0a79acf6115ae 0x11c414d8299198e 0xcee702833a8587))) (q (q (w 0xbe4702c1991545 0x20844118b810cce 0x112c3f04f61907a 0x6a7cfc3c302f2) (w 0x3e860098019002e 0x3cd419d84ed1ec1 0x3d8618189a90236 0x19440df85271a31)) (q (w 0xcac4ce89991c72 0x13b441e4d198cf6 0x46c1818f350676 0x5e45474fa39352) (w 0x46c7a1833a9f4b 0x3e9e4d483031e6a 0x3ea6249804d14ed 0x34ec29b4fab88a2)))) (q (q (q (w 0x1e6c1f68f109a77 0xcdc30684191d7e 0x1340c385311a26 0xfb623884eb09ca) (w 0x16f40ef82170d6d 0x34ea298c6e304d6 0xdc4298883907da 0xe3c7d584711b7e)) (q (w 0x13b40428fa309c6 0x3d842288493129e 0x46c1818f350676 0x221a1f6cfa71352) (w 0x3a3a298c3ed136e 0x24424d4c51f0a4e 0x190c14c82d912fe 0x138c450899d04f6))) (q (q (w 0x3ac269dc4511aaa 0xa6c1618f35805a 0x49c0b987ea8587 0xdc41e2805f0106) (w 0x385c4824f6188e2 0x3d8469d4fa3920e 0x20347bf8493071e 0x114424584690986)) (q (w 0x14c414783030d06 0x29da69dc3ed10d6 0x171435c4f618236 0x149c16c86431d1e) (w 0x145c689899d0a3e 0x36fc34d811b1176 0xb0c237451789c6 0x145c23842c388e2))))) (q (q (q (q (w 0x1344888f6108de 0x253c43584510926 0xc0c29883ed1a76 0xb840c7829687db) (w 0x14c60758a768a2f 0x188a2e2c28b1b79 0x344a53bc5e104d6 0x5c7b44d3b85c6)) (q (w 0x6840cf8ce29ec3 0x2e641c78b87039e 0x21ec22884690926 0x2e1c7338f66970f) (w 0x122c23489130986 0xfb4181868308a2 0x22c25c3c3ed1162 0xddc7494f6782fa))) (q (q (w 0x354733895e9ed3 0x21ec4898f671c8e 0x35425c3cb8707da 0x2b260bb85351592) (w 0x13a4093802514b5 0x11bc1f8883f02d2 0x36f44968f5f08e2 0x21ec22888970506)) (q (w 0x253c08a83ed11b6 0xa727afcb870606 0x11a448984c302ee 0x124c1c786830916) (w 0x2074075847106e2 0xc0c40e8f5f08a2 0x36f214ecb8707da 0x399c19d4f5f8506)))) (q (q (q (w 0x2e1c14e811b1226 0x234214ec3ed0606 0x140a181cdbd0caa 0x1ebc14388790cce) (w 0x5f4095807b00de 0xcee06a885f1da6 0x3b221f6cd1d0811 0xf4a19dc8610676)) (q (w 0x2f947378e5d0822 0x143408e80e90a6e 0x2a3c40b440986c6 0xd4c37887d902ca) (w 0x2740dc805d00d2 0x7f43eb831b06aa 0xa1c0cc819f138e 0xbd415582a7050a))) (q (q (w 0x2004401881b0cce 0x253c19d80d50812 0xa74533838f0a1a 0x169c2a9406988a2) (w 0x247a281c18d013b 0xf962288a8b07ca 0x1bc42e38401117d 0x199c69489f90d72)) (q (w 0x1a6464a87fb07ca 0xa742348c4d0506 0x1a0c24584c3104a 0x1341c7836308d2) (w 0xfc4286894f14ce 0x13b427284e308e2 0xa74228806908de 0x11bc27688230676)))))) (q (q (q (q (q (w 0x1f52034c45100d2 0xa0c78c43e591a2 0x22fe15389c50332 0x22fc4e2c18b1655) (w 0x27e60db81fc917f 0x19c18d8b9905ae 0x34a45728a8b8192 0x244417a84690506)) (q (w 0x271c06489bc95cb 0x327417a819f100e 0x3d0450283170506 0x2b9445f49bd9222) (w 0x297a45fc33b00d2 0x199c507885190a2 0x2e1e16b81fc95cb 0xacc3e381b70192))) (q (q (w 0x66445480671406 0x199c1418aa3156e 0x22a45114c4d95ca 0x21446264c9d94be) (w 0x399e7cd81dc989b 0xcec45f8c4d115d 0x3872034c069110e 0x22fe14e850d02fa)) (q (w 0x77a70ec2f51221 0x3b260d08dc7138e 0xcec0be89bd117d 0x228414e850d00d2) (w 0xd7245fc29d0a1a 0x221a187cdad061e 0x22fe14e850d117e 0x26f6694831b1405)))) (q (q (q (w 0x6a6d6c17d00d1 0x20f407d8101137a 0x3b4e58d84ed1c8e 0xc6c15381d306a5) (w 0x387415381990256 0x1a445f8dad1da6 0x26f44034e1d8676 0x40476989111da6)) (q (w 0xcec6d68e1d01f6 0x2c6a4dec8bf00d2 0x2c6a56bc8a115ae 0x2b5c19d4dad89da) (w 0x26f64de88bf00d2 0x1a44438dad1045 0x1a64de88bf0676 0x1a419dcd771041))) (q (q (w 0x21ca45fc86b053a 0x26f6228846b06ee 0x2b5e06d80e90e1d 0xf924dec9bd1d75) (w 0x234441943e586de 0x283c55c8c9c9b5b 0xa0c40d86671573 0x38767af8832993b)) (q (w 0x39406d84510b42 0x14ec29e8dac9d77 0x3a475d83d30b46 0x114464e80e51062) (w 0xd8c14e85130a22 0xf4a6d6c847071e 0x11c44af83f1137a 0x125c1b185130a22))))) (q (q (q (q (w 0x22fa4dec451053a 0x125c64e89bd1b5a 0x26f645f806908a2 0x223c43981691d79) (w 0x2e52439c3f107a6 0x2e564078811135a 0x18e419e82c10ed1 0x14f43a286c50d7e)) (q (w 0x20c44198a1112e6 0x1244228811d01ca 0xd8443942c18226 0x3274160895f08e2) (w 0x11444de88471ebe 0x144428688bf00d2 0x205a160c29d0a26 0x6cc7ce885d0b9e))) (q (q (w 0xbc452f8221036e 0x42c0cf8031156e 0xa0c1cc870f017a 0x1d2c1e98b9d0cce) (w 0xd843b6878f0f2e 0xe6642886988063 0x204235fc377101e 0x144401883030726)) (q (w 0x11a424b838f0a26 0x2e523b4c6bf08a2 0x1da42488dbd0732 0x1e5c3a5881b0506) (w 0xd8414e85130a22 0x1da40b48bb48ed3 0xfc41e9850d111e 0xd84289851112be)))) (q (q (q (w 0xa7422880d508e2 0xb0645f80690582 0xaca3b4c5d70d91 0x2b9448848739152) (w 0x22fc14e850d137b 0x24ac52f86989423 0x6644544b95922a 0x280c6d6caa3176b)) (q (w 0x297c6d64ebb94be 0xc9c3338eba9b5b 0x3aee48888071406 0x143450880fb0202) (w 0xb0616088bf053a 0x3542508c0ef105d 0x28444e04a15942a 0x1144249804d06c6))) (q (q (w 0xb044a780bf0236 0x24c439881169423 0x2fc5088e4702ca 0x1144249804d06c6) (w 0x22fc08d82c1129e 0x39f43d1833e9423 0x14f436685db166a 0x1b040d98b2c9cfb)) (q (w 0x283473e4ed38612 0x31429e86391da6 0x13941f881171e22 0x1cc43a38ebf1cfb) (w 0x59429b89310822 0xfc44de84e51c8e 0x31b4508895f08e2 0x1144249804d06c6))))))) (q (q (q (q (q (q (w 0xa7403482c1129e 0xf0a498c8bf0236 0x388441c86b90c32 0xc141208a0d14be) (w 0x280c5048833192a 0x21418182830cce 0x3aec6bb883d0036 0x257c23884e306e2)) (q (w 0x24c406a80fb0202 0xb04249838f117e 0x90614e806908a2 0x1542498cf5f1021) (w 0x236429e8f0d18d2 0x20c43ca839105d6 0x39456b88330ed6 0x211c64e8f5f01d2))) (q (q (w 0x124c026836318da 0x11c405f80d508da 0x90445f894f08a2 0xbae03482c1053a) (w 0xe4429e81491eb1 0x11444238e1d1062 0x3540268e8301ca 0x1144249802b08d6)) (q (w 0xac3b5829d129e 0xd8c63688bf017e 0x253c2288493009a 0xb04175829d00d2) (w 0xc145118a5e8293 0x19ac6a38a22937b 0x3d7c48a892b172a 0x1afe35f881a9413)))) (q (q (q (w 0x1d443df85af0419 0x2c8c2b686390502 0xccc19a86951cd2 0x5a4790888f0612) (w 0x28241c886bf024e 0x941bb802d004e 0x138c1b18c6d08a2 0x9e1418c9507e2)) (q (w 0x296c172859511f5 0x1ed438a8f0d09ea 0x1dac46489c10f2a 0xd8c636870f0e06) (w 0x8362288493009a 0x11442498027117d 0x257c1f8820d0482 0x1a4160894f0292))) (q (q (w 0xc2013c2eb053a 0xc629e86390d2a 0x203c40b81a11e65 0x32741c880311e3e) (w 0x44c062881b1262 0x22fc23480270006 0x1144249804d06c6 0xb041b88241129e)) (q (w 0xa740a4895f07e2 0x7b44e0402785d6 0x49a018c4511d62 0xc40128f0f02ee) (w 0x257c0138f0f0226 0xd8c12082eb0292 0x253c2288493009a 0x221a013c0690582))))) (q (q (q (q (w 0xc6013829d0a1a 0x19fc70b8b331d01 0x221c5668a148293 0x21fc08d83031116) (w 0x124c026838f10be 0x11b44a78471017e 0x9c0188451053a 0x114401384711ee2)) (q (w 0x11ac58d888683db 0x3e7c73e420d90be 0x13463688d91122 0x1cdc3a680850236) (w 0xe441b888871aa2 0x253c1c783031116 0x124c106895f10fe 0xc40f6885f08a2))) (q (q (w 0x3c4414e8069004e 0xe44106895f110e 0xe3c08d83031116 0x1144249894f009a) (w 0xc40f6802710be 0x2b240bb8f2a83db 0x221c106c4510926 0xc44a781ed1002)) (q (w 0x9e013887f00d2 0x2434018c17d1681 0x11c2034c8a11222 0x143401384511f1e) (w 0xa2473341ed853a 0x6fc1818dbd076e 0xa0610482968483 0x1c3c5ce8815120d)))) (q (q (q (w 0x9ec13f802d1b7a 0xf4c1718d8f053e 0x741bd42c186c2 0x241c40385cf10ba) (w 0x57c0d881bf0192 0x1a445083171732 0x1d9c3c1829d0582 0x11a4723810f06c2)) (q (w 0x2282087c027051e 0x223c087817d0582 0x1414013846b07e2 0x14341b085130a22) (w 0x3e3c4af410f853a 0xa742868027021e 0x175c305410f83da 0xb47718ae882bf))) (q (q (w 0x3bdc7638e5d004a 0xf4c235850d004e 0xa74289851107e2 0xfc4447880d06c2) (w 0xa7428985110a1a 0x3e3408781ed06c2 0x21ac0878027051e 0x2702087c29d0a1a)) (q (w 0x3ac06f80f3009a 0x35ec4a784710926 0x7b6087802708a2 0x20e2160c3611a75) (w 0x198c7a342eb9682 0xa7a2cacd210b6a 0x3ac4093802d0666 0x114477a81131d6e)))))) (q (q (q (q (q (w 0x1341f8846b06c2 0x363c1608ac30b5f 0x3c7473546bf809a 0x385c45183771b4e) (w 0xa744018113114a 0x1341c78361004e 0x1d464a784510926 0x2c8c1e9822b181d)) (q (w 0x1d4450683911d66 0xfc42358361053a 0x43c228849303da 0x1d3c3bc830a8ea3) (w 0x6fc42e88108ed7 0x6bc0eb48158362 0x288418148bf9d2e 0x236629b89069193))) (q (q (w 0x23ee5a0830302ca 0x257e3698b350d99 0x1e5c4af82e11a25 0x20ba4afc3f106c2) (w 0xe444af4a0989ca 0x6fc46c495f809a 0xc1414c82b30666 0x106436386cd0c62)) (q (w 0x28244af8ebf0822 0x11ac1b08c6d0582 0xb06026811b07e2 0x20f2235c3031065) (w 0x10bc29b81651682 0x223c41c80850786 0x11ac1c888251412 0xe3c1f8836106e2)))) (q (q (q (w 0x236453d806891b3 0xe3c235406988a2 0x29ec181890688d7 0xb040348b7508d6) (w 0x11444a78493071e 0x7b40878027053a 0x20342d78f2080d3 0x344a160c3f106c2)) (q (w 0x106429b86cd0666 0x8344af8ebf0822 0x31b435f82c109ca 0x124c02683f106c2) (w 0xd52106c94f08a2 0x11ae13982c18de2 0x288c5ba8b93121a 0x22841818317120e))) (q (q (w 0x104447d45af9222 0x3afc452892b124e 0x7ec18546bf871e 0x2aec31a827d1586) (w 0x1dfc3fd8a5b005a 0xc0c35f83911aa2 0x1394276804d06c2 0x1144249838f0b5e)) (q (w 0x1a414e820d129e 0x9c08781ed07e2 0xd4c5c986f48d7f 0xc141248a2306b6) (w 0x14dc366860d02ca 0x2dd475f84110832 0x139435f85ff0ea2 0x1af4341820d0b5e))))) (q (q (q (q (w 0x1341c783f106c2 0x9c4a784510926 0xa7408781ed00d2 0x7b63a3879a80d3) (w 0x253a106c72b0925 0x11bc6aa810f1f52 0x1a6013806908a2 0x9e0348f03004d)) (q (w 0x6c40df85751245 0xae4034c59b0b32 0x24ea087c02710e2 0x1a4484850d1462) (w 0x167431c827b10e2 0xa7601384510b36 0x1b1c087867b1275 0x18e413d8599053a))) (q (q (w 0x9c2cd84510b3a 0x19d43308a70804f 0xa764878887021f 0x20622d7cb330b05) (w 0xa7235fc83b01ca 0xa76286802701aa 0x29c2395c9b7128d 0x1cac33a866101aa)) (q (w 0x28c0a0472b804e 0x6fc328828b0dbe 0x288c0f98db10dce 0x280c71c82b31402) (w 0x3dc433a832b1b7e 0xa743958893112e 0x28e01380d50a0a 0x243c0a0c1651595)))) (q (q (q (w 0x9c41d86bf1c8e 0x35408780d50146 0x43e08a870a8147 0x255c15982431665) (w 0x7ce0df83031b7a 0x11444a784090925 0x3dc44e88af0853b 0x9c05188930cea)) (q (w 0x19d43218a268147 0x10267198b2a8607 0x2512373c3f1111d 0x9c14189691572) (w 0x6647178f068e57 0x6f415c87519152 0x3ec46a806d1406 0x236601382830202))) (q (q (w 0x22a45b58a23170d 0x2a8c08581990192 0xa0c2348851156e 0x9c4a2896911b2) (w 0x35dc488472b8e56 0x35dc7474851907a 0x6c1f183d707ba 0x196246cc10101f6)) (q (w 0x6642a180cd16d6 0xf9c51b86990216 0x29c446c885114be 0x3d7c5b482b9037a) (w 0x198433a828308d2 0x297c58448d98e56 0xef40ef48fb8556 0x25224afc5610d1a)))))))) (q (q (q (q (q (q (q (w 0x19d45b48a5f0656 0x2e3c3e749699746 0x6642a18dbf03fa 0x25a41f38a370d32) (w 0x2da415c81bd11f6 0x198446c8f5f1746 0xa0c197872b0cea 0x236662789448e57)) (q (w 0x2f724b4c31b1445 0x32446a4a098c76 0xacc0fe81bd05ae 0x3c6418d86451446) (w 0x282455b8aa30332 0x9c45688d9138a 0x297c45748d98506 0x10261418408938b))) (q (q (w 0x150c0668aa503f9 0x28dc34c87c70332 0x198447d89c507ce 0x6f45b48ba31ebe) (w 0xa0c46c86750572 0x3c640cc8a3687cf 0x236433a83e70812 0x2cca1f3c2830e56)) (q (w 0x234434682430482 0xae432a82b312ae 0x2b14443472b8cea 0x28c1f3882308a2) (w 0xf9e3798e4a8147 0x257a379cab11749 0x297c17f8211043a 0x1bcc0d08699059a)))) (q (q (q (w 0x1bce33a8ba316d2 0xe664a283991239 0x38d246cc19d1579 0x17942c148fb8106) (w 0x27160bd8e2692bf 0x11ba447c373111d 0x147c4624a098d7e 0x2856276883a9423)) (q (w 0x2b12504c4511412 0x173c59f4a2181aa 0x2d6c55e81fc94b7 0x77c11a8a5f18aa) (w 0x6840428aa583b6 0x7f46608f829563 0x2af4143803d06d2 0xa9c5ad82a90ac6))) (q (q (w 0x1f3255cc1a118aa 0xf22564c07900da 0x338c1ea841d071a 0x2a960d08aa4959b) (w 0xf0a56bcd770ff5 0x366467b83d5071a 0x28d41d2810d0472 0x29fa1c6c0710382)) (q (w 0x7f253fc66f0dc2 0xaac15382850332 0x2c6e0b4882e9613 0x1a2259fc37708e1) (w 0x198437789f70c8a 0x198627184ed104a 0x208a4fbc65b1449 0x33245d04a259aee))))) (q (q (q (q (w 0x2e3e1eb85c6970f 0x2e562db837f0ac1 0x1b6a508c5271421 0x3e6c2f481dd0476) (w 0x28443b882f114be 0x24fc0428f9701aa 0x1dc650a845108de 0x3c1a50ac4d509f9)) (q (w 0x19bc6a54ba18342 0x303e2de831a97bb 0x57a62ac2930aa9 0xe3c2494c69849a) (w 0x23445a485ae9993 0xf2420e83ac99ef 0x6fc3954d13878a 0x10ac36f4d3b9cb2))) (q (q (w 0xe1c2b04d4782c2 0x22a47544d4b8346 0x3876078883a9b4f 0x38be31d86470ac5) (w 0x255a71ac1a3070e 0x6fc6de82b30da2 0x2cc6598836a9c73 0x39662288a7b1079)) (q (w 0x11c2733cabf0ac1 0x355440c4e7d8a96 0x3a0e1de85609d03 0x34666df81f11a31) (w 0x3a5e2288a7b1075 0x242c2994ea98146 0x1ca60be87289217 0x278275dc4470c55)))) (q (q (q (w 0x9cc3944ed3831e 0x23441db81dc8e53 0x39644884ee3837e 0x3a4a77ac0a31cb3) (w 0xaca749c3930722 0x6fc75a81490486 0x3c366bb883a9def 0x3aa60138ea9121d)) (q (w 0xa6c758802d08e1 0x3c862758b9c9e3f 0x3c7c238846f0006 0xa6c17081969e57) (w 0x223c2374f418532 0x3da2447cd8f08e2 0x47904f5986e6 0x3d9e04b81fc9e43))) (q (q (w 0xccc3ac8e8d1dfd 0x3d642384f6985c2 0x1b4a447c88f04fe 0xddc57d4f598e16) (w 0x2bee228847108de 0x39743da8d8f09e9 0x1144238846f06ee 0x45444783cb01d6)) (q (w 0x114405180eb129e 0x114444785d515be 0x253c08a80a301d6 0x3bcc36986ca95bf) (w 0x114423883770e16 0x1a5408a811301d6 0x2b7e051894f15be 0x14da7c1c0eb15f5)))))) (q (q (q (q (q (w 0x3e0e0bb8f830862 0x2aaa7c6cf0d128d 0x3e7e33b85ef065a 0xc3e0be8bb7061d) (w 0x26740ce86551b75 0x2ede3318dbf1a32 0x4827d3c06315d1 0x3ac0bb850d1f06)) (q (w 0xa244af81fc9f07 0x19fc45482bd0caa 0x2f1c79a829e92bf 0xdfc7a386b0978f) (w 0xa7a79ac6630b82 0x81c76f4fa98046 0xc6c1aa4fab857e 0x3ebe1398fad8b7a))) (q (q (w 0x22ec22886e708e1 0xa3c7bf85110a26 0x196c37089131c9a 0x11bc0518ef51d52) (w 0x39341478f7f08a2 0x3aa477a80a30cb6 0x3ec604181de8dcf 0x24140ce85c31ccd)) (q (w 0x114408a8da7111e 0x3dfc28885131176 0x244c726880d051e 0x3aa44b6865b0dc2) (w 0x1b9a447c0a31dea 0x3dfc406888f1c3e 0x196c051828f1c9a 0x1b9e7548ef512da)))) (q (q (q (w 0x14ec15c81b10ae9 0x6742e78abd0caa 0x241469d8da7120e 0x19d4726880d15be) (w 0x243445d896d0cb6 0x3bd437089130dda 0x20fa373c6e71d52 0x1bb441c488f94f6)) (q (w 0x200a4b6cef51d52 0x37c477a4adf9c9a 0x35dc3fd8ea90cea 0x1bbc32d8adf0dce) (w 0x207256fcef51d52 0x196c56f8d3b9c9a 0x2b7e7548ef50dc2 0x1b9c2288a7b12d9))) (q (q (w 0x3af4758496d8146 0x25b42288f8308e2 0x5dc0908113022a 0x28c3738adf01d6) (w 0x109a4b6c0a31af6 0x25b441f44278106 0x29ec7548ef50dc2 0x25b622880a30dce)) (q (w 0x1bbc0518b030dcd 0x1b9e754896d1dea 0x24324b6c65b1c95 0x25b47544adf9cfe) (w 0x2c62373c6e71dea 0x3a22733c1150726 0x18044b94ef584a6 0x27f64fe82989eff))))) (q (q (q (q (w 0x29f27c1c31b06ad 0x27dc41f4a7d88a2 0x210642083129f67 0x1a6c36b84291791) (w 0x3ede0be835c9f6b 0xc6a7dcc2f510bd 0xbbc5e64fbb9052 0xc5c0bf8b4b06b6)) (q (w 0x3ef611f82b29697 0x4327dfc23f0bf1 0x16f41894fc18bc6 0x2a146f888029f87) (w 0x3f160e2895e9be3 0x2c0a7e3c54d08e1 0x2b0429a4b03950a 0x21f428686611f93))) (q (q (w 0x19865428df11606 0x1986330898312d9 0x196c330896b0d11 0x2044187886e8cc3) (w 0x25b67d686b292d7 0x6aa542cf7115c1 0x19d43304b03842e 0x37c62f186288cc3)) (q (w 0xbd41ab8fbb06b9 0x3eee0b785349f5b 0x9c7e5cea910ed 0x3d2c2b14fcd8cc2) (w 0xc3c43b4f4b8aba 0x3d2a7e7c6611032 0x198474b4f4b8cc6 0x188a7e8c661121e)))) (q (q (q (w 0x2e2c2f088431f86 0x20640be8fac9717 0xe1c0d485629f5b 0x3ec1c688d49f87) (w 0x21dc5588e470202 0x3eb437886e502fa 0x3f44449892908d2 0xd527d6c6611032)) (q (w 0x2bd44064fd384ba 0x143ca4fd58ff6 0x16228846f1216 0x185431d863f0b01) (w 0x1a4c0b283590d6a 0x3a2c3638537060a 0x1adc75f84190822 0x1427184eb09ca))) (q (q (w 0x299c4a7838f009a 0x319a30ac4510a1a 0x1a74137837f1bce 0x36ea485c55f0aba) (w 0xf842b14c678cc6 0x39526ddc9b106e2 0xc3c7814de7837e 0x271c0ee4e559faa)) (q (w 0x2b44326890a9d17 0x242e2da866316a2 0x3d2a781cb8b10f5 0x5c00c801306d2) (w 0x21045e48fb509aa 0x19dc4bf89b5080e 0x349c331854110f6 0x17bc76a4fd79e06))))))) (q (q (q (q (q (q (w 0x21ec4208b931dab 0x3f5e7eb8f031a4e 0x3f6648685931209 0x21aa2f7c5ef0b05) (w 0x2f2c0b284e303c6 0x3954485885f0562 0x150442b8f828563 0x1ffc42f8d2702fa)) (q (w 0x39547d68fcd0562 0x2002158ce551f72 0x3c3c0f14f83861e 0xc3c4e48165101a) (w 0x2a9c0eb4f0f8562 0x371c0d088d9138e 0xc3c50e4dc78a82 0x3eb47878f831b8e))) (q (q (w 0x3c3e7e682b11caa 0x2a9c40080851d15 0x3c3c17b82ef05ea 0xac64b58e550562) (w 0x349c43d817d1101 0xc3c4378fd71e06 0x3f3472a82b10646 0xc6c43242b19f5a)) (q (w 0x3bc026841a8647 0x299c4a78533017e 0x13b4286845108de 0x21ec435882101df) (w 0x106e15881870dca 0x22061c381a31ba9 0x25ae4068a7d1001 0x1bc47d68a1d1b8e)))) (q (q (q (w 0x29f67e6841b0562 0x2c062288b011219 0x164c4828af51061 0x23641914e559602) (w 0xc8e3788e550a82 0x33141388fbb0fc1 0x1434411888709da 0xc8c5d58887010a)) (q (w 0x223c44b43238de2 0x1b9422883231e7e 0x1f442c987b88647 0x2adc155838d01f6) (w 0xa145538e8a871b 0x371c04289b3071a 0x11a453e83230cce 0xac437286f11f5a))) (q (q (w 0x20ca191cfcd0836 0x2454764888b15ea 0x20445d88907010a 0x774042896a871b) (w 0xd3c17782f5154e 0x106c1c6832305ee 0xac43788fad1f9a 0xc8e2868c6a8563)) (q (w 0x243a1c6c2390bf1 0x2ac420dc8931d2e 0x3f2c2c68877123a 0x20647e786f1127e) (w 0x203a4b5c2b10cc2 0x21b253ec8171216 0xc3c662c8751216 0x1bc45804a7d94fa))))) (q (q (q (q (w 0x205c48d8ab11122 0x163c53e86f110ea 0xac44b580270b22 0x2dfe0be8b7e94fb) (w 0x3956745823f0c45 0x271c0428b930b6a 0xbbc41088391062 0x2bd4187886a9e1f)) (q (w 0x164453e8fd51e1e 0xac44b580270b1e 0x2e4c4e38e549e1f 0x217c4488967010a) (w 0xbd41778f0f1002 0x9c2c7859114fa 0x24324b3c2b112d6 0x1bc441c889114f6))) (q (q (w 0x25ac013859112ce 0xac42288a7d05ea 0x16be2d785868563 0x6fc694831b1bbd) (w 0x224c43b89678506 0x25ae33089291fa2 0x2e4c17b83131da9 0x3956694831a94fb)) (q (w 0x24fc76ac27306aa 0x224c55c891d0b1a 0x21dc7548fd113d2 0x18b45914f0f8cc2) (w 0x3eb6330841a9f07 0x3aa455c858d1239 0x24fc7d6866710ee 0x19844b58f0f0de2)))) (q (q (q (w 0x198417a841a92d7 0x9fc758441b92d6 0x3c4c363496b9af6 0x18c4533837509ca) (w 0x26c478f8eb108de 0x26221bac4511af6 0x3f5c437498986c6 0x3ac446829c9573)) (q (w 0x18547d7886e9d63 0x163c7d78cc48c2b 0x20e46b280270c2a 0x11bc63584e30d6e) (w 0x208a30ac45114f6 0x242c444858f01de 0x359475886151122 0x11446044615804e))) (q (q (w 0x3ac61398ca89acb 0x185630a890d10d6 0xe3c271867f1971 0x21bc14e8a6708de) (w 0x11444388cc50b1e 0x322418d429d804e 0x27240b2853509c6 0x199c14e827306aa)) (q (w 0x259c5d8891a853b 0x9c14e88750d32 0x3b5430a886b053b 0x185414e890d0c2a) (w 0x44c00e8d3c853b 0x253c7a583f1022a 0x15044d8837108de 0x217c436886f01d6)))))) (q (q (q (q (q (w 0x3f4a30ac45110c6 0x3e1c4458149062a 0x4824e4c11b01d6 0x3af469e4cb982ca) (w 0x4540898ed59362 0x14d42758cb91e1f 0x27244c48f7502ca 0x17fc01385910b26)) (q (w 0x13c42374cb98d7a 0x20bc76ac4511daa 0x59409081150226 0x27244c48cb91eea) (w 0x16442ff86bd0c2a 0x3c624e4c0270b26 0x150433f828310ae 0x245265cc86d10de))) (q (q (w 0x272465c869912ce 0xa7401385930b22 0x27262c7886e853b 0x2482662ccc51e06) (w 0x3ac46624f039216 0x30844a14cc5804e 0x331666288751e27 0x30847d6c1f31259)) (q (w 0x33142c885ff1572 0x371c4964ab9804e 0x2ae465c8c21175a 0x33142c985910bfe) (w 0x21aa14ec29d004e 0x243414e8eb10a1a 0x3b5255cc29d0a1a 0xd8409081150226)))) (q (q (q (w 0x3dd40b2882f1362 0xa742868a9110d6 0x331655c80270b26 0x331465c86991209) (w 0x9c55c85910b26 0x21ea55cc29d0a1a 0x2ae414e85050a8e 0x3c4a14ec2b10836)) (q (w 0x2ae401385931d62 0x331614e82b10836 0x24b41aa825d0291 0x371e4f78c21175a) (w 0x3ac66108f031285 0xc5449681491241 0x17fc2c88dc71842 0x2ae40138cc51d62))) (q (q (w 0xa7614e82b10836 0x3c2a45fc1b7117d 0xbd417b8b9312d2 0x143430a429d853a) (w 0x21d443585450b22 0xaca30ac0271a4e 0x331618b8ab9837e 0xad26e3c0271762)) (q (w 0xc541d2836b0516 0x52470b867f037e 0x1644331888b1102 0x3ac7c28f871c2f) (w 0xdd47d14eb18236 0x3c7c31886c70ad6 0x31ac08a8113071e 0x9c228894f0926))))) (q (q (q (q (w 0x7cc48343759af6 0x143448685911dab 0x22421bac02706ea 0x3ac41ba8bab1c2e) (w 0x18546e38615004e 0x1b94378841b0562 0x259c69342b1853a 0x106c01385451762)) (q (w 0xdd6158829d0de2 0x185643a85911971 0x32e648d85911229 0xdd430a869912ce) (w 0x1bc420d80270562 0x16447d64375853a 0x106c0138c7110f6 0xa7614e86e50de2))) (q (q (w 0xa7415882f506e9 0xac62718f38853b 0x21ca1bacad104dd 0x3f0220dc1dd04d6) (w 0x28e44af4967873a 0x114452288a092bf 0x772568c29d10fa 0x16f453b4dc7836e)) (q (w 0x17ba53bc5e11a3e 0x17be33b81fd154e 0xf0a535c37f14d5 0x43430b8a0b0ffa) (w 0x1f1c1d281c1146a 0x36d4584810101f6 0x21843338803010a 0x185e2208df08383)))) (q (q (q (w 0x300c22385bb0c55 0x1a7434f8f9b0c2e 0x2b546b286b4946b 0x28d42a286670382) (w 0x2b44430858f114a 0xa7433088ad004e 0x26e407788a08383 0x163c56888990382)) (q (w 0xa7433088ad004e 0x22c47bb8d8281df 0x229451a8f6b01de 0x22b4013858f10c2) (w 0x3be5688661053a 0x18ac62183bb1f39 0x297c17882610c46 0x3ccc2af864d16a2))) (q (q (w 0x228c2da88610342 0x2b44333829d01de 0x2a9c2f8858281df 0x1a7434f8c0303fa) (w 0x2ac440141c18c8a 0x3bac35a43bb90c2 0x7043338f7906e2 0x15040d08a6d157a)) (q (w 0x7046d189b88383 0x22947bc83710776 0x164c2c888611146 0x2b4433380ef1156) (w 0xa74456802708a2 0x236403340ef8cc2 0x3d7c43040678c9a 0x9c451858f114a))))))))) (q (q (q (q (q (q (q (q (w 0xa745688661115a 0x26e45608aca8383 0x7040d083bb1546 0xa744308ad10cce) (w 0x17fc6388b9b0a1a 0x1ab434c41c181de 0x22940d085410abe 0x22ac2c985911146)) (q (w 0x2b4433388610382 0xa74456802701de 0x16f40fe40ef8cc2 0x1a7c65186b70383) (w 0x35f214ec6b50c9a 0x8d431143bb8bc6 0x3545214235847e 0x19865088c3c8bc7))) (q (q (w 0x20c251ac1651c61 0x2aaa521c90514f6 0x44c5e34a6d8bf2 0x2af62828c3c9563) (w 0x3bfa568c8a910c9 0x5dc0908e8d1cba 0x30f256ac451167e 0x3c8423849a99352)) (q (w 0x3d8259fcf2b08de 0x10c45ed4ca38a3e 0x14341848f689acb 0x35f607782db1af6) (w 0x352456182e10531 0x35246be8bc69a93 0x48427581150226 0x11440bb8a871d1a)))) (q (q (q (w 0x2a1e6bd850d01de 0x2f6a6a4c33b01dd 0x35244354d7d87de 0x368e13e89e09a93) (w 0x29b26f8c40114b9 0xb3417d4a6d9f6a 0x37c66f886b09c2f 0x187a746c24d1ef5)) (q (w 0x137c233461f8ba2 0xa2453982d701a2 0x119e28d8e4481a3 0x2aba26fc2831751) (w 0x12cc76e4aaf8cfa 0x39163358fc29753 0x30d25dfc365177d 0x61c07a4c35840a))) (q (q (w 0x2de62c88b7881eb 0x3aaa69ec3611a79 0x19f46694eab8cf6 0x3ac63408ee699a7) (w 0x39aa4e0c1871381 0xd8c75b4e6b86c6 0x3b763718f969d6f 0x390a5c5c6eb1715)) (q (w 0xd845ce4e438cda 0x3afe1b18ebe973b 0x177a6c0c0151b01 0xd8c74945df8b2e) (w 0x3b9e3788fae9d27 0x325230fc5990c3d 0x1b946104c958ca2 0x2a766358a9c9dd7))))) (q (q (q (q (w 0x360275bc0471d6d 0x27dc43d4d8187be 0x241c6bb88329dff 0xcee19d886a9e07) (w 0x11ca77fcd491dfd 0x35f43064f13828e 0x223e228888e9afb 0x225c4898a7b1f65)) (q (w 0x2a1a790c45113ee 0x2a1e28680ef15aa 0x1ad435b869f0381 0xc8c54388388383) (w 0x3bc6bb8d7b1cfe 0x77c0ce8da68647 0x92412b87eb0106 0x20bc0b482e30686))) (q (q (w 0x7cc483858d120a 0x242473f8adf0dce 0xc8e07786bd0646 0x5dc373cf7d0a69) (w 0x3bc19188870a1a 0x2bc456b80ee8647 0x2a1e191865b0cea 0x2a1c4bdc97b13a5)) (q (w 0x3c8477f865b0646 0x2a1e69b844c8647 0x250c379858d1f59 0xcbc32d8e7f0146) (w 0x1bce0778a7f051e 0x39fc2868acb1071 0x39fc53f81f295ab 0x14d427688309b4f)))) (q (q (q (w 0x3c862868f030b1a 0x2a940d086ad1d05 0x3c840514e838d32 0x196c72589d31d06) (w 0x369c0778177051e 0x2b56077817715aa 0x3a0c482858d1da9 0x39fc4e98adf0146)) (q (w 0x196c3798ad51c96 0x2b5a379ca7f051e 0x196c53f8d3b1c9a 0x3bc32d86f312f6) (w 0xc8e77f83230de7 0x3c324bdc4030d61 0x3a5a53fc0ef0646 0x2b56191890f0646))) (q (q (w 0x2b5e15e83050d99 0x2b7e08686550b9a 0x34ee32286510579 0x2b561918ad51125) (w 0x1ae26d3c64d0d71 0x393627183711e8e 0xc8c4a38a7f121d 0x3a0e191887694ff)) (q (w 0x3a5e40c81691075 0x22a40fe869f01a1 0x82c30540d194be 0x28446048c9e9dab) (w 0x24fc43b8edd08a2 0x30261918ad514fe 0x381264fc13f05ad 0xca47978e0594be)))))) (q (q (q (q (q (w 0x163449481bf056a 0x199c141867b0732 0xc8c56a8a7f1d52 0x1fea191cc091d06) (w 0x3c2a1ccc17102ee 0x19d419180d514e2 0xf0a53fc8770cb6 0x2cba56ac12500be)) (q (w 0x1ffa604c66705e2 0x23040984935926a 0x15e402589c09183 0x3dc419149c19632) (w 0x3542608d969d07 0x1bcc53f8e830646 0x1c41b446f394fe 0x34e458f8aa5070e))) (q (q (w 0xc8c70e8892963f 0x1dc435f4d398de6 0x1bcc2ff890f0dc6 0x1afe1918a7f1a72) (w 0xbc452f8f9b1b8d 0x3e32178c667141e 0x1bcc48780ef0d7e 0x1dc66bb89468d7f)) (q (w 0x39246e3ca5f1611 0x1dc434d85350a0a 0x24a441d817109da 0x24fc58f891d0b1a) (w 0x35469c86670d7e 0x29fc75480ef0646 0x21b2191c6f3121e 0x393423746bf9392)))) (q (q (q (w 0x2aa2379c4511362 0x1b3429887718666 0x104420c85370d8e 0x143424a8a67009a) (w 0x139475f49c988a2 0x1254026800509d6 0x143453389c908a2 0x14c459f4a7f88a2)) (q (w 0x15ac73486c70c62 0x299c4e4894f009a 0x2aa601384510a1a 0x2c7e2868c6b14fd) (w 0x208407882e31b75 0x138c3558a74967f 0x47407a4d398cc6 0x14d401580bf02e2))) (q (q (w 0x138c236846f000a 0x383411d863f1c42 0xd8c1c7804d1c22 0x3bc22884950926) (w 0x14142f088430ad2 0x1afc34d86e31b06 0x164358323004e 0x160028d4910f5)) (q (w 0x13407ac3eb1a79 0x12542498533017e 0xac1b889e30a0a 0x37e4271846f08da) (w 0x1514228886b10f6 0x195415b4005800a 0xcec002423b8c8e 0x2cfc077400581de))))) (q (q (q (q (w 0x21bc69385410cc6 0xc8c00280271a86 0x35ec58f433b90be 0x6141218864967f) (w 0x34f61d2836a830b 0x11a4245818501a1 0x150419d88570cc6 0x146938d4310de)) (q (w 0x225a002c323004e 0x24944898925111e 0xcee3718a7681a3 0x215e490858f1259) (w 0x3d5c14f85bb1de1 0x138c521858f0a9a 0x9c29889b108de 0x147c33d832b1f6a))) (q (q (w 0x141424a8493009a 0xc8c22886e3187a 0x22242c7888a8a9b 0x223c2a68856911f) (w 0x346191802701a2 0x2bda2a6c9bf120d 0x23a46f984931cba 0x11bc1b883f106ee)) (q (w 0x114423480eb1362 0x106a474cd7b0d06 0x2424474880d010a 0x106e0df8569167e) (w 0x299c1c78adf0b0d 0x221c474c50d0cfe 0x24124dfc1bf08a2 0x6fc4df841b11d2)))) (q (q (q (w 0x3bc068800508a2 0x29fc483441b8646 0x223c6bd858f1246 0x3bc06880270836) (w 0x2aa448249bf8646 0x26fc6bd8915122e 0x344013841b111e 0x20fa068c32301de)) (q (w 0xdc423684e31bf2 0x16d433184510aba 0x10c558441b95ea 0x1bcc093812105b2) (w 0x151422880eb02ee 0x26fe0778d7b0cc6 0x106c32a899d107d 0x1b8c5db441b95ea))) (q (q (w 0x14068841b1226 0x924549862a8837 0x208c0b88a438686 0x1b8c4da84e305b2) (w 0x106c44b87a1110e 0x16d4331854501de 0x11c220dc5ff01a2 0x134298846f1e22)) (q (w 0x299c4e48c6b092a 0x1514228850d137e 0xb645e3453181de 0x3b1c37981150226) (w 0x198c2a2845101d6 0x63479947a19af6 0x11c416c8371053e 0x16d433184510de6))))))) (q (q (q (q (q (q (w 0x15ae2b584928de7 0x16d437985311f1d 0x221a068c41b01a2 0x344077841b144a) (w 0x10a426d8f5681a3 0x1b8c6568edd1a3e 0x136c3af441b994a 0x32b476e8d1f0852)) (q (w 0x1b8c652841b0b1e 0x3d7c2a18857185e 0x371a20dc6670506 0x163c40844db8cce) (w 0x106c0134531901e 0x106e06880050646 0x1bce0688f5f0009 0x1d7e26d80851b69))) (q (q (w 0x14dc75b841115f5 0x13ac0938a6718d6 0x26c409085350226 0x14344c4845102ee) (w 0x26fe2c788309313 0x15340778d771e06 0x1bcc20d8323004e 0x1a645b48a5e8837)) (q (w 0x106c0d08c670c8e 0x7f2068c0d1000a 0x106e3338a5f17d6 0xdba379c9bf1065) (w 0x26fe00b80190026 0x4540898f3b0585 0x2eac2288d7b0242 0x26245d681bf1ebe)))) (q (q (q (w 0x20c2161c177004e 0xb0c0728ab50b26 0x9c50e800501de 0x32e2161c32301a2) (w 0xb0c7ec49899762 0xc8c06880271312 0x193431f86b48587 0x195414485ee9393)) (q (w 0x28960df8f2f1bbe 0x76c0ee820f03e6 0x9c0428989037e 0xb0c19180d1000a) (w 0x20de0df88368587 0xa2414d85ef112d 0x634276883704f6 0xdc44748dd508de))) (q (q (w 0x6fc33184511362 0xb0c002854111b2 0x29de58f892c906f 0x16444978aa91285) (w 0x3c3a53bc02714ee 0x248c4088ec702ee 0x114423783f106c2 0x5dc75e4a7f9362)) (q (w 0x252c4978817173a 0x20dc2728a7f0b22 0xb0c2a280d1004e 0x26c4228846f07e2) (w 0xaf253fc32301de 0x19fc0df827b1152 0x44c48385c31e3e 0x16443d08ec7022a))))) (q (q (q (q (w 0x221c4868909101a 0x11444d8836114fe 0x15140688005004e 0x1e867b883230586) (w 0x20ca53fc0d11601 0x13b40138a7f0b22 0x29fe191845108de 0x2aa644885911115)) (q (w 0x344013883714fe 0x28940a448378646 0x3442a088d9030a 0x2a7a0a4c0050586) (w 0x59411d81df060a 0x36fc72388d9033a 0x1407782c3010a 0x151441b80d514ee))) (q (q (w 0x2aa408d81870586 0x34401387a10292 0x2432077c32301de 0x52407789070b22) (w 0x34619180d1004e 0xad2077c5911071 0x1abc20d81b705a6 0x6842b08e2f0d5a)) (q (w 0x52634c82f90506 0x5220c2c085102d 0xb0c0028451157e 0x35442342d381a2) (w 0x1416180d105a6 0x1b1c63f8a56800b 0x1443340d192a2 0xb4e13f829a8587)))) (q (q (q (w 0x482356c1130241 0x64c45e47a1822a 0xc2441bcef3053e 0x13242494a57867a) (w 0x29de3c987971c52 0x29dc26481150929 0x2a7e2188a7f8f2e 0x3d82558c69d0d61)) (q (w 0x3ed255ac4f909f6 0x301c5754abf8632 0x301c40e4adf8a0a 0x1fea57ac5050a1a) (w 0x2bde5a587d902de 0x120257dca7d12fd 0x2c061c58ae30076 0x282e1ac82631415))) (q (q (w 0x24944784b1f85b2 0x19fc14e4b3f91d6 0x2ede2868c949697 0x14d45e3cabd10f5) (w 0x1222633c00b17d7 0x2376332869b11ba 0x2edc35a821d0d61 0x319c27188dd10f6)) (q (w 0x14433866515a2 0x115c3878bce95a3 0x10c47358a6706ca 0x319e2868c6b0a6e) (w 0x2d2c17b8fc51725 0x5fc58f829e995b 0x10ec63387df0046 0x2bec43d8cad10ea)))))) (q (q (q (q (q (w 0x14d429b804309c6 0xc5c35681270242 0x217c430866515be 0x15a4002848b10ce) (w 0x5ac4104ad195a2 0x1b7a568cad1163f 0x20fc282832b0bda 0x20947d0800b0a6a)) (q (w 0x36a444b4cad8cfe 0x32e6182832b1162 0xcf414c83051491 0x20846dac2e31a93) (w 0x36ee33f885f10c2 0x1b1a6e3c0f70a6d 0x3ca43188ac31dca 0x8c3be829f0536))) (q (q (w 0x10c2188c6714ee 0x48429a8e6f0a6e 0x21d443d86ad024e 0x218c438885f15be) (w 0x36ec19786f10dca 0x2c7c56885690916 0x254420c8ef88efb 0x125424c885308ae)) (q (w 0x10662868c6d1cde 0xa6418d81c51dd9 0x19fc16c82f71726 0x169c3008c7295a3) (w 0x13e427d8e1a95bf 0x1df63be87fe98cf 0xd026ddc6e31225 0x1b4c6f9c33d1d1a)))) (q (q (q (w 0x1df63be886a9c23 0x2640b0841f0171 0x38a60238e6a9c3b 0x23b473f89f703e5) (w 0x38e43954e47800a 0x253414c472b837e 0x22b433f82bd04f6 0xc144a6833c9c73)) (q (w 0x22b40bb81bf1c72 0x7be0f78caa929b 0x1df47238a511299 0x13e427d88c4929b) (w 0x38e66cc81d89957 0x243a726c23703f9 0x19fc723894d14a6 0x25d44e9494d8efa))) (q (q (w 0x144ec894d1126 0x36ce6d9829e929b 0x193c34e89af1189 0x27243288cf69c8f) (w 0x6fc33f8cf78d6a 0x23446b58d3c9cd7 0x3a0e32a86570516 0xc6c359821903ad)) (q (w 0x36f415986510696 0x18aa1a5cf75037e 0x2532359c2731dce 0x3e224a6c77d198a) (w 0x254414c8c7f0612 0x39bc31b862f08ae 0x331628688e918da 0x141413d89fd0a69))))) (q (q (q (q (w 0x23c434d8c3d1462 0x238444e8177198a 0x1445988e71106 0x13e427d8fa093fb) (w 0x3aa65a589671d1b 0x138c417800b107d 0x6fc1718ea89d6f 0x5dc2868cd09d7b)) (q (w 0x19fc4438897053a 0x5a45be833c9d8f 0xa6413d8ea91dbb 0x6fc33f8ec71d7a) (w 0x138c7e44ea98676 0x2284458829d0a1a 0x6fc4fe867f1d52 0x924680429d8676))) (q (q (w 0x20ba680c343024e 0x63476e8d0102ee 0x3aa614c829f04f6 0x257a75ec1bf0cfe) (w 0x5dc2868537085e 0x6fc75e8887112e 0x2954474495f8676 0x3af643e88a11162)) (q (w 0xcec14e82d912be 0x3adc67b429d837e 0x32b24afc1bf0cfe 0x138c27c882f1582) (w 0x1a6c4da86b5080e 0x6fc4fe82e312be 0x257e0df867f1d52 0x19fc4af82d91d51)))) (q (q (q (w 0x138c735495f837e 0x3d4a656c8970016 0x1ad420385270a3e 0x32b434d89b5187a) (w 0x33de12986d2995b 0x10c41a1833d14fe 0x143400585371cde 0x28c2735c1770ad2)) (q (w 0x13ec46e81fd0512 0x3e7c293851f1ea6 0xb647358897187a 0x21fc4438891195a) (w 0x6fc4fe895f111a 0x2cdc4e4495f853a 0x175c3ac8583179e 0xa6c36382070b9a))) (q (q (w 0x3ca431b862f08ae 0x22c475e850d11d2 0x228445388990cfe 0x32e47da49c990fa) (w 0x2cde60188251582 0x26d435a840709f2 0x19fc4e486bd0d36 0x2cda4e4c8a113fa)) (q (w 0x2cde35e84f909f6 0x9ec59b88dd1e61 0x272416c8ebd0532 0x257c43e88a11156) (w 0x6fc33f89fd053a 0x23a41b28cc4853b 0x20fa4afc50d18d6 0x6fc0bb895f05c6)))))))) (q (q (q (q (q (q (w 0xf861f08d009393 0x20bc0df81771392 0xb8c7058edc9393 0x27f437189c893fb) (w 0x3424e4c67f037e 0x39bc474862f08ae 0x221c44b81770a1a 0x1b8c4e4888d10fe)) (q (w 0x3460df85690bfe 0x2c741348a1f0fcd 0x17bc0c688d903b2 0x9ec32a82890536) (w 0x1af40df8b3f1462 0x3a3435c49c98d36 0x17b40c681d9042a 0xa244ab829b0bde))) (q (q (w 0x1a6c0df827b0caa 0xf8258ec1bf1462 0x17c4e48b1d05b2 0x6fc4fe8177024e) (w 0x144fe882f0cfe 0x21221f0c1bf0cfe 0x287c3f08075074a 0x23442f788d91756)) (q (w 0x6fc32a82890516 0x1d644388910d36 0x27262a081a315c5 0x1bec1f080751461) (w 0xa740df868301a2 0xaf203ac77d129a 0x1b1c18285cd12ae 0x1434474862f12a2)))) (q (q (q (w 0x31d44e540d18cfe 0x7642c9824904d2 0x1b3c0c688d91e7a 0xa244ab829b0bde) (w 0x17c518827b0caa 0x22c434d8c71024e 0xf8656081bf01a2 0xf8416c8f3b0531)) (q (w 0x21f445080d11162 0x6fc4a6829d00ea 0x28c447840758efa 0x238444e817712be) (w 0x1d4321866513b6 0x1d63be81bf000a 0x23440c684251c71 0x9ec32a89570536))) (q (q (w 0x1f41b5429d837e 0xa2c14e88d116aa 0x234214ec67f0caa 0x20da1f0c36f06d6) (w 0xccc41b45ef9ef6 0x43a4a6c30911d3 0x331c19981210226 0xb943ab410f8532)) (q (w 0x33dc1a1433385ba 0x63c45e4957867a 0x190c1a5495f853e 0xae21a5cdbd15a2) (w 0xd2c37886e5053a 0x3baa14ec1bf0cfe 0x34444b434b94fa 0xd2c0df829d110e))))) (q (q (q (q (w 0x155203ac77d00ea 0x7847bd429d804a 0x342568ce1112ae 0x9f414c4b1d837e) (w 0x293c6d98342967f 0x287450f87d90106 0x205c34d8665037e 0x2bb43eb4a4f8676)) (q (w 0x19fc2a089c916ba 0x1a6c53c8a4f16bb 0x20243328b1d103a 0x1df4401880d000a) (w 0x2032527c0751002 0xd2c40e81bf01a2 0x17345a1849298eb 0x293a5a1c6cd12a2))) (q (q (w 0x1df63be807518ea 0x19fc3be8a531031 0x1d600280751012 0xb8414f82010685) (w 0x293e0b5883a8efb 0x319a343c6710d0d 0x319e18f8afb1f6a 0x121a343c6e10d0d)) (q (w 0x20ba370c8d10762 0x32b603a8c7581c6 0xda265cc0e31041 0xe2c1c480170032) (w 0xe2e54f8ad08713 0xe2a54fcb1d1959 0x14340bb8e6f18d6 0x5dc286800b0a6e)))) (q (q (q (w 0x32b60bb833c8717 0x1d40718a9f1041 0x33160028e98953f 0x2a7c4438b1d10bd) (w 0x1cae3958e4a953f 0x36aa4bac97513a9 0x8c458549d5860a 0x195c3708e8299ef)) (q (w 0x1b860df8a310caa 0x1d40718a9f107d 0x3543708cb89a03 0x149c6fe4dab8cca) (w 0x13ec7d08db38bda 0x1a6c0718dab09f2 0x125c2858e289b57 0x36ac6804e11892a))) (q (q (w 0x331603a8cc500ea 0x217a680c5cd1bf9 0x276c03a80d50dc2 0x2a7c44b80051106) (w 0x36cc7a946e1998a 0x220c37084f909f6 0x331444b869b000a 0x384409246e1953e)) (q (w 0x13e427d8f529b57 0x3846370880c9b67 0x20747088b1d0ffd 0x1e241bc4e118dc2) (w 0x15542a9875707e6 0x63414b863504fa 0x924112825303b2 0xb8c0b88343067a)))))) (q (q (q (q (q (w 0x1f6404187fb01da 0x203c50e8803143e 0x204c5ae834b037e 0x1a6c00288090cca) (w 0x1b94633434b902e 0x1ffa3c4c6770cca 0x203440080750696 0x249437088191c22)) (q (w 0x1a1c708434b9c22 0x1440486650696 0x95c3ef434b8dc2 0x1b860f9886a8d0f) (w 0x249607e8103100d 0x20da0f9c1f310bd 0x108400b4a1d85c6 0x11842434b5d87fa))) (q (q (w 0x38a6171882e98cf 0x21ac1208b451191 0x2ae443542418696 0x594714833d060a) (w 0x9cc6f342418482 0xd1c17b88649573 0x228455c886a90cb 0x221c370834b0482)) (q (w 0x19ec18c8cce8483 0x2ae607e84828dc3 0x70e5c983470385 0x303e1aa8c0f0c55) (w 0x36426f3c67b157d 0x19942da83831b12 0x38a60768cc69b13 0x199427c845f08fd)))) (q (q (q (w 0x19ec5118a6c9c73 0x22ac43a8e4b863e 0x3a0e27088c49cd7 0x147c4bf89e70db5) (w 0x33c43328f61156a 0xbea4f3c31f1b3e 0x138446e86b5027e 0x1b64601864909f2)) (q (w 0x33c47bb86651b3e 0x19ec72942fb8d36 0x19943704e99863e 0x3aa646e8dbe8dc3) (w 0xcac17d4ebd89f2 0x28fa763c28f0dc2 0x195c15a4edd810a 0x113c60b4ee58c92))) (q (q (w 0x305e4ae84950532 0x25a617b89691725 0x3082775c2731952 0x18cc5a74c219d32) (w 0x14a40b04b4f889e 0x14a604b8e1d02b6 0x194470ec1990551 0x9cc4f7896d0636)) (q (w 0xdd40d6496d85ea 0xa0c6548ab71052 0x20a617a896d18b6 0x394e17b83131ca5) (w 0x107c2de82110c4d 0x1a6c1968e208c4f 0x3a6631b8a66865b 0x3782776c0e3024d))))) (q (q (q (q (w 0x38c6b94de1897e 0x165434e83889ae7 0x1a7469045959a42 0x3bfe327847e9df3) (w 0x199424380d51e71 0x15943db84869e07 0x3c2e67889a88f6f 0x19ec68f862714b1)) (q (w 0x2adc0d646278bce 0x6b617a828318b6 0x22fa0e0cb930381 0x19940e081f104e6) (w 0x303a786c66512da 0x244a607c2730882 0x13ec7474f0b9e16 0x3c462ca8f0f89f2))) (q (q (w 0x26ba78fca030f8d 0x2bec72549af897a 0x228448986651e1e 0xbd45d04f2190d6) (w 0x71c1d4858a9743 0x1e2c1bc41c78be2 0x162e0db8b928753 0x106a0fbc1f714d9)) (q (w 0x16f468f45f19912 0x322633282d9136a 0x18dc795c5171d11 0x20cc0b588109e73) (w 0x217c41488609e77 0x13bc29c48298cca 0x3d1e19983429e7b 0x279e43089e710f5)))) (q (q (w 0x120c09684611a69 0x2cec55c87ae9eaf 0x3ab41aa88650386 0xc5413284bd1682) (w 0x70e43086650382 0xf4c61880630e1d 0x49c35687a110cb 0x14dc7378be301c6)) (q (w 0x312c41087a18a1a 0x1ffc35f886f0a7a 0x14d427181c31c22 0x1af443888630bfe) (w 0x70e4f3885f0a1a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979255381),(4,14563614787),(5,4685909894469454929945),(6,1805979735667294212),(8,116560313385109),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,80273342496796),(19,66527433515093),(23,62871669684270893737582734),(24,139104395731097),(27,66800826099900788803485832),(51,139105067114665),(52,92919940604008),(58,9335092931777203462164),(72,1035950524204638342),(78,1067410293070250020),(81,761165517469425716),(104,1040422781911310423),(119,1080930438069674012),(122,3689713644246086500356),(123,4685909891720273322016),(124,207993875794555023565875363844),(134,130857387475110),(135,67294216025402851394508345812082434068),(136,1040456870329131143),(160,725132872629526557),(164,1139536612960936105),(175,4685981960860726591535),(194,1080956828496298008),(195,548888),(196,140204713033921),(197,12953444521),(202,1315079681447600132),(203,1315106069726666756),(214,76473561128660095622021288),(217,161631296610310),(218,161635054764071),(221,9076883578782177681577),(224,77380587606848379209392302),(225,23386847569632149845349865244190426394553748029472),(227,9076838540037728886919),(229,508963938873499696),(232,508942496181723153),(241,572010485164728352),(245,12839352759550854438940),(246,10884056434532395089986),(247,4649056922773817245740),(249,1144046262251061300),(250,122106193731489567728967709),(251,42540468506038256780661740131998736564),(252,4685981958111746596951),(253,468430992672546863),(254,12483674284),(262,7969876220142590550098),(265,756688859836784772),(278,508963937866604583),(282,1153054011597119655),(285,1859774),(286,14899601568),(288,9372085527155850346583),(291,140750441848977),(296,18611342099260499994968268333807706157),(301,2271773491464582780496249394085892),(303,7674633757517434462344),(311,132504104681649),(316,1157565308410200279),(320,490925348289396781),(334,3837377684772436910085),(338,631424986976139899957829845014),(339,103366241058964),(344,633901773564567401644704571412),(345,1556646),(349,118208842694809),(352,9335137974922853712048),(353,139102449369175),(360,119859452272786),(361,29139474219027),(373,1139516819335151644),(376,9335137968324374331528),(381,5192928284428313553111804684959808),(382,138551351550132),(384,436895897461628957),(385,16712114369),(391,1153060605781155993),(393,140200686117036),(397,12953575596),(401,139096274690133),(406,9445881522748867182783),(409,14905446628856040898589),(412,2398355981899418304541),(413,1148557009375518889),(418,17181909207),(421,1139537711398584407),(431,80273342496835),(436,108311694327940),(437,109411205955716),(438,116008275722372),(439,124804368744580),(442,77380587593330981445533873),(444,1459212463857246212),(445,1459221259950268420),(452,1031444175731146949),(453,2576145824943828100156227550879769),(454,1080995317645164721),(458,1468229559387799623),(459,1468220762757849094),(460,83569393803297),(468,1837514832556367876),(470,1035945575865442438),(477,1108018014988288207),(488,16510263462),(489,15053020595190753755202),(491,112709740839044),(493,9002970478057132277913),(494,113809252466820),(496,1040424432454123652),(497,120406322233476),(498,7305671841799350550630),(499,136905574195393),(502,972877036589940889),(516,1107991623890280617),(522,468430992672694351),(524,2576128492271751800856474963673110),(525,9445872497403442348204),(531,569517103277352646072947966097),(533,131957436235919),(543,1513271053555212304),(557,14351972260597132320786),(563,140202431144134),(565,9335137974922853712041),(571,103908211294240),(576,990910679573102740),(580,9445881522748330311893),(594,122060287959238),(597,140202229817479),(600,136904097587413),(621,1139510223205376148),(623,117110136447109),(639,16913244372),(641,1067443828376248418),(651,454899300049502253),(652,436884902009765913),(660,628938224498878040071654744200),(664,8486529178192438960152),(671,213861857525859),(673,15436906723),(675,140202632085568),(678,1035953266741813344),(685,5192923329947630627136762545610900),(688,129757741613220),(691,247607957346947703477347958790),(693,4095650118955552137298),(706,468429892288651341),(708,1153061707843117231),(709,1139516821281775783),(714,77380587593330983257678030),(719,106114214731924),(720,1012666085185398941849200246788),(721,3837377684775725842509),(722,972894627769155717),(727,76775866424604137023193254),(728,1639371844329504812),(729,1639370194458083372),(738,15503532179),(739,1080994217999302828),(740,9298240007366002417800),(741,77380550699847784177729740),(750,13503521126143398363182),(751,279807395833728110513388732462),(753,118757524643861),(757,1153054009650970799),(759,8194355953691415560143200380420102),(760,9445872508950931742894),(762,1144046262788341966),(763,1144046262788341934),(764,1080995317645164718),(765,1144046262788145326),(766,1144045712428351662),(778,626470202548837753200977977444),(779,1153054011261837488),(783,279808000370424893023302664236),(787,9445881522748665749693),(798,1148555906575147156),(816,9445881522749135487096),(835,756683909819277361),(837,1139547611097399511),(839,17181909208),(840,12950091770787864870978),(844,125906699329705),(854,391830761445163027),(857,77380587593319436573442217),(859,1153060608667254972),(861,382838957635182617),(863,1035953269896061033),(873,14905541226988472623148),(877,1153061708313116862),(878,1144045712428294318),(880,1148557009375371457),(883,6641264767382044704800),(884,140204444229813),(889,1035953266741813276),(895,1751936540138848260),(896,1121527164602957921),(897,1769950938648330244),(898,1787965337157812228),(899,54406975053911631593898016),(900,1751958533056086060),(901,1823994134176776196),(902,3318039),(903,1842008532686258180),(904,636377351706831180215142916232),(907,3252489),(908,3318025),(909,3350793),(911,3219725),(912,3318029),(913,3350797),(914,3186959),(916,1153054008711389337),(917,136905574113449),(918,10847153946333888954391),(920,3252503),(922,1153060608666992819),(923,3350807),(926,3252517),(928,3350821),(929,3186983),(931,3252519),(932,3285287),(934,3350823),(935,1769972931565568044),(936,9113551859458491334792),(937,1783483730447679532),(938,441403896880578610),(939,1819512527466643500),(940,1842030525603495980),(943,76473450461699854371594388),(944,3285297),(946,3350833),(947,14352044320389790793794),(948,572024230469156911),(949,3910998008641085620268),(950,14499618272979467206722),(951,14794766178158820032578),(952,4538191810746502094868),(955,3350845),(958,292763115857379348),(959,3350847),(960,118760209195161),(962,3252549),(963,3285317),(964,77078356093382531784835096),(966,3187015),(968,3252551),(969,3318087),(971,14942340130748496445506),(972,14647120165776485146642),(973,14610298737421724516418),(974,14757800630218742456338),(975,752161617823416390),(976,172882053737953332913327948546319094882329),(977,468429893160902701),(979,3285329),(981,16711983319),(982,80273342496875),(983,92368775725188),(987,332154806985943009991273135773549839351976),(988,1026900988382969956),(990,954843394345042004),(995,864771401797632064),(997,38387564232378275183771710),(998,138548264091780),(999,1143994578694602878),(1000,1080944183911415920),(1001,963850593599782998),(1002,1035908187637710950),(1003,684627416702812184),(1006,96768365985801),(1010,657604719426961424),(1016,118208842637460),(1022,125359158239381),(1026,135256373444774),(1027,80273342496864),(1034,51083277775852372818173976),(1039,200118431785009),(1043,9224227824150620029075),(1044,77380587593322183673774132),(1051,2150185501824687082370019671310342),(1056,1148557008569901247),(1057,1148557009375518910),(1058,127008023134361),(1059,125906229469332),(1060,810728206269186100),(1061,127008962699433),(1062,125908847091925),(1063,125908376821907),(1064,1134976930924896321),(1065,572017632124526614),(1066,127008022667411),(1067,9371981942711529709673),(1068,125908511531156),(1069,752167665607172197),(1070,544996034964398118),(1074,152464114477142015958780054168560415612934),(1081,1409190),(1088,1099005318040723589),(1095,8486529193585601749044),(1101,8486475169637500076200),(1108,1564844),(1114,54429382639636),(1116,138542827675701),(1118,2150098844208105591415719610859524),(1119,8412526042313250930857),(1120,604183655912792297256621645972),(1122,1117012568181407864),(1124,15503532164),(1125,292763116058705949),(1126,127008761233574),(1128,127008761233577),(1130,1116972980930379896),(1132,1139536614974136489),(1134,9445881522747256512685),(1140,17614319630947836689455665590504161286),(1149,132502493905041),(1157,9445872508951535820988),(1164,224853215207430),(1170,959350843269759072),(1176,815244451487989784),(1178,92369177976853),(1180,752161617890566214),(1182,999908529421893767),(1189,463924093772251215),(1190,21103644618587364169443817899631476742),(1191,51682885672982),(1192,69825297276990),(1193,1148536666665402575),(1194,382835107532316694),(1195,122106193763037305243140128),(1196,572024230469492798),(1197,1153061708313116883),(1198,51682885394454),(1199,2150185501824502583400235148558340),(1200,1148539965267435730),(1201,972894631594729605),(1202,373834506756661273),(1203,132506654990502),(1204,139101174472873),(1205,247613700556247612757293187076),(1206,77380587606848377397354665),(1207,9445872512251077689564),(1208,118760209064072),(1209,495453140528439366),(1210,1121495271315505204),(1211,119307280253012),(1212,119305065365528),(1213,77380587633871627314897093),(1214,977380085454241844),(1215,9408979022452780179644),(1216,8117540287063797440665),(1217,141303955308608),(1218,9408979022454189686972),(1219,1148557007965921461),(1220,1080990369707925609),(1221,140204713124056),(1222,119307280056404),(1223,4464621033075656753200),(1224,972861641279144000),(1225,999898081778991156),(1226,54432134520902),(1227,141295700869184),(1228,2089126),(1229,17114652841),(1230,2089138),(1231,9335151512112632447172),(1232,977386682524008512),(1233,1017919075747807296),(1234,1108012517094514854),(1235,14429962418),(1236,1153061709319602272),(1237,127008090284242),(1238,544992186538844167),(1239,1139527817807634585),(1240,47834460618772),(1241,869294245496037512),(1242,9445881522748867313852),(1243,2089141),(1244,1139514621720789020),(1245,122060287959175),(1246,1139514621721649215),(1247,124809201172684),(1248,272378244514514771672616288260),(1249,689132662241525788),(1250,10268868753),(1251,106115355779241),(1252,1040457422299537541),(1253,42041906573270440252408935167459459104),(1254,96113661366432238636785710),(1255,756688860037677108),(1256,16712114228),(1257,16712106200),(1258,105016044560416),(1259,9445872508951536042172),(1260,139104663568468),(1261,139104663273524),(1262,9371635122109512581172),(1263,8855126288044705611828),(1264,262470492037476332793191841836),(1265,9408979020804116955332),(1266,1148550412171165868),(1267,77380587593322183674282048),(1268,139104663568436),(1269,118209446748295),(1270,1098995419684708499),(1271,9445818439365111021737),(1272,118210855846020),(1273,139104932790465),(1274,16510238783),(1275,17114833145),(1276,102266125492391),(1277,1153061705292841113),(1278,74355062518095280599146516),(1279,1108020213004820678),(1280,17114316978),(1281,12752068743),(1282,12953395335),(1283,16510337171),(1284,9150269673680505856085),(1285,5192923329947298464133601450786961),(1286,572019281996005438),(1287,134153036538004),(1288,1148554259388268664),(1289,118761014739080),(1290,122610379292876),(1291,105015844151461),(1292,119307280253014),(1293,118761685926023),(1294,2150185501824687050840972848168966),(1295,626473226744648405331644784657),(1296,671089676497076253),(1297,12752117929),(1298,140203236098217),(1299,16510361778),(1300,1108004270018969779),(1301,69825498669118),(1302,1728678),(1303,9335052421375286984858),(1304,17114218662),(1305,46733808001044),(1306,105014165512252),(1307,136901815607460),(1308,9445872508950126370985),(1309,572008835561537558),(1310,14429864102),(1311,1085473624411127944),(1312,16711876821),(1313,633898146602046584692788396064),(1314,7083986620203070390325),(1315,65289225819766613115871252),(1316,16510337075),(1317,3984965149814021595204),(1318,125909249728676),(1319,1116958684795379737),(1320,16711999701),(1321,16712122581),(1322,45633759518740),(1323,21103644618587364169430307100682256390),(1324,9445881522749001547998),(1325,4686026999605779816518),(1326,633901773896676373164203933900),(1327,139100905971886),(1328,136905574113495),(1329,11990861078954968186946),(1330,454892702778204165),(1331,572010484829143110),(1332,118210453381273),(1333,1139544861513105613),(1334,633902378470275652120437309614),(1335,76473634987712128721838227),(1336,135256306262164),(1337,9224471042172615540923),(1338,73753182891143736221933650),(1339,551275048751903001356574278560723528859654),(1340,684600474036609048),(1341,436895898602479645),(1342,1148557008704118973),(1343,551275048751903001356574278560723528859673),(1344,972891881876037785),(1345,140754200461543),(1346,6641512467010817769524),(1347,72543519111683178518225031),(1348,1153054011731607725),(1349,626455997485976331974442393747),(1350,140204578291884),(1351,508960090515308561),(1352,98961750958101),(1353,114905475416096),(1354,508960090381033489),(1355,88255422209552704338296836),(1356,414377898519330836),(1357,127006949048406),(1358,314473646348514927369418973228),(1359,76473081297118853446950937),(1360,8412688191692588884104),(1361,134153036538020),(1362,1139536611954204808),(1363,1040433780048076967),(1364,8855473082259047522356),(1365,9445881522749001547966),(1366,554002134774620228),(1367,130857387729111),(1368,9445872510601273245915),(1369,127004935749768),(1370,1139532216055480488),(1371,1098981675319574661),(1373,382835108740366361),(1374,140754603188319),(1375,9445881522749001294017),(1376,105559626096665),(1377,69825297104947),(1378,436895898602283028),(1379,138544974929945),(1380,1135000025098764425),(1381,436900846605959197),(1382,8412688191693192757380),(1383,122602056810528),(1384,122106193763037305243082784),(1385,869299194305052817),(1386,7674737355143680040982),(1387,9076599816266760175710),(1388,1126004373065261210),(1389,34156250018197383458308128),(1390,436895898602283033),(1391,5132053810960900509428407146889297),(1392,6641264762434041053204),(1393,1031448573777313925),(1394,139100369002644),(1395,572024229798355023),(1396,238708374114467845),(1397,1144031964371361887),(1398,9224480056518695886995),(1399,1148553160883421371),(1400,136905708437657),(1401,136905574113433),(1402,76471679218438223237406744),(1403,77380587377115861690359832),(1404,118757524643976),(1405,9408979022453518598337),(1406,311992929939422362203222278210),(1407,79171347292193),(1408,8449626720235536687237),(1409,851279296895164548),(1410,136905708208309),(1411,810701263603138593),(1412,9002857884217687482516),(1413,1067415241476603952),(1414,81917643235378),(1415,7969682565356331638834),(1416,1153054011731583152),(1417,16711868629),(1418,609133602681335011797570863156),(1419,495453140528291910),(1420,4058752127208035762198),(1421,52780920479769),(1422,1040424431178752087),(1423,92365486563353),(1424,1085493418707820751),(1425,572024230469492830),(1426,17114218668),(1427,1108004270018969747),(1428,118761685827731),(1429,106115557138606),(1430,495453140528439334),(1431,9003038032051945513128),(1432,1107994921686679684),(1433,1144046262788087982),(1434,314470321470415540720478142508),(1435,348491518001465393804156142687835212218393),(1436,959359089875525766),(1437,126457998540934),(1438,382843355748802585),(1439,32989308690452),(1440,139104395731104),(1441,609136323133165828765366542398),(1442,118757994471557),(1443,16711983320),(1444,15503605935),(1445,77380587606848379947811004),(1446,140200686010534),(1447,604181237950323944081884602404),(1448,9445872513900143747260),(1449,8855473099851636269140),(1450,1108012517093875847),(1451,7969952822025031950489),(1452,636364051456599911014700556424),(1453,124807187701924),(1454,1076480171736342663),(1455,124806717800596),(1456,15503605895),(1457,999903582626250897),(1458,135255970693295),(1459,1153061709319389359),(1460,16510263471),(1461,139105066721452),(1462,127006345150639),(1463,15503704245),(1464,1040450275138142343),(1465,1359935),(1466,572019282063188062),(1467,8855473082259450224692),(1468,4686017992406793510960),(1469,9408965512753543889007),(1470,135251876954175),(1471,140750441799833),(1472,17114243244),(1473,15053034108739421585474),(1474,9335151509363249086587),(1475,9445881518900375175340),(1476,1153061709319479477),(1477,1148557009375518913),(1478,972894629648466067),(1479,72544293960483971649290372),(1480,1099010815599329485),(1481,139101174472878),(1482,132506520756388),(1483,9445881518900173586611),(1484,1581222),(1485,1157564208629153856),(1486,32040223973969267557703684),(1487,77380587570812985120686244),(1488,9335165016312028504233),(1489,16711663797),(1490,17181909173),(1491,140750441906321),(1492,968391028141875336),(1493,8855464075059792781364),(1494,9372026978707803414633),(1495,1135039062794510441),(1496,1080990362527146085),(1497,116009819324548),(1498,105015508541605),(1499,137997232906327),(1500,1153027619224289425),(1501,1098996520874180756),(1502,1747442840008957956),(1503,32039670540121858879045636),(1504,436895897662758937),(1505,1080994217999442085),(1506,77380587620358628872519861),(1507,1153060604103082079),(1508,9445881522749001416894),(1509,77380587534779238151790760),(1510,106115355779217),(1511,123314603042287727034376258),(1512,69826371133531),(1513,8275537589216073184804686313168962),(1514,4169459613798752714829),(1515,1130538760897487046),(1516,3173137230899041058820),(1517,32946918338680239438708780),(1518,140204444647665),(1519,14429986997),(1520,53332421550148),(1521,572010485097168925),(1522,572010485097603104),(1523,1153061709319692478),(1524,9445881522747390746814),(1525,77380587264511577355419680),(1526,7674777876553801015436),(1527,32038784983802034472189980),(1528,140204712845505),(1529,887268507200036900),(1530,1139531666433941652),(1531,7969930302377627287687),(1532,633902378470284644474674446456),(1533,1117015317564457080),(1534,1139547059596730488),(1535,572019282063188035),(1536,572019281996062790),(1537,981897982156210240),(1538,1144034165945630846),(1539,140204712902849),(1540,1139536062601142440),(1541,1067415241476603984),(1542,9445881489759759892640),(1543,77380587593318886817628329),(1544,106115489988768),(1545,508960089911697440),(1546,2150158273189152981948456065581074),(1547,4949452702198146146315658387169302),(1548,572024230267822139),(1549,118761685901510),(1550,9408965508355497582782),(1551,69827176046639),(1552,9445881522748665634985),(1553,69825296998447),(1554,9408979022453853921468),(1555,604181238061297200769406279688),(1556,1148557009375445207),(1557,69826370871355),(1558,33853944744784538091667505),(1559,9408979022453182972082),(1560,277330608654923736974124138512),(1561,127008492937429),(1562,4132561606655657517102),(1563,3099395315889445421062),(1564,135254830145749),(1565,9408979023553701462238),(1566,140754603188446),(1567,58830852235300),(1568,9408979020803647135934),(1569,1139542110049312935),(1570,468430992873758767),(1571,544994935452770340),(1572,262473817100029646078455365636),(1573,3837386691975785865248),(1574,1139516270989090880),(1575,139101174407316),(1576,1153039714992767040),(1577,1459212464192790532),(1578,31435797993673398306627605),(1579,138553432137854),(1580,486445941273698372),(1581,139101174407332),(1582,1153061705292939440),(1583,468429892825489444),(1584,17614157431096058850378155918396276740),(1585,96114288681857373589422126),(1586,1139543209829433489),(1587,9003002016999425605779),(1588,4685981960860726730799),(1589,8523702366),(1590,69825297129531),(1591,1157565308946219072),(1592,141295700803648),(1593,626471413061253009550160543838),(1594,52780115107861),(1595,1004372544080191591),(1596,1148550411634622679),(1597,468430992873545735),(1598,9445872513900345000045),(1599,572024229395554336),(1600,4501496501875354517541),(1601,108312969494662),(1602,68916630846242718391238756),(1603,227806962269875428960164167684),(1604,77380661434357071902056509),(1605,414377900465856589),(1606,15503909077),(1607,14429962421),(1608,9298118379386046660742),(1609,1148550411634532521),(1610,16845365342),(1611,136348636741648),(1612,58830852235332),(1613,69826370846779),(1614,815244451488366616),(1615,9224358429639392583858),(1616,981902929958592644),(1617,1148540514352070824),(1618,1148557009375109293),(1619,981902380337037398),(1620,140750441906352),(1621,9335169515514951745656),(1622,436884902144081945),(1623,21103644601263457654040081686669410348),(1624,9408947495606255362220),(1625,14905473675745324285998),(1626,9445602264933595480209),(1627,67103352950386161726840870),(1628,92362533707797),(1629,1040450275608494216),(1630,1117025213370474616),(1631,16913244367),(1632,1116972981131706488),(1633,53332488609824),(1634,76473081297118850762317849),(1635,454892702778163205),(1636,109407715909714),(1637,122408425186410819356295234),(1638,119688342092277903713206338),(1639,77078356160953571847184574),(1640,121502545199136),(1641,1040453574143295654),(1642,959366236432547868),(1643,1080983771162443888),(1644,3984965149814424215629),(1645,959376134184804486),(1646,118211795656837),(1647,972891882479747205),(1648,1108004270019068111),(1649,8412688191692588777604),(1650,118761216065669),(1651,8412688191693260423366),(1652,73752444949314404689027219),(1653,633902378359595187678180262094),(1654,972890232742617221),(1655,1040453574210543748),(1656,9445881522748665798861),(1657,7674638264415596716172),(1658,77380661420849022000414892),(1659,8744265654875053228079),(1660,31435871794158843363450912),(1661,118758598508697),(1662,792726454290939941),(1663,1468220762757849127),(1664,140204511576175),(1665,98414478770258),(1666,7674638256168252850309),(1667,292766964148076561),(1668,9408947460968484798633),(1669,1148538315999994054),(1670,2292174757820739162940200808988716),(1671,454914145603756037),(1672,1153058410180829337),(1673,8486475169086804394118),(1674,139104932995285),(1675,436900846606229533),(1676,140754603081897),(1677,127008090284179),(1678,972877036053012613),(1679,1153061709319880876),(1680,9445872513900143747292),(1681,9445818459157528420528),(1682,1153061709319413908),(1683,1080989266169765993),(1684,1139516820744937641),(1685,13356220551),(1686,140204712665248),(1687,9408979023553499766974),(1688,972877036053012627),(1689,140204444623064),(1690,950343643813716100),(1691,118757524643975),(1692,77682818994189795821527122),(1693,16845881510),(1694,127006948868228),(1695,5192923331761572758825936777707600),(1696,8412674663849263308932),(1697,1080956277666685031),(1698,1080990365681393769),(1699,631424986976148929156377723040),(1700,9076090851229784342548),(1701,129757741392005),(1702,959366237707739270),(1703,139104933036273),(1704,123314344747336099095494722),(1705,797199263834407016),(1706,414377900465627161),(1707,633902378470266619079974944941),(1708,75566940623003356736667826),(1709,136905708437719),(1710,869299194305134737),(1711,9371815283689612124255),(1712,508966138433806372),(1713,52232909922324),(1714,2292182186367927534890498210152492),(1715,981901280825409620),(1716,75566940623003906559590578),(1717,9003002018649834406021),(1718,436899746758762521),(1719,238708374383042582),(1720,436878302859436054),(1721,3578961113414436593686),(1722,125906229428372),(1723,4685909891720541642781),(1724,9445881516150320775343),(1725,5704802357),(1726,18777576775420702713789970804409499692),(1727,140203236540623),(1728,122059683528839),(1729,9445881521099398504670),(1730,69825498636355),(1731,130857387704535),(1732,9335137994715808047252),(1733,73752887684667028473585812),(1734,292763116192899092),(1735,382841706011574301),(1736,1031443076219551892),(1737,8449559153044570308740),(1738,1085493417432424617),(1739,118758598451348),(1740,1144046262788145329),(1741,1040450275608395912),(1742,1153061708312993982),(1743,1153061708514320574),(1744,1153060606586691772),(1745,2150158270771006118239079124811820),(1746,127008962683044),(1747,9335151509363719110844),(1748,292768064196575261),(1749,2069045966237253733791156425342980),(1750,9335151484621620101289),(1751,16510509246),(1752,92919001415825),(1753,9335047913926496256052),(1754,9076090847380084334612),(1755,136905573990615),(1756,16712106199),(1757,1157564208629399648),(1758,15503605929),(1759,17114169513),(1760,554003234286264358),(1761,139102651064525),(1762,508960090515251217),(1763,4685909895568966672416),(1764,1085486271345229960),(1765,118761685901447),(1766,1040450274332835975),(1767,9445818463005819019433),(1768,1031445275242569881),(1769,118757994471559),(1770,1099005318040944804),(1771,14227628085),(1772,130857387614374),(1773,959366238378950809),(1774,6308945987),(1775,127006345150630),(1776,1139547611097374873),(1777,1153061708514320560),(1778,9445818463005886242992),(1779,1153061709319626945),(1780,423386199231766547),(1781,436884902144081949),(1782,135254628827351),(1783,1108007568822436055),(1784,633901773896676373164203933905),(1785,122105677222655503794348064),(1786,118760477499525),(1787,118210252128422),(1788,1148557009375502556),(1789,13503584177088541343783),(1790,140204511707358),(1791,140204713033950),(1792,140204711993439),(1793,752158319288533062),(1794,9335151479123592192169),(1795,16711852185),(1796,16510640294),(1797,98410317651988),(1798,1148548762367180998),(1799,92919739654279),(1800,9372085527155850805335),(1801,73753182891143742128226472),(1802,10847153946333888954374),(1803,864796144500637868),(1804,96768365895815),(1805,981897982155882520),(1806,9002857884217955950761),(1807,292749920375586836),(1808,77380587633871626241040558),(1809,959354691829006472),(1810,959359640101134484),(1811,87971199090833),(1812,454892702778236933),(1813,96768365985945),(1814,130618134431408136),(1815,135805055565988),(1816,105007723020320),(1817,1107991623152033961),(1818,135805055344773),(1819,936857587298934929),(1820,1139531116745236676),(1821,2040021),(1822,1031445275242807444),(1823,4169432590551519699012),(1824,1108012517094137991),(1825,8117526774614909689990),(1826,125909249466501),(1827,76473819473161766634635384),(1828,1148555359436914863),(1829,77380661434356521609207977),(1830,105015844151468),(1831,81917643235364),(1832,103913848479780),(1833,9408979023553701093565),(1834,1139516821416091817),(1835,117110941851801),(1836,138544304267317),(1837,110016382124033658998849604),(1838,15089828501747556081668),(1839,53332421533776),(1840,83568588398613),(1841,2292184663457042605729569818902594),(1842,292766964148019217),(1843,4058752127208035393543),(1844,69826371084375),(1845,77380661434356521608544320),(1846,1022438075987951764),(1847,53332622811168),(1848,21103746035597721608254844369900052517),(1849,12876304794493026664514),(1850,2150165702038314504837535380291612),(1851,262463237744553761983627837444),(1852,2435177404754204606468),(1853,152464114477142015958780054190553332850734),(1854,3726688205987186515988),(1855,16980582641),(1856,74959009166787955059736629),(1857,5071216486275903656476699322957944),(1858,1085498366040055973),(1859,2435051291319650533380),(1860,3910970977696532979718),(1861,869296994006646920),(1862,1139532216055480348),(1863,119860593524832),(1864,1153060609002946765),(1865,262474421489161483201370275844),(1866,122060287959250),(1867,1116976278525190177),(1868,572010484829044787),(1869,116551789518869),(1870,1728702),(1871,4686022496006420889679),(1872,92365486563345),(1873,1040455773166313607),(1874,8854932610720404930640),(1875,119687567288493311217205314),(1876,9445881522747256512681),(1877,1148555359906676908),(1878,120960574496901),(1879,9076870067985174806697),(1880,122060287959206),(1881,4685981958661636603942),(1882,130857387729065),(1883,9371941332795219214361),(1884,972894629648400537),(1885,1153054011597365424),(1886,9445881522747189403817),(1887,32040297760945562395926534),(1888,436895898468089885),(1889,436895898468065297),(1890,25390246427783929545269254),(1891,77380661434357070223114293),(1892,1031430429688012936),(1893,4169459613798484017169),(1894,436899746758729745),(1895,3579082728200118837280),(1896,436899746557763616),(1897,17614319690372888063741565640496234533),(1898,4169459613796068098093),(1899,121502545084448),(1900,292763115253374996),(1901,972883632652951688),(1902,1085473624411127961),(1903,32038895677780574146494492),(1904,896324638145159302),(1905,1040455773300588713),(1906,14161526950),(1907,9335137999112310849705),(1908,436899746759057433),(1909,1153060609002578089),(1910,238708374383042568),(1911,17614238568165740802326436309092384812),(1912,1153060608667254845),(1913,454899300049461268),(1914,279806487811053695102083194886),(1915,1144046262251462825),(1916,9445872508951536042203),(1917,743153319124181090),(1918,756658069417115701),(1919,9261364524272049627332),(1920,968388282382753937),(1921,5192923329040936262425792141099061),(1922,436884902143983641),(1923,135802303979684),(1924,4169459613797343174701),(1925,9445872508950461530208),(1926,633901773564562911247270944937),(1927,1139532216055480416),(1928,77380587593330982787858528),(1929,3136252770842604445716),(1930,17114341554),(1931,1108012517094375559),(1932,135252883685548),(1933,7181320242),(1934,508966138500735047),(1935,7084405501152199737408),(1936,633901773527601861403020623936),(1937,572019281391763503),(1938,891803995416363143),(1939,9334921779597931872280),(1940,69825297096763),(1941,2150185501522197341522483785031686),(1942,140200484683942),(1943,17114325164),(1944,140199679328422),(1945,1139543212245418148),(1946,1153060608197492941),(1947,140204713058526),(1948,2150185506962621806724994409226246),(1949,1035911484024823841),(1950,436893149487693853),(1951,1157564200911634496),(1952,88255274473445787856699396),(1953,92365487054933),(1954,1319609671501783044),(1955,122105418783581540215685149),(1956,1112523264218669252),(1957,76473007717332334281031812),(1958,1099008066954502340),(1959,76471790025011701868167220),(1960,106113677393944),(1961,981897982156111924),(1962,138553096519884),(1963,604181238061297173289736765572),(1964,2576128482901765028581510140182532),(1965,88514981232656),(1966,140203236147366),(1967,15503630505),(1968,119860593524904),(1969,1135006067848323093),(1970,1076417492459233350),(1971,102266125295759),(1974,83569326858261),(1975,9003096601389706879145),(1976,98966247743509),(1977,1148557006153785497),(1978,1153060605781156000),(1981,14905446628856040955950),(1982,810701265482457140),(1983,34156176262752335741722694),(1984,468430992873914404),(1985,572019281996046430),(1989,1153061707239112815),(1992,1157565308946677872),(1993,88520953921552),(1994,98962288320564),(1996,144128933447737351),(1997,132503634845865),(2000,119860593524764),(2002,508960090515578897),(2003,238708374114541573),(2004,270245116042616837),(2005,32038895686789422668619804),(2008,96768365985937),(2010,9445881522749001294014),(2011,1153027620096835737),(2014,16040575151),(2015,1080995317645164711),(2019,3874271165776117669908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d0255ccb1f0ffd 0x70e43081c302ca 0x70e0e1828f1051 0x20a625e8ead1ead) (w 0x21b258fcead1a81 0x328a0e1c86b0386 0x33c41958c3d1b3e 0x30f441f4ca390f6)) (q (w 0x3d5e746883f0a4e 0x14f46238c4b1da5 0x15f457687ae9da7 0x18a475681c90d52) (w 0x19fc5a580d10c56 0x34635e86651c22 0x34435f8ed310dd 0xd0c1848249186a))) (q (q (w 0x36141718be3067a 0x17fc1478c6d18d6 0x143429b842f1cde 0x30d41498c4681a3) (w 0x2082149c343106e 0x5c441040d181a2 0x14d2068c0d10afb 0x34427186a98afa)) (q (w 0xb9473240d18a1a 0x3dc61889e11697 0x2c7c11087ff1da7 0x14d473784e30be2) (w 0x20840b88be30a6e 0x31ac6c285ff10be 0x328c068850d18da 0x2f8c76940d18386)))) (q (q (q (w 0x143463685371cde 0x346068886c8387 0x12f408282831b15 0x346068886a8be3) (w 0xbdc17a83830f6d 0x34844eb864d0c9e 0x2e23dbc5b50cca 0x9dc04c84450102)) (q (w 0x5ac0b787ff0fbe 0x138c55a853502ca 0x20844f3850d0f6e 0xba222c0d110c2) (w 0x3c0a10dc0b70436 0x1ede690864f0706 0x19945cf82a3090d 0x193c2da885f0706))) (q (q (w 0x1ede3db89d71a42 0x20840b88e311b3d 0x1edc16c887b156a 0x275c4da887a93af) (w 0x1aa24ebc5b50cca 0x1edc27189d70a1a 0x34643580d1088a 0x14dc62984e714c5)) (q (w 0x64c2a385050a6a 0x14f46238c4b0aa2 0x217c57d882110de 0x21b4438886110f6) (w 0x349c332800510c6 0x8742e383e90b4e 0x1f7c5e68cf2888b 0xbbc5c9882102de))))) (q (q (q (q (w 0x1114354c16510c2 0x8742e3840b0802 0x2de0bf80b6888b 0x2e4c3ef8bcd012e) (w 0x21d44308a8f05de 0x171c20584010a1a 0x102c3548445043a 0x111610e85c70802)) (q (w 0x2c8c43789af1c21 0x21ec28688751ec2 0x1ac432786930d3a 0x111633284450912) (w 0x1114354c2f510c1 0x604017444581a2 0x1f7c2178bcd0136 0x1ede1ea8a8f0a6e))) (q (q (w 0x2f3404d8443005d 0x1edc0b2816f0fbe 0x2e4c43788211c22 0x21d44308b2305ee) (w 0x1a4c43d850d07aa 0xf5452e869b0d3e 0x34422286a90cca 0xc742f98d9c888b)) (q (w 0x2f3404d802e8d53 0x5bc21787df0137 0x2bac29a853302ca 0xbbc17b8b930d52) (w 0x122c4308ab51042 0x2e4a354c4fb09c6 0x26e17b82ef0136 0x3032222c6a90889)))) (q (q (q (w 0x5fc5f647b782ca 0x14e4217843b0fbe 0x171c10a821f0f6e 0x25fc20384e3156a) (w 0x87e43a8665136a 0x2a3a2e3c1811415 0x19942e387df1d42 0x2f2c70845c790ea)) (q (w 0x2c8c182886f0b8e 0x199435a86930d96 0x87c575887b10ea 0x2e9c3ef45c78916) (w 0x138c29a882102de 0x218410f8aeb0b8e 0x87e06884450916 0x2042278cc90781))) (q (q (w 0x1542222c9af097a 0xe4c29e88371d8a 0x1ffc1a5886f12e6 0x122452e8405088a) (w 0x181c34386050d36 0x21c443a887b10be 0x1994002886310da 0x39bc19e8343044a)) (q (w 0x171e6938537085e 0x1a6c282867b0db1 0xcf4182887b0b8e 0x347c6218a308b8f) (w 0x171c17c887b0506 0x15f4068821f05b2 0x15f45f545c7843e 0x171e10f85c709c6)))))) (q (q (q (q (q (w 0x18144ebce690f2d 0x21d44f3c34312ae 0x361429b8e6f01ee 0x171c2be850d18d6) (w 0x171e068821f05b2 0x1ad455a85271879 0x298e3328a0b8d36 0x29dc22b804d14cd)) (q (w 0x7fc20c86d313c2 0x21bc6ef81c503fa 0x1a7c3658b23060a 0x1ad463486510d26) (w 0x39bc2718adf01ee 0x21c443185350a6e 0x2bac2be841998da 0x122c43a8a6310f6))) (q (q (w 0x182a531cd270cca 0x171c5314adf8462 0x121a10fc0d1043e 0x96422f82011c9e) (w 0x17342f9860b1ec2 0x2f3c1c187651a3e 0x14d429b84e70876 0x88443888630cca)) (q (w 0x171e24485c10b4e 0x1aa42e385050a8d 0x208442f886f1a86 0x2e4c17b82f514fa) (w 0xb6443a886110f6 0x19ec7978fb48a8f 0x17ce4dc88228b8f 0x151e10f80d10a8d)))) (q (q (q (w 0x5944308d2d10f5 0x354c1ac45478a8e 0x1f7c36d817f0b9a 0x14e429a843b0a0a) (w 0x182c2938f8a86b3 0x350c1ac87b70492 0x2ad47da867710de 0x26d44bf85a709c6)) (q (w 0x21d4430887b1082 0x87c06885470cca 0x151e04083c886b3 0x34142e081ab173d) (w 0x98c04b817f0436 0x2a3c21787df0706 0xbdc5c9850d0a6e 0x1aa643082f50d52))) (q (q (w 0x5940b78bb90fbd 0x21845c988210d52 0xb2418546a990ea 0x31f23b2ca0d1646) (w 0x34435447b78d26 0x21ba354c359043e 0x2c8c06a84bd00ea 0x193c3498e3d08fe)) (q (w 0xa3c29a84e30d6a 0x1d628683830cca 0x21d45d38a8f0fbd 0x12f423f49b58a1a) (w 0x3444da4a638706 0x1ad24dac6a906b2 0x299a53ec6651dfe 0xe3c58fcd91089e))))) (q (q (q (q (w 0x20404c83c1006e 0x14cc217843b0fbe 0x12f453e84e3156a 0x2ae40b2850d0706) (w 0xd6410f80d110ea 0xd6643089b50d52 0x3d82354c0d110e9 0x38e43d783c1073e)) (q (w 0x213c7568081088a 0x138c2178383097a 0x2f1c222c5350a6e 0xd6410f83430d0e) (w 0x7da4dac6a905b2 0xd2c19e83050cf6 0x26d45c482d9065e 0x7de1ac80d110f6))) (q (q (w 0x14341a184450d0d 0xc1c744468785b2 0x399c12682531d66 0xd0c6a185cf067a) (w 0x21c4431885f0716 0x34324dac7ff0a1a 0x31b429b8be304a6 0x297c41082210686)) (q (w 0x7dc2868687136a 0x87c068886310e2 0x15f435482d906b2 0x282c43d41f786b2) (w 0x19942ad46878cca 0x1a1e0fb86868ab7 0x15f428686650831 0x35340e38f608833)))) (q (q (q (w 0x156c20d86450d3a 0x33442a086650d6a 0x29ac286807510be 0x15042ae8da50432) (w 0x21bc2be83830cca 0x1aa434384191a86 0x34410f835903ee 0x2c8c3db8b7880eb)) (q (w 0x71e0828a7081a3 0x4ca03ac07510d5 0x60404081f7897a 0x292210fc43b0fbe) (w 0x51c0a28299062e 0x19fc10f85330a6e 0x5164308b7510de 0x1147438631198d))) (q (q (w 0x1ab42e7885d1646 0x38c4378a8f024e 0x218c3ff8a9f02d6 0x51443d414790be) (w 0x4d20a2c48b15d6 0x5140a34135806e 0x2bac43d886d051e 0x21d4693848b0dca)) (q (w 0x51603a88610de2 0x1ae424385a717e5 0xa9c3288657031a 0xbd433289cf07b6) (w 0x30420a3c86110be 0x1f7c0bf81ad04da 0xbd443a816b151e 0x59425e8eb8835b))))))) (q (q (q (q (q (q (w 0x1ffc0a384e30a6a 0x140a2885f035a 0x1b94575886d0cca 0x21843788d270916) (w 0x1d243bd414580ea 0xe4c11587650366 0x173c600885d141a 0x5160a28820828f)) (q (w 0xa620d6c17b1051 0x278425e827d0bc6 0x14d429b84e70862 0x5c443888631cde) (w 0x2ce4414421f85c6 0x14140bd8161012a 0x9341298305043e 0x217c17188cb067a))) (q (q (w 0x199450f87df02e2 0x1a6c03a86e310ea 0x287c0d687de843f 0x21d410f81050cca) (w 0x21ec34d86e31a4e 0x71a0d6c14500ea 0x376c01f84870c92 0x217c4e782831a82)) (q (w 0xcf412886d2807f 0x1e5c01f82e30686 0x39bc29b85ff01ee 0x1af42868be30df6) (w 0x1a0c3328005035a 0xcbc438886300ea 0x4d201fc14502e2 0x5ec0408099097a)))) (q (q (q (w 0x349c43a8a1f0fbe 0x14e4575842f0dc6 0x138c3538ab50a6a 0x1d4332848b007e) (w 0x3c1201fc14502e2 0x3de0b8834303ea 0x70c1848c231e09 0x17fc371887b15d6)) (q (w 0x5c443888630916 0xccc67b86b8826b 0x5c41a18f0505b2 0x71e65c8298835b) (w 0x384093801f0295 0x6546298556803f 0xb1416381c7003e 0x181c1998757067a))) (q (q (w 0x1e140d6824d04a6 0x2f3c3cb879b0e82 0x14d429b84e70862 0x21c443180051cde) (w 0x272a070c87502e2 0x6b416c8797086e 0x28020a5c1710686 0x1ffc0e381f584f6)) (q (w 0x71e0b8833d060a 0x31840238b4f092d 0x65470f812501aa 0x1cf4163801f1cba) (w 0x13bc75383d313c2 0x656283850b02e2 0xb1c0a8801f0111 0x2f3c4f0872302a3))))) (q (q (q (q (w 0x71c0ca8539086e 0x5c44388863067a 0x141c28588750ffe 0x87e21b8f3c838f) (w 0x5c429a84e301c1 0x94c19981c681c3 0x1e5c50f814b049a 0x21d410f88630a16)) (q (w 0x1a6c070850702e2 0x4d4341832f0df6 0x21c433287ff00ea 0x37f42f6886e838f) (w 0xccc118822b165a 0x5c443883431e0a 0xccc0a8833c84a3 0x944126825313c2))) (q (q (w 0x1c8c0e384e3156a 0x142c283879707a6 0x287c10f80e10a0a 0x1bec69388750d36) (w 0x5c401f87ff026a 0x218c03a86830cca 0x514197886d10e2 0x3867d3843e807f)) (q (w 0x13da01fc03f1041 0x1b9441f41459ce6 0x17441c88972838f 0x9b6635893a84a3) (w 0x371a1acca7f1965 0x139c0a543db8a1a 0x8ac3b2414b89c6 0xd2a20cceb3141a)))) (q (q (q (w 0xc5c20c886f16de 0x1f7c3b784450ef6 0xfc6e38a8f17c6 0x2bac43d887110c6) (w 0x1bc443a848b0dca 0x3d2a222c07510c2 0x121e1c18dd11d5a 0x1aac24386150695)) (q (w 0x350c43785410aba 0xe0c2a28665088a 0xfc03a88610de2 0x1b945758e6f1042) (w 0x111603a848b10c2 0x254436382310bb9 0x13475f44f78c5e 0x24ea2adc493092a))) (q (q (w 0x121a2f1c8a70dca 0xe0c2a0855d0d56 0x45a243c66510de 0x110c7b0461584fe) (w 0x2ce458f46878892 0x1a1c1e08d37071e 0xe0c0b787df0102 0x21ec71c8821097a)) (q (w 0x21843728383097a 0x1a9e222803f00ea 0x2ae22b2c6530ac9 0x1262222c4450d4e) (w 0x139c29a46a78e5a 0x2f6c56f46a98a0e 0x298c6e88d928e47 0x14d427187499d5a)))))) (q (q (q (q (q (w 0x3e4403a47658706 0x35476c89dc8f6f 0x1bec7998d89031a 0x20a625e8383065e) (w 0x1f7c04086870791 0xb943918332936b 0x1edc50f89b48e47 0x1d9428688290d36)) (q (w 0x141c184bd1c72 0xfc03a86830cca 0xe0c3a447b7888a 0xe42b284848e93) (w 0x20400d80b5006e 0x1f6c2218d810132 0x3e4c3a486ab1d1a 0x1a6c3718839143e))) (q (q (w 0x1d94282850d107e 0x1edc1c184bd109e 0x111401f80750cca 0x21d409a87fe806f) (w 0x2d6222803700ea 0x15961c7849115a9 0x49424c804718c1 0xb1c00f8e5d1c3e)) (q (w 0x94c19989e1195a 0x2f3c3cb81ad049a 0x87c35488710ffe 0x10c429a84e31bba) (w 0x3404731401f8a6e 0x6b610f88630d36 0xccc4f081511959 0x1c743cb824d04a6)))) (q (q (q (w 0x3c120a8c21f0ece 0x14ac0a883430e46 0x21c43ff8797035a 0x1a6c50f821f10c6) (w 0x1a6c00f850b0a0a 0x1aa405a85ff0df6 0x151403a86830cca 0xdc222832f007e)) (q (w 0x7e222857d1042 0x199441081710ec9 0x208201bc445007e 0xdc22287ff026a) (w 0xa8471e40b580ea 0x5c1b641358cb2 0x1184150c45f035b 0x35fc72286ab026a))) (q (q (w 0x36941a58a6b0aba 0xe0c34d85410cee 0x2d46a186fb10de 0x1d43418665006e) (w 0x7c222832f007e 0x2d63718aea806f 0xa1416b813b0541 0x1aac0fe8135064a)) (q (w 0x15746bf81a9034e 0x19dc1a58a5f14d6 0x369434d8e490a82 0x1bec243886f0706) (w 0xdc28280b51a86 0xfc222832f003e 0x1d434186650916 0x7c378830e803f))))) (q (q (q (q (w 0x14d42738bce806f 0x173c734403f8a6e 0x2d61388fb080eb 0x12f40428edb0ff1) (w 0xc3c3728c710876 0x4d600f832f0a6e 0x6dc09dcb9306a5 0xc5c3fc82b304e2)) (q (w 0xc3c37281c702de 0x4d600f813502ca 0x2a3c58e8b750fd9 0xa8625e8970838f) (w 0x20ca192c11b030a 0x6040fb4445963a 0x71e19281c700fe 0x9c403f85290275))) (q (q (w 0x5bc3f9831700ff 0x1fb209dc1651072 0x6c40df8eb300fe 0x122c0b783171732) (w 0x111203fc1650d7a 0x71c09d807f16ea 0x4d435e801f0916 0xcb44214037806e)) (q (w 0x222203fc83f1066 0x113c31989810aa2 0xf1c1b8838f0926 0x169c25e80850792) (w 0x270c71241358912 0x3d5c754413b82e2 0x329443e41c78dc6 0x3af46018ec70b8e)))) (q (q (q (w 0x7c4588c7119e2 0x63471541f78bfe 0x14f46258c2d188e 0x9242ff811b030e) (w 0x36fc37188dc864b 0x24b2243c921088b 0xc9415981bf088a 0x232c19e8305090e)) (q (w 0x7dc00f86a905c6 0x14d42718e6f006e 0x32640c98c52864b 0x14f46258767187e) (w 0x7ac3d887b30f0e 0x1116500883e83d7 0xa446228c35188d 0x1114182833d0682))) (q (q (w 0x132c31c827b04fa 0x1429e81eb08ae 0x14d42ff811b030e 0x1fa0f5c5371cde) (w 0x20fc27186650dc6 0xc9424381eb0a6a 0x7dc00f853509c6 0x71c41f407f806e)) (q (w 0x7dc00f807f02e2 0x19942f8407f806e 0x225c3718134838f 0x14d421784e3038e) (w 0x59409d41358a6e 0x140fb807f026a 0x39c203fc037003e 0x124c4b9855508ae)))))))) (q (q (q (q (q (q (q (w 0x22941c783710a7a 0x21458e83c70792 0x46c0c388a31342 0x4d629b842f1cde) (w 0x214794827d161d 0x39ea09ac9a1026a 0xb8c465833d044a 0x341c21f413b97c6)) (q (w 0x1c343a787a71ef6 0x2a720e3c72f0e66 0x3143be86390ada 0x1340e38117017e) (w 0x39a424a84930612 0x51422b86951456 0x61c09a8c6d0276 0x371c63585ff0236))) (q (q (w 0x2fe73785350a6e 0x214062c10505e1 0x14f4353411790fa 0x2c741e3888b071e) (w 0x4d6444897d010a 0x136c1108e7b1e8d 0x1e5c3a38135020a 0x46c0c38be30f36)) (q (w 0x39bc6e38c6b0bfe 0x45c6368537085e 0x7c01b8005017e 0xc14511411780fe) (w 0x5144118a2b09b6 0x39bc05f81171386 0x7c0028dc70a6a 0x31ac01b811b030e)))) (q (q (q (w 0x40c3e3407f80fe 0x45e25e8cfa817f 0x7c03f813582ca 0x9a467e855480ff) (w 0x11fc4588f2f06e2 0x2dd429e81bd1406 0x3f445287c71766 0x10ec3f181311192)) (q (w 0x268445580851d5a 0x12f409841eb9146 0x7de08d818513be 0x20ca134c4bd1b2d) (w 0x20c4147811118b2 0xd041b886071386 0x12f45d9830508fe 0x40c07e801b1406))) (q (q (w 0x138c29b883904d2 0x31ec41b401b8a6a 0x305c11280d5124e 0x232c09888c9067a) (w 0x7dc25e8ead05c6 0x61c48d892f030a 0x267449d41858236 0x18c413e86c713c2)) (q (w 0x9a406a829904f6 0xcf411282530c0a 0x46c0c382e31196 0x1f840428af883ef) (w 0x7dc134810512fa 0x1aa40c284310876 0x39bc27181eb0036 0x199400285370a6a))))) (q (q (q (q (w 0x6e03f8037003e 0x6a01bcdb10fb5 0x373a00dc01f026a 0x12f41e4407f8de2) (w 0x12f454041858706 0x14dc21781eb8706 0x7c09a801b003e 0x108476b85948037)) (q (w 0x9cc03f8623085e 0xbea0fbc5b50de2 0xbc633286e3065a 0xbee2cb85991d49) (w 0x2d4427182d91485 0x16d434d8df90dc6 0xcb62828f36864b 0xbc221fc4fb1805))) (q (q (w 0x194c53542f18dc2 0xa8604282a0888b 0x8ec57680bf0261 0x214195867b1406) (w 0x1a6c3328f731342 0x121e06a8d48817f 0xb8c294c67b0262 0x45a2cac085097a)) (q (w 0x165441c8a1f1f26 0x2fc34d86651e6e 0x1400f801b0a0a 0x45e1958a02817f) (w 0x41408180fd1092 0x2fc25e80850262 0x280a05fc01f026a 0xb8c3e7833d060a)))) (q (q (q (w 0x20fc08180fd13ba 0xa8445881350262 0x143405f84bd010a 0x6e00f80050036) (w 0x51205fc25f1725 0x1c3a12fc60907ee 0x3182150c0e701b2 0x39bc24c841109ce)) (q (w 0x3cf22cac5370a6a 0x165475384398872 0x1c14381871500ca 0x14e206bc02101ae) (w 0x1bc44b6425f84be 0x22c46388eea8b2b 0x1b8472545c7803e 0x7c3c486078dca))) (q (q (w 0x28e445f46a79006 0x7dc37882730382 0x2dd440b41c18cca 0x10bc27181c103ef) (w 0x384440885370a6a 0x20744018af5051e 0x1c5600d801f0d4e 0x1c7607f8a030fad)) (q (w 0x20047938e5509be 0x1c8e00d801f1006 0x5944088b4103ed 0x1c8c14787151c22) (w 0x200c57a86a7103a 0x147c5e441f78036 0x23743138e171c36 0x19943718cf1130a)))))) (q (q (q (q (q (w 0x3a4c4e046278cf6 0x9f414c80dd01da 0x1814129824d0eae 0x1aa446582e30f2e) (w 0x3cb206ec431030e 0x3b60d8856f1a06 0x35822b7c3830785 0x181430083430522)) (q (w 0x1a9c40a8a308d4f 0x203c29e863904f6 0x132c249838f0ade 0x20c06e8e7508ae) (w 0x205c50f84310fb2 0x1994002869b0c4e 0xcbc4098187003e 0x6c147834b1022))) (q (q (w 0x138c29b842f1cde 0x18e206ec1f70a6a 0x15b402681c70c2a 0x39a424a84930612) (w 0x39d422b84cb1456 0x14d429b81870276 0x4ee6368dc71cde 0x4ec56885cf13ad)) (q (w 0x39bc06e881d1b8e 0x14147834b1022 0x7dc00d8813030e 0x2bb45d98c2e81bb) (w 0x1a6c00f86650a86 0x342452f413b8cf6 0x71e33d828305f2 0x6640df8f2f1bbd)))) (q (q (q (w 0x71c34c8aa30276 0xa0c00f84df0cca 0x136c07f87d68277 0x137c1598a23037a) (w 0x2cd4172833e8c2b 0x176c29b8e6f1cf6 0x28ac4a886cd1296 0x61c6368615060a)) (q (w 0x7c3fd81f71026 0x374400813b103a 0x2c74408433f8036 0x4ec40e801f067e) (w 0xcfe00d80dd1002 0x207419f8b751261 0x7c06e88010276 0x12342b940dd8036))) (q (q (w 0x24645c1413b8c66 0xcfe29c8609045a 0x6cc126822b0681 0xcfe19f8bcf0e9a) (w 0xe0c2178c0b0ab9 0x15d4407853b0ade 0xe3c1c9833f165a 0x141c2858813030e)) (q (w 0x15e4025833e8c2b 0x20c09d8615092e 0xd2c4088a1f0fb2 0x204c0c3801f0cca) (w 0x1734283850b03ee 0x1b8c40b869b1bfa 0x143440e8505187a 0x327219fc01b01ba))))) (q (q (q (q (w 0xcac19f84df0e3a 0x7c06e850d103a 0x6c0fb8a790036 0x31bc1788e6a81bb) (w 0x39c74341f78696 0x484092845905e3 0x12641c98ddd092a 0x3b430f8574867f)) (q (w 0x18c431a827d05ce 0x3a1c011829b053e 0x125e07184e7024e 0x3d6c30acd2d1049) (w 0x44c08a848f092e 0x16640f6461f8656 0x18cc22b85730e5a 0x10ec19f861f0926))) (q (q (w 0x39bc27181f70862 0x3746ee85370a6a 0x308472541f78036 0x7c0fb887d0dca) (w 0x31820fbc01b0696 0x1254090845701ce 0x187e73785351bba 0x1dec38187a701c1)) (q (w 0x18e413e830b0ef2 0x8c42b681150226 0x28ac73484950926 0x1e8473a84570996) (w 0x14d473785c71b8e 0x146ee826d0a6e 0x20e2070c0dd03ee 0x3844a18dc70f42)))) (q (q (q (w 0x3746ee81f704da 0x1de4734876c81c3 0xd4a20cc4190b9e 0x1fe4138817f12d2) (w 0x106445883170adb 0x39bc07084310876 0x7c6ee826d0a6e 0x138c0e040e183ee)) (q (w 0x7c29b8535085e 0x10645ba88908833 0x7dc070889710fa 0x2294303801e81c3) (w 0x7c0e088a483ef 0x14d42718537085e 0x706070801b0696 0xc5c0bf80bf06a5))) (q (q (w 0x2a3c3f682710106 0x14dc21781c1124e 0xd2c00f80e1114a 0x4c0d640bf8036) (w 0xb3c28f865901c3 0x1b5c7da85e903fa 0x32b457683051792 0x37e446e82d90a86)) (q (w 0x19943718cf1130a 0x1a6c06e801b0696 0x11c30f41ad8cf6 0xcfc09284990866) (w 0x18c74941c18a6e 0x38c35481271862 0x24bc41c82cf8722 0x312c73a44198226))))))) (q (q (q (q (q (q (w 0x10ce319845712ca 0x24bc0e084190926 0x138c7378ddd035a 0x37405f85370a6a) (w 0x259473a4419800a 0x18e2303c49308ae 0x187e29e885d0d4e 0x20c42b780830fb5)) (q (w 0x39d426580ed0c3e 0xe3c247832b092e 0x287c217801f000a 0x45421886650d36) (w 0x377430380dd0226 0x287c19f84311cde 0x37429b85350cca 0x3b224bc69b000a))) (q (q (w 0x15cc2ba832b091e 0x125c2ce85990b36 0x199420c8a1f067e 0x3b634d80dd017e) (w 0x11c06b845901f1 0x48424a84990042 0x2172010cddd024a 0x1814126874d0366)) (q (w 0x10c429a814b007e 0x377444488230a6e 0x8408a88910d36 0x1cb206bc005111a) (w 0x124c319845703da 0x8406b856f071e 0x287c21887e10106 0x3b444681ad1122)))) (q (q (q (w 0x7c33280050d36 0x14dc2178e6f1bba 0x37405f853509c6 0x2ba40c9829c81af) (w 0x1f0c6298e5a81db 0x14f4076870f0f16 0x73c3238e0881f3 0xe0c2b785610aba)) (q (w 0x10bc33288310b6a 0xb3c1c7811501f2 0x377400f81c10226 0x37429b8e6f04da) (w 0x44c1678839000a 0x14dc737826d0382 0x273207cc0dd1bba 0x93465682990efe))) (q (q (w 0xb8c071803f0c0a 0x20fa0a5c5371196 0x52c73a84cb1646 0x10cc4a5849301f2) (w 0x14dc7378ddd000a 0x3e606e826d0a6a 0x70c3cb8c2301ed 0xf6c7378ddd0d52)) (q (w 0x3420e0c82301ef 0x279c50686fb0662 0x225c1ed81c10bfe 0x199406b826d01f2) (w 0x14dc6ee832f0d06 0x2fc29a84e31cde 0x52c41940d181ba 0x138c6ee81ad124e))))) (q (q (q (q (w 0x248c06e80bf0a6a 0x6c1a580d11116 0x39a418485dc81af 0x1f2473a80f99456) (w 0xf6c1c58a7f0f42 0x248c44580d7125a 0x14dc29a8e6f01a2 0x37400280bf1bba)) (q (w 0x2af205fc01b0696 0x22d439640d198de 0x49c2488e5d0046 0x1d1c07180d78242) (w 0x142c75383d3028a 0x97c10f814b8a0e 0x6b6283850b0a72 0x168206bc74d01ad))) (q (q (w 0x35e06b80e701b2 0x35c2838bcf0359 0x301c45341ad8276 0xd8c1b385728383) (w 0x37fc2e681c1035a 0x374282800501a2 0x7062e3894281a3 0x14e40a5821f107d)) (q (w 0x143446d893b000a 0x70c21d856c8387 0x34445883170382 0x141406e801f1326) (w 0x2fa068c0bf0a1a 0x13bc0e0c839065a 0x37405f80050296 0x2ac011825a8387)))) (q (q (q (w 0x894162827f022a 0xa6409081270efa 0xb8c0718cad053e 0x37ec2bb40ab9196) (w 0x35c319848d0276 0x35e3b683d30f8a 0x70c29c80ab0381 0x24ba0e0c0dd01a2)) (q (w 0x3cdc46741c39e6e 0x2fc28281c30382 0x70e277883e8383 0x7b605f850d0a72) (w 0x35c0f680ab107d 0x14340e0893b11b6 0x34405f85070a16 0x38040d640ab81ba))) (q (q (w 0x1406e80bf0156 0x1e5c7bd834281af 0x4820e0c4370c0a 0xe4c13f812505e2) (w 0x4ec2b98f1b0922 0x287c06b85990b36 0x34405f86650d36 0x52a06bc0ab01ba)) (q (w 0x1449d85390386 0x6b42e981c10a1a 0x143400280d71276 0x34405f85070a16) (w 0x2dea055c0ab01ba 0x19ec19585730d36 0x35e1b1836711b6 0x398c19981951959)))))) (q (q (q (q (q (w 0x87c129824d0f2e 0x14e412f898f09c6 0x7ea0a5c5070a16 0xccc17285b30a7a) (w 0x54478283430c16 0x208c3b387bf0f2e 0x287c0a5852b086e 0x1b7c37185cd1122)) (q (w 0x19ec1958c3d0d36 0x35c0558897111a 0x374332800501a2 0x141c285850d0a0a) (w 0x368c14c40ab817e 0x87c129824d01a3 0x97c30682e301c6 0x20cc0a888ca81af))) (q (q (w 0x249c50f80d70a56 0x7dc36f86e30b9a 0x19ec1958c3d0d36 0x248c44588c3125a) (w 0x143428585070156 0x141a580bf0a0a 0x2ae06e801b0cca 0x1ad423c8543185d)) (q (w 0xa0c0e382ab0d32 0x2fe34d866518de 0x19ec5b48e051701 0x199400f80ab01af) (w 0xbd472a846a8297 0x7c0558c4d02a3 0x2dac04e86b8832b 0x1a640c6891b0a7a)))) (q (q (q (w 0x22ac17a8d2918b6 0x199429a84e3032a 0x2e3a04ec0ab003e 0x2dac15986b9037a) (w 0x34a472a869901fe 0x17fc33282f5189e 0x138c00f80ab09be 0x2dd445841958a6a)) (q (w 0x2760a5809d032a 0x65616c89bd1959 0x7740de86990f71 0x1bec2d3861b188e) (w 0x49c35a86b900be 0x3fc0c6819916d6 0x6545078aa301aa 0xcbc341866509be))) (q (q (w 0x27429a84e3035b 0x2ac06e801f0296 0x2f245d08bc4813b 0x70637282f5062e) (w 0x2b9419580ff1e3d 0x2fc2ff81c109be 0x281407f87ce817f 0x2fc45884df15ca)) (q (w 0x22a450140bf8a0a 0x3fc0cc83dd0383 0x13ec5078aa3180a 0x137c0d6819509f2) (w 0x27428680bf0296 0x2ac06e801f0cca 0x28143ea409d8ad2 0x137c4528c4f01fe))))) (q (q (q (q (w 0x3d7c00f80ab013a 0x249a05fc0ab003e 0x71c4c2414b9ebe 0x20cc07b892c835b) (w 0x52c0d6826d1ebe 0x1ad207bc53509c6 0x3d7c0ca892d176e 0x3dc2ff80d70df6)) (q (w 0x2fc197853509c6 0x27406e86830cca 0x24b205fc01f0156 0x2fc28680d71ebe) (w 0x274055801f0cca 0x2ae0b28614813b 0x37404e816b02ee 0x20940b282ea817f))) (q (q (w 0x37404e816b02ee 0x35c5ba883e81af 0x37404e816b017e 0x1434055883e817f) (w 0x2ac05f8f3a8157 0x5ac0bb801b0696 0x335200dc0dd013a 0x26e45078ac1140a)) (q (w 0x2740bb816b0036 0x6e00f866501ba 0x213c1c18d3d0789 0x2764e484bd010a) (w 0x51431485cd1cd1 0x14d473787a1085e 0x14346e3826d0a6e 0x10041fe855c8157)))) (q (q (q (w 0x35e082875e817f 0x1f2427b80f90ab5 0x14dc737811514ee 0xf6c286800b0042) (w 0x37608282688043 0x3de4088591102d 0x3e6452858f1145 0xeb400b8445135d)) (q (w 0x7ac71c83c5083a 0xe0c33284bd010a 0x3be07788328297 0x6564c4814b01ed) (w 0x3b9c60785fd0c45 0x1bc437081b71726 0x3e40428a3f04e6 0x122c0a5801f0036))) (q (q (w 0x377405541ad803e 0x223c42b81650a1a 0x9cc37886e11682 0x1407c853102a2) (w 0x6b42ff801b003e 0xad42c5890a8157 0x37e20e1c6f10636 0x39a20f6c6e3166e)) (q (w 0x5120fbc4570ad6 0x371c29a8e6f0f42 0x7dc560825b8a1a 0x200c0f688b10a1a) (w 0x226445388a510fa 0x157432386550386 0x16d41c18d950292 0x199400281ad0156))))))))) (q (q (q (q (q (q (q (q (w 0x2ae2ff801b003e 0x320c7568e39087d 0x3b7455981110f8e 0x12f404280d712ce) (w 0xd2a06bc1bf0b8a 0x7c05580d71ebe 0x6b64e488c881af 0x2ae00f80ab01ae)) (q (w 0x322435a85e71d19 0x1b8c29482d905c6 0x6ba06bc6650d36 0x70e70c8e0f04d6) (w 0x4c41e480fd06d2 0x14dc271842f1d5a 0x35c42b850d0a6a 0x21425e80ab111e))) (q (q (w 0x31400f801b026a 0x27f2062c01f010a 0x1bcc00d40d781c6 0x4d40718db4826b) (w 0x14c444781770cf6 0x4d6055801b018a 0x39a40fb830906b1 0x14dc737825b1456)) (q (w 0xf6c6358d850016 0x223c09a88570a1a 0x14c40bb85ff000a 0x4d6055801b018a) (w 0x30bc69284790d69 0x199434d86e3038e 0x56411e41c78506 0x3fc06984db1446)))) (q (q (q (w 0x1c43a840d38506 0x60c06987b91406 0x34e32484df11f6 0x6dc0de8c8509b5) (w 0x34c15c415989be 0x82069c28302b2 0x34c2c788c31246 0x4d414781c710ae)) (q (w 0x150c062853102ee 0x17fc00d801f000a 0x8ea010c0ab065e 0x394435c40ab9152) (w 0x31632686651cda 0xe0c6ca80ab0ab9 0x7c01085b50cca 0x2acc0cd88728043))) (q (q (w 0x1714088808507c2 0x7c01081bf0696 0x6b400f80211ebe 0x2292010c01f0042) (w 0x3c62055c8ab0b22 0x352c52685c30caa 0x34e4c48e350346 0x192471e80c90211)) (q (w 0xd5478c82d70d56 0x2e4c0fe81cd0512 0x288c1598067149a 0xc6c1c181490476) (w 0x2624069814b0b86 0x122c00f801b0042 0x19540ce8f1880cf 0x19942ae85610c8e))))) (q (q (q (q (w 0x6c03389890706 0x1c22033c01f0042 0x65c39d86ff118e 0x89413e827f022a) (w 0xa64090877d053e 0xb8c0718343067a 0x4d67d4812681a7 0x34e17180e301a6)) (q (w 0x19c055817701de 0x6541c181491552 0x7c24589891762 0x228a033c0210036) (w 0x2eb20a4c8ab0b26 0xf840cd8a25163a 0x37404281111566 0x6c033801f0b8a))) (q (q (w 0x8dc52f401b8042 0x377c5da8aa303ae 0x199400d834b0506 0x6e00f8067037e) (w 0x369404e81a10695 0x6e00f80670036 0x74421e401f90d6 0x1e5c3b686d30f4a)) (q (w 0x182c30685ab0b52 0xf2402b83be8043 0x21400d899080cf 0x7c00d880d097a) (w 0x18ac35786b2813b 0x9cc7868f0f0882 0x6c5cd801f1142 0x5946b7882e81bb)))) (q (q (q (w 0x39545e282b48223 0x44444382f50506 0x300459684910362 0x392c48985cf028e) (w 0x2414486801f1eea 0x3744c4809d0036 0x1d1413f8702813b 0x7ec36181b30c72)) (q (w 0x2cb40d88b988223 0x243404e8f3f0b9e 0x3744c4801b120a 0x249204ec01b1142) (w 0x21475681310386 0x3c3c23e8dc881bb 0x263404280dd0262 0x37600d8005051e))) (q (q (w 0x374443810515c9 0xb8c51a40dd8036 0x20bc1598133110e 0x26340d880850be2) (w 0x346448985cf165a 0x3744868665000a 0x241400f809d101a 0x4c20a3c01b0a9a)) (q (w 0x12f4042801b124a 0x1a0c0a386fb022e 0x6c40680dd065e 0x2de206ec01f013a) (w 0x3a242ef811784a6 0x9445968e690726 0xc2418385cf1802 0x6c6dd8f0a828f)))))) (q (q (q (q (q (w 0x112c73287ea832b 0x1c2c1e186d31ef6 0x124c4d68113071e 0xc2448488bb092a) (w 0x25cc1c98110835b 0x22ec0d686c5165a 0x259441741c38a7a 0x7403e83850386)) (q (w 0xe4c3188f2a803b 0xc1c59689730d8e 0x26b479c41c38612 0x71e2b884990926) (w 0x1c2c417816901d9 0x1ab205ec8bb017a 0x5cc076870b01b2 0x201c0de8f250fd6))) (q (q (w 0x6b205ec8bb017a 0x39c31b855506e2 0x1b4c2f78517031e 0xe4c1c788bb017a) (w 0xc240e181c70aee 0x2f629e8909060e 0x1c41de8c67100d 0x3a240738ef2835b)) (q (w 0x25cc09d83930222 0xc1c29e86c5165a 0x5cc093413b8612 0x20c0d687eb01aa) (w 0x7409d80bd00be 0x136a0d6c9091176 0x280c4038a2301fe 0x5cc61341cd89be)))) (q (q (q (w 0x20c40387eb08c2 0x6b405e805f00e2 0x22ec484813b003a 0x3adc0718a1c803b) (w 0x71c2bb8393003a 0x734443813b0386 0x199418283070612 0x1af429e89091176)) (q (w 0x44c73b401d8036 0x28ec2ed8517135a 0x2f63668c6d1586 0x5ce22084470025) (w 0x2f20d6c1691b51 0x20ba05ecac314ca 0x740e8c01b035a 0x7b61938dac803b))) (q (q (w 0x221a0e6c665039a 0x24140ca81cd003a 0x145c7ac401d8036 0x65624a895d08b2) (w 0x155462383f30525 0x3dec2f7818f023a 0x123c38586390da6 0x15dc1c981950226)) (q (w 0x31ac0e186c1038e 0x63e18483070a7a 0x65607680e71299 0x7a05ecc6b0179) (w 0x153404e80dd003a 0x44c152401d8036 0xe4c73c41c388b2 0x18e20e3cb2d12e6))))) (q (q (q (q (w 0xc3422b82c9058a 0x34382877b0f36 0x4541c98498801b 0x3a3c1f4800c83ef) (w 0x1b3c293851f0386 0x19ec18289091176 0x11646f4400d9226 0x3468081c68387)) (q (w 0x14f40fd89131176 0x3b407388e8801b 0x7dc0e1800d046f 0x242429e81fb04a2) (w 0x364087400d9176 0x8dc0e3410f84fe 0xe4c0d9874b021e 0x14f40fd8b2d12e6))) (q (q (w 0x1b7c282800c821f 0x19ec08785cd1556 0x244c34d89091176 0x6f4403400d860a) (w 0xa0c26f8aed056a 0xc1400688870cf6 0x6c489869b0cca 0x43e0e68886801b)) (q (w 0x6c486800d03a2 0x27406e8543003e 0x2412006c01d1312 0x652006c00d0036) (w 0x24bc09d818f03ee 0x1234088413b8a7a 0x30fc63583930326 0x173c0a38c01165a)))) (q (q (q (w 0x233a088c53d0276 0x6b441c413b97fe 0x3a220c7c13b0222 0x167428b8021188a) (w 0x2cb464d83930c62 0x63c2e78c0112b2 0x44405e85130a22 0xaca05ec13b0036)) (q (w 0xc14486814700d2 0x1f42088c13b0036 0x2a8c07f81990382 0x5a419e82d9141e) (w 0x199444884df1072 0x846228ef4828f 0x2cb464d83930b3a 0x94460089591cd2))) (q (q (w 0x2f408881470b9e 0x34a010c13b0036 0x8441880bd82d2 0x262404e800d003e) (w 0xaca069c0dd003a 0x34c444815903da 0x744c4800d0042 0x7c332809d01ba)) (q (w 0x122c0a5880c801b 0x7600f800d0036 0x9cc03f8de51e21 0x8645085b51736) (w 0x244c79f8de71e41 0x2e6204ec01b1142 0x1572069c4911272 0x2b43f540dd8476))))))) (q (q (q (q (q (q (w 0x10bc2b785650106 0x3742d38b790c12 0xe0c0698b19071e 0x2742e78b75062e) (w 0x8448688a10cca 0x2f4417409d8036 0x27400d8545015b 0x221a04ec01b021e)) (q (w 0xe0c79981a1015a 0x2742c8890d0042 0x2de2010c5450036 0x27612982e10502) (w 0x7841268d7d18d1 0x34010801c815b 0x3600d8907003e 0xcf200ec27115a5))) (q (q (w 0x7a010c30705ba 0x6c489800d1336 0x34c35e824081a7 0x7a006c01b001a) (w 0x36006801b039a 0x6e32986491c81 0x22b200fc4050d71 0x2e12069c6ed0de2)) (q (w 0x10942fc40dd85b2 0x12b411f857f021f 0x1b6436d864f1a76 0x324c47c41118cf6) (w 0x21c449d8923125e 0x361c36784a28277 0x2984347863f0c82 0x24ec34083a1096a)))) (q (q (q (w 0x212c438414791f2 0x52e47c8923122e 0x10ec3f783a11c6d 0xcec49782fb085e) (w 0x32641b88909126e 0x52c47c893b10e2 0x164c09d41599246 0x52c49181471266)) (q (w 0x1ec2d2413b82b2 0x2a8c17c8936828f 0x52e5c0866b034e 0x379c1598ccf1f7d) (w 0x229c2f183191a5e 0xc9449741599276 0x35c41a418f8b22 0x5dc0c785750362))) (q (q (w 0x223449b866302b2 0x1a042cd85990296 0x26620a5c93b0ad2 0x245c2c7887100d2) (w 0x24ec09d89090296 0x262c49b406991f2 0x1a4499893b096a 0x24643ca406991f2)) (q (w 0x15cc2ba804f072e 0x1a603488128297 0x1294758838f0f3d 0x12dc292859b0b32) (w 0x23e449d813b00d2 0xc1428286cc80d3 0x128a09dc2b31d62 0x27d436441598c82))))) (q (q (q (q (w 0x63e34085990b3a 0x12b4491838f0af5 0xacc32b81b1037e 0x1a042cd8871031e) (w 0x16642ce86c9060a 0x1a435e826d0a0a 0x2954237406991f2 0x65633a8a26831f)) (q (w 0x6b620a84131329 0x6ce44e800d113d 0x22120e0c05b0579 0x20120e3c883000a) (w 0xc8c4ec41cd8c76 0x3443341d191fe 0x1ef20f6c00503c3 0x21a211bc00d000a))) (q (q (w 0x288c5c941ed83da 0x14434423d868e 0x1a04254424190ce 0x329c0028d6684a3) (w 0x97e32d8d1084b7 0x562136c63b12dd 0x19145eb41598c76 0x9b44ff86b08503)) (q (w 0x175436642818502 0x135465042938a1e 0x383214ecb271872 0xada152c5ed074e) (w 0x3122162c6811152 0x343c09081270086 0x1ae434d86fa859f 0xd40ec42d78d6e)))) (q (q (q (w 0x1f82170c1a30ac6 0xc5c4d342e58102 0x1a7c177882685d7 0x10c0128bbe85e3) (w 0x484093847308de 0x114023857685f7 0x30c2186c9ad024a 0x16ca125c24b049a)) (q (w 0x2f52191c7590f86 0xa24137432d886e 0xd601a85c88677 0xcfe002800d11c1) (w 0x3d4a1a3cb2b1611 0x71a1acc5210a36 0x1d4a1b1c885001a 0x3c7410083970f22))) (q (q (w 0x14521b3cd6116f2 0x1b8c5a8438b8d22 0x115423743938d36 0xba206fc0df074f) (w 0x1d7412c43bd8eee 0x33fc2b943fd8e9e 0xdac25644198aea 0x12dc254443386da)) (q (w 0x3a3c0b88fa0887f 0x11161eb83dd07c6 0x262a22bc5250959 0x12bc2544459896a) (w 0x10fa235c36d06d6 0x30ba21fc36d06d6 0x1eba23cc2830cce 0xdac22b43e587ca)))))) (q (q (q (q (q (w 0x12a222bc67906da 0x19cc1b6836b096a 0x1f542e68eae88fb 0xdac1b78a0d0d9a) (w 0x1414256448d8f5e 0x123e340836d06d6 0x106c5bc8b490fa9 0x255c424820b0506)) (q (w 0x1e5c0ff825315a2 0x1f3421884e313c2 0x304c29b853517ca 0x3a3c37d846b0f7a) (w 0x123c2468309060e 0xf8c1af87ad0bfe 0x111419783d707ba 0x11f446a84570f9e))) (q (q (w 0xaec3d7441b8d02 0xf7420d8c0302fa 0x11b222bc3d707c6 0x11ae1f984190c66) (w 0x11f61b583690789 0x161c2c0823f0bf5 0xf7435e8681091b 0x123e2ff836f06d6)) (q (w 0xf7420d8bdf1805 0x106224ac3e307ae 0x2b9c66684978f22 0x122c1af87ad1646) (w 0x132e24787d50b9e 0xa6c238854f06cd 0x132c318862f0592 0xcb407581fb009e)))) (q (q (q (w 0x1ef429e885d1802 0x1f3433186650f72 0x1f5c24587ad0b22 0x123c3ea85cf08ae) (w 0x1e6a1b3c4951092 0x196c3e64457892e 0xf741f18367118a 0xf8c1ee8e8f07ae)) (q (w 0x1a04219436787ae 0x106c5cc8c02892f 0x6c41eb83e307ba 0x164424b85051d66) (w 0x36e2247c48f0faa 0xf7424788c506ce 0x11fa1b3c3d707c6 0x81c777448f8cda))) (q (q (w 0x11bc2eb8abb0532 0x25443668ac30d2e 0x3ac24b85050d96 0x1254424835f0f5a) (w 0xf747478a2b0526 0x12561b383e307ae 0xf8c24a843f1c35 0x10fe34083d707ba)) (q (w 0x14145068c8d0fa9 0x10cc1b3843f0f7a 0x2fc43e643678d02 0xf8c1ee841b1806) (w 0xd9e1b387cf07ae 0x8de46a82370f99 0xefc1e280830899 0x10ce12d87cc8837))))) (q (q (q (q (w 0xdac1b485ff0835 0x10ca20dc3d707ba 0xf8c1b3841b0976 0x329c11b83d707ba) (w 0xf5c1ee83e306ce 0xc7417f42378f5e 0x7a17fc2cd03e2 0x7e31f864d0806)) (q (w 0x1f4a18ec1030909 0x1c0a1b3c0fb0202 0x7ec67c441b81b2 0x4c11b44338a7a) (w 0xe74673443f99ae 0x125671d88f0873b 0x85c18d4497928e 0x5fc5d3827106b6))) (q (q (w 0x3c6414481fc842f 0xa7427d89488997 0x11743408a1b0f9e 0xec426829d895e) (w 0x129226dc8f110b2 0x3e0226fc4250852 0x6344d5892d10ae 0x12bc1b8892108ba)) (q (w 0x136e24b88f109b6 0x2522277c66d19d1 0x117401d84850cca 0x199414e847e89ef) (w 0x136c22e84f71292 0xa7647884af11e2 0x327a26dc5411199 0x118427744f78d4a)))) (q (q (q (w 0x240c006894889df 0xa7624b88f1053a 0x11c423783710561 0xc761c2831c8563) (w 0xa7a1c2c4b50d15 0xdaa24bc2030402 0x21e2065c03b0196 0x16fc75d45119592)) (q (w 0x20040b581268a27 0xe841a588848a2f 0x32841cd80128a53 0x21245378aa68ab7) (w 0x3a8c33e88d9134a 0x2aa433185411102 0xe722b2cbab10be 0x160424683d50842))) (q (q (w 0x224c4f48db8873b 0x15ae2ff81c70aca 0x135420f83ff1ea5 0x15c612181fc8adb) (w 0x1db466686951645 0xaf22bdc78f0f22 0x15cc0d8838f1452 0x312c22b457f8aea)) (q (w 0x27446dc44579826 0x71e44a8469038e 0x30e428e855b0951 0x25d22c5c45d1b86) (w 0x4220e3c683038e 0x8742b84599801e 0x15c6166862b0c52 0x16ac5bc82011ac1)))))))) (q (q (q (q (q (w 0x158c20280348403 0x222a01ac1a30abe 0x166e1c783a11802 0xe3636b838d06a9) (w 0x1a3219dc33b06a9 0x167633887010c7e 0x1696282850d1629 0x224a2d9c57b0831)) (q (w 0x5d43f045c5838e 0x174e0b588228b8f 0xdd22eec4471a45 0x3d32132c2651726) (w 0x15b41df43758b6e 0x21322f1cc330742 0x1f84411816f1dae 0x49a2f7c42f0896))) (q (q (w 0x20043f085f182ea 0xf240f5805f0106 0xe0c42c80d50bde 0x21342f18aa910be) (w 0x11744d541eb8706 0x221c25781eb111e 0x178e1ac896083d7 0x12b22f7c2490c49)) (q (w 0x12dc25246078d02 0x3b5c30ac1751002 0x10bc22188870fc2 0x186e20e83630ada) (w 0x4ca30fc30f10bd 0x5740588623896e 0x14e40b2816f0fc2 0xd8c2b684e3085e)))) (q (q (q (w 0xffc7a9882309b2 0x14e2058c61b110e 0x35b4400456d82de 0x10bc44388230162) (w 0x12dc74a40b189c6 0x189e33d8cb08c37 0x2252314cee910f9 0x17162e280b18162)) (q (w 0x1f2a107c20f1449 0x1414252468b8b9e 0x3dc40b482fa8d23 0x1a96411888d1002) (w 0x360a353cf7d0a71 0x147430a46ad86b2 0x1bc45c9890a8d5f 0x20045e088228d67))) (q (q (w 0x3d3c1b888450d83 0x15ac2b484630a8a 0xd8c44381eb1106 0xb3a2b5c1c71126) (w 0x221c2768acb0a1e 0x220c5488889111a 0xd8c411816903d6 0x1ab236bc1c71126)) (q (w 0x1a6c37185e11d22 0x71c44983630aca 0x13b434885328d5b 0x2141e38887085e) (w 0x208c36b8801096e 0xe8442f81eb1106 0x223c356889706c6 0x1a9a356c1c71126))))) (q (q (q (q (w 0x112c0b987e10d5e 0xf1c6718887085e 0x220c2b284b7010a 0xd8c1d0885f03d6) (w 0x1abe0e38893111e 0x7ac441842f0d4d 0x1b5e0e3889306c6 0x184635c86110d69)) (q (w 0x184403e84030785 0xeec6c388491ea6 0x194c23284630036 0x217c2b2864f0c82) (w 0xd8c44783a10cfa 0x12b2308c1c71126 0x18442dd8f530a3a 0x19f40dd8b9300fe))) (q (q (w 0x21f413986f10c2e 0xe842b2885f0d5a 0x71c449888f06c6 0x112c2e386d68377) (w 0x221c35788010376 0x71c44983630aca 0x171e77c8f528377 0x177431585eb0b8a)) (q (w 0x16d437882650d66 0x224c1b185650376 0x11042e34611838e 0x16d42ee862b0b8a) (w 0x224c1b185650376 0x5e435345c7838e 0x21f4217844b0fc2 0x220c2b288870c22)))) (q (w 0x71c449836303d6 0x181c09e89f083d7 0x352c231851d02c6 0x17f4122824310be) (w 0x171c37183df0ad6 0x6ec2da81eb0c4a 0x71c44983630aca 0x48b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16979255381),(4,14563614787),(5,4685909894469454929945),(6,139102516093015),(8,116560313385109),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,127007754363015),(14,869299194304995473),(15,1139535514053419196),(16,571992890763640861),(19,66527433515093),(23,62871669684270893737582734),(24,139104395731097),(26,76171329727819428085964933),(27,761192459597479952),(31,1010193228122421062063626649629),(51,118761216049287),(52,876630),(58,572019281995980887),(63,9335137998563561709737),(72,1035950524204638342),(77,626460531658893266771336495249),(78,314473344153957999514575323181),(81,761165517469425716),(85,8855473088856117289024),(86,21103786617748996524953665551452348463),(88,995410428694569012),(90,106114214822033),(91,7674714826158011170956),(94,3689740663647176466457),(95,1099004218328096973),(98,626468994877572400713564594212),(101,896314743211597958),(104,17614096554156082120646062487361650708),(105,1157564208629350464),(107,9076545717540927807513),(110,9335151509363248554045),(111,50583239565331),(112,981900731069595794),(118,31435797993665150559920133),(119,1080990362527146012),(122,3689713644246086500356),(123,8855473066865884733464),(124,8486529200182671515712),(134,130857387475110),(135,1080995317645107374),(136,9445881515600565166270),(139,38387859393796452441923629),(154,2213847997219260760069),(157,972895728153124974),(160,725132872629526557),(162,262471399174598936929398964252),(163,118761551241349),(164,8855464081656862548032),(165,33249297426094277352079406),(168,1139543209829376169),(172,1103503968993730758),(175,4685981960860726591535),(185,132505782591621),(194,1031441426616098952),(195,548888),(196,140204713033921),(197,12953444521),(199,414377898989232148),(202,16711688370),(203,1315106069726666756),(214,3837386685927398170694),(217,9335016377178527531072),(218,161635054764071),(221,1139536062130757684),(224,1107994922492248199),(225,51682885181459),(227,16711581748),(229,508963938873499696),(230,16443228326),(232,1139547061610004600),(240,1139503072822354004),(241,572010485164728352),(245,1139525616770293812),(246,139102583586937),(247,4649056922773817245740),(249,1144046262251061300),(250,17114316851),(251,463922444504342535),(252,4685981958111746596951),(253,468430992672546863),(254,12483674284),(256,4686017992406457950253),(262,7969876220142590550098),(263,1148544910452138149),(265,756688859836784772),(267,1153027618821677201),(269,62871669742819887916654734),(271,508960089374457885),(278,508963937866604583),(282,1153054011597119655),(283,80273342496881),(285,1859774),(286,1139516821281775777),(288,139102583947432),(290,9335038888583285776436),(291,140750441848977),(293,2150158271677774314969489882882095),(296,118761685926086),(301,9335034403677772824780),(303,1153060609539629209),(306,9445872508951535820977),(308,117109331009684),(310,1153060609405583580),(311,132504104681649),(316,1157565308410200279),(320,77380587570808037050081478),(329,572019281593229374),(334,139649050722388),(336,15089733919008555704326),(338,1148544913740849359),(339,103366241058964),(344,633901773564567340621071032340),(345,1556646),(349,118208842694809),(352,9335137974922853712048),(353,139102449369175),(354,14429864108),(359,262473817100029646079260827668),(360,119859452272786),(361,29139474219027),(363,626472622282310627745756348604),(368,73752924623188422783451269),(370,810732054760554512),(373,14429986994),(376,9334921800491271078035),(381,262471096758649569834780794900),(382,138551351550132),(383,1148556456263917743),(384,436895897461628957),(385,16712114369),(390,299612925378856203508879925255),(391,1153060605781155993),(393,140200686117036),(397,12953575596),(398,9002984002601855688837),(401,32947139744644019507281964),(402,77078356138427317708398624),(406,4169459613798752854093),(409,14905446628856040898589),(412,2398355981899418304541),(413,9445818439365111021747),(415,139096341872727),(418,17181909207),(419,9002880402215824334996),(421,1139537711398584407),(428,9408843898519966613556),(431,80273342496835),(433,1139528365549494324),(435,7896021699202881994838),(436,108311694327940),(437,109411205955716),(438,116008275722372),(439,124804368744580),(442,9003096602489420095684),(444,1459212463857246212),(445,1459221259950268420),(450,139104932995287),(452,1031444175731146949),(453,262472306053458114634320543810),(454,42540468498610616544949466179386720444),(457,1148557009375502524),(458,1468229559387799623),(459,1468220762757849094),(460,83569393803297),(462,5152341178370925294362630842646726),(467,50583239294995),(468,1837514832556367876),(470,1035945575865442438),(477,1108018014988288207),(478,15089724916209562255388),(488,16510263462),(489,15053020595190753755202),(491,112709740839044),(493,572010484829118496),(494,113809252466820),(496,1040424432454123652),(497,120406322233476),(498,891792999561855078),(499,136905574195393),(502,972877036589940889),(510,32038895664264827462058000),(516,1107991623890280617),(522,468430992672694351),(524,98531513050719486512644174),(525,118779396986059571631013892),(531,569517103277352646072947966097),(533,131957436235919),(537,3837386693622905561120),(540,436891497200328721),(543,8855419053362740609158),(546,657599221734055969),(555,1260141845572805990214877411374053060770283552),(556,140204713124055),(557,14351972260597132320786),(563,140202431144134),(565,54168272163194087940543309825207550029),(571,103908211294240),(572,1148557008368713909),(574,972857792988758148),(576,990910679573102740),(579,9076469156347732467744),(580,9445881522748330311893),(582,76775866424604137023455430),(583,8117540287063797563573),(586,139654687866964),(587,29140346839060),(594,122060287959238),(597,140202229817479),(600,136904097587413),(613,135252883652780),(621,127008962560166),(623,131406136795343),(631,972894630655205523),(635,986392784616775858),(639,16913244372),(641,1067443828376248418),(648,138548733952137),(649,1153054009516753069),(651,54407270129734473669050376),(652,436884902009765913),(660,9335092942224443506740),(664,8486529178192438960152),(671,213861857525859),(673,15436906723),(675,972891881875906705),(678,1035953266741813344),(685,119861197504711),(688,129757741613220),(690,76473413496153559937130548),(691,247607957346947703477347958790),(694,436899746758762513),(695,1031441426616467592),(696,9445818447611515347120),(701,6632662411320140293001569326694466),(702,92365486825505),(703,609131789255621981330230534242),(706,468429892288651341),(708,1153061707843117231),(709,1139545960152228053),(714,9335151512110216159401),(716,810731505810817159),(717,64987105419145414041182260),(718,1121527164602876001),(719,106114214731924),(720,1012666085185398941849200246788),(721,3837377684775725842509),(722,4990007616071193459708759317930036),(727,76775866424604137023193254),(728,1639371844329504812),(729,1416251146015577968656245512340924377781076034),(738,121510062096436),(739,9445872475412873682996),(740,9298240007366002417800),(741,77380550699847784177729740),(745,810701262730567705),(750,1153054011127603376),(751,279807395833728110513388732462),(753,77076990962261834711072820),(757,1153054009650970799),(759,1085498367919390769),(760,436862909092601864),(761,1139514613868953628),(762,1144046262788341966),(763,1144046262788341934),(764,1080995317645164718),(765,1144046262788145326),(766,1144045712428351662),(771,122060220809414),(778,549710364511234482825064620049),(781,122060220809369),(783,9445872482559968092212),(785,118208238657672),(787,1148550411030372524),(788,58035080606268482583429145),(798,1148555906575147156),(816,9445881522749135487096),(835,119860794556561),(837,4685981958661636407358),(839,17181909208),(840,118761685827679),(844,125906699329705),(850,445704356718466013289261834292),(851,6641264762433906835488),(852,436899197472735261),(857,1139543212245393582),(859,1153060608667254972),(861,382838957635182617),(863,1035953269896061033),(864,6641512467010817654836),(873,14905541226988472623148),(877,1153061708313116862),(878,1144045712428294318),(883,6641264767382044704800),(884,140204444229813),(895,1751936540138848260),(898,1787965337157812228),(899,54406975053911631593898016),(901,1823994134176776196),(902,3318039),(903,1842008532686258180),(904,636377351706831180215142916232),(907,3252489),(908,3318025),(909,3350793),(911,3219725),(912,3318029),(914,3186959),(916,1153054008711389337),(917,136905574113449),(918,10847153946333888954391),(920,3252503),(922,1153060608666992819),(923,3350807),(926,3252517),(928,3350821),(929,3186983),(931,3252519),(935,1769972931565568044),(937,1783483730447679532),(938,441403896880578610),(939,1819512527466643500),(940,1842030525603495980),(944,3285297),(947,14352044320389790793794),(948,572024230469156911),(949,3910998008641085620268),(950,14499618272979467206722),(951,14794766178158820032578),(952,4538191810746502094868),(958,292763115857379348),(960,118760209195161),(962,3252549),(966,3187015),(968,3252551),(969,3318087),(971,14942340130748496445506),(972,14647120165776485146642),(973,14610298737421724516418),(974,14757800630218742456338),(977,468429893160902701),(981,16711983319),(982,80273342496875),(983,92368775725188),(988,1026900988382969956),(990,954843394345042004),(995,864771401797632064),(998,138548264091780),(999,1143994578694602878),(1000,1080944183911415920),(1001,963850593599782998),(1002,1035908187637710950),(1003,684627416702812184),(1006,96768365985801),(1010,657604719426961424),(1016,118208842637460),(1022,125359158239381),(1027,80273342496864),(1039,200118431785009),(1056,1148557008569901247),(1057,1148557009375518910),(1058,127008023134361),(1059,125906229469332),(1061,127008962699433),(1062,125908847091925),(1063,125908376821907),(1064,1134976930924896321),(1065,572017632124526614),(1066,127008022667411),(1067,9371981942711529709673),(1068,125908511531156),(1069,752167665607172197),(1070,544996034964398118),(1074,152464114477142015958780054168560415612934),(1081,1409190),(1101,8486475169637500076200),(1108,1564844),(1116,138542827675701),(1118,2150098844208105591415719610859524),(1120,604183655912792297256621645972),(1122,1117012568181407864),(1125,292763116058705949),(1128,127008761233577),(1130,1116972980930379896),(1132,1139536614974136489),(1178,92369177976853),(1180,752161617890566214),(1182,999908529421893767),(1191,51682885672982),(1193,1148536666665402575),(1194,382835107532316694),(1195,122106193763037305243140128),(1197,1153061708313116883),(1199,2150185501824502583400235148558340),(1200,1148539965267435730),(1201,972894631594729605),(1205,247613700556247612757293187076),(1208,118760209064072),(1209,495453140528439366),(1211,119307280253012),(1212,119305065365528),(1213,77380587633871627314897093),(1215,9408979022452780179644),(1217,141303955308608),(1219,1148557007965921461),(1220,1080990369707925609),(1221,140204713124056),(1223,4464621033075656753200),(1224,972861641279144000),(1227,141295700869184),(1228,2089126),(1229,17114652841),(1230,2089138),(1231,9335151512112632447172),(1233,1017919075747807296),(1234,1108012517094514854),(1236,1153061709319602272),(1237,127008090284242),(1239,1139527817807634585),(1240,47834460618772),(1241,869294245496037512),(1243,2089141),(1245,122060287959175),(1247,124809201172684),(1249,689132662241525788),(1250,10268868753),(1251,106115355779241),(1254,96113661366432238636785710),(1256,16712114228),(1257,16712106200),(1258,105016044560416),(1260,139104663568468),(1261,139104663273524),(1264,262470492037476332793191841836),(1265,9408979020804116955332),(1266,1148550412171165868),(1269,118209446748295),(1270,1098995419684708499),(1271,9445818439365111021737),(1272,118210855846020),(1273,139104932790465),(1274,16510238783),(1275,17114833145),(1276,102266125492391),(1277,1153061705292841113),(1279,1108020213004820678),(1280,17114316978),(1281,12752068743),(1282,12953395335),(1283,16510337171),(1284,9150269673680505856085),(1286,572019281996005438),(1287,134153036538004),(1288,1148554259388268664),(1289,118761014739080),(1290,122610379292876),(1291,105015844151461),(1292,119307280253014),(1293,118761685926023),(1295,626473226744648405331644784657),(1296,671089676497076253),(1297,12752117929),(1301,69825498669118),(1302,1728678),(1303,9335052421375286984858),(1304,17114218662),(1305,46733808001044),(1307,136901815607460),(1310,14429864102),(1311,1085473624411127944),(1312,16711876821),(1314,7083986620203070390325),(1315,65289225819766613115871252),(1316,16510337075),(1317,3984965149814021595204),(1318,125909249728676),(1319,1116958684795379737),(1320,16711999701),(1321,16712122581),(1323,21103644618587364169430307100682256390),(1324,9445881522749001547998),(1325,4686026999605779816518),(1326,633901773896676373164203933900),(1327,139100905971886),(1328,136905574113495),(1329,9003042553245503996057),(1331,572010484829143110),(1332,118210453381273),(1333,1139544861513105613),(1334,633902378470275652120437309614),(1336,135256306262164),(1337,9224471042172615540923),(1338,73753182891143736221933650),(1341,436895898602479645),(1345,140754200461543),(1346,6641512467010817769524),(1347,72543519111683178518225031),(1348,1153054011731607725),(1349,626455997485976331974442393747),(1350,140204578291884),(1352,98961750958101),(1353,114905475416096),(1354,508960090381033489),(1355,88255422209552704338296836),(1356,414377898519330836),(1357,127006949048406),(1360,8412688191692588884104),(1361,134153036538020),(1362,1139536611954204808),(1365,9445881522749001547966),(1366,554002134774620228),(1367,130857387729111),(1368,9445872510601273245915),(1369,127004935749768),(1370,1139532216055480488),(1371,1098981675319574661),(1373,382835108740366361),(1375,9445881522749001294017),(1376,105559626096665),(1378,436895898602283028),(1379,138544974929945),(1381,436900846605959197),(1382,8412688191693192757380),(1383,122602056810528),(1384,122106193763037305243082784),(1385,869299194305052817),(1387,9076599816266760175710),(1388,1126004373065261210),(1389,34156250018197383458308128),(1390,436895898602283033),(1392,6641264762434041053204),(1393,1031448573777313925),(1395,572024229798355023),(1398,9224480056518695886995),(1399,1148553160883421371),(1400,136905708437657),(1401,136905574113433),(1403,77380587377115861690359832),(1405,9408979022453518598337),(1406,311992929939422362203222278210),(1407,79171347292193),(1408,8449626720235536687237),(1409,851279296895164548),(1410,136905708208309),(1411,810701263603138593),(1413,1067415241476603952),(1414,81917643235378),(1416,1153054011731583152),(1417,16711868629),(1419,495453140528291910),(1421,52780920479769),(1422,1040424431178752087),(1424,1085493418707820751),(1425,572024230469492830),(1426,17114218668),(1427,1108004270018969747),(1428,118761685827731),(1429,106115557138606),(1430,495453140528439334),(1431,9003038032051945513128),(1432,1107994921686679684),(1433,1144046262788087982),(1434,314470321470415540720478142508),(1437,126457998540934),(1438,382843355748802585),(1439,32989308690452),(1441,609136323133165828765366542398),(1442,118757994471557),(1443,16711983320),(1445,292758716737069073),(1446,140200686010534),(1448,9445872513900143747260),(1449,8855473099851636269140),(1450,1108012517093875847),(1451,7969952822025031950489),(1452,636364051456599911014700556424),(1453,124807187701924),(1454,1076480171736342663),(1455,124806717800596),(1456,15503605895),(1457,999903582626250897),(1458,135255970693295),(1459,1153061709319389359),(1460,16510263471),(1461,139105066721452),(1462,127006345150639),(1463,15503704245),(1464,1040450275138142343),(1465,1359935),(1466,572019282063188062),(1467,8855473082259450224692),(1468,4686017992406793510960),(1470,135251876954175),(1471,140750441799833),(1473,15053034108739421585474),(1475,9445881518900375175340),(1477,1148557009375518913),(1478,972894629648466067),(1480,1099010815599329485),(1481,139101174472878),(1482,132506520756388),(1483,9445881518900173586611),(1484,1581222),(1485,1157564208629153856),(1486,32040223973969267557703684),(1489,16711663797),(1490,17181909173),(1492,968391028141875336),(1495,1135039062794510441),(1497,116009819324548),(1501,1098996520874180756),(1502,1747442840008957956),(1503,32039670540121858879045636),(1504,436895897662758937),(1505,1080994217999442085),(1506,77380587620358628872519861),(1510,106115355779217),(1511,123314603042287727034376258),(1512,69826371133531),(1513,8275537589216073184804686313168962),(1516,3173137230899041058820),(1517,32946918338680239438708780),(1518,140204444647665),(1519,14429986997),(1520,53332421550148),(1521,572010485097168925),(1522,572010485097603104),(1523,1153061709319692478),(1524,9445881522747390746814),(1527,32038784983802034472189980),(1528,140204712845505),(1530,1139531666433941652),(1531,7969930302377627287687),(1532,633902378470284644474674446456),(1533,1117015317564457080),(1534,1139547059596730488),(1536,572019281996062790),(1537,981897982156210240),(1539,140204712902849),(1540,1139536062601142440),(1541,1067415241476603984),(1545,508960089911697440),(1546,2150158273189152981948456065581074),(1548,572024230267822139),(1549,118761685901510),(1550,9408965508355497582782),(1551,69827176046639),(1552,9445881522748665634985),(1554,9408979022453853921468),(1556,1148557009375445207),(1557,69826370871355),(1560,277330608654923736974124138512),(1561,127008492937429),(1563,3099395315889445421062),(1564,135254830145749),(1565,9408979023553701462238),(1568,9408979020803647135934),(1569,1139542110049312935),(1573,3837386691975785865248),(1575,139101174407316),(1576,1153039714992767040),(1578,31435797993673398306627605),(1579,138553432137854),(1580,486445941273698372),(1581,139101174407332),(1582,1153061705292939440),(1583,468429892825489444),(1584,17614157431096058850378155918396276740),(1585,96114288681857373589422126),(1586,1139543209829433489),(1588,4685981960860726730799),(1590,69825297129531),(1592,141295700803648),(1593,626471413061253009550160543838),(1594,52780115107861),(1595,1004372544080191591),(1596,1148550411634622679),(1599,572024229395554336),(1600,4501496501875354517541),(1603,227806962269875428960164167684),(1605,414377900465856589),(1606,15503909077),(1607,14429962421),(1608,9298118379386046660742),(1610,16845365342),(1611,136348636741648),(1613,69826370846779),(1620,140750441906352),(1621,9335169515514951745656),(1622,436884902144081945),(1623,21103644601263457654040081686669410348),(1624,9408947495606255362220),(1626,9445602264933595480209),(1627,67103352950386161726840870),(1629,1040450275608494216),(1630,1117025213370474616),(1631,16913244367),(1632,1116972981131706488),(1633,53332488609824),(1634,76473081297118850762317849),(1635,454892702778163205),(1637,122408425186410819356295234),(1638,119688342092277903713206338),(1641,1040453574143295654),(1644,3984965149814424215629),(1645,959376134184804486),(1646,118211795656837),(1647,972891882479747205),(1648,1108004270019068111),(1649,8412688191692588777604),(1650,118761216065669),(1653,633902378359595187678180262094),(1654,972890232742617221),(1655,1040453574210543748),(1656,9445881522748665798861),(1658,77380661420849022000414892),(1663,1468220762757849127),(1664,140204511576175),(1669,1148538315999994054),(1671,454914145603756037),(1673,8486475169086804394118),(1674,139104932995285),(1675,436900846606229533),(1677,127008090284179),(1678,972877036053012613),(1680,9445872513900143747292),(1683,1080989266169765993),(1684,1139516820744937641),(1685,13356220551),(1686,140204712665248),(1688,972877036053012627),(1689,140204444623064),(1690,950343643813716100),(1692,77682818994189795821527122),(1693,16845881510),(1695,5192923331761572758825936777707600),(1698,1080990365681393769),(1699,631424986976148929156377723040),(1701,129757741392005),(1703,139104933036273),(1704,123314344747336099095494722),(1706,414377900465627161),(1707,633902378470266619079974944941),(1708,75566940623003356736667826),(1709,136905708437719),(1710,869299194305134737),(1711,9371815283689612124255),(1713,52232909922324),(1714,2292182186367927534890498210152492),(1716,75566940623003906559590578),(1717,9003002018649834406021),(1718,436899746758762521),(1719,238708374383042582),(1720,436878302859436054),(1721,3578961113414436593686),(1722,125906229428372),(1723,4685909891720541642781),(1724,9445881516150320775343),(1725,5704802357),(1729,9445881521099398504670),(1731,130857387704535),(1732,9335137994715808047252),(1734,292763116192899092),(1735,382841706011574301),(1736,1031443076219551892),(1737,8449559153044570308740),(1738,1085493417432424617),(1740,1144046262788145329),(1741,1040450275608395912),(1744,1153060606586691772),(1746,127008962683044),(1747,9335151509363719110844),(1749,2069045966237253733791156425342980),(1751,16510509246),(1753,9335047913926496256052),(1754,9076090847380084334612),(1755,136905573990615),(1756,16712106199),(1758,15503605929),(1760,554003234286264358),(1761,139102651064525),(1762,508960090515251217),(1765,118761685901447),(1766,1040450274332835975),(1769,118757994471559),(1770,1099005318040944804),(1771,14227628085),(1772,130857387614374),(1775,127006345150630),(1776,1139547611097374873),(1777,1153061708514320560),(1779,1153061709319626945),(1781,436884902144081949),(1782,135254628827351),(1783,1108007568822436055),(1784,633901773896676373164203933905),(1785,122105677222655503794348064),(1786,118760477499525),(1787,118210252128422),(1788,1148557009375502556),(1790,140204511707358),(1793,752158319288533062),(1795,16711852185),(1797,98410317651988),(1801,73753182891143742128226472),(1802,10847153946333888954374),(1805,981897982155882520),(1806,9002857884217955950761),(1807,292749920375586836),(1808,77380587633871626241040558),(1809,959354691829006472),(1811,87971199090833),(1812,454892702778236933),(1814,130618134431408136),(1815,135805055565988),(1817,1107991623152033961),(1820,1139531116745236676),(1821,2040021),(1822,1031445275242807444),(1823,4169432590551519699012),(1825,8117526774614909689990),(1826,125909249466501),(1827,76473819473161766634635384),(1830,105015844151468),(1833,9408979023553701093565),(1835,117110941851801),(1836,138544304267317),(1838,15089828501747556081668),(1839,53332421533776),(1840,83568588398613),(1841,2292184663457042605729569818902594),(1846,1022438075987951764),(1847,53332622811168),(1853,152464114477142015958780054190553332850734),(1854,3726688205987186515988),(1855,16980582641),(1856,74959009166787955059736629),(1857,5071216486275903656476699322957944),(1858,1085498366040055973),(1860,3910970977696532979718),(1861,869296994006646920),(1862,1139532216055480348),(1863,119860593524832),(1866,122060287959250),(1867,1116976278525190177),(1868,572010484829044787),(1869,116551789518869),(1870,1728702),(1871,4686022496006420889679),(1875,119687567288493311217205314),(1877,1148555359906676908),(1880,122060287959206),(1881,4685981958661636603942),(1882,130857387729065),(1888,436895898468089885),(1889,436895898468065297),(1892,1031430429688012936),(1893,4169459613798484017169),(1894,436899746758729745),(1895,3579082728200118837280),(1896,436899746557763616),(1898,4169459613796068098093),(1899,121502545084448),(1902,1085473624411127961),(1903,32038895677780574146494492),(1904,896324638145159302),(1905,1040455773300588713),(1906,14161526950),(1910,238708374383042568),(1912,1153060608667254845),(1915,1144046262251462825),(1917,743153319124181090),(1918,756658069417115701),(1920,968388282382753937),(1922,436884902143983641),(1923,135802303979684),(1924,4169459613797343174701),(1927,1139532216055480416),(1929,3136252770842604445716),(1930,17114341554),(1931,1108012517094375559),(1934,508966138500735047),(1937,572019281391763503),(1940,69825297096763),(1943,17114325164),(1944,140199679328422),(1945,1139543212245418148),(1946,1153060608197492941),(1949,1035911484024823841),(1952,88255274473445787856699396),(1953,92365487054933),(1954,1319609671501783044),(1956,1112523264218669252),(1957,76473007717332334281031812),(1958,1099008066954502340),(1960,106113677393944),(1961,981897982156111924),(1962,138553096519884),(1966,140203236147366),(1968,119860593524904),(1969,1135006067848323093),(1970,1076417492459233350),(1971,102266125295759),(1974,83569326858261),(1975,9003096601389706879145),(1976,98966247743509),(1978,1153060605781156000),(1981,14905446628856040955950),(1983,34156176262752335741722694),(1984,468430992873914404),(1985,572019281996046430),(1993,88520953921552),(1994,98962288320564),(1996,144128933447737351),(1997,132503634845865),(2002,508960090515578897),(2005,32038895686789422668619804),(2010,9445881522749001294014),(2011,1153027620096835737),(2014,16040575151),(2019,3874271165776117669908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x352c30384651765 0x224c1b185650b6a 0x10a442f81bb038e 0x1894122855b1ea6) (w 0x15940dd85b503d6 0x9160e3889306c6 0x19542a08b650bf9 0x9141ea8a6b0c8e)) (q (w 0x171c37181eb0c4a 0x15940dd85b50cc6 0x6ee0e3889306c6 0x7ae28e85231ea5) (w 0x9ac7cd82890589 0x15940dd885f048b 0x6ee0e3889306c6 0x71c449824506c5))) (q (q (w 0x9963788264848b 0xd8c4268b211b65 0x217a162c1c71126 0x14ec69c4245848a) (w 0x1b140a585658c66 0x14e429a862b0826 0x6ec24584e30162 0x220c12288870b6a)) (q (w 0xd8c425888b058a 0x27e20a5c1c71126 0x193434f8d3b11b2 0x16d4331814b0d72) (w 0x225c184885f060a 0xd0c192834105b2 0x2c1c443414b910e 0x18cc6458e7a8ad7)))) (q (q (q (w 0x173436e85730442 0xe3c1d086251116 0x14e42878691085e 0x21fc27680211596) (w 0x6ec5f285ff111a 0x224c1b184b7112e 0x52c1928823038e 0x220c12288870ad6)) (q (w 0x1b9a010c5b5058a 0x220c443814b8ad6 0x113c30345c7858a 0x185e0158b9c8c23) (w 0x1844236846f07d6 0x143c282888d0a56 0x224c5f283630d4e 0x3e544414611838e))) (q (q (w 0x14ec53a46ad858a 0x18942e685730c66 0x222c3568539085e 0x171c308838f0a52) (w 0x15ac19288970042 0x16d433185450376 0xb144418245110e 0x3d4c2e28ab08043)) (q (w 0x1acc2ee862b0bd6 0x914010887d0de2 0x2d8a010c6630b6a 0x2e4c1a4844d03d6) (w 0x1a7435c86b106a2 0x224c1b183df07b2 0x9162e2887d038e 0x1a9a162cb77112d))))) (q (q (q (q (w 0x110c3f088870c2a 0x10bc7a9855b083e 0xd8c2e2884d1106 0x17ca1a4c1c71126) (w 0x221c3f086b91d86 0xd2453584490c9a 0x10bc0108663048a 0xd8c2e2884d1106)) (q (w 0x2dda122c1c71126 0xb121a8c5cd155e 0x20043048bf1108a 0x6ec1b1853902d6) (w 0x13b40e388931122 0x213444180211046 0x71c449836308c6 0x10041a4888710fa))) (q (q (w 0x10bc2e282450b4e 0xb164208fb4848b 0x13b429943498cf2 0x9b42f9864f0b4a) (w 0x9b660586b70d62 0x9b421d82e50d81 0x9141df83c706e2 0x6ec44188871122)) (q (w 0x841a88663109a 0x9b60e3889306c6 0x1b245e683051969 0xf6635a86930d3e) (w 0x21f41ec817f0135 0x2f9412a8bda87b3 0x5d430686091826 0x20041ec87e10876)))) (q (q (q (w 0x225c1a8826d096e 0x9142a2887f0692 0x220c44380211122 0x224c1b1884d0376) (w 0x103c331887d038e 0x304c5f28e6284ab 0x21fc21d81eb0c2a 0xd4444885450376)) (q (w 0x71c44983630042 0x191432784ac84db 0x5821a4c6630d72 0x26c1a485c30636) (w 0xd8c0f5817f0132 0x9b43f081c71126 0x103c12a86e5112e 0x2134441887d110e))) (q (q (w 0x9140e3889306c6 0x224c1b18f530ab6 0x20c7454099838e 0x173c2ba808f0362) (w 0x2c0c0ce889705de 0x1b9401c86b91116 0x193429d85410ac2 0x29ac1bf8f35081a)) (q (w 0x6ec01088910b82 0x25c10d40398cc6 0x21f45c9826302fe 0xbc09f8f66811f) (w 0x9240f5817f145e 0x169c2e183510c16 0x23c4bf86b9112e 0x21f40dd80211122)))))) (q (q (q (q (q (w 0x224c1b184630cc6 0x208a017c69d038e 0xbc3f0843b1d86 0x220c44380390132) (w 0x71c4498363109a 0x91443e80211122 0x12dc0408970805f 0x5bc40087e10073)) (q (w 0x138c43e85391ada 0x224c017882306c6 0xe4400408f838e 0x208c1b1887d02d6) (w 0x11b201cc1c71126 0x123204bcac50c2e 0x222c33e83a10a82 0x2fc457e83510832))) (q (q (w 0x71c44983630916 0x1e3c1ef80210376 0x21fc44684c50eda 0x25c01c86331596) (w 0x10dc21d84310fc2 0x13e44118883011e 0x21f42a2888d098a 0x84448802f09c6)) (q (w 0x15042d9888a8073 0x11a427e8a6b0a76 0x6ec245888d10fe 0x224c1b183510cc6) (w 0x22442188437038e 0x156c1df408f8042 0x25e2578dc30706 0x20043f084b70a8d)))) (q (q (q (w 0xdfc29c8d6d02de 0x220c27184fd011e 0x71c4498363012e 0x224c2528362811f) (w 0x23c4114099838e 0x11b430b846e811f 0x23c5f888968137 0x71c44983630072)) (q (w 0x221c017824510fa 0xd8c6d9884c805f 0x26a01cc1c71126 0x115c73186330a56) (w 0x18b463f86c71826 0x208a047cbe508ae 0x2b43cb89570666 0xe842a0848d081e))) (q (q (w 0x2f94047888b0cfa 0x122c446887f0d7a 0x5dc0dd8c130a8a 0x224401784b71002) (w 0x221c25788830042 0x26e0e3889306c6 0x29ac056c4671ea5 0xe8455785410bda)) (q (w 0x71c44983630cc6 0x224c05683628437 0x195c25640ad838e 0x208c27686a4848b) (w 0xe3c056840f04ab 0x5dc60981b10af2 0x221c25788831002 0x224401781bb096e))))) (q (q (q (q (w 0x29ac10d888b0042 0x71c44983630cc6 0x12b2056c09b112e 0x29ac1ac8679145a) (w 0x71c44983630cc6 0x98e056809b112e 0x9241b582e110bd 0x169c270860b019e)) (q (w 0x33ac2ae86590aca 0xec424d855b0ae6 0x98c1c7839b0746 0x198c5358359015a) (w 0x22440dd84af1106 0x1a6c1b186790042 0x26c44b821b1116 0x181a056c1c71126))) (q (q (w 0x14ec2b9838f0a4a 0x222c0dd83630ca6 0x224c04d88970436 0x2bf204dc0ad038e) (w 0x174412a40ad89ca 0x26c2e68aaf1116 0x220c40081771826 0xd8c25784b7110e)) (q (w 0x224c0108891005e 0x304c056409b838e 0x181444185370a72 0xc143558341109a) (w 0x17041ac86df14b2 0x19e4245888d10fe 0x225c34d88870ba2 0x1734557888b06a2)))) (q (q (q (w 0x84448802f06c6 0x1ae2056c1c71126 0x141427186df13aa 0x33e34d85370a72) (w 0xb5c36f84e3159d 0xd0c1a082d9060a 0x198c05680cf0c0a 0x221c34d8679065e)) (q (w 0xd8c2e68351112e 0x224c0108891005e 0xbc4438b07038e 0x21344a98db2815b) (w 0x71c449836308ba 0x141425340cf8136 0x19e441181711596 0xd8c01780cf1106))) (q (q (w 0x33e04d81c71126 0x26c1ac855b0131 0x224c1b180cf08c6 0x33c3298a6b038e) (w 0xe3c2b940cf8cc6 0x86e22786330946 0x161a067c0cf110d 0x19f41d08541047e)) (q (w 0x1f8211fc5f50bf6 0xd8c3488fa51e02 0x8444881c71126 0x2c8a131c09b005e) (w 0xcd4306862d0a5e 0x220c3458573011e 0xe6c1d080391116 0x122c446887f071e))))))) (q (q (q (q (q (q (w 0xbc2a281bb06c6 0x225c05680211122 0xe60e38893019e 0x11247a9869d1a7d) (w 0x10bc2e287e10886 0xd8c34882631f4a 0x26c44886630376 0x8437d8893015a)) (q (w 0x33c0e3802f065e 0x398a047c8870072 0x1824284850f07ee 0x98e43f86290a6e) (w 0x71c449869106c5 0x1e5c16c895684db 0x138c34986950d6a 0x10c413685350d8e))) (q (q (w 0x20040bb8263086e 0x221c37d8039011e 0x15140dd888d10fe 0x2244017832f0cc6) (w 0x225c056809b0042 0x952010c1c7019e 0x200428781771826 0x12bc25b88871106)) (q (w 0x71c44983630132 0x22241b1859b0a0a 0xbe0e388930042 0x84444859b06c5) (w 0x23e0e388930073 0x7243f08ced046d 0x222c32b82bd1f4a 0x15fc254888703d6)))) (q (q (q (w 0x1a0425b80991652 0x1b34363862d060a 0xd8c01781bb011e 0x255a047c1c71126) (w 0x10c43ac87970f46 0x221c0bb8537179e 0x21fc64688830b46 0xc246368889111a)) (q (w 0x1b1c34a862f0c5a 0xbc01081bb0d9a 0x20040e3889306c6 0x13c744408f811e) (w 0x21742b982010133 0xc24316808f1116 0x223436686c718da 0x224c01088890376))) (q (q (w 0x2dda017c02f038e 0x17fc35e802f03e6 0x17346c3888a805f 0x1e8c305853b0a7a) (w 0x72c12a408f8b56 0x21fc3ac8bef007e 0x95204dcc13111a 0x26c118860d0862)) (q (w 0x46c64688831826 0xd04443808f057e 0x6ec01088890686 0x2b60e3889306c6) (w 0xfc44185051871 0x10cc3ac8bef0136 0x221c04780ad1116 0x21fc1a08343057e))))) (q (q (q (q (w 0xd8c33c8889111a 0x8401788970236 0x23e0e388930376 0x11742578dc30bc5) (w 0x26e0e3889306c6 0x6c43018efb03b1 0x222c29e857712e6 0xd64256838f0742)) (q (w 0x19e401088890376 0x224c1b1802f112e 0x217c0418249038e 0x952056c2570fc2) (w 0x220c444853d1896 0xbc44b811b0136 0x361a067c1bb0042 0x12b400f8da10d9e))) (q (q (w 0x7e33c83a10786 0x222c0e4c0cf110d 0x2b41f48449003e 0x224c017889706c6) (w 0x1f8442f8083038e 0x7e16c808f04ae 0xdb2056c3e90391 0xe8400d83c30702)) (q (w 0x20c22480ad1116 0x23c12b87e110be 0x224c1b1801f08ca 0xa94445401b838e) (w 0x3d4c4438c13019e 0x7c32984630036 0x225c04d888306c6 0x6e0e38893005e)))) (q (q (q (w 0x221c00fc44f1509 0x2b64b9888a811f 0x1b7c1c783a10b9a 0xc140478525095a) (w 0x6ec08d801b067a 0xd8c33c80211112 0x220c34d81c71126 0x6e01788970136)) (q (w 0x127c1e0840512f5 0xe3c4b9408f8c82 0x6ec42284a91116 0x12dc33c80211112) (w 0x224c017889706c6 0x17146f840cf838e 0x1ee03d8d348393 0xd8c36781c9011d))) (q (q (w 0x1a6c01081c71126 0xe84056408f8c82 0x1ec04784a5071e 0x33c23284631ea6) (w 0x22240dd85cd09be 0xd8c25b85ff0042 0x71c449802f112e 0x208c2768ada811f)) (q (w 0xe3c1d0888b12e6 0x6ec36f84a5060a 0x1a6c33c80211112 0x26c4418363096e) (w 0x71c449802f112e 0x6e00d8801011e 0x6c0178525112d 0x221c0e3889306c6)))))) (q (q (q (q (q (w 0x354570401b8ad6 0x1194227807b025a 0x224c1b1845d1106 0x2002017c165038e) (w 0xbe017808f8ba6 0xd8c01784b7011d 0x188a017c1c71126 0x224c1b1846500f6)) (q (w 0x604383408f838e 0x21f441184ed011e 0xd8c22e88830036 0xbe01781c71126) (w 0xd8c22e801f1105 0x221c01781c71126 0xbe5f28456803f 0x220a047c1eb0949))) (q (q (w 0x156c047409b8dce 0x2b60e3889306c6 0x225c33c835919d5 0x33e2ff83a10b36) (w 0x71c449808f06c5 0x2b41ef869d019e 0x22240e3889306c6 0x17cc35b40ad8042)) (q (w 0x14cc2d384e309da 0x16cc218850f1e3a 0x2fc444b8c0116ee 0x223443f888b0a7a) (w 0x6c43e85ff0916 0x8444481bb07d2 0xd8c0568dc31106 0x26ac0e38893110e)))) (q (q (q (w 0x71c4498363003e 0x1b9401c8896815b 0x224c00d887d015a 0xaec42f4039838e) (w 0x71c449836302fa 0x2a12067c01b10fa 0x14144458b230c5e 0x7c1b184a51356)) (q (w 0x225c44380cf0072 0x6c43e80ad0dca 0x23a056c1c71126 0xe405688831b86) (w 0xe60e3889306c6 0x1834116869707f9 0xbc2188ae702ea 0x8042ba832d0b66))) (q (q (w 0x21fc5f8889716ee 0x21f42ff848b111a 0x200425788830036 0x222c29e8363096e) (w 0x8444481bb110e 0x6e01c81c71126 0xe428284af0135 0x71c4498363110e)) (q (w 0xd8c25b88010ba6 0xe40e38893110e 0x6c33e801f095a 0xe840e3889306c6) (w 0x71c44983630036 0x7e33c8c3a8037 0x223443f84391995 0x223419e833302da))))) (q (q (q (q (w 0x176c362888702de 0x224c1b183a11116 0x3b845174039838e 0x221c0b784388137) (w 0x11fc04d855a815b 0x220c4ed845d1b86 0x71c44983630746 0x11a401880108137)) (q (w 0x4600d88910136 0xbea067c6f10c3d 0x220c27681819ee2 0x22340088bf50393) (w 0x224c1b188871046 0x220a008c801038e 0x22342718db30302 0x12bc0e441819002))) (q (q (w 0x33c40081810022 0x6c448888d015a 0xe6c282888702de 0xd8c1d0888b0bb2) (w 0xe443e81c71126 0x7c44b40119046 0x224c1b185cd0022 0x141400d8891038e)) (q (w 0x8444481bb12e6 0xd8c1d0888b071e 0x2fd2008c1c71126 0x220c27184af0136) (w 0x221c0b78acb0a6a 0xe60e3889306c6 0x221c441816f1595 0x4401c81eb1b86)))) (q (q (q (w 0x71c44983631046 0x140c0ec40118fc2 0x217c13a80830c4a 0x25cc2bb85cd0362) (w 0x222c29e838f0376 0x71c44983630742 0x4422580211112 0x145a008c01b1122)) (q (w 0xf0402f807b1ee2 0x128c7a984650806 0x19e444380111a16 0x224c058882306c6) (w 0xe66d98883038e 0x25cc42e804f177d 0x16145428d0f1896 0xe425b88011dae))) (q (q (w 0x22342718db31106 0x7c2e688870376 0x14f40e3889306c6 0x1b8c34d8d831116) (w 0x84444801b1122 0x16f40b8833d1de2 0x208c5f88cf510fa 0x19e44438c41060a)) (q (w 0x1a6c0e3889306c6 0x6c44888970dc6 0x224c1b188970a4a 0x12dc3484039838e) (w 0x952056c8010137 0x4468b850f0136 0xd8c6e1888307d2 0x208c0e38893110e)))))))) (q (q (q (q (q (q (q (w 0x147425240b18072 0x14cc31480ac819f 0x22241b184eb0b0a 0x840dd88870022) (w 0x952056c1c71126 0xcbc05688870a1e 0x23a056c8870296 0xd8c056808f896e)) (q (w 0x2b60e388930022 0x33a0a5caad0d95 0x3d4c0568883095e 0xe400883630162) (w 0x7aa056c1c71126 0xd8c25282810b76 0x6c44881c71126 0x4b41e087fd0022))) (q (q (w 0x5ac0b7880105ca 0x220c4118acb02ca 0x33c7a984471b86 0x21f4378801106c6) (w 0x221c00d8891015a 0x6e0e388930042 0x1b9c056c5d3110d 0x12bc25b88831002)) (q (w 0x224c44383630036 0x35ac084401b838e 0x276c09e84af17ea 0x138c2768a2f1106) (w 0x118c008809b0a0a 0x71c44983631046 0xb3a058c8870036 0x1a4425788831ee2)))) (q (q (q (w 0x84444888d0162 0x26c40080ad0a1e 0x4444380390036 0x2c60e3889306c6) (w 0x3dc4067c4ed059d 0x3d4c6e188831046 0x26c40080ad0162 0x223401c801b0a1e)) (q (w 0x224c010888906c6 0x6e4438011038e 0x208c7b8816b019d 0x129201cc11b111a) (w 0x222401c8883095e 0x6c010840f0022 0x221c0e3889306c6 0x8404788008043))) (q (q (w 0x440e3889306c6 0xd8c291801b07aa 0x4600d81c71126 0x6e2f38521003d) (w 0x7e26680c11829 0x86340828b0571 0xe6038839f0add 0x1662008c0111129)) (q (w 0x3b84270408f802a 0x80c1a0409b88fe 0x2c63718cf0815b 0x1b64710824314b1) (w 0x279475540c18d36 0x4b612185fa819f 0x6b209ec0e70835 0x84472641818822))))) (q (q (q (q (w 0x38c41641ad859a 0x24e415e41bb9016 0x129c2528657071e 0x124c319872c8393) (w 0x18dc14d41d98932 0x3445941eb88e2 0xe9478b41f391ae 0xb3450742018cfe)) (q (w 0x33633580cd16de 0x33432c82d516dd 0x19ac14185410cfe 0x157c10e8aa2819b) (w 0x15040e281fd034e 0x19fc1e880cd0cd6 0x8462a08200819b 0x33410883e10f5d))) (q (q (w 0xda2066c5411c8a 0x1f42108c56315c6 0x8440d4821d846e 0xeac78b42118cd6) (w 0x3443442438cfe 0x2024002880a84ab 0x19a41c4855c84c7 0x23b400288fe84db)) (q (w 0x117c047848484eb 0xa961448a168503 0xf220a3c4bd028d 0xb561be82cd888e) (w 0x8da170c0e31c59 0x19ac0d482ab050e 0x19a46b441a9854e 0x74632d81d085cb)))) (q (q (q (w 0x97a177c6e51bcd 0x19b44f6425f8dde 0xd263318a6a866b 0x298a179c2f31c39) (w 0xc4417843518cd2 0xc463728c2085e3 0x15c2191c5970645 0x3641694359835a)) (q (w 0x39ec0f4824a85a7 0x92e338839c83d3 0x247a186c58f0619 0x24aa1b1c92b0b1e) (w 0x3d8c40d437d8b22 0xdf61be89408703 0x9421bac37f06e9 0x238a128c36b06da))) (q (q (w 0xe7647a8389800a 0x158a1d5c31b0569 0x15044d243b1870e 0x40415343c18cfa) (w 0x1400688e487a3 0xf86191860887b3 0x7f2202cd630715 0x8ec511840d9ede)) (q (w 0x1954144840c8837 0xadc144841a881b 0x2040828e228837 0x7860f08878883f) (w 0x10e611582310af1 0x1fda224cacd0759 0x1c4745445782ea 0xa2401a87cd037a)))))) (q (q (q (q (q (w 0x19740ca86550516 0xd64a0858d123e 0xa244e989c71dc5 0x24ac6de86430caa) (w 0xc0c1f34035806a 0x83201ac035032b 0x9427587051d4e 0x11bc089811500be)) (q (w 0x26c41b88121024e 0x130c22888d7126e 0x244424584690236 0x10442728c60841b) (w 0x14dc4a78535009a 0x235c49b84931cde 0xf9e074891108a2 0x114472e85a11b55))) (q (q (w 0x354476783d288cf 0xf9c285850708ce 0x24dc10680e901b6 0x36e488845111ae) (w 0x36a106c6430835 0x21e206dc911158e 0x9c5d7837d1dee 0x35dc41e43e7928a)) (q (w 0x1216428894888cf 0x1214457872910f1 0xf9e06d881b07ce 0x21e42288a210b3d) (w 0x36c40d83e70dee 0xd8a06dc911107a 0xcac4ce837d041a 0x2514013867b1336)))) (q (q (q (w 0x1b6206dc87901b6 0x36a106c6a10a3e 0x21e472c80a3006a 0x114456e883c806b) (w 0x39644e88af31036 0x8ea1f3c91101b6 0x77c3888b5b035a 0x24ac2c6891f0342)) (q (w 0x36c0e3894107ce 0x28e43c8e590146 0x396406d8ba5038d 0x20f42768a94838f) (w 0x214041881b0fee 0x24444a081c70146 0x119c457408390f2 0x20c5ee8949006a))) (q (q (w 0x244406d8e5913a2 0x118c28e8606806b 0x28e753803e8107 0x4c41348b8d0a21) (w 0x240206dc4bd020a 0x36c47780350fe2 0x13b42178532838f 0x20f40428911078e)) (q (w 0x1f341d184a50a0a 0x240408084b701f6 0x71c06d88ef006a 0x71e25b8dd281b7) (w 0x21e2134c2831479 0xbdc6ab40db81b6 0x119e3b38bbc87cf 0x1032242c4010ac1))))) (q (q (q (q (w 0x34ec36f440d8c86 0x7f45468a728933 0x19ec2928c388937 0x88c1148578893f) (w 0x130e21c83410947 0x15dc2e681b10931 0x186a24cc67b0ae6 0x103415b44c59d3a)) (q (w 0xac1bd440d8316 0x183410283fc86f7 0x3ec3e943fd8c12 0x2ec04a808b1c4e) (w 0x91c1a6831b0172 0x2e600e88688117 0x13da05dcb591655 0x36a142cd5d050a))) (q (q (w 0x26cc43444df85ea 0x20426f82850636 0x5f450c8132850b 0x302406d44f78102) (w 0x3c0d48d5d003a 0x69418d41a98202 0x23f426f83d10352 0x22c05d8352834b)) (q (w 0x20412382770896 0xb4405c40bb82fa 0x2e60b0815b09ba 0x234221828504b5) (w 0xc6c04586f50166 0x25405c831f069a 0x69471380fb0fa6 0x107c27b86830176)))) (q (q (q (w 0x22e123817d0102 0x199c1328b2f04dd 0x3edc046c27305ea 0x4204ac2f50de2) (w 0xbd400840b39656 0xd1c19a8c908173 0xaca05dc66d1656 0x19b414182f30636)) (q (w 0x6dc0de80ba82b7 0x324205dc00d02b6 0xac233415b81fe 0x58627688ee8057) (w 0x234a0d2c00d0711 0x296c59140098012 0x91e31e80108353 0x23ba132c6ef1281))) (q (q (w 0xd2137c901006a 0x23f44758035800a 0x99434784b50976 0x9de25a826e84cb) (w 0xa1641680051055 0x23aa0cac19504c9 0x37ba132c00d000a 0x2502168c6790a36)) (q (w 0xd1e47e82f384ca 0x347469881c70439 0xbce179893e869b 0xd321c4c39f077d) (w 0x14e21a6c4b702fa 0x330c16743d18826 0x107e2828aca859f 0x30944c38bc3054d))))))) (q (q (q (q (q (q (w 0xa2c10e44dd85ea 0x2154232889a89bf 0xaec5a2821d0516 0xd1c15dc4b7038e) (w 0x9a27bc93f02fa 0x2f7c1a344fd9a8a 0x12bc2c543478022 0x31c53d88eb0a07)) (q (w 0x99447e8bd90d02 0x18c03081211282 0x1fcc0b288cf05c2 0xd1c41c80e302fe) (w 0x34b44a0417f927e 0xd6c17b86f484cb 0x1a04265826706a6 0x62c13282f311fa))) (q (q (w 0xc5c486887502fe 0x5fe0ca84f7102e 0x33920c5c33b056d 0x3ac54c42658742) (w 0xcee02a82b285e7 0x421a3cbdf0021 0x2ec43c415182a2 0x2f7c05dc90104de)) (q (w 0x36c40d435b8022 0xbd40468ca889ef 0x5fc008835b0de2 0xbd62ad84ac811b) (w 0x23da1adce6f0289 0xcfc47943d987b2 0x141e08c8122895b 0x62a281c6810a05)))) (q (q (q (w 0x27bc0f686f10d02 0x62e0bf83170de2 0x38c18680ed12bd 0x21bc410853d02d6) (w 0x21b4435887110c6 0x2e4c11082d90d7e 0xd2c54d810c8a23 0x46c28885e5038a)) (q (w 0x1ffa086cb93051e 0x7165c986f116fe 0x712288c1a511e9 0x2340bf818b021a) (w 0x19546fb81ec821b 0x198c2da8e13046a 0x1bc4046828f021a 0x62c5c982f7062e))) (q (q (w 0x8f47ba410d82fe 0x5fc378818b021a 0x62e16d86ba821b 0x159a0e2c4b51a35) (w 0x9da11ac29901b2 0x9de5a3823d8976 0xcc12084b51b35 0x9dc32e83870762)) (q (w 0x71412042f78a82 0x80413b82f7043a 0x27dc77b41c58a82 0x2d1a0e2c277038a) (w 0x39fc0e282f78976 0x1447941c584ee 0x36641078ab284ef 0x160c7718425076e))))) (q (q (q (q (w 0x83e0df867111a2 0x109434786d10259 0x7344688583041e 0x6fc338872b0c7e) (w 0x83e6658ad0825b 0x1b3c25a83a10495 0x167431f81590d1e 0x11a453084b50742)) (q (w 0x564528886682b3 0xf9a0acc12d038a 0x90443c41c58632 0x4b40ac8a510497) (w 0x9ba096c12d10d6 0x2a0c1a2865b0cbe 0x2984528826e82b3 0xec609681590dda))) (q (q (w 0x197c34289ab04dd 0x56437683b10c82 0xd4481412d825a 0xa1c07f82ae82b3) (w 0x9de13b88e0855f 0xec667781011181 0x5121f3cb5516e1 0xf1228bc537098e)) (q (w 0x10fa1d2c3a516aa 0xe2a21fc019002e 0x1444f45218d2a 0x12d44344529913a) (w 0x12ec25a88de8a8f 0x159e28782fa8acb 0x15ae0b584ed059d 0x10fe27c84fb087d)))) (q (q (q (w 0xda227dc51d1d1d 0x11fc6b584e10192 0x15c623284a68193 0x1a3c3d586ef04dd) (w 0x22bc3d585288aef 0x36dc29445778aee 0x1a322bcc8af0cb6 0x1bbc137867313fe)) (q (w 0x654600838f0d1e 0x1bbc096892b0af2 0x15dc48f85790d1e 0x15de2bc868f0dde) (w 0x13e4332809b0905 0x24f41d6409b8d3a 0x151c25d82c28907 0xb0e43c89f310f2))) (q (q (w 0x7b2125c4690495 0x21e4161887717e2 0x151e55b801083db 0xbea0f6c1ed10f5) (w 0x24d45e084ed1da2 0x15e63ff88711042 0x15fe1cd84b71835 0x21e22c2c39b1835)) (q (w 0x17fc1618877021a 0x12dc0be83ec8b17 0x26ec06443ed8022 0x2fd47b0869d0a3a) (w 0x21a422e84af1b86 0x21e40f08ab50cca 0xb0c43b846910ce 0x21a42578dca8193)))))) (q (q (q (q (q (w 0x11a4161887703c2 0x147459487ae8a3b 0x19946b580c90736 0x21a4257845d10f2) (w 0x11a4161887703c2 0x147634885348193 0x78443484af0b09 0x2ad423482c310ee)) (q (w 0x1eba064c8790192 0x17c20f0c2f508ca 0x1dc3ff87df01d6 0x21ac1e184b700be) (w 0x440f0838719ca 0xf541ef8243019a 0x150411f84290842 0x35141d0867d155e))) (q (q (w 0x7b42c586bd1a4e 0xb0c43b80c910ce 0x49c6af8a90819b 0x1dc3ef81751b8a) (w 0x162c43a86bd00be 0x1de064886703da 0x81c3178c1905d1 0x3ac59e847103d6)) (q (w 0x1dbc62787730022 0x2f04436832d10f2 0xdc401e838717c2 0x12dc3ff80770786) (w 0x10840f0886b19ca 0xf7c20785cd0852 0x12342c0824307aa 0x1af4197887110c6)))) (q (q (q (w 0x21d40648867019a 0xe8434081ed0b16 0x32449a8866807b 0x1dc2b5882080ef) (w 0x324433887110d6 0x150443688450ffe 0x2aea01ec03d0ca6 0x3ac31a86331cfa)) (q (w 0xd04251833280ef 0x21da0f0c6c51bd6 0x2e1a0f5c86f025a 0x16c59d423f8a4a) (w 0xcce74a8eb1094a 0x306a1eacba30021 0x12366f68f610ab6 0x342143c2870021))) (q (q (w 0xcf41a182250efa 0x175c60f860c81a3 0x24dc00688e68947 0x8261048b788b0b) (w 0x165e0b480e30ef9 0x422cccac10241 0xaa400841998332 0xab615680108553)) (q (w 0x42155c2ab0021 0x41400842ed85da 0xa9e1538010820b 0x42084c28f0211) (w 0x3fc00840fb81f6 0x406080801081ff 0x42083c1070021 0x19b4008459b8cce))))) (q (q (q (q (w 0x67e0cf80108b3b 0x42141c2830021 0x69c00841a18342 0x6ae14781aa834f) (w 0xbf20d7c28f035d 0xa8c00842fd851e 0xbe617c80108547 0x422d0caa30021)) (q (w 0x29c400845a3946e 0x16ae58280108b4b 0x422e0c9b70021 0x297c00845c596ae) (w 0x174e5b480108b8f 0x422edcb5f0021 0x323c00845e3978a 0x17ae62780108bcb))) (q (q (w 0x422f6cc5b0021 0x258c00845f1941e 0x17d64c380108be7 0x364a301cc430021) (w 0x33740084605851e 0x185642380108c23 0x4230bcd750021 0x390c008461f9a52)) (q (w 0x18a672b80108c47 0x4231eccdb0021 0x3c1c008463f8dd2 0x195e5b580108c8b) (w 0x42204c4090021 0x1a64008465d9d92 0x19ae55280108ccf 0x42336c28f1e95)))) (q (q (q (w 0xa3c66246719c8a 0x16562ca80108d0b 0x421a5c28f0695 0x13bc008448f891e) (w 0xcd619a801089df 0xe0223cc4790021 0x8440084381851e 0xa0614782808423)) (q (w 0x42047c28f011d 0x36c008426984d2 0xa3e27b801081b7 0x421a6c34d0021) (w 0xd9c0084095812a 0x22e045801086cf 0x4205dc0bb0021 0x56c00842af855e))) (q (q (w 0x137626e801082b7 0x331a008c3b10021 0x2aea1bbc3771466 0x8c1d8c4710c6e) (w 0x4b447244f7804a 0x1bbc480469191da 0x2d610b80b48d33 0x13b405a8a950fd1)) (q (w 0x20b434c868f0aca 0x2d6479819510d2 0x85e348800511ed 0x3aca2b2c5db0ac5) (w 0x39bc65745db8a1a 0x1a7e0bf88aa8d33 0xecc5888a891c99 0x1a8435184a705ea))))))))) (q (q (q (q (q (q (q (q (w 0x19e436d86d512b6 0x151c545821c8767 0xa0c2f8861f140a 0x219c0a880b90b36) (w 0x1c14737879a82a3 0x23822f8c0e7023a 0x187e48888f30a06 0x187c19fc33f1221)) (q (w 0x20bc3ee82e08c3f 0x201c1a9819b1ea2 0x132c3f5828b04ce 0x1794502801d05d6) (w 0x21ac4798b930d02 0x228430f8911006a 0x7618282210612 0x132e31d864b0559))) (q (q (w 0x7122f2c2831135 0x1bac62e41c58dca 0xb8c416461f84e6 0x1582351c89f0c77) (w 0x74448046a58342 0x74647f867515e2 0x38ca353cb931201 0x187c35385e9172e)) (q (w 0x1bac18c867b10d2 0x61230fc8fd113e 0x3820c2c84f00f6 0x15741e28401083a) (w 0x194c25e83830cd2 0x614427807b08be 0x110e2218bf6830b 0x213c10e841d150d)))) (q (q (q (w 0xffc33484bd063a 0x1bc1e2818506a2 0x12f418e884f043a 0xf241c181850cd2) (w 0xe0c427821d00de 0x61425e8669063a 0xefc037836a883b 0xce444f46a78792)) (q (w 0xce44c846ab905a 0xa7435581e3105e 0x5940ee81db0492 0x58c24183051e5e) (w 0x17142348d951dba 0x5c26c84d509c6 0xc74353844107fe 0x6141a8884f0cd2))) (q (q (w 0xf141d1805900b6 0x12f40378dcd083a 0x59424140598706 0x16419cc86b0a72) (w 0xf1426a84d90746 0x138c03780171b9a 0x11041a883ff085e 0x213c334831d0d4e)) (q (w 0xe0c25e8185083a 0x1404042866c80b3 0xdac1f1836f078a 0xc7435383ff00b2) (w 0x12f40c285c506a2 0x1661c18669109e 0x14044df85b504d9 0x1fec76687da80df))))) (q (q (q (q (w 0x1fdc170881a830b 0x1fac170880c84db 0x164136431d905e 0x13e418e818500be) (w 0xffc225844100de 0xf141df805f085e 0x61627180590706 0x3644065867f05c9)) (q (w 0xdd4280845f09ae 0x3465f83ad1b4a 0x9b60c286690916 0xb965908e8d1079) (w 0xe0c6e18e3900dd 0x5ac523431d9642 0xb9418e881b06a3 0x1641c1885901aa))) (q (q (w 0xd4440542e589c6 0x9b417281bb105a 0x9b627180590706 0x9b4172c4ad1221) (w 0xdd60e981aa86a3 0x9b41a8831d1221 0xd46258894484db 0xd44250868d1289)) (q (w 0x9b40c28669063a 0xd461368944863b 0x344c74283750c49 0x1a1465e803b084a) (w 0x38e46c485b51956 0x20640c2838306a2 0xc7413688ff00b2 0xdd6799894486a3)))) (q (q (q (w 0x9b6136838306a2 0x32fc2da86ed0c41 0x344c1d683b5084a 0x61418e826d025a) (w 0x2e4428041858706 0xa046c88d890ca6 0xe0c3348185011e 0x2c04084408f80b2)) (q (w 0x11fc240865308c2 0x1641c18669011e 0xdb42208038811f 0xe0c23080e10c0a) (w 0x5c22083888073 0xdb4037848e830b 0x23c27783d707ba 0x111c033426d8706))) (q (q (w 0x194c2f94185830a 0x61413642818ce2 0x61604782810706 0x138c1ef842f0671) (w 0x129c2a0806709b2 0x13bc14083e30c8e 0xe0c047848f09aa 0x772136c18508be)) (q (w 0x16c13686a50c3a 0xa041f1806700ae 0xe0c047818509de 0x49c0b2815c80af) (w 0x17c03880530ffe 0x35402c8057078a 0x123c26c84d51b22 0xa040c283e308be)))))) (q (q (q (q (q (w 0x14e1c1808f09de 0x14e40b2835d1581 0x187430c87ff10d6 0x29342ae81a10546) (w 0x138c033842f00a6 0x117c1f18d91091e 0x23c2778281030a 0x14e02c83830cd2)) (q (w 0x12bc02bc25510f1 0x184c7a4405b80a6 0x19e37586db1962 0x1ba047c4571035) (w 0x5d43f4406f89f2 0x576047800d1016 0x1a942ae818d0189 0xe0c33485b51e66))) (q (q (w 0x35e430c86a4830b 0x4fc45781fd017a 0x3cbc270883d00ce 0x3d5428689490d42) (w 0x14140c289011036 0x151429c853709c6 0x1104223842f0cd2 0x5741c1805b1b2a)) (q (w 0x16402984af0896 0x118422f80e080b7 0x19c02d82e480cf 0x14c25784470882) (w 0x14c25782e480b7 0xf0c2118eaa817b 0x1bac2ee40e18bce 0x15415e413f84e6)))) (q (q (q (w 0x2840fe415d8786 0x179c293842d15de 0x16e40d385608143 0x240403f86a2830b) (w 0x9b60068878834f 0x37e4310842900dd 0x16d405889e30dc6 0x117c01c406f8706)) (q (w 0x33c17e8ad88073 0x1a8426a84d90c4e 0x3440d40cf9e5e 0x14c25780591016) (w 0x594213808e8503 0x24042868b1d0a6a 0x38bc206408f84e6 0x11a4047829d0636))) (q (q (w 0x16c02984af00b2 0x23e1c18d95017a 0x4fc6f180cf1ea9 0x3654271808f0dd6) (w 0x1fa047c2730706 0x1fe02d808f0b6a 0x6340d381bb053d 0xe0c2da8f33001a)) (q (w 0x16c02984af00b2 0x98436e83c2811f 0x1bdc315862103a6 0x4fc797823a827f) (w 0x19a42ae8f4d0ac2 0x23c1c18d9500b6 0x4fe02984bb00fe 0x20920d3c4d70a01))))) (q (q (q (q (w 0xa5c14d80e31172 0x1564334865904f6 0x16dc23a818d034e 0xa04047807f027e) (w 0x2c45741a780a6 0x69c33d829d1202 0x14c27184af08d2 0x1fc05e808f0502)) (q (w 0x3841db80a08017 0x28632680cf137e 0x2b0429a850d1291 0x138c25780a11202) (w 0x16dc0058e2f149a 0xa0403f808f027e 0x16c02983831b2a 0x95443c800b817a))) (q (q (w 0x2e0058053095e 0x15a03fc5cd0bdd 0x14c23d84af0c2a 0x1bc43c400b8016) (w 0x19ec334841b00b6 0x7040ae40578656 0xe3c74c829a811f 0x73c43940a19202)) (q (w 0x35402d80a10786 0x16d40c68053095e 0x2f42348057053a 0xe0c2ae85b90356) (w 0xee3348a4d0076 0x14c25780c51201 0x15640058383031a 0xc1411d40a18076)))) (q (q (q (w 0x18c4050850d0d96 0x63401d80d50536 0x2f42348057053a 0x284799881a8143) (w 0x14da067c0590706 0x49c1ed8e6f10ca 0x14340e1816b17c6 0x23e454808e81c3)) (q (w 0x14340fb80e11079 0x240449b89491256 0x3ccc00480cf01aa 0x15c01d85410142) (w 0x12ec25785ff0706 0x21a2004c0bd00a6 0x1094755829d14ce 0xcc1e1838f0122))) (q (q (w 0x68c2dc83bb001e 0x193c22780670072 0x29342ae8b910c92 0x11a40048e6d1c7a) (w 0x14c25783830cd2 0x2600580bd00b6 0x1924230808f06d9 0x16c7368e3d0ce2)) (q (w 0xa0c1c181850016 0x34ac1e140398012 0x16c454812700be 0x2b0406a8383030a) (w 0xe42ff808d017a 0x16440d815b0012 0x369a01dc0390012 0x16d4799855d0546))))))) (q (q (q (q (q (q (w 0x2400583830cd2 0x1972004c03b0072 0x3fc156400b80e2 0xee0f189468073) (w 0x21da02bc1a110ed 0xe0c4a285b50d4a 0x16e02984bb0012 0x20ec037816b0075)) (q (w 0x11a44bc8cab0882 0x12ec00488ff121e 0x25142718053095e 0xee02984bb0012) (w 0x1572033c1e90685 0x19a44a285b5018a 0x14c25d80090706 0xee0c6803b00b6))) (q (q (w 0x14c25d800906e9 0x110a004c3830076 0x293c487403b80d6 0x3bb4029c0591032) (w 0x16440c883b00be 0x330423b82ae80b7 0x325c03e81a104ae 0x2449f866910ee)) (q (w 0x1ae02d88ad00a6 0x68446a80ff0ac9 0x1ac064800b00fa 0x2e1c1866900b6) (w 0x216430880ff0439 0x15c717405b8012 0x5400782831662 0x118410840158706)))) (q (q (q (w 0x5431e86231cda 0x172200ac0090706 0xe0c352866b0802 0xe0c1e188770012) (w 0x172200ac0150016 0x21dc352866b080e 0x2c0048383002a 0x1094210856e802b)) (q (w 0x1ae1cd83c480af 0x17441c88b170925 0xc5c569406f8a16 0xb8c4568271011f) (w 0x18c3fa829f05b2 0x21dc07381270046 0x14c00a88191076 0x1ac655409180b2))) (q (q (w 0x2c1c1884d095e 0x38c41d406b928a 0x251c286803e8143 0x24cc4698e5d180e) (w 0x14342e78852817b 0x3146038946818b 0x244029883b017a 0x24a4004893f121e)) (q (w 0x20644a280150d0a 0x2f603588ff00b2 0x22b441d80e31c3d 0x16440c8015017a) (w 0x29403281268193 0x29640c80d50306 0xcac33d8daf1c79 0x33c02b8caa819f))))) (q (q (q (q (w 0x37f41958d47014a 0x14c004869b0cf6 0x251400a86850016 0x44c37f8713017a) (w 0x32408a88d30122 0x16440c806b11fe 0x2c56889468017 0x32408a81130e16)) (q (w 0x24cc46980bd115a 0x2449f809100a6 0x206400a806b11fe 0xfc41d400b80b2) (w 0x234c0fb81c30e1e 0x243c04880531266 0x1a144948009127e 0x16440c8945002a))) (q (q (w 0x2c282806b11fe 0x21a428188788017 0x12ec43b405384da 0x14c43b8a4100a6) (w 0x10dc2bd839680a7 0x16442e786091e3a 0x1ae477e80b880af 0x13c43580570b4e)) (q (w 0x2c8c0d486930c5e 0xb0c43b85911d66 0x14c433886310e2 0x3a2404e828280af) (w 0x18c4182804f1bee 0x1b340d481b10456 0x16447598c6d1646 0x2cfa027c5cf10e2)))) (q (q (q (w 0x1eac43b406b85b6 0x15c430804f0123 0xd443c88690cc6 0x2082027c05310ce) (w 0x15e02988671a2e 0x162c430409d90d6 0x13c43a809d014b 0x2f625b848c809f)) (q (w 0x13c0f6805710c1 0xc24791404f90d6 0x14c01e824080af 0x27443040c990f2) (w 0x13e027886f0192 0x5cc01984850899 0x33941e286870842 0x2d741f3409d870e))) (q (q (w 0x2ca404e87af074a 0xe84557867d0a82 0x20e1d08082813b 0x1ffc43581770af1) (w 0x2182067c05310ce 0x3d8420780cf007a 0x27425b85410692 0xec2041c8790106)) (q (w 0x15742af8371031a 0x8b46e0409d81d6 0xcf2067c5cf0946 0x18dc15840ad815a) (w 0x1ffa09fc0f11b1e 0x18cc1a384c51aaa 0x219c18481fb10c2 0x181a0aec30500a6)))))) (q (q (q (q (q (w 0x193c34e8b910ab6 0x14142da86b90c9a 0x60e43c8663009e 0x37020c2c32f05ad) (w 0x1b24345878f19fe 0x45c19884130e9e 0x169c5bc860918d2 0x122c4388c2b030a)) (q (w 0x21d42e782d90d06 0x18b43c78418822f 0x61664d86c90e9e 0x69e0c282bf0ed5) (w 0x6ae60f82231b81 0x18241018413034e 0x173c245887116f2 0x5740a18ede834f))) (q (q (w 0x304c27583f308e6 0xafc284850f17b6 0x1ae434986c910d6 0x45c0d385a70416) (w 0xb640c188750b9e 0x14142a2886310e2 0x21bc0298867009e 0x45e43c86630106)) (q (w 0xc8c3c78b8308d5 0x1ffa0a1c74f0eb2 0x219c1a384c50d76 0x10ec435415d80a6) (w 0x1d745bc860904b2 0x21840ae874f0286 0x614182850510c6 0x122c02988670b9e)))) (q (q (q (w 0x10dc665415d90e2 0x1b4c0a1860910d6 0x21c40c2815d1856 0x14c433848b10c6) (w 0x143c43541438b9e 0x3c240e541438286 0xdec237415d8826 0x16cc3c2863308da)) (q (w 0x6162e7852b199a 0x16b4102898f10d6 0x574245886310e2 0x69e02988670b9e) (w 0x182443584370309 0x218c438815d034e 0x173c02988670916 0x133c00e86c882bb))) (q (q (w 0x2de41f78bdb030a 0x50c06781ab0826 0x218c43885cf02ba 0x50e02988670916) (w 0x1ffc1598b3d0c05 0x7240f484b707d6 0x1b1418386250d02 0xd0c19e8249060a)) (q (w 0x21c421784130a5e 0x162c430850510c6 0x14c433850910ea 0x6167a1853882bb) (w 0x2184435815d0afa 0x21d42c585b50306 0x13c2a281170286 0x14c433808310de))))) (q (q (q (q (w 0x1fc364411790f2 0x2e4417a407f8682 0x198c326864f0d3a 0xfa405e85788287) (w 0x1ae416c834303d2 0x198c18386810286 0x143c2be88790b6a 0x13c282886b0a12)) (q (w 0x21bc2c880cd10c2 0x21c4431805310ce 0x2f604181171a8a 0x2f419e80dd00fd) (w 0x21e42da8663085e 0x334430886b0afa 0x61404181171a8a 0x334430886b0afa))) (q (q (w 0x2440298867022e 0xf2405f855a80ff 0x19042b18033078a 0x20e1c384630ca6) (w 0x119404189bb06d9 0x14144b0804f0a0a 0x20e03f887b009e 0x20842bc84ed07a1)) (q (w 0x5dc048c05310ce 0x1ffc03f81ed10c2 0x13c04184b710d6 0x13e02988670496) (w 0x2b2a02ec09f00b9 0x5dc08d88210122 0xbea03fc05310ce 0xcca041c47307d6)))) (q (q (q (w 0x2b2c28284a50742 0x13fc0b88241096e 0x219c03f87ff1042 0x218203fc04f00a6) (w 0x106204fc07f068e 0x1cec2e78ae70f1a 0xdc46ea819710de 0x81c016862f0c66)) (q (w 0x11bc239818f031a 0x151404f80eb05e6 0x162c43a804f09c6 0x334029886703da) (w 0x198c03f886110d2 0x18bc63b821a809f 0x162c43a8efd0b9e 0x334029886703da))) (q (q (w 0xfb425b807f10c2 0x1fc430803d10de 0x21a402786810ffe 0x32427e403d90f2) (w 0xb0c2c58877007a 0x14c433807f10c2 0x14c01a8866807b 0xf601e886a809f)) (q (w 0x14c593821319c5 0x21e203fc4b7007a 0x16340f5409f870a 0x21d401e886d1a4e) (w 0x2fe0798376817b 0x116443d85cf005d 0x13c434886310e2 0x21b4096886f0a7a)))))))) (q (q (q (q (q (q (w 0x21e405e8875007a 0x21ac0b8805310ce 0x27c41082c310c2 0x1fa017c04f10d2) (w 0x1afc33e83a104ca 0x21dc0278869007a 0x21142f2407f805e 0x11b43ff844f096e)) (q (w 0x13b402788691782 0x27e410805310ce 0xecc43d8ccb03c1 0xe8443789730b9a) (w 0x12dc03f84a5071e 0x14e42828091085e 0x21b443188711a2e 0x13b40278869007a))) (q (q (w 0x20840b8805310ce 0x21b404f837310d6 0x21ac0298867007a 0x219c43588210602) (w 0x2cea03fc0a500a6 0x3a544dd82830022 0x345c2828091096e 0xf435e86f70b36)) (q (w 0xcbc03f804f10d2 0x21ac017830102e2 0x2084052805310ce 0x21ec37188788023) (w 0x292a008c07f0022 0x3c041b8838f1efe 0x14c433886f0792 0x10bc43a803d10da)))) (q (q (q (w 0x12dc0408011017a 0x1292017c04f10d2 0x12dc282802f0742 0x10c43ef85791a2e) (w 0x13b40b885390876 0x21a4410805310ce 0x21ac0088875009e 0x11cc078834c805f)) (q (w 0x14c433886b09da 0xbc430804f10d2 0x21aa03fc8210022 0x219c03f87ff1782) (w 0x1da203fc82100a6 0x21144f0886f03f6 0x18bc22784531d3e 0xb7c173854b0a9e))) (q (q (w 0x3c40c78a9914f6 0x21a443584ed069a 0x21c443180bd009e 0x21d4017886103da) (w 0x219c1b988210022 0xf4436805300fe 0x24d42b5886a8023 0x21b441080110ffe)) (q (w 0x21c40298867007a 0x2022017c25d0023 0xea201ece9b1cc2 0x154c01285a90e1e) (w 0x19e411f40258aaa 0x206c0068262809f 0x67400840538916 0x206333801080ff))))) (q (q (q (q (w 0x20f2048c1bf0021 0x14481409f82c2 0x10ec2b640a591e2 0x1f9c00287e8817b) (w 0x32645483d4800b 0x33600885a30332 0x32606682f90191 0x237c066c4ed031d)) (q (w 0x74440580e314a6 0x202a06ec6750d06 0x2d634181d1016a 0x3ce08c800300c9) (w 0x32447980dd1059 0x32405a889f0c76 0x32675a8010816b 0x5bc3148ec111bd))) (q (q (w 0x23f404587e90876 0x23cc4168901012a 0x2560cf80108117 0x4206ec1df0021) (w 0x1b400841178332 0x17d42038c2480db 0x420a1c59b0172 0x29a4008415d8342)) (q (w 0x754008408b8116 0x5be2cf801082c3 0x420c1c00b1239 0x164401341858812) (w 0x22e01a808a8333 0x414045815101b5 0x11a42bb408b82de 0x1a0c01a81d10972)))) (q (q (q (w 0x260c1a24151865e 0xd40e8832f02a2 0x2c4c47741518d06 0x420a8c25f02a2) (w 0x9bc25f816f8f02 0x1bbc187415182a2 0x420a8c01102a2 0x28fc008419d83b6)) (q (w 0x68615f8c9a833f 0x156a0d3c52309f5 0xe8c22e8dc30136 0x6fe00e87688137) (w 0x22f20e0c3ef0a41 0x10c19e8597044a 0xb8c09381210686 0x2c6c40641c981c6))) (q (q (w 0x5b441741cf8732 0x4ac0398aff0fd6 0x1faa039c1650202 0x5b6417816d138a) (w 0x4206dc27701b5 0x111406d81d193d6 0xa0c0b6810501f6 0xd441640db80e6)) (q (w 0x11144e181c7020b 0x5c4039816501f6 0x5c401b801080e7 0xde06d807302f2) (w 0x42039c28303a1 0x280c00840db837a 0x5e608b85a082db 0x181a01bc037039d)))))) (q (q (q (w 0x12dc23e41bd86d6 0x198c4cf41c7810a 0x7561fb853883a3 0xda4084c1091775) (w 0x165400841db8236 0x1f4c332821d03b6 0x23120edc7cd001a 0xf7411b81db032a)) (q (w 0x420edc3d707c6 0x343e981c7838e 0x76c70d815111aa 0x1f341eb83e307ba) (w 0x76e259825082a3 0x1f4c0068de11189 0xf8c1ee821d03b6 0x23120edc7cd07ae))) (q (q (w 0xf7410e800d1a2a 0x77e3e683d707c6 0xdac24784e30a39 0xdb40ed87d702ee) (w 0xda40a887c7100e 0x1f4c25781df0fa6 0x77c3e9810903be 0x1f341b4866503b6)) (w 0x5d463287e48213 0x7443dc87ad059e 0x1ef4075836f06d2 0x5463e68109043a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1139528367697166352),(4,16175112405),(5,136354811519096),(6,139102516093015),(8,168),(9,119860593524869),(10,1117018615964434484),(11,119860593524871),(12,119860593524883),(13,1148557009375387855),(14,572023679572500527),(15,2150170652589545835751205056823317),(16,14429765779),(18,18777455061154226196068000936025464838),(19,66527433515093),(21,262470492258846274375257702421),(23,12953460911),(24,139104395731097),(26,712789),(27,4362502177),(28,9002970472558433034292),(29,972891332120027271),(30,116558433525781),(31,1010193228122421062063626649629),(39,1153061708514386092),(41,83571004596248),(43,572019281391788079),(44,15369674905),(45,1031442526463115316),(46,932353985658028167),(51,152464114477142015958780054190553467142176),(52,876630),(53,35738087759892),(54,10268778631),(55,4169432591650964299855),(57,14429511732),(58,572019281995980887),(59,454917993894682649),(61,116008745582729),(63,15369347237),(64,15369470004),(65,262471096758663081733174534164),(69,12953264180),(70,106110993170484),(71,106115489988753),(72,1892519),(74,11074052148),(75,9335083945472898539728),(76,3911029531088892821543),(77,9335052419175995318471),(78,73753182891143735751909401),(79,138552692973661),(80,1116958681842524181),(81,67798659899040244571357978239244173341),(82,1144053407936053374),(85,8855473088856117289024),(86,35738289020960),(88,1148557009375371469),(89,106115557081140),(90,139104932773974),(91,7674714826158011170956),(92,139101174472756),(93,1135024766794539060),(94,508960090381066257),(95,55531041890309),(96,77380661434359821083853020),(98,4685981958111478079510),(100,15973802213),(101,896314743211597958),(102,3579051189256885346324),(103,4685981958661636489263),(104,17614096554156082120668584334258864148),(105,1157564208629350464),(107,9076545717540927807513),(109,1368199),(110,11812503688),(111,50583239565331),(112,21103766325433756459092414555660386310),(118,31435797993665150559920133),(119,1080990362527146012),(121,84030084731409859696730118),(122,3689713644246086500356),(123,8855473066865884733464),(124,8486529200182671515712),(125,84122639949876),(127,117107988783156),(128,84122639835188),(130,14361993244),(131,117107988668468),(132,117107787350148),(134,139101173915760),(135,1080995317645107374),(136,9445881515600565166270),(139,11611185204),(150,2040039),(154,2213847997219260760069),(157,972895728153124974),(158,14499438108649850052614),(159,633901773564567340619930181661),(160,725132872629526557),(161,1148557006959288372),(162,262471399174598936929398964252),(163,14295441541),(164,8855464081656862548032),(165,38387379737914290452594750),(168,3914970563090280432679383906820121),(172,139652339056725),(173,1135024214086041652),(174,15369281588),(175,4685981960860726591535),(176,96768164659336),(182,1556615),(183,14497095833),(185,132505782591621),(188,134153036472372),(191,16107708528),(192,468430991934496847),(193,136353737015396),(194,135252883775540),(195,548888),(196,140204713033921),(197,382841706414252057),(199,414377898989232148),(202,16711688304),(203,1315106069726666756),(204,544997684231725141),(206,11141415048),(207,132504104517768),(208,69826370838587),(210,1139536058171293783),(211,122609976574048),(212,4685981958661636603974),(213,4685968447862754123823),(214,12819341489),(215,1026915284114505781),(217,9335016377178527531072),(218,161635054764071),(221,963853888912793621),(222,8191322758105445482628),(223,4686022500404802879535),(224,21103989439369757278445521596268003394),(225,51682885181459),(226,1148557009576534189),(227,968358042323173508),(228,262463238002839697616621740036),(229,508963938873499696),(230,16443228326),(231,10201079841),(232,1139543212245663940),(234,490945691066671136),(236,10847153946333620658246),(247,4649056922773817245740),(249,66526292639811),(250,17114316851),(251,463922444504342535),(252,4685981958111746596951),(253,468430992672546863),(254,12483674284),(256,15503999111),(260,38387859393793699971702821),(262,1153061708849963198),(263,21103786607843360405955800022187941920),(267,9335088446873300566118),(270,131951194325124),(271,508960089374457885),(278,508963937866604583),(282,247607957346947703477348016134),(283,80273342496881),(285,1859774),(286,16913473753),(289,127008761372807),(290,1108007568553853107),(291,1148555906574876724),(301,9335034403677772824780),(308,14429765684),(311,16913187028),(314,1139547059529613432),(316,1157565308410200279),(321,1466420),(322,139102583947292),(323,12013690932),(327,16911859736),(329,572019281593229374),(334,139649050722388),(336,15089733919008555704326),(338,105015374389413),(339,103365100077108),(340,1098981675118133300),(341,1098981675118002228),(342,1098976176620339252),(345,1556646),(349,131955825049753),(352,9335137974922853712048),(354,77380661434359820077097153),(358,1085486271211012232),(359,262473817284528615862038634516),(360,140202431152343),(361,29139474259987),(362,1085486271747956872),(368,238706724847099912),(370,14362288224),(373,14429986994),(374,106115557187636),(375,140204712779969),(376,1139516821147631763),(379,16711983317),(380,139100905906228),(383,1148556456263917743),(384,436895897461628957),(385,16712114369),(390,36573806527539157284364295),(392,1148557009375207593),(393,140200686117036),(397,12953575596),(401,4021840609816753848364),(402,77078356138427317708398624),(406,4169459613798752854093),(410,117110606028852),(413,12751806599),(415,8120959063),(418,17181909207),(419,14429986868),(421,1139537709519003701),(428,1153054009718202557),(429,17614238570642527759756376763237924892),(431,80273342496835),(433,1135033565236371561),(435,7895895596213285339188),(436,108311694327940),(437,109411205955716),(438,116008275722372),(439,124804368744580),(444,1459212463857246212),(446,1135039062928728169),(448,1134990674685763605),(450,139104932995287),(453,262472306053458114634320543810),(454,42540468498610616544949466179386720444),(457,1148557009375502524),(458,1468229559387799623),(459,1468220762757849094),(462,1139536064413335652),(467,50583239294995),(469,1107991623152009382),(478,15089724916209562255388),(480,127008962699430),(489,15053020595190753755202),(491,112709740839044),(492,1139537163924217958),(493,572010484829118496),(494,113809252466820),(496,2292184663457042560691373179519020),(497,120406322233476),(498,891792999561855078),(510,2292184664061653044444680373518352),(514,2150173131189781296628164591108116),(522,468430992672694351),(527,1004356048922083357),(533,131957436235919),(537,3837386693622905561120),(540,468430990793498671),(543,1139542661952872654),(548,4665518774787688751439276456067204),(557,14351972260597132320786),(563,262470492258846274375257702404),(572,1148557008368713780),(579,9076469156347732467744),(580,9445881522748330311893),(586,139654687866964),(587,29140346839060),(588,77077212210542447646490694),(589,77078024051996352979517612),(591,17114521813),(594,122060287959238),(597,140202229817479),(598,139102583201888),(609,3837386676580475330592),(610,122060220645529),(613,135800693096500),(621,127008962560166),(622,631425893596726662731962417204),(623,131953408917636),(635,3136185197056112009221),(641,16980304085),(643,84023517415798392693522438),(648,1139536064412590180),(649,1153054009516753069),(651,17614238568163927229129579126329704476),(652,436884902009765913),(660,1139528367697559616),(664,8486529178192438960152),(671,213861857525859),(673,15436906723),(675,1098981675117879348),(678,1035953266741813344),(685,119861197504711),(688,129757741613220),(691,21103644608692609563576253578389692436),(693,32040260898986457504620564),(696,1108007568621101203),(701,6632662411320140293001569326694466),(703,14430101657),(706,66527634841684),(708,1153061707843117231),(716,864744456446984212),(717,16980549684),(718,16443416628),(720,134153036398644),(722,135256305991732),(725,136905708208180),(727,76775866424604137023193254),(728,1639371844329504812),(736,2089012),(739,139100905914420),(741,77380550699847784177729740),(745,16510214196),(749,38387564205356127261220902),(750,1153054011127603376),(751,279807395833728110513388732462),(753,77380587620358628872519732),(757,139101174136884),(758,139101174267956),(760,1182071540700742911100902374766373612128714758),(762,1148557007965921332),(763,1144046262788341934),(764,1080995317645164718),(765,1144046262788145326),(766,1144045712428351662),(779,125905088446516),(781,122060220809369),(783,1148535560240545856),(797,963817603619856437),(799,140204444229684),(802,135802303840308),(811,139105066647604),(816,9445881522749135487096),(839,17181909208),(840,116556286443604),(844,172881056634407381060016889311419118747680),(847,16107044928),(849,963875879145414709),(852,436899197472735261),(859,1153060608667254972),(861,382838957635182617),(878,1144045712428294318),(898,1787965337157812228),(901,1823994134176776196),(902,3318039),(907,3252489),(908,3318025),(909,3350793),(911,3219725),(912,3318029),(914,3186959),(920,3252503),(922,1153060608666992819),(923,3350807),(926,3252517),(928,3350821),(929,3186983),(931,3252519),(935,1769972931565568044),(937,1783483730447679532),(938,441403896880578610),(939,1819512527466643500),(940,1842030525603495980),(944,3285297),(947,14352044320389790793794),(948,572024230469156911),(949,3910998008641085620268),(950,14499618272979467206722),(951,14794766178158820032578),(952,4538191810746502094868),(958,292763115857379348),(966,3187015),(968,3252551),(969,3318087),(971,14942340130748496445506),(972,14647120165776485146642),(973,14610298737421724516418),(974,14757800630218742456338),(982,80273342496875),(988,1026900988382969956),(990,954843394345042004),(995,864771401797632064),(998,138548264091780),(999,1143994578694602878),(1002,1035908187637710950),(1003,684627416702812184),(1022,125359158239381),(1027,80273342496864),(1039,200118431785009),(1057,1148557009375518910),(1062,125908847091925),(1066,127008022667411),(1067,9371981942711529709673),(1068,125908511531156),(1069,752167665607172197),(1070,544996034964398118),(1108,1564844),(1122,1117012568181407864),(1125,292763116058705949),(1130,1116972980930379896),(1194,382835107532316694),(1205,247613700556247612757293187076),(1208,118760209064072),(1209,495453140528439366),(1211,119307280253012),(1220,1080990369707925609),(1221,140204713124056),(1224,972861641279144000),(1227,141295700869184),(1228,2089126),(1230,2089138),(1233,1017919075747807296),(1236,1153061709319602272),(1237,127008090284242),(1239,1139527817807634585),(1245,122060287959175),(1254,96113661366432238636785710),(1256,16712114228),(1260,139104663568468),(1264,262470492037476332793191841836),(1265,9408979020804116955332),(1272,118210855846020),(1274,16510238783),(1275,17114833145),(1277,1153061705292841113),(1280,17114316978),(1283,16510337171),(1284,9150269673680505856085),(1286,572019281996005438),(1288,1148554259388268664),(1289,118761014739080),(1290,122610379292876),(1292,119307280253014),(1293,118761685926023),(1295,626473226744648405331644784657),(1301,69825498669118),(1302,1728678),(1304,17114218662),(1314,7083986620203070390325),(1316,16510337075),(1321,16712122581),(1323,21103644618587364169430307100682256390),(1326,633901773896676373164203933900),(1334,633902378470275652120437309614),(1341,436895898602479645),(1353,114905475416096),(1354,508960090381033489),(1355,88255422209552704338296836),(1356,414377898519330836),(1360,8412688191692588884104),(1365,9445881522749001547966),(1373,382835108740366361),(1375,9445881522749001294017),(1378,436895898602283028),(1379,138544974929945),(1381,436900846605959197),(1387,9076599816266760175710),(1398,9224480056518695886995),(1403,77380587377115861690359832),(1405,9408979022453518598337),(1413,1067415241476603952),(1414,81917643235378),(1416,1153054011731583152),(1425,572024230469492830),(1426,17114218668),(1427,1108004270018969747),(1430,495453140528439334),(1433,1144046262788087982),(1434,314470321470415540720478142508),(1438,382843355748802585),(1441,609136323133165828765366542398),(1443,16711983320),(1445,292758716737069073),(1446,140200686010534),(1448,9445872513900143747260),(1449,8855473099851636269140),(1456,15503605895),(1459,1153061709319389359),(1462,127006345150639),(1465,1359935),(1466,572019282063188062),(1470,135251876954175),(1473,15053034108739421585474),(1477,1148557009375518913),(1481,139101174472878),(1482,132506520756388),(1484,1581222),(1485,1157564208629153856),(1486,32040223973969267557703684),(1492,968391028141875336),(1504,436895897662758937),(1511,123314603042287727034376258),(1512,69826371133531),(1513,8275537589216073184804686313168962),(1516,3173137230899041058820),(1517,32946918338680239438708780),(1521,572010485097168925),(1522,572010485097603104),(1523,1153061709319692478),(1524,9445881522747390746814),(1528,140204712845505),(1532,633902378470284644474674446456),(1533,1117015317564457080),(1534,1139547059596730488),(1537,981897982156210240),(1539,140204712902849),(1545,508960089911697440),(1550,9408965508355497582782),(1556,1148557009375445207),(1557,69826370871355),(1560,277330608654923736974124138512),(1561,127008492937429),(1563,3099395315889445421062),(1568,9408979020803647135934),(1573,3837386691975785865248),(1576,1153039714992767040),(1578,31435797993673398306627605),(1579,138553432137854),(1580,486445941273698372),(1582,1153061705292939440),(1583,468429892825489444),(1585,96114288681857373589422126),(1588,4685981960860726730799),(1590,69825297129531),(1592,141295700803648),(1593,626471413061253009550160543838),(1594,52780115107861),(1596,1148550411634622679),(1600,4501496501875354517541),(1603,227806962269875428960164167684),(1606,15503909077),(1610,16845365342),(1621,9335169515514951745656),(1622,436884902144081945),(1627,67103352950386161726840870),(1629,1040450275608494216),(1630,1117025213370474616),(1635,454892702778163205),(1637,122408425186410819356295234),(1638,119688342092277903713206338),(1641,1040453574143295654),(1644,3984965149814424215629),(1647,972891882479747205),(1648,1108004270019068111),(1649,8412688191692588777604),(1664,140204511576175),(1669,1148538315999994054),(1673,8486475169086804394118),(1680,9445872513900143747292),(1686,140204712665248),(1689,140204444623064),(1699,631424986976148929156377723040),(1703,139104933036273),(1708,75566940623003356736667826),(1709,136905708437719),(1710,869299194305134737),(1713,52232909922324),(1714,2292182186367927534890498210152492),(1719,238708374383042582),(1720,436878302859436054),(1721,3578961113414436593686),(1724,9445881516150320775343),(1725,5704802357),(1734,292763116192899092),(1735,382841706011574301),(1754,9076090847380084334612),(1756,16712106199),(1761,139102651064525),(1762,508960090515251217),(1771,14227628085),(1772,130857387614374),(1775,127006345150630),(1777,1153061708514320560),(1781,436884902144081949),(1782,135254628827351),(1784,633901773896676373164203933905),(1785,122105677222655503794348064),(1786,118760477499525),(1787,118210252128422),(1788,1148557009375502556),(1790,140204511707358),(1793,752158319288533062),(1795,16711852185),(1797,98410317651988),(1802,10847153946333888954374),(1812,454892702778236933),(1815,135805055565988),(1820,1139531116745236676),(1821,2040021),(1823,4169432590551519699012),(1827,76473819473161766634635384),(1833,9408979023553701093565),(1838,15089828501747556081668),(1839,53332421533776),(1840,83568588398613),(1841,2292184663457042605729569818902594),(1847,53332622811168),(1855,16980582641),(1856,74959009166787955059736629),(1857,5071216486275903656476699322957944),(1858,1085498366040055973),(1860,3910970977696532979718),(1863,119860593524832),(1866,122060287959250),(1867,1116976278525190177),(1869,116551789518869),(1870,1728702),(1877,1148555359906676908),(1893,4169459613798484017169),(1898,4169459613796068098093),(1903,32038895677780574146494492),(1906,14161526950),(1922,436884902143983641),(1927,1139532216055480416),(1929,3136252770842604445716),(1930,17114341554),(1940,69825297096763),(1943,17114325164),(1944,140199679328422),(1949,1035911484024823841),(1952,88255274473445787856699396),(1954,1319609671501783044),(1966,140203236147366),(1970,1076417492459233350),(1974,83569326858261),(1981,14905446628856040955950),(1984,468430992873914404),(1985,572019281996046430),(1993,88520953921552),(1996,144128933447737351),(2005,32038895686789422668619804),(2014,16040575151),(2019,3874271165776117669908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3c0a881770f8d 0x1ee43d6818f05b2 0x3ac1b7836903a2 0x1f34084821d0f7a) (w 0x4240e3825a82a3 0x1f341ee83d707c6 0x76e16c8e0a838f 0x3463cb8f7b01a1)) (q (w 0x2f94625843309d6 0x163c403817702a2 0x1dc075835f0f5a 0xdbc1b481d10f72) (w 0x23543de81c70fae 0x42412d821d070a 0x1f341ee83d707c6 0x8dc08687c707ca))) (q (q (w 0x8741c288d506d6 0xf5c1f1810904b6 0x201a0efc7cd07ba 0x5460e387d702a2) (w 0x5dc625843301a1 0x139400883110f8e 0x14f42c7815109d6 0x1f3c63c87d5100e)) (q (w 0x71c3eb80eb03be 0x7441c287b911aa 0xd7c1b787ad043a 0x1f341f1825b06d2) (w 0x4243de83dd07ae 0x54601a81f281a3 0xbc20e3c0350b09 0xf6410b41d1851a)))) (q (q (q (w 0x786325824483bf 0x119a00fc365003d 0xd8401541e386c2 0x7a62cd84dc8057) (w 0x2dd20d5c2290355 0x3a427b41eb8b22 0x7b629e830c81d3 0x420f9c2670021)) (q (w 0x66c008420584d6 0x82e13880108337 0x42108c2730021 0x74c008421384c2) (w 0x216042801083a7 0x4203cc0790021 0x6dc008407180e2 0x6e60dc8010836f))) (q (q (w 0x420d1c1a30021 0x75c008407d80fa 0x460ee801083af 0x96a072c0e50ad5) (w 0x4241ee83e3037a 0x6f63e6836d07ae 0x19640de85051929 0xf741f1825b0d02)) (q (w 0x166c14183d70212 0xdb41b784790f9e 0x161a068c7cd01a2 0x4a406e41098122) (w 0x6f62608ce28253 0x1602084c67f0211 0xdbc10e85e106d6 0x24415941dd8f9e))))) (q (q (q (q (w 0x1f3c33b81dc842f 0x86e048816083bb 0xa2410ec8a91bed 0x44109820503fa) (w 0x8de32a8b608453 0xce019802101a1 0xae211fc63712d5 0x66c18d42418cfe)) (q (w 0x722122c19d1bbe 0x4d607182e3026a 0x4d20e4c0db01a1 0x235c49b816982d2) (w 0x22bc1c2889e8497 0x1292128c69f032a 0x84c0fe42559432 0x2141e34213840a))) (q (q (w 0x9760488b4c84b7 0x122c1a5800d03bd 0xc1432a8b4283bf 0x19fc04882b30572) (w 0x98607e80d084bf 0x11e023804d0245 0x1892026c0850261 0x9ec6c742138426)) (q (w 0x19e419e8305056e 0x14140d88cb684c7 0x4ee2e78b750276 0x6bc0fe82890489) (w 0x440ce81f3005e 0xdfc16641af8122 0xae41528010848b 0x6dc0fe42658566)))) (q (q (q (w 0x2c9479782890566 0x9ae10280dc84cf 0x122c0078df51a25 0x3e2608085025a) (w 0x36c70384490379 0x1304042812d168e 0x9b6042819d037b 0x992138c03511c1)) (q (w 0x3c1368675037a 0x185a007c48b010a 0xcfc48741bd82ba 0xa2c78a400f801e) (w 0x9ce04884da84db 0x1c40cec2650339 0x6b40eb427781b6 0x14340fb41ad856a))) (q (q (w 0xa0624e83c283ef 0x12b2146c51b1d1d 0x19e472942a397e2 0xabe1088c5c854b) (w 0x2c4787828d0181 0x30633c801b0cca 0x111c35b835917cd 0x63c27189a90b76)) (q (w 0x238441782e301e2 0x228448884ad0182 0x74c14082448183 0x100c1ff85dd172a) (w 0x300a078c009142a 0xdfc1d783b91a16 0x3c45f489e306b2 0xe4c6fc801b054a)))))) (q (q (q (q (q (w 0x3c60b98cde8037 0x5ce03880db033d 0x1540fe811701b9 0x292414c40558372) (w 0x241b141b981c6 0x15602a81d683a7 0x6400b801301a1 0x5e19d81608027)) (q (w 0x6616c84e3031d 0x198c2e1807f0abd 0x1b403c80d082c3 0x85410c80dc80db) (w 0x9940cd81c880f3 0x7d618281f48393 0x351a10ac9f50679 0x86633d85250656))) (q (q (w 0x5e62cd82f902f1 0x442007c00f11e5 0x1d52088c5250656 0x1b8c06042458992) (w 0x92c41e40c19222 0x2442132c81b0497 0x141430d42818546 0x209453d8acb089e)) (q (w 0x3e4a146c1651142 0x20f434d8279143e 0xc0425b80850266 0x9e618088390222) (w 0x9e441782e304c5 0x2140998165051a 0xa2c4ce4263896e 0x98c10281290392)))) (q (q (q (w 0x19e4099804d04ce 0x342131c4b7010a 0xdfc1c3855b164e 0x12dc33c807f0ac2) (w 0x3a143688a0084f3 0x37422385130196 0x262455082050ab6 0x99c168807904f2)) (q (w 0x19e41318277009a 0x4a065c4b7010a 0x98e25b857f05a2 0x130c30684111739) (w 0x9e60f783310866 0x442146c2571d95 0x9e46f942a38dfa 0xa6423884e50e32))) (q (q (w 0x9fc22a83a700ca 0x10c2e68bd9051a 0x62c6fe8c1301d2 0x73c41981270efa) (w 0x39843fd85991072 0xc0429282a30d36 0x122c03486bd0d06 0x1154522418b9af6)) (q (w 0x49c074804317b2 0x1a6c10c816512aa 0x200c07581110dfa 0x35ec24586830316) (w 0x4d4417418b8196 0x1bf434d821902ca 0x62c450880d0222 0x35ec24580690d06))))) (q (q (q (q (w 0x3d147a041118196 0x149461482648317 0x1af46388c50839f 0x32c08881cf0bfe) (w 0x13ac016818a8223 0x53a0c5c46f08e2 0x4dc07782e309da 0xcac6fe842b02c6)) (q (w 0x3ac1be869b0a4a 0x4fa077c0f702ee 0x14c440d87fb0dc6 0x2aec22a818a81ef) (w 0x10c074823f17b2 0x235c2c781270242 0x14941958c411256 0x3bc07b817701d6))) (q (q (w 0x31c400d40ef8916 0x3e40558591115e 0x6e35e80ef114a 0x14941958c411221) (w 0x6c4838591121a 0x37aa00dc0cb0222 0x3541718d8d03ea 0x2ae25b804d1056)) (q (w 0x22cc065c1351055 0x3be40488e702ee 0x32a055c0ab1139 0x239c055880902ee) (w 0x6c470889d1166 0xb9418081048037 0x9ba065c01b0157 0x6c06580f78a52)))) (q (q (q (w 0x37403f82668037 0x5c417183430492 0x32e47180851056 0x3e619281711055) (w 0x7bc095827d1619 0x94c12b87e702f6 0xb8c6f583430866 0x239c35e882b02e2)) (q (w 0x216a082c08511c2 0x92455580110b9a 0xb8c6f588cb060a 0x1b8c33d882b02e2) (w 0x32c08288eb11de 0x227404288e111ca 0x227447080ef0036 0x3e447040118036))) (q (q (w 0x238c475889d11de 0x239400885910b1e 0xe5c70a40118036 0x170200dc53d03da) (w 0x45c13540118022 0x3be1b98e3e8197 0x1aa207cc38f1ec9 0x27c29a410582e2)) (q (w 0x241c0cc88f28223 0x7240f981288257 0x12dc15d804d04ce 0x13633d808504da) (w 0x8ec03c86430139 0x49c02f8267056e 0x206c4888ac70cf6 0x13418c8e6117e2))))))) (q (q (q (q (q (q (w 0x444488404d8022 0x59428285f90312 0xaec2628ce1036e 0x19ec25b8e9d0566) (w 0x107a088c0110632 0x206c3728c0715ee 0x76c5b341298ff6 0x1a6c1778a6d071a)) (q (w 0x4d618c867b0dca 0x4d448f80e51079 0x4441408e610252 0x122c0348011009a) (w 0x34b42828140809b 0x4ac1378c07050a 0x136008817f009a 0x202088c011068e))) (q (q (w 0x134094c67b030a 0x62405d412b8022 0xad40d8885d0b9a 0x23d433d83190506) (w 0x4ac4c4802711ee 0x136008804d0222 0x44674d813511dd 0x27ec1ab802f1725)) (q (w 0x23bc372831f02fa 0x2022095c011009a 0x134008812b0222 0x4ae0b5821e8223) (w 0x21742e6818911dd 0x238c1418b4d0362 0x13447281110252 0xd430f404d8022)))) (q (q (q (w 0x83428980128223 0x1bac6f1831f009e 0x4402682110cf2 0x17fc008832f0222) (w 0x394c477404f809a 0x1bac027867b055e 0x4a008c011009a 0x17a46bc8b110a3e)) (q (w 0x1bac6f180b305fe 0x3f1c0c5404d8172 0x42432a8a30809f 0x44600883a10122) (w 0x2ae08880f70156 0x3b9432a81c50935 0x24412e8589039a 0x77207bc6e50632))) (q (q (w 0x3d72088c07100fa 0x2444cc41298122 0x3ef475541378022 0x78209fc1f10652) (w 0x4fc5008c1d021e 0x2ea44f8410f8ca2 0x117404281470952 0x43c15b413f895e)) (q (w 0x68c06e410f8cf2 0x145c29c414180fa 0x58e24f8136829f 0x342081c10301a1) (w 0x21416a417f940e 0x5b618b816c8317 0x1b320ccc1b71725 0x3b7a0d1c6c70ee2))))) (q (q (q (q (w 0x3eac14d41b18342 0x315c08741c58532 0x356a0e4c9490656 0x23b20e6c6810cb6) (w 0x16340c141cf97fa 0x13b40e741839252 0x25140e7c1cd1076 0x72609681c883b7)) (q (w 0x22a40fe8289056d 0x16fc36e821283bb 0xc9c19088a9088e 0x33846f682b70026) (w 0x1a3432086430952 0x78625a8673025a 0x76c3398a53013d 0x6dc0ee41cf839e))) (q (q (w 0x58611d82b302c2 0x243c0e781cd1221 0x122c12841cf839e 0x93c30641db8bfe) (w 0x66c03e80dc83db 0xa240db81fd03e6 0xc5c17582b302fe 0xd5206ec68102da)) (q (w 0x23b20bfc2b30332 0x3a46434199831e 0x6645fe89448337 0x38c45682e3039e) (w 0x66606e88191076 0x1b20f7cded0025 0x1fc2b041f181fa 0xdfc0ee807980f2)))) (q (q (q (w 0x16340ce891d036e 0x15fc6f688c50276 0x6640428681096e 0x1494195810e80ff) (w 0x24a449f807f128e 0x284c5fd825480ff 0x66425b848b010a 0x189203fc07f0742)) (q (w 0x7742fe85bf040a 0x15fc0428229036e 0x32f4462810f8d02 0x1fc2bf86811bda) (w 0x23520fac199096e 0x98c2b8844719be 0x19e425b85250956 0x7d40cc807f010a))) (q (q (w 0x32f403d8cba83eb 0x19f425b8ded1356 0x66403f81f510aa 0x19cc181868c80f7) (w 0x1be41a2407f896a 0x1fe03d807f039a 0x12d44c586bd0391 0x20fa03fc07b00fe)) (q (w 0x76c03f41998276 0x17c07841c980f6 0x129409380d10ab6 0x14146f689bb0ae2) (w 0x19cc47783810a6a 0x38ec1c28177096a 0x73c0e483851222 0x206a078c07b00fe)))))) (q (q (q (q (q (w 0x1ec03f80f1070a 0x12e469981e081e3 0x1ee03d807f01e2 0xbc5b6814109bd) (w 0x150410085af062a 0x2dd203fc67f0122 0x23fc48780f18a1a 0x24a413a818300f6)) (q (w 0x1ec47f89450696 0x25120a0c947127e 0x1ec47f89290696 0x44608881ae8393) (w 0x182421d80b70fe9 0x10ac11c85a70816 0x29746f8890f0b9a 0x29b4244800b0306))) (q (q (w 0x9d44ec869b0312 0x23fc4a28035132e 0x22b418c86bd127e 0x15a427180b78cf6) (w 0x6260a0807b0392 0x251405b82ef1955 0x5040e48569115a 0x62474040b780f6)) (q (w 0x23fc05b88ed08a2 0x28409040b780f6 0x124424c40a182ee 0x626195853d0a0a) (w 0xb8c72e8193053d 0x514071814507a6 0x734273883a839b 0x2474234893311a6)))) (q (q (q (w 0x15a40c1806f0016 0x14d403d88ff127e 0x340430441cd82ee 0xfa42d484371422) (w 0x1a6c0508189039a 0x60c03d88ff128a 0x15a4005891d127e 0x2c01a88ec8017)) (q (w 0x206403d88ff0392 0x2e48780b70282 0x28610880d302fd 0x28205bc1751f31) (w 0x2c4a288ad062e 0x1b8c05886608143 0xb8c52b40b1928e 0x9d4004891d0162))) (q (q (w 0x3a5c005893311a6 0x20ec6b9811501c6 0x206403d88ff0142 0x172005c90f128a) (w 0x3f4081405d873e 0x5544d78e828143 0xacc5168e4702ae 0x251406d805d1956)) (q (w 0x4cc09880fd11aa 0xd44768977028e 0x2c042807b11fe 0x4c413b80a08017) (w 0x2c60f8813280bb 0x1ec05ac0b51201 0x16448f40d38016 0x58447140fd9036))))) (q (q (q (q (w 0x3c4366858d060a 0x23944778b530a1a 0x4b471d88eb11e2 0x3c60058675006a) (w 0x44c72e87050145 0x23ba051c21f022a 0x2c0788e3b13ee 0x9c2078c0d3006a)) (q (w 0x3c447981039c76 0x4a078c00b00f6 0x1e5a009ce390076 0xd6c29a403b8d2a) (w 0x1f403880d08227 0x1a2432f88ee80fb 0x2c07886751a9e 0x9ba069c0d3006a))) (q (q (w 0x34c376807b1c76 0x3b52005c00b01e2 0x397c22d407b8406 0x65c39d853f0c72) (w 0x175428786c681a7 0x20cc064883081e3 0x38c7898b3c822b 0x5561ec892a8283)) (q (w 0x55e41e800d1059 0xa7a0bfc4170809 0x60e00584970412 0x18c413e876b0d91) (w 0x15d20c4c1b10532 0x9f40e4c5730132 0x7360d882990c6a 0x1ee2e7807b0305)))) (q (q (q (w 0x18c431a81bf0391 0x58c47b41838b9e 0x187c48141cf925a 0xcc11b824283b7) (w 0x244108819f03ae 0x25240b189008067 0x22c40b1889e833f 0x23cc0b1891283c3)) (q (w 0x6ac1848f0483e3 0x2c060891283eb 0x22dc0b188da8183 0x2f3c3b58a2a83fb) (w 0x332c6e282590c1e 0x1d743ac87570646 0x2e0c54a42018e9e 0x80e1fe86cd0c12))) (q (q (w 0x80c102c5cd0229 0xf2c21b812b0ed6 0x142100c7590402 0x14d4101c11f023a) (w 0x332c0da8395048a 0x1e3429f8bcf0126 0x10ec21b87250e86 0x34c39d873f0e82)) (q (w 0x8d401480d9032e 0x9f435d82970532 0x6c2014c69701e2 0x80401482df040a) (w 0x278434a8c628053 0x18243058259086a 0x1d3c3bc875d0646 0xc2c28a86cc81a7)))))))) (q (q (q (q (q (q (q (w 0x241406489068403 0xf2c1e682008413 0x1de410485cd01a6 0xa43ac874f0f76) (w 0x8361d082728403 0x38c41988f3120a 0x8242e681a10532 0xa6014820104fa)) (q (w 0x2454340831702c1 0x6ba0b0c1551256 0x32600581610192 0x1c5c398843b01e5) (w 0x17ec207879b1cc6 0x10c02f85ff0192 0x35c40958be3024e 0x32635e80e302d6))) (q (q (w 0x45459982731061 0x1af42ff80c91066 0x32601485d70442 0x2ccc08ac2731209) (w 0x88406482090bee 0xa635e85ff0052 0x3262ef8bcf0c1d 0x58613e82df0531)) (q (w 0x1d643ab8ccb007d 0x38c0b5812b02c2 0x9641f88a94807f 0x27842ef80c90aa2) (w 0x6863a7875d0eb2 0x684100c30b1455 0x3b7c3bc82990c6a 0x18e20d0c03f0e9e)))) (q (q (q (w 0x10ec063814f00ee 0x49c02180650232 0x48a104ccc70242 0x1e7400380c700ca) (w 0x152423980078c72 0x14bc12c860f0a9e 0x1d6c10481750a5a 0x1d9c3b787170e62)) (q (w 0x48e14d8cc70f36 0x826093805f0435 0xfec1b9854b000d 0x1d8438f8719010e) (w 0x14b412c875d0ec6 0x183c124820902ea 0x28ac09184370b52 0x7144198f29031a))) (q (q (w 0x1a5c66382990536 0xfc01481a104fa 0x12405740078baa 0x2a5403080b707f2) (w 0x2f3c064825902ea 0x1d3c3ae875913c2 0x1d3c38587790402 0xa5416540878eae)) (q (w 0x1ce430081390aae 0x9f43b781e3029e 0x63404881d6815f 0x14e43078c5f0492) (w 0x2be05784370b52 0x6d41ca809300a1 0x1e4438287270127 0x2de3cd876d0e8e))))) (q (q (q (q (w 0x1c943a1878d0125 0x1d743ad813d0127 0x3262d4860f04b2 0x4740ba852f016e) (w 0x3ac36580af023e 0x36404388330d2e 0xa42ea800701ce 0x10dc06440af807e)) (q (w 0x44c08f811d016e 0xfc05786c51b8a 0x1c07380d901d6 0x160a057c0290baa) (w 0x91429d80910cfe 0x30dc0498782816f 0x1804319855106f2 0x14cc269811f023a))) (q (q (w 0x371416380b70a6a 0x2bc1e685091456 0x21c13e86971066 0x1c07580e701b2) (w 0xfc01485cd0baa 0x9f407881a0800f 0x182a049c2990c62 0x18e454a82590a92)) (q (w 0x332c00f81450ec6 0x1a5c14b86c70a12 0x3ac196808704fa 0x6c404980d901ce) (w 0xb241fe401f807e 0x10c414980f11b8a 0xa4003801f0a1e 0x18d40128506800f)))) (q (q (q (w 0x46638193017e 0x30c38240018006 0x59c0308d6f029a 0xfac307825905c2) (w 0x52c07183f107ea 0x1eec4f085df0a2a 0x1d4c3a7875d0eb2 0x49a001c0e302c2)) (q (w 0x38c6b7801f8086 0x21e640829a804b 0x21c31a82910aa9 0x964044860f02a6) (w 0x21c3074089887a 0x1c1405380a904fe 0xb840b38061029a 0x131c26883790112))) (q (q (w 0x1a543658d63099a 0x1d4c0008003079a 0x1c843ac87a90f16 0x1d3c3ae87570e1a) (w 0x5843b580e302c2 0x7c090400181c6 0x2446ec88f28007 0x320414b401f8b9a)) (q (w 0x24e31a8c548113 0x1754000801f1065 0x53200fc0070052 0x11c438284f30186) (w 0x153c03080a71ade 0x96430482e102ce 0x72c2098e290536 0x1b2436686310c5e)))))) (q (q (q (q (q (w 0x1d743b583cf0796 0x1d643a787530f6a 0x60c4800102c2 0xa4003801f18ea) (w 0x7e21d81ec800f 0x18c438d8cc700c9 0x186149876907a6 0x2f3c38d873701e5)) (q (w 0x9403082250c1a 0x5ac6b88be3024e 0x1862eb832d003e 0x18c43ba82e90531) (w 0xa4c3b48a2b0f2e 0x14bc07640a783ce 0x331c31886350d8e 0x49c00180648153))) (q (q (w 0x196666852f0e2e 0x1a5414c83bd179d 0x2a403286c70c62 0x18405382250c1a) (w 0x175c00f832d03ce 0x12c0248232803f 0x11402082328093 0x53c40f8049024a)) (q (w 0x183411380508083 0x47c08e852f045a 0xa843c883950082 0xf4c3cd85510f82) (w 0x1b34015862d0f2e 0xcb414987691456 0x10607180eb0bae 0x22436182030225)))) (q (q (q (w 0x1e6404982e9072a 0xac3ba82a10f22 0x3ac3cb83d30f36 0x10c45e880d901c6) (w 0x8bc112860b0c1a 0xcb400f80410456 0x241a00fc5d703ce 0x153c23888e11866)) (q (w 0x141447984130c12 0x16a466c86088057 0xa6c015838a8083 0x30cc419402b8052) (w 0xac07580e311c2 0x1a5436685050082 0x23cc318862d0c5e 0x175c00f81bf003a))) (q (q (w 0x1e0058029000e 0x24448183c11241 0x2c0cf81cf01ee 0x240c01081108053) (w 0x1514015c0f70122 0x2c0cf81cf0052 0xfc4124007800e 0x268a014c00b03c2)) (q (w 0xa400f88a30a82 0x1c45281e11142 0xc07940078016 0x2f3a00fc121024e) (w 0x2f4c30440298d2a 0x30ac3ac8323041e 0x10dc0ea8608808b 0x20b2022c205008a))))) (q (q (q (q (w 0x12641980911bb2 0xa429b404b8b9a 0xcb43ac820f0d8e 0x5dc022804b1856) (w 0x5a4025402982d2 0x21c21a803a808b 0x182c3068f410b52 0x95c031827f018e)) (q (w 0x1c3438c801f0232 0x1cf400181270242 0x20ac61988f28077 0xf2c20983e08097) (w 0x14140258d630a2a 0x20ac619882c8097 0x72c19b818e80a3 0x3bc6b1879709ea))) (q (q (w 0x1414025805100ee 0x1eec022803b0346 0x1d643ab87530f6a 0x5a4014883300d6) (w 0x1160b480488077 0xb641988b0b18e5 0x1bec35840498d9a 0x1041bc85510b4e)) (q (w 0x18b40248297032e 0x1b1c78789cd0d26 0x141421486650d9a 0x1a0c48880511056) (w 0x2c35e832f0bfe 0x1e2c3bc873d0b9a 0x30ac3ac874f0ea6 0x3ac07380450b9a)))) (q (q (q (w 0x5a401488330076 0x20fc0b1882c8053 0x24840b188f48077 0x20ac281882c8083) (w 0x24433f80d7033e 0x2ac41f40458016 0xcbc022804988d2 0x73c048867f01ae)) (q (w 0x702014c00b0052 0x18340e587691e0a 0x31a42eb80570612 0x58c31d4045849a) (w 0xaf42d387350df6 0xb6430580910cfe 0x3c1428c83050462 0xcbc00585ff0d06))) (q (q (w 0x140c479404b849a 0x12c19780491056 0x24433f80d7033e 0xa402281cf0016) (w 0x2292003c00b000e 0x2c014c92b021a 0x126086889e808b 0x1c022800b191a)) (q (w 0x237c019889c8097 0x1c022869f0096 0x240464688ee8097 0x12e00380450096) (w 0x14e406f802d01e9 0x13b45e080251532 0x96075816b01ca 0x2c012810d1049))))))) (q (q (q (q (q (q (w 0x14601988ae805b 0x114025802d1202 0x2282016c0070d3e 0x23cc01480338066) (w 0x1c34f800b005a 0x23c4012883e805b 0x1160b48832804b 0x19542e6850515ad)) (q (w 0x2440848dd919a6 0x20cc41683a10cfa 0x250a025c02d02d2 0x20fa02bc8fd02c6) (w 0x58c33e809101ae 0x32b2032c00b039e 0x240c42183050d46 0x2c0e7832f00ca))) (q (q (w 0x12c0cf80570182 0x1c005802d065e 0x3234459400780d2 0xb646188b71af6) (w 0x13e479d8a93012d 0x2b2a025c84d09c6 0x5ac09584ed0ace 0x12c472883301d6)) (q (w 0x241c00585ff1312 0x2c01680070052 0x31c02740299256 0x3a45ec827f05a6) (w 0x114014404b8086 0x8403e4029805a 0x8340a48091035e 0x2272022c00b0bfe)))) (q (q (q (w 0x13b40cd404f821a 0x5ac6b881270086 0x434005405781c6 0x1960278057104a) (w 0x144005802d191a 0xb400380450d3e 0x12c09340458052 0x20ac0bb80eb12aa)) (q (w 0x1140b48c8d0097 0x116014802d000e 0x65c23884f11e89 0x2f6416980c701be) (w 0x484093804301d2 0x164c08a405181d6 0x1a7a03bc3a10016 0x3f1a019c0770066))) (q (q (w 0x10c5ec82d3018e 0x2fc0758121024e 0x21e0b4882e80ef 0x1c01480450066) (w 0xaa014c069005a 0xe840cf88b104e6 0x2c01481cf02c6 0x23c40bb80768057)) (q (w 0xac1398041191a 0x58c1d0802d000e 0x244c0058029039e 0xa600581630052) (w 0x17fc2c9807f11e9 0xb4003889f0092 0x1af4014890111ee 0x5a4416402b8016))))) (q (q (q (q (w 0x23e4016802b0067 0xb14020402b8052 0x1b9457d8593087e 0x19dc0f081db1716) (w 0x10648181370cca 0x2c02088f90065 0xa447b89010056 0x85a003c02d000e)) (q (w 0x122c0aa88af062e 0x5a40ab40298016 0x9bc0a881c70052 0x77c014c00b0916) (w 0x20ca003c00b000e 0x241c28188e500ae 0xae245892b005a 0x24408486550439))) (q (q (w 0x1c01581ff0742 0xa2c03e81ae8057 0x1241d585ff00fe 0x19fc048800b113e) (w 0x1040f280328083 0x1061a581ff0d7a 0x227c33f80d71059 0x244020890301ee)) (q (w 0x554003834b005a 0x2402003c00b0056 0x1e01580070052 0x57a014c10d1145) (w 0x33c0d580611aca 0x87c5f1807b007e 0x2c2c880e302d6 0x164403d81cc8057)))) (q (q (q (w 0xe5a016c5cf0016 0x29c2bd8439008e 0xb406784370862 0xac005859100f6) (w 0x375c01e803f80d2 0x140c6eb8065000e 0x140c03480250016 0x20b2012c00b02c6)) (q (w 0x22dc00580490056 0xae012800711f2 0x76c2ff81bb0269 0x1c2b4802b1206) (w 0x13a012c025113e 0x4dc052850d03d6 0x942458035001a 0x1a2012c00b000e))) (q (q (w 0x312c00d402b838e 0x18c13f8f410a7a 0x1cf43a3801f0232 0x1d4c38c870d0f26) (w 0x48409380030eae 0x5dc005806b0efa 0x140c24581f5007a 0x1c012800b0056)) (q (w 0x140c6eb81690096 0x2c012802b0916 0x7f40b4883e8037 0x122c0b1802b0036) (w 0xca00dc0250016 0x7e005800d116e 0x7c6eb81690509 0x2c015801b004a)))))) (q (q (q (q (q (w 0x7e0e388f88037 0x12bc0d3809b0949 0x5fc36640259b86 0x2cb44b98e89003a) (w 0x13c41038b3500a2 0xb4c06f829909d2 0x35bc0b08bd904fe 0x3ac09380e90006)) (q (w 0xfac1fe40038016 0x3ac2e7807b01a6 0x10608688a08067 0x1a5420a83eb17b5) (w 0x6fc067815f0c5a 0x3ac03d80330356 0x88c0af40338016 0xcc59680010a9e))) (q (q (w 0x173c03d81831576 0xc0a081670082 0x238407581610916 0x3482000c00b004a) (w 0x2743268b510032 0xa45cd86630b6a 0x3ac2c785910d3e 0xfbc20240038016)) (q (w 0x57c366862d082a 0x6ac00e81bf019e 0x2c02085cf005a 0x3ac00180010916) (w 0x122c034802511c2 0x46bd88e08003 0x7c400584ad004a 0x600584ad0916)))) (q (q (q (w 0x72470a85d9072d 0x1d3c3a287570f26 0x122c03480868007 0x12b4003801b0002) (w 0x6c45d801b0016 0x1a7c06a803e8003 0x122c46b800910b2 0xe3c701819c8013)) (q (w 0x5ac09384a900be 0x14f441e868101c6 0x15a40048363123e 0x12bc22e800b000e) (w 0x20f2004c00111de 0x92c004401982d2 0x1ec04c40098002 0x3e0c2f8869703f6))) (q (q (w 0x1d45918a0d0352 0xdf42ed80c500de 0x24dc46b85690d3e 0x2c28681c303ee) (w 0x20f407180e08037 0x24dc46b801b0bfe 0x4004890103ee 0x24dc46b8019000e)) (q (w 0x15c41e40078002 0x446b8007006a 0x260e9837c800f 0x1e00080071221) (w 0xd5401180a318e1 0xb6413d81f30536 0x19ec0dc82b704ce 0x35c40b5832b024e))))) (q (q (q (q (w 0x252449b88d701c6 0x20f4457800b033e 0x235c00c8001000e 0x44888001126e) (w 0x1e09b88f08003 0x6628581810a6d 0x140c404803d0199 0x206c000880d0ff6)) (q (w 0x200a00dc0011016 0x6c3fd82e3021a 0x7600580011036 0x440d85031015) (w 0x1f64105808e8047 0x8c40484ed017a 0xb641718803101a 0x43fd801d0036))) (q (q (w 0x6005800100a6 0x6e00080b1025d 0x67200ec00d115d 0x404280910cfe) (w 0x12dc2bf81ee8047 0xa60508130804b 0xb604284bd00b9 0x232c12b817b0fed)) (q (w 0x25040b28001107a 0xb2019c00b001a 0x44a4802d8cf6 0x240a01ec00b001a) (w 0xb6000803d005a 0x172a014c1730051 0x10bc0c5825b01f2 0x143429b80330dee)))) (q (q (q (w 0x55401686bd0d06 0x3f402c80230012 0x12f400d81650236 0x4005800d115e) (w 0xa2019c001001e 0x7ac4a084bd010a 0x554019800f0a1a 0x2c0118001001a)) (q (w 0x36c130400f805a 0xc1415981470262 0x21441682e3067a 0x425e801b02ca) (w 0x25c444f401b801e 0x3c25e80850036 0xd4478400f8002 0x2c011800f0022))) (q (q (w 0x14dc73780668037 0x5c45f182e307b6 0x14340f58c6d1056 0x6c000811b030e) (w 0xd400f802302aa 0x2c007826f0a52 0x3c005826f095a 0x14340f5810c803f)) (q (w 0x9bc0aa803511c2 0x8c007801b003e 0xc04142401b8016 0x3c137801b11be) (w 0x1200fc01b11e6 0x924105860d0876 0x23f45c985cf06a6 0xc418b817d036e))))))))) (q (q (q (q (q (q (q (w 0x23dc00889031732 0x4137852911e6 0x3c00d801f0046 0x164408640058016) (w 0x9bc00f8529000a 0x2c007801b11ee 0x111c08740058046 0x6640128839001f)) (q (w 0x2c0b180231066 0x1400084b70d02 0x1a0400780248023 0x4005802302c6) (w 0x4ec475400f800a 0x4fc25b802311ca 0x6e00080050d02 0x141474a844f1589))) (q (q (w 0x44007801b1596 0x4c406a813302ca 0x400284b7010a 0x20bc6da89908023) (w 0x4c40b280d50022 0x1a0425b80850266 0x121a008c0050002 0x1a04099813102ca)) (q (w 0x23c425980050002 0x9ec1458d8f00da 0x2c00281630002 0x37ac0f8401b85c6) (w 0xb8c00d82b7060a 0x122c00881e10076 0x4600286810016 0x774012837f00f1)))) (q (q (q (w 0x6740db800f1312 0x1a04011800b010a 0x2e00880050002 0x12dc005816f0001) (w 0x286a000c001000a 0x240422e805b095e 0x36c5b940058002 0x6f416c815b067a)) (q (w 0x2e00080370102 0x22bc002848b0175 0x6b2002c0010016 0xa0c0ae83831c5e) (w 0xcf2005c0010102 0x6dc005400f96e6 0x400280810b8e 0x1617b8001002a))) (q (q (w 0x2e00082870071 0x19141a782ed00a9 0x46000868d0d1e 0x4405808b113d) (w 0x6e01a80b4802b 0xab200fc0010551 0x415540238002 0xa600082a6804b)) (q (w 0x3fa016c00101f5 0x408040318002 0xe600081068067 0x166a01ec00113a1) (w 0x42ce403f8002 0x11600082828083 0x1682023c0010171 0x42d240498002))))) (q (q (q (q (w 0x14600080b28097 0x174a02ac0010b8d 0x42f140578002 0x16e000824680b3) (w 0x17b202ec0010bd5 0x42fa405f8002 0x18e000854680c3 0x18fa032c0010b81)) (q (w 0x432b40678002 0x1b6000833480d7 0x9a2037c001152d 0x414740758002) (w 0x1e6000836680ef 0x23203dc0010175 0x40ad407d8002 0x21e00081e880ff))) (q (q (w 0x572044c0010995 0x4045408d8002 0x23e00081428117 0xda049c0010129) (w 0x408b40378002 0x2060008080812b 0x5e2026c0010099 0x406540978002)) (q (w 0x26e00085aa8133 0x612039c00100e5 0x1c47640018002 0x23fc09b8902800f) (w 0xb640228214813b 0x28634080370102 0x9bc02a81b7001d 0xdc04082d9000a)))) (q (q (q (w 0x1a0402b400f8142 0x28402a88ae8143 0x3c04086810002 0x1402f85288003) (w 0x9bc000800f011a 0x1a62000c0050002 0x1628683db020a 0x104036806301a1)) (q (w 0xc401c80d0801f 0x104039804b0063 0x25c477405f8d02 0x1a0402f805703ba) (w 0xe4049802280af 0x15400740238082 0x22a415981b701b6 0x2404007c045012e))) (q (q (w 0x34202bc05711be 0x214098802d0066 0x22a2016c073096e 0x11403b82b7012e) (w 0x143c04140338d02 0x27c06a85350a72 0x25404b82d90052 0xadc18288a9067a)) (q (w 0x1a0402284690066 0xce01b805700d2 0xa016c02d1019 0x10cc056853d05ba) (w 0xc142a68907067a 0x10c03a82b70122 0x20bc7b68121024e 0xdc0348681008a)))))) (q (q (q (q (q (w 0xb4000811b120a 0x22ba001c0570066 0xc15b88a9012e 0x2512001c681008a) (w 0xc15b88a9012e 0x92001c0450d02 0x6dc06d805500f2 0xfc04b88a90566)) (q (w 0x96405804500ee 0x23cc01280e51059 0x15c00188f511f2 0x84416040038002) (w 0x24c0144025808e 0xa603680d10072 0x2542de8735003d 0xfc37880250636))) (q (q (w 0x374001401f808e 0xa2019c901005b 0xe6480804702da 0x74454a8d5d0fd1) (w 0x23f4416810b09da 0x25c031831b004a 0xcc01f804700ba 0x23cc022803911be)) (q (w 0x22c197802d002a 0xf46dc40038006 0xc05a8003002b 0x31640c885b08007) (w 0xf0c1b8806f1f02 0x1d1c3df81d9071e 0x1e6c3b3842f0e7a 0x4147378537010a)))) (q (q (q (w 0x14342c7853d0032 0xa140d280370056 0x96000848b001a 0x554016c0910481) (w 0x14c0d98045004a 0x1dc01a81870916 0x9400788ec804b 0x960018077006a)) (q (w 0x4140028b4b1861 0x39bc29b8157000b 0x247c0bb80190866 0x122c0068009115e) (w 0x42b481510a1a 0x14dc00282848013 0x5dc00c84331cde 0x9bc1ce889d0b1e))) (q (q (w 0xd4286848b0012 0x552002c00102a2 0xac002800984be 0xa2002c50d0916) (w 0x660db80db00aa 0xc245800f04e9 0x24a44548dde801f 0x1400789448057)) (q (w 0x38ec002c003004a 0x9bc73f88ea801f 0xc245801b001e 0x744564005800a) (w 0x7603d8944801f 0x74006801f127d 0x7e00180050916 0xd4137804f11d9))))) (q (q (q (q (w 0xc002832f0916 0x160028195003e 0x448e8511123d 0x260f58008803f) (w 0xaa012c48b128a 0x3400c809703f2 0x114002850d004a 0x7e001848b003e)) (q (w 0x7c476848b0011 0x14001850d006a 0x238a00fce3b0013 0x1a0c00d869103f2) (w 0xc24580050012 0x243a002c001003e 0x14001833f0206 0x162c980268007))) (q (q (w 0x8403580911ab1 0x25c03180d108ca 0xfc022868100e6 0x11401640098002) (w 0x22b40458818803f 0x34402d8aec8043 0x25c00c8f30804b 0xc022819f1206)) (q (w 0x12c06d807e8033 0x19ec02080450572 0x6400680031292 0xc4012401980be) (w 0x2df2012c67b0082 0xb6402a833d036e 0x1a0401b80450012 0x215c01389031292)))) (q (q (q (w 0x15a400c8007026e 0xae2004c0010006 0x114011802501b6 0x1944a340198cf6) (w 0x4da004c0030012 0xc2a1892d0032 0xcbc004801f0002 0x251c0948928803f)) (q (w 0xc0048045003e 0x2400a801a8013 0xc24a80088037 0x27dc00c88ee803f) (w 0x4b42a1832f003e 0x2600d80010012 0x5a006c00d00f5 0x14406d802f062a))) (q (q (w 0x8c024800b01a2 0x22c4003829d0082 0x2e00180450012 0x248400280dd0139) (w 0x22c44a3800b08d2 0x1f400080030012 0xc00488b1128e 0x1c004800e800b)) (q (w 0x13462e400b8006 0x76c00582110dd6 0x2434f800502c6 0x264189400b8006) (w 0x134014835500e2 0x2c45686eb0422 0x1c00280090d3e 0x3c44f400b8006))))))) (q (q (q (w 0x140b180070012 0x4c3f4400f8006 0x138c23d87fd017a 0x23c030803b0052) (w 0x17fc00e8047010e 0xc000800502c6 0xc007800b000e 0x140b1800f001a)) (q (w 0x2afa006c003000e 0x25140238bf900b2 0x244568005132e 0x17fc00680030002) (w 0x600180070016 0xc000833f03e1 0x1c000890e800f 0x22b45f889448003))) (q (q (w 0x240008469026e 0x282447f4007800a 0x8408d890f000e 0x423481370012) (w 0x27dc11e4001800a 0x4458866f0136 0xc2002c0030012 0x294c25d80890022)) (q (w 0x19c01e88f1053a 0x1e0018001000a 0x54003806702b1 0x18001000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h20 h28 h44 h58 h59 h62 h64 h75 h78 h79 h81 h91 h92 h100 h112 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2721055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3923,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1077 21),(R u101 Z1934 101),Z2862⟩,⟨⟨(R u100 Z185 100),Z4037,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1256 u27 27),Z2165,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z499,(R Z4131 u62 62),Z499,Z499⟩,(R Z1551 u78 78),(R (R Z2379 u78 78) u112 112),Z3318⟩,⟨Z820,(R u100 Z1751 100),(R Z2641 u116 116),Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3943 u20 20) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R u101 Z1987 101),(R Z2906 u116 116)⟩,⟨⟨(R u79 Z346 79),(R Z4070 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1322,Z2213,(R u121 Z3143 121)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4147,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u91 (R u79 Z1591 79) 91),Z2425,Z3378⟩,⟨Z924,(R u100 Z1799 100),(R u101 (R u85 Z2742 85) 101),Z3670⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3981 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1169 85),(R u100 Z2043 100),(R u121 Z2933 121)⟩,⟨⟨(R u1 Z415 1),Z4088,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1452 21),(R u100 Z2269 100),Z3226⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z4163 u62 62),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3496⟩,⟨Z972,(R u100 Z1866 100),Z2796,Z3816⟩⟩,⟨⟨⟨Z146,(R Z4019 u20 20),Z146,Z146⟩,Z1215,(R u121 Z2100 121),(R u121 Z2976 121)⟩,⟨⟨Z470,(R Z4115 u112 112),Z470,Z470⟩,Z1511,Z2325,Z3291⟩,⟨(R u79 (R Z775 u75 75) 79),(R u37 (R u1 Z1666 1) 37),(R Z2590 u116 116),Z3548⟩,⟨(R u21 Z1044 21),(R u101 Z1896 101),Z2837,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3929,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1083 21),(R u101 Z1940 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z270 u5 5),Z4042,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 (R u91 Z1274 91) 121),Z2169,(R (R Z3100 u92 92) u116 116)⟩,⟨⟨(R Z506 u78 78),(R Z4135 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1562,Z2385,Z3323⟩,⟨(R u21 (R u1 Z847 1) 21),Z1755,(R Z2645 u116 116),Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3948 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R Z2910 u116 116)⟩,⟨⟨Z366,Z4074,Z366,Z366⟩,(R Z1336 u92 92),(R Z2220 u75 75),Z3193⟩,⟨⟨Z602,Z4151,Z602,Z602⟩,(R u91 Z1597 91),(R Z2429 u112 112),Z3412⟩,⟨Z929,Z1810,Z2765,Z3696⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3990,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1182,(R u100 Z2050 100),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z437 65),Z4092,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1462 21),(R u37 Z2281 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z690,(R Z4167 u62 62),Z690,Z690⟩,Z1636,Z2548,Z3503⟩,⟨(R u91 Z982 91),(R (R u100 Z1870 100) u116 116),Z2803,Z3824⟩⟩,⟨⟨⟨Z173,(R Z4024 u20 20),Z173,Z173⟩,Z1220,Z2117,(R u121 Z2980 121)⟩,⟨⟨Z474,Z4119,Z474,Z474⟩,(R Z1524 u62 62),Z2336,Z3297⟩,⟨Z789,(R u101 (R u65 Z1692 65) 101),Z2594,Z3555⟩,⟨(R u21 Z1052 21),Z1905,Z2841,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3933,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),(R u37 Z1959 37),Z2887⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4046,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1293,Z2188,(R (R Z3104 u92 92) u116 116)⟩,⟨⟨(R Z511 u78 78),(R (R Z4139 u62 62) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u79 Z1582 79),Z2394,Z3328⟩,⟨Z902,Z1782,Z2652,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3953 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),Z2019,(R u57 Z2925 57)⟩,⟨⟨Z386,Z4078,Z386,Z386⟩,(R Z1340 u92 92),Z2252,Z3205⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4155,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1608,Z2450,Z3425⟩,⟨Z936,(R u100 Z1846 100),(R Z2777 u62 62),Z3742⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4001,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1196,(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z450 65),Z4096,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1481 85),(R u37 Z2291 37),Z3246⟩,⟨(R Z695 u142 142),Z1648,(R (R Z2562 u58 58) u178 178),Z3519⟩,⟨Z1021,(R u37 Z1882 37),Z2812,Z3868⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4028 u20 20),(R u100 Z177 100),(R u100 Z177 100)⟩,Z1225,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3027 121)⟩,⟨⟨Z478,Z4123,Z478,Z478⟩,Z1533,Z2347,Z3305⟩,⟨Z793,Z1712,Z2613,Z3601⟩,⟨(R u85 Z1060 85),(R u37 Z1910 37),Z2851,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3937,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),(R u37 Z1970 37),Z2899⟩,⟨⟨(R u79 Z335 79),Z4065,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3129 u62 62)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4143,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R u91 Z1586 91),(R Z2408 u15 15),Z3357⟩,⟨Z920,(R Z1788 u36 36),(R u37 (R u21 Z2716 21) 37),Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3957 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z404,Z4084,Z404,Z404⟩,(R (R u91 (R Z1391 u75 75) 91) u92 92),Z2259,Z3209⟩,⟨⟨(R (R Z640 u5 5) u15 15),(R Z4159 u62 62),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R (R Z1627 u28 28) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3446⟩,⟨Z968,(R u100 Z1855 100),Z2792,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4011,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1203 u20 20),(R u57 Z2080 57),(R u121 Z2945 121)⟩,⟨⟨Z462,(R Z4100 u62 62),Z462,Z462⟩,Z1500,(R u101 Z2311 101),Z3260⟩,⟨(R u79 Z766 79),Z1656,Z2574,Z3525⟩,⟨(R Z1038 u116 116),(R u101 Z1891 101),Z2823,Z3895⟩⟩,⟨⟨⟨Z181,(R (R Z4032 u20 20) u62 62),Z181,Z181⟩,Z1232,Z2150,(R u121 Z3037 121)⟩,⟨⟨Z484,Z4127,Z484,Z484⟩,Z1544,Z2361,(R Z3314 u112 112)⟩,⟨Z797,(R Z1734 u36 36),(R (R Z2619 u59 59) u179 179),Z3608⟩,⟨(R u85 Z1068 85),(R u37 Z1914 37),Z2855,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3925,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1078 21),(R u101 Z1936 101),Z2863⟩,⟨⟨(R u100 Z186 100),Z4039,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 (R u91 Z1265 91) 121),Z2166,Z3052⟩,⟨⟨Z500,Z4132,Z500,Z500⟩,(R Z1552 u78 78),(R (R Z2381 u78 78) u112 112),Z3319⟩,⟨(R (R Z829 u78 78) u112 112),(R u100 Z1752 100),(R Z2642 u116 116),Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3944 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R Z2907 u116 116)⟩,⟨⟨(R Z349 u69 69),Z4071,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1331,Z2217,(R u121 Z3144 121)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4148,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u91 Z1592 91),(R u79 Z2426 79),Z3380⟩,⟨Z925,(R u100 Z1800 100),(R u101 (R u85 Z2745 85) 101),Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3983,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1170 85),(R u100 Z2044 100),(R u121 Z2934 121)⟩,⟨⟨(R u1 Z417 1),Z4089,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1456 21),(R Z2272 u112 112),Z3227⟩,⟨⟨Z683,Z4164,Z683,Z683⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2537 u81 81),Z3498⟩,⟨(R u91 Z979 91),(R (R u100 Z1867 100) u116 116),Z2797,Z3817⟩⟩,⟨⟨⟨Z152,(R Z4020 u20 20),Z152,Z152⟩,Z1216,(R u121 Z2102 121),(R u121 Z2977 121)⟩,⟨⟨Z471,Z4116,Z471,Z471⟩,Z1512,Z2329,Z3292⟩,⟨(R u79 (R Z776 u75 75) 79),(R u37 (R u1 Z1672 1) 37),(R Z2591 u116 116),Z3550⟩,⟨(R u21 Z1045 21),(R u101 Z1898 101),Z2838,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3930,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1085 21),(R u101 Z1941 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z285,Z4043,Z285,Z285⟩,(R u121 (R u91 Z1277 91) 121),Z2170,(R Z3101 u92 92)⟩,⟨⟨(R Z507 u78 78),(R Z4136 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,(R (R Z1574 u15 15) u27 27),Z2387,Z3325⟩,⟨(R u21 (R u1 Z849 1) 21),Z1758,Z2646,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3950 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1140 21),(R u101 Z2000 101),(R Z2911 u116 116)⟩,⟨⟨Z372,Z4075,Z372,Z372⟩,(R Z1337 u92 92),(R Z2221 u75 75),Z3198⟩,⟨⟨(R (R Z612 u75 75) u92 92),(R Z4152 u62 62),(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R u91 (R u79 Z1598 79) 91),Z2437,Z3415⟩,⟨(R Z930 u81 81),Z1811,Z2766,Z3697⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3995,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1190,(R u100 Z2056 100),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z440 65),Z4093,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1470 u157 157),(R u37 Z2284 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z692 u142 142),Z1640,Z2551,Z3505⟩,⟨(R Z985 u81 81),(R u37 Z1873 37),Z2804,Z3825⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4025 u20 20) u112 112),(R u100 Z174 100),(R u100 Z174 100)⟩,Z1221,Z2135,(R u121 Z2981 121)⟩,⟨⟨Z475,Z4120,Z475,Z475⟩,(R Z1525 u62 62),Z2340,Z3299⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),Z2600,Z3557⟩,⟨(R u21 Z1053 21),(R u37 Z1906 37),Z2842,(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1105 85),(R u37 Z1960 37),Z2888⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4047,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,Z1296,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3105⟩,⟨⟨Z516,(R Z4140 u112 112),Z516,Z516⟩,Z1583,Z2399,Z3351⟩,⟨Z903,Z1785,Z2658,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3954 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1154 u151 151),Z2020,(R u57 Z2926 57)⟩,⟨⟨Z400,Z4081,Z400,Z400⟩,(R (R u91 (R Z1388 u75 75) 91) u92 92),Z2253,Z3206⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z4156,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,Z1609,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3427⟩,⟨(R (R Z957 u20 20) u27 27),(R u100 Z1849 100),(R Z2778 u62 62),Z3746⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4003,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1197,(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨⟨(R Z455 u75 75),Z4097,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u85 Z1487 85),(R Z2299 u173 173),Z3247⟩,⟨(R Z696 u142 142),(R Z1653 u92 92),(R (R Z2563 u58 58) u178 178),Z3521⟩,⟨Z1027,(R u37 (R Z1888 u5 5) 37),Z2813,Z3870⟩⟩,⟨⟨⟨Z178,(R Z4029 u20 20),Z178,Z178⟩,Z1226,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3028 121)⟩,⟨⟨Z479,(R Z4124 u112 112),Z479,Z479⟩,Z1537,(R Z2350 u62 62),Z3308⟩,⟨Z794,Z1729,(R (R Z2615 u59 59) u179 179),Z3602⟩,⟨(R u85 Z1062 85),(R u37 Z1911 37),Z2852,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3938 u62 62),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1110 85),(R u37 Z1972 37),Z2900⟩,⟨⟨Z336,Z4066,Z336,Z336⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2198,(R u121 Z3132 121)⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,(R u79 Z1587 79),Z2420,Z3359⟩,⟨Z921,(R u100 Z1796 100),(R u37 (R u21 Z2719 21) 37),Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3958 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),Z2031,(R u121 Z2930 121)⟩,⟨⟨Z405,(R Z4085 u112 112),Z405,Z405⟩,(R (R u91 (R Z1392 u75 75) 91) u92 92),(R u100 Z2263 100),Z3210⟩,⟨⟨(R u79 Z656 79),Z4160,(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2488,Z3488⟩,⟨Z969,(R u100 Z1857 100),Z2793,Z3757⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4013 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1205 u20 20),Z2086,(R u121 Z2973 121)⟩,⟨⟨Z463,Z4101,Z463,Z463⟩,Z1501,(R u101 Z2313 101),Z3261⟩,⟨(R u79 (R Z771 u75 75) 79),(R Z1657 u92 92),Z2586,Z3545⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1892 101),Z2824,(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4033 u20 20),(R u100 Z182 100),(R u100 Z182 100)⟩,Z1235,Z2156,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z488,Z4128,Z488,Z488⟩,(R Z1547 u78 78),Z2372,(R Z3315 u112 112)⟩,⟨(R u79 Z808 79),(R Z1735 u36 36),(R (R Z2620 u59 59) u179 179),Z3610⟩,⟨(R u85 Z1073 85),(R Z1931 u166 166),Z2856,(R Z3918 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3926,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1080 21),(R u101 Z1937 101),Z2869⟩,⟨⟨(R u100 Z187 100),Z4040,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u121 Z1268 121),Z2167,Z3090⟩,⟨⟨Z501,(R Z4133 u112 112),Z501,Z501⟩,Z1553,Z2382,Z3321⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1753 100),(R Z2643 u116 116),Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3946 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R Z2908 u116 116)⟩,⟨⟨Z353,Z4072,Z353,Z353⟩,Z1334,(R Z2218 u75 75),(R u121 Z3150 121)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4149,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R u79 Z1595 79),(R u79 Z2427 79),Z3382⟩,⟨Z926,(R u100 Z1801 100),(R u101 (R u85 Z2746 85) 101),Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3987,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1171 85),Z2047,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z420 1),Z4090,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1458 21),Z2276,Z3231⟩,⟨⟨Z684,(R Z4165 u62 62),Z684,Z684⟩,Z1634,Z2541,Z3500⟩,⟨(R u91 Z980 91),(R (R u100 Z1868 100) u116 116),Z2799,Z3820⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4021 u20 20),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1217,(R u121 Z2106 121),(R u121 Z2978 121)⟩,⟨⟨Z472,Z4117,Z472,Z472⟩,Z1514,Z2330,Z3294⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),Z2592,Z3551⟩,⟨(R u21 Z1048 21),(R u101 Z1901 101),Z2839,Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3931 u112 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1102 u150 150),Z1957,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z289,Z4044,Z289,Z289⟩,(R u121 Z1280 121),Z2181,(R (R Z3102 u92 92) u116 116)⟩,⟨⟨(R Z508 u78 78),(R Z4137 u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,(R (R Z1579 u15 15) u27 27),Z2388,Z3326⟩,⟨Z883,Z1763,Z2648,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3951 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),Z2009,(R u57 Z2923 57)⟩,⟨⟨Z373,Z4076,Z373,Z373⟩,(R Z1338 u92 92),(R Z2222 u75 75),Z3199⟩,⟨⟨(R Z613 u75 75),Z4153,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u79 Z1599 79),Z2439,Z3417⟩,⟨(R Z932 u81 81),Z1817,Z2769,Z3701⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3997,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1191,(R Z2061 u112 112),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z441 65),Z4094,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1475 85),(R u37 Z2287 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z693 u142 142),Z1641,Z2557,Z3506⟩,⟨Z1016,(R u37 Z1875 37),Z2806,Z3854⟩⟩,⟨⟨⟨Z175,(R Z4026 u20 20),Z175,Z175⟩,Z1222,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨⟨Z476,Z4121,Z476,Z476⟩,Z1527,Z2342,Z3301⟩,⟨Z791,(R u101 (R u65 Z1703 65) 101),Z2606,Z3559⟩,⟨(R u21 Z1057 21),(R u37 Z1907 37),Z2849,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3935,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R u37 Z1961 37),Z2889⟩,⟨⟨(R u79 Z331 79),(R Z4048 u62 62),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1305,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨⟨Z521,Z4141,Z521,Z521⟩,(R u91 Z1584 91),(R Z2404 u15 15),Z3352⟩,⟨(R Z904 u20 20),(R Z1786 u36 36),Z2700,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3955 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),Z2021,(R u57 Z2927 57)⟩,⟨⟨Z401,Z4082,Z401,Z401⟩,(R (R u91 Z1389 91) u92 92),(R u100 Z2257 100),Z3207⟩,⟨⟨(R Z617 u92 92),Z4157,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1614,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3428⟩,⟨(R (R Z958 u20 20) u27 27),(R u100 Z1851 100),Z2790,Z3749⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1198,(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨⟨Z459,Z4098,Z459,Z459⟩,(R u85 Z1488 85),(R u101 Z2304 101),Z3258⟩,⟨(R u79 Z753 79),(R Z1654 u92 92),(R (R Z2565 u58 58) u178 178),Z3522⟩,⟨(R Z1036 u92 92),(R u101 Z1889 101),Z2814,Z3871⟩⟩,⟨⟨⟨Z179,(R Z4030 u20 20),Z179,Z179⟩,Z1227,Z2144,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z480,Z4125,Z480,Z480⟩,Z1539,(R Z2353 u62 62),(R Z3311 u112 112)⟩,⟨Z795,Z1730,(R (R Z2616 u59 59) u179 179),Z3603⟩,⟨(R u85 Z1064 85),(R u37 Z1912 37),Z2853,Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,Z3939,Z35,Z35⟩,(R u85 Z1111 85),(R u101 Z1985 101),Z2901⟩,⟨⟨(R u79 Z343 79),Z4068,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1313 u58 58) u154 154),Z2201,(R u121 Z3137 121)⟩,⟨⟨Z566,Z4145,Z566,Z566⟩,Z1588,(R u79 Z2421 79),Z3372⟩,⟨Z922,(R u100 Z1797 100),(R u37 (R u21 Z2720 21) 37),Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3959 u62 62) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),(R Z2033 u36 36),(R u121 Z2931 121)⟩,⟨⟨Z406,(R Z4086 u112 112),Z406,Z406⟩,(R u91 (R Z1393 u75 75) 91),(R u100 Z2264 100),Z3211⟩,⟨⟨(R u79 Z657 79),Z4161,(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3491⟩,⟨(R u91 Z970 91),(R u100 Z1859 100),Z2794,Z3765⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4015,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1213,(R u121 Z2093 121),(R u121 Z2974 121)⟩,⟨⟨Z465,Z4102,Z465,Z465⟩,Z1503,(R u101 Z2317 101),Z3262⟩,⟨(R u79 (R Z772 u75 75) 79),(R Z1658 u92 92),(R Z2588 u116 116),Z3546⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1894 101),Z2829,Z3898⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4035,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u57 Z1242 57),Z2161,(R u121 Z3039 121)⟩,⟨⟨Z489,Z4129,Z489,Z489⟩,(R Z1549 u78 78),(R (R Z2377 u78 78) u112 112),(R Z3316 u112 112)⟩,⟨(R u79 Z809 79),(R u100 Z1749 100),Z2633,Z3611⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1932 101),Z2858,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3927,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1081 21),(R u101 Z1939 101),Z2875⟩,⟨⟨(R Z268 u5 5),(R Z4041 u112 112),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u121 Z1271 121),Z2168,(R Z3099 u116 116)⟩,⟨⟨Z505,(R Z4134 u112 112),Z505,Z505⟩,Z1557,Z2383,Z3322⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1754 100),(R Z2644 u116 116),Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3947 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1132 21),(R u101 Z1997 101),Z2909⟩,⟨⟨Z365,Z4073,Z365,Z365⟩,(R Z1335 u92 92),(R Z2219 u75 75),Z3187⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4150,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R u91 (R u79 Z1596 79) 91),(R u79 Z2428 79),Z3384⟩,⟨Z927,Z1808,Z2753,Z3692⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3989,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,(R u100 Z2049 100),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z421 1),Z4091,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1461 21),(R u37 Z2278 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z687,Z4166,Z687,Z687⟩,Z1635,Z2547,Z3501⟩,⟨Z981,(R (R u100 Z1869 100) u116 116),Z2802,Z3823⟩⟩,⟨⟨⟨Z172,(R Z4023 u20 20),Z172,Z172⟩,Z1219,Z2112,(R u121 Z2979 121)⟩,⟨⟨Z473,Z4118,Z473,Z473⟩,Z1517,Z2333,Z3295⟩,⟨Z788,(R u37 (R u1 Z1678 1) 37),(R Z2593 u116 116),Z3553⟩,⟨(R u21 Z1050 21),(R u101 (R Z1904 u69 69) 101),Z2840,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3932,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),Z1958,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4045,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1288,Z2185,(R (R Z3103 u92 92) u116 116)⟩,⟨⟨(R Z510 u78 78),(R Z4138 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u91 Z1580 91),Z2390,Z3327⟩,⟨Z901,Z1765,Z2649,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3952 u78 78) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1143 21),Z2011,(R u57 Z2924 57)⟩,⟨⟨(R Z375 u136 136),(R Z4077 u62 62),(R Z375 u136 136),(R Z375 u136 136)⟩,Z1339,(R u100 Z2251 100),Z3204⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z4154,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,Z1606,Z2444,Z3424⟩,⟨(R Z934 u81 81),(R u100 Z1845 100),(R Z2774 u62 62),Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3999 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1192,Z2064,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z449 65),Z4095,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1478 85),(R u37 Z2290 37),Z3245⟩,⟨(R Z694 u142 142),Z1647,Z2560,Z3517⟩,⟨Z1018,(R u37 Z1879 37),Z2811,Z3866⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4027 u20 20),(R u100 Z176 100),(R u100 Z176 100)⟩,Z1223,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3026 121)⟩,⟨⟨Z477,(R Z4122 u62 62),Z477,Z477⟩,Z1530,Z2344,Z3303⟩,⟨Z792,(R u101 (R u65 Z1704 65) 101),Z2610,Z3560⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),Z2850,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3936,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),(R u37 Z1969 37),Z2895⟩,⟨⟨(R u79 Z334 79),Z4049,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z4142,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,(R u91 (R u79 Z1585 79) 91),(R Z2406 u15 15),Z3353⟩,⟨(R Z906 u20 20),(R Z1787 u36 36),(R u37 (R u21 Z2710 21) 37),Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3956 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1157 85),Z2025,(R u57 Z2928 57)⟩,⟨⟨Z403,Z4083,Z403,Z403⟩,(R (R u91 (R Z1390 u75 75) 91) u92 92),(R u100 Z2258 100),Z3208⟩,⟨⟨Z618,(R Z4158 u62 62),Z618,Z618⟩,Z1620,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3430⟩,⟨(R u91 Z967 91),(R u100 Z1853 100),Z2791,Z3752⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4009,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1202,(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨⟨Z460,(R Z4099 u62 62),Z460,Z460⟩,Z1496,(R u101 Z2310 101),Z3259⟩,⟨(R u79 Z760 79),(R Z1655 u92 92),(R (R Z2567 u58 58) u178 178),Z3524⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1890 101),Z2815,Z3872⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4031 u20 20),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1228,Z2147,(R u121 Z3036 121)⟩,⟨⟨Z481,Z4126,Z481,Z481⟩,Z1541,(R Z2354 u62 62),(R Z3313 u112 112)⟩,⟨Z796,Z1732,(R (R Z2618 u59 59) u179 179),Z3604⟩,⟨(R u85 Z1066 85),(R u37 Z1913 37),Z2854,(R Z3916 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3941 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1112 85),(R u101 Z1986 101),Z2905⟩,⟨⟨(R u79 Z344 79),Z4069,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2207,(R u121 Z3138 121)⟩,⟨⟨Z576,(R Z4146 u62 62),Z576,Z576⟩,(R u79 Z1589 79),(R u79 Z2424 79),Z3373⟩,⟨Z923,(R u100 Z1798 100),(R u101 (R u85 Z2736 85) 101),Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3960 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),(R Z2034 u36 36),(R u121 Z2932 121)⟩,⟨⟨(R u1 Z408 1),Z4087,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1449 21),Z2265,Z3225⟩,⟨⟨(R u79 Z660 79),Z4162,(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R Z1630 u64 64) u160 160),Z2511,Z3495⟩,⟨(R u91 Z971 91),(R (R u100 Z1865 100) u116 116),Z2795,Z3810⟩⟩,⟨⟨⟨Z141,(R Z4017 u20 20),Z141,Z141⟩,Z1214,(R u121 Z2096 121),(R u121 Z2975 121)⟩,⟨⟨Z469,Z4114,Z469,Z469⟩,Z1506,(R u101 Z2320 101),Z3263⟩,⟨(R u79 (R Z773 u75 75) 79),Z1659,(R Z2589 u116 116),Z3547⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1895 101),Z2830,(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z184,Z4036,Z184,Z184⟩,(R u57 Z1245 57),Z2164,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z495,Z4130,Z495,Z495⟩,(R Z1550 u78 78),(R (R Z2378 u78 78) u112 112),Z3317⟩,⟨(R u79 Z811 79),(R u100 Z1750 100),Z2639,Z3612⟩,⟨Z1076,(R u101 Z1933 101),Z2859,(R Z3922 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
