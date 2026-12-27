import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2733475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (lf 127005875298439) (lf 15369543813) (lf 16040960177)) (node (node (lf 84122371432581) (lf 15033171998) (lf 84122371432581) (lf 84122371432581)) (lf 7449468943) (lf 14966989007) (lf 1711436586065559612)) (node (node (lf 10537345173) (lf 139650057355316) (lf 10537345173) (lf 10537345173)) (lf 170428463505458) (lf 14967070875) (lf 3326223)) (node (node (lf 157234323775502) (lf 138553901154406) (lf 157234323775502) (lf 157234323775502)) (lf 35738356244535) (lf 1612349146651181126) (lf 3490121))) (node (node (node (lf 1409359877) (lf 15771762704) (lf 1409359877) (lf 1409359877)) (lf 97318121808009) (lf 1035941177349128326) (lf 1007699)) (node (node (lf 774704907479523460) (lf 548899) (lf 774704907479523460) (lf 774704907479523460)) (lf 11215841098488869093392) (lf 15101206733) (lf 141304358985919)) (node (node (lf 963870386017198214) (lf 123158187999296) (lf 963870386017198214) (lf 963870386017198214)) (lf 4094124059) (lf 16980386013) (lf 3178789)) (node (lf 811043) (lf 106115691405495) (lf 15638257893) (lf 3277149))) (node (node (node (lf 1006706695) (lf 125354526933016) (lf 1006706695) (lf 1006706695)) (lf 1925293) (lf 1794253) (lf 1126035161941164210)) (node (node (lf 6493974569610265067656) (lf 2031651) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879653521) (lf 1810629) (lf 141304358969537)) (node (node (lf 17044376608787) (lf 876611) (lf 17044376608787) (lf 17044376608787)) (lf 68723570860061) (lf 1843297) (lf 3309867)) (node (lf 125905692598437) (lf 175926223028284) (lf 1925347) (lf 3539301))) (node (node (node (lf 7305658333200028598407) (lf 117658213859356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 14832771277) (lf 8523849851)) (node (node (lf 1220629) (lf 15771959336) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 9076798001593970114710) (lf 3195139)) (node (node (lf 86322065875085) (lf 125359358771296) (lf 86322065875085) (lf 86322065875085)) (lf 139100906021045) (lf 1603336999258325028) (lf 3506487)) (node (lf 56628540153895) (lf 1153027620096835744) (lf 69826438291535) (lf 3391859)))) (node (node (node (node (lf 9518817198302440767492) (lf 85771570872336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 6912860231) (lf 17248936145)) (node (node (lf 684626317392527492) (lf 1925150) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819226791) (lf 16040714439) (lf 139104127525053)) (node (node (lf 10537312389) (lf 117659958689846) (lf 10537312389) (lf 10537312389)) (lf 105015642841239) (lf 68725987057755) (lf 3375385)) (node (node (lf 106113677893777) (lf 16912449643) (lf 106113677893777) (lf 106113677893777)) (lf 35738356211743) (lf 13208364209366475784230) (lf 3260747))) (node (node (node (lf 78582687194285503361908741) (lf 85772107743256) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8560081976655523119240) (lf 180325276237892) (lf 679987)) (node (node (lf 17043571204103) (lf 14362001443) (lf 17043571204103) (lf 17043571204103)) (lf 11879702697) (lf 1008921229322190992) (lf 140203773386943)) (node (node (lf 153933305774088) (lf 15772155968) (lf 153933305774088) (lf 153933305774088)) (lf 16845873339) (lf 16980353229) (lf 3309863)) (node (lf 1859747) (lf 140200686117039) (lf 15638257833) (lf 3375457))) (node (node (node (lf 4764852231) (lf 16644243480) (lf 4764852231) (lf 4764852231)) (lf 1532067) (lf 1925327) (lf 16712130743)) (node (node (lf 7674638256168252850312) (lf 17046683683) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691421747) (lf 120960373522580) (lf 17249050873)) (node (node (lf 10404369013426366930962) (lf 16912449603) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738221912093) (lf 23623114832) (lf 3244337)) (node (lf 99517413499013) (lf 106115691421873) (lf 68726792429613) (lf 3457383))) (node (node (node (lf 2751537159) (lf 10469859356) (lf 2751537159) (lf 2751537159)) (lf 12684992653) (lf 15906611405) (lf 8523833403)) (node (node (lf 15944596496389) (lf 100067638165556) (lf 15944596496389) (lf 15944596496389)) (lf 11363464594523139899412) (lf 16711950551) (lf 3293443)) (node (node (lf 121506840682637) (lf 16644833376) (lf 121506840682637) (lf 121506840682637)) (lf 139101174472885) (lf 125909316706469) (lf 3375425)) (node (lf 88858040197222780681601030) (lf 680003) (lf 13503584176538449985582) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 98965710602256) (lf 1597573) (lf 1597573)) (lf 10920688686960707141640) (lf 47834057990151) (lf 17248886993)) (node (node (lf 86321394720901) (lf 11274616867) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 16040714383) (lf 1139548160517701820)) (node (node (lf 100615582834835) (lf 12214689846) (lf 100615582834835) (lf 100615582834835)) (lf 1107989974220161190) (lf 53332555702301) (lf 3490073)) (node (node (lf 123708011454617) (lf 16913465468) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956063) (lf 127008828350631) (lf 3359063))) (node (node (node (lf 13221568645) (lf 92369177608216) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 180325276221448) (lf 2023635)) (node (node (lf 96216999387271) (lf 15301640227) (lf 96216999387271) (lf 96216999387271)) (lf 106114751766697) (lf 1761491) (lf 9445881521099197104318)) (node (node (lf 153933305774088) (lf 14362001475) (lf 153933305774088) (lf 153933305774088)) (lf 16845856923) (lf 9298167940976811278492) (lf 3424553)) (node (lf 29139809902597) (lf 1144019871287689398) (lf 136904835899561) (lf 3490145))) (node (node (node (lf 11208302727) (lf 10469269532) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 5436448837) (lf 16577781975)) (node (node (lf 10134659219) (lf 105564391079976) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 188022327492678) (lf 17249050817)) (node (node (lf 119859250946194) (lf 123159664394326) (lf 119859250946194) (lf 119859250946194)) (lf 68723570810925) (lf 9445746397716005126304) (lf 3391797)) (node (lf 8412526040113757855906) (lf 141300197744801) (lf 15906676941) (lf 3309933))) (node (node (node (lf 2751537157) (lf 286750) (lf 2751537157) (lf 2751537157)) (lf 1433647) (lf 1695823) (lf 17114816731)) (node (node (lf 10182728842672787832836) (lf 117659824472116) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 103366241173668) (lf 2039961) (lf 3416479)) (node (node (lf 8117288054694580748428) (lf 15301697636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103915996946589) (lf 1062977070778040516) (lf 3506497)) (node (lf 96218610196615) (lf 1728707) (lf 17114718415) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 13087408144) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 127007486173319) (lf 1153052362329948336)) (node (node (lf 112710479126669) (lf 12214255651) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 5436448785) (lf 1720444884832075838)) (node (node (lf 118209782145159) (lf 139650191573046) (lf 118209782145159) (lf 118209782145159)) (lf 9076653868811560468630) (lf 16980353243) (lf 3359007)) (node (lf 1335331) (lf 34638307647519) (lf 8781695141208057757862) (lf 3490135))) (node (node (node (lf 11074183301) (lf 10201096216) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 745551) (lf 2056371)) (node (node (lf 113261375774854) (lf 876579) (lf 113261375774854) (lf 113261375774854)) (lf 12953460909) (lf 14430134419) (lf 17249067261)) (node (node (lf 10268893321) (lf 15301640259) (lf 10268893321) (lf 10268893321)) (lf 35738222026781) (lf 140202699612375) (lf 3162411)) (node (lf 55528894275589) (lf 1581121) (lf 909419) (lf 3391845))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 7315497029) (lf 16712130793)) (node (node (lf 12013723795) (lf 123156577386536) (lf 12013723795) (lf 12013723795)) (lf 12550856883) (lf 14967038103) (lf 17248821441)) (node (node (lf 51131384569883) (lf 15772336214) (lf 51131384569883) (lf 51131384569883)) (lf 106115557187765) (lf 8634112179769926238370) (lf 3359031)) (node (lf 1368103) (lf 1153027620231151792) (lf 15906480301) (lf 3285391))) (node (node (node (lf 2751668233) (lf 12214255646) (lf 2751668233) (lf 2751668233)) (lf 7449485359) (lf 7449731143) (lf 2072701)) (node (node (lf 10537312403) (lf 12080472116) (lf 10537312403) (lf 10537312403)) (lf 103366241058964) (lf 6241869851) (lf 3547567)) (node (node (lf 8117414157133615890572) (lf 139653278580836) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7084401006900703232156) (lf 1062977070777794724) (lf 3375433)) (node (lf 127004935774343) (lf 6778560517) (lf 140203773452463) (lf 3359103))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (lf 6715398561535624495238) (lf 1026932878448541828) (lf 17248936169)) (node (node (lf 92918464454789) (lf 15301640222) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 16040730831) (lf 14020088513050138345532)) (node (node (lf 99516071190661) (lf 105565330604086) (lf 99516071190661) (lf 99516071190661)) (lf 170427993702438) (lf 16846119067) (lf 3178773)) (node (node (lf 1288063580369010702) (lf 139653412798566) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 35738356244511) (lf 1612349146651181094) (lf 3162443))) (node (node (node (lf 2483101701) (lf 16644177936) (lf 2483101701) (lf 2483101701)) (lf 128104984289445) (lf 5436399685) (lf 1007667)) (node (node (lf 918828891648401540) (lf 1597475) (lf 918828891648401540) (lf 918828891648401540)) (lf 11215908654132681342992) (lf 123709085556881) (lf 141304358756543)) (node (node (lf 963870385950048390) (lf 125357211287616) (lf 963870385950048390) (lf 963870385950048390)) (lf 12819341499) (lf 15101304989) (lf 3309861)) (node (lf 1351843) (lf 140200686117051) (lf 136904835916005) (lf 3293533))) (node (node (node (lf 2617319431) (lf 126454038577176) (lf 2617319431) (lf 2617319431)) (lf 1433763) (lf 1925325) (lf 17114800375)) (node (node (lf 7674566190327676371080) (lf 2031779) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953460881) (lf 1810581) (lf 17249067233)) (node (node (lf 32437673631771) (lf 1597547) (lf 32437673631771) (lf 32437673631771)) (lf 35738221977645) (lf 193520556802128) (lf 3326251)) (node (lf 99517145063557) (lf 1441187619047702576) (lf 2056427) (lf 3359079))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 15906513101) (lf 8389615707)) (node (node (lf 15944596496403) (lf 16644374568) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674136125476) (lf 1843415) (lf 3227907)) (node (node (lf 103914386186381) (lf 126458870415456) (lf 103914386186381) (lf 103914386186381)) (lf 139100906021021) (lf 1603340847750348836) (lf 3522871)) (node (lf 56627600613383) (lf 1597507) (lf 69826438291503) (lf 3506547)))) (node (node (node (node (lf 1106053) (lf 9663963152) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 6912925767) (lf 17248936113)) (node (node (lf 756688309476966532) (lf 2031646) (lf 756688309476966532) (lf 756688309476966532)) (lf 11745419407) (lf 13893165199) (lf 1153060609606910172)) (node (node (lf 12147990677) (lf 123157516910646) (lf 12147990677) (lf 12147990677)) (lf 100617327796375) (lf 53332555816989) (lf 3408153)) (node (node (lf 123705863938193) (lf 16913358972) (lf 123705863938193) (lf 123705863938193)) (lf 69823350956087) (lf 131407277777095) (lf 3293515))) (node (node (node (lf 9463472261) (lf 10200793112) (lf 9463472261) (lf 9463472261)) (lf 1044928033423917192) (lf 1477224662940811272) (lf 1666398938913718322)) (node (node (lf 25840603766799) (lf 14362632278) (lf 25840603766799) (lf 25840603766799)) (lf 106114751783057) (lf 1728595) (lf 9445881521099734106334)) (node (node (lf 18790686740) (lf 16644571200) (lf 18790686740) (lf 18790686740)) (lf 12819325107) (lf 14832738461) (lf 3326247)) (node (lf 1351717) (lf 140200551866551) (lf 136904835915945) (lf 3408225))) (node (node (node (lf 4765048839) (lf 138548666662936) (lf 4765048839) (lf 4765048839)) (lf 1925307) (lf 1794243) (lf 17114783975)) (node (node (lf 7674638256168252833928) (lf 17046986878) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 1761367) (lf 141304224751841)) (node (node (lf 102814874558611) (lf 16913031292) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311917) (lf 193520556802128) (lf 3309873)) (node (lf 125906229502117) (lf 106115691421857) (lf 13429720636300764741676) (lf 3506535))) (node (node (node (lf 1140924421) (lf 15771861020) (lf 1140924421) (lf 1140924421)) (lf 15906349229) (lf 14832738445) (lf 17114833147)) (node (node (lf 29139004497941) (lf 105565196386356) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 16711868569) (lf 3326211)) (node (node (lf 121508719763613) (lf 138553498501216) (lf 121508719763613) (lf 121508719763613)) (lf 106115557073053) (lf 130307766132901) (lf 3408193)) (node (lf 88859811084653856798556166) (lf 811075) (lf 17114718439) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (lf 1333088032240467976) (lf 56630687883271) (lf 1153052362330144976)) (node (node (lf 95117487743109) (lf 11275624488) (lf 95117487743109) (lf 95117487743109)) (lf 16040452239) (lf 1712209) (lf 1153060608667254972)) (node (node (lf 100615582834823) (lf 15772074038) (lf 100615582834823) (lf 100615582834823)) (lf 1107989974220161174) (lf 68725987057693) (lf 3522841)) (node (node (lf 123708011454609) (lf 17047683198) (lf 123708011454609) (lf 123708011454609)) (lf 34638576148511) (lf 131407143297191) (lf 3408215))) (node (node (node (lf 10000375941) (lf 98966247473176) (lf 10000375941) (lf 10000375941)) (lf 385059) (lf 647245) (lf 2023603)) (node (node (lf 113809185431687) (lf 15302156388) (lf 113809185431687) (lf 113809185431687)) (lf 97318390276241) (lf 1794259) (lf 9445881518900173848766)) (node (node (lf 10268893333) (lf 14362894422) (lf 10268893333) (lf 10268893333)) (lf 9224227824150620029082) (lf 140202833862875) (lf 3457321)) (node (lf 55528894308389) (lf 1144019871287689390) (lf 16712016041) (lf 3514795))) (node (node (node (lf 13355786375) (lf 10940022812) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 6241787981) (lf 16577781943)) (node (node (lf 12013707411) (lf 11274838056) (lf 12013707411) (lf 12013707411)) (lf 12282405043) (lf 22951944262) (lf 141304224555201)) (node (node (lf 1286173) (lf 125358687682646) (lf 1286173) (lf 1286173)) (lf 68723570810909) (lf 1859683) (lf 3473717)) (node (lf 8412490009117514285188) (lf 106115557105825) (lf 15906676909) (lf 3342701))) (node (node (node (lf 22541666230281) (lf 1335326) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 5436465223) (lf 17114816699)) (node (node (lf 10182836931262867980292) (lf 123157382692916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 103366241173652) (lf 16711950489) (lf 3449251)) (node (node (lf 8117414157133615939732) (lf 15772450916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971885) (lf 1062977070778040484) (lf 3522881)) (node (lf 127005338443943) (lf 1859779) (lf 17114718383) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 117657408552976) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 127008023044231) (lf 1153052362061512880)) (node (node (lf 112711552868493) (lf 12215148598) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605737) (lf 6510223377) (lf 210015244730430)) (node (node (lf 819738705199775878) (lf 12885450816) (lf 819738705199775878) (lf 819738705199775878)) (lf 1531963) (lf 14832853149) (lf 3440927)) (node (lf 303139) (lf 69823216672815) (lf 9076843046387410583718) (lf 3539287))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 12175328519692063703106) (lf 1859795)) (node (node (lf 1187857) (lf 1925155) (lf 1187857) (lf 1187857)) (lf 11879686289) (lf 14698569875) (lf 141304359002337)) (node (node (lf 10805780617) (lf 15302418532) (lf 10805780617) (lf 10805780617)) (lf 68723839311931) (lf 140202699579599) (lf 3195179)) (node (lf 88255274378863047984037892) (lf 35738356260913) (lf 1007723) (lf 3424613))) (node (node (node (lf 11208417415) (lf 105563585773596) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 7315628109) (lf 17249018089)) (node (node (lf 14161207443) (lf 125355600674856) (lf 14161207443) (lf 14161207443)) (lf 12282388627) (lf 16577650887) (lf 9482770506747171569856)) (node (node (lf 51131384569877) (lf 16644751446) (lf 51131384569877) (lf 51131384569877)) (lf 106115557187741) (lf 1876069) (lf 3408183)) (node (lf 30239724216359) (lf 1153027620231151776) (lf 139104127590573) (lf 3309935))) (node (node (node (lf 84122371432583) (lf 12885426206) (lf 84122371432583) (lf 84122371432583)) (lf 4228243495) (lf 5302181903) (lf 68726792364093)) (node (node (lf 12147925139) (lf 15772057652) (lf 12147925139) (lf 12147925139)) (lf 1499191) (lf 12765696388745191374874) (lf 3383707)) (node (node (lf 1288063580369010702) (lf 15435915366) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 9298023808194401632412) (lf 1892455) (lf 3408201)) (node (lf 100617059360903) (lf 11953940561512599404548) (lf 9372022478413690945710) (lf 3383707))))) (node (node (node (node (node (lf 286727) (lf 3539327) (lf 286727) (lf 286727)) (lf 8486285992611741450374) (lf 1630279) (lf 16040927441)) (node (node (lf 92919001325701) (lf 15435874334) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 14027448463) (lf 1711436585126035516)) (node (node (lf 12147957909) (lf 12214362166) (lf 12147957909) (lf 12147957909)) (lf 170428463505446) (lf 9224371956933029675162) (lf 3277077)) (node (node (lf 88521223381137) (lf 2031723) (lf 88521223381137) (lf 88521223381137)) (lf 69823350956091) (lf 1612345298024710182) (lf 3195211))) (node (node (node (lf 2483200005) (lf 138548129792016) (lf 2483200005) (lf 2483200005)) (lf 792726454291169416) (lf 4765294601) (lf 811091)) (node (node (lf 918828892453732493) (lf 1335363) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751783081) (lf 14027432081) (lf 140204578824415)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 12685107379) (lf 123709890863261) (lf 3211559)) (node (lf 1368227) (lf 106115691372719) (lf 128108608659625) (lf 3342685))) (node (node (node (lf 4764803079) (lf 10201423896) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 1695939) (lf 16712130791)) (node (node (lf 7674638247921714299016) (lf 16912449571) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7084346957107568115856) (lf 1613973) (lf 17249067201)) (node (node (lf 50029859676187) (lf 2031683) (lf 50029859676187) (lf 50029859676187)) (lf 35738221977629) (lf 193520556802128) (lf 3178801)) (node (lf 125906229469349) (lf 175926223028272) (lf 1941613) (lf 3408231))) (node (node (node (lf 22541666164743) (lf 125354795368476) (lf 22541666164743) (lf 22541666164743)) (lf 11611185293) (lf 15906480325) (lf 8389615675)) (node (node (lf 29138736029715) (lf 138549740404776) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136125460) (lf 2040023) (lf 3252619)) (node (node (lf 88521223348365) (lf 15033262176) (lf 88521223348365) (lf 88521223348365)) (lf 106115557138605) (lf 128108474425541) (lf 3277117)) (node (lf 56628540203047) (lf 565315) (lf 69826438094895) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 10939924496) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 5839052807) (lf 17248919785)) (node (node (lf 42333143965709) (lf 16912449566) (lf 42333143965709) (lf 42333143965709)) (lf 16040452263) (lf 16040845519) (lf 1153060609606910140)) (node (node (lf 12147925125) (lf 125356540198966) (lf 12147925125) (lf 12147925125)) (lf 105015642742935) (lf 68725718605853) (lf 3424537)) (node (node (lf 123708011454621) (lf 17046683755) (lf 123708011454621) (lf 123708011454621)) (lf 35738356146207) (lf 131407277777063) (lf 3342667))) (node (node (node (lf 10000343173) (lf 10200834072) (lf 10000343173) (lf 10000343173)) (lf 1044931881915957384) (lf 180324605132808) (lf 2056439)) (node (node (lf 43432789811215) (lf 15033172003) (lf 43432789811215) (lf 43432789811215)) (lf 12953460911) (lf 6107619411) (lf 9445881521099734106302)) (node (node (lf 153933305774088) (lf 138551351017536) (lf 153933305774088) (lf 153933305774088)) (lf 16845889723) (lf 16980353181) (lf 3375401)) (node (lf 29140078370853) (lf 140200551833775) (lf 16712016101) (lf 3440993))) (node (node (node (lf 9597689991) (lf 139648178307096) (lf 9597689991) (lf 9597689991)) (lf 1053944579064430754) (lf 1925339) (lf 17114783959)) (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 188022327492678) (lf 141304224751809)) (node (node (lf 120407060603027) (lf 17046683715) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311901) (lf 15101321377) (lf 3326257)) (node (lf 125906229436549) (lf 106115691323553) (lf 13429788191944845393964) (lf 3539303))) (node (node (node (lf 22541666164741) (lf 16644276252) (lf 22541666164741) (lf 22541666164741)) (lf 15906218125) (lf 15906480269) (lf 16980599003)) (node (node (lf 29138736029701) (lf 12080144436) (lf 29138736029701) (lf 29138736029701)) (lf 103915996995749) (lf 2040033) (lf 3350935)) (node (node (lf 103914386137229) (lf 139653010145376) (lf 103914386137229) (lf 103914386137229)) (lf 139101174472877) (lf 128108474179749) (lf 3440961)) (node (lf 88859811120685952352403462) (lf 1614019) (lf 16040911055) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 105562780467216) (lf 1335431) (lf 1335431)) (lf 1333091880732508168) (lf 127008023109831) (lf 1153052362330144944)) (node (node (lf 112709673787525) (lf 12080021539) (lf 112709673787525) (lf 112709673787525)) (lf 8781505959783715618958) (lf 6510223439) (lf 2089087)) (node (node (lf 118209782161559) (lf 16644489270) (lf 118209782161559) (lf 118209782161559)) (lf 1107986125593821334) (lf 68725718491165) (lf 3244315)) (node (node (lf 1008894837687255184) (lf 139654889193596) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 69823216705591) (lf 9076870068535266394310) (lf 3424599))) (node (node (node (lf 11074117765) (lf 100065759117336) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 745549) (lf 2056419)) (node (node (lf 113811198713999) (lf 15435874339) (lf 113811198713999) (lf 113811198713999)) (lf 11879686313) (lf 1728659) (lf 9408965512754617893054)) (node (node (lf 88520954929289) (lf 15033172035) (lf 88520954929289) (lf 88520954929289)) (lf 1548349) (lf 140202833862871) (lf 3506473)) (node (lf 55528088969221) (lf 1144019871287656622) (lf 1117020816129425576) (lf 3539297))) (node (node (node (lf 10134610055) (lf 92369446043676) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 7315529805) (lf 16577650871)) (node (node (lf 14161191059) (lf 13087604776) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 14967038163) (lf 17249018081)) (node (node (lf 33537051025429) (lf 126458199326806) (lf 33537051025429) (lf 33537051025429)) (lf 68723570745373) (lf 6913040483) (lf 3506485)) (node (lf 8412526037914533249156) (lf 141300197728417) (lf 16980484301) (lf 3211631))) (node (node (node (lf 1677860873) (lf 11274616862) (lf 1677860873) (lf 1677860873)) (lf 4228259887) (lf 7449747535) (lf 16846119099)) (node (node (lf 99516071190675) (lf 125356405981236) (lf 99516071190675) (lf 99516071190675)) (lf 99517749035156) (lf 136354475983000) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 16644866148) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905971869) (lf 1044961022799544484) (lf 3547567)) (node (lf 100616656707719) (lf 1613893) (lf 16040714415) (lf 3506557)))) (node (node (node (node (lf 873787397950718084) (lf 123154966773776) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447402149) (lf 1035945575865442498) (lf 1153051262549885104)) (node (node (lf 95118293049477) (lf 12885426211) (lf 95118293049477) (lf 95118293049477)) (lf 35737416605713) (lf 15101206735) (lf 210015244632126)) (node (node (lf 963853893275631750) (lf 13087801408) (lf 963853893275631750) (lf 963853893275631750)) (lf 4228358203) (lf 139103053766813) (lf 3490079)) (node (lf 319523) (lf 69823216672799) (lf 9076870068535266164902) (lf 3391835))) (node (node (node (lf 7231862348606289805445) (lf 117657945423896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417379) (lf 1695949) (lf 1859763)) (node (node (lf 44533509398543) (lf 1335403) (lf 44533509398543) (lf 44533509398543)) (lf 106114751733905) (lf 1728709) (lf 141304359002305)) (node (node (lf 720660063086346376) (lf 15435874371) (lf 720660063086346376) (lf 720660063086346376)) (lf 33539064504349) (lf 1008928926708973774) (lf 3244331)) (node (lf 99517413531813) (lf 1441187619047702576) (lf 1941739) (lf 3457381))) (node (node (node (lf 13355901063) (lf 10469531676) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 100344827939109294114897932) (lf 140754200477928)) (node (node (lf 12013756563) (lf 126455112319016) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 14430036119) (lf 3162371)) (node (node (lf 103914654638235) (lf 138552827412566) (lf 103914654638235) (lf 103914654638235)) (lf 139101174472891) (lf 1603340847750594628) (lf 3424567)) (node (lf 56628003282983) (lf 9445602264933595480224) (lf 9298226494919463764140) (lf 3342703))) (node (node (node (lf 92918464454791) (lf 1597470) (lf 92918464454791) (lf 92918464454791)) (lf 7449468967) (lf 7449731087) (lf 1711436586065690716)) (node (node (lf 86321931657349) (lf 16644472884) (lf 86321931657349) (lf 86321931657349)) (lf 34638307680295) (lf 14967087323) (lf 3211535)) (node (node (lf 157232243359758) (lf 15772467302) (lf 157232243359758) (lf 157232243359758)) (lf 9298010295745849426076) (lf 61029808365607) (lf 3424585)) (node (lf 127005875364007) (lf 15369609413) (lf 16040960233) (lf 3408255))))) (node (node (node (node (node (lf 286739) (lf 83572547584016) (lf 286739) (lf 286739)) (lf 8486322024707295297670) (lf 5839118407) (lf 16040927409)) (node (node (lf 92919001391241) (lf 876574) (lf 92919001391241) (lf 92919001391241)) (lf 16040468655) (lf 14966972615) (lf 141304224522429)) (node (node (lf 99516339626117) (lf 13087719478) (lf 99516339626117) (lf 99516339626117)) (lf 1396149973036711974) (lf 1810525) (lf 3326229)) (node (node (lf 106113677893785) (lf 2031851) (lf 106113677893785) (lf 106113677893785)) (lf 35738356211759) (lf 1612349146650951718) (lf 3244363))) (node (node (node (lf 4630814725) (lf 139647641436176) (lf 4630814725) (lf 4630814725)) (lf 1044931881915957412) (lf 5436399625) (lf 811059)) (node (node (lf 918828892453707908) (lf 1597603) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318524493969) (lf 15101206673) (lf 140204578693311)) (node (node (lf 153933305774088) (lf 12885778496) (lf 153933305774088) (lf 153933305774088)) (lf 12685107355) (lf 139103322218653) (lf 3227943)) (node (lf 1466531) (lf 140200686117047) (lf 16712016103) (lf 3318163))) (node (node (node (lf 2617368583) (lf 15771828248) (lf 2617368583) (lf 2617368583)) (lf 1925295) (lf 1794255) (lf 16712130775)) (node (node (lf 7674638256168252850316) (lf 16912769148) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 14832672917) (lf 141304358772929)) (node (node (lf 50031738740763) (lf 2031811) (lf 50031738740763) (lf 50031738740763)) (lf 68723839311925) (lf 23623114844) (lf 3211569)) (node (lf 125905424130181) (lf 175926223011888) (lf 68726792429645) (lf 3424615))) (node (node (node (lf 1677795335) (lf 126454307012636) (lf 1677795335) (lf 1677795335)) (lf 15906218149) (lf 13758931085) (lf 8523833435)) (node (node (lf 29139004465171) (lf 139649252048936) (lf 29139004465171) (lf 29139004465171)) (lf 1387137825643986964) (lf 1761433) (lf 3260675)) (node (node (lf 121506840682645) (lf 15772418144) (lf 121506840682645) (lf 121506840682645)) (lf 106115557138589) (lf 130307497681093) (lf 3350935)) (node (lf 56628540137479) (lf 581699) (lf 13503516619794991923246) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 92368640737296) (lf 1335429) (lf 1335429)) (lf 1333091880732508196) (lf 56630687948871) (lf 15906709713)) (node (node (lf 24740957888517) (lf 17046683678) (lf 24740957888517) (lf 24740957888517)) (lf 12819226767) (lf 14966972559) (lf 1153060609606779068)) (node (node (lf 6641530511650192507012) (lf 126456051843126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855784546461073558) (lf 68725987057741) (lf 3473689)) (node (node (lf 106113677861009) (lf 17047576702) (lf 106113677861009) (lf 106113677861009)) (lf 69823350956079) (lf 128108608413863) (lf 3391821))) (node (node (node (lf 11074084997) (lf 10939990040) (lf 11074084997) (lf 11074084997)) (lf 1044931881915941000) (lf 180325276237832) (lf 2023651)) (node (node (lf 9961593105863934074886) (lf 15033720928) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702673) (lf 5839151123) (lf 9445881521099733975230)) (node (node (lf 18790686728) (lf 139650862661696) (lf 18790686728) (lf 18790686728)) (lf 12550824091) (lf 139103053652125) (lf 3408169)) (node (lf 55528357437477) (lf 864796144299327662) (lf 15638241449) (lf 3473761))) (node (node (node (lf 10134560903) (lf 10469228572) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 1053962173398220994) (lf 17114783927)) (node (node (lf 1812111379) (lf 100066832859176) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 22951944274) (lf 17249050849)) (node (node (lf 119859250954395) (lf 17047249022) (lf 119859250954395) (lf 119859250954395)) (lf 33538661785629) (lf 17248821457) (lf 3375413)) (node (lf 6641602578041397330052) (lf 141300197744817) (lf 16980484325) (lf 3178861))) (node (node (node (lf 1677795333) (lf 139648446742556) (lf 1677795333) (lf 1677795333)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 16980598971)) (node (node (lf 29139004465157) (lf 13087703092) (lf 29139004465157) (lf 29139004465157)) (lf 103915996881045) (lf 1843353) (lf 3375365)) (node (node (lf 6936696433977169445004) (lf 126459138850916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472861) (lf 130307497435301) (lf 3473729)) (node (lf 100617059377319) (lf 1630403) (lf 16040911023) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 9664225296) (lf 1597575) (lf 1597575)) (lf 1333091880732491784) (lf 118211393151111) (lf 1071986469257216176)) (node (node (lf 95118293082253) (lf 12080930868) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 6510223437) (lf 210015244730478)) (node (node (lf 118209782145171) (lf 138550679928886) (lf 118209782145171) (lf 118209782145171)) (lf 1107989974220062870) (lf 12839492372788972978204) (lf 3277083)) (node (lf 1008911880453062808) (lf 69823216705567) (lf 9076870068535266394278) (lf 3473751))) (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (lf 483363) (lf 647235) (lf 2056403)) (node (node (lf 113811198697607) (lf 15436374118) (lf 113811198697607) (lf 113811198697607)) (lf 106114751766673) (lf 14698602707) (lf 141304359002361)) (node (node (lf 10805780631) (lf 15033983072) (lf 10805780631) (lf 10805780631)) (lf 35738222026805) (lf 140202833862863) (lf 3522857)) (node (lf 55528894341157) (lf 1144019321196298414) (lf 893035) (lf 3375461))) (node (node (node (lf 11208351879) (lf 98966515908636) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 6241755205) (lf 17249018103)) (node (node (lf 10403111059) (lf 117659019165736) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 14967038151) (lf 17249018049)) (node (node (lf 51129237069845) (lf 14362173526) (lf 51129237069845) (lf 51129237069845)) (lf 95509714816837451367415836) (lf 15504023779) (lf 3522869)) (node (lf 8412526040113556504708) (lf 869299194305052832) (lf 16980484269) (lf 3244399))) (node (node (node (lf 2751602697) (lf 12080021534) (lf 2751602697) (lf 2751602697)) (lf 3288719375) (lf 5436465167) (lf 9372081034554964132026)) (node (node (lf 99516339626131) (lf 126455917625396) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 1794139) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 138553766936676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905906333) (lf 1062975421309026468) (lf 3178821)) (node (lf 127005875314855) (lf 6778626117) (lf 140203773452495) (lf 3539325)))) (node (node (node (node (lf 1089541) (lf 125353990062096) (lf 1089541) (lf 1089541)) (lf 128104984289447) (lf 963883583311200390) (lf 1007715)) (node (node (lf 112711552966797) (lf 12886237248) (lf 112711552966797) (lf 112711552966797)) (lf 35737416572945) (lf 14027448465) (lf 1720444884832075838)) (node (node (lf 963870386017198226) (lf 117660629778496) (lf 963870386017198226) (lf 963870386017198226)) (lf 4094124083) (lf 15101305037) (lf 3522847)) (node (lf 417827) (lf 69823216607263) (lf 9076870067985174806694) (lf 3178845))) (node (node (node (lf 1105927) (lf 123155503644696) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 1679555) (lf 1728691)) (node (node (lf 44533509398537) (lf 1925283) (lf 44533509398537) (lf 44533509398537)) (lf 12953460905) (lf 1728661) (lf 17249067257)) (node (node (lf 1269787) (lf 15436636262) (lf 1269787) (lf 1269787)) (lf 68723570860085) (lf 1144037465621479630) (lf 3260715)) (node (lf 95119098552453) (lf 1441187619047702576) (lf 1958123) (lf 3506533))) (node (node (node (lf 13356032135) (lf 13087506460) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 14027432133) (lf 2056315)) (node (node (lf 7748434236364146507923) (lf 11275165736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 122609976533143) (lf 3187075)) (node (node (lf 121506840682651) (lf 139652339056726) (lf 121506840682651) (lf 121506840682651)) (lf 103916399665309) (lf 1603340847750594596) (lf 3473719)) (node (lf 30239321546759) (lf 1153027620231053472) (lf 1957999) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 14362001438) (lf 92919001325703) (lf 92919001325703)) (lf 7449600047) (lf 14027448519) (lf 1711436586065690684)) (node (node (lf 99516339658901) (lf 138550545711156) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973036711974) (lf 14832853147) (lf 3293455)) (node (node (lf 157234323775514) (lf 16644882534) (lf 157234323775514) (lf 157234323775514)) (lf 1564735) (lf 61029808136231) (lf 3457353)) (node (lf 127005338427527) (lf 13758931077) (lf 17248936173) (lf 3441023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13324cbc3890781 0x103c26649998816 0x2676296886c9337 0x267e19a83450d22) (w 0xc3e1878633062d 0xc5e38687e70f59 0xdc417c49a18a8e 0xc4a0e4c1070392)) (q (w 0x70c17c49a385a6 0x198434d4107820e 0x9324d3c39d134b 0x1a6a1d1c3a30752) (w 0x1fc43dc49a98c42 0x1bec3c884d28f73 0x4bc4d6c7091357 0x26c623380a2935f))) (q (q (w 0x1de44d9c7fb0f21 0x26d6205842d09a6 0x1d842c286270605 0x1e6437a86f70f92) (w 0x78437ac4d30f2e 0x1d624dcc40b136f 0x26f638489bb8ff6 0x26fe164812b0602)) (q (w 0x1eac4e0c7f10fdd 0x143c2a3867d1387 0x76c17f49c58b8e 0x1cf40dd82390736) (w 0x1b8c36f86e50e42 0x165a390c0090dba 0x3124e3c6330c7a 0x2ce22780a70166)))) (q (q (q (w 0x5c40bc832702a1 0x133c4d987089393 0x1a6c31183009397 0x1bdc3ff8761139b) (w 0x273e3ca87990de6 0xc024e8c629099d 0x19ac34549d38592 0x275e3fd87f893ab)) (q (w 0x1a0434d89d98fda 0x3ac17249db8cc2 0x277e314834513bb 0x1a3a4f0c62d0d15) (w 0x1daa4f1c66b0d7a 0x1adc49649e58fe2 0x1b3449749e78d82 0x1e124f3c9e7132a))) (q (q (w 0x10ec37e89e98fd6 0x27b6335868e93d7 0x1fe44f7c7fb0f51 0x24aa4f9c54913e3) (w 0x279c4c889930d7a 0x1f243ef879693cf 0x27de4dd874e93eb 0x13344f7c9ef0f21)) (q (w 0x1ec63d987b093f3 0x27f62a489fb8ee2 0x27943a849ff8786 0x280e31086969403) (w 0x1eaa502c6f71005 0x19ac3464a078fe2 0x282e1c5869a9413 0x27b2506c7fb0ed1))))) (q (q (q (q (w 0x26ec3b44a0f8d76 0x284e1e282ff1423 0x215a50ac1bd0499 0x18cc1794857820a) (w 0x2866158824c942f 0xbfa50dc2bf07c1 0x191c4af4a1d8eb2 0x41447e4a1f8c86)) (q (w 0x288e2e786929443 0xf12512c6390d19 0x1e9c3c54a279422 0x28a611c843b0e82) (w 0x28ae2df85f30499 0x28b607d82d705e5 0x1852517c0fb0039 0x1a3a518c5cf0be6))) (q (q (w 0xcd43474a3386d2 0x8e43768742946b 0x28de32783128e87 0xc4a51cc9a90999) (w 0x189c2b04a3b85b6 0x28fe1ba868e947b 0x215a520c66f0499 0x97412648578202)) (q (w 0x29163f887509487 0x251e46189470039 0x291e29785d50d25 0x29260fb86530b39) (w 0x292e085837505e5 0x1fe2526c3ab0499 0x1adc32e4a4f941a 0x6941154a518c86)))) (q (q (q (w 0x17143494a538346 0x295e3fd87c294ab 0x199c34d4a598f6e 0x29762e7861294b7) (w 0x297e318863f0629 0x8e2530c64f0629 0x148450747418e82 0x29960fc822c94c7)) (q (w 0x1412533c4890bf5 0x1872282c4bb029a 0x133a534c5d7056a 0x1e443fc8a6b9352) (w 0x21f400e4a6d8df6 0x195418a487d90e6 0x29c6133861494df 0x29ce0c3836f07c1))) (q (q (w 0xc0a53aca110781 0x1fca53bc6fb0eb2 0x43451747f38fce 0x29e62898680945f) (w 0x19fa53dc5070d01 0x177430b49d993b2 0x29fe1c582fe94fb 0xf5a540c7690781)) (q (w 0xbfa541c2890506 0x1fba542c38b14ea 0x2a1e1e089e593ca 0x2a2639887e70ed9) (w 0x1f52545c6750c81 0x27a62f3843b13d2 0x1e6451c4a8d871e 0x1d8437986f70ffe)))))) (q (q (q (q (q (w 0x28e61c582ff0eba 0x1ffc547c7e70f29 0x282c549c4cd1523 0x28e651c86230c52) (w 0x20aa54ac3910789 0x1f9c3be4a978722 0x10bc54cc7ad0efb 0x1aaa54ec5491537)) (q (w 0x1f9c3ae4a9f8cd6 0xbfc550c7ff0ebb 0x1f943714aa38d36 0x932552c0090e7a) (w 0x1f9c3984aa786e6 0x2aa628384c88e63 0xbcc553c361154d 0x1ffc54b89a49557))) (q (q (w 0x1bcc3ca84d2952f 0x20f42028a97155b 0x2abe2e2867e952f 0x1b2441b8a971095) (w 0x1914272865d0dae 0x270c3404a978b1e 0x19fa558c54b1387 0x285417a4ab38fda)) (q (w 0x2ad616482e2942b 0xbd255bc61f0abd 0x1afc4264ab985a6 0x163c322865d152e) (w 0x2aee16a824c952f 0xbfa55ec38b0789 0xddc1264abf8592 0x6cc2b04ac186c6)))) (q (q (q (w 0x2b164f8869a9587 0x1baa563c3910a92 0xb5c06f46eb8dda 0x2b2607b801c8ddb) (w 0x150a565c2d90c81 0x2b364d388030f62 0x1e62567c7ab0a8d 0x2b4e3b08ad18f66)) (q (w 0x93256ac1b3041d 0x19b43204ad785b2 0x19841ce8aa295b3 0x281e503875095b7) (w 0xf0256ec3a107b5 0x2b862a38adf93f6 0xf724fcc9f90a8d 0x2a1c3404ae3866a))) (q (q (w 0x280650083c0950f 0x17642274ae585ca 0xfbc30d861508fe 0x270e4e1854695cf) (w 0x2ba630d82610c25 0x134c575c9ef0a8d 0x2bbe56984d295db 0x1972578c6710a79)) (q (w 0x2bd62c78af38c8a 0x2bde3098ae90bb9 0xc0a57cc6730499 0xb242698afb95a6) (w 0x2bfe03c89ae95fb 0x2332580c40511a2 0x1ecc3c04b0395fe 0x1c4e37c87128f03))))) (q (q (q (q (w 0x22582c5c50c29 0x2872371c6e50dc6 0x1c2c09846e58df6 0xa2414183d8943b) (w 0x2c262548612960f 0x1772585c9a10261 0x2c3630a861b08c6 0x4ba587c4930c35)) (q (w 0x12dc5454b1180e6 0x2c4e03c842c9517 0x185a58ac7430fb9 0x2c662498b178b8a) (w 0x215258dc4930c2d 0x2b5c1894b1d80f2 0xbc258fc1a503fa 0x1be439b4b2185a6))) (q (q (w 0x1d8e37c87628e6f 0x41c591c2d70039 0x7cc126410785e6 0x2c9e36b88d0964b) (w 0x8e237cc6f90ead 0x1cf411c4757954a 0x2a9630f855c8e7b 0x9323c3c7870875)) (q (w 0xd7c1264b2986b2 0x41e0838b2b86e2 0xbe417981c31645 0x2cb64f286849647) (w 0x170c31c83291429 0x2cbe24d8826942b 0x2cc635f86c91329 0x2cce3a887f10e15)))) (q (q (q (w 0xbca59ac7b90e5d 0x98c1794b378072 0xe2c5138a7e9673 0x1dfe3ef877e94ff) (w 0x37416f4b3b8e1e 0x2cf63118a0a81bb 0xf1259fc09102f1 0x1d44074b418eda)) (q (w 0x176c2b94b4380f2 0x2d1e311869a968b 0x225a4c9bd025d 0xc1236ec6df0dba) (w 0xe456446df873a 0xb4c5958b2105e6 0x2d2e06d86409593 0x1c3c5a6c7df0e65))) (q (q (w 0x2bee57d84d0969f 0x170c57c4b518592 0x6940fe8ac895f3 0x69408382029593) (w 0x2d4e56d887e820f 0x1db4386c7e70e19 0xf145abc12b16ab 0x2d6e1c4830496b3)) (q (w 0x257a5aec66b0d59 0xfbc20f4b5f89a6 0x2c525b1c4e516c3 0x1a6c13f85e7070a) (w 0x2ccc1734b158d2e 0x4c25b3c13116cb 0x2dae0768b6980de 0xf1c506ca0d0f21))))))) (q (q (q (q (q (q (w 0x186c23f841e96db 0x26ac3d44b6f87de 0xc0a5b9c54916e3 0x56c2a34b758592) (w 0x13241fa842a96ef 0x23ac57e891e8857 0x19e45984b799206 0x80c1698aaa96f7)) (q (w 0x1b2457a4aab834a 0x1324018801c96fb 0xbd4117863f05ae 0x28bc59181bd04be) (w 0x70c25a801c96ff 0x2aec51782f50c82 0x1124083853116fe 0x139420f843d088e))) (q (q (w 0x7dc0f98b23142a 0x28bc2c8858f0c8a 0x41e1f781a500be 0xca432084ab13f1) (w 0x21541318513049a 0xb4c5648ab905e6 0x191420283ef0406 0x23842c8805f034a)) (q (w 0x1ffc5058b269577 0x133433087950de6 0x190435a84ab11ce 0x2d6c43a4ac9880a) (w 0x134c3cc86f70ec2 0x2b2433b86c111a2 0x233c47088e5080a 0x1ffc4d388748def)))) (q (q (q (w 0x239c26987950de6 0x101437b86390d6a 0x107c243844711ca 0x1bce46b88cf07de) (w 0x2baa37bc7a90a8d 0x1bca3cac4d30a0e 0x2aec122828903fa 0x76432284e511ae)) (q (w 0x17c51785910b26 0x239457a83ef034a 0x1bce5be8541020e 0x2aee26886290605) (w 0x29f4564c4010ae9 0x28bc17a82d7003a 0xfbc20f847f087a 0x740e68a7c95d7))) (q (q (w 0x10f432084b514fb 0xbb41f7841f08fe 0x8ec123828315d6 0x163c2c9859116fa) (w 0x2bae32281a500be 0x2aea591c62909a1 0x4ba55dc7590f22 0x2dfe3848b2780f2)) (q (w 0x197457586bf0ced 0x9145be858f0c8a 0x91c1f7841f088e 0x29f2575c4e500be) (w 0x163c17982f905ae 0x2df40d28a2f0b26 0x10f457582830476 0xfbc272841f08fe))))) (q (q (q (q (w 0x4ba53ec05f048e 0x2e061e38aeb96aa 0x2bfc48f8b8380f2 0x7342ee8617052e) (w 0xca432084b5003a 0x112423f824d06b2 0x139419a841f087a 0xb4c55c82f304c6)) (q (w 0x41c3798a7d0406 0x191420283ef145e 0x163c02f81a50a82 0x2df454b85910b26) (w 0x107e28986f6820f 0x2c622c8c0ed0261 0xf1c2a4867f052e 0x1bce3b487a90fda))) (q (q (w 0x245a53ec1b30425 0x2d8258cc95d15fa 0x2bf45a94b8580be 0x2df42728b190592) (w 0x1bca5a9c40503b2 0x1b5c5bc83471356 0x2c643308b531212 0x163c0ec840509ca)) (q (w 0x1bce0838b7d0b26 0x31a58cc40509a5 0x188c3404b53812e 0x1d443f782e516f3) (w 0xa2c05c46f18de2 0x1fbe2728b848ea3 0x2e1637986bf1231 0xf1c33f8297162d)))) (q (q (q (w 0x2aec37d87690fda 0x1afc4af8b510c42 0x10143f7847f082a 0x1bcc2c9858f03b2) (w 0x2572379c347170a 0x101437984e515fa 0x1bce5c28b7d03b2 0x1fbe0ec840515f9)) (q (w 0x1fbc55dc4e5123d 0x1bce36b8b850de6 0x247a3f7cb3b025d 0x7dc36b8a971602) (w 0x2bfa580c4e50de6 0x7dc4728a97080a 0x13945be895d0de6 0x2cee0bb884e962f))) (q (q (w 0x21fc5a8c3911349 0x1e443fc8b5f09a6 0x2bfc4af47f9880a 0x171433f866111ce) (w 0x1fb41e382970c2e 0x10143fc86fb0ed2 0xd1c0fb85930b1e 0x1e409846fb88fe)) (q (w 0x2a5c20a86fa8ff3 0x29f237dcb170de6 0x1c2c0954b1780f2 0x1bee35f86fa96bf) (w 0x2df625a82db0c81 0x101437d8b0311e1 0x1bee20a8107152e 0x1bec58086d711d5)))))) (q (q (q (q (q (w 0x1afc48046fb820e 0x23a436b88eb1472 0x1bec0fb86f311e2 0x1054083840503b2) (w 0x240c0fb88d0820f 0x1914083865c8de7 0x13c402f8b630b1e 0x163e3fd872c820f)) (q (w 0x21c06446fb8eb2 0x2a5e364861a8eb3 0x270a500ca0105c5 0xcbc3204b0186a6) (w 0x125c2a14b038662 0x2e1614f83c696c7 0x2e1e1838ad309a1 0xdea594c3651651))) (q (q (w 0xb043ac4b8984c6 0x2e2e276896a8eb3 0xc125c6c9f705c9 0x25b25c7c3c51422) (w 0x2e4e0838b9189da 0x1ccc3ef870f025d 0x2e4a5cac2150e67 0xf1a57acaf50d7e)) (q (w 0xd341e34b9396ae 0x2e663fd87b6972f 0x157a5cdc3910d35 0x2e7e1738b9d8c4e) (w 0x2e8630d84630c29 0x4c25a4cb490609 0x1e410a4ba3969e 0x160430f869e974b)))) (q (q (q (w 0x6400a811c974f 0x2eae20584d29753 0x2eb626886250b01 0xf7c1ed82ab1651) (w 0xf8415b83a2975f 0x9741784bb187b6 0x2ece130868d0c72 0x1c245dac0e10251)) (q (w 0x50c0a28a28976f 0x2eee3f387fe9773 0x1972502ca051349 0x2ef632285a70daa) (w 0x2efe11d823f0765 0x19142d185570b35 0x34005811c9783 0xb5c169811e9787))) (q (q (w 0x7540e9826305e6 0x1eea5e2cbc31752 0x1fce33f87bb8fe6 0x8425e3c32306f5) (w 0x2cdc59042118e6e 0x45c4a34b3785a6 0xf8412e82f89793 0xd6c1b5824c9797)) (q (w 0xb540e982f0979b 0x6341f04bcf847e 0x17402f831497a3 0x34401c894697a7) (w 0x2f5616982f31642 0x2f5e2f085e31451 0x28ba5ecc6250b09 0x155c2cb4a2f87de))))) (q (q (q (q (w 0x1e5c591830697b7 0x188c1834bdd8ebe 0x2f8615683de97bf 0xf7c1f083a51799) (w 0x9345e68adc97c7 0x2b765f182b9055a 0xbd25eec39d17b9 0x1ecc3df4be5820a)) (q (w 0x2fa62e2868c97cf 0x160434f8bbb0f8d 0x2fae3cb84cc9777 0x1f0a3e4c7df0f91) (w 0x2ac3ab458f8b1e 0x6040a181410152 0x10142cf40a982fe 0x1ab42c683108157))) (q (q (w 0x1f7c3de458d874e 0xbcc1918b888f7b 0x41417947c385ea 0x2e2614183de8fbf) (w 0x9325f6c63905e5 0xf841d083a50572 0x10142cd4bef87b6 0x7f41884bf183b2)) (q (w 0x2fd61d0824c97e7 0xc425fbc5210d25 0x15825fcc64f074e 0xbc17c4bfb87ea) (w 0x173c3464bfd805a 0x1e465cc879097ff 0x166a521c2851485 0xb545214b9980a6)))) (q (q (q (w 0x30061f082f305f2 0x167c601c6350d59 0x18f41784c058c96 0x302631e82f4980f) (w 0x29a143c2870d59 0x1bac004446d88da 0x302e32585968dd7 0x2ca2606c0770861)) (q (w 0x2e241884c0f855a 0x80418a4b89874a 0xf7c1d28b289823 0xc8c1d94c1387c2) (w 0x17cc2f58204982b 0x305e32786ad0622 0xdea526c3ad1499 0x73417a4c19848a))) (q (q (w 0x307614683109837 0x193c33583ad0d5a 0x268c1448314983f 0x293c34e4c2185a6) (w 0x30962aa85829847 0x30525f9c65317e5 0xbd260ac9a31842 0x2c0914b399672)) (q (w 0x1dd43b94c27801a 0x30a640283c30ee7 0x1612615ca4d1345 0x133a616c40b0aaa) (w 0xbca617cb9b1522 0x30aa618c2d3182a 0x99c3494c2b8c9e 0xe9c32789a29867)))))))) (q (q (q (q (q (q (q (w 0xb4c60f8aa6986b 0x30e657c86ac986f 0x1c423ccca050f31 0x3543204a0597ce) (w 0x484009811e81ab 0x48602d8310823f 0x2f923e3c7e70f8d 0x9323f3c1a3034e)) (q (w 0x25fa5f3c36d06ba 0x9141be4c3b8b3e 0x18e4356437d8476 0x30fe2ab8594987b) (w 0x269238fc7750e3d 0x198434c477593b2 0x245c1a6885893b3 0x1abc2f98af89883))) (q (q (w 0xd344334c438d66 0x303c5f74c459302 0xae41f04c0f9826 0x18d42bb4c1386ca) (w 0x16f43464c478d16 0xf6c1798c010c72 0x18b43594c0186d2 0xb5c09146b18d62)) (q (w 0x9940e9412385a6 0xdc4d846b3806a 0x1d4602b87509363 0xb7a359c1a30d65) (w 0x170c33b42df834e 0x17ee2df85fa8cef 0x108220ec3ef0839 0xfcc2ac442187de)))) (q (q (q (w 0x100e1f684028ab3 0x81a101c1a50405 0x6941024207834a 0x17762de85dc840b) (w 0x73a0e9c1a303a5 0x68c0ea41cf8346 0x75e0d181d683ab 0x299a0e8c1a303a1)) (q (w 0x19244d14a678b7e 0x37619780dc9347 0x290a197c6490cb9 0x16dc2e64a438346) (w 0x172e2db85ca8b9b 0x7b20f4c19d03d1 0x6740f541ed833a 0xfee1f283fa83d7))) (q (q (w 0x179a2f4c5b90bd1 0x66c0dd45e78b72 0x2ece1b98bb28377 0x2b9a58fc653163d) (w 0x9245e74ae78482 0x2c062898b00979f 0x2f5a2c6c64f0b19 0x5c0594bd78b72)) (q (w 0x1c860cd87208167 0x22374c6e90011 0x1b9c00446e18dc2 0xa637780288013) (w 0x8e2373c7390471 0x1cfc11c46ef8e76 0x1ce63c1843a8473 0x10ea39dc7850875))))) (q (q (q (q (w 0x1e2c21d473f8f12 0x10ee3c6843a8f07 0x13ea22ec78f08b9 0x1f8431544fb8f3a) (w 0x18ae3f1862a8f0b 0x117238cc7fb0e31 0x1fc427d445d8fe2 0x1e163f8878489f7)) (q (w 0x1c72388c7b30e21 0x1fa4373471d8f66 0x1ce63f487388dcf 0x1bba370c7eb0dc1) (w 0x1fac39d46ef8fd6 0x1c9e3f287268e77 0x8e2004c7d90011 0x1f6439f42398fb2))) (q (q (w 0x1bfe3d386fe8e7f 0x1ba23c4c7a70f45 0x1e9c3c146e98f4e 0x1c063b387008f07) (w 0x1c1a395c7670e55 0x1d9c3a647078ece 0x1116222801c8e9b 0x721f8c3f10039)) (q (w 0x228c00e43ed87da 0x1e2e4a1801c8ecf 0x721f1c3e30039 0xfcc00e43ef87de) (w 0x10fe21f801c87e7 0x72225c44b0039 0x24ec00e478d91aa 0x1e7648e801c8f1f)))) (q (q (q (w 0x723d1c94b0039 0x24cc00e47a7929e 0x1f66483801c8f67 0x723f0c93f0039) (w 0x24dc00e47e39076 0x1fa6477801c8fcb 0x723f5c8190039 0x6c227401d90be)) (q (w 0x1fc6453844e8037 0x113a008c011089d 0x22fc3f84017802e 0x15660d48558889f) (w 0x1d9a06ec1a701b9 0x22f43c547678332 0xf8e45283e28f17 0x1e321f9c1a907e5))) (q (q (w 0x22cc3c7478d9126 0x1e7644f879c8f1f 0x1e9a3d1c8c70f45 0x22ac3d947a79196) (w 0x1f6644d87d88f67 0x1f8a3f0c8b70fc1 0x22bc3f247e3905e 0x1fa644b87e88fcb)) (q (w 0x723f5c80d0fd5 0x2c7c187401d90a6 0x2ce00580b28fe3 0xef23fdc1b3173d) (w 0x20361c489d31422 0xb8a2b1c1b30ac5 0x1d5a40cc1b3147a 0x74a41dc2cd0596)))))) (q (q (q (q (q (w 0x217e17a8b39005e 0x206652287b91031 0x4400b801b128d 0x4444a348a3930e) (w 0x2e7417148a58226 0x22f61c48300914f 0x7dc45fc6530b35 0x20143b1830091ab)) (q (w 0x1744250861291df 0x2476135868e920f 0x19cc59c837b05e5 0xb5c17a49338c72) (w 0x28da49dc1c5126f 0x1164514493f949a 0x157c2b085b704aa 0x250e20588f688b3))) (q (q (w 0x2a7c3578291075d 0x1034371494b8cd6 0x253e26784d3095e 0xfdc046849908b9) (w 0x2462046c5c70a2a 0x22f222ec3910712 0x70c17a44998592 0xfc258fc2d30a2b)) (q (w 0x203252fca5f03ea 0x2e344e9480d868a 0x165a5c6c3890592 0x1a4a5cec5eb03ee) (w 0xea41ef4b9f8a5a 0xaac15b8bf49893 0xf7a5fac3e107b6 0x14b43474c4b874a)))) (q (q (q (w 0x313e1fa84c8989b 0xf1a628c4930195 0xa3c0604c53866a 0xe41784c55850a) (w 0x2f3e5e782d518af 0xf6c5d98285049a 0x158262ccc0107c2 0x9845204c5b8356)) (q (w 0x1d5a130c6930d1e 0x1aba3abc1dd03c6 0xda462c4a418cd6 0xe413381d298b3) (w 0x1a3c31c82f105e6 0x2f3c1794c5d8d26 0xaac1264bcf85aa 0x199c34b4c5f856e))) (q (q (w 0x318e074813098c3 0x208a632c1e11849 0x319e461898718be 0x2f52634c713025d) (w 0x1943754c6b8232 0x27c42a34c6d80da 0x1d0c167830098df 0x85c10a81af03b6)) (q (w 0x31ce168830098e3 0x31b66398c6d18e1 0x228a638c64d1481 0x31c42468c758a72) (w 0xc0263bc64d16ba 0x6ac17b4c798c52 0x19bc3474c7b81c2 0xd5c11c876498fb))))) (q (q (q (q (w 0x4c463d82168473 0x1c121abc7310e1a 0x142c2a340098012 0x1d9623380a68e0b) (w 0x1a7263dc1e10b09 0x31b421d4c7f873a 0x32061ce888a98db 0x1a3a641c07918d1)) (q (w 0x282463b8c8588d2 0x14644514c878cd6 0x19ac504868f08d2 0x322e1c8888a9913) (w 0x1a5a646c0e30dd1 0x6c3ce48019002 0x1e9a647c011002e 0x32464c78011002e))) (q (q (w 0x302649c6bd1481 0xe5c34d4c95812e 0x6842af88b0872f 0x275c3844c978336) (w 0x5fa64dc69b1933 0x273264ec8050e3e 0x1ed43d4876313ae 0x16ec33f8988939b)) (q (w 0xdc2014c9f8b6e 0x42c0bc84c908ce 0x199633286809943 0x193435a43418682) (w 0x2f2608c8bc89947 0x329613a82790d31 0x1732653c6bd1411 0x9542db87390f9e)))) (q (q (q (w 0x9cc5ef8ca49953 0x1b9c3a24bdf84ea 0x1732656c2a31957 0xb4c17945cd84aa) (w 0x32c635c8a9e995f 0x32ce1f383e51625 0x2a9a638c6b918e1 0x32d60d285bf051a)) (q (w 0xe9c1ec83651885 0x1d3421d4cb78d8a 0x9d413983049973 0x6740cd82129977) (w 0x32fe1298684997b 0xcec3324cc18b92 0x1144552867c8ccb 0x240794aa58b8e))) (q (q (w 0x330e0d582f88013 0x309613c82731849 0x32ba662c0090ff1 0x1b8c3a44cc786d2) (w 0x33262f5861a8e93 0x1e1a665c0790425 0xda45904ccd892a 0x1e840718516999f)) (q (w 0x33463c3873f0dc6 0x334e17b86390d1d 0x16dc2e687430fa5 0x16ec2dc86968b9b) (w 0xe14334869a8fa7 0x9d413b818099ab 0x116e22d855c99af 0x132266cc5eb0d61))))))) (q (q (q (q (q (q (w 0x17143454cdb8962 0x337e03c842e99bb 0x33862a484750d2d 0x338e2e482530cfd) (w 0x10ba672c3850781 0xec1f64ce7892a 0xcec1c183c099d3 0x9d413b817a99d7)) (q (w 0x172455b8ce282f7 0x33be2eb81d299db 0x32fa678c065025d 0x4343d14cbf84aa) (w 0x4c45a7821699e7 0x33de30f8ce099eb 0x4c410b80e11985 0x12c408584c89987))) (q (q (w 0x33ee1bf869a99f3 0x330a674c1a319d1 0x323a661c7130e6e 0x1f5c2f34c8f9252) (w 0x33fe334869899fb 0x2822680c5f1153d 0x34161b98d038bae 0x27b2683cbcf0499)) (q (w 0x1f442e54d098d72 0x1f742f347d18f06 0x343618b812e9a17 0x17cc5534d0f8a8e) (w 0x339619d8ce49a23 0x344e14c829b0e81 0x34562f781fd0b2d 0x310a68bc6b91a09)))) (q (q (q (w 0x193c1d38cb70572 0x5c3d94cb78d8a 0x34664ac801b0022 0x31268dc3a507b1) (w 0x544009808b0172 0x97421e84411046 0x124c24d823b047e 0x10c40bb81d30806)) (q (w 0xbe43f786b30076 0x33e41fa8209024a 0x144c436810b00f2 0x10c268ec95b0a0e) (w 0x33aa54cc5491532 0xa6c514888b15d6 0x25144c282711182 0x347c24a8a989a3f))) (q (q (w 0xfd4284850f1256 0x144c436807919f2 0x339268fc95b0a0e 0x275c34d4d218ee6) (w 0x347c5c04d238ed2 0x1e468e83351656 0x261c461851310da 0x320c3da4d1d9256)) (q (w 0x151a692c54b1a3f 0x2a2410a4d1f9a3e 0x347468f4d27878a 0x76c1c38d269a3b) (w 0x282c63488049a53 0x18d435a4c6980f2 0x34b61a6886c9a57 0x330a697c7730781))))) (q (q (q (q (w 0x1382629c77318a6 0x2a6c2a54cc38962 0xe3c1a487409537 0x34c61e283c7070a) (w 0x29345ae8d11190d 0x261c46186b91a0a 0xf02688c6551322 0x145c19c8d339a46)) (q (w 0x28a43cf83850cd2 0xc8411c4d358e72 0x1db40bf83c102b2 0x1c2438683910e32) (w 0x2614460812f1116 0x1c4c5da8cda8643 0x152454c87b507ea 0xa6414d8320976b))) (q (q (w 0x24ac03c8d111326 0x2bac698432185c2 0x1ce43c1879f0a2e 0xe445a04d3180f2) (w 0x21b41ba888b06ae 0x26144608d310a16 0x125403c8991128a 0x314c3da854908a6)) (q (w 0x264c16980790642 0x28a2190c92b1a22 0xc8468f435799aa 0xc8668e895b122a) (w 0x1a2a5a0caa71a0d 0x228c2ea861908c2 0x1ab429c853b050a 0x34145a085f3153e)))) (q (q (q (w 0x230c326866b0d72 0xf025a0c991130e 0x34d266ac70d0eda 0xc02683c29b0532) (w 0x20145258763058e 0x341c2858a5b10da 0x26444a289851182 0x8245a089930716)) (q (w 0x26ec3988c6c9a0f 0x20143b4876d14b6 0x12546838c53078a 0x23042838bb508a6) (w 0x1e44ba8945130a 0x2d044c9892b0716 0x3a43744c6d8412 0x282c33482391a26))) (q (q (w 0x33c409882990536 0x314c4eb83c118e6 0x1ea43b987630e26 0xe2c63685470f6a) (w 0x1e41908b411326 0x2614460820905c2 0x3474495895b128a 0x2d065aa81308643)) (q (w 0xf125aac9d70d39 0x14744514c239846 0x19bc348452f8a5e 0x1bf637e80ae98a7) (w 0x26ec4eb8b3d0601 0x7f42da8ba0967b 0x1a945ea8b2907a6 0x14e429d8c171146)))))) (q (q (q (q (q (w 0x32dc6078bf90232 0x230c16983a7186a 0x310a352c6c5130e 0x8525eac6c50746) (w 0x25fc0f08c650b1e 0x10c260bc5df0bd6 0x126c636c70f0efe 0x6244118d07825e)) (q (w 0xd9c67c8ca107ea 0x141c289886d0962 0x157c30f86829943 0x1ee412a825104a6) (w 0x51c39d4d119382 0xa8c1c9874702fe 0x125424b8d11195a 0x1eb466b85450936))) (q (q (w 0x1c2c384870d0e32 0x2304650888b025e 0x25d41dc8945130a 0x824352891500f2) (w 0xab41d18c38828f 0x167a61cc6c50572 0x19c44518d11882a 0x2f5435585d90c6a)) (q (w 0x1b1432689871186 0xe8c26b8c049a3b 0x14e429d88a30bb2 0x124c4bf86191a3a) (w 0x8542a281d903c2 0x1c3c3868b4d0f5a 0x193460b8c390d8a 0x328409788c3130e)))) (q (q (q (w 0x245403c8975028e 0x321a0a3c2090d4a 0x26441b48d050746 0x230c4c986c5028e) (w 0x51e190895b130e 0x84a352c3f90859 0x15540f08561166a 0xd9c0858cae966b)) (q (w 0x256c6508d0e982f 0x228a643c0790642 0x31ac18a4ca18a52 0x1c3c5a6821303b2) (w 0x333c07081ab0262 0xda432a82d3198e 0xe7464d812e98d7 0x141c347865f1116))) (q (q (w 0x84a64dc6d100f2 0x1f6c2f34d1d83c2 0x188c057869f0dfe 0xc0402381e103b6) (w 0x26ec4eb81810dbe 0xe7409787090e32 0x349424d84951116 0xda463589151936)) (q (w 0x1e40a38c871322 0x157a0a3c32112b6 0x177c34b432184aa 0x4bc4de86de98d7) (w 0x1654146824c990f 0x175c31a866f0b36 0xf6264dc6930d1e 0x222a692c33506fe))))) (q (q (q (q (w 0x269a69ac1e1190e 0x34e636f8d379542 0x269269dc66f0d19 0x26f46394c6f98de) (w 0x34fe27281469a7b 0x35065908b3703a5 0x13746a1c5ef0b39 0xf126a2c6470b4e)) (q (w 0x2d3c1094d479682 0x2a9c2eb868c9a93 0x19844e14d4b849a 0x268c35386409a9b) (w 0x169c26a84d90ab2 0xb4c32386bf065e 0x30545df8d408d4f 0x13543204c159346))) (q (q (w 0x191c35385c30b82 0x4420144d585a6 0x1aac31a85968d4f 0x353e2d386bf0bd6) (w 0x41c35586350b29 0x1afc2d38d4f0bd6 0x35463b187cc9a9f 0x2a1e289834d150d)) (q (w 0xc12694c2991a51 0xe2c5a44d53937a 0x1b8c69e812e9aab 0x4c45bb8cc49a7b) (w 0x1c4c3d883c118e6 0x201440187730ec6 0x11e424a8a9c96ef 0x2ddc52d869d0f0e)))) (q (q (q (w 0xe2c1fc83f71a7a 0x28a4382823896ef 0x934401831b0f62 0x175c2ef85ef0d3a) (w 0x94c14b861d0c36 0x324211cc3c1078a 0x4ba18dc98f0036 0x2d543d44c919a92)) (q (w 0x3316402869c96ab 0x151a69ec3891691 0x1c440934d4993f6 0x355e35b8a08824f) (w 0x151a6accaeb0789 0x1eb40bf83c102b2 0x1c2438687190eda 0x357628385469ab7))) (q (q (w 0x1ad26afcd0d0a91 0x144c2a34d618912 0xae4156824c9ac7 0x69c0d182f09acb) (w 0x35a668283a29acf 0xf626b5c63905e9 0x6241f04d6d9aca 0x4c418b85489adf)) (q (w 0x270c32f86ac862f 0x42c086801c9ae3 0x35d61b382f89ae7 0xc026bbc2c307c1) (w 0x188c6bcc7691376 0x2cb659683c69af7 0x35ca4f2c9e5078d 0xe2c59e4d7381f6))))))))) (q (q (q (q (q (q (q (q (w 0x16541468202967b 0x17042ac4d7d8b36 0x2cf43b483c48ab3 0x315c1794d7f8716) (w 0x36066428d5698af 0x1f325f4c33517d1 0x27c434b4d838e26 0x198434b4d858a8e)) (q (w 0x13dc4f580ae9b0f 0x14f424d8495092e 0x6042028487085e 0x25546a785eb0b3a) (w 0x76c0ef87190efe 0x1c2438781d903c2 0x21fc1c4812f1692 0x1e44ab89310a82))) (q (q (w 0x2640bc49eb8c86 0x362e2f986ac9b13 0x36362ea852913a9 0x1afc19789eb1211) (w 0x27ae69f8147123e 0x144c1a6865f1385 0x2ce45e2893e9b1f 0x19026c8c2d31572)) (q (w 0x42c25f88611b1e 0x247c45589591b22 0x494169895d0c86 0x363e0a38d3f0412) (w 0x21fa59ac3f51669 0x24240f08d919a7a 0x247c03c8d8f1b27 0x51c2d389550ab2)))) (q (q (q (w 0x35026c7cd3f13d6 0x34146c98d95986e 0x8242d389551b1e 0x1afc03c88ab12b2) (w 0x51c69f891f13d6 0x42c5e28ab893d7 0x30541c88a8710c2 0x257c330891f10fe)) (q (w 0x2cac1794bc58c92 0x4945e24c158216 0x27ac0a38bc58412 0x19846344d059a7e) (w 0x27ac4af8d051212 0x34c2634cd3f123e 0x296c1ab85470536 0x1da43b889d70f62))) (q (q (w 0x124c24a84970472 0x77c4aa8b771532 0x22ac4ac8d5503c2 0x25744ab89311152) (w 0xe2c4a980791a52 0x2574364832f1212 0x257c0a382e118d2 0x8e669f891f13d6)) (q (w 0x34fc48489eb1789 0x356c0974b77828e 0x257c03c887f0722 0x218469f891f13d6) (w 0xb4c5bb895d1496 0x3552525cd3f1212 0x169c4aa8a4b03c2 0x257c03c81470472))))) (q (q (q (q (w 0x8e669f891f13d6 0x365434682671641 0x27ae35b866b186e 0x1db2525c3911845) (w 0x131c17b4b778f8e 0x31a669c887e978b 0x287c4aa8d0583c2 0xcbc32e89090c8a)) (q (w 0x31ba694c1471a7e 0x144c6874d3186fe 0x8e403c8c1710c2 0x2cd42644d0f9a7e) (w 0xbcc17c863f0356 0x144c43083670216 0x17cc6b84b358a0e 0x34e61ec83351652))) (q (q (w 0x30e26aac37f1691 0x190c6aa8d390c0e 0x34e636b88ab12b2 0x78469c8c6912bd) (w 0x169c4aa8079166a 0x31a65e78d6c966b 0x34a46878b351211 0x34fc11c86d712a6)) (q (w 0x130c6634b35828e 0x315c67782f09a1f 0x33be31686330d1a 0x6ac17f86fb0425) (w 0x78417982f9058e 0x169c4aa80790986 0x343c4848cef0cba 0xda462e8c6906fe)))) (q (q (q (w 0x82436b8b3512ba 0x8e469f88ab12b2 0x19c0974147828e 0x1bee61283c48473) (w 0x157259ac3891115 0x100a634c3f70b8e 0x35ec5434d0f88ca 0x602694c389132e)) (q (w 0x32ac1504d398712 0xe1c0f282fe9957 0x1ba40f383029a7f 0x11cc2c04d558e82) (w 0x1e726adc54908ea 0x17a26b6c07d0106 0xac0634d718faa 0x7242ee4d7b8192))) (q (q (w 0xc420e4c4650806 0x16a45ce4d8f83de 0x2bd657a8596973b 0x364e32186950b2a) (w 0x2d826cac3470cfd 0x137e02e848709be 0x1a86350832d0ced 0x13226cbc49b0a91)) (q (w 0xac0534d998ade 0xed2015c0c70192 0x2e2053c3b1048a 0x2f2a1d8c48f00aa) (w 0xed636383a306ca 0x1a2a5e5c64f16b9 0x173c3454d9b8d9e 0x2f9c6b28c4a9b3b)))))) (q (q (q (q (q (w 0x30425f7cbef06ba 0x141c4ed4c118ca6 0x192c2f58c3893b7 0x2e660288b989b3f) (w 0x133a6d0c40b1539 0x27bc2674da38c42 0x18046534da58a8e 0x2d742f98be707b2)) (q (w 0x329e3308b008c03 0x2d726d3c6211385 0x1b445f74da98d7a 0x304c1d183da97df) (w 0x36b63108da49b57 0x2ce40e94daf9386 0x13226d9c2f51b63 0x271c1884db58966))) (q (q (w 0x2f665ec89989b6f 0x36e62e981cb0ae5 0x19726ddc4930191 0x36fe3228dbd8b4e) (w 0x37062ca81070b2d 0x133a6e1c5570ae5 0x1c1c21d4dc59366 0x371e2d6865c8e0f)) (q (w 0x155c2b84dc98d7e 0xa4460e4dcb8b46 0x37361008bc0983b 0xb4c32481211345) (w 0x373e3648dc68243 0x19ac35b8c370d1d 0x1ea43108dc49ba3 0x3126e9c549158e)))) (q (q (q (w 0x6541d8811d009e 0x35a43004dd589b2 0x375e24986189ad3 0x2fe26ecc4e511ad) (w 0x376e0fe85f9187a 0x278a6eec05b0409 0x151a6efc36f0a5a 0x378632f8ac5958a)) (q (w 0x37026f1c68d0a0e 0x379632285a30aae 0x379e32285a30cb9 0x16026f4c94f0f0d) (w 0x373a6f5c4d313ea 0x3126f6c5cf13c2 0x2ff614781d317fa 0x2eb26f7c6431481))) (q (q (w 0x290a5d6c9b314ae 0x157a6f8cb210742 0x12b46d24df38aaa 0xf1a6fbc5091beb) (w 0x37e61a58cbf997e 0x5fa6fdc5570c81 0x269c402871f073a 0xbcc16b8ce89bfb)) (q (w 0x3ac0954dff85f2 0x37fe6ff84c89c03 0x273a49ac4ed1269 0x31ec4694e038716) (w 0xf9c2d385b3127a 0x28ca702c7c907d6 0x17cc3584e078d9a 0xfa41f384d09c13))))) (q (q (q (q (w 0x383625385509c17 0x17ac3554e0f8d9e 0x14dc3584e118c96 0x2b0a70ac5f11c27) (w 0x73a70bc3eb07ca 0xdbc3494e1984ce 0x38762fb859e9c37 0x387e1f583e718f5)) (q (w 0xbe2710c36f0d1d 0x14b43484e23838a 0x389e1b6868c9c4b 0x24c2714c5db0cd6) (w 0x27342a34e2b89ca 0x37ba717c3891c5b 0x13c44a24def8d6e 0x35e66bc83c09c63))) (q (q (w 0x274a719c6611415 0x14040a84e35873a 0x38e61c483c49c6f 0x5fc71dc71d0ec1) (w 0x15ca71ec8bd0712 0x38145f54e3f8b9e 0x246a5f5c3e907ce 0x2fac32e4e419c66)) (q (w 0x25225f5c9310c8a 0x200c36486d71c82 0xfa41f384cd15a2 0x390435f894c9c83) (w 0x13945f589311c83 0x1d40974beb920a 0x1f2c5688e0a9c87 0xb0430d4e1f9c3e)))) (q (q (q (w 0x124c24d85df102e 0xf941f384290b02 0x1dfc3e48e0507d6 0x387c4698e0b0f2e) (w 0x24f448284e51262 0xb921f5c93517d6 0x39041f548178592 0xfae48284e51262)) (q (w 0xc02482c07f0459 0x154249ac17f1c76 0xfac4a24beb8a46 0x6341b3817287d7) (w 0x34ee2e78d3a9c0b 0x15d270fc2850c31 0x1b4c5194e418aae 0x120424186b09c8b))) (q (q (w 0x392631b868a9c8f 0x392e164838b0601 0x10a2726c34705c5 0x1612727c7970efe) (w 0x1d8c6624e5194ae 0x394e4f9869c998b 0xbd272ac1e11471 0x2640654e57898a)) (q (w 0x185272dc4a51cb3 0x32aa72ec61d0906 0x18524a0c9411142 0x8242da4cab8bea) (w 0x39861bf83189cbf 0x38662ba8e190ae1 0x8aa731c523141d 0x1dcc1e34e6583ee))))))) (q (q (q (q (q (q (w 0x39a63678a229ccf 0x1a2a735c6550631 0x39b633585cf0d72 0xc52737c6c90cb9) (w 0x110429f4e7183ee 0x39d631e83149ce7 0x39ba73bc105198d 0x3d417a4e798b4e)) (q (w 0x14dc6804e7b838a 0x39f639381ec9a03 0x12ee25d814d01bd 0x15d273fc1c51571) (w 0xd1c1e04e81898a 0x3a164e883029d07 0x185250cc2a51431 0x1a4c56085ef0552))) (q (q (w 0x7cc154822c9d0f 0x3a2e32983109d13 0x2d82746c64b0b29 0x3a3e2cb85990ca2) (w 0x1672748c6531595 0x73a749c5eb0c96 0x15c41318e958076 0x18d474cc5731d2f)) (q (w 0x1b242e78a230d16 0x161413e81e89d37 0x155c46a4e9d8b02 0xb4c08582f49d3f) (w 0xdbc36886929d43 0x9345608c529d47 0x5c00d87e298a7 0x1bb2752c8470022)))) (q (q (q (w 0x2f2a376c4b501f6 0x27441804bcb949a 0x932753c9b31376 0x1a3c345826b0646) (w 0xe401682249d53 0x20ee41d82e49d57 0x29e6330835314f1 0x3a7a756c1031671)) (q (w 0xe2c5354e9f8b4a 0x22d42058a389d5f 0x67432186451192 0x3ac627688ac9473) (w 0x39360cd819f1c99 0x134a759c34d10a1 0x102c6168eb593ea 0x99c68d824c9d6f))) (q (q (w 0x1a4c62e82230cde 0x197466784c30d1e 0x66466386cd06d2 0x324275cc6491176) (w 0x16cc4488c9180f2 0x32f275dc19b033a 0x1e4097870f169a 0x338438380f29d7b)) (q (w 0x1c4c3d488030256 0x144c3cd89b315a2 0xc6d284cf0a1e 0x198445c88a1000e) (w 0x117c30b40039bee 0xaa40e480f38806 0x3aec75e88911cfe 0x270c28384c90076))))) (q (q (q (q (w 0x3a8460e82f3066a 0x22ec0cc8c150216 0x2314330864905a6 0x144c1a689c28393) (w 0x12ac0e488510e0f 0xb8446286610006 0x192475d8e6e8007 0x2e6c43840038006)) (q (w 0x26cc4eb84cf0c42 0xbcc06887668393 0xc440f78aa7166e 0x22ec0cc89a30242) (w 0xf0a75fc64905a6 0x2bc0a48159017a 0x21c40c0817f017b 0x1e6c38b87010e3e))) (q (q (w 0x11d4267873f0876 0x1434e89a914b6 0x228411b8233000e 0x1da475f837f1172) (w 0x1ea42a3854908a6 0x1c0405e41c98392 0x13e439f843b0e2e 0x15242a3845308ee)) (q (w 0x8dc1198007000a 0x6040bf88b91142 0x200c3b9871f0f62 0x3aac58f4005900a) (w 0x2f675b88b4800f 0x22a42d885ab1162 0x6740278119045a 0x6742d580bc8467)))) (q (q (q (w 0x22b400281c8817b 0x192405e865d0d96 0x24ec45488b1000b 0x8cc3b3811701a2) (w 0x19246e74007800e 0xe0018146817b 0xd4062849b1015 0x40c2498ab910be)) (q (w 0x44445487671ba6 0xc41681150226 0x224405e84ed115a 0x227443888c9000e) (w 0xa241478285075a 0x192416983a51842 0x145e7400786fe 0x22c41bf83b90766))) (q (q (w 0x1d9c08c88a910e2 0x2cdc16982f301a2 0x66445d8007154e 0x3ae444e40058d2a) (w 0x6f44f54005800a 0x1c55382f1149a 0x72616981991176 0x1d9c2ac832d01a9)) (q (w 0x6f40fa81f7049a 0x192416988bb0332 0x20b40018eb081ab 0x3ae444e8891020a) (w 0x2324002831501aa 0xbcc59b82f10c92 0x66445d8007154e 0x19246e781c905a6)))))) (q (q (q (q (q (w 0x1e0868766800b 0x1475f8ebd1121 0x45475b88a88393 0x7244164237833a) (w 0x7f445a82370393 0xc4409089a31556 0x22ec05e88b105a6 0x8de32480051d7e)) (q (w 0x268c11b81330391 0x33540954005800a 0x16c11182328393 0xd3407081c88447) (w 0x14462810b10a2 0x344003812106fe 0x8ce031812e800f 0x8de3b6822d0e1a))) (q (q (w 0xdfc19183c11486 0x192416988bb0622 0x15645a543c3866a 0x7bc0fb8767142a) (w 0x39fc0e183c300b6 0x19240cc8ebd1122 0x1c55c82f31d76 0x102c4d7400785a6)) (q (w 0x8b223bc0790787 0x13c02d82231be2 0xbc406887670242 0xb4c45d8b3705e6) (w 0x1c5e1d28d8e8447 0x3af444882231652 0x22ec0cc8007113a 0x1da2003c64905a6)))) (q (q (q (w 0x22a41e0840b1ca2 0x22d40d0819d09ca 0x3ec08687670402 0x2ca4595889d0f86) (w 0x1445d8199066a 0x192416983151842 0x88e00389a306fe 0x1dbc0858eb30781)) (q (w 0x224403c8cbd169a 0x71406a421d843a 0x153c56388ac81ab 0xa7c6a3454f8926) (w 0x59406248a180e6 0x348c1e241658192 0x15c2a78165052e 0x202c07b876700a2))) (q (q (w 0x224410e865d1142 0x2cdc178831501aa 0xb4c11182f301c2 0x30ac464866106fe) (w 0x6644388005118a 0x268c45d86491842 0x1ec46b140f7800e 0x1b543b888ad0a9f)) (q (w 0x3dc428834d0782 0xdfc10e865d0396 0xbc418a8005118a 0x1924169822305e6) (w 0x232207bc0071346 0x1b5435f88ad0006 0x231410e865d01ee 0x354448837f000a))))) (q (q (q (q (w 0xbcc59b82f1062a 0x192461082d30446 0x2272001c0071346 0x22a206ac0030dae) (w 0x108c2a440f789ca 0x1f1c3d885610b0a 0x1ff43ff88030f72 0x6840cd819d0d36)) (q (w 0xdfc2d388b51d62 0x22c461a88c90cc2 0x6641d0824d0396 0x231416982f11842) (w 0x354324832f000a 0x22ec11180071346 0x20b2001c003113a 0x1612001c00309e2))) (q (q (w 0x160d0819d0816 0x1e0cd819d1995 0x230206ac10d0a29 0xb411540038006) (w 0x2fec264402d8386 0x7d406b811c843b 0x26a2111c3110666 0x7f45ed451593ae)) (q (w 0x21c62e2855e8ecf 0xbd245cca03099d 0x3ad400249a38c7e 0x191445488b50816) (w 0x2c9a501c65d0c8e 0x285618187610e22 0x2aae2f5864b16b9 0x197258fcaa10d31)))) (q (q (q (w 0x2f6e2d98b4b8d7e 0x2fee0cf819d0605 0x1f343b180031132 0x22a42d388b5000a) (w 0x1d8c1814cbd89ca 0x32f436b8a029997 0x3abc5a588c89407 0x1d8c51c8ad1100a)) (q (w 0x280c44e8bfb0ec2 0x226427288a9197a 0x2a72001c8c10006 0x126c2a548a98936) (w 0x28e60f98d429407 0x2d2e2cc847f1d1d 0x304c59483a317c1 0x12245b04be19b56))) (q (q (w 0x230265ec5971827 0x34346cb4cd589e2 0x6244058d0d80ea 0x1b5c45d819915ba) (w 0x3ac42884ed115a 0x2254522819b05ce 0x22520ccc19f0006 0x2272405c0031c9a)) (q (w 0x666522880b0332 0x2302456ccbd11a9 0x66666a882d0332 0x16cc45dc6d70cb9) (w 0x191400388911a87 0x2d344608005116a 0x674181875f0f92 0x22740cc8899033e)))))))) (q (q (q (q (q (q (q (w 0x291466a882d1016 0x202e53b872c8333 0x36da003c72f000d 0xf042ef81f706fe) (w 0x1c6c388991122 0x2274464834717f6 0x169c32e86d70d7e 0x225400288b50c8a)) (q (w 0x1f143ad876b0006 0x20b446081990ffa 0x17ac6c9400599aa 0x66637c82e2800f) (w 0x2bf244ec33514a9 0x226445a88c98816 0x67432e86490c8a 0x372a44cc003112a))) (q (q (w 0x18dc2644a558982 0x21442968e2517f7 0x2314364889890a3 0x3af44164899800a) (w 0xfd44284cd589e2 0x38407583350b8a 0xb9c1718c970ac2 0x1f343e286f90f72)) (q (w 0x16ac45888b5185a 0x66c0cf819d0b62 0x231400188950342 0x2242001c899000a) (w 0x13c4416800319aa 0x162f98be68007 0x145a0cdc3910781 0x1884266419d88a6)))) (q (q (q (w 0x1d9a0cfcce108e6 0x124c2a441a18ca6 0xe00188c08ecf 0x1a416c6bf1b79) (w 0xc07b40078b4e 0x187424185fa8007 0x175c34940f78c2a 0x1754250861c8bf7)) (q (w 0x22461b78a4690a3 0x100a44ac2970c29 0x177c58d489988ce 0xe00188c09163) (w 0x38a241cce311071 0x1ae455548b58d7a 0x20b6325882c9183 0x20e2448c6d11121))) (q (q (w 0x192c6a748c59966 0x2c6e3228dc09557 0x37ea5cec64b1739 0x1b246f64c978c8a) (w 0x33562d48e889967 0x24ca51cc5a91471 0x19ac6c049338cd6 0x2f863628be09a8f)) (q (w 0x33b26a7c6531bb5 0x1b146b44ced84a2 0x180635e86009ad3 0x37526c0c5a91d0d) (w 0x18bc2ce4d8f8a9a 0x190c6e445998b32 0x36ae16b8e7a8b3b 0x353a6a3c6b71a8d))))) (q (q (q (q (w 0x16b474d4d4f875a 0x2a962298aa49b6f 0x333a6c7c1371b1d 0x15545614dc1837a) (w 0xc0748c8c9587 0x334c31b8d98991b 0xdd4296868f0d26 0xec6874d998216)) (q (w 0x334c34986370992 0x14b40858375147e 0x7841648cca947f 0x784164880a9997) (w 0x1f0421285609017 0x202c212c2131996 0x6cc2aa81e10b0a 0x78421285849017))) (q (q (w 0x6e417344258aaa 0x78c03282129997 0x375635d8a9e9b93 0x5426edc6c31c19) (w 0x39ba6f6c177001a 0xf0c55d4e0d8b66 0x234403c85a7124a 0x38a627888370b66)) (q (w 0x326c2948519191d 0x16642f785ed154e 0x26ec4d98e8503b2 0x249420287090c8a) (w 0x1e44dc89af025e 0x139448f8929113e 0x1b24714832f1206 0x26ec4d98e849937)))) (q (q (q (w 0x20dc64d88d09c63 0x71461689229937 0x3936116822f03b2 0x10bc587c5df161d) (w 0x24ec49185551bd6 0x39340318d6d01f6 0x1f2472188150582 0x1e6c3cb87130efe)) (q (w 0x1914492840b09a6 0x139448f8c9b0cba 0x13c441b86c91c52 0x102c25784d09277) (w 0x35b62d9832e9937 0xc15089410e91 0xc7418f82fe8e93 0x217c03f83f0863f))) (q (q (w 0x25060d1863f005e 0x1554714c40b0b01 0x19ac32786409c9b 0x175c1b986929ca3) (w 0x30b46a8830286e7 0x193425b84e09cf7 0x4146d88be49cff 0x139c75b89509b63)) (q (w 0x8940ec81f312c6 0x259c4b08b291432 0xbe416a8085001e 0x3a1606a81050386) (w 0x130401e846b0149 0x11ae2898d4c814b 0x3a1e430895d12be 0x25e44868bdd1105)))))) (q (q (q (q (q (w 0x1e043bf87cb185a 0x260a5eec40b0852 0x2f74433898108d6 0x1ab430c84931d0e) (w 0x2f760ec81f3051a 0x2f74743c9871651 0xfd420083ff0bba 0xf5411280a50992)) (q (w 0x3c0c783cb07a6 0xb4c31c8633010a 0xd9c1b48365066a 0x18fc08281c305f2) (w 0x29627884e701aa 0x2ca450c828d0449 0xb4c6134bdd8b7e 0x16bc5644e8981aa))) (q (q (w 0x294744813c9d1f 0x30242738e8f1d0a 0x29608280850386 0xfb4742c5310991) (w 0x892744c43f0896 0xb5c744805b057e 0xda417a81a70c7e 0x100c2644e8f86ce)) (q (w 0x144c6a689929d37 0x261c4c8886d17c2 0x68c1b38369066a 0x13c405281051d1e) (w 0x3a1a747c139026e 0x4f41e9822503e2 0x69c31f8e8900fe 0x4146d581c505ea)))) (q (q (q (w 0xd9c1b484f1014a 0x12a430c4dab9d1e 0x2ca422184490b7a 0xf4c1ea822503e2) (w 0x1fc09e8bdd031e 0x69c31f82d71d12 0xda4052810505ea 0x261a5eec36706b2)) (q (w 0x126c5664e8789e2 0x208c4c98513159b 0x222c4c8886d122a 0xd9c1b486ad1d57) (w 0x162c244841c9d63 0x2414758829300c2 0x18dc1f88a5f03e2 0x1074030458b8c62))) (q (q (w 0x3a6a482c2930bea 0x297e29e844109fa 0x2dc52f86b11d55 0xd9c1b48905052a) (w 0x3a2466a81f1061e 0xda427884e70b16 0x3a1c50c8b2906ce 0x2f740d18359014a)) (q (w 0xf541e5818f1b56 0x2de0828e8f027a 0x53c22084ff1d35 0x2dc0a7c4b50dda) (w 0xd9c1ac80a5020a 0x3a2205bcdab1d1e 0xf560d181051282 0x16622c5c4031d09))))) (q (q (q (q (w 0x53c1ea49058bf2 0x36ac5ee80b700fe 0xda41ac83671d1e 0x8b205bc0a5020a) (w 0x53e04387590c22 0x208c4c88acd1325 0x1324283888b122a 0xbcc31f8e230806)) (q (w 0x1b442788105195e 0x126c5b943d58d8a 0x25fc41187598816 0x10fc03f8cd512b6) (w 0x2a0c147814f07aa 0xbcc16b8d6707ae 0x139c15f84f1020a 0x61c0c78eaa829f))) (q (q (w 0x29436886c5029e 0xb5412684f1195e 0xbe40de8e8705e6 0x53e05b8d67020a) (w 0x107421e84470b15 0x15121eace8900c2 0x126c20ec40b16e2 0x141c4ad897f1046)) (q (w 0xa3c66a83d51466 0x61c0c781370276 0x53c50d83d9160e 0x6f415f8e87049a) (w 0x18e431f82d705aa 0x388c1798d6705f2 0x139c0528105016e 0x4dc18740a589e2)))) (q (q (q (w 0x25a205bc3a503de 0x1faa052c4f1014a 0x208400b80110036 0xf5635b8a9e829f) (w 0x149625085250aa1 0x151a2c5c63b0991 0x2c52410c54908a6 0xc05449418006)) (q (w 0x286e0018bb88153 0x1d5a52fc00317ad 0xc22c47578006 0x1b7600186dc88b3) (w 0x1baa370c0030dc1 0xc37146eb8006 0x1ba600186e88dc7 0x1d0a3a0c0030e81))) (q (q (w 0xc39e47438006 0x1b9e00186e68e7b 0x253a377c0030ddd 0xc1ab494f8006) (w 0x28a60018a2886af 0x32b2566c0031a25 0xc6684b158006 0x26001800896e3)) (q (w 0x35522e6c0030b99 0xc6f44bb98006 0xe001883a97af 0x28a241dc4fd0a79) (w 0x139c4ad4bdd892a 0x13c441e4cad9092 0x344e6568cd189ca 0x75a6aac645121d))))))) (q (q (q (q (q (q (w 0xfdc2ae4dab977e 0x1b246b64de99452 0xe445a38ae49c47 0x3a26410843a9d0b) (w 0x3a3e374872903d5 0x67439fc73f0f41 0x6740ab817e8f43 0x208423a87390f3e)) (q (w 0x1c642dc85470a92 0x55e3b887b10ed2 0x269434e83c1128a 0x676742839114b6) (w 0x5fa38cc6e90e81 0x19247374739819e 0x38aa3cfc8351096 0x1da40ab89b31c16))) (q (q (w 0x296c742819d0782 0x55e1c8869d134a 0x165a0cec9c70629 0x38ae2ab81f70b4a) (w 0x3a164a981b311ad 0x2012755c49b1049 0xe440ab8d2f9a5e 0x3ac60a8817682af)) (q (w 0x3ace0068039006a 0x6ee0dd86e90e45 0x260a1eac64307a9 0x10ea391c6430c8a) (w 0xe045664eb58dd6 0x2f4275cc3c1078e 0x6241ee4bd1979a 0xe6c58f8abe9d77)))) (q (q (q (w 0xb9a58fc1e50bc6 0x3afe1648ebd8366 0x89a002c0051b51 0x1a2a760c22d005e) (w 0x9ac0bc4ec38c72 0x6945924ec584da 0x6ea763c599164b 0x6ee17182e5004a)) (q (w 0x20462f80930181 0x8ec122837898bf 0x3b2e13c85e69d93 0xc4c56bc1ef15ad) (w 0x24fa766c649061e 0x306a56bc30f15ae 0x293435a4ecf8206 0x284650889969da3))) (q (q (w 0x1322738c6531ce1 0x18f41994ed3821a 0x7640554ed58c6a 0x19141e78dbc8157) (w 0x38ae3298e2a9daf 0x165a76cc05316c1 0x3b5c4c34edb8b42 0x3b7625f86409daf)) (q (w 0x3b7e2cb805f0b29 0x2afa770c5c10b7e 0xb0c5844ee383c2 0x16f422484430b7e) (w 0x3b960f083049613 0x23ec62b81d305e1 0x26ec17f8ee3058e 0x9040f082150e5a))))) (q (q (q (q (w 0x139468c42ff91c2 0x1cb44d98bab1a33 0x350447d81b3042e 0x110c12082ff1226) (w 0x156c1bf844d0892 0xafc0a788e100e6 0x3a1c75282970586 0x25f42218449089a)) (q (w 0xbfe1e489871dae 0x12a2743c4e912cd 0xb0c2d6861309da 0xf3c4c382ff12e6) (w 0x16f422484430b7e 0x16b42768b0885ff 0x261a1e7c9870dae 0xf3c4b94b098cb6))) (q (q (w 0x3b5e2768966879f 0x3b9e36086430d59 0x202a774c2050621 0xc4a775c72d14ae) (w 0x34626eec3111bba 0x34662218449089a 0xb4c7744eed930e 0x1cb2774c6490242)) (q (w 0x78403982151c62 0x3bbc27888469ddf 0x3ba448982c3029e 0x11242218247052e) (w 0x23842bd82ff089a 0x3802774c9871dda 0x11dc7524eef8e22 0x113422484430226)))) (q (q (q (w 0x3bce278811c9de3 0x842778c4cb1de2 0x30b40a787cd00ee 0x112422182970586) (w 0x3bb447083cf089a 0xb6c778830f03b2 0x91c4c386491bba 0x6cc776857b05fe)) (q (w 0xf3c4708ee911f6 0x784775820e829f 0x23ec0d9814f1226 0x23841e782971dd2) (w 0x169c4be414f857e 0x3a1c5b0420f829e 0x83c2ca8ee11636 0x19142e084490b7e))) (q (q (w 0x1ab20a7c14f12fa 0x2c642cf420f8c96 0x389443542118ca6 0x53c4c342ff9316) (w 0x15cc74a8570829f 0x110e10c8572879f 0xf23c2c4af0f09 0x36a201ec0910802)) (q (w 0x129c309486b8c96 0x16fc58d89670daa 0x134a4c5c5c10b7a 0x2a544444da99c06) (w 0x262c4c348898ee6 0x91c0a78241058a 0xb161698be48483 0x261a4c5c2d31b61)))))) (q (q (q (q (q (w 0x261a120c2410b4e 0x2c6c4c34e878b56 0x9042e085bf1d0e 0x31e42684e8792ce) (w 0xd1c1a282fe98f3 0xbfe19a85bd0b86 0x3b842ca84e916c1 0x16fc4c386450b56)) (q (w 0x3a1c12085c10892 0x3a1e16983108483 0x95e12b825b0abd 0x96e35f86430cb9) (w 0x261a770c27f1451 0x13b44c34ee984b6 0xcdc1a187429dd7 0x134c17f8b6c9ddb))) (q (q (w 0xa5c18882d311f6 0x26625b6c14f1252 0x3bc64d989d71352 0x2db41bf83c50ed2) (w 0x102c6bf89130c92 0x24a414b84e512b2 0x261c120897d029e 0x1d5a5b6cee9131e)) (q (w 0x349a774c2cb059a 0x6c41714d2780f2 0x3bde1a58a289deb 0xeba77cc5e30e79) (w 0x92e0a7824b048e 0x14f25ecc40b17b1 0x1aac226844909d6 0x15042df85c30c86)))) (q (q (q (w 0x6cc26a88fa9df7 0x92c39882170a7a 0xa5c22684490eda 0xf1403c89730a82) (w 0xdfc0a78929052e 0x92c77d88468497 0x190c2d686ad0d56 0x261c5b685bf0b86)) (q (w 0x23842d989868497 0x2db45848b6d0496 0x92c77589668497 0x134c444879a8497) (w 0x92c4c7840b052e 0x53c494824112fa 0x1e410b424b9a32 0x92e12589868893))) (q (q (w 0x11364d98a5717b1 0x17042de821f0885 0x1d0c3ee44438496 0x222602f842089ab) (w 0x2ae2584c1ab05c5 0x81c32482d31dba 0x9042e082470b86 0x91e12589870432)) (q (w 0xa5c2788b93108d 0x3844c3814f1252 0xa5c50945c3866a 0x91c0fa891303b2) (w 0xbc4163814f1252 0x170e12582190b86 0xe2c4c7c25b131d 0x244c0a789290b86))))) (q (q (q (q (w 0x92c10f824703ea 0x29fc4c745c3930e 0x7640a78929052e 0xb1c12381f51226) (w 0x87c10c85c305ea 0x30b210fc9870496 0x13944c3424796ee 0xbfc12383c68b87)) (q (w 0x764120897d052e 0x23ec0a789290496 0x25642218973043e 0x1134396414f8b86) (w 0xa5c68c8079042a 0x13c4423897d03b2 0x23844c382410496 0x2964405414f829e))) (q (q (w 0x274a10fc1b31be6 0x2a3c5d5424194ea 0x92e6c382478ffe 0x1a7217fc50715c1) (w 0xe2c70189d111de 0x170e2058b728887 0x3a74405c6e90e51 0x25f424985c291f7)) (q (w 0x259c4ac8b1b0c2e 0x16f42df84ed09ca 0x2a8a2e0c14f0b82 0x380c6d489d10afe) (w 0x4aa2e1c38b0886 0x24a63aa89138e22 0x259e163895985ca 0x17024b9c1ab05d5)))) (q (q (q (w 0x1e46d0498f8b4e 0x16cc30c88e10926 0x17040a785bd0b7e 0x25f427888471a32) (w 0x3b5c2e0865b131e 0x16f66a483c6829f 0x273c2dfc9d111dd 0x211e1c58e330b83)) (q (w 0xb8a470c9f705c5 0x2a2410b48ef8366 0x164210497d878e 0x27de0728bb8931f) (w 0xb8a509c0e51d69 0x178434b4a598596 0x102c25684cc94eb 0x1f3e37387ce94ff))) (q (q (w 0x2a260d7829b042d 0x125c21884570a95 0x2db601285609547 0x125c1fb845b0a95) (w 0x19c370874688b7 0x33fa5bbc2a100de 0x77c3714b93870a 0x1745b04cff8e7a)) (q (w 0x10a61fb84289a33 0x1d026a4c6ef0e49 0x261a76bc38f070a 0x129c30c414f829e) (w 0x3b7630f8582930f 0x22f2775c1e10899 0x1c0c0784efb93a2 0x9fc2c140f18dba)))))))))) (q (q (q (q (q (w 0x141c2a5470384f6 0x133423c8d869dfb 0x3c062e4867e9dff 0x84c10b827303d9) (w 0x3c1602582129e07 0x3c1e1b486d318b9 0x260a784c72b1e05 0x3c2e18a86530c9e)) (q (w 0x3c361a181b705d5 0x1cf2780c34b1e01 0x8042cd4e7d9cfa 0x197c67d83129e1f) (w 0x6941264cfb8c5a 0xc4c18a83a1074a 0x1c947814f11829e 0x6b41a182ea9e27))) (q (q (w 0xe5e33483969e2b 0x167a78bc6670875 0x6b43904f198bde 0x1a6a390c1b30592) (w 0x3a3278dc669063a 0x3c762d085eb0aae 0x240a78fc64f0631 0x2962790c85906de)) (q (w 0xe3439e4a59867e 0x1cac0f64f238706 0x3c96203840b0876 0x311a793ce6d11fd) (w 0x173c511833512e6 0x13440228f0492e7 0x193c1d38c92808b 0x69c0d2831089a3)))) (q (q (q (w 0x6b41a782ea9927 0x3ca62f5820e9e0b 0x192c2ab85eb1db5 0x193c1d386ae9db7) (w 0x3cb631a85709e57 0x375632585f91ba9 0xf6a797c5a10ae1 0xed60a78191076a)) (q (w 0x3cba798c15b0781 0x53c1d14f2f8aae 0x9360a7824c8747 0x1fc2059c14f0165) (w 0x53c58647f1829e 0x2b060a78ac0961b 0x2ca2595c14f1655 0x53c5e64b29829e))) (q (q (w 0x2bde0a78af6979b 0x303a5f1c14f17c5 0x53c5214c0f829e 0x29360a78a4c9487) (w 0x2a9a5f3c14f17cd 0x53c61b4aa7829e 0x30ae0a78c2a986f 0x24fa5d7c14f175d)) (q (w 0x53c008493f829e 0x31660a78c588023 0x2ec25fac14f17e9 0x53c1304bb1829e) (w 0x5e0a7801684c3 0x30e200dc14f0035 0x53c6a54c39829e 0x2f560a78bd49a97))))) (q (q (q (q (w 0x3052353c14f0d4d 0x53c6b44c15829e 0x18060a786009ad3 0x27aa6b2c14f1ac9) (w 0x53c6e849eb829e 0x2f860a78be09ba3 0x2fba6cfc14f1b3d 0x53c56e4bef829e)) (q (w 0x37c60a78df095bb 0x2f2a754c14f1d51 0x53c50c4bcb829e 0x36060a78d809433) (w 0x3b32629c14f18a5 0x53c5e84ecd829e 0x3b460a78ed097a3 0x317a763c14f1d8d))) (q (q (w 0x53c5924c5f829e 0x160a78004964b 0x303a0a7c14f15ad 0x443f44ad78db2) (w 0x3cce1c387408fd3 0x1f8279ac01b0f45 0x3cde008801b002e 0x1fa279cc3650745)) (q (w 0x15ca3f4c01b002e 0x174e2d781c10ba6 0x1e36008801b0f19 0xf841ed83a11431) (w 0x2f9c50c8c4a9e77 0x252a625cf3b06ba 0x88a79dc63305aa 0x193c0a7824d05b2)))) (q (q (q (w 0x88e31182e2829f 0x3cd2720c5a51c81 0xefa79ac011002e 0xd0c3a04f3d84a2) (w 0x88c3404f3f866e 0x1a062f98aa68447 0x3d060d381a305e9 0xc52720c1c51c81)) (q (w 0x5ca5d4c1a51752 0x2b044f64f4381ae 0xad41264f458d76 0x7145904f478552) (w 0x3d2e74f89829e93 0xf6415282b1029d 0x123429e414f874e 0x727a6ca4116ba))) (q (q (w 0x3d3e008801b002e 0x69c0d28a611135 0x13ee33184fa94c3 0x3d461a181b705c5) (w 0x16a42f582b50c29 0x1e3600b878c9ea7 0x39c27aac3a10499 0x18f446a4f5785a6)) (w 0x9ec0f54f599ce2 0x3d760fb8e8a9eb7 0x2fb61b48bed1465 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51177427936563469212387987540404125700),(2,77078356160925530878091426),(3,140204444541154),(4,19949194611137382822494212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(20,124521868339641412000743429),(21,515044718053547161499015979150),(22,8560104494653659848837),(30,69217054412140212074381445),(34,103374078441400680801665031),(70,15385147562957692182545),(82,1008912431551160473),(83,139650863194294),(84,5801031609882269859949141830017028),(85,9076870067985173766183),(89,4422080338314117699579800034803847),(91,7121267467402305872025),(94,139104932896951),(106,99517749076101),(110,100067639189659),(120,19948309149407446254534660),(121,71939794175233697900789892),(123,77380624464302782478155950),(131,1121523314164293729),(143,117659959230615),(144,1121500773102297223),(145,963869838073323654),(147,235846922043400),(163,8412530502476195242009),(167,42540468498600943404209442386947096728),(171,4685909879624235917343),(178,62870636581021727692275848),(189,1288056434617212954),(204,1950091627557437476),(205,1441221704109490207),(206,74357719601440899416244374),(207,945892588104301574292467490895),(208,8781695141208258961583),(221,51177306242105847302383458256748167174),(228,292768064666279956),(231,810742502202318980),(232,1026919682631073957),(233,1026915284316102788),(234,1026919682362613892),(235,1026919682631049348),(244,10846928735012546469894),(245,10847144907794660253702),(246,10847144912193109417990),(257,819750800968704134),(258,1035923583082487942),(259,1035927981531652230),(263,9445881521099197178046),(264,103371939267685651202752599),(270,107602515458931721138618404),(271,3984960646211910934569),(273,114859316620739711664037924),(281,18791604249),(283,11843854627203448094745),(284,18790686727),(288,292768064666525749),(291,25703538775),(293,572025879535607895),(294,102266259734690),(299,1603336999258267693),(301,17114800360),(304,77380587498732848208527522),(323,77380661420849018577494191),(354,100617461989529),(367,837769598330101906),(383,995348848325410876),(391,104465886920854),(395,436893145997934600),(397,1144034165945630846),(399,1396149423549374502),(400,13134536697922923634724),(407,140754200363191),(416,1711436584052023325),(427,63473212927219888730776961222961381420),(441,1153060607593193645),(446,1135011022027219100),(459,210015244214303),(465,1148524020670759074),(472,122607224676495),(474,5192928275964061815782284467576980),(481,56630687506440),(487,71335183677961894102401192),(490,1148557009912447198),(497,80273342496835),(501,1491011),(502,887298196832829572),(503,896305396087570564),(504,950348591616016516),(505,124804368744580),(509,1459221259950268420),(513,125358017388676),(526,463924094107836496),(527,226507784724509),(528,126457663250566),(530,886454532439467932373360123940),(532,1477236208484065350),(533,99140034721629315506159624),(541,15053020595190753755202),(543,923326993851793540),(545,572017631654584375),(546,932334193106534532),(548,1333091880732491801),(549,986377388634980484),(550,227056064061478),(551,119860593524899),(556,59152694578462176571797440854736879652),(557,13135667103081949831245),(558,1144014365272825887),(565,572025878662840349),(566,1067447680156934276),(571,56630687637529),(588,1396151622304178207),(605,8080475631340185878675),(616,1148557008100139191),(618,1652879341253935148),(623,14966907031),(637,15385147558010829815834),(642,9224371956933029240979),(650,227057674641470),(658,9445746397714998100125),(663,1139547059999326365),(679,235853633560605),(684,15436906723),(689,13134568224770857803817),(709,124809335308436),(710,633902378359536635932738773170),(711,2941225),(712,1261037034399662085),(716,1071984270166769830),(718,17114800357),(734,436899745752383536),(735,1725066679610228791),(736,1724948482110242871),(737,4686022490507453145143),(741,1639370194458083372),(742,37480722140567033904218156),(745,125909249401001),(750,1135037413527748780),(755,1648378493358686254),(756,1648386740299874350),(765,1153060607593250989),(768,9408979023550479843490),(789,1927607717301207090),(818,1711436584052072507),(827,1144052860663316666),(832,9408979019701920637090),(848,1157563659545428159),(850,1477236207812411397),(851,1026940575633998021),(856,1153061708313116862),(857,125355601207437),(878,1751936540138848260),(879,1396185707164516383),(880,1769950938648330244),(881,1787965337157812228),(882,1860020734655873062),(883,1751958533056086060),(884,1823994134176776196),(885,1842008532686258180),(886,99516138307731),(887,1769972931565568044),(888,15385147558008749203476),(889,8523260544995784310824),(890,463918595073040422),(891,27649646684),(892,3547445),(893,108210667235642776568184879),(894,14462598659849064669190),(895,3318031),(896,3350799),(897,1612345298024652847),(898,193520556793885),(899,563017030140698653),(902,3449113),(904,3514649),(905,3547417),(907,9076667379610442653865),(908,262463237744553761983627837444),(910,3514655),(911,3547423),(912,3456788386828252150479121295447848218536230916),(913,136905774579814),(915,3252519),(917,3350823),(920,3449129),(921,19931537416),(923,3547433),(924,1288063580368969747),(925,14499618272979467206722),(926,1783483730447679532),(927,12876304794493026664514),(928,1819512527466643500),(929,1842030525603495980),(932,1176501089039917271056484411686916),(934,3350833),(936,13825794191),(939,2150190453584585897409895756611588),(940,56631359102993),(942,3449143),(945,3547447),(946,887303695062114436),(947,23624032353),(953,3547457),(954,4686036011753104982076),(958,3449161),(959,3481929),(960,3514697),(961,14942340130748496445506),(962,15385134050510213890067),(963,14610298737421724516418),(964,3318109),(965,80273342496875),(966,981897982156013608),(967,1026900988382969956),(968,2924887),(970,121502545141830),(972,188574768013374),(974,864771401797632064),(975,9187523467392112312344),(976,2515281262251981717995589676318748),(977,1134987379439861884),(979,1143994578694602878),(984,3514721),(985,963850593599782998),(988,3416421),(989,3121509),(990,3481957),(993,76169411045732989051043988),(995,3449191),(996,3481959),(999,1643872141999194156),(1000,269902968788186869195566759980),(1001,25636626539),(1004,819735405523927094),(1007,103366241173657),(1008,1035908187637710950),(1009,684627416702812184),(1010,1008886589873487968),(1011,12148039833),(1012,981897982156111924),(1013,657604719426961424),(1015,22079021064),(1016,1040435979809554582),(1017,1607853794636169276),(1020,153934379556884),(1021,107605761626495690282967060),(1024,233104988913774),(1029,1328598175166021636),(1030,2398324456702026702877),(1035,1387141674270367764),(1036,15385039458423552778281),(1040,23623114829),(1046,17114800359),(1052,548888),(1053,1008928926910300366),(1059,572025877991792695),(1064,9445872504003465158832),(1067,84122639171612),(1071,8412530547011919970441),(1077,9408979019154983493822),(1080,1603411766250586148),(1086,80273342496798),(1092,126457663250599),(1096,139101979811997),(1098,1153052362330144817),(1100,125357547167876),(1102,1153060607592603709),(1104,2398355975300804935697),(1105,136354073264332),(1106,1116993323170717828),(1107,107605761626495690752827428),(1108,53331011706888),(1110,4990047236500344315675665480597638),(1112,1062977067220328529),(1114,1148557008569901229),(1116,1720563082667606103),(1117,136905708339393),(1118,1396151622304153631),(1119,8560329705973257527462),(1120,140204712976574),(1122,22012256297),(1124,463918594066391078),(1130,8560329705973257527465),(1136,1400652473018236964),(1143,11363649245956354228265),(1149,59485042142221567771490256506192969732),(1154,9408884439712303276198),(1155,9445804950009323200717),(1161,28789907476),(1166,9445872513899875238061),(1172,20736843796),(1177,9408969986663605567636),(1178,279253416822431770),(1179,99516809379987),(1181,1139547607808778304),(1183,9408663734191759048854),(1184,945824577910286286125187735596),(1185,1035926876180766772),(1187,136349240836228),(1189,633902378470275642222282490038),(1191,1788117074393448452),(1196,270245118056013844),(1203,806177322205126676),(1209,762648444787333532176175505428),(1214,2398346971950914764808),(1219,9445804952208077619345),(1221,8412539555860442194052),(1223,126457663250575),(1227,1441187618913443871),(1228,188023401275474),(1229,1540287703248683087),(1230,139104865722396),(1231,76473782579684604398510133),(1232,18858385500),(1233,116010624778388),(1234,210015244755006),(1235,1720444885032951839),(1236,210015244410942),(1237,27716673606),(1238,18858303558),(1239,47833453633544),(1240,108313439240333),(1241,3383639),(1242,56630687858696),(1243,463918595073040425),(1244,56630687752233),(1245,3383607),(1246,2547993),(1247,279253417023709204),(1248,3416445),(1249,563017030140919868),(1250,563017030409396301),(1251,1071984270166614182),(1252,66498963579883003948712076),(1253,18858303570),(1254,194072325636151),(1255,188574767497271),(1256,22951944243),(1257,170428463505461),(1258,1153061709319864540),(1259,3383679),(1260,1720444885033402430),(1261,995365345026359356),(1262,11363464594523139842073),(1263,11363568183911840456729),(1264,1153060609405583580),(1265,1148557007965921468),(1266,209461327659056),(1267,141295700901952),(1268,274854729019115366590001463342),(1269,631425893781140035533712720034),(1270,1153061709319733436),(1271,2892119),(1272,3137889),(1273,25703489616),(1274,2941271),(1275,28317776302989068642130713966038496449290116964356),(1276,436899747228958790),(1277,2892097),(1278,21542740048),(1279,3579028674008131797040),(1280,2398355985748044693540),(1281,193520556802065),(1282,2924825),(1283,2892085),(1284,1153061709319864508),(1285,1720444884831707191),(1286,2810177),(1287,1148557008301686972),(1288,1400655222267109407),(1289,17614096554156082120614521895129235460),(1290,247725470047846425),(1291,135802303979668),(1292,869296994543542434),(1293,2150128559605231334346751075393563),(1294,228700096462856),(1295,136905774579798),(1296,136349710721076),(1297,1153060608197492924),(1298,1153060608666992819),(1299,170978420703280),(1300,262470492037476332793191841836),(1301,1148549309102653602),(1302,12617949331),(1303,896315842521899142),(1304,77380661434352123495448751),(1305,9445872513898734166197),(1306,1153060609606778941),(1307,1148522370866495638),(1308,1108012515215138985),(1309,1107989974219931795),(1310,1603336997244919844),(1311,1153060608130064541),(1312,9445881522749001416894),(1313,105015844151461),(1314,3416373),(1315,1153060606586618013),(1316,8781695141206178586793),(1317,572017630178050079),(1318,1148522920622260386),(1319,3137857),(1320,140204713124072),(1321,127554691555464),(1322,1121526065091354845),(1323,3383655),(1324,1387177408666705956),(1325,210015244476478),(1326,9445872507302470000848),(1327,314470321470415540720478142508),(1328,140198672515126),(1329,140204712927420),(1330,8560329678483520290951),(1331,1144045712428294318),(1332,9445872504002324045993),(1333,1720563082667417662),(1334,227057674674238),(1335,968374537145335958),(1336,9445804950005766004901),(1337,9445872482559699689625),(1338,1720444884832018511),(1339,227052842532902),(1340,14020097521897922011165),(1341,1711489362825265212),(1342,10920927384338228887560),(1343,188023401308247),(1344,226503757905980),(1345,869298093920936096),(1346,4685765761687045423142),(1347,4612235510912603635741),(1348,10920927390935567114248),(1349,9076816018191838306482),(1350,21103746043025664075431042373938323519),(1351,3449175),(1352,3137879),(1353,210562315862086),(1354,1441221704109391903),(1355,9335174028461703037104),(1356,53331683213320),(1357,436899746759098376),(1358,53331683229704),(1359,9445881522749001547998),(1360,3137847),(1361,1585447395251560456),(1362,14021128846212858519629),(1363,1139514621721690274),(1364,115461875466333),(1365,1148554809681100897),(1366,28253544518),(1367,1711498158918287420),(1368,4612235510914415722556),(1369,1855551774141546556),(1370,1387141674270367780),(1371,1603349094557589540),(1372,100617461989524),(1373,136902083264576),(1374,1441221704109449264),(1375,1396149973036736550),(1376,1139514621251829917),(1377,13134545706772720951337),(1378,572024229395660862),(1379,4686022487208448499743),(1380,1044961022799282309),(1381,9224480046622017282231),(1382,14905446628855839596585),(1383,27918082140),(1384,3514711),(1385,2810167),(1386,10920927384338698674214),(1387,8301904128514842706080),(1388,9335160511064878760114),(1389,4686035974915572940831),(1390,9445602261083559821469),(1391,194068164886588),(1392,436899745752399932),(1393,9445602264932790042685),(1394,2398355985748044693524),(1395,77380034150470326601253037),(1396,1153052362061512877),(1397,21542150152),(1398,53332488675398),(1399,20871569478),(1400,9408970004258610659534),(1401,140754200363239),(1402,616568497283720817802066059390),(1403,77380550686333686760734924),(1404,1148555905367113890),(1405,3210102802481504731174),(1406,391851654179627046),(1407,47833453764633),(1408,563017030140600349),(1409,1108009767241474203),(1410,1153052362061250669),(1411,1153027620096827559),(1412,1387199398966370354),(1413,436899743067701256),(1414,77380550686333686760472748),(1415,1153049059767738449),(1416,153934379556881),(1417,1477219165248233497),(1418,32038895664264827462058000),(1419,10920927384338228887577),(1420,22952861783),(1421,9187550532977523703905),(1422,756690501184462857),(1423,4686022490505305563183),(1424,103366375415972),(1425,188022327394355),(1426,1040433780048076967),(1427,18790817817),(1428,869298644079460514),(1429,851279847053607069),(1430,4612172457769041362992),(1431,1143993478645817425),(1432,141303955308668),(1433,2531609),(1434,136343804436535),(1435,103366375415941),(1436,99517749108884),(1437,66497856748212035271245852),(1438,227057674494007),(1439,66497856775238581375606917),(1440,176473294143496),(1441,92368640614409),(1442,9335097462319832473764),(1443,210015244238899),(1444,279253416017076232),(1445,71939646596776409890603142),(1446,3481897),(1447,2433305),(1448,1720444885033033759),(1449,62870636653085369849487502),(1450,194072326029374),(1451,21542150164),(1452,292768063860973588),(1453,1396151622304055327),(1454,9445881522749001547966),(1455,27917492244),(1456,117661570228358),(1457,193520556802125),(1458,1265540635704983572),(1459,1955580071587468181512),(1460,153933305774085),(1461,153935184863237),(1462,13134536697924198506501),(1463,77380034150468127577997446),(1464,168797668150216573936684183442075429158916),(1465,53332153073734),(1466,170427993727014),(1467,1338760365869130634451910846971913),(1468,1711436584052031539),(1469,141304224751742),(1470,1126035161940942995),(1471,27649187865),(1472,292766964349345800),(1473,292766964349476889),(1474,1441187618913329169),(1475,26297162157932335384117286),(1476,77380329122715877623849120),(1477,138555176222816),(1478,2398346975800010727444),(1479,292768064330924070),(1480,139654687866976),(1481,1720444884026400827),(1482,216195324652494856),(1483,1441220604597764125),(1484,9076843046387410083975),(1485,1720444884831707167),(1486,1148544913740587177),(1487,1153060608666992797),(1488,1153052362061488304),(1489,163279154610184),(1490,1333091880732508185),(1491,115465624213971494951764030),(1492,9076761955202617335960),(1493,22952075351),(1494,1860047126156468294),(1495,77378373754332164943773841),(1496,77380661164111952100982929),(1497,1153060604975915181),(1498,8117535719683770228744),(1499,226509394747400),(1500,421967749342159459622661963987299036446724),(1501,38387896273771051864342590),(1502,16711999713),(1503,139650863194285),(1504,1121523316177813670),(1505,117657945956485),(1506,8154348193072454975652),(1507,9298023809294114586780),(1508,1117010917370028164),(1509,77380661434355418943291554),(1510,869298643609600157),(1511,1026924081684324520),(1512,77379554359460933263442077),(1513,1107994922022486151),(1514,9408947485158948569250),(1515,846783026726225685025485504516),(1516,1612476689999912998),(1517,140204444663977),(1518,2150175605558518084890695901233196),(1519,14094708658021262041135),(1520,1148524019999588512),(1521,77378373722804218773110941),(1522,99517749035161),(1523,1139516821281816738),(1524,1153060609605869629),(1525,9445746397715199426717),(1526,9445872497404247711892),(1527,1139516820879065248),(1528,9076843046387409543207),(1529,1040435979809603759),(1530,77378373745326065200660625),(1531,1153060608667295932),(1532,1148524020133937318),(1533,138003474841748),(1534,2542568099300901199494519804879232591740412044),(1535,1153060609606852796),(1536,77380587377131808972079252),(1537,9445881518900173889726),(1538,77380661366797577248817318),(1539,124807187701924),(1540,124806717800596),(1541,9408911461862038323366),(1542,1477224662806372369),(1543,9445602261084834906272),(1544,1040432131183132807),(1545,131406002446470),(1546,815249400767201437),(1547,106115154485405),(1548,9298023808193663434908),(1549,1031423832416747653),(1550,1108016912255041711),(1551,9445881522744773197999),(1552,1107986125795221654),(1553,572017630178164784),(1554,1612345298225864751),(1555,117659959222405),(1556,1724914395572043824),(1557,9408663735841026490518),(1558,1612345298226176038),(1559,4686022481711024578591),(1560,76775866208404963610247316),(1561,9445872497403912102053),(1562,1148524020133961878),(1563,77380661434328480908484770),(1564,9408947493955041632418),(1565,74962477686172243348209766),(1566,9445881518900173586611),(1567,9076870068535266418886),(1568,9297978754048064987190),(1569,77380661402821425928437922),(1570,9298194926832661831741),(1571,77380587570812985120686244),(1572,9445881489758954578080),(1573,77380587377132908953485472),(1574,1153060609606516893),(1575,120960373129285),(1576,6493974569610130817105),(1577,76473265944715673285705885),(1578,7047444454062500708488),(1579,103366241173637),(1580,633901773084789917900367741088),(1581,1603372183831986244),(1582,77380587534779238151790760),(1583,3914965619491405717356738423931013),(1584,210015244632155),(1585,1261023840260128773),(1586,13208364209366676987945),(1587,1116998822943662096),(1588,1603350193599430733),(1589,210022760964218),(1590,154486752968712),(1591,572025878663102526),(1592,1148557008100319422),(1593,170428463505427),(1594,9408956492909435797708),(1595,77380661434360918649176254),(1596,12618969110135272095799),(1597,13208332681418425950249),(1598,1153060607593251003),(1599,1720444884026318879),(1600,136347965186103),(1601,29058474009),(1602,9445872513899875115196),(1603,4685720713594532995080),(1604,9445881522749135503548),(1605,136347965202495),(1606,14942159953224739758086),(1607,981897982156210240),(1608,22542538801177),(1609,135252682399907),(1610,53199119357155448965939336),(1611,9224493560170953719986),(1612,3137817),(1613,188023401275411),(1614,210560637722650),(1615,208924121587772),(1616,1139547059999424718),(1617,9408965508355497582782),(1618,1720444884831576111),(1619,572025878662783005),(1620,37480722203628425615786033),(1621,9445795942808591663279),(1622,16643702808),(1623,103366375415956),(1624,1148557009711120606),(1625,139104932896988),(1626,1139542110049312935),(1627,9408839382824302059682),(1628,11252991316006586122306),(1629,170427993694255),(1630,609136625549358436973200851078),(1631,114859759342597481028878381),(1632,14020088501504192159789),(1633,1108007568553853078),(1634,170982581846078),(1635,1139516820879220884),(1636,9445881511203122577584),(1637,11363649242107861958661),(1638,119687567288490562035482690),(1639,1139516820879220900),(1640,16710811672),(1641,77380587498732848476881044),(1642,127005338443912),(1643,157233451491359),(1644,1153061707843354814),(1645,120960709066900),(1646,1153060609606778989),(1647,1477224662940590105),(1648,14094897809210108289103),(1649,14020088513049668231213),(1650,1441221708136063035),(1651,1477234009393643528),(1652,108312969494662),(1653,1441220604597854239),(1654,14021128846212858257453),(1655,77380587620352029118341288),(1656,153934379556871),(1657,9297974246605583335548),(1658,1771072098453726330888),(1659,14094897809208564785231),(1660,990910128676315293),(1661,14094442976437827977343),(1662,1783486482179801134),(1663,17613609726801645310645872814238875652),(1664,9445881522749001441487),(1665,1153061709319471277),(1666,64682217385383967114846249),(1667,436886548928143368),(1668,140204712886460),(1669,1837529677708247086),(1670,6509764625),(1671,130307430326404),(1672,74357719596934553157623974),(1673,704536),(1674,9076843046387410460847),(1675,140204712566957),(1676,117661570228375),(1677,9445602263833748308143),(1678,10920936392636995239944),(1679,53332488298521),(1680,1950128466028929083),(1681,176480140083262),(1682,1153027619290603581),(1683,2398355979150169522201),(1684,37782510824074426181738525),(1685,9408947493957323702462),(1686,1116978477883990077),(1687,210560839303228),(1688,860257356205531228),(1689,572024227247931452),(1690,74958086753002731998486536),(1691,1400689311489646623),(1692,1288065231247106062),(1693,1153060608197230779),(1694,2398324448454548594696),(1695,11437445232199360462895),(1696,8412562074958963245224),(1697,136905708019881),(1698,9187518998430524686487),(1699,1148557009912176828),(1700,1328620168083259436),(1701,77380587633839737786450082),(1702,572025878663102524),(1703,9445881510650816422063),(1704,2941239),(1705,154485544902694),(1706,1121532109115932726),(1707,1148557009912430780),(1708,292768063860973576),(1709,13209454080476299665487),(1710,23624130657),(1711,53331682861064),(1712,77078245480477032680317118),(1713,193522435891229),(1714,106115355779234),(1715,12617949347),(1716,9408979023550479769762),(1717,138000857333908),(1718,140754199961769),(1719,9445602263833278390417),(1720,1765480330611507246),(1721,99515802632220),(1722,869294244891959444),(1723,1153027620096704657),(1724,292768064666525746),(1725,7674638256168252850309),(1726,609136625549358428175966994566),(1727,69823350890544),(1728,633901773380108981306104496285),(1729,2941209),(1730,572024230268117084),(1731,210015244755054),(1732,66498484090639526938181777),(1733,9445881521099733713071),(1734,140754603188429),(1735,4523492377869821477881241731743884),(1736,64680704482127553788846088),(1737,9408961004756541432034),(1738,14020088513050138124341),(1739,23623114769),(1740,1153060608197173405),(1741,1139548160517742812),(1742,1153060609606852828),(1743,1148544911525945506),(1744,463924093772234760),(1745,22952239191),(1746,53332488675410),(1747,563003285909954620),(1748,572004986130014263),(1749,76775202125622708045914244),(1750,67626475421783),(1751,563003285909987388),(1752,8412530547011920011396),(1753,8412530547011919970436),(1754,120960977502356),(1755,9335174023513095176360),(1756,1044961022799421613),(1757,6493974569610265034833),(1758,140754200477927),(1759,17181909223),(1760,9334921796642577686697),(1761,1062977070912282788),(1762,27716673618),(1763,140754200477925),(1764,10920936384940078211079),(1765,1121526065091354820),(1766,9187519006128649724039),(1767,139104933036261),(1768,77078356174451172697350306),(1769,4685909891720206098463),(1770,9408979015306290380975),(1771,1153052362329686097),(1772,136900472651816),(1773,9408852909568585629841),(1774,74357424264358147099312296),(1775,140204712665245),(1776,1130473331968671806),(1777,633901773380063927714825642046),(1778,1121527164602982497),(1779,140754200355045),(1780,484580037223544979833145699940831188074540),(1781,495452590436966470),(1782,544759510679549845812714504325),(1783,1148557009912316094),(1784,7121303503347090104497),(1785,1603340847884836900),(1786,53332488708183),(1787,68725987041367),(1788,14020966716625669070893),(1789,9224480049372071608498),(1790,572025875844030490),(1791,8117513251720191443078),(1792,153935184896025),(1793,188574767521847),(1794,68010194790009567702106260),(1795,9335178538107838931125),(1796,1153061707239112879),(1797,22951944259),(1798,139104933036201),(1799,9335065933273747423377),(1800,1153061709118496990),(1801,9445881514501254799550),(1802,1153061707440578750),(1803,1603336997177827369),(1804,70126147164355531113824388),(1805,9445872506202152771741),(1806,77078097838972647616594086),(1807,9445804952206936891567),(1808,9445872513898734166173),(1809,139104932520105),(1810,1139548160517439645),(1811,9445872513899807908013),(1812,1612349146651181143),(1813,1071983720276615337),(1814,572010485164523575),(1815,4685909894467978453023),(1816,227054990057510),(1817,1720444885033033783),(1818,1396185707164639263),(1819,122608030015634),(1820,1441187618577842207),(1821,2547999),(1822,292764215704543258),(1823,1139538264443338916),(1824,1040457421158785193),(1825,18790686737),(1826,9335178524913699397813),(1827,1153061706366836926),(1828,1153060608667254995),(1829,1396185707835744309),(1830,1612349146651205719),(1831,188571613446212),(1832,9408979012556504359090),(1833,572017632325795902),(1834,38387195193895315315286057),(1835,108314043498660),(1836,62871706577752443885592712),(1837,7563957791726800871560),(1838,1153051262549876912),(1839,1117020816129425449),(1840,9076622340864584368191),(1841,1148557008301424797),(1842,8560329682331811217544),(1843,238048629981232),(1844,1139536614907412668),(1845,7932955736241568268438),(1846,140204712960220),(1847,139104933036264),(1848,1040432131183288470),(1849,1144037465621381325),(1850,1108010315185176726),(1851,1139516820879220889),(1852,139104933036263),(1853,3800484190578979258406),(1854,262474118076966323544475885574),(1855,9408839397120100843670),(1856,1044961022799282325),(1857,1441220604597878837),(1858,8412679160296561352741),(1859,1107989974220185766),(1860,123323420585954960200024130),(1861,1040435979809603750),(1862,9408911461862038323398),(1863,252559716987521837668862312452),(1864,9224412492627606724791),(1865,1148545463832068262),(1866,887308094182588581),(1867,584377824689863841435209760933),(1868,71335183677961894706446504),(1869,8412706204991989383300),(1870,886453927976544622506294968326),(1871,1040457421293019305),(1872,100617461989533),(1873,1139540462862344349),(1874,981897982155882520),(1875,227054990114871),(1876,77380587633858430155210914),(1877,1134986279256858705),(1878,815249400700018821),(1879,14094852773211485511735),(1880,544759510679549845812714553484),(1881,66498963705999737574629509),(1882,262470492037476332790507159556),(1883,56631627538470),(1884,122113314174702019414515753),(1885,77378373754336014173970577),(1886,11363649242107862130708),(1887,11363649243207575085076),(1888,1044931881915957381),(1889,1153060608667254963),(1890,8744747577974843482260),(1891,71939646596761015184359593),(1892,864795044384989340),(1893,1648378493358686257),(1894,75262642858011976906588310),(1895,1031423832416788613),(1896,631424986976139917556459077794),(1897,990907379897245829),(1898,1022421581635739802),(1899,14905541226988472623148),(1900,117661570228361),(1901,140203236565158),(1902,1612356293946564646),(1903,9076870068535266394247),(1904,2251609936497372893390938420232236),(1905,11437445230550093045801),(1906,1396172513494884393),(1907,9408965514403885097150),(1908,2150190453584401461496005454520324),(1909,1860043276791767081),(1910,15089914069593136472110),(1911,235848801165337),(1912,1860056472005304382),(1913,1121513965094060166),(1914,11363464594523139940357),(1915,20771337592410081520240230993746149422),(1916,119688342114800850189107244),(1917,12618969110134936494111),(1918,193528878342224),(1919,115465033918169381509677135),(1920,14020088513049668362285),(1921,732949363068065805943653335046),(1922,11363433064927097757716),(1923,76472970819353782246613160),(1924,1012724416409471555385442762758),(1925,6752310062980900307046),(1926,11363649248705133256724),(1927,74357498236005667501957255),(1928,9076667379610442629270),(1929,970634455073768626038872539142),(1930,11363487112520941248532),(1931,123315119627687931564097602),(1932,9076838540037124907174),(1933,210015244230715),(1934,140203236565190),(1935,9408695262138332397718),(1936,9334903781686459678748),(1937,14610298723676822274079),(1938,17614096576439003012277370320161398790),(1939,9408870922864898834484),(1940,1153061709118496958),(1941,9445881521098123124919),(1942,1130533264413204676),(1943,129757876101316),(1944,11806335077677747380245),(1945,122105418783589787358388268),(1946,1135026966690889852),(1947,1035947774888738918),(1948,9408708777335999340706),(1949,633902378470167539337880051891),(1950,11806208975238779478053),(1951,14905446628856040955950),(1952,12148039828),(1953,66497856775238581576958099),(1954,77078356066364781036322973),(1955,102266461036706),(1956,1031427681043259561),(1957,76775239046128054444212326),(1958,633902378470275643323539177662),(1959,981897982155915292),(1960,11363649248705133297709),(1961,9445881513402145546409),(1962,7121303500597706981538),(1963,1040432131384615062),(1964,8560329690579087990934),(1965,10847144917140509089798),(1966,1040435979809603753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18527aac3a51ea9 0x194c6104f5f8b5e 0x96612c82e29ec3 0x2b727b1c49d0aa1) (w 0x39c445b4f658db2 0x16a47ac4f67834e 0x3cb62e78f2c9eb3 0x89a7b4cd9d0b5e)) (q (w 0xf727b5cec103ae 0x2ae444b4f6d9aca 0x27d46164f6f8346 0x32f42cd4f719332) (w 0x3aa27b9c5ab197b 0x22946154f75875a 0x2ce47888c309eef 0x2a9c3e14f7985a6))) (q (q (w 0xaa47604f7b85e6 0x1adc4f64f7d8b66 0x3dfe76c822c93db 0xa44244824d056a) (w 0xc3c2d589c711aa 0x192418a82d90c7a 0x3e0e1278a289f03 0x2d127c2c5ab15e5)) (q (w 0x1d44114b458382 0x3e262f785969f0f 0x286a7c5c5f50c31 0x1444a34f8d88fa) (w 0x3e463678d9c9f1f 0x3e4e2e785af0ae5 0xbe27cac18907ad 0x393207fc0ff1656)))) (q (q (q (w 0x6f41264f9793ea 0x3e6617982f905aa 0x1b044c14f9b9656 0x18b432e4f9d924a) (w 0x4ba703c6cd1c0e 0x14dc4514c6d98da 0x190c5ed4f9f8a66 0x9345928f8897b7)) (q (w 0x12247a38f7e9f43 0x39c47ac82d9138e 0x177c2cc4e7183ee 0x3dfe0fb8f809eb3) (w 0x3ad2207c40f1bd5 0x7dc7b94fa3881a 0x152c4fd83c69ee7 0x3e5e7cb89989f4b))) (q (q (w 0x81a7d3cbd307dd 0x1f3c2e54fa98506 0x1f3e14783de8b97 0xf027b9c6491ee5) (w 0x16c41974b419682 0x3eb62d8865c9f57 0x3ebe487882d1231 0x3ec60c38bcd07c1)) (q (w 0x3ece0d181a5044d 0x9327acc4051eb1 0x1c62153c2b3054e 0x3cca7dac381070e) (w 0x149c7a24f338702 0x2b8e1bf8ae29e8b 0xafc2eb8f5507b1 0x53e335814e9f6f))))) (q (q (q (q (w 0x60a7dcc49b085d 0x2b0434741498292 0x3e4e0d18f928307 0x1c827ddcc6b1635) (w 0xa1413047218362 0x303624d8c0c9f7b 0x3efe2d385ad12dd 0x30e245ac8b50745)) (q (w 0x123452046078c0e 0x19027e0c66b0d5a 0x304c6be432b8656 0x3f0e19a82ea9827) (w 0x3f16366836919dd 0x2c1e1888b071bb9 0x1fea7e3c4fd0fd1 0xb9a44ec2eb113a))) (q (q (w 0x175c1d147218e42 0x3f2e1b681d69f93 0x28227e6c93b11d5 0x228a7e4c8c11f92) (w 0x278c23484fd89fa 0x3f042fc8be71412 0x166a520ca4110d6 0x4d47384fcf80b6)) (q (w 0x4d67d981f7045a 0x28665298a190459 0x35a2435c5f910d5 0x28c44734a5399de) (w 0xe8c4354a3191b6 0x3d52435cbe706da 0x7bc7b54cef9b82 0x3dae59982ea9b83)))) (q (q (q (w 0x3d4a7e8cd3b1ac9 0x175430e4f538bae 0x3f5628e868e9fa7 0x17bc2f6844f0499) (w 0x18d4336866f1636 0xc6a7ebc5d50bae 0x93218dc5eb0bda 0x34543498fd98bae)) (q (w 0x3f6e34786350cde 0x18527eec2af152d 0x6727efc5d704be 0xa0c30a419d8ca6) (w 0x3f8e2f98bca9fc3 0x37ca7f2cac106ee 0x17d43094fe78f7a 0x3f861468fe09fd3))) (q (q (w 0xf047f5ca4f168d 0x1aba7f6c38b150a 0x2f2c52685f109fa 0x282434785d70baa) (w 0x193c35c866b1186 0x17f62fe8bca89fb 0x18b43178e9917fd 0x3a662d686c90b9e)) (q (w 0x3fbe1e7825d0ae5 0x3fc6336851d0d21 0x17f27f9c1d91eb1 0xc6c58d45fd8bae) (w 0x3fde2058e549feb 0x370a7fcc1d90b31 0x197c7dd4dc38b42 0x17e45e54fbb8c6a)))))) (q (q (q (q (q (w 0x3ff63748f3e9ff7 0x1a3a7ffc7831dad 0x37bc7e08d471f8e 0xf141e3837f066a) (w 0x133a6a3c6430cd6 0x1e418b4def95a6 0x161e3e485869f8f 0x28d2800c32306f1)) (q (w 0x3a9c3844a358cbe 0x27f64fe8a94a007 0x2cfa802c1ad05c5 0x3fac57240fd81fa) (w 0x1d9601b8764967f 0x3b3a73fc5391cfd 0x1aec6804ecf85a6 0x214636788509a03))) (q (q (w 0x34527c9c1a91f25 0x9542e64d158ca6 0xf261e48df08b9b 0x3b426f8c4ad099d) (w 0x69c5d44ed18c9e 0x3d960c68f649753 0x3e627cdcf411f35 0x169c7eb4f999ace)) (q (w 0x3f9635c8fe49faf 0x317a2fec60d0bf9 0x1b1c1da460d801e 0x317e1698f3a876b) (w 0x33ea79dc6d11f6d 0x3d047bd4cfb8c72 0x53e35e814e9ef7 0x1092738c5a91ce1)))) (q (q (q (w 0x103479244258366 0x25063e989409e4b 0x37fc7dbc00b1a1d 0x1a4431f84c90ade) (w 0xbe429682f30c72 0x28fa6ffc3750216 0x63c3064a3f9b32 0x36661f38f248c1b)) (q (w 0x373273cc6451cf1 0xdfc7534f2597a6 0x2ea2803c8c11fd7 0xbec7b78a610266) (w 0x29342ed8d5694c3 0x377453089eb186e 0x192417086b7183e 0x19bc7ec4a6185a6))) (q (q (w 0x2b0460fc68f0d26 0x3f667f387529edf 0x3f9e52b8b4d0849 0x402631686390631) (w 0x3a7c73884891a31 0x1fe44714d199c56 0x16166a885849c57 0x230c27e86811795)) (q (w 0x2822340cd170d72 0x29dc3844c85990a 0x2cfe59f83c094ef 0x83274fc8190e5d) (w 0xd845e7420d959a 0x23041448edaa017 0x3b3c59c8f76a01b 0xcba767c8c305a6))))) (q (q (q (q (w 0x3dde35b8a610b46 0x155c2d185f71b25 0x37be6f786de9b27 0x403e1e28ea70ed1) (w 0xe2c2f18cc51a7d 0x175c7ef868c998b 0x1ae446085eb149a 0x3a5c6e150118cd6)) (q (w 0x3d4c5264e978aae 0x2e727a9c6b91182 0x36025cecf530352 0x1b3c7c985cf0a4e) (w 0x2a9c63e824c9b03 0x232c2f58c0a9ea7 0x3b1a605c1a50352 0x9142f78cd51db2))) (q (q (w 0x6c00883f29db3 0x18d43475013802e 0x272e4e5812aa02b 0x1fec55183370b99) (w 0x1ee43bf87b505d6 0x1c3c3898299148a 0x6cc0988cf50e16 0x25e448087fb80f2)) (q (w 0x37143a7501791ce 0x3f6c19a901985d6 0x26aa80dc6530a5a 0xb942cc874f080a) (w 0x3dbc19a85ef03fa 0x4076329852d1fb6 0x1be409889df1639 0x33845464b1d8e26)))) (q (q (q (w 0x20843e989a90d2e 0x4c23e9c7b5100a 0x233403c8dc50e12 0x188c1288940951b) (w 0xcd417282eb078e 0x151c20385071fb6 0x275c3b887b5099a 0x1c443898a451366)) (q (w 0x15ec095870b0e12 0x2042546ca8d0ca6 0x124c24d861b055e 0x3dbc46685ef1f8e) (w 0x1f4a80ec52d203a 0x23321f4c3e90c42 0x1c4c58e813100f2 0x18a4256901d07d2))) (q (q (w 0x404480b857b151a 0x188c4a047d38cf2 0xa6c52289d705ce 0x125467a870b0e12) (w 0x1e47e381b30262 0x1b2447e88e312ea 0x15ec33c90170fa6 0x13b44c947d3a022)) (q (w 0x1141658e7c951b 0x26cc5a682e714fa 0x1c3c14c829b148a 0x4c467a870b0e12) (w 0x25844b280790366 0x29147e14b1d91b2 0x25d43858fdb0366 0x13b4715852111c6))))))) (q (q (q (q (q (q (w 0x15ec58e8fc38ca6 0x23f427688f2963b 0x13b44454b1d963a 0x2d9e0d98b66a02f) (w 0x2584479901d80f2 0x3f0c47e501f91b2 0x2c74314901f09da 0x3f0e3678968963b)) (q (w 0x1f4e3e98b1d0d92 0x6cc52287b91139 0x148458ecb5f113b 0x25d43fd89690d9e) (w 0x1f4c2d388fd11c6 0x1fec45747d38cf2 0x224c459889709da 0x1f4e33c87d31186))) (q (q (w 0x406c41483452031 0xfa25afc1b3105e 0x18a425682e70df2 0x21340d9857b16be) (w 0x1b242769011107e 0x20c4420882f0b4e 0x1f4e3e988491066 0x1f4e3e98e791229)) (q (w 0x227434787fd1f75 0x406649482e696bf 0x33844a0501b859a 0x408625789caa03f) (w 0xa811c9ad0255 0xe78682eb0372 0x7b2786c4ed11b1 0x29546db50258086)))) (q (q (q (w 0x12547ff4a558b9e 0x31847e3869d1042 0x1c4c3da870913ae 0x1f4a630c0790262) (w 0x22c47e34fff94aa 0x40447f7899318c2 0x26142ab85a10b9e 0x291478a88c3128a)) (q (w 0x245403c81310e16 0x173c74b8e689163 0x253c39e4c618b42 0x25a42908c609fdf) (w 0x22c63e98fff1162 0x3ffe28c85290f19 0x1f4c4588a5511c5 0x22c452a88fc9163))) (q (q (w 0x295442448b18fa6 0x3f023e9c7d31162 0x227450e48b1874e 0x409e276890aa023) (w 0x386a814c6ff0e51 0x6245f14e1b8a5a 0x40b643589e2a057 0x1504817c4cb09e9)) (q (w 0x38aa819ce792063 0x31844ba889d0e16 0x1b4c29088e311fa 0xf74155826098c3) (w 0x24ac630896884c3 0x1f4c73c88492066 0x19ac48e89d48fa7 0x31862968852923b))))) (q (q (q (q (w 0x20a20cfc19f0a91 0x11e47704c4d989a 0x3b860d88f029c57 0x40ce048810902f1) (w 0xf8281ac4810191 0x2e6a7dec3db1f7a 0x16ac19750379b46 0x15ec7b38f80a073)) (q (w 0x17446a4f6783ee 0x75a7b9c5ab1ee6 0x40ee1138ec104ce 0xfa281eca6b1325) (w 0x264c81fc4cf095a 0x1c4c4d98b9d1256 0x15ec711812b0e12 0x14646504b9d8fa6))) (q (q (w 0xb9431489ca9943 0x410e142824ca083 0x18f40d48e8b0646 0x3d9c1138f7304be) (w 0x40ea822c1f70b56 0x218c1e28e25052e 0x72438883450ee2 0x2efc0eb90450256)) (q (w 0x155c188837f1786 0x3e047b986350c7a 0x22bc49085ab14a2 0x194c2658b9d12d2) (w 0x23f25cec7d303ee 0x2e763e98b9d1c46 0x26cc4eb85df1171 0x152420287a90b32)))) (q (q (q (w 0x3f5c3474f8196e6 0x141c75488c09faf 0x226c48c866b0a8e 0x7cc58c8904a08b) (w 0x1ed481f8919208a 0x4ac38487131366 0x241648185ab0af6 0x1c2438989b3207d)) (q (w 0x1adc48c812b207f 0x24544858903120a 0x24163e9857b173a 0x41025cec6cb2071) (w 0x4106095870b148a 0x22b60fb86531159 0x264a822c19b1325 0x1a3c507865f1736))) (q (q (w 0xcd48204a0f8a42 0x4ac38489d7141e 0x2e7447e892b1116 0x41265b08598a08f) (w 0x4ac4e585150e11 0x264c44585158722 0x2e7449590470d76 0x411e2768914973b)) (q (w 0x24163e98905173a 0x18725cec6cd2071 0x3e0424982bf1e76 0x7dc265814f1326) (w 0x22b20a7cb9d1186 0x28646e0807d0aae 0xd745f383d3032a 0x312c0a7836f06da)))))) (q (q (q (q (q (w 0x2e744b488c303ee 0x53e2d486d10996 0x34641b68dc117cd 0x14843298fdb057e) (w 0x16a45ce88c30da6 0x3e120a7c4cb029e 0x53c48a88ad8d9a 0x3d3a0a7c7d3120a)) (q (w 0x14b4482c5190a52 0x177c58c85989433 0x26cc6e286210d2e 0xfbc46a4b1993ae) (w 0x24747fd4b9d87e6 0x370629086bb1e8a 0x1d020b1c1630181 0x1d026e2c3390692))) (q (q (w 0x28f219ec33d069e 0x6e60dc8ccb07f2 0x3a2a51ec2cb05c9 0x177c1bf859f0c7a) (w 0x134c45c89a9080a 0x194c4d989d7099e 0x20d471188489fb7 0x3a3a0a7c7d3029e)) (q (w 0x3fcc45c47d3895e 0x24aa747c4d31c62 0xe6c3e94ff389da 0x26cc7538e31099e) (w 0x22e23e9c2fb07d6 0x24ac2d584d31eb2 0x275c1818e4b03b2 0x4ac38489bb1366)))) (q (q (q (w 0xf1a7acc14f0592 0x3fee1a182eb04a2 0x1c9c0f58001129d 0x7ae17d83eb0e7a) (w 0x3fec0f588c11319 0xdfc16483030af6 0x1dc44e983870702 0x1c4452289bb1366)) (q (w 0x824095870b0e12 0x2302825c14f1eb2 0x26ec4e9904d86fe 0x412c497812b0e12) (w 0x222a7acc14f1eb2 0x3a3a825c2c9117a 0x1a6a747c9b313ae 0x1f4a827c763100a))) (q (q (w 0x169402589751996 0x26cc7478e3109a6 0x4ac3858709148a 0x414616482090af6) (w 0x32847e0837f137d 0x279c4c9864b205a 0xee445688c320a2 0x3d660a786791eb2)) (q (w 0x7aa828c3890481 0xc140e482cf04a6 0x26ec65d89b30602 0x351c826812b0e12) (w 0x3a3c3b889010d6e 0x23ac09587090e22 0x23f447c85ab115a 0x53c2bd82091eb2))))) (q (q (q (q (w 0x1d8438887f883d7 0x351e495904b11c6 0x3d664dd88bd1101 0x7ac0a78e791a8d) (w 0x133c25787209a8f 0x77c17d83eb072a 0x2902390c2c90606 0x1c844f389930c96)) (q (w 0x26ec4d989d306fe 0x19e43858709148a 0x4ac46189850772 0x351c0a781eb11c6) (w 0x40b6290902c9483 0x12c46d81b90fa5 0x3a3c71884d30b46 0x1c2452287b91366))) (q (q (w 0x412e2bd812b0e16 0x239c7e4c86b1f91 0x412e36688932096 0x6b40d889711fdd) (w 0xb941738bc1063a 0x76413d84d3080a 0x26cc75e89d30606 0x1c2c3848a451376)) (q (w 0xbec1f5904b0ff2 0x351c0a782c903d6 0x169c747427b9482 0x290446089009483) (w 0x1fe43848ea706fe 0x7ac13d88fd119a 0x22f441541eb829e 0x2122520c76304f7)))) (q (q (q (w 0xd146264bc183d6 0x2b447574c4d866a 0x20126a3ce4b0ec2 0x20dc1648d471482) (w 0x7ac0a788331483 0x1a3c26085749a8f 0xb9417383350356 0x21042ab85a31f76)) (q (w 0x154c58d4fef9d7a 0x2f9c2e285ef0abe 0x6cc3668b5f0d16 0x169c7dd8d5d0b4e) (w 0x1ec43a987bd105e 0x22b44188fef0eaa 0x21025afc2c90d9a 0x351c4568a5594aa))) (q (q (w 0x20fc5af81eb1782 0x351c419814f09da 0x29525afc1eb1782 0x2d7c40286f91d7a) (w 0xb246a388ad1062 0x7ac0a78bc11066 0x60e2968182915b 0xb943a789bb04f5)) (q (w 0x20cc1648837189a 0x22b442686b70cd6 0x3f240f58bc1029e 0x2f04456884d0d6e) (w 0x21620a7c1eb105e 0x6940fb81f31ede 0x547a3885083d7 0x13242f68b610d4e)))))))) (q (q (q (q (q (q (q (w 0x19bc33685970b36 0x148431686350c6e 0x31ac108427b8b52 0x26cc4eb86350cbe) (w 0x21467c3812e8d4f 0x134c2ef84051d8d 0x22b64d989d71172 0x22b43b4819b1255)) (q (w 0xcd41bb83631116 0x16a4290827b0d1e 0x7ac4368d810996 0x53c07580e10a42) (w 0x3ac43641eb92d2 0x229e0d988a684f7 0x85a456c18b1c1d 0x1ccc10b4a55853e))) (q (q (w 0x5c00d83ec96bf 0x2f0620083fd089e 0x7f40978fdb0e11 0x7f47b74c4d80f2) (w 0x238c6268f6e98d7 0x21b429089151186 0x7ac4b4814f01d6 0x2c660fb8b1883d7)) (q (w 0x31aa0f5d03103d5 0x16a458c4c4d834a 0x10bc1fb8fa298d7 0x11e467e44318862) (w 0x33f626988b9129e 0x26ba6a3c05d061d 0x40da6c0c067081a 0x7aa707c9b313ae)))) (q (q (q (w 0x3ef20f5d0311f86 0x1b847894ec7831a 0x26c47aa82609e27 0x9861b781791d8a) (w 0x1324130818d09e9 0x14b470d868f0c6e 0x2454461886d06de 0x53c07580e10996)) (q (w 0x1b4c27a426183d6 0x7ae26581eb04c2 0x26a2130c1fd0d4d 0x33f445c84cf04fe) (w 0x7ae0f588fc99fb 0x134a762d0371115 0x26cc71887d30096 0x1d8c402903c8097))) (q (q (w 0x320434a89d3139e 0xdbc3698ec68fa7 0x23f43e981ea9903 0x1f4e7eb8ea283d7) (w 0x392c7018aa114d5 0x275c67e4aa18716 0x1c240974cfd9366 0x1f4a763ccfd1c97)) (q (w 0x1f4e364852d06de 0x2b320f5ce7903d5 0x3e8e1e383c1070a 0x25a44618dc11325) (w 0x53c07581eb10da 0x40b44314dc1922a 0x3d12429c86f10a6 0xe245ae88730bf2))))) (q (q (q (q (w 0xcd4495824106fe 0x264c3258e630d76 0x3ac0f5886d12d2 0x232c64045f9829e) (w 0x214c6ef852d12da 0x3ac0f58dc10bf2 0x141400d414f829e 0x14167f28a4683d7)) (q (w 0x265a0a7d031029d 0x39e40a745f98ed2 0x10f4220853c829f 0x1fa629487e890a7) (w 0x1fa20a7c14f11f9 0x39e40a747e98a32 0xdc01880c2829f 0x392426440c38806))) (q (q (w 0x3c641c80f090e7 0x3332523c4af099d 0x320641085490e0a 0x134a0a7c14f1091) (w 0x39e40a74ccd881a 0x37062778968829f 0x12440304e49829e 0x2062731c4190b3e)) (q (w 0x23bc4ba4f45866a 0x3846274fbb91c6 0x342a627c89d1032 0xafc09a4d0b8e86) (w 0x3d543f841358b52 0x39c07786e89f7b 0x53c2788e4881cf 0x39e073833c9c93)))) (q (q (q (w 0x3af219ec2c911dd 0x24d43ad8155148a 0x1a3a0aac2c913a6 0x267619a8345133a) (w 0x17140d98fd911dd 0x3f0e73689d512ea 0x193c7ebc3a70c01 0x1a241e98f8a9fb3)) (q (w 0x175c7aa43d397ce 0xbda7f7c3d90c3a 0x554470502d83a6 0xdfc164888b13a6) (w 0x32244588fc1122a 0x21b4461864b10d6 0x4aa0aac1b31bbe 0x21ae16481e114ee))) (q (q (w 0x1d7c5a687c90849 0x1c2c52289de884b 0x22c60758e011396 0x17c454f84810c31) (w 0x3aa42eb825f1942 0x193c461866b149a 0x24541d688e189fa 0x4ac59988169397)) (q (w 0x3a9428c89e2a06f 0x20bc2f985f117ce 0x1a246eb8544a07b 0x121c5b04dd78a0e) (w 0x540d281a90b3e 0x187c401869ea097 0x102c2698deb15a2 0xafc1ec461f8bbe)))))) (q (q (q (q (q (w 0x414e0758958a09b 0x274417250558592 0x1c2c3848a451366 0x393282bc0eb1c02) (w 0x1a7c4ba87ff0f8e 0x186453485df0b5e 0x416620589aa94d3 0x3d5453484930839)) (q (w 0xf64283865f06fe 0xafc79d86930d1a 0x168474b441d9186 0x3a5e0ec903a94d3) (w 0x18543b185cf060e 0x32842a285ed0f6a 0x3c1279dc5a90a0e 0x1f5437086ef01de))) (q (q (w 0x188434f82810bce 0x134c267847b0092 0x1c7456888050302 0x1d8c0a08143148a) (w 0x274c49a875b0ec2 0x2a2782c2c9073a 0x1c7c3be8c0d07f2 0x15144ba87b50f5a)) (q (w 0x186430a84930b42 0x1a4c2838ca10bda 0xdfc7aa824f0bae 0x3c1448a88c307b2) (w 0x30364a289850af6 0x2c9430a85cf2075 0x3bbc3b0505b8b52 0x26e448a505d93a6)))) (q (q (q (w 0x21ae075886aa0bf 0x3f242f5904b1c21 0x17ea830c64b0cd6 0xc3c2838f550796) (w 0x11343d781d90a8a 0x1dc21787790efe 0x63c09b88230936 0x230c205905f17de)) (q (w 0x150426588e309ea 0xe7457789d28f5f 0x2de05b8c4aa0c7 0x3bc1fc806b0051) (w 0x1bac04781b7015e 0x50421d8a1b0e02 0x125c2144029828a 0x173c7af406b8052))) (q (q (w 0x2e9c2f0806b12ea 0x9c44c289450c3e 0x1e5c3e4877f1366 0x6040bf8ad11006) (w 0x102c269879b0e3e 0x79c15f8a7310da 0x134c3cd8763060e 0x2dc48a82c9073a)) (q (w 0x1ae20588c317ce 0x1444511802912e9 0x7940f380ad0a0e 0xc1c0bf81810a8a) (w 0x26cc3b1871f0f52 0x208c269849b0f36 0xdfc48a818f0592 0x1ac826841d07c2))))) (q (q (q (q (w 0x2514539840b10da 0x13d43d782bf130a 0xa644585410996 0x2fbc1d281370fe1) (w 0x416c4718f05122a 0x2f9c4368d650bde 0xb841b7836d06ba 0x25fc4618985128a)) (q (w 0x5e401b8d0e80d7 0x4040c38a230992 0x3c14436852d1d46 0x1d8456884cf0956) (w 0x26144a2839d13a6 0xae41e687f0811f 0x4dc4368823181a 0x24545f78187031e))) (q (q (w 0x1ac4bf88c3011e 0x31f2047c88b0052 0x126c1db82c91e76 0x4d44118cd5122a) (w 0xf841bf818f0276 0x23c47182bf209a 0x222c17084cb00d6 0x13d44c9802912fe)) (q (w 0x872014c5410996 0x3942035c4ab0c4a 0x15641bc808f864a 0x14642598e6d123a) (w 0x25d43148f96815b 0x14642ef8e6d1f86 0x3b244708f4d16ba 0x238c82f864f1fca)))) (q (q (q (w 0x230c17085410996 0x25fc335892b133a 0xb2457788bc816f 0x1564047824c826b) (w 0x14642598e6d123a 0x3f9476488e11e9a 0x102c09a89150c9e 0x230c17084cb12fe)) (q (w 0x3eea047c88b1256 0x1d6c8068a39148a 0x4d44e983af080a 0x222c49582fb0592) (w 0x272c460837f0c96 0x24ac4ce88c10646 0x1d22047c08f0cd6 0x3d4447780a9081a))) (q (q (w 0x291438e8cd701de 0x20340a08143171a 0x24d4436875b0ec2 0xb241c4813513a6) (w 0x2ffc48a852d12ea 0x222c04784fd0d1e 0x26744c289450a82 0x3c62047c66b1256)) (q (w 0xdcc80a8f530c5a 0x15da054c3691466 0x1bfc5664141978a 0x50c23d8049015e) (w 0xa7c0bf818109a6 0x1d841de871d15a2 0x7847758b5b0ed2 0x26cc77d40498712))))))) (q (q (q (q (q (q (w 0x183c5a5421d9376 0x2c01d80c51812 0x13243b28d0f0062 0x183c06243cd820a) (w 0x2f9442f8597006a 0xf3431f863b1b62 0x17cc68b8a3f020a 0xa24142900d0c96)) (q (w 0xf364ea88c1051e 0x208c1e68b271091 0xa141de8dd7053e 0x17cc024897f1182) (w 0x261419a8aa704e2 0xe2451f886d1186 0x8743d487090ed2 0x1a0448a892b11c6))) (q (q (w 0xd2426a43cd9116 0x50c14080490bd2 0x1c74632817f0302 0x2d6c3af87610f92) (w 0xeba024c38903c2 0x18f416a859f0512 0x288409588488287 0x121c0a182f301c2)) (q (w 0x25fc32588c11c22 0x11c42f889750092 0x1c241e68c8917fe 0x222c4c288e3043a) (w 0x19ac34a8a3f10da 0x24ac47e8681122a 0x291c0a284308093 0x1c7c4d9877d02fe)))) (q (q (q (w 0x1ed43d487ad003e 0x25d42eb854503a6 0x1a34238849b00ee 0x32841ce882317fe) (w 0x24540c786390a0e 0x30041798bed05f2 0x26144a281051cee 0xda451f886d1186)) (q (w 0x178437e414391c6 0x1a7c37081810bc6 0x194039871d100a 0x1d8c31084af00da) (w 0x3b946f78c870ec2 0x3fba032c39d03c2 0x72c650849f0b6a 0xb0c1ec8f5506e6))) (q (q (w 0x24546678c0f032a 0x230c4a2857b00ca 0x238c1b4888b147e 0x3a9c5bf43cd9092) (w 0x1862214c39d083b 0x32842eb849f0bda 0x2f4c1ec80a91eaa 0x6544a382c30402)) (q (w 0x303c32980fb021a 0x10a448a8cc705a6 0x50c42483cd12fe 0x222c461854111c6) (w 0xeda054c369147e 0x120a1c23b047e 0x1902002c36d0746 0x6a422783cd8966))))) (q (q (q (q (w 0x14f4621447b834e 0x278c2eb85190746 0x19ac23d80051aae 0x355a26acd8d0c86) (w 0x190c00283a30bae 0x252c1f8832a8b3f 0x14f400d8011002e 0xcae7a6866b08f6)) (q (w 0x187e43a840b0269 0x132237ec74f11dd 0xde400680f91a1e 0x2754320832505be) (w 0xcac28c84b3123a 0x19ac73c859d0ab2 0x3d32195cd8d0c86 0x3a92056c8c1015a))) (q (q (w 0x3aa428c890520ae 0xcac7f28ec9015a 0x11ec27885410996 0xcd433586431b1a) (w 0xde41928640815b 0x12cc736891d0ab2 0x19ac4608f4d0a32 0x1bfe0068d0e8657)) (q (w 0xdfc526905d0fb1 0x6c00880171d4a 0x14b428c89051e9a 0x2b46ab868f0bae) (w 0x19ac2a084cb08f6 0x2b62788d8d0c86 0x1d262eb825f0c31 0x2f6230fc61f11a1)))) (q (q (q (w 0x1d7c3b087c915a2 0x187e30f81e11dc6 0x23747df821d0df9 0xb2430f8925110a) (w 0x233a30fc5a70b66 0x3ebc41a876588ee 0xa1430d85b30c3e 0x133a30fc37f075e)) (q (w 0x6cc2558df30f22 0x412c45986410fc2 0x3c00a81a91126 0x35b47f28019034e) (w 0x39b44ea85c50c3e 0xc8c3a483790a5a 0x19ac34a84cb066a 0x12043218fc109e2))) (q (q (w 0xde605685f107aa 0x12ae481834510b1 0x17cc34781830655 0x19ac7a68b5d0a32) (w 0x187e24087488657 0x1d2616880cf1c79 0x1e4642a90551061 0x1eb642790551055)) (q (w 0x1ebe43390551085 0x7844328e310df9 0x1bf6164879120aa 0x190426480d305bd) (w 0xb7e205906281a7 0x23723f8c8e710ea 0x2214433897b1e0a 0xb7c441480d8e46)))))) (q (q (q (q (q (w 0x109436f42df92f2 0x7844268841084b 0x1ebc3c887ad0dfa 0x417236fc33506de) (w 0x87c16f46fd873a 0x14b42e2880d0fe2 0x18b436f868f0d1a 0xb7e32483eb0c8a)) (q (w 0x1b7e19a90571e41 0x21646f98a051c01 0x1a3c346852d0b8a 0x243c46781b30dbe) (w 0x191416f8835121a 0xb7e1dc862d0c92 0x1b7e43289711e09 0x21d442a86fd1061))) (q (q (w 0x109441546fd91ce 0x213a212c1e1109a 0xfac435886f00ca 0x1094420479185f6) (w 0x3c1441444258f22 0xfac422884d1056 0x2ccc75e479185f6 0x21ba3d6c0eb1c02)) (q (w 0x1ebe16487ad0852 0xb243d787ad109d 0x25e436f88828f5f 0x1bf421287910f5e) (w 0x2372212c2fb07d6 0x19442046df8fe2 0xfac10f89791106 0x10a4421406585f6)))) (q (q (q (w 0x1b7c0328983110a 0x14b43e98ea30b8a 0x2eac46e4065884a 0x38043848e791366) (w 0x23ba212c8551062 0x1edc37c89b31646 0x76475b44298f82 0xf4a37ec3110dbf)) (q (w 0x14642948ea5093e 0x37cc2e286fd1d86 0x6cc19a83cb0852 0xf4e205882f17de) (w 0x127c30c85df1775 0x1464294865f1d4a 0x3d542eb86930d1a 0x102c1e983d906fe))) (q (q (w 0x15545f781950586 0x20bc4268841106a 0x26cc4e843d38a82 0x10a670087090f5a) (w 0x194212847707a5 0x39e442143d385be 0x39e421488668f23 0x10a473c896e8853)) (q (w 0xf4e21283d30f22 0x233c212cf55160d 0x109441a44299126 0x2ea42124791905e) (w 0x1ebe23b890e884b 0x18e42148791084a 0xdbc751868f0bae 0x1941e9852d0fa6))))) (q (q (q (q (w 0x373a032c4cb05be 0x19627880651d32 0xb7e4b787ad10cd 0x26ec4d987211d4d) (w 0xf4e3858709148a 0x2c52212c6491aa9 0x2fa4477442984e6 0x2132390c2c9043e)) (q (w 0x163c53e479188ee 0x3dac098458f985a 0x1fc61a280eb0fa7 0x1a32406c70b025d) (w 0x40ec1138ec11f96 0x24641648e7a90bf 0x220e2968e2090d7 0x15c2459c8c91219))) (q (q (w 0x23262e78cb30982 0x4ac7a8838113ed 0x1d8c38986f913a6 0x134c4d7879b00de) (w 0x10ba470c40b0592 0xd1482947ef8fde 0x19b45e049058592 0x36724a5cd9d1ed2)) (q (w 0x17b42608bc10cda 0x272e2e78de51b96 0x2bec18186250b09 0xf4e1e987f88b0b) (w 0x209a4f1c075104d 0x20c24fbc22d057a 0x2c8164a0589e2 0x2a9c7a982030986)))) (q (q (q (w 0x20b44214a1b8512 0x2bbe2788a051372 0x2bbc41a8f7713d5 0x213426584f1105e) (w 0x359c6b44aef89e2 0x1e3257dc64306d2 0xc0423882c7079a 0x2d743ed837f0bd2)) (q (w 0x177c13e8c8d0ec6 0x37ac8118eb70f36 0xfac3358d8109a6 0x15ec2ac840b05f6) (w 0x28c21e6c8db0aaa 0x3ffc5538fc1050a 0x156c73685ad17fe 0x26e44498855079a))) (q (q (w 0x28fc6c686430cd6 0x3edc26443cd95de 0x121c7ff8b6113aa 0x286c0958e9301c2) (w 0x401c31e863b0e12 0x2aac2d380071182 0xbec68b84cb11ba 0x3fac46088848c77)) (q (w 0x1e40978709043a 0x18ee57d893b0c76 0x22da3edc4c10af1 0x18ec4eac1a9000e) (w 0x167457783cd0c77 0x15ec5308764879b 0x286c74947658996 0x23044d7863d080a))))))))) (q (q (q (q (q (q (q (q (w 0x243c03c85a7000e 0x1d944ea89eb119e 0x2bbc68b859d079a 0x183c5fe8194879b) (w 0x1acc3468d4b0bae 0xf6417982f90c72 0x317432e8d650986 0x28fc62c8fc52016)) (q (w 0x183e1b48d6709e2 0x16b46e7862f1191 0x24ee49d860f0ecb 0x171426483f50ac5) (w 0x21c46cd45638c6e 0x313c47786370c4e 0x27560d987b90a42 0xcd45fb85630d1d))) (q (q (w 0x148444e80e113aa 0x123430c45638f72 0x2f9c6b28f8a93ab 0x2934195435d86ba) (w 0x1d3a195c8af0c9e 0x242c16482e31eb2 0x2484265891d0656 0x2a7a195c8f30366)) (q (w 0x17c43278bcb0c3e 0x14ce2998e108c3f 0x30b22b1ca450ac5 0x3f8c7a94a1b83c2) (w 0xdcc3278d0108f6 0x28c66c6866b0a42 0x29860da83f90ac1 0x93257dcbe7183d)))) (q (q (q (w 0x19bc5a28f471956 0x2d162d785cf0c6a 0x68c0d3836905e1 0x1c6616787189697) (w 0x1825c6c4ad1d69 0x34408740618162 0x218c0759010974f 0xf6441f836f00f2)) (q (w 0xab411d8f5509e2 0x2eee46c88af15f6 0x19ac34783350655 0x2f167538e4a8657) (w 0xcaa5ecc1e112c5 0x35b446c88af1ba2 0x1fe65b287f88657 0x4c25b2c1b30fe1))) (q (q (w 0x13c441b4be981d6 0x2ff6205902297db 0x4aa600c44f07e1 0x2662606c3892006) (w 0x2f1260fc8bd0c52 0x101463c4c7d8716 0x1c242cc89bb1366 0x321e5a4812f03b2)) (q (w 0x217a655c3731ea5 0x16cc15f8e0d0c5a 0x3356160822c90bf 0x3f72529c36914a5) (w 0xab45f34d018be6 0x14b45e584aa9a2f 0xcd4504868f0bae 0xcd468444ab8cd6))))) (q (q (q (q (w 0x2f2e0c78bee9413 0xaa6a5c7831599 0x9c46e2402b8baa 0x1e0c1b98f531d72) (w 0x208424a85070a16 0x3ae26aac5490a8e 0x14442a54db19b8a 0xa641e24dd1892e)) (q (w 0x36c66d883871baf 0x29560d5807714a9 0x2fea6f7c5c51be5 0x380644e868b01c2) (w 0xe744e785bf14d5 0x29ae10e86f68b7f 0x13226ebc38f1bad 0x1ea2623cc4705de))) (q (q (w 0xabc1264e21843a 0x39460c783de9c97 0x13226b3cd67112d 0x18dc66e4e77820a) (w 0x229e3dc8c4f114e 0x145a627c5bf1101 0x1b4631473f8e7e 0x3376036859098c7)) (q (w 0x67e4eb89b3033d 0x152467084731525 0xd2414d83c688e7 0x1a5c13f85e69527) (w 0x1b7636e87768d2f 0x6e23bbc2010b31 0x125c21d41b981de 0x3a8e1cf869c9cf7)))) (q (q (q (w 0x25ea761cf4b1231 0x35c2764c5b91c9a 0x3934616873b04fa 0x102c761473b9d92) (w 0x3943754ec3880a 0x1b448264ec981da 0x1e9a677c36919de 0x1ec43b34ee581f6)) (q (w 0x1d9e3b3861a9dd7 0x118e231845f0ae1 0x2c4a77dc9b91109 0x18844cc4b138816) (w 0x2e6e4eb89b31736 0x1ba46e24f059102 0x3c866468dc49e33 0x1a9279dc10d0fc5))) (q (q (w 0x104c26946a580de 0x102c64d88fa9e97 0x17c47ef900091f7 0x1b846468b689e9b) (w 0x3d4a7acc7250e52 0x1ba2619caa71866 0x32aa5b4cc8d16d2 0x3a1a7a9c249048a)) (q (w 0x23f2743c1f70ca6 0x13c44ba897f043e 0x3d7e27888e2843f 0x3da636486d11255) (w 0x39a10fc21f1ebd 0x2b5475e88ef04ea 0x1cdc37c80691dc6 0x1f342c7886d0ec6)))))) (q (q (q (q (q (w 0x286c0f082c91c36 0x238c4bf88fd1256 0x49441c84f112ea 0x3da410f85b70b8a) (w 0x87e4d587b681cf 0x24544618fd90051 0x13c44b488fd1256 0x1c82073cf6901ce)) (q (w 0x1f344c986f90cd6 0x25fc47e8a1b1fee 0x13c4390c97511c6 0x1ae44c94ebd81ce) (w 0x3d7e471897f1fee 0x3d7a7b5caa11305 0x3af60738ebd0d92 0xee405bc0b709f9))) (q (q (w 0x87e205821e89fb 0x102c700879309a5 0xe141c785cc9c03 0x21b41a28ae10b7a) (w 0x171470085070a5a 0x15846f983f507ee 0x19e427e8993043e 0x25fc0d98555122a)) (q (w 0x32a473344fd91c6 0x3e5c285879b0bc2 0x173620589f9099a 0xd14733c1571115) (w 0xb340f180f09eef 0x1f2447782eb185a 0x1e6c3cb899f0df2 0x1ac26484cd0c6e)))) (q (q (q (w 0x3ddc436852d0202 0x29846f983f50b8a 0x1ae44c9821f0ac2 0x15540d9840b09fa) (w 0x25d4471897f11fa 0x3af4278812512d2 0x12b465440e781ce 0x13f62e684710b7a)) (q (w 0x21542e6c0eb2045 0x102c03288d11bbe 0x238c46e883111a2 0x32a67b480e711b2) (w 0x24944218ddf05bd 0x221216fc2c91372 0x26e44c18ddf8b7e 0xb7e0738ca905be))) (q (q (w 0x32a647b89b91199 0x167c30042df85be 0x233c32480651d7b 0x2364471889311a2) (w 0x167c5ae4f8b9ed2 0x3634321882f207a 0x13567e084d49f6f 0x20da7dbc4771f6d)) (q (w 0x40bc7db8fbb88ee 0xb7c7c58f6901ce 0x24947eb890e9f6f 0x3edc4bf8425116e) (w 0x11dc4244fb785be 0x3f0c0328fba9f87 0xb7c7c58f6901ce 0x41643844fbb9f6e))))) (q (q (q (q (w 0x2eec296886317d2 0x2484485883f00f2 0x39c7dd896112d2 0xb7e16f8f8b1ed2) (w 0x25fc4b180651249 0x1967b48fb705be 0x23dc41984771199 0x196073806505bf)) (q (w 0x2eee2a38ea70f51 0x3f04684837f0a0e 0xee432180ad06f2 0x258c4dc88d89f17) (w 0x1c8603287211f16 0x20c44738cc511c1 0xfac46e88df11b6 0x22ca470c2c905f6))) (q (q (w 0xbec0f08ff710d6 0x1c84435c8e11ed6 0x21aa390c0e700ca 0x1943908f5f0d6e) (w 0x23ea390cca901ce 0x1bc3d489b314ae 0x102c54e854900ce 0x2de05b891490d7)) (q (w 0x2b841a28c610955 0x17c4684837f0a0e 0x190c05683791f82 0x1c8403283b9016e) (w 0x218c296832a815b 0x242c41f807916ca 0x2b44b088d912d2 0x1c8403283b901ce)))) (q (q (q (w 0xa843738744815b 0x6dc1c2838f016f 0xcd42af83c1078e 0xcae345868f0b8a) (w 0x1ffc39f8a8f14fd 0xdfc1e0869b068a 0xcac31c865f0dfa 0x1ea43db85470a0e)) (q (w 0x125c24d90590ed2 0x1554324886b092a 0x234c41888cf11ce 0x238c46e88df11b6) (w 0xd1427e432b8cf2 0x146429488291d4a 0xfdc70085070a5a 0x37cc2b085c507ea))) (q (q (w 0x21342aa81b3043e 0x11dc33c88391082 0x1e40768ec6843f 0x260c42187fb06f3) (w 0xcac10f893d12de 0x11dc41f421f8cf2 0x2b410f896311b2 0x19639080e700ca)) (q (w 0x39c26586c909e9 0x19607382df00ca 0x2122056c4ed11c5 0x194073c4ef09da) (w 0xb7e3858b26843f 0x2b427689750ac6 0x87e10f80650d9e 0x19410f84ed11f9))))))) (q (q (q (q (q (q (w 0x87e50288e280cb 0x294c054c0a91325 0xb84024432b9186 0x41641bf8a808093) (w 0x17d444a44ab8dfa 0x141c65086890b7a 0xcd425586311da6 0x33a412682d318ae)) (q (w 0x2c756900b17ca 0x24544c582d3001a 0x24ac02489931caa 0x25d42da88490656) (w 0x87c20589691186 0x13c045432b80ca 0xa140cb8bc30192 0x32ac4038c21051e))) (q (q (w 0x152428384930936 0x1bf482c87a90a8e 0x395441a82d30c92 0x20fc420882f15de) (w 0xcac278893b0c1e 0x28fc20584cb043e 0x2bfc471421f80ca 0x239a195c21f0816)) (q (w 0x357462e43cd879a 0x416425583350f52 0x36a446782d30c92 0x102c46c88db079a) (w 0xcac10f84771276 0x18c4255421f80ca 0xec19a86870992 0x4144c58be505e6)))) (q (q (q (w 0x24547e182d312ea 0x1ae447189931caa 0x3da420580650d92 0x275c757421f843e) (w 0x4bc4c187091c06 0x25fc27888430c76 0x3a60748ec68657 0x1c141e6c49506ad)) (q (w 0x1dc43da8a891bae 0x1c4c24b89d7169a 0xc5c384870f0e22 0x27ac4c180e90262) (w 0x24f449d832b121e 0x258c4b788b712f6 0x210c03c8a3f10ce 0x19446e897f09e2))) (q (q (w 0x87c4bf86c9043e 0x170c7018da280cb 0xc5e1c28a28843f 0x2122195c4ef1091) (w 0x25fc20584ef15fe 0x13b403288e30957 0x554014406580ca 0x222a014c8e311fa)) (q (w 0x1be445341558b7e 0x15863da87ab09fb 0x10342118e9f1e05 0x13f43c945638366) (w 0x6641f444fd8f36 0x109c2b141998c52 0x1c9c27e8199099a 0x158438285491902))))) (q (q (q (q (w 0xd5a27ec3450366 0x26cc4eb83f71be2 0xa6c3d587a91032 0x16f42a384710532) (w 0xd1427e85071942 0x267227ec985128a 0x15863d485610d4e 0x2d431b80c30991)) (q (w 0x17540ab88a3133a 0xabc0c286191116 0x126c3d0882309ee 0x20842a38493092a) (w 0x3dbc2f785610a92 0x21b42968101189a 0x25142bd867909fa 0x55448a88c3130a))) (q (q (w 0x264c4ba814f11fa 0x194014892b011e 0xa6471897511fa 0x23e26590610151) (w 0x275c1e08a351415 0xe2c3da87a90ee6 0xd5c2138a888153 0x26cc4eb8731099a)) (q (w 0x1db43b983e9092a 0x1c142a488210ed2 0x32ac13880a91aaa 0x2a42838e2c8153) (w 0x230c4c289450716 0x2a02054ca3f10da 0x222c19a839119fa 0x4144c5801f05e6)))) (q (q (q (w 0x30e1698993128a 0x4ba074c0e90a29 0x3a444543e9a07e 0x2454061884900f2) (w 0x24ac02489930152 0x25d44a2857b011e 0xa451f886d11c6 0x2452014c96900ca)) (q (w 0x38842a4404982aa 0x80403d8e62811f 0x12d425983f11146 0x26420184c90b16) (w 0x6148198179114a 0xcd46e9849b1046 0x40432988c302ae 0x40941a18d488153))) (q (q (w 0x85c56a83c7070a 0x375c39b81b3078a 0x1c467e40e98ee6 0x199c4a044fd8f52) (w 0x29f41fb84071b32 0xa6c27e8a99153a 0x1cdc3b98dd701d2 0x15243d489d70f6a)) (q (w 0x2504333835689fb 0x275c6eb829b0a2b 0x1ed43d4877301d2 0x141c054888a8ac3) (w 0x125424b85610a8e 0x25144c282fb09fa 0xb840a789750af6 0x3b5c1658a008153)))))) (q (q (q (q (q (w 0x13322b1c29b159a 0x1dac3cd88190846 0x1e0c2b183c701d2 0x21b41a287050332) (w 0x125424b85610152 0x25142bd82fb09fa 0x1244ba81b3130a 0xfa2024c8e300ca)) (q (w 0x1452054c84900f2 0x3a63b989d71bae 0x1ed43d483f7080e 0x6662a48a99153a) (w 0x3a63da80e90f51 0x375c1f4cdc50781 0x1da44d9894e87ef 0x1c143c18ed707ee))) (q (q (w 0x125424b80e91902 0x238c0da81af0332 0x6d64a2898512ea 0x152438282990799) (w 0x1ec410b8a891ba2 0x1db43b889d70e62 0x3b5c1fb43cd8ed2 0x125c07487050f06)) (q (w 0xf345498199092a 0x25d44c28945036a 0x322c4c940e991c6 0x30e2bd80c28333) (w 0xfdc3748e03148d 0x6d467e8768836b 0x1a40cc80c3122a 0x25142bd80e900e2)))) (q (q (q (w 0x2a44c988e3130a 0x1942bd8dff10da 0x208a034c99311c6 0x23f2054c49b18aa) (w 0x3da44c9804900d2 0xa64b480290d72 0xa4024ce7900c9 0x1a6278814e8053)) (q (w 0x66c48a86811325 0x1dc45078335132e 0x2c9c384871113ae 0x2124471892b1116) (w 0x12403284ef029e 0x13bc0a78f070052 0x30e014852100ca 0x1c244d989d71d89))) (q (q (w 0x1e4424892b025e 0x1aec4c988e31092 0xa402480c30da6 0x1a6a061c02909de) (w 0x932074c669072a 0x19cc68a859515ce 0x367c10786350ce2 0x6661d386c50bd6)) (q (w 0x255a0dac18b0aa1 0x43460d43cd89ca 0xf361e6898487ef 0xcbc61b85fd1aad) (w 0x23e46ca89268847 0x1456527869889fb 0x272a2a8c5ed187d 0x76c67f45618d92))))) (q (q (q (q (w 0x16d62e28d948ac7 0x25aa2e1c4e512b9 0x139448445fd8daa 0x18ee1c48d588c1f) (w 0x17b426e8bd316c1 0x19a62cb859b062a 0x39407685630605 0x2c1434146818592)) (q (w 0x1a9e02f83188d07 0xdb62eb836d0d25 0x138c373c4ed12b5 0x1d166258c588e43) (w 0x1963a2814f00c9 0x36723a2c6d31896 0x1d1636987450a42 0x18e43168b8917cd))) (q (q (w 0x1d142908e690da6 0x1963698c4b00ca 0x30ca3a2c4ed1185 0x39247228ccf04c2) (w 0x26bc384840b12fe 0x13444c980751c86 0x208c29086d30a9a 0x13b42a088490326)) (q (w 0x85a032c74500ca 0x6cc03c8a7d04e6 0x196032872084c3 0xf3a268c4890c31) (w 0xcaa369c57304ca 0x19603284f3024a 0x13ce23f80170841 0x3a32390c35320a9)))) (q (q (q (w 0xfb23a2c5f7082a 0x4aa3fdc119022e 0x1bd2010c12f0042 0x25f2431c1e70826) (w 0x2d6a44ac29b0696 0x1040218d391c76 0x8409780090083 0x87460687090e92)) (q (w 0x229e0c980c88087 0x19142ab85a30b29 0x3c7402f8eda9167 0x23861a89004916f) (w 0x23ee0e68c091591 0x37a49dc5090875 0x12e625c82db022e 0xcd41a6885705e5))) (q (q (w 0xd140ab497d85c2 0x26762d185749317 0x93457c83250b19 0x353c1ef83db04be) (w 0x39d45cc458d874e 0x27ae1a381569397 0x125424b87a113f1 0x2d446e98a5b1352)) (q (w 0x134c56888030722 0x282e2898ae09353 0x3992507c2d91ac9 0x277c4cc4a358b56) (w 0x1c2c3848a451366 0x185a4efc0eb0256 0xc8c5218a538bba 0x23c417982f50d0e)))))))) (q (q (q (q (q (q (q (w 0x151c3d489b309a6 0x3a2c35f8507177e 0x235a573cde50cb6 0x2b9c6df4aef828e) (w 0x41c06c847f080a 0x12246f284030992 0x1745b0843d001a 0x3661dc80db01a2)) (q (w 0x3eca06dc5ad1c31 0x354450d4107857e 0x13c44614ae79dc6 0x173c6e14b05905e) (w 0x69400a8cbc9713 0x19c423d4bd38352 0x6a40d1857288f7 0x19ac35c8bfe9837))) (q (q (w 0x68c2e785769843 0x108427041a98352 0x1abc35886370be2 0x11fc2104c338c9a) (w 0x1f9e3f38896987f 0x312e44b83691acd 0x5400c800f128d 0xbd4085837a98ab)) (q (w 0x13943d94c599ace 0x32a62728bd298c3 0x357a62ac4e518a9 0x13944a34cbd80f2) (w 0x11ea667c7b3198b 0x138223dc4470882 0xdfc741411b8236 0x1d3c7f3875299ff)))) (q (q (q (w 0x289e51383009a73 0x68c0d3823d18b1 0x1c620d3c8970492 0x84639830100ce) (w 0x8f6386875d025e 0x1d761698b2905e5 0x31661ed8a4307c1 0x141c2898d730991)) (q (w 0x2084203893a9a93 0x289a6a7c4d30a8e 0xbcc5668f33058e 0x3ae419a833b0696) (w 0x355609787110ee2 0xb4c61a805b17f1 0x1b8607286e09aaf 0xfac63989d30011))) (q (q (w 0x1c0c37d4d5985f6 0x122430b46fb8aaa 0x27045bc88ee8e07 0x27041114b79948a) (w 0x6cc80d4223948a 0x16cc66a4d5d81ca 0x18c03a882719ab 0x213437a81d90786)) (q (w 0x359e272895f0816 0x1d40f49029015d 0x1ce44054d7380ce 0x11c09486a503d2) (w 0x11f46b987130efe 0xdfc13e871f0302 0x3adc6f5879b0f2e 0xb4c44784d30dfa))))) (q (q (q (q (w 0x102c6b389190c92 0x824426894d0aaa 0x13944af89791202 0x38460a8f7a808f) (w 0x1c4c2cc8129183a 0x365c5b987b5080a 0x1e9a23ec2d30936 0x8b42cc804f01b2)) (q (w 0x25b412682a7183a 0x13947bf85ab09da 0x3d5449781f705a6 0x246446589011d0e) (w 0x1e9c03e8cd4854f 0x9141918f9901f6 0x257c23e8827054e 0x3a1c7aa81f70b56))) (q (q (w 0x246427288cb1202 0x209a153c4ed12da 0x18c03a822d0582 0x16ac48c81f7054e) (w 0x11f6289886e854f 0xa8239ccd5f12d9 0x27044dd8cbb19da 0x4bc38587090f72)) (q (w 0x24bc21d8b810e9a 0x125c59886d71bee 0x25344c68739092a 0x1ce619a896d1326) (w 0x264c405c6d7125d 0x3e1410487389acf 0x299239cc95f1326 0x47c3764a6580fa)))) (q (q (q (w 0x18c1168b25064e 0xb0453287a70e72 0x264c41382fb0b56 0x25e40de81c3109a) (w 0x264c27284ed038a 0x1f40fc8cd4823f 0x209c08f8a2d0f4e 0xa9c68689930386)) (q (w 0x25b402389830e46 0x7140e181bd09da 0x264c278884d1202 0x24bc3c18eb8808f) (w 0x125c59886d71bee 0x1c443b88d5f092a 0x25b44af8079025e 0x26346f384ed09ca))) (q (q (w 0x47e19a8993129a 0x125424b87831aa9 0x25344c68df700f2 0xa44ca8d671abe) (w 0x1e41778541028e 0x264c5c888e7023e 0x47e4c986451b7a 0x3400584cb0239)) (q (w 0x98c2ad81d3028e 0x1e9a153c84d11ce 0x3dec194812116fa 0x30743ae8c15049a) (w 0x25e40e685571bca 0x3de41768263054e 0x246417786451196 0x47e4c9884d023e)))))) (q (q (q (q (q (w 0x264c08f8bbd12d9 0x13943c8895e823f 0x264c08f898311ce 0x3844d68128823f) (w 0x246416982f3054f 0x13944af840b136e 0x26ba39cc8e700f2 0x143c2a549ad880e)) (q (w 0x3c246a749b7892e 0x26cc10e8b4d0f6a 0x3604384870f0e26 0x265436b892f025e) (w 0x26342d38e7915e6 0x260c4738079129a 0x257c39c888f12da 0x21340d584ed09ca))) (q (q (w 0x299620a85508e73 0x3da5dec9b91305 0x3de11d825d04ce 0x13c4023811f0e71) (w 0x752023c9931202 0x2dd208fc03b0ada 0x1c8c48c873983c2 0xd1c1114b758c92)) (q (w 0x1fc4437852d132a 0x1e444c14d4f8a0e 0x1fe616487f89aab 0x99c6afcdcb1aa9) (w 0xe426281d5039e 0x239c272895f05c2 0x13946af895e9acf 0x10146e64d5f84ce)))) (q (q (q (w 0x1e9c64b80dd135e 0x2c6c18d814d0a06 0x25b417087911306 0x1fc4437884d00f2) (w 0x5dc4268079125e 0x130408f856907fa 0x98c1328d5f097a 0x257c27682e1039e)) (q (w 0x1fc44378d6709ca 0x213403c81ab125e 0x3fd46aa40dd91ce 0x162c25985710ba2) (w 0x47e2d684010992 0x47c25ecd4f1019 0x374426807912da 0x359c272895f09da))) (q (q (w 0x37647381ab125e 0x13240bb84b302a1 0x3401d84bd023f 0x7440ea823f04c6) (w 0x1fc443780dd0d66 0x1e417081ab125e 0x3766b388e7109a 0x62406584850181)) (q (w 0x3dc18d8614897b 0x355212ec26704ba 0x14ac36b825d0b4e 0x976272895f0a36) (w 0x21bc07583530fa5 0xa40e8899504ba 0x257c27682e10356 0x239c426807909ca))))) (q (q (q (q (w 0x3ac585402981ba 0x371a12ec84d00f2 0x26ec5ba85698dae 0x1e4603c812f0e12) (w 0x1fc655a8b33025d 0x37922b4c6490ad1 0x1e44014431b8636 0xa606e88e7109a)) (q (w 0x1324259831b1aa9 0xc6e272895f11ce 0x5e40c48d07104d 0xfd474a826304ca) (w 0x213403c896d0636 0x17442b8431b91ce 0x2f32406c5ad0f23 0x162c40642ab8556))) (q (q (w 0x97218dc31b07fa 0xec08f425d8a26 0x75411f8263001a 0x21bc18d86b303a2) (w 0x239c170899504ba 0x3746b384ed12da 0x53c6aa40298052 0x264c272895f0052)) (q (w 0x2802014c8e705c2 0x102c2c240dd868e 0x13c4014411f83c2 0xb2406e40299326) (w 0x264a0e8c91908ba 0xb2480c425d89e2 0x2dca18dc84d0356 0x29dc09746b3892a)))) (q (q (q (w 0x2dd603381e714ef 0x18943e482790b11 0xe1c5c3875f144e 0x3ff22c4c1e51a7e) (w 0x40642c480e501da 0x904164840b16ea 0x16cc197891908ba 0x13944af814f1306)) (q (w 0x6ac4a6898d16f6 0x75a22ec84d05c2 0x19b41338fad1d66 0xdbc70d862d0cde) (w 0x117449789e71106 0xb844c986790a5a 0x1176447825d0052 0x27da4f3c5b30cb9))) (q (q (w 0x2bf4031807503b2 0x3e144c1840b135e 0x192448c865912be 0x1b5c42684e513ce) (w 0x3a0c50689d08cb3 0x17a42c349e781ba 0x134c35989830f2e 0x2f0c0eb8ec31a32)) (q (w 0x3c8c0f4824f1d9a 0x1ca44f3837f071a 0x1bac37186e90fba 0x41046c080e501da) (w 0x74417d84e512be 0x6ac4a6898d1196 0x223c426820905c2 0x265432c892f068e))))))) (q (q (w 0xa44c9845d1722 0x3bbc3aa41d184ba 0x3ac0d5834505d6 0x257c5fe898288bb) (w 0x3ac40584e52072 0xc6c48c445d88ba 0x21bc42680eb08ba 0x11c014825d03a2)) (w 0x299326 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51177428023221085793878941840464576518),(2,9408979023550479835298),(3,140204444541154),(4,19949194611137382822494212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,18790686725),(20,17047003262),(21,5132036476173130536090726915252366),(22,8560104494653659848837),(30,69217054412140212074381445),(32,292764214429294599),(33,215421516510004265364960280601),(34,103374078441400680801665031),(36,1139547610224590935),(37,124826276807620178953437188),(48,59848285179029953738506375),(50,139103321989303),(52,1139547610426015831),(53,13135072653769861390372),(70,15385147562957692182545),(71,3579060207452061884447),(82,1008912431551160473),(83,139650863194294),(84,614075992150516293606721724497),(85,9076870067985173766183),(86,15100870696),(89,4422080338314117699579800034803847),(91,32038674262801896899411984),(94,139104932896951),(97,139103523110999),(105,5071211535724672334564730135298228),(106,99517749076101),(108,41376907135322437705855967366583164980),(109,75264081897717705106325636),(110,4611978786491584626724),(115,1843224),(116,210015244214327),(120,1033125766064871882756),(121,71939794175233697900789892),(123,9445877007603427811493),(126,66497856775238581711151237),(127,6678505071188846551193),(131,127556302217379),(141,4990022472863264961743147158880390),(143,463918594066366505),(144,1121500773102297223),(145,963869838073323654),(147,235846922043400),(154,3210048756537197240351),(160,584376917884796147473245946020),(161,139650796011693),(163,8412530502476195242009),(164,5801467372029653294544076086067214),(167,1139537711398584407),(170,136347965382711),(171,4685909879624235917343),(177,467994533489602041545992814728),(178,62870636581021727692275848),(189,1288056434617212954),(193,9445872513895646904477),(204,77078097843478995083387042),(205,1441221704109490207),(206,8781695141205171814550),(207,15238595941778422685775),(208,8781695141208258961583),(211,138551351337012),(212,139103590449315),(218,77379554490089513994657937),(220,13135468944695325073413),(221,51177306242105847302383458256748167174),(228,292768064666279956),(231,810742502202318980),(233,1026915284316102788),(234,1026919682362613892),(235,1026919682631049348),(244,10846928735012546469894),(245,75566055071188231870718099),(246,10847144912193109417990),(257,819750800968704134),(258,1035923583082487942),(259,1035927981531652230),(262,8194826372417464354146006098804744),(263,9445881521099197178046),(264,103371939267685651202752599),(270,1860034479222349855),(271,572013783363887159),(273,15385147558008749203492),(281,18791604249),(283,11843854627203448094745),(284,18790686727),(286,1042377552047759450284407226393),(288,292768064666525749),(291,25703538775),(293,572025879535607895),(294,102266259734690),(299,1603336999258267693),(300,11363685274753373192237),(301,17114800360),(302,17046904958),(304,10920927384338631565337),(317,1116978473051824149),(323,77380661420849018577494191),(339,671084177931837448),(341,7121294490099111927953),(354,100617461989529),(367,27917623321),(383,995348848325410876),(391,104465886920854),(395,21103644591356310488466182758950354988),(399,1396149423549374502),(400,13134536697922923634724),(405,16644841496),(407,140754200363191),(414,11363649245956488470569),(416,1711436584052023325),(427,63473212927219888730776961222961381420),(430,633901773380005391369460228258),(438,1153060607593291949),(441,1153060607593193645),(444,314467600796917498409010798613),(446,1135011022027219100),(459,210015244214303),(465,1148524020670759074),(472,122607224676495),(474,631417429234187251788138356884),(481,56630687506440),(484,869299743725363377),(486,876630),(487,71335183677961894102401192),(489,314468809722687573442284429332),(490,1148557009912447198),(497,80273342496835),(500,122113314174702019548659741),(501,1491011),(502,887298196832829572),(503,896305396087570564),(504,950348591616016516),(505,124804368744580),(507,125906229543045),(509,1459221259950268420),(513,125358017388676),(519,495452590436966479),(526,391847256133017625),(527,226507784724509),(528,126457663250566),(529,77380661434361466257318050),(530,136905774383158),(532,32038895664264827327799312),(533,99140034721629315506159624),(536,446468079719961639672241948649216935002116),(541,15053020595190753755202),(543,923326993851793540),(545,572017631654584375),(546,932334193106534532),(548,1333091880732491801),(549,986377388634980484),(550,227056064061478),(551,119860593524899),(556,59152694578462176571797440854736879652),(557,13135667103081949831245),(561,1044961022799651021),(565,572025878662840349),(566,1067447680156934276),(569,106390158148574576292544591),(571,56630687637529),(573,140204243116195),(574,9371648620263943970909),(588,1396151622304178207),(597,1117019166525284393),(604,968374535534575763),(605,8080475631340185878675),(606,62569032400989367489888392),(616,9445795929614452318384),(618,5192928284428608849653365537775806),(623,14966907031),(633,1035947775090065607),(637,15385147558010829815834),(638,114855037223830736656498795),(642,77380661434337277001351325),(650,1445725307562475582),(658,9445746397714998100125),(663,1139547059999326365),(665,9445881521098727366875),(679,235853633560605),(680,9076843046387611984070),(684,15436906723),(688,1139547610426417249),(689,2150098843603716459575852614696964),(692,136904567169207),(706,3800421130838347235366),(708,31133049903833238445899823),(709,124809335308436),(710,633902377732338309335967088800),(711,31133566489221897969254408),(712,1261037034399662085),(716,1071984270166769830),(718,17114800357),(719,9408979025199747293346),(730,14020592917858610585653),(734,436899745752383536),(735,69824827285535),(736,1724948482110242871),(737,138555176222806),(741,32947139744644019507281964),(742,391851654045212697),(745,125909249401001),(750,1135037413527748780),(755,1648378493358686254),(756,1648386740299874350),(764,1855518784631529503),(765,1153060607593250989),(766,1157563659410440288),(768,9408979023550479843490),(771,9408947491206262562978),(774,58337533764408135539343493),(775,136901412175926),(783,77380661434338376915804322),(789,1927607717301207090),(797,2398324453952106733576),(818,1711436584052072507),(820,74357498236005666495283366),(827,1144052860663316666),(832,51509734935509093791522633484526100501),(833,7707949546627395224823603049234492),(843,115465919361883271307313215),(848,1157563659545428159),(850,1477236207812550661),(851,74356280566225577106915463),(856,1153061708313116862),(857,53332153065542),(873,71335183677961894102368397),(878,1463706163987136516),(879,91816133959767),(880,118779396986059571631013892),(881,1787965337157812228),(882,1860020734655873062),(883,15101247574),(884,1823994134176776196),(885,1842008532686258180),(886,99516138307731),(887,1769972931565568044),(888,15385147558008749203476),(889,8523260544995784310824),(890,463918595073040422),(891,27649646684),(892,3547445),(893,13209309965288424874031),(894,74355948493304299130757207),(895,130307430326419),(896,3350799),(897,8707908152267560771760),(898,193520556793885),(899,563017030140698653),(902,3449113),(904,3514649),(905,3547417),(907,9076667379610442653865),(908,2150098842696874529921138170052612),(910,3514655),(911,3547423),(912,562980193548083225),(913,136905774579814),(915,3252519),(917,3350823),(920,3449129),(921,19931537416),(923,3547433),(924,1396172513025105961),(925,59487618077575848663061454480952885314),(926,1783483730447679532),(927,307041169708493860410606764060),(928,1819512527466643500),(929,1842030525603495980),(930,9408884439714182652111),(932,292764214429392915),(934,3350833),(936,13825794191),(939,2150190453584585897409895756611588),(940,56631359102993),(942,7121267470701176307860),(945,3547447),(946,16980582629),(947,12987660880253585588321),(953,3547457),(954,4686036011753104982076),(955,8781695141206178586759),(958,3449161),(959,3481929),(960,3514697),(961,14942340130748496445506),(962,15385134050510213890067),(963,14610298737421724516418),(964,3318109),(965,80273342496875),(966,981897982156013608),(967,1026900988382969956),(968,1044961022799618244),(970,121502545141830),(972,188574768013374),(974,864771401797632064),(975,9187523467392112312344),(976,2515281262251981717995589676318748),(977,1134987379439861884),(979,1143994578694602878),(982,3726481021160122458137),(983,8486321976870955196441),(984,3514721),(985,963850593599782998),(988,3416421),(989,3121509),(990,3481957),(993,76169411045732989051043988),(995,3449191),(996,3481959),(999,9445602257236141539471),(1000,269902968788186869195566759980),(1001,2213847999418284015624),(1004,819735405523927094),(1005,1062977070777999524),(1007,103366241173657),(1008,1035908187637710950),(1009,684627416702812184),(1010,1008886589873487968),(1011,10939998260),(1012,1139532215585505332),(1013,657604719426961424),(1015,43985162936328),(1016,2213857015964125831176),(1017,1607853794636169276),(1020,2029380561430705807380),(1021,7932987261437885997188),(1024,233104988913774),(1029,1157564758922084416),(1030,1121522216464916676),(1035,1387141674270367764),(1036,15385039458423552778281),(1040,23623114829),(1046,17114800359),(1052,548888),(1053,1008928926910300366),(1059,572025877991792695),(1064,153948272066585),(1065,123160269340877),(1067,84122639171612),(1071,633901773859710801581002006694),(1073,56630687752199),(1077,2089330854743483207648287756976153),(1080,1603411766250586148),(1081,9445872506202152796308),(1086,80273342496798),(1089,1153060609606557853),(1092,126457663250599),(1096,139101979811997),(1098,4611978777144930369544),(1100,125357547167876),(1102,1032519373351505834276999733268),(1104,2398355975300804935697),(1105,136354073264332),(1106,1116993323170717828),(1107,68009752068149049088393352),(1108,53331011706888),(1110,9335065933273747398801),(1112,391848905266143257),(1113,1121527164602982598),(1114,9408979014204631015586),(1115,140203236565127),(1116,1720563082667606103),(1117,136905708339393),(1118,1396151622304153631),(1119,8560329705973257527462),(1120,140204712976574),(1122,22012256297),(1124,1139547610493526242),(1130,8560329705973257527465),(1136,11363757328498919055401),(1143,11363649245956354228265),(1149,1044961019779252357),(1154,292764215905853465),(1155,9445804950009323200717),(1161,28789907476),(1166,1153061709319733421),(1172,20736843796),(1177,9408969986663605567636),(1178,279253416822431770),(1179,99516809379987),(1181,1010196854899879905402200621122),(1183,9408663734191759048854),(1184,115457101795687043277791276),(1185,1035926876180766772),(1187,136349240836228),(1189,9445872502353862181033),(1191,1788117074393448452),(1196,270245118056013844),(1203,806177322205126676),(1209,762648444787333532176175505428),(1214,6678523079537558298685),(1219,9445804952208077619345),(1221,4685909879623765975069),(1223,126457663250575),(1227,1441187618913443871),(1228,188023401275474),(1229,1540287703248683087),(1230,9187519006130528878756),(1231,76473782579684604398510133),(1232,18858385500),(1233,116010624778388),(1234,210015244755006),(1235,1720444885032951839),(1236,2576128492271751818871424638246940),(1237,27716673606),(1238,47834057613320),(1239,47833453633544),(1240,108313439240333),(1241,3383639),(1242,56630687858696),(1243,193522435891277),(1244,56630687752233),(1245,3383607),(1246,2547993),(1247,279253417023709204),(1248,3416445),(1249,563017030140919868),(1250,563017030409396301),(1251,1071984270166614182),(1252,66498963579883003948712076),(1253,609136625549164755797656281223),(1254,194072325636151),(1255,188574767497271),(1256,22951944243),(1257,170428463505461),(1258,9445795937860856701104),(1259,3383679),(1260,1720444885033402430),(1261,995365345026359356),(1262,11363464594523139842073),(1263,3800421128089433776153),(1264,1153060609405583580),(1265,1143993478645227529),(1266,209461327659056),(1268,274854729019115366590001463342),(1269,4686035998006323879967),(1270,1148557009912299708),(1271,2892119),(1272,3137889),(1273,25703489616),(1274,2941271),(1276,436899747228958790),(1277,2892097),(1278,4685909887870908629023),(1279,3579028674008131797040),(1280,2398355985748044693540),(1281,193520556802065),(1282,136900472274968),(1283,2892085),(1284,140204712886333),(1285,4612122903329531985949),(1287,869295345410384034),(1288,1400655222267109407),(1289,17614096554156082120614521895129235460),(1290,247725470047846425),(1291,135802303979668),(1292,139103053660188),(1293,13208332683068834242601),(1294,228700096462856),(1295,136905774579798),(1296,136349710721076),(1297,1153060608197492924),(1298,1153060608666992819),(1300,262470492037476332793191841836),(1301,1148549309102653602),(1302,12617949331),(1303,896315842521899142),(1304,9445881522747591811253),(1305,9445872513898734166197),(1306,9187518980837935972488),(1307,1148522370866495638),(1308,1108012515215138985),(1309,1107989974219931795),(1310,1387141674538803220),(1311,140754468380829),(1312,58034047723705593212870680),(1313,105015844151461),(1314,3416373),(1315,22951944211),(1316,8781695141206178586793),(1317,572017630178050079),(1318,1148522920622260386),(1319,3137857),(1320,140204713124072),(1321,623993719446414914264226988204),(1322,1333156203773370385),(1323,3383655),(1324,1387177408666705956),(1325,210015244476478),(1326,9445872507302470000848),(1327,314470321470415540720478142508),(1328,1603336999258103813),(1329,140204712927420),(1330,9076843046387612049615),(1331,1144045712428294318),(1332,8707903660211597377704),(1333,3579082729298489434143),(1334,227057674674238),(1335,968374537145335958),(1336,9445804950005766004901),(1337,9445872482559699689625),(1338,1720444884832018511),(1339,247725469846413320),(1340,14020097521897922011165),(1341,1711489362825265212),(1342,10920927384338228887560),(1343,188023401308247),(1344,226503757905980),(1345,869298093920936096),(1346,4685765761687045423142),(1347,4612235510912603635741),(1348,10920927390935567114248),(1349,9076816018191838306482),(1350,17047494782),(1351,3449175),(1352,3137879),(1353,1441187617906696221),(1354,1441221704109391903),(1355,9335174028461703037104),(1356,53331683213320),(1357,436899746759098376),(1358,53331683229704),(1359,9445881522749001547998),(1360,572004985794388021),(1361,1585447395251560456),(1362,14021128846212858519629),(1363,1139514621721690274),(1364,115461875466333),(1365,1148554809681100897),(1366,28253544518),(1367,1711498158918287420),(1368,4612235510914415722556),(1369,1855551774141546556),(1370,1387141674270367780),(1371,1603349094557589540),(1372,100617461989524),(1373,136902083264576),(1374,1441221704109449264),(1375,1396149973036736550),(1376,1139514621251829917),(1377,13134545706772720951337),(1378,572024229395660862),(1379,4686022487208448499743),(1380,1044961022799282309),(1381,9224480046622017282231),(1382,14905446628855839596585),(1383,27918082140),(1384,3514711),(1385,2810167),(1386,10920927384338698674214),(1387,8301904128514842706080),(1388,9335160511064878760114),(1389,4686035974915572940831),(1390,9445602261083559821469),(1391,194068164886588),(1392,436899745752399932),(1393,9445602257235134111805),(1394,2398355985748044693524),(1395,31133566489226846711226409),(1396,1153052362061512877),(1397,21542150152),(1398,53332488675398),(1399,68916667739741308687400985),(1400,9408970004258610659534),(1401,140754200363239),(1402,616568497283720817802066059390),(1403,77380550686333686760734924),(1404,1148555905367113890),(1405,9445872497404247654562),(1406,391851654179627046),(1407,47833453764633),(1408,563017030140600349),(1409,1108009767241474203),(1410,1335320),(1411,5192905994554511962466671706652840),(1412,1387199398966370354),(1413,436899743067701256),(1414,77380550686333686760472748),(1415,1153049059767738449),(1416,153934379556881),(1417,12101528030948404568089),(1418,32038895664264827462058000),(1419,10920927384338228887577),(1420,124830151204892794099327063),(1421,9187550532977523703905),(1422,633901772789227611178028703764),(1423,4686022490505305563183),(1424,103366375415972),(1425,188022327394355),(1426,1040433780048076967),(1427,18790817817),(1428,869298644079460514),(1429,851279847053607069),(1430,4612172457769041362992),(1431,1143993478645817425),(1432,141303955308668),(1433,2531609),(1434,136343804436535),(1435,103366375415941),(1436,99517749108884),(1437,66497856748212035271245852),(1438,227057674494007),(1439,4685765762786892619796),(1440,2398355985746165399560),(1441,92368640614409),(1442,77380587638366978658607266),(1443,210015244238899),(1444,279253416017076232),(1445,139101174407331),(1446,3481897),(1447,2433305),(1448,1720444885033033759),(1449,62870636653085369849487502),(1450,194072326029374),(1451,21542150164),(1452,292768063860973588),(1453,1396151622304055327),(1454,9445881522749001547966),(1455,216195324518277128),(1456,117661570228358),(1457,193520556802125),(1458,30527775260712291088408584),(1459,30527332525343722908581896),(1460,122414069709916001290829830),(1461,153935184863237),(1462,13134536697924198506501),(1463,77380034150468127577997446),(1464,168797668150216573936684183442075429158916),(1465,53332153073734),(1466,463901001544572935),(1467,1338760365869130634451910846971913),(1468,126035128835757662777286697),(1470,1126035161940942995),(1471,27649187865),(1472,292766964349345800),(1473,292766964349476889),(1474,1441187618913329169),(1476,139103724937380),(1477,138555176222816),(1478,2150150844642001512495151921020932),(1479,292768064330924070),(1481,1720444884026400827),(1482,216195324652494856),(1483,1441220604597764125),(1484,9076843046387410083975),(1485,15237582618667453521951),(1486,574474000446768720772995268740),(1487,1153060608666992797),(1488,1153052362061488304),(1489,163279154610184),(1490,1333091880732508185),(1491,6641530511650326749316),(1492,1108003168359571608),(1493,22952075351),(1494,1860047126156468294),(1495,77378373754332164943773841),(1496,77380661164111952100982929),(1497,1153060604975915181),(1498,8117535719683770228744),(1499,226509394747400),(1500,421967749342159459622661963987299036446724),(1501,436899747228794935),(1502,9371981886633818906665),(1503,139650863194285),(1504,125908712800453),(1505,117657945956485),(1506,391847256132886536),(1507,9298023809294114586780),(1508,1117010917370028164),(1509,9334921796641302454417),(1510,869298643609600157),(1511,1026924081684324520),(1512,77379554359460933263442077),(1513,1108013067185864867),(1514,9408947485158948569250),(1515,846783026726225685025485504516),(1516,8486511133003174191143),(1517,17114800297),(1518,2150175605558518084890695901233196),(1519,14094708658021262041135),(1520,1148524019999588512),(1521,77378373722804218773110941),(1522,99517749035161),(1523,1139516821281816738),(1524,1261037034668236808),(1525,9445746397715199426717),(1526,136902083084312),(1527,1139516820879065248),(1528,9076843046387409543207),(1529,1040435979809603759),(1530,77378373745326065200660625),(1531,1153060608667295932),(1532,1148524020133937318),(1533,138003474841748),(1534,56630687506452),(1535,1153060609606852796),(1536,65894242622850078675615876),(1537,9445881518900173889726),(1538,77380661366797577248817318),(1539,124807187701924),(1540,124806717800596),(1541,127558852305022),(1542,3210026233039891406868),(1543,9445602261084834906272),(1544,1040432131183132807),(1545,4990064567963310287404147288637574),(1546,815249400767201437),(1547,106115154485405),(1548,9298023808193663434908),(1549,129757943210147),(1550,1108016912255041711),(1551,103374595022295089096876063),(1552,140204712960188),(1553,572017630178164784),(1554,1612345298225864751),(1555,117659959222405),(1556,1724914395572043824),(1557,9408663735841026490518),(1558,1612345298226176038),(1559,4686022481711024578591),(1560,76775866208404963610247316),(1561,633902377621617324592161013894),(1562,1148524020133961878),(1563,77380661434328480908484770),(1564,9408947493955041632418),(1565,74962477686172243348209766),(1566,9445881518900173586611),(1567,126457864577158),(1568,9297978754048064987190),(1569,77380661402821425928437922),(1570,9298194926832661831741),(1571,5192923327529778987905855465693365),(1572,9445881489758954578080),(1573,139101174259764),(1574,77380587548290036698243229),(1575,1008876141962518583),(1576,6493974569610130817105),(1577,76473265944715673285705885),(1578,1761443),(1579,103366241173637),(1580,9445602263833949544608),(1581,1603372183831986244),(1582,77380587534779238151790760),(1583,77380661434346623454322867),(1584,1121476580557750358),(1585,1261030437598470149),(1586,13208364209366676987945),(1587,1116998822943662096),(1588,1603350193599430733),(1589,15238051037014668599383),(1590,43985028718600),(1591,572025878663102526),(1592,1148557008100319422),(1593,170428463505427),(1594,9408956492909435797708),(1595,77380661434360918649176254),(1596,12618969110135272095799),(1597,13208332681418425950249),(1598,4685864843627626438664),(1599,1720444884026318879),(1600,14611406631727425667101),(1601,29058474009),(1602,9445881522749269713084),(1603,589329584920166268654061821960),(1604,9445881522749135503548),(1605,136347965202495),(1606,14942159953224739758086),(1607,981897982156210240),(1608,22542538801177),(1609,135252682399907),(1610,53199119357155448965939336),(1612,3137817),(1613,188023401275411),(1614,210560637722650),(1615,208924121587772),(1616,139104865722574),(1617,9408965508355497582782),(1618,1720444884831576111),(1619,572025878662783005),(1620,1121531562716618915),(1621,9445872497403442348194),(1622,16643702808),(1623,103366375415956),(1624,1148557009711120606),(1625,139104932896988),(1626,1139542110049312935),(1627,9408839382824302059682),(1628,11252991316006586122306),(1629,170427993694255),(1630,53331682992153),(1631,114859759342597481028878381),(1632,14020088501504192159789),(1633,1108007568553853078),(1634,118207298977924),(1635,1139516820879220884),(1636,9445881511203122577584),(1637,11363649242107861958661),(1638,22951944199),(1639,80273342496854),(1640,16710811672),(1641,77380587498732848476881044),(1642,1121489227089059976),(1643,157233451491359),(1644,1153061707843354814),(1645,120960709066900),(1646,1261037035473543173),(1647,1477224662940590105),(1648,14094897809210108289103),(1649,14020088513049668231213),(1650,1441221708136063035),(1651,1477234009393643528),(1652,108312969494662),(1653,1441220604597854239),(1654,14021128846212858257453),(1655,9334921796642577653922),(1656,153934379556871),(1657,9297974246605583335548),(1658,1771072098453726330888),(1659,14094897809208564785231),(1660,990910128676315293),(1661,1720513058646966399),(1662,15237582618117697716228),(1663,1441256892508151861),(1664,77078356174457771444789393),(1665,1153061709319471277),(1666,64682217385383967114846249),(1668,140204712886460),(1669,33551602663459632861003820),(1670,6509764625),(1671,130307430326404),(1672,74357719596934553157623974),(1673,704536),(1674,1044962122311065775),(1675,1139516821281841314),(1677,9445602263833748308143),(1678,10920936392636995239944),(1679,53332488298521),(1680,1950128466028929083),(1681,176480140083262),(1682,1153027619290603581),(1683,2398355979150169522201),(1684,37782510824074426181738525),(1685,9408947493957323702462),(1686,1116978477883990077),(1687,210560839303228),(1688,860257356205531228),(1689,572024227247931452),(1690,74958086753002731998486536),(1691,1400689311489646623),(1692,11400551763843150684201),(1693,1153060608197230779),(1694,2398324448454548594696),(1695,11437445232199360462895),(1696,8412562074958963245224),(1697,136905708019881),(1698,9187518998430524686487),(1699,896320791733649543),(1700,63475837468670134038831197),(1701,2150158270771006118245676664365097),(1702,572025878663102524),(1704,2941239),(1705,154485544902694),(1707,1148524020133961863),(1708,93694038664112275101630468),(1709,13209454080476299665487),(1710,454892702174224403),(1712,77078245480477032680317118),(1713,193522435891229),(1714,106115355779234),(1716,9408979023550479769762),(1717,138000857333908),(1718,140754199961769),(1719,9445602263833278390417),(1720,1765480330611507246),(1722,869294244891959444),(1723,1153027620096704657),(1724,292768064666525746),(1725,7674638256168252850309),(1726,609136625549358428175966994566),(1727,69823350890544),(1728,5838675975),(1729,2941209),(1730,572024230268117084),(1731,210015244755054),(1732,66498484090639526938181777),(1733,9445881521099733713071),(1734,140754603188429),(1735,4523492377869821477881241731743884),(1736,64680704482127553788846088),(1737,1148554809681158351),(1738,14020088513050138124341),(1739,23623114769),(1740,262470492369517728868474404903),(1741,1139548160517742812),(1742,1153060609606852828),(1743,1148544911525945506),(1744,463924093772234760),(1746,53332488675410),(1747,563003285909954620),(1748,572004986130014263),(1749,76775202125622708045914244),(1750,67626475421783),(1751,563003285909987388),(1752,122113314174702019078856733),(1753,8412530547011919970436),(1754,120960977502356),(1755,9335174023513095176360),(1756,1044961022799421613),(1757,6493974569610265034833),(1759,17181909223),(1760,16644251744),(1762,14905446628856040898589),(1763,140754200477925),(1764,10920936384940078211079),(1766,9187519006128649724039),(1767,139104933036261),(1768,193520556679197),(1769,4685909891720206098463),(1770,9408979015306290380975),(1771,1441221704109383721),(1772,136900472651816),(1773,9408852909568585629841),(1774,74357424264358147099312296),(1775,1035897740129394743),(1776,1130473331968671806),(1777,633901773380063927714825642046),(1778,1121527164602982497),(1779,140754200355045),(1780,484580037223544979833145699940831188074540),(1781,495452590436966470),(1782,544759510679549845812714504325),(1783,1603411766384828452),(1784,22951977047),(1785,1603340847884836900),(1786,53332488708183),(1787,68725987041367),(1788,14020966716625669070893),(1789,9224480049372071608498),(1790,572025875844030490),(1791,16980025501),(1793,188574767521847),(1794,68010194790009567702106260),(1795,9335174025162362724533),(1796,1153061707239112879),(1797,22951944259),(1798,139104933036201),(1799,1860056470931382303),(1800,1153061709118496990),(1801,9445881514501254799550),(1802,1153061707440578750),(1803,1603336997177827369),(1805,1153060608667033757),(1806,77078097838972647616594086),(1807,9445804952206936891567),(1809,139104932520105),(1810,1139548160517439645),(1811,9445872513899807908013),(1812,1612349146651181143),(1813,2251609936497299083896645445173292),(1815,4685909894467978453023),(1816,227054990057510),(1817,1720444885033033783),(1818,1396185707164639263),(1819,122608030015634),(1820,1441187618577842207),(1822,292764215704543258),(1823,1139538264443338916),(1824,1040457421158785193),(1825,18790686737),(1827,1153061706366836926),(1829,837766849014022289),(1830,1612349146651205719),(1831,188571613446212),(1832,9445602264932789985425),(1833,572017632325795902),(1835,108314043498660),(1836,62871706577752443885592712),(1837,7563957791726800871560),(1838,1153051262549876912),(1839,1117020816129425449),(1840,9076622340864584368191),(1841,609136323133350497794323972231),(1843,9150157071043290169397),(1844,1139536614907412668),(1845,7932955736241568268438),(1846,140204712960220),(1847,139104933036264),(1848,8523359632990726799510),(1849,1144037465621381325),(1851,990907379897245849),(1852,16980582631),(1853,123314344747334449559617602),(1854,262474118076966323544475885574),(1855,1148538315932745878),(1856,1044961022799282325),(1857,1441220604597878837),(1858,8412679160296561352741),(1859,1040435979809628329),(1860,123323420585954960200024130),(1861,1040435979809603750),(1863,15238055566999756136503),(1864,9224412492627606724791),(1865,1148545463832068262),(1866,887308094182588581),(1867,71637415128336662732808231),(1868,9335174033409303806120),(1869,8412706204991989383300),(1870,886453927976544622506294968326),(1872,100617461989533),(1873,1720444884026253343),(1874,981897982155882520),(1875,227054990114871),(1876,77380587633858430155210914),(1877,1134986279256858705),(1879,14094852773211485511735),(1880,544759510679549845812714553484),(1882,262470492037476332790507159556),(1883,56631627538470),(1884,122113314174702019414515753),(1885,77378373754336014173970577),(1886,9408979025203304079522),(1887,11363649243207575085076),(1888,1044931881915957381),(1891,38387158300404966188187652),(1892,15089733919008555704326),(1893,1648378493358686257),(1895,77078171616918101954863252),(1896,77078245444448234050519202),(1897,990907379897245829),(1898,1022421581635739802),(1899,14905541226988472623148),(1900,70126220897294127646212265),(1901,140203236565158),(1902,1612356293946564646),(1903,9076870068535266394247),(1904,6004321182253595136336352428212229),(1906,9371761222899616219262),(1907,9408965514403885097150),(1908,2150190453584401461496005454520324),(1909,28791414881),(1910,15089914069593136472110),(1912,1860056472005304382),(1913,1121513965094060166),(1914,11363464594523139940357),(1915,20771337592410081520240230993746149422),(1916,119688342114800850189107244),(1917,1035875746742345758),(1918,193528878342224),(1919,115465033918169381509677135),(1920,14020088513049668362285),(1922,124829855588569268135583809),(1925,6752310062980900307046),(1926,136900472733736),(1927,74357498236005667501957255),(1928,9076667379610442629270),(1929,49183504813245866964854251157456994308),(1930,11363487112520941248532),(1931,123315119627687931564097602),(1932,2150098845719558013830938960642052),(1933,210015244230715),(1934,140203236565190),(1935,9408695262138332397718),(1936,2150098845719558013830939430526982),(1937,14610298723676822274079),(1938,75264709109552351511199879),(1939,9408870922864898834484),(1940,1153061709118496958),(1941,9445881521098123124919),(1942,1139548710005153988),(1943,129757876101316),(1944,11806335077677747380245),(1945,14905446628856175190060),(1946,1135026966690889852),(1947,1035947774888738918),(1948,9408708777335999340706),(1949,6678405983749633261592),(1950,11806208975238779478053),(1951,14905446628856040955950),(1952,12148039828),(1953,66497856775238581576958099),(1954,15385435793333240111145),(1955,102266461036706),(1956,1031427681043259561),(1957,188023401275399),(1958,42540468506034024322636842729393782940),(1959,981897982155915292),(1960,11363649248705133297709),(1961,1153060607593242805),(1962,869299743725289634),(1963,1040432131384615062),(1964,89168609670513698986409990),(1965,10847144917140509089798),(1966,1040435979809603753),(1968,1040432131384664214),(1969,9445746397716005118112),(1970,1013416031312691357),(1971,9187518997881305768086),(1972,17249050688),(1974,77378373754336014845100192),(1975,9445872497402972487837),(1976,463926292795506726),(1977,75264155684703895750516887),(1978,633902378470293655521213210786),(1979,9150157071043290112029),(1980,9372053975570247237780),(1981,58035486812987758201766036),(1982,1121492525825441925),(1983,75264155630643656852258966),(1984,70126220681077909587943504),(1985,428359293447726618612752400430),(1986,140754200354985),(1987,136349105725449),(1988,9076843046387410395302),(1990,18445188565120529758305334745335291919),(1991,1116984526607818884),(1992,1139548160047980764),(1993,139103590228131),(1994,7121298999746992775313),(1995,495452590638293074),(1997,815247201408360596),(1998,9482747976646218530880),(1999,1148554259522642124),(2000,609136625549358421578226147490),(2001,122113314269300151913250857),(2002,3579082725450198777904),(2003,74356280534697629862477956),(2004,1035927981732978822),(2005,1153058409173934249),(2006,1153058410315161769),(2007,1121496371229933622),(2008,77378373691277921869865113),(2009,127555161366691),(2010,2150098845719631841347876782391300),(2012,1477234008789229576),(2014,8523265057398753345686),(2015,136904834859108),(2016,9445881522749001294014),(2019,436893147071717396),(2020,9445881522747994546338),(2022,1139547607807819828),(2023,74357498236005667501695111),(2024,77380587539267994372153506),(2025,9445872504002324308144),(2026,9445872513898667016349),(2029,15238051037014467272791),(2032,1153051262549614759),(2034,9408978992213727133853),(2036,9445795942808659026095),(2037,227061969641527),(2038,571992890830938150),(2040,1139540462795194525),(2041,15101067328),(2043,4685936913316963606569),(2044,1071984270166769703),(2045,11807303351597028188180),(2047,1139532215585407016),(2052,1130507972356915350),(2055,391848905870336048),(2057,124809201172684),(2058,1153060608063275196),(2059,1843230),(2061,238710573137821715),(2062,3726481021160122425364),(2063,945892580172179107348673470508),(2064,47830433693715),(2065,47833453633556),(2067,136901412257846),(2069,77378373722804218773086353),(2072,136349643186263),(2073,8117414157133615865989),(2074,67405252188283597323616392),(2075,270246217768968212),(2076,1153058409308151977),(2080,391846156487041044),(2081,860289795288826018),(2082,11807060257823269552159),(2083,15100985398),(2084,71939646596769812619509894),(2085,9076870067984973611171),(2086,1153027620231151785),(2087,170982581944382),(2088,292766964819337247),(2090,270246217769000985),(2092,27716804695),(2097,4685864846376405737503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35f2023c0791a39 0x1ccc53e41d19f9e 0x12f4008431b80f2 0x5ba22ec52b0a36) (w 0x5422c3c0d101ae 0x158a0a8c17909fe 0x32346d844ff867e 0xfee22883fa8cb3)) (q (w 0x1ba2228c5571339 0x34e4477473381ca 0x12bc5c647558592 0x1c8c57a88b2911f) (w 0x1b0c66448b38aae 0x38c45f884d2933b 0xa4c05c49e79366 0x27de19183b68527))) (q (q (w 0x23dc4a185551bd5 0x2d742ef84f1029e 0x23c447f86b70c86 0x17e2506c8f509ca) (w 0x21dc47488eb1356 0x1a3c52683a3066a 0x1e543358897123a 0x13c4479814f1286)) (q (w 0x139447886b709da 0x3c9c2fcca0d11fe 0x16b47a68bfe8f2b 0x14b43f48fc1116a) (w 0x19ac32188970f2a 0x17e62fc88ff0d6e 0x23da3cac7b10f7d 0x17e44808069043e)))) (q (q (q (w 0x373c47f45f991fe 0x12671180488fd3 0x22d647f86490fd2 0x232447a86df10bd) (w 0x23dc70685b30c5e 0x17e447586cd00d2 0x1a647f88b511d2 0x1a40618e990fd1)) (q (w 0x1394478406991fe 0x3f4a034c0690bf3 0x2c08746df894a 0x217e0c48d768fd3) (w 0x31245ac32f11d1 0xc3c102875100a2 0x123430282691b1e 0x1abc356865d049a))) (q (q (w 0x377431c82d905b6 0x40ac1ef83d906fa 0x20b436086430586 0x11dc47b4751874e) (w 0x16cc41688cd11ff 0x190c360865d11fa 0x13c44194a0d91fa 0x283647888fd141a)) (q (w 0x289e3218c031635 0xf622b1c2cf0ac5 0x13945064a0f941e 0x31247d84a0d91fa) (w 0x1b5c6df4af5830e 0x23c42df887696f7 0x24047d688b50c8e 0x23f42d986d7141a))))) (q (q (q (q (w 0x1bd474b86148c8f 0x23dc125840b0bbe 0x139457988b511e2 0x1b5c506890100d2) (w 0x191c47e85b3057e 0x1b5c6df88fe8c8f 0x13c44198647119a 0x191e47e84e511e2)) (q (w 0x2fd22e0c5c11349 0x19da155cbe30556 0x22d658186410a06 0x23fe1568be71fa1) (w 0x37a506cc291349 0x54c42b40df85ba 0x215e3288a6485bb 0x29965e085d11e5d))) (q (q (w 0x1b8a149c4910525 0x2d82579c06f00ce 0x38425c3cf1d116e 0xe2c34c4b8d8d8a) (w 0x266e4cd8a288d33 0x23fa5c8c3910d39 0xc2c27048ff8da2 0x10f4739430b8c7e)) (q (w 0x2f8e3268cb08c7f 0x2f8a5f8c2c31d75 0x215a5f1c5f10a76 0x1a5c34d48578b42) (w 0x300e35c8d8c8d2f 0xc52614c64d17a9 0x312632a82db022e 0x261a57dc6d115f5)))) (q (q (q (w 0x32a4c3c2c30db2 0x1fa264bc18f0586 0x100466d47e98026 0x33663628cd89963) (w 0xf141e3838d1ded 0xa4454f4d0799d6 0x2a7e33586af1d52 0x2a7a68cc4950a91)) (q (w 0x28ac7684d1d8d72 0x353e14780b89457 0x136e26b84db0d69 0x410a370c0ed0dc1) (w 0x2ae2191c32304be 0x70c0fb85ab005a 0x3ac1a99040805b 0x20f407588609aab))) (q (q (w 0x1cee2bd873a9abf 0x3b6421e847f14a5 0x18f460a82a91472 0x19142d984e51636) (w 0x2ab655687fe94a7 0x121e5b084871ac1 0x35861ff809508dd 0x7f40d082910631)) (q (w 0x45c5b041a18ca6 0xca407d8cae9acf 0x155c32984b50c82 0x3ec17b4d7385a6) (w 0x72c2b9826b1aef 0xb4c2ab81fd049a 0xc526becd730032 0x194c6be82d301a2)))))) (q (q (q (q (q (w 0x15cc13582f69b1b 0x359c0d04da38396 0x12246c68da3049a 0x35cc6be88bf0b2e) (w 0x155c32980130032 0x68c5c4401385a6 0x1e4400b41a1918e 0xcb432084b31782)) (q (w 0x164c5b0805d0632 0x34546dc824d05a6 0x17b43298bd30aae 0x8040e68946865b) (w 0x15d456483ec8913 0x17fc19784888b27 0xcb42cd82010b26 0x194c5e985570026))) (q (q (w 0x8042c98ce90ae2 0x4c2ab832d0b36 0x164a196c65317a6 0x165410083ef039a) (w 0x2f4c00985570b2e 0xcbc4a344898ca6 0xcb4244459b8bfe 0x15c42cd8594865b)) (q (w 0x164c0e68ce907de 0x4e32985570026 0x165c2ff832f1185 0x155c00981a51836) (w 0x106c78740138ca6 0xcb400984898ca6 0x12dc56c40138aae 0x4e2d08012865b)))) (q (q (q (w 0x30c22c9c1191821 0x16561698b39127e 0x15c22cdc9c114f5 0x106470e47919782) (w 0x19da45fc2010ca6 0xb6452148c7848a 0x2b6607d8f3a94f7 0x1b8a60dca4511dd)) (q (w 0x22ca618cc6319e2 0x3b9426448b38b46 0x6d26b3c9011da6 0x62c6ed41b5894e) (w 0x15242848bdc9ae7 0x28a25eec8210a8e 0x3d6c1814d7d936e 0x95433f4d8d8602))) (q (q (w 0x361a1dfc34b077e 0x22ca6d1c9a504fe 0x41456c48b38af6 0x183611f860c95b3) (w 0x22b207ec18501f9 0x2d2c67745278a4e 0x23ee08688fa915b 0x15425a5c6b91a05)) (q (w 0x1af47e445518b42 0x28c635c8a308d7b 0x187a5a2cf931689 0x1adc211461f8d72) (w 0x66632781988847 0x342a01ec1090079 0x17842074cef8b72 0xd76368835c881f))))) (q (q (q (q (w 0x1652359c4070d65 0x382c4a745959e82 0x340e072901a929f 0x1e82623cc470d25) (w 0xd34505445388a6 0x19a632986688f43 0x14ca27ec5b709f9 0x12ea299c6c30ce2)) (q (w 0x293462144bb85b6 0x28e47cd4c438c9e 0xa0c2cb4d0b8ca6 0xa0e325863515f2) (w 0x1a5e78b87dd0d2d 0x66a60cc23b1831 0x11ba6d8cb51149e 0x157a6dec09f0bb2))) (q (q (w 0x3d541884dc384a2 0x27761a989dc9b97 0x203400b84190aa1 0x5d220cc6450aae) (w 0x34bc34c4175812e 0x348c0cd45518716 0x174c12646998722 0x10b22e9c63d05b2)) (q (w 0x10721fdc42f07f6 0x1b741fd442d8712 0x10be13f874087f7 0x35b236ec57f1171) (w 0x7dc334480d8dae 0x1c4c3da819e8cd3 0x6bc1904d238e12 0x1afc2f58a26835f)))) (q (q (q (w 0x289e3628cc88643 0x25ae4b584ed1321 0x29ba664c4f11321 0x14b467c4a6f85a6) (w 0x2c2e03c8b0a9a5f 0xa6c1a585c91659 0x376e3128a60965b 0x1a5c21a8aa50861)) (q (w 0x101c67344318dd6 0xcec1678d78886b 0x26ec4d98c78859f 0x31e660e8ddc954b) (w 0x2b1215dc2bb1c95 0x3bfc1ab4ce78722 0x26cc4eb8dd71e02 0x1eac3d487731382))) (q (q (w 0x20126eec6610f6a 0xd5e1ab8a291a42 0xd2c14d89e51e01 0x26945278dd693cb) (w 0x11cc3c18ed706ae 0x23e46d285091bba 0x19844f289c511da 0x191c47584ed11e6)) (q (w 0x293c6d14d2180d2 0x1ec40cf4e019bae 0x3e92705c7690ee2 0xf0270cc34d0a26) (w 0x364c5c34e1d8716 0x38862498ae89b27 0x339401281ed0419 0x1cac423812b1c02))))))) (q (q (q (q (q (q (w 0x3dcc7bf40258002 0x2f5c5798025119a 0x125421d87830f0e 0x2a3c3d88a470a92) (w 0x143c3b987130e6e 0x20143ff88030a12 0x2c6c2ef8d871b0a 0x198442388e90b4e)) (q (w 0x225c47880071202 0x20cc03488ed11f2 0x191c47584ed11e6 0x89a012c4e50af6) (w 0x253c16083f918b6 0x1ffc3c38811151e 0x37dc4e287b70936 0x198458c8f81134a))) (q (q (w 0x3d74480837f0d66 0x23e481c81f70d7e 0x1a427688f311da 0x2a720f6c8f10b4e) (w 0xd5c106c495080e 0x27944e284ad0e57 0x23e43308d211c02 0x13b4479806911da)) (q (w 0x204603c864711d6 0xc845268e211979 0x204448086bf0bd6 0x20cc44b81ed119a) (w 0x169c47a84ed11e6 0x1ea43b341ed91e2 0xdfc8078ea7052e 0x240435f85eb0642)))) (q (q (q (w 0x23c40f688e9108e 0x23ac27688f300d2 0x155c27285a70c8e 0x13c4012863d0aa6) (w 0x7b625689f8804b 0x144c6b6804311d1 0x23b423b8aed119a 0x23ac27688f300d2)) (q (w 0x20cc35f88770c8e 0x339c28989a88ecf 0x1d9c480866110ee 0x1a447688f91286) (w 0x23ac27688f309e2 0x9601288f70c8e 0x1a619d834b14bd 0x662012c0250bf1))) (q (q (w 0x2be474845f98b42 0x33c0be4647849a 0x115433e40af815e 0x27a20bec50f0a86) (w 0x9b423644558a12 0x11b6028820684db 0x263a012c02511f9 0x19d4199448b8916)) (q (w 0x23fc5e78d648667 0x256a2a1c2bf06d2 0x288c62e467589e2 0x20463678a5c8ecf) (w 0x3d8a419cbe10049 0x2ca401248778a6e 0x23365fd8882912f 0x33ca474c3690049))))) (q (q (q (q (w 0x16846dc48eb81f6 0x3a0417c48ed8aae 0x18c42ca48f1980e 0x380c4e88d7891e7) (w 0x23de29d8c7491eb 0x158a47cc9330049 0x2f34433456385a2 0x17cc01283d90f5a)) (q (w 0xb4c16c8d651f7e 0x20b463c88dd058e 0x1b0432e83a71926 0x1d4440f47ad8c9e) (w 0xe9c6498ebd0ad2 0x15543848e430c9e 0x31e41698deb1356 0xe9c3d6857b0816))) (q (q (w 0x26923a8c64f0bbe 0x150c1f047ad848e 0x15fc269481f86d2 0x1dd633087748aff) (w 0x22ca3abc0e50ead 0x18b444148b38bd6 0x240669b8e3491fb 0x2c32499c92913b9)) (q (w 0x188456249438bbe 0x3ec6d9498f9b4a 0x30d46ab8bc3023a 0xb343c249a985a6) (w 0x1e165078b06859b 0x92234c4690bb9 0x13c1874a0f981e 0x32dc0124a5d80a2)))) (q (q (q (w 0x229e16188a6960f 0x5461b5815102dd 0x920b7c58d0331 0xda43b34199982e) (w 0x37b21b4c6d1115a 0x19b42e78d0f006e 0x3ac201bc8cd0cde 0x140c19884c90dfe)) (q (w 0xa52198c1770c6e 0x28a20fdc1fb0162 0x4747bc439f873e 0x212a08ec631096a) (w 0x3ec3f245039992 0x1bfe4d5874e8b1b 0x409a3b3c9eb10f1 0x3b450948798ac2))) (q (q (w 0x2a3c59182e2915b 0x361c40287ff0df2 0x2c6634a88b29427 0x246401287671205) (w 0x409c43c89171632 0x24623b3cde70dae 0x2c6c2ef80071b0a 0x2c662d18557204e)) (q (w 0x2c6433088b31231 0xbca58cc879122e 0x36e4595824d05aa 0x144c42c810b0bde) (w 0x21e448b889b1632 0x168c2ab90271636 0x375c3a147678ece 0x1dc434b8f151726)))))) (q (q (q (q (q (w 0x348c24b8a4513ae 0x3f1c38587090e22 0x3e8a43cc0790262 0x1a5a58ccdd71e7e) (w 0x382c4eb87b11042 0x1bac58c87690ee2 0x21e407680e50dd2 0x2524272895d1b02)) (q (w 0x177c2bd88799312 0x155c58d8007132a 0x239400980250b46 0x174e2e986689647) (w 0x684278884b1646 0x6862ab85a31a2a 0x3eac3058fb30ba5 0x174e2ab85a31a2a))) (q (q (w 0xdfc1008d471b99 0xb1c16d80dd19d2 0x2c8e0d58013004a 0x2cea594c6451e49) (w 0x34406b87070982 0xdfc28a8e8281af 0x2ca41f680d70626 0xa433089eb1646)) (q (w 0x15cc53486d30076 0x177c32285ff0ae2 0x155c58d85d3000e 0x35e00980250b46) (w 0x379a260c9eb10fd 0x168c3228ca901ae 0x14564f5882a81af 0x212a06bc0d70341)))) (q (q (q (w 0x3dcc7b341a189e2 0x1d9c2b080d68da7 0x361c641880481af 0x168c58d88d10bbe) (w 0x1c4978561125a 0x174c27888370aae 0x35c2d185571636 0x254206bc7670ad2)) (q (w 0x155c46445d389da 0x36c444045a38b46 0x25b4534c3471193 0x4c01284ed1242) (w 0x2e2c2ab80070ad2 0x35e06b87670b46 0x18f446a84dd0da5 0x7dc3228311061e))) (q (q (w 0x13c441a46d38b56 0x23565238c308ecf 0x3502591c34b0e85 0x2ca60908bbf178e) (w 0x2cee2898dad0e0d 0x2fca5c9c3ad17e5 0x14243954bbf874a 0x19846a68e01138a)) (q (w 0x27141398d98978f 0xa6c14c8bdc979f 0x11625f0cceb078e 0x10d413084490c4e) (w 0x1cc452c88ef0a12 0x29143dc8b790efa 0x1e40d9876b0eda 0x2bcc3598786886b))))) (q (q (q (q (w 0x132c6894b7981ca 0x303e2658cd0980f 0x210260bc1470049 0x13c44154c5b89e2) (w 0x31d6278883e98bb 0x25b2649c4e512a1 0x3842c580071192 0x2064175850707ea)) (q (w 0x6cc16f8a450446 0x2e2c1a384f1107e 0x13944a889610186 0x2482111c20901ae) (w 0x2e2a111c22316f6 0x20b44b68e2314d2 0xb7e485822311b2 0x236416f880d1241))) (q (q (w 0x3e9a111c90b0446 0xc8c5248caf01a2 0x3d5c74382d30c16 0x2d442028aac85bf) (w 0x45c3e189511a16 0x8b402783f301a2 0x3d5c440866905be 0x22bc0fb8e87005a)) (q (w 0x191473c85fd05a6 0x1b5c490882d12da 0x20722fec5a7065e 0x1664450860902ca) (w 0x804594804f00aa 0x1f947d3883f0722 0x38406881331102 0xb4c45780d71b66)))) (q (q (q (w 0x20b44b686451cf2 0x169c19786d71242 0x88c01285fd11b2 0x324463a41339216) (w 0x19143e1831103b2 0x39e42d3832f0dae 0x6ac16985fd11b2 0x351477941659572)) (q (w 0x4340b28b2b03fa 0x4cc006800b166e 0x242c1118025115e 0x3044086858c8267) (w 0x163616986450b2a 0x3443f28fa70eed 0x34616988af1b66 0x4345f98b2b02c9))) (q (q (w 0x182c0688b370646 0x1b5c2fe858d0266 0x88c01282d3065e 0x35c32288af1216) (w 0x18d410740d18b4e 0x342099c0070bd6 0x51c41a40d189da 0xc6a0b2c90909d6)) (q (w 0x1e44d784051ff2 0x24642f584f1106a 0x83e06b890d0b4e 0x275c3c08a610861) (w 0x1cd43dc89c1059a 0x76453e872f0e5a 0x1014203840d0b32 0x88e03c86610af6)))))))) (q (q (q (q (q (q (q (w 0x29646cb81af1629 0x1ee43d482610892 0x1e4c4d987370df2 0x154c11184cd0f36) (w 0x24441f585a71636 0x83c06b890d0366 0x338c73e41af81a2 0x112453e8a59008a)) (q (w 0x1be44e08a8f04c2 0x20143fe87ff0e6e 0x2f1a022c0790366 0x177c0d78347112a) (w 0x15ec03c80451b0e 0x24340d9891107d6 0x83c33080d101ae 0x92022c60f0ece))) (q (q (w 0x3774239416582ca 0x27142848357035f 0x19846d28e0113ca 0x88e5388b0c841f) (w 0x349c595829705ee 0x10142cc81d90512 0x1e444d810b135e 0x282a1abc37f0bd6)) (q (w 0xdfc1ab88591882 0x246400383210c7a 0xfac2788835041e 0x59433c890d1222) (w 0x9445d890301ae 0x34432285a7008a 0x24441f5820e8863 0x10c435f89191206)))) (q (q (q (w 0x191402281651176 0x35c48680d10b4e 0x38044e2872a808b 0xd5c42c420f93ca) (w 0x1c190863d0e0e 0x1e410789190d7e 0x22ec25689030ece 0x169c322802502ca)) (q (w 0x19e448883eb01a2 0x11431080d7121a 0x8340768eb482cb 0x1e45b389c51b02) (w 0xfac06884af095a 0x11431086291222 0x183c0b280d7121a 0x1b5c7c240458ece))) (q (q (w 0x83e02288cf02cb 0xe140018a0717b9 0xe1a38b3f071e 0x10ec76b8e0b1d05) (w 0x3b407286eb0dd2 0x360433089c50006 0xe1a38d4d0a12 0x1ec46c38ce113d1)) (q (w 0x3c043f687f513ae 0x271428480030462 0xd1c27289091a9a 0xd5e330891107d6) (w 0x67c2a389c508a9 0x275c3308d871b46 0x67e3fa87b10fda 0x8ec218c5ef14a5))))) (q (q (q (q (w 0x216422ac10b1f36 0x19841ab80250e0e 0x19e444d857b1f5e 0x11446780d7121a) (w 0x83c48180d10ece 0xc0cf8f00808b 0x83e38388588007 0x1160228e79122d)) (q (w 0x1e444a8dd717b9 0x1bac22d869686af 0x3b43dc89d70f62 0x33d4397872d0e6a) (w 0x36040d98d030892 0x2f72224c079041a 0x2d343da8a5904c2 0x1c2c3878713148a))) (q (q (w 0x3c4a22dc079112a 0x407a239c0790472 0x1ba2257c7ab0ffa 0x1d0451480ed0822) (w 0x270452c82eb09fa 0x271428484af148a 0x35744e189e51c02 0x940d98661068e)) (q (w 0x10dc0d743e787ce 0x29644778cef0c52 0x27142dc84af148a 0x6cc1f38a1313ca) (w 0xd1c4e185091c02 0x361a0d7c0250cc2 0x1e0c4f48b19149e 0x143c28489ad1c02)))) (q (q (q (w 0x6bc4e1893912e2 0x1e43308025068e 0xf9e5228a58835f 0xc6a208c49316e5) (w 0x1e45af8df7179e 0x10de33089270366 0x10562f684150b31 0x42c2ca8bc31b65)) (q (w 0xd54646842e89d7 0x36045858ac50682 0x144c0cf89c31b0a 0x1984493891b10b6) (w 0x10be16984ea8683 0x10bc0128437135d 0x15ec272891f0682 0x1b2449680450c8a))) (q (q (w 0x1e410480d1024a 0x35c6df86d71246 0x10de13f8cee8683 0x3b0451c8c151b55) (w 0x134c1608405044e 0x358c547881510b6 0x26943d487ff1b2e 0x247c1bf830918d6)) (q (w 0x191427286d31efe 0x227c35f85a701ae 0x1bcc06886c9125a 0x36fc36b834111a2) (w 0x36fc36b8bed008a 0x164c1f986688613 0x31242d382d3005a 0x11ca1a0c04503ee)))))) (q (q (q (q (q (w 0x1c2c397877b118a 0x1dbc1ab44eb8366 0x11cc39a8b4d0f62 0x1ee452c8e1708b6) (w 0x39407684eb148a 0xd1c03c81b30fa6 0x254c41e88d7182e 0x34406b857b09ca)) (q (w 0x1f0a1abc3cd0612 0x2e7407d80d91a16 0x22ac16f822d009e 0xb47438f570682) (w 0x169c322802505a6 0x36fc36b86c901a2 0x21fa016c04503ee 0x34401689eb09ca))) (q (q (w 0x13c41ab402d8612 0x36fc36485c3005a 0x20941198cd4805b 0x31ac38487a91b2e) (w 0x11401681a103ee 0x3660688dbf0d92 0x23ac6d9801f1d8d 0x15ec169842f1652)) (q (w 0x191435f86d701ae 0x239403c84f11292 0xb426581a101b2 0x8ce6df86c9008a) (w 0xcdc1c286e115c9 0x3b2c67787d50596 0x154c224829b0532 0x9443c85df1636)))) (q (q (q (w 0x26244a4857b0466 0x35c4bb820d1b02 0x36447280790612 0x1b2401685a70342) (w 0x236a06cc0d11b7e 0xe33088df0006 0x31ac369876919fd 0x3640168309008a)) (q (w 0x68446980028343 0x1b5c06b857b035e 0xb8406c83091b7e 0x3172001c0d1005a) (w 0x34418480d913d6 0x6f421840038006 0x35c2178ea1182a 0x36fc36b86c901a2))) (q (q (w 0x191402282d317a6 0x2db409441a18b4e 0x253c579862507f2 0x1c4c5478a47099e) (w 0x1e1c4a088050ffe 0x12bc3dc86b31bee 0x21a44e2819f1e02 0x15ec414885d10ca)) (q (w 0x13c40d087070cc2 0x3643308003004a 0x34406b802d0996 0x293c4d240038612) (w 0x1454425402d9d06 0x67e5cc87a681b3 0x131426184bf1acd 0xb842178ab91652))))) (q (q (q (q (w 0x1b2402280d70c8a 0xa410484f10dae 0x36fc35f800309ca 0x6cc22d812e8343) (w 0x253403c81a1004a 0x35c4bc8b31131a 0xc49784f1109a 0x3446df86d70d7e)) (q (w 0x13c5e1808881a3 0x89c51a8e710582 0x169c605802909ca 0x34447381f709e2) (w 0x1146df86bf0006 0x11616b8d768007 0xa5c16089e31701 0x18c0ec8a7681a3))) (q (q (w 0x34406bc22f044e 0xb240a78995068e 0x686426892f05c2 0x2c920cfc031033d) (w 0x67c115822f04be 0xbd417c82d505ae 0xc0d080251812 0x19142d584f10052)) (q (w 0x1314272895f11ce 0x26ec1058302833f 0xd1c38487f11702 0x53c03c8995025e) (w 0x6be01282c9109a 0x257c497800309e2 0x1c22105c19f09ca 0x191403c812f13ce)))) (q (q (q (w 0x257c00184f1109a 0x1e0a119c5a709ca 0xbdc19a8eb91546 0xbec1f582330c7a) (w 0x1c3c3bf89ad131a 0x1c4c3da87110ee2 0x13c44268079025e 0xc272895f0052)) (q (w 0x4bc38489b31be2 0x82c278884d00f2 0x1314272895f033e 0x2dec276892f12da) (w 0x82e2ff8572833f 0x8ce012810b1ae9 0x3ccc56681db1a4d 0x199455187831452))) (q (q (w 0x1dfc3da8b2d1bee 0x1c3c38989951382 0x1e459380c30e16 0x263417d83eb0412) (w 0x2f7212fc6b312f2 0x1be44ee42df8f6a 0x97c085847c8613 0x265442688e7035e)) (q (w 0x25b46df880b0186 0x257c278800309da 0xa40cf845109ca 0x97c4d18aa88683) (w 0xd0436b892f035e 0x67c228800311ce 0x36fc272895f0052 0x13c442684ed12da))))))) (q (q (q (q (q (q (w 0xb547a380d6833f 0x7e411340d7858e 0xcd407d87a701a2 0x35c17882f501aa) (w 0xee40d080251196 0x21346df865b0052 0xc272895f09e2 0x3466df880b033e)) (q (w 0x1c444e08771197d 0xb3a06bc34b0e16 0x10145b9419f8702 0x14243318ab08343) (w 0x97e0e288f0835f 0x198438384551051 0x1afc73780d10a06 0x19142ad8165106e))) (q (q (w 0x20fc2d58f85105e 0x714105416589da 0x2104105c5571bca 0x20fc7c285ab02ca) (w 0x2904068416589da 0x594012882d0dae 0xc2728f85107a 0xb3e1a3905082cb)) (q (w 0x35e20b2c4f102c9 0x13b463a43418712 0xfe62fb8e1286af 0x13fa12bc2571bd1) (w 0x10be17d83eb06a2 0x2eba224c39d1589 0x20aa228cbb11e72 0x20da22ac0d10b7e)))) (q (q (q (w 0x2bda239c4f116f6 0x20ac429808f0926 0x150435f85eb1556 0xc23983570cf2) (w 0xc22a85a7107a 0x1152047c55b107a 0x21040018557000e 0x92003c83d011e)) (q (w 0x13c4003408f8dda 0xb240d980dc800f 0x416082802481bb 0x1a22acab71b29) (w 0xbb43484007981e 0x19b428c84b31bf6 0x21042d1884a85db 0x2182239c4f1000e))) (q (q (w 0x30c689447d8a5a 0x1c0b284f11096 0x1542003c4730ab6 0x446004165869a) (w 0x1ecc6d48c0a88e7 0xfbe20283ef0f3a 0x1bda257c38b131d 0x2f0420c44eb9d1e)) (q (w 0x59448f44198bda 0x21820b2c66110c2 0x1c2227fc91f069a 0x2bbc4a84515954a) (w 0x163659e87088aa3 0xdfc1c5813301a1 0xc9472b41338006 0x97c72081c51f42))))) (q (q (q (q (w 0x248212fc55711da 0x13944a88003108e 0xc9641680d109da 0x2dec1928e791715) (w 0x168e2028c04864b 0x10e468804310e9 0xc861908e8f01a1 0x36fc32d83250006)) (q (w 0x1c2459380428b87 0x2dec17d83eb0b86 0x10e003800302a6 0x2f4c11d825f0861) (w 0x42c32285ab1f36 0x9419284cb1bfe 0xcca021c04304bf 0x93425982d51606))) (q (q (w 0x304c2f784191656 0x2bbc2ab88ed1bca 0xbec32284e51156 0xc9401280070006) (w 0x92021c0430b4e 0x2dec55d43339bfe 0x8ec12184308833 0x10c01286451c1a)) (q (w 0x42c7cd4431864a 0x10c01284310b87 0x197410583248863 0x10c42d58645004a) (w 0x42c01240438086 0x82e12f84188217 0x2baa12fc2910b85 0xcd411683c100c6)))) (q (q (q (w 0x3e6c17981f3050a 0x97c58d810b0c7a 0x9400385ab0416 0x82e021837f064a) (w 0x243b08ad1148d 0x1c24037812b1ab2 0xfac7538c871b02 0xa5c5c7425f85f6)) (q (w 0x3a4c3c681d91742 0x154426b85390a76 0x150401288d104be 0x82c021837f02a6) (w 0x169c0018b7b000e 0x17ac34a88b30d7e 0x51a105c3251556 0x1a54459820b083a))) (q (q (w 0x10c1bf8325004a 0x11ca0a3c003000e 0xbec053420b802e 0x10c5bd81470006) (w 0x29e75380028087 0x169c053837f0641 0x1c1928b270e12 0x1afc09941478006)) (q (w 0x275c75780d1014e 0x2dec46880031366 0x4bc0718af2814f 0x1e1c05387090256) (w 0xc00382fb07d6 0x29e021885511be 0x3632099c50b1be9 0x38c0338f5913a2)))))) (q (q (q (q (q (w 0x1c4c4d9812b025e 0x37443da87a90ec6 0x21543598133014e 0xbec1f5857b028e) (w 0xc9400380430006 0x3440b2895c814f 0x37942ef8d930ac2 0x1c00180a715de)) (q (w 0x10c5bd8325004a 0xe2c54340a789ca 0x218448f81478cc2 0x144c496416592ba) (w 0x15242138da910b6 0x13ac38487a9025e 0x34427281651d1e 0x10c001882d1c1a))) (q (q (w 0x1914192800716f6 0x4aa021c0a70b56 0x4ba053c7091e62 0x97e3c3816595e6) (w 0x332a142cb550a8d 0xa4603785911666 0x1d82190c5e51ca5 0x3b41484127824e)) (q (w 0x77e0ef831a8523 0xc9640287631c69 0x2d9a20cc9011101 0x3ed220ec0ed00da) (w 0x3740ef80e5112a 0xfac03c901d0366 0x376164829105f6 0x1be43de87f708a9)))) (q (q (q (w 0x77e1a382e30ea6 0x109e09780e515e5 0x407418d80e5085d 0x291419e442f8592) (w 0x1074593870b085e 0x240443f433d8592 0x10c41680d1083b 0x139473c895d0006)) (q (w 0x10c60d8894e885f 0xfac39e86810ff2 0xc0c0ed89b305f6 0x38d20edc2c91376) (w 0x23944468b27137a 0x2a8449686d71f0a 0x39e4021882d01a2 0x11560018007085e))) (q (q (w 0x1cf43408ad3129d 0x11ce07682fb07d6 0x19c4a78ad31b19 0x11c482444eb80de) (w 0x361c34b81d90bbe 0xfc206880315fa 0x1cf44a786e315a2 0xbec1f5857b0e86)) (q (w 0x17041cd83950996 0x1ea433087ed02fa 0x158607680e51d1e 0x9661a882590cfd) (w 0x15ec2b084eb0259 0x1bbc392873d0e12 0x3a3c3f6874f04b2 0xe541cd82c90cc2))))) (q (q (q (q (w 0x23840ed44eb8b82 0x11cc1e941db8592 0x1fb43a784eb04b2 0x3a3c44383950736) (w 0x198416489010b82 0x10bc00380430832 0x13b422a80d10006 0x24da001c82d0b4e)) (q (w 0xe2c572400781f6 0xaec6bd40438592 0x203c5a18fb881a3 0x11c43eb85e88833) (w 0x215429e80e315e6 0x19c40c49023135e 0x1b5c4698ee707be 0x237446b840b0d2a))) (q (q (w 0x1c62217c5df0006 0xe8c6398301049e 0x236420c842f06fe 0x1d8c3bf86a509da) (w 0x794269879b0f2e 0x3adc2058deb10c6 0x237c46984e511ae 0x23742d688db0aaa)) (q (w 0x190c44986070006 0x1d4431c8ee68833 0xe9c27288d70dfa 0xc46e8419119e) (w 0x106632185ad11b6 0x190c77386390df9 0xc2442a442f874e 0xb4c5e687cd004a)))) (q (q (q (w 0x31e42f98e29058e 0x23742aa842f0bbe 0x1b5c00183a70f0a 0x190c4498ebd11ca) (w 0xd9e1b380248613 0x2bc2217c4cb1bb1 0x17cc14a8ee7016a 0x2fc41b58bcd17aa)) (q (w 0x274c181837f03b2 0xb0c32186d70592 0x11462288024852b 0x390c4078189052a) (w 0x134c3cd87630e26 0x237420586d71126 0x37aa14ac8d70006 0x5fc63481811f1a))) (q (q (w 0x8f443a87b70e36 0xd941ec837f154a 0x23940f28555049e 0x3af437a88db17aa) (w 0x19742d686070832 0x1b5c44988df11a6 0xc46e840b0c86 0x5fc2e6802482ff)) (q (w 0x2374205829510aa 0x5fe27688d70006 0x233c2b4830911b5 0x10bc50288d702fe) (w 0x8f624f835c82ff 0x18bc1e780f70ae5 0xa560018dc70b5a 0x2bb2184c3290ced))))))))) (q (q (q (q (q (q (q (q (w 0x23746ec83298816 0x215446c85130006 0x23940618dd8879f 0x120c7ff44198ab6) (w 0x173c47f861d0c2a 0x106446d85ad1966 0x106636b889311ca 0x20c40c48b43135d)) (q (w 0x16fc46784f115ba 0x139446b88750816 0x1b5c00188dd1126 0x10641e7817f11ce) (w 0xd94178417f89da 0x1d8c55f43cf8396 0xc961928c7e8833 0x10be0c482c31cb1))) (q (q (w 0x9222acd490049 0x345c1ed447398ae 0x14c61f43db87be 0x122c04b8b530182) (w 0x4ac66b80ae8907 0x1ab2057c06715e6 0x7b2245c5f31c3e 0x9d44cd41ed8a12)) (q (w 0x3a0c1e386290596 0x1dc41728ffb0a12 0x1c4452286f11366 0x9d61a3870b0e12) (w 0x27e216bc2d70049 0xca446e44eb9b4e 0x2bc683453d8006 0x1dcc389871f10ea)))) (q (q (q (w 0x1e1c24d879b0e02 0x2dcc4d784d30876 0x14f420586b30a1e 0x234c27888311bee) (w 0x23740bf88d111be 0x2de482040af8006 0x9d4098453d935e 0x13ac287853c84eb)) (q (w 0x158620581ed0a7b 0x164633185091385 0x139446b80af11c9 0x169e7788a80815f) (w 0x323a1b6c6d106d9 0x16ae7a78f35069a 0x921b8c3710049 0xbc401241bd837a))) (q (q (w 0xbd617a802485e3 0x92179c2f30049 0xd94012435986b2 0xbde17b802486cb) (w 0x43a17cc2f90049 0x3d4012410f85c2 0x3ee07d802481eb 0x92081c1030049)) (q (w 0x70c012410d821a 0xb4e16980248387 0x9216ac2d50049 0xd84012435f86be) (w 0x7160e2802486c3 0x920e5c1cb0049 0xb840e741cd839a 0x75617081d4839f))))) (q (q (q (q (w 0x920ebc2e103ad 0xdd401242ef85de 0x170e590802486eb 0x922e6cb2b0049) (w 0x30d401245f79572 0x17fe5d980248bfb 0x92304cb390049 0x2a9c012460f8f86)) (q (w 0x196e61b80248c8b 0x92331cc2b0049 0xb841be46659812 0x48e091802486fb) (w 0x92334ccc70049 0x32bc012467f99f2 0x1a5e66980248d03 0x92369ccb50049))) (q (q (w 0x35a401246ed982a 0x48609080248de7 0x9237bce050049 0xf2401247019466) (w 0x35606a80248793 0x36da38ccbe50049 0x285c012471b85c2 0x1cb675080248e57)) (q (w 0x921b9c3730049 0x28fc01240a5814a 0x1dde1708e948ea3 0x923c6ca2f0049) (w 0xed401247c39da6 0x1f567bc8024876b 0x923f8cc5f0049 0x3dec01247f99ec2)))) (q (q (q (w 0x20367a480249017 0x92407cad70049 0x3fc01248199c0e 0x2076767802481ff) (w 0x92412ca310049 0xb8406947df8fbe 0x5060a0802481a7 0x92416cc470049)) (q (w 0x32ac01248319ea6 0x21d64be802490ab 0x9243cc8fb0049 0xb8406d44238846) (w 0x53e170814e81b7 0x92443c2e1174d 0x1d7401248a19cee 0x22be51680248ebb))) (q (q (w 0x92459cd570049 0xb8427e40138026 0x16562ca802489fb 0x92462cdb90049) (w 0xb843f448c995b2 0xfde1fb80248fd3 0x92465ca6f0049 0x34bc01248d39ad6)) (q (w 0xb16162802491b7 0x9240fc81f0049 0x23c401248df91e6 0x116022802491cb) (w 0x92475c8eb0049 0xda401245438a86 0x23c64d4802486d3 0x9208ec11d0049)))))) (q (q (q (q (q (w 0xbb401248ed91da 0x15462a8802485db 0xa52003c0070049 0xf3c012429585c2) (w 0xb8645e887e804b 0xbaa1e7c1ab05ed 0x1d45f448f3835a 0x16b47968bfe91f7)) (q (w 0x7841648a14926f 0x49e09383029283 0x2506001894112a9 0x21fc4b8c39d137d) (w 0x25f650f81251abe 0x21fc441890112b9 0x287c31686d712fa 0x19cc16a864092fb))) (q (q (w 0xb541af82f69337 0x26a63268cc29347 0x23524dec33b1645 0x1da43b689b30e1a) (w 0xf045498ed691ab 0x142c3c1878711aa 0x323481048d58a22 0x3b5c39e8cf10dc6)) (q (w 0x2a4c6eb8c63070a 0x23547058d230782 0x2776071902091ab 0x370a4f1c6210e0d) (w 0xf4435a49e784aa 0x63c41943d18d56 0x19c429c86aa8d6b 0x18cc17a4a058c9a)))) (q (q (q (w 0x208c6338c94940f 0x8fc0a84a0b847e 0xf6e36883da82a3 0x285616483451af1) (w 0xd1c1a2847d12b9 0x1b1415683d888fb 0x28b60928d12942f 0xf046eb8a93062d)) (q (w 0x1e168268784862f 0x2f341638d5f2039 0x22ac2f98c79112e 0x28be1d388d7107a) (w 0x2fe40ec831b11e1 0xf645178ee70c72 0x181c4a98003074e 0x16745ed88d70cba))) (q (q (w 0x190c45586c5107a 0x24244a0855091e3 0x2f6c46b84ed11e2 0x19d441e895b0b3a) (w 0x25044ad48f1923e 0x15424a0c90911ae 0x25044ad8dc709da 0x28be23e891e8aa3)) (q (w 0x28c61a985130de1 0x14c480985cf0f21 0x28ce29685190a63 0x82e25a84b30415) (w 0x3e22353c05d0d4d 0x1b7402541ff83fe 0x275c4d98e3109a6 0x1b763178d2a8097))))) (q (q (q (q (w 0x191251ac6c51b15 0x264a343c6871fd2 0x275c45c4a3982aa 0x144c6d748b99366) (w 0x4ac6788ec8947f 0x1c3c5a68dc89483 0x3dd2375ca410dd6 0x3852520c66b0d46)) (q (w 0x9f46774a498d86 0x293e0e582f684fb 0x238a529c52b1b11 0xe2450a4a6f89ca) (w 0x2a7c2f88ffe94e3 0x224c32186b707aa 0x238c05688d9015e 0x87c05e88ce87ab))) (q (q (w 0x235c00188dd0186 0x238c0bf88d1015e 0x236453783d511ce 0x123430940ad815a) (w 0x173c6598fff0902 0x238c36480ad0b5a 0x2b653788d70186 0x238c05680af1e19)) (q (w 0x32941398edc815b 0x2f651c895a815f 0x3cda0bfcbab12b5 0x2f21eac8a30006) (w 0x256235bca6309da 0xdbc19a82c904f6 0x13b442486b709da 0x1ada13dc4ef09c6)))) (q (q (q (w 0x9ee271827b11d2 0x72401f8cbb1e31 0x1f0c070894716b2 0x9c1fa8697008a) (w 0x189c2af855d0356 0xbec1f58c730602 0x21b44c2868f0c6e 0x19c79040458ea2)) (q (w 0x4bc1e08abd194a 0x1c443b488050256 0xfac3b089bb0ec6 0x3c822aec38b05f6) (w 0x2af4095823917be 0x1dcc38989d70782 0xbec1f587c10f6e 0xe2c2ae80450716))) (q (q (w 0x24ac4ba899310da 0x1a3c32f8751130a 0x14845fb8a630b8a 0x11607384ed04f6) (w 0x11436586bb0179 0x15764cb9016808b 0x37544458c1f12fd 0x26cc4dd8c031f3e)) (q (w 0x1a5c59e89928d2f 0x1da427688c30c8a 0x222a2aec3350aba 0x15740224697932e) (w 0x116373827b1fe6 0xcd42aed0511115 0x1b9c2768a3914c6 0x11613d8ff3008a))))))) (q (q (q (q (q (q (w 0x30a35bc39313a5 0x1ba458c46bb810e 0x1b3442446cb99ba 0x1b364178be70d26) (w 0x141c3688de117fd 0x20fc4178be70d9a 0x21341d2837f00ca 0x20bc7aa85db074e)) (q (w 0x21240248cd08d9b 0x1eb441e40498d9a 0x212400184e51086 0x212c1d3884d06fe) (w 0x203405640498092 0x15cc31a868c8d9b 0x15ce2e785ad0d92 0x306a3e1cd391569))) (q (q (w 0x2c9c14d870b1dd2 0x1f4c076831b16be 0xc4aa893112ae 0x16b460b8e8512a6) (w 0x13b44a880790412 0x29f2406c675107a 0x4c466e87578eae 0x157c3e087130e6e)) (q (w 0xcdc1a186930b8a 0x2184296880d066a 0x1554742807916ca 0x255c2d68953182e) (w 0x1b2400189551262 0x20f410484ed12a2 0x1d5c098480d8cea 0x157c3e087130e6e)))) (q (q (q (w 0x255c03c8b9f0b8a 0x1b2433a883d1262 0x6cc00189550aaa 0x21841a18337066a) (w 0x3dc3bb4757868a 0xc6108573126e 0x28bc44e45738d92 0x1d5c0768cdd0e16)) (q (w 0x20f419a857312a6 0x1b241dc8209101a 0x1b43e947578cea 0x1e43e9406d81da) (w 0x1d5c33a883d0eef 0x20342b98e85105f 0x14b46af48938412 0xbaa449c6751126))) (q (q (w 0x1be458c8dc90e66 0x157c3e087730e6e 0x27b4349895f0b8a 0x3a142aa806d1126) (w 0x24c44ab857312a6 0x203441e800312aa 0x1d5c33a86c90412 0x1cdc6e486ca8ae7)) (q (w 0x21ca365c7730e26 0x2b0c6f983f50b8a 0x3f944af86cb0f82 0x254c74287c31212) (w 0x3946af852d0e36 0x22ac498895701c2 0x82441e800312aa 0x15cc3ab86750d92))))) (q (q (q (q (w 0x1f6c6594573905e 0x6ac74286cb8b9e 0x15ce40682090ae6 0x19d441e86cb182d) (w 0x20342b984ed12a2 0x1e45d180468d97 0x14b432c88608e37 0x2d34388876f19e2)) (q (w 0x6ac023871b0e6a 0xcbc65989090d96 0x255c4068573182e 0x1b2400189551262) (w 0x13b44a88675107a 0xbcc19a8fec8ae7 0x178422c465981c2 0x2af452d8583063e))) (q (q (w 0x1efc3e586fb1c3a 0x244c3b887611006 0xc7e2aa838b0cb2 0x1cac22cc4c30d1d) (w 0xaa411b46598c5a 0x196419a86451c3a 0x287c4a9831f03b2 0x24c432e81c50c66)) (q (w 0x25542d986c91156 0x2b471189090006 0x6ac33a883d0ae6 0xe401d8bfa846f) (w 0x1a3c4f680f703ae 0xc19a8a2f1446 0x2b42d983b90d92 0x280218fc2370ae6)))) (q (q (q (w 0xb244f6895f0716 0x15cc0568e231212 0x1a2c3de88708d97 0xec1718bfb0ea6) (w 0x254c0eb85550072 0xb24364800312aa 0x15cc0568e231212 0x8dc18f86cb04c6)) (q (w 0x2d144a541d78356 0x2b436481d71b3a 0x26ec17041d78ae6 0x357c17582e18e9e) (w 0xb2418f81d70a5a 0x388c48481ab046e 0x75e33a8573015a 0x2b471182e11211))) (q (q (w 0x11f46af82e50ae6 0x19d471189090592 0x8de2b980ad0a5a 0x130c11b8a070cb9) (w 0x15cc05685b30d92 0x7c43d9423783ae 0x18cc7a380d5044e 0x1974003883110aa)) (q (w 0x3562d986c91156 0x76474d8f7d1581 0x10c54280e11abe 0x278434785d5066a) (w 0x32cc3168631143e 0x16cc36488ab1cde 0x8dc06a82c90cea 0x2b4711890903ae)))))) (q (q (q (q (q (w 0x38342a840438ae6 0x1a3c1ec862d1eaa 0xdb433a883d0d92 0x247c4558afb055a) (w 0x3a143bb40d58086 0x25f448441d7815a 0x357c0eb8e231c1a 0x35419a88e906de)) (q (w 0x20f4021891f1966 0x23a417940d58cea 0x18cc261897d046f 0x20f47118e0d1212) (w 0x354021891f0cea 0x357c14a81d685c3 0x1b2419a88e90d12 0x354021891f11e2))) (q (q (w 0xa5633a883d05c2 0xd3c0dc8ee9162d 0x29143dc8b4d203a 0x1c2c387895303ae) (w 0x357c4a081310ad2 0x20f403c893112ae 0xc4aa80ad0cea 0x19a42a841b990c2)) (q (w 0xa540dc84c30cb2 0x20f4021891f0d92 0x14b417080d50cea 0x327434d404381aa) (w 0x6e611780ac81ab 0xbca0ebc8d30d59 0x714056422f8c7a 0xa5616b82f4838b)))) (q (q (q (w 0x1b4440f40f581ea 0xb866a8830685af 0xf6218fc63905e5 0xa1e1d1824d050e) (w 0x25fc0f082e118c9 0x12a2170c5df0bd6 0xf4430c88530902 0xdfc4ba80ad05c2)) (q (w 0xf640e58267037a 0x1ad43628d65050e 0x28b426589151066 0x68c1da831f0e56) (w 0xb4c16a82c705f2 0x21b2170c4f10fbe 0x1f7a1a7c51309e2 0x170448743b585a6))) (q (q (w 0x1ffc54784d30816 0x16fc48543d1934a 0x16847c4447d9102 0xedc0e98a8307a2) (w 0x35941eb837f0286 0x1f7c3ea802905aa 0x8bc3958139014a 0x68c16b8cc905c2)) (q (w 0x4e651682f9005e 0xf440e985a103a1 0x1741eb837f0286 0xb540918c271aca) (w 0x2943ef80290d02 0xb5c6648139027a 0x8bc3958a2d0996 0x17617082f90346))))) (q (q (q (q (w 0x222c43685130891 0x11f4052c661122a 0xb8402e81870052 0x17617c82d3145a) (w 0x141c1bf898f12d1 0x1b44014868f07b2 0xb546b2805d1992 0xb8417c81a3063e)) (q (w 0x17627887df145a 0x48e516847d12d9 0x1b6462c82d50fbd 0x17617c805d0322) (w 0x186c09cce470951 0xe8c35a85f31742 0x13bc02e8365112e 0xd640928b051aca))) (q (q (w 0x214c09c419180ba 0x15ac50381d68273 0x214c09c86190bba 0xe8c35a85f31c12) (w 0xd9451684cb112e 0x644277805d11d2 0x1f9c02e83591aca 0x64605289928273)) (q (w 0x23a4664836712d2 0x13c409c84ef00ba 0x13bc34a81228273 0x48c362896c8247) (w 0x21b2091c4ef0272 0x28b436081d1947e 0x23a46648367066a 0x75e091805d0272)))) (q (q (q (w 0x33241b386d70321 0x48c09c805d11d2 0x3dc44ba412383ae 0x264c5fc881d03b2) (w 0x332451686210cc2 0x48c169805d11d2 0x33241a783351386 0x25fc02e836711d2)) (q (w 0x1f9c44b8bbf09e2 0x25a409182d300ba 0x2b202ec4ef09e2 0x41402e407f80fe) (w 0x32c24280b880bb 0x63c11d82b70c1a 0xc44241238102 0x64611580ac8273))) (q (q (w 0x2e1c6cf847f0c35 0x16843628f1d0bd6 0x1d1431a8b8c83af 0xc4b4422b8a76) (w 0xade08a8662845f 0xf1c1c2829b0e85 0xb866eb8eed0782 0x389a18fc2b904dd)) (q (w 0x413c4e9434f8bae 0xf460018954876f 0x220223ec4f112d1 0x30c60b887f09d2) (w 0x19247118dcf015a 0x3212242c88d1116 0x9ec3ec44a98cd6 0x13b44a344e980ca)))))))) (q (q (q (q (q (q (q (w 0x1ecc62a83ec8aa3 0x15ce27889468ad7 0x2ea22eecb0507d9 0x1f844dc889b0c92) (w 0x15ac26583ed0006 0x18364a385dd024a 0x8a416080750fd5 0x17740d28ce900c6)) (q (w 0x230c30680ad0b66 0xf0c2b541a587da 0x230c00187e10bba 0x39820d2c1a507da) (w 0x30c3d943ed8caa 0x6a666281a50352 0xebc7e0456b8f46 0x190c601847b089e))) (q (q (w 0x90e36482490486 0x90c124c21f0f4d 0xc71187e10fb2 0x15ac62a87b31186) (w 0x41a121c7a3113e 0x41e12189470b66 0x6a2121c52d1199 0x1802083c7a3020e)) (q (w 0x19ac1a783a30c86 0x251c3d181070da2 0x30c38b87d88353 0x18e407087b312e2) (w 0x288c272887d0c5a 0x220c3a8824315f6 0x1b440d2852d06de 0x112c45181a90f4e)))) (q (q (q (w 0x1e8c083843f088a 0x1ecc28383288353 0xfc40d284e50992 0x111422588a307aa) (w 0x13a43f28107087e 0x19646a143af8f46 0x24dc27287b30186 0x6a41d7810f11d2)) (q (w 0x11140d281251146 0x1b44083843f0896 0x15cc752410f8f46 0x10fc2258445021e) (w 0x9243ec410f820e 0x6a62d98e2314a2 0x30c65985ad0a61 0x43c3ce84ed0352))) (q (q (w 0x228c364875107aa 0x41c21f84450896 0x36c06141a98f46 0x34241b180d28187) (w 0x7450c866b0c86 0x1f6410f89050f4e 0xf540d480c31c46 0xfc40d283f31146)) (q (w 0x41c21f844b088a 0x1f8c087879d0f46 0x2b2061cccf0ae6 0x1546a740d39c1a) (w 0x36e0018f9c80ab 0x13f2083c6330615 0x1b0c43b410f8b76 0x92602e88de8353))))) (q (q (q (q (w 0x150a185c4a7114d 0x10f453243639896 0x10be252842e875f 0x28d2227c3a9142d) (w 0x312c379447b8752 0xaae0c482aa89d3 0x34227ec2d31b95 0x16dc2e540d1801e)) (q (w 0x48e00581228a63 0x27a22a1c34710e9 0x16dc3e8456b8b72 0x16ee1c588f48b6f) (w 0x28ca22ec09108b9 0x9e405745cb8a42 0x17763448686815f 0x2b208ec4b10239))) (q (q (w 0xac405645b38b66 0xace15980ac8563 0x2b215ac2b50159 0x6f405641bf837e) (w 0xa9615280ac837b 0x2b215ec2bd0159 0x16c405642bf857e 0x16be2d780ac8b63)) (q (w 0x2b22d2c5a50159 0xb0405645a98b52 0x86610c80ac8583 0x2b2154c2a90159) (w 0x21c05642218442 0x21604280ac810f 0x2b2041c0830159 0x70c056407d80fa)))) (q (q (q (w 0x7be0f780ac8387 0x2b20f8c1f10159 0x7e405641f383e6 0x7de0fb80ac83f3) (w 0x2b20e0c1c10159 0x86c05641c7838e 0x7d60fa80ac8437 0x2b2113c2270159)) (q (w 0x8b40564225844a 0x2b611480ac845b 0x812101c2090405 0x8240e942058412) (w 0x73e10481ce83a7 0x22a0eac20903a9 0x14242a3408b8412 0x8a60e285748413))) (q (q (w 0x15c42ba8267039d 0x183615f822c8c03 0x8a22bac5af0ae9 0x81c1468b0d15fa) (w 0x192420580f70fb2 0xfcc0d2865d0c86 0x112c1ea80c30cf2 0xc0d1843f088a)) (q (w 0x13943d9821903b2 0x353207bc9470b66 0xb4c37684550b56 0xfc40618679034a) (w 0x68c222844b087e 0x3845798274840f 0x143c2f084c90f0e 0x340c6a68a130a0e)))))) (q (q (q (q (q (w 0x7b41038219868e 0x211c3ec81ef0816 0x1afc3f2879d0f4e 0x1ecc07b86d50dae) (w 0x30c3c583e309ca 0xf541f881ab034a 0x68c21f84450896 0x7b410c40f7928e)) (q (w 0x231c32042198816 0x192410c82d3040e 0x1e9c3d988470fb2 0x13943f08ea50f3a) (w 0xc27886d70d7e 0xfcc0d2878b07c6 0xfc40d580c30cf2 0x68c222844b087e))) (q (q (w 0xe9c3c241a38fca 0x193c61e8310840f 0x80e14482028433 0x1802114c5af0451) (w 0x33b421442758b5a 0x1f82144c2170426 0xf7a146c0031756 0x1fac1bf82c30312)) (q (w 0x1ea44018d97134a 0x7414689b315a2 0x1b5c06186611602 0x197200eccc50f66) (w 0x11dc146c6d70b66 0x1f8400e87a70c86 0x1f8c3ce89470006 0x1f9466287b30ae6)))) (q (q (q (w 0x171c0ef401d8aa2 0x163c106843b1dd2 0x102c03c81ed112a 0x6cc0368d030dd6) (w 0xf8c13a878f068e 0x1ecc1f981a50f16 0x1f8c2a887e5198a 0x1f84061801d0ae6)) (q (w 0x1fb42da41df8006 0x1fac16089ab0c2e 0x92c249849b0bbe 0x15d43c7855510d6) (w 0x1f64324865d0346 0x96c3d38661043e 0xf8c0ef85b30816 0x15cc3f183f3034a))) (q (q (w 0x30c2a887e5003a 0x33143d980030fc2 0x99c113401d928e 0x177c0ec8615161a) (w 0x1b5c1258eb70347 0x1e9c10f879d057e 0x16cc114825b0f1e 0x30c33c83f3034a)) (q (w 0x26e400187e1003a 0x1f820d2c0030fc2 0xcbc2d9800308ee 0x15cc3f181a50fb2) (w 0x170c10280f683bf 0x19dc1848311048a 0xfc422586410d42 0x77c36b86bf034e))))) (q (q (q (q (w 0x6943ec82d30c92 0x1f8c061867907e6 0x744a380030ae6 0x2da061c94718c2) (w 0x8c17340f7994a 0x30a011c0ed025a 0x30a0d2c02f1892 0x16bc30b41a783ea)) (q (w 0x2614001897a83bf 0x19b41b78fd4848b 0xc278884284eb 0xad4154824c85cf) (w 0xf567b48a228613 0x13221f1c6b90a09 0xfce25883ff0212 0x30a1ffc43d0a5e))) (q (q (w 0x4600d80170022 0x5e2e883fd0af1 0x24ac1a3892905d5 0x187200dc0e11092) (w 0xbae15f86d90b5e 0xbaa214cad102fd 0x282175c4a10ba2 0x10fe01a81cf0332)) (q (w 0x5b40b08ed51ed9 0x162c01980a1031a 0x1b647aa843f0aee 0x23ec6c185808067) (w 0x15dc2e185df0aa6 0x994134861910da 0x11bc01982b9013e 0x230c41184a10db2)))) (q (q (q (w 0xbac4dc89150816 0x256c4bf84ef1092 0x13b428f83fd09c6 0xdf410240338ba2) (w 0x221c1ee87e90632 0x162c36c82c3101e 0x13bc2bb862f0c7a 0x203a050c19300ca)) (q (w 0x26c7aa80a1039e 0x128c6b0846f0132 0x24542e880330326 0x256c46182eb1372) (w 0x25fc28f83fd09c6 0x9c1fd403389da 0x326c5d2821703c6 0x1e42058a8f0e62))) (q (q (w 0x256a013c77d1626 0x28627684e30956 0x7146cd801b1321 0x15e431a858b0356) (w 0x10f42e885af0f22 0x147c1fe84ef0882 0x6e050803309da 0x1572019c9b31be1)) (q (w 0xebc00d40a1868e 0x134063401b8882 0x52c06141618196 0x5b60fe8201049a) (w 0x3b8210bc1f71fb5 0x1c9c4a7800100e2 0x1c60df82248003 0xbae0fa8119061d))))))) (q (w 0x30a18cc3a707bd 0x37a089c1130222 0x70c16240df8296 0xfee25280c48297) (w 0x16942ab81c71591 0x40c0e182f8887b 0x10fe0d580ac8207 0x11160dc8fa90321)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,983027765271100895694768480297),(1,2040039),(2,9408979023550479835298),(3,11007057972),(4,19949194611137382822494212),(8,14631420108),(9,127008962437172),(11,127558718431396),(13,15369773261),(14,80273342496821),(16,18790686725),(17,11364455386441161318405),(18,1031430429486719028),(19,1042376646607885932362908114969),(20,17047003262),(21,5132036476173130536090726915252366),(22,572025876515373109),(25,27716706391),(27,5192923332063545959356547837698196),(30,8449347462419258081413),(32,292764214429294599),(33,139104932773974),(34,1139536065151549495),(35,10920936392636995239961),(36,869299743725125656),(37,15237582609869212811268),(42,113262516691087),(46,12953264180),(48,59848285179029953738506375),(50,139103321989303),(52,2576175538225075417860921795027005),(53,13135072653769861390372),(54,2213848002167801323525),(56,6494033127949890265128),(62,79723788034088),(63,84121834545192),(65,79723788017704),(66,84121834528808),(67,84122371432488),(69,684622468900487209),(70,15385147562957692182545),(71,84672462872628),(80,1116961431427145781),(82,9150404801462549848161),(83,124531165755384482742116377),(84,614075992150516293606721724497),(85,9076870067985173766183),(86,8560081975006121230376),(87,14094924830806597050415),(89,4422080338314117699579800034803847),(91,32038674262801896899411984),(94,139654621478967),(97,9798992004),(104,7674683292164526555269),(105,139104933036072),(106,572024227046350874),(107,1265580220942393389),(108,76167935017930529062690840),(109,1157562001888428096),(110,309517050082099923503146147865),(111,7748474770410060284051),(115,1843224),(116,210015244214327),(120,1033125766064871882756),(121,71939794175233697900789892),(122,90170222338100),(123,7748194942241065057763209997778960),(125,10000425012),(126,8117414155484079988869),(127,6420205617060791918644),(129,846760851511083048),(130,10268876852),(131,8191322751510859112615),(133,10537312308),(134,10000310324),(135,1711473419906539573),(137,100615582834820),(141,4990022472863264961743147158880390),(142,76774574895770362650345524),(143,463918594066366505),(144,1121500773101920308),(145,7121222419309793476741),(147,2029367048981818015752),(153,53332421566493),(154,3210048756537197240351),(156,16710942750),(160,584376917884796147473044504628),(161,139650796011693),(163,4686035998006323896349),(164,5801467372029653294544076086067214),(165,824242853374230568),(167,1139537709519003701),(168,58337054090517623159799948),(170,136347965382711),(171,4685909879624235917343),(176,7674638256168252833927),(177,467994533489602041545992814728),(178,1788082988123365394),(182,571983612852525207852974039172),(183,77380661335251488129433760),(186,66497856833787026402918545),(189,1288056434617212954),(190,14021110831815758454861),(191,188033133101159),(193,9445872513895646904477),(200,1044926384022028328),(204,106115154288692),(205,1441221704109490207),(206,8781695141205171814550),(207,68723839295543),(208,109407917236304),(209,633901471001066590067103170599),(210,7932924201697455186054),(211,824250550828695592),(212,1148541614803247264),(215,563003285842821180),(218,9445746397716004708497),(220,1044931881580167208),(221,51177306242105847302383458256748167174),(222,95118829191208),(223,95118829854760),(224,125905692565544),(225,90718635196456),(226,125905154768936),(227,125905155432488),(228,292768064666279956),(229,125905692565556),(230,125905155432500),(231,774709854475821097),(232,9150287690827794407484),(233,1026915284114505769),(234,1026911433608568873),(235,9408879935014238167202),(237,68627642574071256218709179482255990809),(239,8781713154505847472168),(244,10846928735012546469894),(245,75566055071188231870718099),(246,563003285842878534),(247,100617059360808),(248,96218475716648),(249,127005338427432),(250,100616522227752),(251,127005875298344),(252,127004801294376),(253,71938096854073946101915783),(255,9076843046387410395271),(257,860287595594170409),(258,1035923583015108649),(259,633902378211949151653123776674),(260,193522435891291),(261,14161658060),(262,53332153065480),(263,55011880739633654969933878),(264,103371939267685651202752599),(267,15238051037011849699368),(268,9445881514498905792678),(269,91820295004200),(270,1860034479222349855),(271,572013783363887159),(272,97317853143080),(273,77380550686333686760472741),(274,792724804889280552),(275,1044931881714614312),(276,1031448572635545640),(277,9408884439713444389057),(278,1044931881714384936),(279,15503982688),(281,106113879220276),(283,1139516820543406132),(284,18790686727),(286,76473265886179324631203985),(288,292768064666525749),(289,9445872484210107981972),(290,876646),(291,25703538775),(292,7785350241959946649652),(293,572025879535607895),(294,102266259734690),(299,484580037223544979833145699940831389499438),(300,114859316620756203868667949),(301,17114800360),(302,17046904958),(303,693278461854797997441164714002),(304,10920927384338631565337),(310,130302598029444),(314,1153060607526183069),(317,139103321989175),(318,4095636594410358407207),(321,631425288912419899384035377314),(322,572017632325894206),(323,5192928283521803565767378060279970),(324,4237626198995285220979918140378386581743075336),(326,136905708019752),(328,454892702778204165),(329,16040190086),(330,90169886793780),(338,106114751782952),(339,671084177931837448),(340,11879702568),(341,9445602261083559796881),(344,106114751766568),(345,97318390079528),(346,11879686184),(347,77076953924637605676392500),(349,102266460979345),(350,106114751537192),(351,12953460776),(352,11879456808),(354,100616321048628),(358,15385134050510213914643),(359,562985691240636447),(361,12282388532),(362,12550823988),(363,1139516819469762612),(366,86321931657268),(367,1069617976785578143752609185836),(368,123624471543818438381576233),(371,16710942744),(373,968378385771323432),(374,626472017524212379006811807796),(375,103914923008052),(376,103366039732276),(377,103366039601204),(378,97867541938228),(379,846774597487591476),(380,103365100077108),(383,995348848325410876),(388,102266460979240),(389,1013416028762390664),(391,104465886920854),(395,435582533303392589543607963695422059651101),(396,9445881489759424348320),(397,454892702174330905),(399,8707732500884695056524),(400,4685909887871848267823),(401,105016045478050),(402,572017629507002399),(404,56631359144023),(405,16644841496),(406,9335160511064878801074),(407,140754200363191),(408,621517536988779257672169062540),(409,16979828788),(414,37782843027594590625800217),(416,292766964819312671),(423,1153060609606557869),(427,16710893592),(428,106115557187636),(430,76473265890690621108625570),(431,103916399468596),(432,139100906020916),(433,139101174374452),(434,106115557072948),(435,106115556941876),(436,1139531664957300788),(438,139102986444973),(440,103915459944500),(441,1153060607593127988),(442,139100905775156),(444,314467600796917498409010798613),(446,1135011021691519029),(459,210015244214303),(463,21103644591356310488466181659103166495),(465,1148524020670759074),(471,127008962724045),(472,122607224676495),(474,103366375186484),(475,572024227046547509),(479,114859759342613973703311405),(481,56630687506440),(484,869299743725330484),(486,876630),(487,846774596413063205),(488,136903559790678),(489,314468809722687573442284429332),(490,1139536614571606080),(493,1139516821348827296),(497,9408979001009820156061),(499,1878069768050090020),(500,122113314174702019548659741),(501,1491011),(502,7932924208294592167999),(503,4706091021030211402338164739702839),(504,950348591616016516),(505,990910129280098437),(507,125906027847732),(508,9445881510652964102334),(509,7563957783479456989320),(511,9335169512215879590021),(513,125358017388676),(519,572013784102264911),(520,114905475375174),(522,1044962121573064870),(524,1950092727203307558),(526,7895778489425612693557),(527,226507784724509),(528,126457663250566),(529,9408979025199075967028),(530,136905774383158),(531,14647975838708488413205),(532,235861888909415),(533,99140034721629315506159624),(534,3210026233040562544665),(535,923344037020311688),(536,14648255073430257606693),(538,53337808882163413455871461377043669017),(539,4095636594410694066220),(541,15053020595190753755202),(542,127008962027560),(543,8560081975004241395749),(545,572017631654584375),(546,70126183859667699789512744),(548,4686022487209253724191),(550,227056064061478),(551,140200686092463),(552,77380661164097658315481140),(553,307041169708493862060008423452),(554,63475837256996001871011892),(556,1153060609606516885),(557,382498151756754483437246281128165345886233),(558,66800272769640569601327237),(561,1044961022799651021),(564,1135037413527888044),(565,572025878662840349),(566,1035927981531652233),(569,103366039478324),(571,56630687637529),(573,1148555360443310255),(574,15033639008),(577,69520577224711166858862737),(578,824226905019629593),(579,77078245480472634096861318),(580,8560329705974398378119),(581,77380661420849021664755887),(588,1396151622304178207),(596,1153061709319610556),(599,4685909894469454929975),(604,968374535534575763),(605,8080498149338322731155),(606,62569032400989367489888392),(608,64682217385380668580044853),(616,9445795929614452318384),(618,5192928284428608849653365537775806),(621,9408965508355027689662),(623,14966907031),(628,1148557009710751796),(629,4612122918174616764476),(633,1035947775090065607),(637,15385147558010829815834),(638,74356059173765447081541684),(639,7896071240446439505981),(641,16912449560),(650,1265559328745046071),(658,9445746397714998100125),(659,1139534415682314385),(664,4021840609816753848364),(665,140203236532443),(670,20771337609744869253540783299666288665),(673,801724854700613693),(679,235853633560605),(684,15436906723),(686,1116928445742768181),(688,2535563674878206218888141418700825),(689,262463237633895815541051154436),(692,136904567169207),(693,33551455035463848864268334),(703,1540292102368976935),(706,3800421130838347235366),(707,6936696433976968110220),(708,31133049903833238445899823),(709,124809335308436),(710,154489907060791),(712,68725987041340),(713,1040449723704950919),(714,9076662876008936013876),(716,1071984270166769830),(717,1878122549037973564),(718,17114800357),(719,9408979025199747293346),(721,77380661366797576711749703),(723,4685936913316963663932),(724,15638257704),(727,15638241320),(728,136904835899432),(729,16712015912),(731,32946918338680239438708780),(733,572004985794428983),(734,436899745752383536),(735,69824827285535),(736,572025877991768119),(737,103366375276596),(741,9335097462319497199820),(742,851275997957562420),(745,136903559741526),(750,626467785730337810705343070260),(755,1648378493358686254),(756,1648386740299874350),(763,100616321007668),(764,9408879935012828799138),(765,1153060607593250989),(766,1148524020133707828),(767,1153060604707446836),(771,9408947491206262562978),(772,97868145918004),(774,1044941227563221032),(775,76169411045731338307141684),(783,9408979002109734609058),(789,1927607717301207090),(797,2398324453952106733576),(799,139653010940109),(802,1139514621251829812),(803,631419243840500862888850063522),(813,77380661434328480908329012),(818,124805576818740),(820,1139516820878950452),(826,14362550358),(831,990910128676118580),(832,103366375145524),(833,7707949546627395224823603049234492),(843,1441288224562970679),(844,572024227247915039),(850,1477236207812550661),(851,9076694405056833142919),(856,1153061708313116862),(857,6510272591),(859,1396148323769294879),(861,9335079406134445023319),(862,1148557008704118946),(870,1031427681042202664),(873,1139542110049198132),(878,1148548762098712766),(879,9445872504002122743953),(880,14499438108649850052614),(881,1787965337157812228),(882,1860020734655873062),(883,15101247574),(884,1823994134176776196),(886,801736402056486964),(887,1769972931565568044),(888,15385147558008749203476),(890,463918595073040422),(891,68010194789996373361197108),(892,3547445),(893,13209309965288424874031),(894,74355948493304299130757207),(895,20737351750),(896,9445872513898734166068),(897,8707908152267560771760),(898,193520556793885),(899,563017030140698653),(902,3449113),(904,3514649),(905,3547417),(908,97867541979188),(910,3514655),(911,3547423),(912,562980193548083225),(913,136905774579814),(917,135802303709236),(918,100616321081396),(920,3449129),(923,3547433),(924,1396172513025105961),(925,7261414630130764430353781572075586),(926,1783483730447679532),(927,307041169708493860410606764060),(928,1819512527466643500),(930,9408884439714182652111),(932,292764214429392915),(934,3350833),(936,140754468184116),(938,3800484175735572308009),(940,56631359102993),(942,7121267466852080189492),(945,3547447),(946,16980582629),(947,136901411913752),(953,3547457),(954,572025879401054268),(959,3481929),(960,3514697),(961,14942340130748496445506),(963,14610298737421724516418),(964,3318109),(966,896305396288897076),(968,8707908163813708087502),(970,2924897),(972,188574768013374),(975,9187523467392112312344),(976,563003284097843229),(982,572025879065714750),(983,8486321976870955196441),(984,3514721),(988,3416421),(989,3121509),(995,3449191),(996,3481959),(999,9445602257236141539471),(1001,2213847999418284015624),(1002,9372053975568166846516),(1007,103366039642164),(1012,702645114753835061),(1015,43985162936328),(1016,77380661434346623454306356),(1017,1607853794636169276),(1020,1040432130981806132),(1021,7932987261437885997188),(1024,233104988913774),(1029,58035486799474759088373812),(1032,9335124485567065891024),(1035,1387141674270367764),(1036,9335174025162362724404),(1038,77078171616918100075774004),(1040,23623114829),(1042,1148557008301383732),(1046,633901773380099974109601497140),(1048,1153060607593242676),(1049,1148524018724503604),(1052,548888),(1053,1008928926910300366),(1059,572025877991792695),(1064,153948272066585),(1066,9445872497402972487732),(1067,127008962699471),(1071,1153027620096680081),(1073,56630687752199),(1077,2089330854743483207648287756976153),(1080,1603411766250586148),(1084,127558717841460),(1089,1153060609606557853),(1092,126457663250599),(1095,262469585527588075255755751428),(1096,139101979811997),(1098,4611978777144930369544),(1099,869298643609600052),(1100,125357547167876),(1104,990907379897016372),(1105,136354073264332),(1106,1116993323170717828),(1108,53331011706888),(1110,2150158270771006118239077379776518),(1111,12617670708),(1112,391848905266143257),(1113,1148524020133584948),(1114,76776087812551869449257115),(1115,140203236565127),(1116,227057674862679),(1117,136905708339393),(1118,1396151622304153631),(1119,9408879933364500881543),(1120,140204712976574),(1122,1044961022799355956),(1124,81922609283096),(1125,968374536339898420),(1130,172881056634404904272801227475779668123673),(1133,1139528916379344948),(1136,11363757328498919055401),(1138,1044961020249145396),(1140,139101174472756),(1141,1134989028707237940),(1142,127008962355252),(1143,11363649245956354228265),(1144,140202094542912),(1145,11363464594522804396052),(1147,1148554259388358860),(1148,9408969986661927780404),(1150,1153060609405231261),(1151,1139536612759576738),(1152,572025875844210719),(1155,9445804950009323200717),(1166,1153061709319733421),(1177,4611924736697375596564),(1178,279253416822431770),(1181,1010196854899879905402200621122),(1183,9408663734191759048854),(1185,77380550659309886483300463),(1187,136349240836228),(1191,218276010057732),(1196,270245118056013844),(1203,806177322205126676),(1205,16912449632),(1208,4685720721840870203412),(1209,762648444787333532176175505428),(1219,1071986468787331217),(1221,4685909879623765975069),(1223,572010485164728382),(1227,1441187618913443871),(1228,188023401275474),(1229,9408947487359112798260),(1230,9408884439714115485872),(1231,76473782579684604398510133),(1232,18858385500),(1233,842263300809064500),(1234,210015244755006),(1235,1720444885032951839),(1236,1148539965200187542),(1237,27716673606),(1238,47834057613320),(1239,47833453633544),(1240,108313439240333),(1241,3383639),(1242,56630687858696),(1243,193522435891277),(1244,56630687752233),(1245,3383607),(1246,15089999660526313381934),(1247,279253417023709204),(1248,3416445),(1249,563017030140919868),(1250,563017030409396301),(1251,1071984270166614182),(1252,66498963579883003948712076),(1253,609136625549164755797656281223),(1254,194072325636151),(1255,188574767497271),(1256,22951944243),(1257,170428463505461),(1258,9445795937860856701104),(1259,3383679),(1260,1720444885033402430),(1261,995365345026359356),(1262,47830702170131),(1263,3800421128089433776153),(1265,563003285305827357),(1266,4612235513111626752041),(1267,1603336999258169389),(1269,4686035998006323879967),(1271,2892119),(1272,3137889),(1273,25703489616),(1274,2941271),(1275,1144019321397625006),(1276,436899747228958790),(1277,2892097),(1278,4685909887870908629023),(1279,3579028674008131797040),(1281,193520556802065),(1282,1153061708313092311),(1283,135800693096500),(1284,140204712886333),(1285,614076596539639133972722679824),(1286,4686035980413936566320),(1287,9445602261083559821364),(1288,1400655222267109407),(1290,292768064330965021),(1293,13208332683068834242601),(1294,228700096462856),(1296,136349710721076),(1298,1153060608666992819),(1299,9408884439712974512304),(1300,262470492037476332793191841836),(1301,77078245372370848803291298),(1304,15385147560757058314260),(1307,1148522370866495638),(1308,139654620438583),(1309,1107989974219931795),(1310,1387141674538803220),(1311,563003285574221853),(1312,77078356057357582922604706),(1313,105015844151461),(1314,3416373),(1315,22951944211),(1316,140202833731774),(1317,572017630178050079),(1318,1148522920622260386),(1319,8449455560357066211380),(1320,140204713124072),(1321,7564011834922329342097),(1322,1333156203773370385),(1323,3383655),(1324,1387177408666705956),(1325,210015244476478),(1326,104465886683271),(1327,314470321470415540720478142508),(1328,1603336999258103813),(1331,1144045712428294318),(1332,8264713370900474896437),(1333,3579082729298489434143),(1334,227057674674238),(1336,292764215905869853),(1337,9445872482559699689625),(1338,1720444884832018511),(1340,14020097521897922011165),(1341,860288146155643045),(1342,10920927384338228887560),(1343,188023401308247),(1344,226503757905980),(1347,4612235510912603635741),(1348,10920927390935567114248),(1349,9076816018191838306482),(1350,17047494782),(1351,3449175),(1352,3137879),(1354,1441221704109391903),(1355,9335174028461703037104),(1356,53331683213320),(1357,436899746759098376),(1358,53331683229704),(1360,572004985794388021),(1361,1585447395251560456),(1362,1860034479557951543),(1367,1711498158918287420),(1368,4612235510914415722556),(1369,1855551774141546556),(1370,1387141674270367780),(1379,4686022487208448499743),(1380,1044961022799282309),(1381,9224480046622017282231),(1382,14905446628855839596585),(1383,27918082140),(1384,3514711),(1385,2810167),(1386,10920927384338698674214),(1389,4686035974915572940831),(1390,9445602261083559821469),(1391,194068164886588),(1392,436899745752399932),(1393,9445602257235134111805),(1395,31133566489226846711226409),(1396,1153052362061512877),(1398,53332488675398),(1401,1787965337627672585),(1402,77380661164105355031191705),(1404,1148555905367113890),(1405,1139531664957227170),(1406,391851654179627046),(1407,47833453764633),(1411,9408839382824301903924),(1412,1387199398966370354),(1413,436899744141484052),(1414,77380550686333686760472748),(1415,1153049059767738449),(1416,153934379556881),(1417,12101528030948404568089),(1422,633901772789227611178028703764),(1423,4686022490505305563183),(1427,18790817817),(1431,1143993478645817425),(1432,141303955308668),(1434,136343804436535),(1437,563003285574262813),(1438,227057674494007),(1440,2398355985746165399560),(1443,210015244238899),(1444,279253416017076232),(1445,140204712624301),(1446,3481897),(1447,2433305),(1451,21542150164),(1453,1396151622304055327),(1454,9445881522749001547966),(1455,216195324518277128),(1456,117661570228358),(1457,193520556802125),(1458,30527775260712291088408584),(1459,30527332525343722908581896),(1460,122414069709916001290829830),(1461,153935184863237),(1463,77380034150468127577997446),(1464,168797668150216573936684183442075429158916),(1465,53332153073734),(1466,463901001544572935),(1467,1338760365869130634451910846971913),(1470,1126035161940942995),(1471,27649187865),(1473,292766964349476889),(1474,1441187618913329169),(1475,1148544913942167758),(1476,139103724937380),(1477,138555176222816),(1480,1720444884026400799),(1481,1148544910854865071),(1482,216195324652494856),(1483,1441220604597764125),(1485,15237582618667453521951),(1487,1153060608666992797),(1488,1153052362061488304),(1493,22952075351),(1494,1860047126156468294),(1496,77380661164111952100982929),(1498,8117535719683770228744),(1499,226509394747400),(1500,421967749342159459622661963987299036446724),(1501,436899747228794935),(1502,9371981886633818906665),(1503,1040437629077045423),(1504,125908712800453),(1505,117657945956485),(1506,391847256132886536),(1507,1416267478904474746426018125508525269551751176),(1508,1117010917370028164),(1509,9334921796641302454417),(1510,869298643609600157),(1512,77379554359460933263442077),(1514,9408947485158948569250),(1515,846783026726225685025485504516),(1516,8486511133003174191143),(1518,871547570499917299768749309996),(1520,58492522495126516876833653783871692831),(1521,140204712845519),(1523,1139516821281816738),(1525,9445746397715199426717),(1526,136902083084312),(1527,1139516820879065248),(1528,9445602264933595324561),(1529,1040435979809603759),(1530,77378373745326065200660625),(1534,56630687506452),(1537,17114833101),(1538,77380661366797577248817318),(1539,1761304),(1542,3210026233039891406868),(1547,8412152194057900466201),(1548,1135012671898640540),(1550,1108016912255041711),(1552,140204712960188),(1553,572017630178164784),(1554,1612345298225864751),(1555,117659959222405),(1556,9408839394919600980130),(1558,1612345298226176038),(1559,4686022481711024578591),(1560,119996218070693340279676946),(1561,633902377621617324592161013894),(1564,9408947493955041632418),(1565,74962477686172243348209766),(1567,126457864577158),(1569,9445881505702342918306),(1570,9298194926832661831741),(1572,118209782268051),(1574,77380587548290036698243229),(1575,1008876141962518583),(1576,6493974569610130817105),(1577,76473265944715673285705885),(1581,136904499298328),(1582,16710352920),(1588,1603350193599430733),(1590,43985028718600),(1591,572025878663102526),(1592,1148557008100319422),(1593,170428463505427),(1595,77380661434360918649176254),(1597,13208332681418425950249),(1598,4685864843627626438664),(1600,14611406631727425667101),(1601,29058474009),(1604,9445881522749135503548),(1605,136347965202495),(1609,136904230830166),(1611,7674714813513627435144),(1612,3137817),(1613,188023401275411),(1614,210560637722650),(1615,208924121587772),(1616,139104865722574),(1617,9408965508355497582782),(1619,572025878662783005),(1622,16643702808),(1624,1031445275376517253),(1628,11252991316006586122306),(1629,170427993694255),(1630,53331682992153),(1632,14020088501504192159789),(1636,16912687228),(1638,22951944199),(1640,16710811672),(1644,1148544913472233662),(1645,120960709066900),(1647,1477224662940590105),(1650,1441221708136063035),(1651,4686022487209253806111),(1652,108312969494662),(1653,1441220604597854239),(1655,4095636594410358423596),(1656,153934379556871),(1659,14094897809208564785231),(1661,1720513058646966399),(1662,15237582618117697716228),(1664,77078356174457771444789393),(1665,29139474259987),(1666,64682217385383967114846249),(1667,53171655395067583412431608611286155295),(1668,140204712886460),(1670,6509764625),(1671,130307430326404),(1672,74357719596934553157623974),(1673,704536),(1676,23623114831),(1677,9445602263833748308143),(1678,9408979023552426246306),(1679,53332488298521),(1681,1265581320789745743),(1682,1153027619290603581),(1683,2398355979150169522201),(1684,37782510824074426181738525),(1686,1116978477883990077),(1688,860257356205531228),(1689,572024227247931452),(1690,74958086753002731998486536),(1693,1153060608197230779),(1694,2398324448454548594696),(1695,11437445232199360462895),(1701,2150158270771006118245676664365097),(1702,572025878663102524),(1704,2941239),(1705,154485544902694),(1706,562997785734127641),(1708,93694038664112275101630468),(1709,13209454080476299665487),(1713,193522435891229),(1714,106115355779234),(1719,9445602263833278390417),(1720,1765480330611507246),(1721,9408852909568585605265),(1726,58488567378209362966962027421277470764),(1727,69823350890544),(1728,5838675975),(1730,572024230268117084),(1731,210015244755054),(1735,4523492377869821477881241731743884),(1736,64680704482127553788846088),(1738,14020088513050138124341),(1739,23623114769),(1742,1153060609606852828),(1743,1148544911525945506),(1744,463924093772234760),(1745,210015244754991),(1751,563003285909987388),(1752,572025876515356703),(1754,120960977502356),(1757,6493974569610265034833),(1758,8117504253867792375965),(1760,16644251744),(1762,14905446628856040898589),(1768,193520556679197),(1769,4685909891720206098463),(1773,1603336998251470853),(1775,1035897740129394743),(1777,633901773380063927714825642046),(1781,495452590436966470),(1783,1603411766384828452),(1784,22951977047),(1785,1603340847884836900),(1787,68725987041367),(1788,14020966716625669070893),(1790,572025875844030490),(1792,572025876515250217),(1799,1860056470931382303),(1800,1153061709118496990),(1804,4612122911576070422557),(1805,1153060608667033757),(1806,1441221704109490231),(1810,1139548160517439645),(1813,2251609936497299083896645445173292),(1815,4685909894467978453023),(1816,227054990057510),(1817,1720444885033033783),(1818,1396185707164639263),(1819,122608030015634),(1820,1441187618577842207),(1822,292764215704543258),(1823,1139538264443338916),(1825,18790686737),(1830,1612349146651205719),(1831,188571613446212),(1832,9445602264932789985425),(1833,572017632325795902),(1837,7563957791726800871560),(1838,1153051262549876912),(1839,1117020816129425449),(1841,609136323133350497794323972231),(1843,9150157071043290169397),(1844,1139536614907412668),(1845,7932955736241568268438),(1846,140204712960220),(1853,123314344747334449559617602),(1854,262474118076966323544475885574),(1855,1148538315932745878),(1857,1441220604597878837),(1860,123323420585954960200024130),(1861,1040435979809603750),(1865,1148545463832068262),(1869,8412706204991989383300),(1870,886453927976544622506294968326),(1873,1720444884026253343),(1875,227054990114871),(1877,1134986279256858705),(1880,544759510679549845812714553484),(1883,56631627538470),(1887,11363649243207575085076),(1892,15089733919008555704326),(1896,77078245444448234050519202),(1899,14905541226988472623148),(1901,140203236565158),(1903,9076870068535266394247),(1907,9408965514403885097150),(1909,28791414881),(1910,15089914069593136472110),(1912,1860056472005304382),(1914,11363464594523139940357),(1915,20771337592410081520240230993746149422),(1916,119688342114800850189107244),(1917,1035875746742345758),(1918,193528878342224),(1922,124829855588569268135583809),(1925,6752310062980900307046),(1928,9076667379610442629270),(1929,49183504813245866964854251157456994308),(1933,210015244230715),(1934,140203236565190),(1935,9408695262138332397718),(1936,2150098845719558013830939430526982),(1937,14610298723676822274079),(1940,1153061709118496958),(1941,9445881521098123124919),(1944,11806335077677747380245),(1945,14905446628856175190060),(1950,11806208975238779478053),(1951,14905446628856040955950),(1953,66497856775238581576958099),(1954,15385435793333240111145),(1957,188023401275399),(1960,11363649248705133297709),(1962,869299743725289634),(1970,1013416031312691357),(1972,17249050688),(1975,9445872497402972487837),(1979,9150157071043290112029),(1985,428359293447726618612752400430),(1987,136349105725449),(1988,9076843046387410395302),(1991,1116984526607818884),(1992,1139548160047980764),(1994,7121298999746992775313),(1995,495452590638293074),(1999,1148554259522642124),(2014,8523265057398753345686),(2016,9445881522749001294014),(2022,1139547607807819828),(2032,1153051262549614759),(2034,9408978992213727133853),(2037,227061969641527),(2040,1139540462795194525),(2043,4685936913316963606569),(2052,1130507972356915350),(2058,1153060608063275196),(2065,47833453633556),(2067,136901412257846),(2072,136349643186263),(2073,8117414157133615865989),(2074,67405252188283597323616392),(2075,270246217768968212),(2080,391846156487041044),(2082,11807060257823269552159),(2083,15100985398),(2085,9076870067984973611171),(2088,292766964819337247),(2090,270246217769000985),(2092,27716804695),(2097,4685864846376405737503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733475 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3c18a8a7b0459 0xc3c0f7824c8897 0x11be49f8a4d05b2 0x2b52251c2b50371) (w 0x1d541dd87cd0e6e 0xeee0f08ae71436 0x8b2255c1c50bed 0x147e0fb85058b52)) (q (w 0x28f2049c0930245 0x3ec0614123867e 0x112e22581908a5f 0x89a2a8c5b304b5) (w 0x27622a9c3110646 0x2bca1c7c38f0bc6 0x297c6c345739936 0x17240db855e8aeb))) (q (q (w 0x6de1a885c90fe6 0x168442b82ed0f21 0x19442e78b890aae 0x11fe23f84d085db) (w 0x11fc24f89d509c1 0x157e15f8a7289a3 0x13f22bbcbc119b5 0x13f61b2889703de)) (q (w 0x1a2c32284610915 0x118633585d50952 0xbaa245c4211351 0x6f40dc44a9874e) (w 0x16060f88051049a 0x8662f981ef0431 0xda1bec37d089d 0x220c1b78e1b0a5a)))) (q (q (q (w 0xde07080eb10de 0xbe4178863908b1 0x1204270445991d2 0x16a40f98f888b1f) (w 0x16ae474868c8b4b 0xc222dac5fb1885 0x171e30986191cbe 0x15e22e4c03b039d)) (q (w 0x241a2bcc5af038a 0x2ba414145d18b42 0x2f5a141c5eb133a 0x64c22845fb94c2) (w 0x26044dc891688a3 0x15362a683de8c03 0x89a292c18d0a49 0x1adc0ed45818b02))) (q (q (w 0x184e24e801083b7 0x16a415f8a271742 0x1862317c5eb0a66 0x153232cc4a10bb2) (w 0x14d4339904b1aca 0x192c2f58cd91e52 0x170c0de8f548a9b 0x198e15f84fd07b2)) (q (w 0x70404b82b304dd 0x1fc042801c8567 0x232a339c2db003b 0x30a08cc1f50232) (w 0xaa42c081b9010a 0x16bc16e80ff1346 0x46a07fc1c501ea 0x19c425b842103d6))))) (q (q (q (q (w 0x46e32684470882 0x2f320f5c09118a1 0x8661d382070432 0x4429c851d0b69) (w 0x1ae45f183e31fca 0xace2ed82b285bb 0x8921f1c1bd0945 0x42210c30d0646)) (q (w 0xaf47ca44418a72 0x111e23e883e857b 0xeac00e83090a3d 0x271c0ce8e8b0222) (w 0x762f585a903ee 0xa0c3a284a10021 0x1b0c29a8e110c6a 0x8ac008419d8a66))) (q (q (w 0x8ae2f586c5140a 0x1ae42308a050021 0xb5417844a397c6 0xaa40f9822c896f) (w 0x2e84115451d8b52 0xafc36285eb0b52 0x16d64cd824c8457 0x2a2a2edc371149d)) (q (w 0xe9c728467785aa 0x240c02e88348d0f 0x2f8c23084408d17 0x110632686b918e2) (w 0x80e76d88b70405 0x1912346c05d1081 0x193461084a30be6 0x1a3634689228d37)))) (q (q (q (w 0x42350c38317b9 0x17ac36185330ba2 0x1ab62388a288ba3 0x4235ac07516ed) (w 0x16c27046b78a32 0x16bc05646c19112 0x16c02786cb838a 0x30a20bc41709c2)) (q (w 0x3e00c800f002a 0x16d200ac1c70079 0x3b6c2ab88ed03e6 0x4246584019801e) (w 0x71e3628318807b 0x17c416c88891cd5 0xc660078ed11456 0xc6480481ef15f1))) (q (q (w 0x16a40ce4319801e 0x20c062419d801e 0x1bae0fb8e928b6b 0x2f9a2afc6d10abd) (w 0xb0428f46f383de 0x1c6e0c383d68e2f 0xfb616383ed168d 0x1c9e52f8ea31451)) (q (w 0x308c40282730831 0x10661c585e50d3a 0x201413b871f0301 0x8c42f187271846) (w 0x12542f08e528303 0x173c1598c528463 0x356a13bc00f12ea 0x1ed43e6880519ee)))))) (q (q (q (q (q (w 0x17866a9812a8567 0x18d42fa84630021 0x23da231c61d0c2a 0x3c3268d1d1806) (w 0x13e471e888a8bcb 0x1d2435a46158592 0x25c44fe8a990686 0x3bb456f461d82ae)) (q (w 0x125420c87a50a92 0x10661c5873f0a2e 0xc944fe82790c39 0x106422b84971116) (w 0x26140a986790c2a 0x141c2f28993128a 0xc82192c4e71092 0x399c1a18eed1dae))) (q (q (w 0x145c24a87a50f12 0xc864a289850e7e 0x365c1a18337016d 0x1dcc3d883c1078a) (w 0x106652d88051006 0x208c7c3849b1769 0x1f1c37d82768c2b 0x20143ff82710ee6)) (q (w 0x9de4c28a5b0832 0x19bc2f783b32011 0xffc4cf86171792 0x105445185d5094a) (w 0x9dc4bf85a903ee 0x222c1c88157066a 0x264c27b86150582 0x139c42483b90bca)))) (q (q (q (w 0x2ec2f180b684ef 0x18547298343066e 0xe444c2815713fa 0x264c27388491116) (w 0x9e467743b38bca 0x394c1a1833707ff 0x222c1c8815713fa 0xc8421984970766)) (q (w 0x19e4192891504ee 0x141c2f2899302a6 0x2d5c70e427789ca 0x17947bb89928643) (w 0x139413b850710da 0xc961a0888a84ef 0x26441a3855d1229 0x3bac3b8434184ee))) (q (q (w 0xdfc5268e831b7a 0x1aa42e343b3801e 0x106600783ab0d46 0x3a0a219c64d1475) (w 0x1e1c7918d1913f6 0x93c4ac80e50dc6 0xb1c16c824d0522 0x7d40628f1f0162)) (q (w 0x10cc061803f00fa 0x25d430a82c10832 0x15dc232845f08ce 0xd1c4a2898519b6) (w 0x14ec29c88f71322 0x259c78f40b1801e 0x3e41d980c303ea 0xfcc05880e1098a))))) (q (q (q (q (w 0x26441a388f709b2 0x109c0e440b19116 0x1c343d88d190f0e 0xd1c741876d0ee2) (w 0xc642388f828393 0x892148c9a90916 0x1abc65181070c16 0x228a083c64d0c82)) (q (w 0x197c33881b70d5a 0x155414884dd020e 0x25d42ac80310076 0x42465883f319b6) (w 0x12c44a289850016 0x1be4584403192fe 0x1a8430187b5015a 0xad416386af1946))) (q (q (w 0x14c3539009049e 0x26a4148805f0632 0xe341c180311792 0x222c05881c906fe) (w 0x143c1a38945130a 0x301c326886d0a12 0x141c13b89910a26 0x39aa018c9930682)) (q (w 0x165c4e386dd09be 0xe2448a81f71d26 0x25144c281c906fe 0x222c2f585a90c9a) (w 0x143c4c98c070062 0xc613b89910a12 0x264401889eb1115 0x32f2018c4e504ee)))) (q (q (q (w 0xe0c1c68a29092a 0xa6c5c140b18392 0x25144c283470162 0x215c1d788a2820f) (w 0x6b60d688948393 0x132c68981071115 0xc4287850909ca 0x1e2456689fc820f)) (q (w 0x9de39f8517092a 0xa4622b84971531 0xe44525827d1a4d 0x264428385e484fb) (w 0x32745c842b5820e 0x10e427c827d07fe 0xd0c19b829104ee 0xad44c981570722))) (q (q (w 0x1e44a28985020e 0x2a6213ec88b0062 0x9de13b845308ae 0x9dc33384f901a9) (w 0x55c1c883370462 0x17944c9888b00f2 0x26444a289850a0e 0x9de13e8031020e)) (q (w 0x2d940d58b8912e9 0x3ac1a280790fa6 0x264c159831684fb 0x1c4438985e50ee2) (w 0x25144c280790262 0xd14075827d12fe 0x141c13b85110a16 0x301c08389910062))))))) (q (q (q (q (q (q (w 0x17242b8403189ca 0x173c6ce86351c7e 0x25a2083c6c90b5a 0x1394018827789c6) (w 0x9f60928c068063 0x118a148c49b1979 0x23ca15acd9d0b9e 0xdbc1ea431986a2)) (q (w 0x1f0219bc5071256 0x34421a0cdf31906 0x17d41a0897f189a 0x195457d88911146) (w 0x17141b7901504ea 0x6cc00789751c36 0x24ac283833712ea 0x163c1ae42758062))) (q (q (w 0x10045e087fb08fe 0x23fc6ce89730cda 0xc428383d50b9e 0x291400786550962) (w 0x24ac03c81310e16 0x2c744ba43378062 0x9d443680eb066e 0x9d627288490a0e)) (q (w 0x197c445839d076d 0x25c444543379106 0xcdc1a0c86d01d6 0xc44958275122a) (w 0xc47b484e51092 0xd761528d1a84eb 0xebe00782ab0c29 0x141c1d783371229)))) (q (q (q (w 0x25a47b480311256 0x19b415a43378062 0xafc6ce85af056b 0xebe0078f6915f6) (w 0x24d4522815905c9 0xb2471a839d0eb6 0xc420acc88b01d6 0xd740f7833512ce)) (q (w 0x56448a86551eaa 0x9d419b886d01d6 0x2bec1b68f691092 0xc4272892b0a0e) (w 0x17944c94159801e 0x566272850702b2 0x29d213ac9011115 0x1832172c49513e6))) (q (q (w 0x77a19bc1f500a6 0x7dc1fe8a6709e6 0x22d40f785670976 0xb6c62484b919b6) (w 0x12c419b80c301f2 0xf42d78655057e 0x89c0e08f54866f 0x70600781f505d6)) (q (w 0x159c246848103bd 0x12ec66d88b51146 0x30c07c82db0972 0xcdc270863f0382) (w 0x12c42d7803d1792 0x22a20e0c2bf0caa 0x18320efc8231f0e 0x2f3406581ef0c22))))) (q (q (q (q (w 0xaac81980910106 0x32e00782bf0312 0x15541cb81b70ae9 0x89a0dbc9d70cc2) (w 0x16a40fb851f005e 0x365c3d481b712fe 0xafc4a280cb1046 0x77c0c480c0866f)) (q (w 0x14c1128f5504ca 0x7d4175840500b2 0xcdc5e480c309c2 0x245444586550962) (w 0x30600782bf04ea 0x5d61b5818902e9 0x1ea42ef81b71875 0x208c24d8d971ca6))) (q (q (w 0x18f471b84d702ea 0xc541bf8f550742 0x2f2406181f505d6 0x222c32a8945066e) (w 0x25d40608275122a 0x352060c969001e 0x12e4189813f06fe 0x30407c811705b6)) (q (w 0x245432a888b0382 0x2644330869504ea 0x143c018892b0a0e 0x2644289886d0a12) (w 0xb0c6dd40c192d2 0x14c0ef8a9d0312 0x14e202807900b2 0x15942b38c3f0e05)))) (q (q (q (w 0x22d46b281c90aee 0x12e406f84bb19b6 0x14c06180f905b6 0x12c401e8bc909c2) (w 0xa22029c00f0caa 0x1ee44e08b4d14b2 0x2c9c385870f148a 0x261401880790522)) (q (w 0x14c4c889750366 0x21b4018892b0a0e 0x245406086950a26 0x25a4424888b1202) (w 0x14e27281591322 0x275c09183190e4d 0x4c43858709148a 0x1984172843b1d92))) (q (q (w 0x155c244405980f2 0xfc02c897f0b42 0x240448a8945130a 0x123424086168247) (w 0x35942bb85650ace 0x37c25d8cdb116a 0x30c07c82db0972 0x12c401e8bc90246)) (q (w 0x240448a86550d2a 0x5c206fc00f1322 0x40cc048835b1c6e 0x48e084800d0312) (w 0x5c609182911045 0x2d9c0988c9907d9 0x1cd43d88d1882eb 0x3947648f130876)))))) (q (q (q (q (q (w 0x25fc100817501da 0x25144c2803f00b2 0x1e40d98901122a 0x14fc247903480b3) (w 0x30c04580f90976 0x208c0c482c300b2 0x24545e486950522 0x25a4424888b1202)) (q (w 0x14c06f897502e2 0xc449585071116 0x144c43685090a1e 0x21240ac89910182) (w 0x3ac2029c4e512d2 0xdac04e82070236 0x8ac3268c29047e 0x3c005800d0d8a))) (q (q (w 0x1641f988f680b3 0x2644289886d0212 0x264c283896902b2 0x1394018892b00a6) (w 0xcfc1cc8a2880b3 0x10ec7649037137e 0x228c02a8e7e813b 0x10bc2418bf11416)) (q (w 0x18c03a8f870312 0x11c424a84090fde 0x24541648b75013a 0x2614127836b040e) (w 0xafc362864d128a 0x3c445822b12fe 0x3b241a8903680ab 0x3e1a04ec43b013a)))) (q (q (q (w 0x1fba060c063085e 0x2dd404e8409092a 0x2f24237409d8592 0x23dc060809d122a) (w 0x261402c80551852 0x2124284850f128a 0x2644289886d1116 0x8ac4bf896902b2)) (q (w 0xc449580531326 0x25fa02ac00f09ca 0x245404e83d90406 0x1e43628945130a) (w 0x1a9c61940599092 0x3cac2fc89a90c72 0xf402c83a71792 0xdac44586c50c9a))) (q (q (w 0xf60078c290572 0x17641f981d5063d 0x19c42f888a3013e 0x24541d38f2b0d62) (w 0xdac01e8975067a 0x1b1442489851852 0x134045403d801e 0x48c2178099018e)) (q (w 0x126c41181890586 0xf447b8cbd0926 0xc449585090a1e 0x144c436884900aa) (w 0x5644c880531326 0xc6272850712d2 0xf613d80651229 0x3d92018c4e30061))))) (q (q (q (q (w 0x9f4018404d801e 0x14e7c381288063 0x16bc2e78e5d1941 0xee47b482bf075e) (w 0x145f18c8880ab 0x3da41a089930c9a 0x264202cc00f0772 0x21b407580591266)) (q (w 0x1bcc1ec40598592 0x3282032c00f061e 0x3d541b685d709a2 0x3da432a82bf00ca) (w 0x26600784b10772 0x336c65086890479 0x7bc11280390076 0x2f2404182bf17ce))) (q (q (w 0x1c201cc00f0132 0xe41ec8f55061a 0xafc04c8bc90106 0x65400783b91ed2) (w 0x16d201cc00f17de 0x14ec06184a50172 0x30cc16d826911ee 0x1c60078a3708de)) (q (w 0xec425280950189 0xfec451409591ee 0x19c413485f10526 0x2547958c290d62) (w 0x6540388bc90106 0x81c25483a706fa 0x329c4c986c5038e 0xe44c88655057e)))) (q (q (q (w 0x21b44b48059122a 0x69201cc00f1092 0x2fbc113819500fa 0x16a415f81f70a3e) (w 0x25c448a4059801e 0x21b4075888b00b2 0xe411589931092 0xba4163859280b3)) (q (w 0x147c11381ab034a 0x1be440b891503ee 0x26441a98a790fee 0x8ac2d4899300b2) (w 0x212443680eb0072 0x31da01cc2bf12d2 0x25c44df899306fe 0x100c04889b080b3))) (q (q (w 0x154121836d0662 0x38429688831c36 0x22441dc8f6906de 0xee47b4805880e3) (w 0xe403888911116 0x7d418a40599092 0x12e40df8bc90186 0x5a40af8a2504de)) (q (w 0x3d541b685d702ce 0x245432a8bef07b2 0xee41b78f6900b2 0x1660078039057e) (w 0x1c6295851b0021 0x20e19f83510e79 0x2fc404aca031045 0xcd4389837f0f6a)))))))) (q (q (q (q (q (q (q (w 0xc481b812b137e 0x26648089930d8a 0x390c38987b50129 0xafc1ef40959046) (w 0x26a204ec1890d8a 0x294c0a888f70b0e 0xe8c1b580970906 0x38404a8189013a)) (q (w 0x8ac15f80310132 0x3c44589011326 0x264401c89691092 0x8ac10c409580b2) (w 0x26600786550d8a 0x2644c98d310579 0xcd43da871310a2 0x264c0188d4d0a8e))) (q (q (w 0x264404a89150132 0x25a4424803900b2 0x2f8c65085e48073 0x4ac01889a080b3) (w 0x212443680eb012b 0x38bc445409992d2 0x14b42f2409d8062 0x2e60188546813f)) (q (w 0x2e43da87730d2d 0x264c04f8991068e 0x2764b4892b013a 0x9e404fc6b5025d) (w 0x1ed43b98713152a 0xe442a38343050a 0x254072888b02ae 0x25a449589450062)))) (q (q (q (w 0xd1c3788ace812b 0xe3404f40b98062 0x270474183c71bf2 0x151c3da87ab0ee6) (w 0x268405c80e51116 0x264c16e8991068e 0x24ac4a28031012a 0x3c04e891512d2)) (q (w 0xe642480390132 0xc64b480311a3d 0x212204ac3471a99 0xc627180390062) (w 0x93201cc00f0745 0x3c2e64099801e 0x27e0078896813b 0x283a05cc00f1799))) (q (q (w 0x3c52640df801e 0x426007864481f3 0x2fd208dc00f0cb5 0x3c5d84123801e) (w 0x56600783f082a3 0x2c1a0afc00f1871 0x3c5ea4167801e 0x5c600786ec82d3)) (q (w 0x20ca0bac00f1ac9 0x3c6cf41a5801e 0x6fe0078c52836f 0x2f420e0c00f0f19) (w 0x3c7aa41c7801e 0x8060078bee83bf 0x3dba10cc00f0d79 0x3c7f2423d801e))))) (q (q (q (q (w 0x90e007859e847f 0x2bea002c00f0009 0x3c0c1424d801e 0x93e007861e8307) (w 0x3ef2132c00f1795 0x3c42a4275801e 0xa26007842284f7 0xaaa15cc00f15e9)) (q (w 0x3c3ae42ab801e 0xb760078606857b 0x3472175c00f1851 0x3c47f430d801e) (w 0xc7e00783228633 0xaea191c00f0c8d 0x3c16b42bb801e 0x5be007816e85af))) (q (q (w 0x2902198c00f07b5 0x3c2ee4337801e 0x75e00781d6867b 0xada143c00f050d) (w 0x3c10342b7801e 0x3fe00780fe840f 0x118200ec00f0039 0x3c56e4341801e)) (q (w 0xd6e00784208687 0x1602184c00f0611 0x3c0b6436d801e 0xa0e007828282db) (w 0x11421bec00f0b8d 0x3c33143a1801e 0xebe00784fc8747 0x128a1d8c00f0aa5)))) (q (q (q (w 0x3c22043b3801e 0x3e007869a876f 0x5840638293130d 0xf7c0ef826904d6) (w 0x1b6425381930246 0xc613e80308247 0xae20b0ce671325 0x2b6c445427d8d8a)) (q (w 0x77405782148527 0xc62728030815f 0x77600180d31301 0xf6e6a68d2518dd) (w 0xfb6113846d0371 0x2564c180951301 0x256a05ec0310179 0x222a1f8c03102aa))) (q (q (w 0xfee1a383f39b62 0xc41ffc54109e9 0x4bc5a78f128803 0x13d220cc0791b02) (w 0x3b2482044218062 0x108e6c086b30876 0x8c2be82cd1771 0xb2418180e904b2)) (q (w 0x8e6c389c10cc2 0x29145528ae3102d 0x4b6096870b0e12 0x192166cbad0fd9) (w 0x3d2a032c2bf1ed2 0x2ee4374876115a2 0x1fb43a782590e82 0xb2407680e50096)))))) (q (q (q (q (q (w 0x17041ca839b0cc2 0x9661bf85c08097 0x17bc0fe89c7177d 0x26ec0ed43958172) (w 0x22e46d1856a83b7 0x1c24691839b93ae 0x3843bf842a884f 0x3e1c097812d0e1e)) (q (w 0x2fac6b9820b0926 0x148c0d486d90a4a 0x63420590631326 0xc44ad872110da) (w 0x212401e89911116 0x4b620089691256 0x4b47cf80c1135d 0x21b420590631326))) (q (q (w 0x222c018895b0e42 0x10044b4803d1322 0x5fa060c8491256 0x3ac02987091366) (w 0x2454026812310da 0x2124018897f0182 0x24ac15f840112d2 0x8d4140814880a7)) (q (w 0x253c38a87d70bce 0x2dac6f88a470d3e 0x1c2438e8ad1100a 0x101c75387610ec6) (w 0x418c390839d1c6a 0x13c4e540c18cc2 0x48c113802f0112 0x245432981f70a3e)))) (q (q (q (w 0x18bc2d489930182 0x256c15f80530af6 0x1b6444588490062 0x10044b4803d1322) (w 0xea40e340539256 0x21b44c9854d036e 0x26e439080c112fe 0xc44ad888b122a)) (q (w 0xf44c886d91092 0x14c495840112d2 0xc46aa895a80a7 0x10044b4803d1322) (w 0x25a2044c8491256 0x14c4958401009a 0x39f2029c08910da 0x29f4130840d11c2))) (q (q (w 0x2d3452c84d313a2 0x1c243878a451366 0x2260d980790e16 0x2c2a096c50f0845) (w 0x125c229843b1d92 0x6a611f8d088293 0x9c47cf8f3f2089 0x62c1608e5b0dd2)) (q (w 0x39411e87730a4e 0x1e6c0318f8700de 0x36044d7902310da 0x251444588b102fe) (w 0x14844248053130a 0x25fc20584210d9e 0xc44ad8991029e 0x53c4bf840b15fe))))) (q (q (q (q (w 0x2124018895b1322 0x16a43758914829f 0x102c4dd897f0932 0x26bc4c98709080a) (w 0x256c4458db1025e 0x53c1a388490062 0xfec0a741c780a6 0x3c744ba423580a6)) (q (w 0x1014205897f0112 0x222c593842d135e 0x26140e382351326 0x2124018805312b6) (w 0x35544364053829e 0x21240a7803112b6 0x396c7cf8bea8113 0x264c36180890316))) (q (q (w 0x1e425382c1046a 0x108402980631f0e 0x37c474440539092 0x104c4d987b51d92) (w 0x26bc38487131a46 0x27444774089825e 0x1c2c3848a451366 0x62e452813c829f)) (q (w 0x3220e3c08701fa 0x124c043818f0f9e 0x365c2a4824d1046 0x29b44c787a90a0e) (w 0x4dc03240c9857e 0xdfc1ce8331122a 0x24ac4458f690192 0x196018805312b6)))) (q (q (q (w 0x2dcc3e484970e75 0x1acc20581330f2e 0x3264ad894502fe 0x1944c9821912fe) (w 0x1542af897510da 0x156018892b00a6 0x27440d880ef05d1 0x102c37c89b319fa)) (q (w 0x365c5b987b50f52 0x61c411886d0936 0xfc448a820104ca 0xc44ad8053128a) (w 0xb240f0858480cb 0x193c002820681df 0x1ce42148760800b 0x8644bf8005122a))) (q (q (w 0x3da402a80651326 0x1649580311322 0x15aa032c1870149 0x37c46d1847916c6) (w 0x22e43d8817f09a6 0x1fb43fa89b313ae 0x264c4a2851314f2 0x6e2100c03112b6)) (q (w 0x16a42f581d70446 0xe2111c6c5057e 0x54464b83df04d2 0x124c24d8823031e) (w 0x5fc4d987a90a8a 0x1b1415f822312fe 0x16a42f5868282a3 0x5fc267897f0c42))))))) (q (q (q (q (q (q (w 0x1eac3d489c11366 0x21c411849b0a8a 0x144c10086c502a2 0x256c15f867900a6) (w 0x32c45241518062 0x365c4d38823122a 0x26cc56887a91006 0x7e47a189468197)) (q (w 0x14741168c270172 0x5fc4bf85a90a3e 0x4f444582bf0196 0x3532065c1870202) (w 0x9f2065c0cb0a0e 0x102c1cd418f857e 0x1acc5b987a90a1e 0x126c6cb81af1562))) (q (q (w 0x21c06541af8cc2 0x63c4c981af1046 0x256c4a2815110da 0x1449580530062) (w 0x7641bf85a28197 0x26cc71889d309a6 0x25d4477874f1376 0x25fc36281d70bd6)) (q (w 0xc44ad82c9023e 0x5fc1fa8e4e82a3 0xe544bf84c90816 0x5e424986110966) (w 0x24422e8c971392 0xb0c09e88a50222 0x208c0c381010686 0x16fc0d7886d122a)))) (q (q (q (w 0x14c4a289930402 0x246018895b1116 0x365c41182c30d0d 0x3bc4d989150f52) (w 0x256c029840b02fe 0x44636280ef8062 0x25fc0db82b903a1 0x14c04886c50222)) (q (w 0x1322048c03112b6 0x26d43c983f50b36 0x7464ad897f02fe 0x25c1bf89db02f1) (w 0x194c13a831306d6 0x251c25a82db03a2 0x40403d8081114a 0x21b448a8823030e))) (q (q (w 0x80433085bf035e 0x18c02989451326 0x5ba03dc03112b6 0x5444bf89150276) (w 0x222c03d86c50222 0x14065809100a6 0xd3c13a40059256 0x275c67d8da112fe)) (q (w 0x1dc24d8d970f52 0x26447b482651046 0x361203dc9931256 0x21c282409199de) (w 0x5fc41181d912fe 0x2a3c3d88d97060e 0x20143ff88030ec6 0x1941eb837f134a))))) (q (q (q (q (w 0xb2415f80551322 0xcd4495805305f6 0x1960188993000a 0x77c12685d71bc5) (w 0x3da41ec835d06fe 0x32e49582bf1322 0x208c04380930315 0x200c3d88d970202)) (q (w 0x1c6c1bf81df134a 0x32c1a9886d030e 0x14c0328915057e 0x264c00283351256) (w 0x368467e87a880cb 0x7c03b849b1b2e 0x1ec13288a51046 0x264c49589451322))) (q (q (w 0x25c0ef83d6803f 0xe7c06a407b8586 0x5cc09f888b0d66 0x141c284850f0202) (w 0x61c3308985128a 0x1acc21b80d48127 0x1dc24d8da11b0a 0x5e409f807b1046)) (q (w 0x1984445810102e6 0xd4c4368093030e 0x245400f833f06a2 0xcd44c98065017a) (w 0x256c029892b000a 0x10dc63740cb8062 0x1dc24d8da11b0a 0x29fc4bf40d58cc2)))) (q (q (q (w 0x7542ad85a10b6e 0x19f42e2826f0c2e 0x270454787b102fa 0x26943fe87ff1006) (w 0xdfc0ef80810922 0x127c1eb84bd018e 0x35441182c300f6 0x24c065807108e2)) (q (w 0xcfc1a8886d030e 0x245400f866106a6 0x25144c98065017a 0x1419a892b00a6) (w 0x25fa00fc03112b6 0x264410c80550222 0x3c202ac01f1256 0x291c66684cf1bb6))) (q (q (w 0x29143dc8ad11d7e 0xdfc180875b0ec2 0x6dc0eb83dd12ea 0x245416480ef12fe) (w 0x61c362818f0686 0x7c02a835310da 0x14c092803112b6 0x1600283351256)) (q (w 0x7dc18a86730895 0x1200fc6530b52 0x71a02ac9931eee 0x14b46cb8823030a) (w 0x2e6c4c883350f52 0x40444589eb02ae 0xc44ad8993000a 0x21b402980bd122a)))))) (q (q (q (q (q (w 0x1c5c411406580aa 0x1ea44528d97010a 0x1944bf8217003e 0x2f448a899300a6) (w 0x368200fc03112b6 0x10ea032c0770936 0xb846e887051a32 0x2e1203bc7690f52)) (q (w 0x1203dcd9713f6 0xa7c4fe408182c2 0x398c0ac40938936 0x13242c584b50416) (w 0x5b45c486bb0806 0x5e44528097039e 0x61452980fd02e6 0x194c44580931046))) (q (q (w 0x7c05e89151326 0x404296895b066a 0x1404083471322 0x14c02a886d0062) (w 0x29fc5488a5a803f 0x1ea42a3854908a6 0x222c1c88b9b0462 0x2041a3801f12fe)) (q (w 0x144c2894500aa 0x7e018895b1326 0x15628989e313f1 0xc3435585f11941) (w 0x28fa040c6b90cd6 0x2b2c04c4093868a 0x17cc736891d0ab2 0x3f045ae8ca10416)))) (q (q (q (w 0x1ae4335864f1182 0xbfc19b40979806 0x264404b808106fe 0x29c448a864f0126) (w 0x1400f83451116 0xc92049c03112b6 0x2f62968d09066a 0x2f44c880a10009)) (q (w 0x7c049886d0592 0x6a2050c005122a 0x1d644bf40bd8a5a 0x14c050801f003a) (w 0x2dca063c03112b6 0xb0409e88a503d6 0x31c4118185010e 0x7c00e897f0816))) (q (q (w 0x404050803112b6 0x76029809310da 0xb8c47084311e45 0x1dcc37c89b30782) (w 0x31e1a387b50f52 0x26cc5228ef5129d 0x34643b4876b0f0e 0x16440638be1136e)) (q (w 0x266400040c7868e 0x1db43c389b30e62 0x16445f08d190ed2 0x101c5144001868e) (w 0xf1c26682990536 0x1ed43d487731366 0xb2c4e1850f0002 0x164406386230c52))))) (q (q (q (q (w 0x26441a3801d1116 0x7c4c28945017a 0x21b4018895b000a 0x1605082fb0126) (w 0xcdc5a5824f1941 0x193c040809701f2 0x14c0028dc0803b 0x7e0a284fa800b)) (q (w 0x3ac03c8a311439 0x1b60d8806c80a7 0x12040c4f11099 0x19d441e409389da) (w 0x286828884e812f 0x11dc021c04312b9 0x35617380048197 0x39ea077c1390009))) (q (q (w 0x2dd43598b731d92 0x2a6a078c2c92046 0x47a07ec50f092e 0x377c39141018592) (w 0x16e4166810e8223 0x9e013876c821f 0x1974324841d1211 0x23c448f895f0dae)) (q (w 0x142d980310086 0xc400280430982 0x47e01880050ba6 0xc408f855112bd) (w 0xa4440d411f800a 0x21fc48089090556 0x257c021805310c2 0xc448f86d711e2)))) (q (q (q (w 0x1401885d3000a 0x2c443f4053823e 0x24c44ab850f0a12 0x47c0298079035a) (w 0x347c01880050086 0xc400285d3023e 0x2c611d83ec80a7 0x415408fc88310cd)) (q (w 0x249431684250d92 0x1400181dd1302 0x4ee82080528273 0x4f64048075135d) (w 0x249c40a80750111 0x2232044c0531242 0x224146862d1106 0x16cc19783eb027a))) (q (q (w 0x102c83180eb000a 0xdbc6b7408980a6 0xb04446884f10f6 0x14c20590630112) (w 0x23f4069408981d6 0x22448b890310b2 0x16cc197813b01d6 0x24b209cc139000a)) (q (w 0x243a09dc6c90dae 0x14c5fe8003137e 0x260209ec37f000a 0x220c42c411f823e) (w 0x3ac08f8089122e 0xa341ec862d027a 0x16cc1978003057e 0x1409d8139066a))))))))) (q (q (q (q (q (q (q (q (w 0x102c044902281d7 0xc07589251206 0x16cc09d832f00a6 0x1d44544089800a) (w 0x18c0ec812681d7 0xdc0dc82270592 0x15444ca80291232 0xde00285b3057e)) (q (w 0xdc4968a51125d 0x2242d9813b065e 0x15fc7184037800a 0xda044c9b31172) (w 0x221201bc00509da 0x14c00280030182 0xcd412c83d88183 0x12c3f68c9e823f))) (q (q (w 0x47c81b86790112 0xcbc1f580530182 0x12e00282bf0b66 0x408c6fb850f1159) (w 0x102c1ed8d810d66 0x12c485890f1222 0xfac0298003057e 0x12e00285b3065e)) (q (w 0x1d3c3b188030045 0x1e6c3c98ad10e12 0x102c58f84d30112 0x12c49289271206) (w 0xfac02986610006 0xdc00285b3065e 0x6e403189ae8047 0x154439180290816)))) (q (q (q (w 0x142d982bf051a 0x37dc078404b80a6 0xb0421f40c18816 0x1be440a8083156a) (w 0x1d457981d903ca 0x26bc57e879b00c6 0x102c81180e509a6 0x12c49289271206)) (q (w 0x14c001832f07d6 0x8c01b80050b66 0x249420580ea8047 0xd44557404b8006) (w 0xe5c2ef8bdd0c2e 0x1ea44018d871b46 0x26cc56884931382 0x21ec5d58b730f26))) (q (q (w 0x102c02588150582 0x2494493891b0b66 0x24bc33080050006 0x1afc36b892100a6) (w 0x13b401b80050046 0x2a840294023800a 0xe2444240378046 0xcd42968d088097)) (q (w 0x12c50a824110ce 0x1400189811306 0x8c0298bfd0097 0x367431a8e3e8107) (w 0x3d445d6874e81e3 0x90479980f112f2 0x1ba43ee8f3f0bd2 0x16245ba86b31d92))))) (q (q (q (q (w 0xa44b6886f0a5a 0x142d98995131a 0x14c4ef840b0592 0x3c607280ed0046) (w 0x2864348f3f0141 0x17cc1548411152d 0x2dd437480a10306 0x102c16485b30b12)) (q (w 0x14011805313be 0x4d444040a18cd6 0x8c029840b0142 0x28409a888c8143) (w 0x20c07680e501e2 0xdc025840b07d6 0x40da01bc02300a6 0x43c0604083868e))) (q (q (w 0xee416780ef0816 0x286011805307d6 0x6ec61681e50541 0x1d3c3e483bd1c86) (w 0x2a943af87690e12 0x2dd42058f3313a6 0x3cf417140c18592 0x1d6c4dd8a450ed2)) (q (w 0x30444088bd0712 0x2dd437086e90e8e 0x259407280ed0592 0xfac04180a112c6) (w 0xd1c002800300a6 0x243a01bc0370046 0x14c002800317fa 0x1edc4f383c68107)))) (q (q (q (w 0x2862aa844d0ed2 0x28448682b51b39 0x3cfc0f485a71dae 0x39437086e90e4a) (w 0x9c4154808301da 0x277c42c852d047a 0x243c1f585b31b02 0x1401189110006)) (q (w 0x34040c1408380a6 0x2dcc42c88130926 0x19ac20588b11a1a 0x16cc48b80831232) (w 0x242c0028003121e 0x20e0118053006e 0x244404183470ac1 0x8c01b890b121e))) (q (q (w 0x14001805307d6 0x142d9832f0126 0x12b43338c2e806f 0x2bb45b98453111a) (w 0x252420589df0d66 0xc5c589811312 0x14c01b86c90046 0x16440964083800a)) (q (w 0x25ec4b18d4d0127 0x2861a38003127a 0xf1c6ca825501ed 0x43c3b989c11006) (w 0x34343cd879315a2 0x19841a383b909a6 0x28401683850816 0x8c01b86d50106)))))) (q (q (q (q (q (w 0x1b545348053000a 0x20c0118005006e 0x26344a6853c805b 0x2cc420581ed068e) (w 0x260c01186d512da 0xdc35f8003005a 0xf4a011c053000a 0xc4bd890f06f2)) (q (w 0x14c1f58023000a 0xb6029802308ee 0x258a01bc9b9204d 0x90c26a408389da) (w 0x29140ed88848143 0x25ec011870b0e12 0x14001890f00a6 0x36c0508601164e))) (q (q (w 0xc449289830e46 0xb401180050006 0x14c23b854100a6 0xc04180a18046) (w 0x140508037000a 0x25ba01bc02300a6 0x243c025859d01ba 0x14001897b1306)) (q (w 0x11dc0118037005a 0x20a016c02300a6 0x39f201bc0050006 0x53c12989d71e36) (w 0x2c9c5af82730e12 0x36040d980790636 0x25ec17d802300a6 0xc016856912de)))) (q (q (q (w 0x140018925000a 0x1c2401981488097 0x22c43598b27197a 0x25ec02586791b02) (w 0xc0298023127a 0xd1c04940a1800a 0x1a540508981012a 0x14001897b127a)) (q (w 0xc041804b00a6 0x11dc011404b800a 0x41a04ac0530127 0x1b242968b9f06ee) (w 0x12a050c5cf000a 0x1294008404b812a 0x3b40728418812b 0x25bc19a81b30fa6))) (q (q (w 0x249406d8569040e 0xbec02980031306 0x12c002802d0c92 0x8c23b802300f2) (w 0x3d1449c40c180a6 0x1b5c2b4877b040e 0x24f448d894d1626 0x8c029800307ca)) (q (w 0x12c002802d0c92 0x31c4c040c18182 0x219c4d980a113a2 0x221459388b10e12) (w 0x304011805312de 0x14001897b127a 0x1cbc1f38acc81bb 0x33c478983c70dd2))))) (q (q (q (q (w 0xd1c22d806d086a 0x340c43380bd1302 0x260c06e81b316ca 0x14001893d12f6) (w 0x12c01682fb00a6 0x24c060802300f2 0x14c049803700a6 0x17c457480f88047)) (q (w 0xcbc41a402d9492 0x1b5c5f6403789e2 0x31742059063006e 0x8c04b82e70102) (w 0x12e00285b30062 0x8c04b8aa1006d 0xde00285b30062 0xdc36484f101b1))) (q (q (w 0x1404080050046 0x23ba01bc0230096 0x5d41ec83350dfe 0x316c37e82c705b2) (w 0x1b5c32480490ad2 0xb9c2058837106a 0xc40118097000a 0x14173810109e2)) (q (w 0xdc0188023012e 0x20a44d580768097 0x102c42288390142 0xc404b80031086) (w 0x1e62029c0050046 0x8c06a406d86fe 0x2e7c0d98dee80ef 0x20a419a87b71082)))) (q (q (q (w 0x55c5cd86c900a6 0x1441580d91316 0x1dc0188023012e 0x12c01b800509e2) (w 0xde01180050102 0xb9a025c0050aa2 0xc404b80050202 0x1fa403540538046)) (q (w 0x1f1418787b9040a 0x39347cb883b1b1e 0x177c2f8860504d2 0x11ec77380990172) (w 0x18e416c82db1e56 0xb740d983df0dfa 0x15a412d820718b6 0x20dc02988350092))) (q (q (w 0x150401880970006 0x1417386430d7e 0x1401b84f10046 0x167442040538096) (w 0x8c04b80050776 0x93c2e5406b8062 0x2066018e6d1842 0x143c4cc89ef0001)) (q (w 0x20ac06384eb0c52 0x204000c84b068e 0x102c41c80050b5a 0x20d44228031012e) (w 0x1cea040c02300d6 0x1acc3cb85110f92 0x102c2698aed0266 0x1a5441c80bd1052))))))) (q (q (q (q (q (q (w 0x1ac41a8031012e 0x401180811082 0x102c41c884500d6 0x13c40188023012e) (w 0x12c0298005006e 0x14011835700ee 0x20dc2b488348003 0x8e0f78310800b)) (q (w 0x257a018c2c1044d 0xc4413403791e2 0x1284309403183b2 0x1c1468c87828097) (w 0x14a435b40539ba2 0xfe4016820280d7 0x1b0c5c385a1093a 0x1de287893a805b))) (q (q (w 0x127429b82831c21 0xc5a040c6c30ba2 0x1f52049c0531b8a 0xdd471240a1822a) (w 0x322c2d340b98002 0x400980bd92fe 0x55448a83b5066a 0x222a060c00109e2)) (q (w 0x39b448a850714d6 0x4142788993103a 0x30633a80010182 0x30606084ef08f9) (w 0x139c06084f11255 0x306000805d1992 0x264063c0010ced 0x215c2d282291782)))) (q (q (q (w 0x4328855711da 0x6425a83ee81ab 0x3c7432585af087a 0x30a00cc001116e) (w 0x6e402888eb052a 0x16bc15f8879044e 0x116206cc001038a 0x131c17b40dd8da2)) (q (w 0x14ba072c0010d22 0xb4c08c84ab07ee 0x417640ed8002 0x37600080dc81df) (w 0x97a078c4e51321 0x1c343d88a5b1ba2 0x1db43b880e313ae 0xcd41e083210ed2))) (q (q (w 0x8c405c80e510da 0x38fc4bf86350c7a 0x173c2d780d50af2 0x7144c2892b0716) (w 0x264c00080ed07d6 0x3b42728915001e 0x38e0788c070002 0x38c00081c501b9)) (q (w 0x376272827701e2 0x264c60380791a69 0x3c4077897f001e 0x185a071c00101ba) (w 0x2b1c30a84930576 0x228c0df85f51116 0xff42b6865f0cde 0x2e47f885db05ee))))) (q (q (q (q (w 0x14b4085837511b6 0x264c2e78c071256 0x245416980f1001e 0x24a05cc00101c6) (w 0xacc05787051ba2 0x275c5a687710f6a 0x1c3c388871314ae 0x21b459380938e12)) (q (w 0x3bc4c9897f0172 0x25144c280f1001e 0x301c49580dd00f2 0x2e627282770002) (w 0x26468d8d351229 0x25fc31a81410396 0x264c69d85ab144a 0x3da4077831907aa))) (q (q (w 0x23a41dc85cf001e 0x304424800100f2 0x139407880b901ba 0xaa41b68946801f) (w 0xfdc084836101f6 0xb4c36684ab0b5e 0x40e2821f122a 0x2e45c4897e8173)) (q (w 0x3c4ad8001038a 0x3041ff40b99322 0x148473640dd801e 0x2e44c980dd12d2) (w 0xf1a05cc92b1322 0x168414b897f004e 0x12742fa88110c32 0x18dc336882d1782)))) (q (q (q (w 0x39a47c8827b066a 0x25142ad85cf0d9e 0x3c4ad80c11092 0x25a429080b91256) (w 0x9e000899101ba 0x2644013803d09e9 0x23aa013c00f0182 0x1b3425583b103ea)) (q (w 0x16c40e2864905a6 0x16744ca40b98002 0x3760018981043e 0x245c06e80d91259) (w 0x9c00780430172 0x212c00780ca8173 0x9c00189810182 0x1d94013400f8172))) (q (q (w 0x1634593400f801e 0x3fc462837a804f 0xf3a05cc0010b5e 0xb5405c40c1858e) (w 0x71438c866505f2 0x174082800f0cf2 0x2ac18240b98002 0x352c1e240ab954a)) (q (w 0x1ea44108ceb1a32 0x11f410e8df70ed2 0x32e1c482fb07d6 0x261402e892b09de) (w 0x2b2206cc001001e 0x222a06ec001039a 0x2e605c8d1301b2 0x36600086c70741)))))) (q (q (q (q (q (w 0x7e256850d003d 0x8ca05cc0b91091 0x76414940e38002 0x19c00486cb05a2) (w 0x4bc095802100c6 0x2e417d83eb001e 0x21b408589a30612 0x35f2072c001038a)) (q (w 0xe3c52d8ce5077e 0x27044eb87710f6a 0x1c2c38487110e26 0x261417d83eb01ca) (w 0x25fc33082e50716 0xe2c543800f01aa 0x3964b4800f0cc2 0x39449580e30149))) (q (q (w 0x7144b482fb001e 0x105c36040e58002 0x5436580cd128e 0x18c0338f870012) (w 0xfac097812b0042 0x35425880b905f6 0x21b408589a30612 0x3bda00ac001038a)) (q (w 0x265c1048d1903ca 0x26dc17d83eb16b6 0x26ec3b887b51116 0x5438487110e26) (w 0x3544bf8985033e 0x16bc00b88f70c9a 0x56000800f038a 0x7644458a1116b5)))) (q (q (q (w 0x1b2a076c00f069a 0x40318f870582 0x54076812f01df 0xe1c29840ed8172) (w 0x1a141e089b70702 0x35c4e087710f6a 0x3b438587110e26 0x156c00a8513069a)) (q (w 0x2c40b44015801e 0x23dc00a892b057e 0x35407289930c9a 0x71417d85af002e) (w 0x256c271800112d2 0x36040378008802b 0xfac4d78c0d0e92 0x2c6445800105f6))) (q (q (w 0x4bc07e80d71451 0x1bd40ec81e501de 0x67c4c282fb07d6 0x144c20586b31bee) (w 0x644bf840b0162 0x211c4c983b90996 0x25a405c8015001e 0x1e00080068033)) (q (w 0x21e40dc8f8f044d 0x71400385af057e 0x64058c92b0002 0xe2428a8e428033) (w 0x3e7c6b9888b1046 0x35629181551326 0x34b4072caa51501 0x54007840b01aa))))) (q (q (q (q (w 0x71400b8b350172 0x5e00080190b5e 0x5c4bf80811471 0x5600c80150b5e) (w 0x1cf46ac8ad30ae5 0xd2c09780210256 0xfac55280e50e12 0x5e205819f05f6)) (q (w 0x30a00ac0150161 0x31c0a6809903fe 0xd9c038857702e6 0x168406e88ed0216) (w 0x432888570aae 0x1e40f08b488033 0x15bc00340818716 0x3e2476f8fe1128e))) (q (q (w 0x31c6da80990bde 0x16840e4807110f2 0x155c42b865111da 0x1a5436d808112fe) (w 0x138c085800f0cf2 0x405c80150772 0x2c669e888a8103 0x54063c07903c2)) (q (w 0x19c426d40d58172 0x72478e85eb0406 0x264c06a897f01db 0x20600a82fb0102) (w 0x2d3418180c1008d 0x784384870f1376 0x42c03c812f0002 0x306000886d06ce)))) (q (q (q (w 0x640c48d0d1045 0x20449580c112fe 0x21b42718969002a 0x3bf433f40198172) (w 0x31b438983f50f6a 0xa8a040c001025e 0x14c128849b0e96 0x2bc02382150a96)) (q (w 0x295c4eb8b4d0f6a 0xfac384870f0e26 0x4bc0f0807905f6 0x35c2029c51300f2) (w 0x31ec2c186ef0812 0xc0c023862704a2 0xe4c4dd8a57169a 0x2e54384870f0732))) (q (q (w 0x14c445812f1692 0x1e44c2800f018e 0x540f080b90032 0x14e17d80a4808f) (w 0x256c00c800f02a6 0x6407689928033 0x5417d804712fe 0x664ad827712b6)) (q (w 0x11e05c81252062 0xb44c9807918f9 0x25fc02389690996 0x5405c80191372) (w 0x14042f68010805b 0xb0c25381b50c36 0x63437b81790146 0xb449586d906ce)))))))) (q (q (q (q (q (w 0x155c47685a101ba 0x5400c89b912fe 0x11c4b4801b0a46 0x6200dc0010216) (w 0xe745e2402d82aa 0x70447c8486808f 0x192c45b8f1d0406 0xbec016899303ae)) (q (w 0x644dc897f0996 0x56000801b002a 0x432a81050141 0x21e402880c28033) (w 0x297200dc1b9044e 0x7d41138191063e 0x16bc15f801a805b 0x6e00081c5000e))) (q (q (w 0xed419a83f3001d 0x207402e892b1326 0x212400a8915020a 0x16bc01640518002) (w 0x1b3400383f7128e 0x5448a82d3038a 0x6044de40a18002 0x143c28480770676)) (q (w 0x19841c88ce70d32 0x25144c2888b0147 0x4c4bf866105ca 0x24542718969001e) (w 0x2964ad8001002a 0x5ac24f80b501a1 0x40858cb100e2 0xa2c0ae8162815f)))) (q (q (q (w 0x251c0458f1f0972 0xaec0fd80af1792 0xcd42f9807b1046 0x4944d182f70132) (w 0x14427189690142 0x42c16985db01f2 0x1ee0008015122a 0x34646758d4b1a0d)) (q (w 0x1ec43b78aa30412 0x84c39a8b4d0f02 0x7345e48f1f03b2 0x25144c2807b0356) (w 0x25a402880a100f2 0x176c07c800f09c6 0x5448a810b05a6 0xb7a03dc88b0002))) (q (q (w 0x1c4c06b838d0706 0x144c1a681311682 0xfdc5e485948117 0x21b4445808b01c2) (w 0x3c052899300f6 0x1e41698945130a 0x138c4b486550142 0x24541dc805112b6)) (q (w 0x2f2203dc001002a 0x24ac0128f1107ee 0xb4c4ad865500f6 0x960008015122a) (w 0x4c03dc3c312fd 0x9402880a100f2 0x4e0008015122a 0x4a00ac5130651))))) (q (q (w 0x1394009402599a2 0x19841c58d3280a3 0x4c007855112be 0x7142d888e5066a) (w 0x402880131212 0x78403c8d908117 0x14448489550116 0x9601280130006)) (w 0x4c272801b123d 0x255468280368117 0x3c04580511212 0x9601280130006)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,2040039),(2,9187509956589203669016),(3,1343635),(4,19949194611137382822494212),(7,1876092),(8,14631420108),(9,2031845),(10,563006584780415005),(11,170158797820716992257293201719966375813126),(12,139652406632601),(13,15369510952),(14,140204713115831),(15,15385147557460805148701),(16,18790686725),(17,9076653868811560542248),(18,15369420886),(19,571992890495279129),(20,17047003262),(21,5132036476173130536090726915252366),(22,8560140531147125874728),(24,76775349573438764631777296),(25,27716706391),(27,117656200593472),(28,140200686117036),(30,139104865755329),(32,292764214429294599),(33,136903559970902),(34,1139536065151549495),(35,4685864838128457687048),(36,869299743725125656),(37,15101280465),(38,123708011634845),(41,9150287691929185165367),(42,4612122915424696803357),(44,140204713115863),(46,12953264180),(48,59848285179029953738506375),(50,463924093771915281),(52,2576175538225075417860921795027005),(53,16980353230),(54,188579062997117),(56,14832746653),(59,123315045764145496264917058),(61,1117019157263753224),(62,79723788034088),(63,84121834545192),(64,7932807070168287223816),(65,136904633532512),(66,84121834528808),(67,84122371432488),(68,1860056472005304375),(70,15385147562957692182545),(71,84672462872628),(72,2576168107864535259525770471915564),(73,46691709480439255545211382885062516744),(74,119860794867857),(75,14362001432),(76,12483674284),(78,103915527053364),(79,106115557081140),(81,2576175536713918174868932229865503),(83,124531165755384482742116377),(84,614075992150516293606721724497),(85,8377402763490216417795196804644919),(86,8560081975006121230376),(88,9149877824774836789256),(89,4422080338314117699579800034803847),(91,32038674262801896899411984),(94,9150620958299060183100),(97,9798992004),(100,74961296590080741196177437),(101,4543638598652838465877996955050015),(105,139104933036072),(108,140202833617041),(109,1157562001888428096),(111,1153027619761160244),(113,12953354397),(114,3210048756537667059767),(115,1843224),(116,210015244214327),(117,53331011772433),(121,71939794175233697900789892),(122,90170222338100),(124,140200551833772),(125,10000425012),(129,846760851511083048),(130,10268876852),(132,139100905914420),(133,10537312308),(134,10000310324),(136,9187591064266000228407),(137,100615582834820),(140,968374534258720808),(141,9445881522745175892020),(142,76774574895770362650345524),(144,1121500773101920308),(145,1013416031312806033),(153,53332421566493),(161,139650796011693),(163,4686035998006323896349),(165,824242853374230568),(170,136347965382711),(175,1148553160883183793),(178,1788082988123365394),(179,1148539963723669556),(184,97868213100596),(189,1288056434617212954),(191,188033133101159),(200,1044926384022028328),(204,106115154288692),(205,1441221704109490207),(206,1148544913673740328),(207,68723839295543),(208,109407917236304),(209,633901471001066590067103170599),(210,140200685862964),(211,824250550828695592),(220,1044931881580167208),(222,95118829191208),(225,90718635196456),(226,125905154768936),(233,1026915284114505769),(239,106115691372716),(246,563003285842878534),(247,100617059360808),(248,96218475716648),(249,127005338427432),(250,100616522227752),(251,127005875298344),(258,1035923583015108649),(260,193522435891291),(262,53332153065480),(263,55011880739633654969933878),(264,103371939267685651202752599),(269,91820295004200),(270,1860034479222349855),(271,572013783363887159),(272,97317853143080),(274,792724804889280552),(275,1044931881714614312),(277,1148544913002471464),(278,1044931881714384936),(279,15503982688),(283,1139516820543406132),(284,18790686727),(290,876646),(291,25703538775),(292,7785350241959946649652),(293,572025879535607895),(294,139102986444974),(299,484580037223544979833145699940831389499438),(302,17046904958),(310,130302598029444),(315,16644759648),(317,1153060607593136180),(322,572017632325894206),(323,633902378359595161836838142124),(324,1148557009911996468),(326,136905708019752),(338,106114751782952),(339,671084177931837448),(340,11879702568),(344,106114751766568),(347,9408807852128613900340),(349,12483698833),(350,869295345074602036),(351,12953460776),(352,11879456808),(354,100616321048628),(361,12282388532),(362,12550823988),(363,139101174235188),(366,1148553160547639473),(370,572024229798355023),(371,16710942744),(373,1148539965200146604),(375,103914923008052),(376,103366039732276),(377,103366039601204),(378,97867541938228),(379,846774597487591476),(380,103365100077108),(388,12483698728),(389,1013416028762390664),(391,104465886920854),(399,12819341489),(401,77077544414123640489361580),(405,16644841496),(406,9335160511064878801074),(407,140754200363191),(409,16979828788),(414,76473118375285377283366964),(416,9445881522749001277492),(428,106115557187636),(429,57733181580107307199561768),(431,103916399468596),(433,139101174374452),(434,106115557072948),(435,106115556941876),(436,1139531664957300788),(438,70124560519167615516966952),(440,103915459944500),(441,1153060607593127988),(446,633900262296643962814129111226),(465,9445840957362776997928),(471,9076667382909312073768),(473,9408979023553499947060),(474,103366375186484),(475,1148557007630352436),(481,56630687506440),(484,869299743725330484),(486,876630),(488,136903559790678),(497,1044930230432989224),(500,122113314174702019548659741),(501,1491011),(502,70126183859674299409661992),(505,1116962534965387324),(507,125906027847732),(519,572013784102264911),(522,1044962121573064870),(527,226507784724509),(530,136905774383158),(531,5699671573178793311365848164302914),(534,3210026233040562544665),(545,572017631654584375),(546,70126183859667699789512744),(547,15033171992),(548,4686022487209253724191),(551,140200686092463),(553,307041169708493862060008423452),(554,63475837256996001871011892),(564,1135037413527888044),(565,572025878662840349),(569,103366039478324),(571,56630687637529),(573,1148555360443310255),(578,824226905019629593),(599,4685909894469454929975),(603,103366643712052),(628,1148557009710751796),(639,7896071240446439505981),(641,16912449560),(654,127005338173480),(665,140203236532443),(673,801724854700613693),(678,9445881510652963987646),(679,235853633560605),(680,17114800168),(684,15436906723),(689,262463237633895815541051154436),(692,136904567169207),(693,33551455035463848864268334),(709,124809335308436),(714,9076662876008936013876),(716,1071984270166769830),(718,17114800357),(724,15638257704),(728,136904835899432),(729,16712015912),(733,572004985794428983),(734,436899745752383536),(737,103366375276596),(752,279253416017076244),(763,100616321007668),(765,484618917142421688622428176836339312377897),(766,1148524020133707828),(767,1153060604707446836),(768,9298194941127789568041),(772,97868145918004),(775,76169411045731338307141684),(778,9150575970685123567641),(789,1927607717301207090),(791,9445881510652963987496),(797,2398324453952106733576),(812,9445804946159421489325),(820,1139516820878950452),(826,14362550358),(831,990910128676118580),(832,103366375145524),(837,819690320177823768),(838,1026875694917255192),(850,1477236207812550661),(856,1153061708313116862),(857,6510272591),(861,9335079406134445023319),(870,1031427681042202664),(873,1139542110049198132),(879,9445872504002122743953),(882,1860020734655873062),(883,15101247574),(890,463918595073040422),(894,74355948493304299130757207),(896,9445872513898734166068),(898,193520556793885),(899,563017030140698653),(902,3449113),(904,3514649),(905,3547417),(910,3514655),(913,136905774579814),(917,135802303709236),(918,100616321081396),(925,7261414630130764430353781572075586),(926,1783483730447679532),(932,292764214429392915),(934,3350833),(936,140754468184116),(945,3547447),(947,136901411913752),(954,572025879401054268),(959,3481929),(961,14942340130748496445506),(970,2924897),(975,9187523467392112312344),(976,563003284097843229),(982,572025879065714750),(983,8486321976870955196441),(984,3514721),(988,3416421),(989,3121509),(995,3449191),(996,3481959),(1002,9372053975568166846516),(1007,103366039642164),(1016,77380661434346623454306356),(1020,1040432130981806132),(1024,233104988913774),(1029,58035486799474759088373812),(1036,9335174025162362724404),(1040,23623114829),(1042,1148557008301383732),(1048,1153060607593242676),(1052,548888),(1059,572025877991792695),(1071,1153027620096680081),(1073,56630687752199),(1077,2089330854743483207648287756976153),(1080,1603411766250586148),(1084,127558717841460),(1095,262469585527588075255755751428),(1100,125357547167876),(1104,990907379897016372),(1106,1116993323170717828),(1111,12617670708),(1113,1148524020133584948),(1117,136905708339393),(1118,1396151622304153631),(1119,9408879933364500881543),(1124,81922609283096),(1130,172881056634404904272801227475779668123673),(1138,1044961020249145396),(1140,139101174472756),(1147,1148554259388358860),(1148,9408969986661927780404),(1185,77380550659309886483300463),(1205,16912449632),(1223,572010485164728382),(1227,1441187618913443871),(1229,9408947487359112798260),(1234,210015244755006),(1236,1148539965200187542),(1238,47834057613320),(1239,47833453633544),(1241,3383639),(1243,193522435891277),(1244,56630687752233),(1245,3383607),(1246,15089999660526313381934),(1249,563017030140919868),(1250,563017030409396301),(1252,66498963579883003948712076),(1254,194072325636151),(1255,188574767497271),(1262,47830702170131),(1266,4612235513111626752041),(1267,1603336999258169389),(1272,3137889),(1274,2941271),(1275,1144019321397625006),(1279,3579028674008131797040),(1281,193520556802065),(1283,135800693096500),(1284,140204712886333),(1286,4686035980413936566320),(1296,136349710721076),(1313,105015844151461),(1316,140202833731774),(1322,1333156203773370385),(1327,314470321470415540720478142508),(1328,1603336999258103813),(1333,3579082729298489434143),(1334,227057674674238),(1347,4612235510912603635741),(1348,10920927390935567114248),(1350,17047494782),(1355,9335174028461703037104),(1362,1860034479557951543),(1369,1855551774141546556),(1379,4686022487208448499743),(1384,3514711),(1392,436899745752399932),(1398,53332488675398),(1414,77380550686333686760472748),(1415,1153049059767738449),(1416,153934379556881),(1427,18790817817),(1431,1143993478645817425),(1437,563003285574262813),(1438,227057674494007),(1440,2398355985746165399560),(1446,3481897),(1453,1396151622304055327),(1456,117661570228358),(1460,122414069709916001290829830),(1463,77380034150468127577997446),(1464,168797668150216573936684183442075429158916),(1465,53332153073734),(1470,1126035161940942995),(1471,27649187865),(1481,1148544910854865071),(1482,216195324652494856),(1483,1441220604597764125),(1499,226509394747400),(1501,436899747228794935),(1502,9371981886633818906665),(1505,117657945956485),(1507,1416267478904474746426018125508525269551751176),(1508,1117010917370028164),(1516,8486511133003174191143),(1518,871547570499917299768749309996),(1521,140204712845519),(1526,136902083084312),(1529,1040435979809603759),(1538,77380661366797577248817318),(1542,3210026233039891406868),(1547,8412152194057900466201),(1548,1135012671898640540),(1550,1108016912255041711),(1553,572017630178164784),(1554,1612345298225864751),(1559,4686022481711024578591),(1560,119996218070693340279676946),(1570,9298194926832661831741),(1575,1008876141962518583),(1588,1603350193599430733),(1591,572025878663102526),(1593,170428463505427),(1600,14611406631727425667101),(1609,136904230830166),(1622,16643702808),(1628,11252991316006586122306),(1629,170427993694255),(1630,53331682992153),(1632,14020088501504192159789),(1640,16710811672),(1645,120960709066900),(1647,1477224662940590105),(1652,108312969494662),(1653,1441220604597854239),(1655,4095636594410358423596),(1667,53171655395067583412431608611286155295),(1670,6509764625),(1671,130307430326404),(1673,704536),(1684,37782510824074426181738525),(1689,572024227247931452),(1694,2398324448454548594696),(1695,11437445232199360462895),(1702,572025878663102524),(1704,2941239),(1713,193522435891229),(1721,9408852909568585605265),(1727,69823350890544),(1728,5838675975),(1730,572024230268117084),(1739,23623114769),(1744,463924093772234760),(1751,563003285909987388),(1754,120960977502356),(1760,16644251744),(1769,4685909891720206098463),(1775,1035897740129394743),(1781,495452590436966470),(1784,22951977047),(1787,68725987041367),(1790,572025875844030490),(1792,572025876515250217),(1799,1860056470931382303),(1800,1153061709118496990),(1804,4612122911576070422557),(1813,2251609936497299083896645445173292),(1815,4685909894467978453023),(1816,227054990057510),(1817,1720444885033033783),(1820,1441187618577842207),(1825,18790686737),(1830,1612349146651205719),(1833,572017632325795902),(1839,1117020816129425449),(1855,1148538315932745878),(1861,1040435979809603750),(1865,1148545463832068262),(1869,8412706204991989383300),(1870,886453927976544622506294968326),(1875,227054990114871),(1877,1134986279256858705),(1883,56631627538470),(1899,14905541226988472623148),(1912,1860056472005304382),(1916,119688342114800850189107244),(1917,1035875746742345758),(1922,124829855588569268135583809),(1925,6752310062980900307046),(1936,2150098845719558013830939430526982),(1940,1153061709118496958),(1944,11806335077677747380245),(1987,136349105725449),(1995,495452590638293074),(1999,1148554259522642124),(2022,1139547607807819828),(2037,227061969641527),(2043,4685936913316963606569),(2083,15100985398),(2092,27716804695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733475 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xd6404f82a506d9 0xd7c154836c80a3 0x3862045c001013a 0xfb414b82c1165e) (w 0x25b4045886f1832 0xc00786790aa2 0x30c1dc84ed11ca 0x16c443c81c5000e)) (q (w 0x942dd80010026 0x16c40e288e5066a 0x2162050c0010026 0x242c20580550116) (w 0x13b406180a1121e 0x16c400388e510f2 0xc012800f038a 0x377a050c0010026))) (q (q (w 0x3fdc42140a59372 0x13c44dc8842815f 0x2840098003004a 0x944dc80a0816b) (w 0x1c2410e88848173 0xc05c8079025e 0x9405a80a10026 0x2d43b38012816b)) (q (w 0x28423b80248173 0x4c00180b5121e 0x107c42d40a18172 0x30c472808b0112) (w 0x1c43c8925125e 0x3c0e2801b0aa2 0x16b401280a10006 0x22ea044c0010026)))) (q (q (q (w 0x2244dc89250222 0x28400980030b5a 0x26e40124089804a 0x30c02889208117) (w 0x1c472887909da 0x400981c50b62 0x20c05080890116 0x14600980030112)) (q (w 0xc48784770035 0x1a2c01280131206 0x6e00080a100a2 0x198417280a31055) (w 0x20e44228843109a 0x16742788003001e 0xb406140258026 0xfdc0e286cd000e))) (q (q (w 0x21fa016c00105a6 0xb941e689310146 0x1464af89550cc2 0x1394016802508ee) (w 0xc00d859d0b5a 0x109a041c00f0026 0x37dc5938cbd092e 0x144041893d1306)) (q (w 0x1674001800f004a 0x4c2d6802d09ca 0x11dc492400f8036 0xb4007891f000a) (w 0xc2d6856909ca 0x4c00d84f105f6 0x4c2d8802c800b 0x111c23b8962801f))))) (q (q (q (q (w 0xc27684e512a2 0x1400d800f0026 0x30c0428444800b 0x42425b8098801f) (w 0x6e40c885ff03e2 0x422009c00100fe 0x214081819103e6 0x3d400980c3001e)) (q (w 0x188c372400f8002 0xd3454383c10ed2 0x36c391865c8027 0x9600083708037) (w 0xbd2016c00105e1 0x417940518002 0x22600083648107 0xbe2045c00105ed))) (q (q (w 0x408540a18002 0x2d600080fa8147 0xb4a05cc0010219 0x416a40c18002) (w 0x34600082ee818f 0x288206ac00111d1 0x42e140d78002 0x276000809c81b7)) (q (w 0x27a06ec0010bed 0x42fe409f8002 0x37e00080de81db 0x183a077c0010c11) (w 0x408440f18002 0x3de000811a81eb 0x19a207dc00111f1 0x433f40fd8002)))) (q (q (q (w 0x406000868081ff 0x22083c00102cd 0x436940098002 0x42e0008c168213) (w 0x13a2086c00102e1 0x4090410f8002 0x45600081a48223 0x1c0208dc00108e5)) (q (w 0x41e4411f8002 0x23e000808e8243 0x1cb2093c0010e55 0x41b9412d8002) (w 0x4d600087508263 0x1f5209cc0011f99 0x43f8413b8002 0x50600087f8827b))) (q (q (w 0x20620a2c0011015 0x441241498002 0x53e0008830829b 0xa220a8c00104f5) (w 0x419941578002 0x57600087de82b3 0x11520b0c0011141 0x415e41638002)) (q (w 0x5a600088ae82cf 0x16520b5c0011165 0x4464416d8002 0x5c600082c482df) (w 0x9220b9c00105ad 0x41b141758002 0x5f6000836882f3 0x66208ec0010239)))))) (q (q (q (q (q (w 0x408241818002 0x60e0008366820b 0xcf20c2c0011335 0x450341878002) (w 0x176000805c8313 0x8da0c5c0010909 0x40e1418d8002 0x66600082b6831f)) (q (w 0xd020d2c0010379 0x41da41a98002 0x40e0008102835b 0xe8a0d7c00107c5) (w 0x408c41b18002 0x6ce00083ae8233 0xeda0a5c0010295 0x434641b58002))) (q (q (w 0x6e600083b2836f 0x2202000c0010d15 0x26e44ad41bb9a7a 0x6fe0c18082837b) (w 0x256a0e0c0c70131 0x127c04a41c387a2 0xdfc0884095818a 0x71619a8082818b)) (q (w 0x61a0e3cc190409 0x19c0044187893e 0x84095815b0e92 0x1c244cb8e2f025e) (w 0x24544458b3d0ed2 0x25a4656892b07d6 0x1ec40b28c8082b7 0x5a408d80c282cb)))) (q (q (q (w 0x2d405c80c28237 0x2e40c780508393 0x30c05a816c8397 0x42c08c81cb1792) (w 0x30432a80191092 0x256c002869502b6 0x2d408b816c8033 0x30408c81cb0186)) (q (w 0x644b440b58caa 0x1c3463981648033 0x1da43b687711376 0xf1405f812e822f) (w 0x27343b487090a92 0x3a205fc38b167a 0x892074c54913e2 0xf620adc2b1034a))) (q (q (w 0x59606a82bf0da2 0x30c050c18f0141 0x46a0b7c16902de 0x30432a81190366) (w 0x7360d283ec8233 0x28606180b90141 0x2820dfc0a3037d 0x63c44c40a182d2)) (q (w 0x28c07180ff02ee 0x37f4637813f0a0e 0x222c0028183073a 0x26da07fc99112d2) (w 0x14a09fcc690f2a 0x14e4c8896901fe 0x42c02981191229 0x174424895b12d2))))) (q (q (q (q (w 0x564029c0050032 0x146424f80b281ff 0x252059c06b0a52 0x1a4c147866d04da) (w 0x1f4059824d023e 0x46405081430016 0x59436882bf01aa 0x17434a8173032a)) (q (w 0x3fc00c805312b6 0x1744b488490216 0x139400cc0050032 0xb1c69f8bdc80a7) (w 0xd2c3b187b10106 0x201440183350676 0x255c4988e331a66 0xe2c0e180430cc2))) (q (q (w 0xa82059c0190146 0x1dd424d874d04aa 0xdfc5638077141a 0xcd4188887f1386) (w 0x20c13881ef05ca 0x255c49880a3021a 0x3040e180430cc2 0x247c05989090c92)) (q (w 0x722059c01900a6 0x11aa07fc31503ea 0x14c021886109fe 0x6464980190166) (w 0x144c224887e8167 0x18cc48481bf10c2 0x16cc36b828d065e 0x10c4a886610166)))) (q (q (q (w 0x20f200cc0530032 0x254400c86750216 0x25d200cc00500a6 0x51c4364043800a) (w 0x6410f892a80a7 0x264063815c8167 0x16a428e81af01ea 0x33bc2388b608233)) (q (w 0x7cc2f7829d0b32 0x3a472989ff04e2 0x5bc24d833501ea 0x46435d807f1046) (w 0x24ac4bf838b0b52 0x1400c80b30996 0x432074c5031092 0x16a428e81af0382))) (q (q (w 0x21c6cb8822823f 0x200c3d88053023e 0x2124495897f1c66 0x32e2029c0b301d2) (w 0xa844108df108ea 0x9e44e689cf0a92 0xe2c2dd80bf04a6 0x26144958d7f0886)) (q (w 0x6402982fb07d6 0x3d40a080bc80a7 0x52c0d68113066a 0x140c4958849122a) (w 0x1eb2059c0530032 0x7bc18780bd86fe 0xc3c04781a6817f 0x2640868145064e))))))) (q (q (q (q (q (q (w 0x6b40778113017e 0x212406081050296 0x2140c8408f922a 0x16a418a88a5031e) (w 0x23c4bf81f70ca6 0x2cc42489150182 0x13d2029c0530032 0x23e00c84cb024a)) (q (w 0x344113405380a6 0x1b7c54b8e9b0212 0x124c403868f0582 0x151c2a48d970a0e) (w 0x72c4218ef10f52 0x18c431984f10716 0x34c36481390c5a 0x1400c80030b66))) (q (q (w 0x2602059c0530a06 0x29a05fc92d043e 0x2cf4433897b022e 0x4e410f84af0716) (w 0x6417d83eb0006 0x6405980bf02b2 0x1e7a053c0530006 0x62a059c5b309e2)) (q (w 0x114c2568667185e 0x1f411640bf82a6 0x2fc07881c903ea 0x3bc416087a90a8e) (w 0x21ac1bf8eab092a 0x30432485550dfa 0x245c4c489491302 0x16cc001892d12ee)))) (q (q (q (w 0x188440040bf800a 0x177c7268f970f92 0x124c40982c1152e 0x1554205886b01d6) (w 0x192421283eb121a 0x642d980bf01a6 0x14c05380b3000a 0x13c41238842814f)) (q (w 0x2fb400180191c66 0x18aa059c0a700a6 0x1a944d282fd111e 0x1ee43bf880318d2) (w 0x79c3c9879715a2 0x102c75b840f09a6 0x248c49389250aaa 0xc00c80b3108e))) (q (q (w 0xfac053866100a6 0x1bf2059c00505f6 0x2f60608649017a 0x2fe4208843106a) (w 0x34627880050006 0x195c15489430495 0x18cc212810d01de 0x1405185b30cf2)) (q (w 0x134c036831081a7 0x304205810d03de 0x1b6002896f121a 0x185c82c85c51565) (w 0x21ac12584930bbe 0x19841f5890f0aaa 0x58c2e280f281d3 0xdfc0278775023a))))) (q (q (q (q (w 0x7bc60e8311045a 0xcd46a680e90276 0x72c08680830552 0x1b405181250d2a) (w 0x7b403440eb800a 0xc2420580e90496 0x30406383eb121e 0x34c03689c501d6)) (q (w 0x1a633085b30006 0x25bc432840b00a9 0x1f1c74e406d800a 0x72439487ff007e) (w 0xdfc0788783134a 0x1bf4172855503da 0x217443388690816 0x192403689c50e0e))) (q (q (w 0xc034820f0182 0xfe06886610cf2 0x248c48180bd1249 0x140018019007e) (w 0xfe05980a700a6 0x1bf2029c1550031 0x36d43188095051e 0x1a615780c102c2)) (q (w 0x208c034818700d5 0x25d42bd80651cbe 0x1a600281ad01ea 0x222c09b80a91ba5) (w 0x1a44bf814117e6 0x74c01d8035005e 0x6b40b880ef01ea 0x35c02989150182)))) (q (q (q (w 0xfc281892b1092 0x16f2017c0050032 0x1a614d834911aa 0x2b8414283391df1) (w 0x1cf414c8c2280d7 0x2354285833914be 0x1ae034806b0a22 0x2722017c08f005d)) (q (w 0x58c6da8175026e 0x2c01d80350a0e 0x150c0e98d4d001a 0x2454060817101de) (w 0x35c383886d02aa 0x1433080191092 0x2e017803f1256 0xcec4de80770121))) (q (q (w 0x1e423b8bc7041a 0x26144ba89e51c02 0x1400c8661128a 0xbc01f800b1256) (w 0x3607781d28017 0xa3c0cb802b0c31 0x53c0a882bb183a 0x152428384930262)) (q (w 0xdfc77887a90a8e 0x201c06086490dfa 0x3fdc0328135106a 0x13c442088430d92) (w 0xc01f80190a06 0x2602015c0050016 0x1aa017c00308ee 0x24c5b48c311dae)))))) (q (q (q (q (q (w 0x1e46c089dd00d2 0xfac488890f10b2 0x3bc5e181d2806b 0x1a5406e803b8276) (w 0x192406081250996 0xcd406d4069800a 0xdfc32f81d31a66 0x130c08886410262)) (q (w 0x1a405c81c9097e 0x4d401a80c10c92 0x1400185590d92 0x640158027005e) (w 0x24b2013c00b007e 0x9e00580270272 0xc00c84f1015d 0xac27880be8057))) (q (q (w 0x2c001803f0032 0x1eba015c005004e 0x11dc433402f908e 0x4b201ac6610e0e) (w 0xd401dc0a30076 0x49401780c10c92 0x6426586950056 0x9c0058003007e)) (q (w 0x78475b402b800a 0x304324803a805f 0x26e400a890310b6 0x9c015892509e2) (w 0xfc00c84cb0d2a 0x2e002800b0006 0x141c1ec837f131d 0x354368817d02f2)))) (q (q (q (w 0x2c0aa89151322 0xd5471540278032 0x31bc6c28aed063a 0x144c0998daf138a) (w 0x174424402b8cc2 0x604015886c806b 0x25144c28975122a 0x64005802700a6)) (q (w 0xbc2d94027800a 0x1ea42a385070292 0x5e41ec837f1de2 0x1b5c0db82e701aa) (w 0x73201dc0050772 0xafc2d98b0d0476 0x140c12585df005e 0xb9c00182fb0076))) (q (q (w 0x1436b83b9036e 0x192402486fc805f 0x6dc01780010182 0x1402e83b905ce) (w 0x5242618126805f 0x25dc14685b301aa 0x2c3c6f5403b800a 0x2604205855516e6)) (q (w 0x524261818c807f 0x16cc319803f0093 0xc36b828d057e 0xee00180a50076) (w 0x6201fc1a31bd5 0xee00580270076 0x25bc029c01510c9 0xfc75b4069800a))))) (q (q (q (q (w 0xfe002840b0aaa 0xfc4bd802b10cd 0x16cc31981bf00d2 0xc36b828d057e) (w 0xfac00180a50cf2 0x2c013803b05f6 0x12448b402b8032 0xa342d986330c92)) (q (w 0x5f426180fc8077 0x144bb890d007f 0x3adc0f18b708093 0x151c09486a50e0a) (w 0x3bc438487790f52 0x8346d0837f092e 0x5e4205885907b2 0x244448780d502b2))) (q (q (w 0x1a603c83eb122e 0xf2c7788bb70201 0x1e44c086fd06fe 0x192406f803f0182) (w 0x12436b800300d2 0x2c013802f0076 0x216201dc02b0032 0x192421280d3002a)) (q (w 0x604029403f851a 0x126002896f121a 0x60c42f80651025 0xc487801510b2) (w 0x99c30c40158dae 0xf2c0ef849301b6 0x1bf46d085df0242 0x37c32480c10496)))) (q (q (q (w 0xcc2b540538dae 0x31bc6c287a904fe 0x24f443385131ac6 0x6044e2820d00a6) (w 0x12403c8661002a 0xec001802f007e 0x6400580270056 0x5608881c88017)) (q (w 0x1c240f28f210255 0x2a9437a80e510c6 0x313c00c40278816 0x3c1400c402b8016) (w 0x3fc09d402f8016 0x7140cd40338182 0x1c24095888101c2 0x258c223802f0ed2))) (q (q (w 0x242c060800b0006 0x2c49089690056 0xee0058968805f 0x186201fd0590031) (w 0xab460e81ab10e2 0x4a4070816701ba 0x1de43db8cdf0926 0xa3403c803f0e12)) (q (w 0xac48580c10c92 0x1b5c4b185550816 0x111c017803b0006 0x1400589610032) (w 0x2c27680428017 0xae272892a8033 0x158a017c4e30015 0xbc373403b9512)))))))) (q (q (q (q (q (q (q (w 0x13bc005402f8016 0x554017403f9092 0xfa2029c9150093 0x36043b4870916d2) (w 0x222c1c88a6d13ba 0x54409a827110da 0x1b3c01e85211256 0x2614005854112d6)) (q (w 0x28c4364065928a 0xfcc19a834d0106 0x19402489150182 0x27da024c02f007e) (w 0xc2c1ef83e1051e 0x11c0318f870326 0xafc36c869505f6 0xf0a023c00b1116))) (q (q (w 0x6c4329897f1f0e 0xafc02389150246 0xfc024892b0db2 0x2dfa023c02f0016) (w 0x126495888b1c1e 0x36002800d00a1 0x1894203808d0bf5 0x1ee400f89b3099e)) (q (w 0x2c444d7870b0e12 0x21b40c9882300e6 0x1b6402680df1322 0x2c4458049007a) (w 0x2614023802f0032 0x13b4029803f128a 0xd4495400b8016 0xc440e3811a8033)))) (q (q (q (w 0x192406080030222 0xd602c8992805f 0x21b201ec00b012e 0x13bc0ac89690192) (w 0x10c01e84cb1092 0xcb201ec00b0a06 0x6a43548011027a 0x6e40da86b917c6)) (q (w 0x2c01a403f8c9a 0x3cc201ac95b1322 0x2eec10e8c0d0ed2 0x8400440478712) (w 0x87460687090e92 0x25a44458047808e 0xd4265804510c6 0xfac01e89151322))) (q (q (w 0xe041e04035800a 0x126c040403d8676 0x354465d404580ea 0xd2c02280b7184a) (w 0x11601e89971c72 0x390a024c5070c29 0x12450187b50e26 0x11444540498176)) (q (w 0x256c48a8985006a 0x22022cd130086 0x4ac0108c7303ce 0x1c34445838916b6) (w 0x1143b4876d1376 0x54c689891507d6 0x1361a68d28808b 0x2dc4f387bb1981))))) (q (q (q (q (w 0x2e5c01e8049070e 0x24544c285550782 0x344c021834d12b6 0xd4022886d0a26) (w 0x1242a787708093 0x9dc01a804510da 0x79412b404592b6 0x39435987b70cf6)) (q (w 0x29ac75b8df7033e 0x102c2aa8389043a 0x5fc4fa873a8093 0x15546fb86b3027e) (w 0xd41f5800b0996 0x21246e080450086 0x218c01380168087 0xe2420586f503ca))) (q (q (w 0x10c4c2803507d6 0xf0a00bc915008a 0x5c445402780ea 0x30c07d8b7c802f) (w 0x3041d68022806b 0x72401a40238c9e 0xd6c06d40358c9e 0xc4402780f9034a)) (q (w 0x43401a81f5062a 0x8c32780c10396 0x156400b89930047 0x1400583b90af6) (w 0x5ec0678008802f 0x178438e806f00ce 0x32ec13987610162 0xf471c834b016e)))) (q (q (q (w 0x222c68683890782 0xd61f58985122a 0x162c20d80cd19d1 0x3a4c056800900e2) (w 0x8e403184150b2e 0x4ac097802103b2 0x1db44dd870d060a 0x208c16080350ed2)) (q (w 0xfac44583891a1a 0x6e44c885a9122a 0x28c0a9864b0bd6 0x264c4ad819d12d2) (w 0x2c689801712fe 0x21b4026888a8013 0x6e44c889150012 0x6744b4864b0bd6))) (q (q (w 0x5c4bf899312b6 0x68474940098016 0x208c003849b0436 0x21403f80870186) (w 0x16a44248993023e 0x2c004801712fe 0x264450489968043 0x29ac3d087690a0e)) (q (w 0x2c4c98389043a 0x8845b78e92806b 0x464007807f0436 0x3e2f585a90d72) (w 0x21b40078b3b1321 0x5c4bf89930042 0x2c42480090996 0x1c24020812e801f)))))) (q (q (q (q (q (w 0x222c010c047043a 0x2454004800f007b 0xf448a400987d6 0xcac4b4400f87d6) (w 0x3e1c31d403d8012 0x222c30d82970582 0x17ac36185330096 0x5c4bf89150b52)) (q (w 0xf400489691326 0xd6c08140098016 0xd6a01ec113010a 0x1c01680c3009e) (w 0x2d45e180078182 0x3a2c07c81a5007a 0x264c4bf81f71e16 0xee400b80090182))) (q (q (w 0x213427880098016 0x5e00485510016 0x102c37a80270061 0x260c2d984e512be) (w 0x5c48c80090006 0x242a8800b0052 0x3740038014802f 0x30401480330396)) (q (w 0x2c00480170c92 0xc2ac83b90046 0x1e00280170012 0x13d2004c00b1325) (w 0x694143401580ba 0x6fc0c180e30c72 0x25404d88f6802f 0x16c02b8e7f1352)))) (q (q (q (w 0x1f404c815b00be 0x61415f80a1089e 0x1c495822b0ab2 0x1425880090c9a) (w 0x1f40f880608047 0x336c0e484d709b2 0x12941be8d0f08d2 0xbac31c88f70396)) (q (w 0x27c04485f308f6 0x61400b81950046 0x164115864d0ab2 0x1b1400c81250962) (w 0x1c4958009022a 0x1c4958015000a 0xf0c4ad40158a82 0x18bc4bf8f8709c6))) (q (q (w 0x24ac4b486c501b2 0x5400480070032 0x242a8892e8013 0x722003c00b000e) (w 0x6241f6822703e2 0xc2d9828d057e 0x2c01480070012 0x19240d980da802b)) (q (w 0x1c0048029002a 0x1e00485510016 0x2600380050215 0x28c0068bc302d9) (w 0x5600380c10c86 0x5e005825d1099 0x42c5de80031325 0x2c48c896d002e))))) (q (q (q (q (w 0x2d0200bc005000e 0xcd407081c9018a 0x1e44c980db01ba 0x1c0058171109a) (w 0xe9408889928047 0x36c028809f0392 0x5c0608023125e 0x4d200bc00b0052)) (q (w 0x32c68940238d72 0x13c44c289151116 0x9e00380230a06 0xc04b80491085) (w 0x20d4415884909ca 0x9c4208845107e 0x1441c80230a06 0x21b401a8d128047))) (q (q (w 0x13c44b489151116 0x4c28140278046 0x78475b8097007e 0xe2400185591086) (w 0x20d4414882b1092 0x8c0138841107e 0x5c00280070772 0x8e35c80f68027)) (q (w 0x144c5c9809d10d9 0x25c37e8daf12fe 0x25d407c81990a06 0x98c19a802312d2) (w 0x3040b881ad09e2 0x20a2011c0050c9e 0x334400a840b00aa 0x55c42184e50a06)))) (q (q (q (w 0x8c41f88490006 0x4e1dc80170026 0x14003800f0215 0x42c0108efa801f) (w 0x243a010c005000e 0x3c00180210786 0x141f580790216 0xc5ec400f800e)) (q (w 0x3c48589690376 0x3e009800700f2 0x8245ee82991a0d 0x1dc43da8a8919d6) (w 0x1c443898497169a 0x4bc65e820d0e1e 0x25d44a2888b1322 0x1c0858079130a))) (q (q (w 0x11dc6224021800a 0x1403c810b1682 0xdfc07880e1000e 0x840018015005e) (w 0x132c06081250772 0x8600280070216 0x254200ec1570039 0xc4b184e50786)) (q (w 0x7403c802112d2 0x5c009800f000e 0x78475b8cd0801f 0x40db801905ce) (w 0x60028007001e 0x3a9c0ec837f1809 0x4bc20287091c62 0x25fc36289af0bd6))))))) (q (q (q (q (q (w 0x132c48a81bd1256 0x3fac3844013800e 0xb740c1812f07b2 0x1e44dc801b124a) (w 0x2c35f86430006 0x1c00187af000e 0x189424b85fa8037 0x26cc3da84cf0a8a)) (q (w 0x1c2438987b9003e 0x4bc28989ad0e16 0x9144b7888510ce 0x1400380791372) (w 0xc00383eb0f5e 0x1c03c80130036 0x180408781388037 0x4c00186430036))) (q (q (w 0x26004800700f2 0x258c27289b9006d 0x244858969045e 0x2c00780170002) (w 0xe9c37e4001800e 0x641738bed19a2 0x193c060800f036e 0x2600280170002)) (q (w 0xac07684d9020d 0x5200cc4f50027 0xa9c07840158302 0x304492802f0816) (w 0x6e003800300f2 0x5ac5e181c90019 0x304092801b01da 0xdc00c8015000e)))) (q (q (q (w 0x24092801d0026 0x2c00b800f0002 0x2aa004c0e70003 0x3844358863506fe) (w 0x2a32007c5eb0c96 0x34f2009c0010016 0x21fc00381e100f2 0x5627189090386)) (q (w 0x222a007c9bb001d 0xea00bc007085a 0x2d3445e862714c2 0x1c2438787b91376) (w 0x25bc69e812f0e16 0x1e400b8003110a 0x1400389b9048a 0x241f58015208e))) (q (q (w 0xa5c32c40058002 0x13b403c807a802b 0x541914017800e 0x8440ec81fd172a) (w 0x3ca400886350c6e 0x14cc2f586c31492 0x29544114015800e 0x148c0128d730116)) (q (w 0x22a00cc0070146 0x99c13588bf0392 0xa5c32c86190022 0x64436834d077a) (w 0x3043618e110c6a 0x15040a6896b09da 0x46299804b0bd6 0x1964521831f01b5))))) (q (q (q (w 0xeac07c80111f3e 0x2d343b8801506fe 0x1c2438787111366 0x256c00b85eb025e) (w 0x2403c84ed09c6 0x1400080130d86 0x6f44bf4005800e 0x4600384ed122a)) (q (w 0x4bc7cf800f0e11 0x153430c80390bb2 0x2454495815f0096 0xc32585eb0a66) (w 0x1e427180370022 0x4c00580070d86 0xe00280090002 0x72429a8bc30019))) (q (w 0x24ac076816b020e 0x1c060812509da 0x2400280030026 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h16 h28 h36 h44 h47 h52 h56 h58 h59 h64 h79 h92 h106 h108 h120 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,Z982,(R u106 Z1758 106),(R u120 Z2889 120)⟩,⟨⟨Z178,(R Z3972 u79 79),Z178,Z178⟩,(R u21 Z1145 21),(R u101 Z1986 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u106 Z498 106),Z4049,(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R u101 Z2317 101),Z3390⟩,⟨⟨(R (R (R Z749 u11 11) u16 16) u47 47),Z4152,(R (R (R Z749 u11 11) u16 16) u47 47),(R (R (R Z749 u11 11) u16 16) u47 47)⟩,Z1554,(R (R Z2615 u52 52) u59 59),Z3658⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3913,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1027,(R Z1814 u100 100),(R u57 Z2924 57)⟩,⟨⟨(R Z294 u69 69),Z3989,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1205 u56 56),(R u120 Z2051 120),Z3241⟩,⟨⟨(R Z563 u79 79),Z4070,(R Z563 u79 79),(R Z563 u79 79)⟩,(R u21 Z1455 21),(R u106 Z2367 106),Z3488⟩,⟨(R u21 (R u1 Z849 1) 21),Z1580,(R u120 Z2674 120),Z3746⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3932,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1064 85),(R u101 Z1891 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z400,(R Z4011 u60 60),Z400,Z400⟩,(R u120 Z1227 120),(R u108 (R u106 Z2154 106) 108),Z3297⟩,⟨⟨Z619,Z4091,Z619,Z619⟩,Z1510,Z2435,Z3524⟩,⟨Z922,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3783⟩⟩,⟨⟨⟨Z139,Z3951,Z139,Z139⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u57 Z3106 57)⟩,⟨⟨Z459,Z4029,Z459,Z459⟩,Z1288,Z2222,Z3319⟩,⟨⟨Z702,Z4133,Z702,Z702⟩,Z1533,(R (R Z2565 u52 52) u58 58),Z3578⟩,⟨Z945,(R Z1658 u92 92),Z2823,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,(R u36 Z1771 36),(R u120 Z2893 120)⟩,⟨⟨(R Z189 u100 100),(R Z3976 u79 79),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1166 85),(R u101 Z1996 101),Z3204⟩,⟨⟨(R u106 Z503 106),Z4055,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1379,Z2332,Z3432⟩,⟨⟨Z817,Z4158,Z817,Z817⟩,Z1559,(R Z2620 u59 59),Z3666⟩⟩,⟨⟨⟨Z61,Z3918,Z61,Z61⟩,Z1038,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z2928 57)⟩,⟨⟨Z305,Z3997,Z305,Z305⟩,(R u120 Z1215 120),(R Z2059 u100 100),Z3257⟩,⟨⟨(R (R (R Z587 u11 11) u16 16) u44 44),Z4074,(R (R (R Z587 u11 11) u16 16) u44 44),(R (R (R Z587 u11 11) u16 16) u44 44)⟩,(R u85 Z1482 85),(R u106 Z2372 106),Z3505⟩,⟨(R u85 (R u65 Z875 65) 85),Z1588,(R u120 Z2680 120),Z3758⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3937 u60 60),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1069 85),(R u101 Z1896 101),(R u121 Z3029 121)⟩,⟨⟨Z404,Z4015,Z404,Z404⟩,(R u57 Z1239 57),(R (R u106 Z2168 106) u122 122),(R u120 Z3301 120)⟩,⟨⟨(R Z643 u5 5),Z4099,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1514,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3547⟩,⟨Z926,Z1634,Z2771,Z3789⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3955,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1110 85),(R u101 Z1939 101),(R u57 Z3118 57)⟩,⟨⟨Z470,Z4034,Z470,Z470⟩,(R Z1313 u58 58),(R u108 Z2255 108),Z3325⟩,⟨⟨Z712,(R Z4138 u60 60),Z712,Z712⟩,Z1539,Z2577,Z3614⟩,⟨Z957,(R u37 (R u1 Z1677 1) 37),(R Z2830 u56 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1012 u52 52),Z1783,(R u120 Z2902 120)⟩,⟨⟨Z284,Z3981,Z284,Z284⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R Z3209 u122 122)⟩,⟨⟨Z541,Z4059,Z541,Z541⟩,(R Z1389 u92 92),Z2344,Z3437⟩,⟨⟨Z822,(R Z4165 u60 60),Z822,Z822⟩,Z1563,Z2636,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3922,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2937 121)⟩,⟨⟨Z332,Z4001,Z332,Z332⟩,Z1219,(R u121 (R u106 Z2093 106) 121),Z3261⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4083,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u85 Z1493 85),Z2379,Z3510⟩,⟨Z897,(R Z1602 u79 79),Z2688,Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3941,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z434 65),Z4019,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),(R (R (R Z2194 u11 11) u44 44) u59 59),(R u120 Z3305 120)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4124,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1518,Z2485,Z3564⟩,⟨Z931,Z1642,(R u120 Z2791 120),Z3816⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z3961 u79 79),(R u36 Z157 36),(R u36 Z157 36)⟩,Z1129,Z1958,(R u121 Z3143 121)⟩,⟨⟨(R Z481 u42 42),Z4040,(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R Z1336 u92 92) u122 122),(R u108 (R u106 Z2265 106) 108),Z3331⟩,⟨⟨Z719,Z4142,Z719,Z719⟩,Z1543,(R Z2588 u122 122),Z3618⟩,⟨Z968,(R u101 (R u65 Z1703 65) 101),(R u120 Z2840 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3905,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1016,Z1810,(R u120 Z2909 120)⟩,⟨⟨Z288,Z3985,Z288,Z288⟩,Z1187,(R u36 Z2024 36),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z558,Z4064,Z558,Z558⟩,Z1393,(R u106 Z2361 106),Z3460⟩,⟨Z830,Z1570,Z2643,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3926,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1879 37),(R u121 Z2941 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4005,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1223 120),(R u121 Z2106 121),(R u120 Z3292 120)⟩,⟨⟨(R u108 Z600 108),Z4087,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1503,Z2420,Z3517⟩,⟨Z903,Z1606,(R u37 (R u21 Z2716 21) 37),Z3776⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3945,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),(R u37 Z1911 37),(R u108 Z3086 108)⟩,⟨⟨(R u65 Z446 65),Z4025,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1274 121),(R u108 Z2203 108),(R u120 Z3310 120)⟩,⟨⟨Z681,Z4128,Z681,Z681⟩,Z1527,Z2537,Z3572⟩,⟨Z936,(R Z1654 u92 92),(R u120 Z2795 120),Z3823⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3965 u79 79),(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1133 21),(R u37 Z1970 37),Z3158⟩,⟨⟨(R u106 Z492 106),Z4044,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2285 37),Z3339⟩,⟨⟨Z723,Z4147,Z723,Z723⟩,Z1547,(R Z2593 u122 122),Z3652⟩,⟨Z972,(R u36 Z1728 36),Z2850,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,Z983,(R Z1761 u100 100),(R u120 Z2890 120)⟩,⟨⟨Z179,(R Z3973 u79 79),Z179,Z179⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R Z3183 u58 58)⟩,⟨⟨Z499,Z4050,Z499,Z499⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u101 Z2322 101),Z3412⟩,⟨⟨(R (R Z750 u11 11) u47 47),Z4153,(R (R Z750 u11 11) u47 47),(R (R Z750 u11 11) u47 47)⟩,Z1556,(R (R Z2616 u52 52) u59 59),Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3915 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,(R u36 Z1819 36),(R u57 Z2925 57)⟩,⟨⟨(R Z296 u69 69),Z3990,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1206 u56 56),Z2052,Z3247⟩,⟨⟨(R Z564 u79 79),Z4071,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u85 Z1475 85),(R u106 Z2368 106),Z3495⟩,⟨(R u85 (R u65 Z862 65) 85),Z1583,Z2675,Z3747⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3933,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1065 85),(R u101 Z1892 101),(R u121 Z3026 121)⟩,⟨⟨Z401,(R Z4012 u60 60),Z401,Z401⟩,(R u120 Z1228 120),(R u108 (R u106 Z2156 106) 108),(R u120 Z3298 120)⟩,⟨⟨Z621,Z4093,Z621,Z621⟩,Z1511,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3525⟩,⟨Z923,(R (R Z1630 u16 16) u64 64),(R u101 (R u85 Z2746 85) 101),Z3784⟩⟩,⟨⟨⟨Z141,Z3952,Z141,Z141⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u57 Z3111 57)⟩,⟨⟨Z460,(R Z4031 u60 60),Z460,Z460⟩,(R (R Z1310 u28 28) u58 58),(R u108 (R u106 Z2250 106) 108),Z3321⟩,⟨⟨Z705,Z4134,Z705,Z705⟩,Z1536,(R (R Z2567 u52 52) u58 58),Z3579⟩,⟨Z946,Z1659,Z2824,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3898,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,(R u36 Z1773 36),(R u120 Z2894 120)⟩,⟨⟨(R Z191 u100 100),(R (R Z3978 u60 60) u79 79),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1167 85),(R u101 Z1997 101),(R Z3205 u122 122)⟩,⟨⟨(R u106 Z504 106),Z4056,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1381,Z2333,Z3433⟩,⟨⟨Z818,Z4159,Z818,Z818⟩,Z1560,Z2626,Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3919 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1039 u92 92),(R (R u36 Z1840 36) u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z308,Z3998,Z308,Z308⟩,Z1216,Z2064,Z3258⟩,⟨⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R Z4076 u60 60),(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44)⟩,(R u85 Z1484 85),(R u106 Z2373 106),Z3506⟩,⟨Z883,Z1592,Z2682,Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3938,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1073 85),(R u101 Z1898 101),(R u121 Z3036 121)⟩,⟨⟨Z405,Z4016,Z405,Z405⟩,(R u57 Z1242 57),Z2170,Z3302⟩,⟨⟨Z650,Z4100,Z650,Z650⟩,Z1515,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3550⟩,⟨Z927,Z1635,(R Z2776 u56 56),Z3791⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3956,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1111 85),(R u101 Z1940 101),(R u121 Z3132 121)⟩,⟨⟨Z471,Z4035,Z471,Z471⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2259 108),Z3327⟩,⟨⟨Z713,Z4139,Z713,Z713⟩,Z1540,Z2580,Z3615⟩,⟨Z959,(R u37 (R u1 Z1678 1) 37),(R u120 Z2837 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1013 u28 28) u52 52),Z1785,(R u120 Z2906 120)⟩,⟨⟨Z285,Z3982,Z285,Z285⟩,(R u85 Z1171 85),Z2011,(R Z3210 u122 122)⟩,⟨⟨Z546,Z4060,Z546,Z546⟩,(R Z1390 u92 92),Z2345,Z3439⟩,⟨⟨Z823,(R Z4166 u60 60),Z823,Z823⟩,Z1565,Z2639,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3923,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1049 21),(R u37 Z1873 37),(R u121 Z2938 121)⟩,⟨⟨Z333,Z4002,Z333,Z333⟩,Z1220,(R u121 (R u106 Z2096 106) 121),Z3262⟩,⟨⟨(R u108 Z595 108),Z4084,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1496,Z2411,Z3512⟩,⟨Z898,(R Z1603 u79 79),(R u120 Z2691 120),Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3942,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1078 21),(R u37 Z1907 37),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z440 65),Z4020,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1265 121),(R (R (R (R Z2195 u11 11) u44 44) u47 47) u59 59),Z3306⟩,⟨⟨Z671,Z4125,Z671,Z671⟩,Z1519,Z2488,Z3568⟩,⟨Z932,Z1646,(R u120 Z2792 120),Z3817⟩⟩,⟨⟨⟨Z158,(R Z3962 u79 79),Z158,Z158⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u121 Z3144 121)⟩,⟨⟨(R Z484 u42 42),Z4041,(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R Z1337 u92 92) u122 122),(R u108 Z2268 108),Z3333⟩,⟨⟨Z720,Z4143,Z720,Z720⟩,Z1544,(R Z2589 u122 122),Z3619⟩,⟨Z969,(R u101 (R u65 Z1704 65) 101),(R u120 Z2841 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1018,Z1811,(R u120 Z2910 120)⟩,⟨⟨Z289,Z3986,Z289,Z289⟩,Z1193,(R u36 Z2029 36),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z559 u79 79),Z4065,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1447,(R u106 Z2362 106),Z3463⟩,⟨(R u21 (R u1 Z836 1) 21),Z1571,Z2644,Z3724⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3927,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121)⟩,⟨⟨Z353,Z4006,Z353,Z353⟩,(R u120 Z1224 120),(R u121 Z2109 121),Z3293⟩,⟨⟨(R u108 Z609 108),Z4088,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1504,Z2425,Z3519⟩,⟨Z906,Z1608,(R u37 (R u21 Z2720 21) 37),Z3778⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3946,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R u37 Z1913 37),(R u108 Z3095 108)⟩,⟨⟨(R u65 Z447 65),Z4026,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1277 121),(R u108 Z2204 108),Z3313⟩,⟨⟨Z690,(R Z4130 u60 60),Z690,Z690⟩,Z1529,Z2541,Z3574⟩,⟨Z941,(R Z1655 u92 92),Z2797,Z3824⟩⟩,⟨⟨⟨Z172,(R Z3966 u79 79),Z172,Z172⟩,(R u21 Z1140 21),(R u37 Z1971 37),Z3178⟩,⟨⟨(R u106 Z495 106),Z4045,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1341,(R Z2299 u47 47),Z3341⟩,⟨⟨(R (R Z745 u11 11) u16 16),Z4148,(R (R Z745 u11 11) u16 16),(R (R Z745 u11 11) u16 16)⟩,Z1550,Z2594,Z3653⟩,⟨Z979,(R Z1737 u42 42),Z2858,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3886,(R u1 Z10 1),(R u1 Z10 1)⟩,Z985,Z1765,(R u120 Z2891 120)⟩,⟨⟨Z181,(R Z3974 u79 79),Z181,Z181⟩,(R u85 Z1157 85),(R u101 Z1988 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u106 Z501 106),Z4051,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2325,Z3417⟩,⟨⟨Z814,(R Z4156 u60 60),Z814,Z814⟩,Z1557,(R (R Z2618 u52 52) u59 59),Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1036 u92 92),(R u36 Z1822 36),(R u57 Z2926 57)⟩,⟨⟨(R Z297 u69 69),Z3991,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1213,(R u120 Z2053 120),Z3251⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,(R u85 Z1478 85),Z2370,Z3500⟩,⟨(R u85 (R u65 Z868 65) 85),Z1584,Z2677,Z3749⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3934,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R u101 Z1894 101),(R u121 Z3027 121)⟩,⟨⟨Z402,Z4013,Z402,Z402⟩,Z1229,(R u108 (R u106 Z2158 106) 108),(R u120 Z3299 120)⟩,⟨⟨Z622,(R Z4097 u60 60),Z622,Z622⟩,Z1512,(R (R (R Z2457 u16 16) u44 44) u47 47),Z3545⟩,⟨Z924,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2753,Z3786⟩⟩,⟨⟨⟨Z149,Z3953,Z149,Z149⟩,(R u85 Z1108 85),(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨⟨Z462,Z4032,Z462,Z462⟩,(R (R Z1311 u28 28) u58 58),(R u108 (R u106 Z2252 106) 108),Z3322⟩,⟨⟨Z708,Z4135,Z708,Z708⟩,Z1537,Z2570,Z3602⟩,⟨Z954,(R u37 (R u1 Z1666 1) 37),Z2826,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3899,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1010 u28 28),(R u36 Z1774 36),(R u120 Z2896 120)⟩,⟨⟨Z262,(R Z3979 u79 79),Z262,Z262⟩,(R u85 Z1168 85),(R u101 Z1998 101),(R Z3206 u122 122)⟩,⟨⟨(R u106 Z505 106),Z4057,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1384,Z2339,Z3434⟩,⟨⟨Z819,Z4160,Z819,Z819⟩,Z1561,Z2627,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3920,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1040 u92 92),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2935 121)⟩,⟨⟨Z309,Z3999,Z309,Z309⟩,(R u120 Z1217 120),(R u57 Z2076 57),Z3259⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4077,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,(R u85 Z1488 85),(R u106 Z2374 106),Z3508⟩,⟨Z894,Z1597,(R u120 Z2684 120),Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3939,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1901 101),(R u121 Z3037 121)⟩,⟨⟨Z406,Z4017,Z406,Z406⟩,(R u57 Z1245 57),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3303⟩,⟨⟨Z651,Z4101,Z651,Z651⟩,Z1516,(R u108 Z2468 108),Z3551⟩,⟨Z929,Z1640,(R Z2777 u56 56),Z3792⟩⟩,⟨⟨⟨Z155,(R Z3958 u60 60),Z155,Z155⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u121 Z3137 121)⟩,⟨⟨Z473,Z4036,Z473,Z473⟩,Z1319,(R u108 (R u106 Z2261 106) 108),Z3328⟩,⟨⟨Z714,Z4140,Z714,Z714⟩,Z1541,Z2583,Z3616⟩,⟨Z962,(R u101 (R u65 Z1692 65) 101),(R u120 Z2838 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3903,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1014 u28 28) u52 52),Z1808,(R u120 Z2907 120)⟩,⟨⟨Z286,Z3983,Z286,Z286⟩,Z1180,(R u36 Z2016 36),Z3211⟩,⟨⟨Z548,(R Z4062 u60 60),Z548,Z548⟩,(R Z1391 u92 92),Z2349,Z3445⟩,⟨⟨(R Z825 u79 79),Z4167,(R Z825 u79 79),(R Z825 u79 79)⟩,Z1566,Z2641,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3924,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),(R u37 Z1875 37),(R u121 Z2939 121)⟩,⟨⟨Z336,Z4003,Z336,Z336⟩,(R u120 Z1221 120),(R u121 (R u106 Z2100 106) 121),Z3263⟩,⟨⟨Z596,Z4085,Z596,Z596⟩,Z1500,Z2414,Z3514⟩,⟨Z899,(R Z1604 u79 79),(R Z2697 u100 100),Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3943,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1080 21),(R u37 Z1908 37),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z441 65),Z4021,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1268 121),(R u108 Z2197 108),(R u120 Z3307 120)⟩,⟨⟨Z677,Z4126,Z677,Z677⟩,Z1520,(R u57 Z2490 57),Z3569⟩,⟨Z933,Z1648,(R u120 Z2793 120),Z3820⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3963 u79 79),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1131 21),(R u37 Z1961 37),(R u121 Z3150 121)⟩,⟨⟨Z488,Z4042,Z488,Z488⟩,(R (R Z1338 u92 92) u122 122),(R u108 (R Z2274 u100 100) 108),Z3335⟩,⟨⟨Z721,(R Z4145 u60 60),Z721,Z721⟩,Z1545,(R Z2591 u122 122),Z3620⟩,⟨Z970,Z1712,(R u120 Z2842 120),Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1019,(R Z1812 u100 100),(R u120 Z2911 120)⟩,⟨⟨Z290,Z3987,Z290,Z290⟩,Z1196,(R u120 Z2045 120),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z560 u79 79),Z4066,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u21 Z1449 21),Z2365,Z3465⟩,⟨(R u21 (R u1 Z842 1) 21),Z1572,Z2645,Z3735⟩⟩,⟨⟨⟨Z87,Z3930,Z87,Z87⟩,(R u85 Z1061 85),(R u101 Z1889 101),(R u121 Z2943 121)⟩,⟨⟨Z363,Z4007,Z363,Z363⟩,Z1225,(R u108 (R u106 Z2145 106) 108),Z3294⟩,⟨⟨(R Z612 u92 92),Z4089,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1506,(R Z2430 u79 79),Z3521⟩,⟨Z920,(R (R Z1627 u16 16) u28 28),(R u101 (R u85 Z2736 85) 101),Z3780⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3947,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),Z1931,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u65 Z449 65),Z4027,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1280 121),(R u108 Z2205 108),Z3317⟩,⟨⟨Z700,Z4131,Z700,Z700⟩,Z1530,(R (R Z2562 u52 52) u58 58),Z3575⟩,⟨Z943,Z1656,Z2804,Z3825⟩⟩,⟨⟨⟨Z173,(R Z3968 u79 79),Z173,Z173⟩,(R u21 Z1142 21),(R u37 Z1974 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z496,(R Z4047 u60 60),Z496,Z496⟩,Z1352,(R u101 Z2304 101),Z3384⟩,⟨⟨(R (R (R Z746 u11 11) u16 16) u47 47),Z4149,(R (R (R Z746 u11 11) u16 16) u47 47),(R (R (R Z746 u11 11) u16 16) u47 47)⟩,Z1551,Z2607,Z3654⟩,⟨Z980,(R u106 Z1755 106),(R u120 Z2886 120),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3895,(R u1 Z15 1),(R u1 Z15 1)⟩,Z988,(R u36 Z1770 36),(R u120 Z2892 120)⟩,⟨⟨Z184,(R Z3975 u79 79),Z184,Z184⟩,(R u85 Z1159 85),(R u101 Z1995 101),Z3200⟩,⟨⟨Z502,Z4052,Z502,Z502⟩,(R (R Z1367 u11 11) u59 59),Z2329,Z3420⟩,⟨⟨Z815,(R Z4157 u60 60),Z815,Z815⟩,Z1558,(R (R Z2619 u52 52) u59 59),Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3917,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1037 u92 92),(R u36 Z1825 36),(R u57 Z2927 57)⟩,⟨⟨(R Z298 u69 69),Z3992,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1214,(R u120 Z2057 120),Z3253⟩,⟨⟨(R (R (R Z586 u11 11) u16 16) u28 28),Z4073,(R (R (R Z586 u11 11) u16 16) u28 28),(R (R (R Z586 u11 11) u16 16) u28 28)⟩,(R u85 Z1481 85),Z2371,Z3501⟩,⟨(R u85 (R u65 Z873 65) 85),Z1586,(R u120 Z2678 120),Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3935,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1068 85),(R u101 Z1895 101),(R u121 Z3028 121)⟩,⟨⟨Z403,Z4014,Z403,Z403⟩,Z1235,(R u106 Z2161 106),Z3300⟩,⟨⟨Z634,(R Z4098 u60 60),Z634,Z634⟩,Z1513,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3546⟩,⟨Z925,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2770,Z3787⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3954,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R u57 Z3117 57)⟩,⟨⟨Z465,Z4033,Z465,Z465⟩,(R (R Z1312 u28 28) u58 58),(R u108 (R u106 Z2253 106) 108),Z3323⟩,⟨⟨Z710,Z4136,Z710,Z710⟩,Z1538,Z2573,Z3613⟩,⟨Z956,(R u37 (R u1 Z1672 1) 37),(R Z2829 u56 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3900,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1011 u28 28) u52 52),Z1782,(R u120 Z2897 120)⟩,⟨⟨Z264,(R Z3980 u79 79),Z264,Z264⟩,(R u85 Z1169 85),(R u101 Z1999 101),(R Z3207 u122 122)⟩,⟨⟨Z506,Z4058,Z506,Z506⟩,(R Z1388 u92 92),Z2343,Z3436⟩,⟨⟨Z820,Z4161,Z820,Z820⟩,Z1562,Z2630,Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3921,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1041 u92 92),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2936 121)⟩,⟨⟨(R Z323 u5 5),Z4000,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1218 120),(R u57 Z2080 57),Z3260⟩,⟨⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),Z4078,(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44)⟩,(R u85 Z1490 85),Z2375,Z3509⟩,⟨Z896,(R Z1600 u79 79),(R u120 Z2686 120),Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3940 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,(R u101 (R Z1904 u69 69) 101),(R u121 Z3038 121)⟩,⟨⟨(R u1 Z411 1),Z4018,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1248 57),(R (R (R (R Z2193 u11 11) u44 44) u47 47) u59 59),(R u120 Z3304 120)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4102,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1517,(R u108 Z2478 108),Z3563⟩,⟨Z930,Z1641,(R u120 Z2790 120),Z3810⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3960,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1128,Z1957,(R u121 Z3138 121)⟩,⟨⟨Z476,Z4037,Z476,Z476⟩,Z1331,(R u108 (R u106 Z2262 106) 108),Z3329⟩,⟨⟨Z718,Z4141,Z718,Z718⟩,Z1542,Z2586,Z3617⟩,⟨Z967,(R u101 (R u65 Z1698 65) 101),(R u120 Z2839 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3904,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1015 u28 28) u52 52),Z1809,(R u120 Z2908 120)⟩,⟨⟨Z287,Z3984,Z287,Z287⟩,Z1182,(R u36 Z2022 36),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z554,Z4063,Z554,Z554⟩,(R Z1392 u92 92),(R Z2354 u42 42),Z3446⟩,⟨(R Z826 u79 79),Z1569,Z2642,Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3925,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1053 21),(R u37 Z1878 37),(R u121 Z2940 121)⟩,⟨⟨Z345,Z4004,Z345,Z345⟩,Z1222,(R u121 Z2102 121),Z3291⟩,⟨⟨(R u108 Z598 108),Z4086,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1501,Z2416,Z3515⟩,⟨Z901,(R Z1605 u79 79),(R u37 (R u21 Z2710 21) 37),Z3775⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3944,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),(R u37 Z1910 37),(R u108 Z3084 108)⟩,⟨⟨(R u65 Z443 65),Z4024,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1271 121),(R u108 Z2201 108),(R u120 Z3308 120)⟩,⟨⟨Z678,Z4127,Z678,Z678⟩,Z1525,(R u121 Z2516 121),Z3570⟩,⟨Z934,(R Z1653 u92 92),(R u120 Z2794 120),Z3821⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z3964 u79 79),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1132 21),(R u37 Z1962 37),Z3155⟩,⟨⟨Z491,Z4043,Z491,Z491⟩,(R Z1339 u122 122),Z2276,Z3337⟩,⟨⟨Z722,Z4146,Z722,Z722⟩,Z1546,(R Z2592 u122 122),Z3632⟩,⟨Z971,(R u36 Z1724 36),Z2849,Z3879⟩⟩⟩,⟨⟨⟨⟨Z35,Z3910,Z35,Z35⟩,Z1022,(R Z1813 u100 100),(R u57 Z2923 57)⟩,⟨⟨Z293,Z3988,Z293,Z293⟩,Z1199,(R u120 Z2047 120),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨(R Z561 u79 79),Z4069,(R Z561 u79 79),(R Z561 u79 79)⟩,(R u21 Z1452 21),(R u106 Z2366 106),Z3467⟩,⟨(R u21 (R u1 Z847 1) 21),Z1573,Z2646,Z3742⟩⟩,⟨⟨⟨Z88,Z3931,Z88,Z88⟩,(R u85 Z1062 85),(R u101 Z1890 101),(R u121 Z2944 121)⟩,⟨⟨Z372,Z4008,Z372,Z372⟩,(R u120 Z1226 120),(R u108 (R u106 Z2147 106) 108),(R u120 Z3295 120)⟩,⟨⟨Z618,Z4090,Z618,Z618⟩,Z1507,(R Z2432 u79 79),Z3522⟩,⟨Z921,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3782⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3948,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),(R u101 Z1932 101),Z3105⟩,⟨⟨Z455,Z4028,Z455,Z455⟩,Z1282,Z2214,Z3318⟩,⟨⟨Z701,Z4132,Z701,Z701⟩,Z1532,(R (R Z2563 u52 52) u58 58),Z3577⟩,⟨Z944,(R Z1657 u92 92),Z2806,Z3830⟩⟩,⟨⟨⟨Z175,(R Z3971 u79 79),Z175,Z175⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z497,Z4048,Z497,Z497⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2311 101),Z3388⟩,⟨⟨(R (R (R Z747 u11 11) u16 16) u47 47),(R Z4151 u60 60),(R (R (R Z747 u11 11) u16 16) u47 47),(R (R (R Z747 u11 11) u16 16) u47 47)⟩,Z1553,Z2613,Z3656⟩,⟨Z981,(R u106 Z1756 106),(R u120 Z2887 120),Z3883⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
