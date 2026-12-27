import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2689844 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226791) (lf 1108007568553951430) (lf 3326245)) (node (lf 110510650499205) (lf 136901614182553) (lf 55531914428452) (lf 10200834072)) (node (lf 14429659287) (lf 125907840344261) (lf 110016824881924623630434348) (lf 15436374118)) (node (lf 56628003282983) (lf 15906480269) (lf 140754200477928) (lf 15772418144))) (node (node (lf 873787397950718084) (lf 62125695639569) (lf 16980336797) (lf 3178821)) (node (lf 360314359609655304) (lf 68723570860085) (lf 128108608413863) (lf 10469269532)) (node (lf 828746454143238280) (lf 98530627489893313900199942) (lf 7449927759) (lf 125355600674856)) (node (lf 26391030841352) (lf 16040845519) (lf 8389607532) (lf 138554572243056))) (node (node (lf 1006706695) (lf 1482805) (lf 53332690001951) (lf 3260753)) (node (lf 15944596496389) (lf 1135011022429847708) (lf 136904835915977) (lf 1335326)) (node (lf 123156108116112) (lf 44535120437257) (lf 132507192107217) (lf 15033983072)) (node (lf 1532077) (lf 101553901283135817486237712) (lf 141304224751841) (lf 1532077))) (node (node (lf 13745036271623) (lf 12416508055) (lf 794718) (lf 3219847)) (node (lf 12147990677) (lf 491568) (lf 909419) (lf 11275624488)) (node (lf 55528894341157) (lf 1679555) (lf 2023651) (lf 126457259802696)) (node (lf 12685025453) (lf 5839151123) (lf 3293449) (lf 12685025453)))) (node (node (node (lf 548871) (lf 16040583343) (lf 1108007568553853078) (lf 3162411)) (node (lf 110512261177481) (lf 4228341811) (lf 1062977070778040484) (lf 10201096216)) (node (lf 1253401) (lf 15369609413) (lf 132507057823917) (lf 1925283)) (node (lf 11745435815) (lf 7449747535) (lf 140754200363192) (lf 15301697636))) (node (node (lf 2483200005) (lf 132503030800529) (lf 16980385949) (lf 3342661)) (node (lf 1543675923) (lf 4094009373) (lf 9076870068535266394278) (lf 10469531676)) (node (lf 10404369013426366930962) (lf 113812943986823) (lf 132507192058031) (lf 138549740404776)) (node (lf 6789194545579406164104) (lf 62127843434569) (lf 17249050875) (lf 6789194545579406164104))) (node (node (lf 1543626759) (lf 32988906012692) (lf 52232909938719) (lf 3244383)) (node (lf 10182728842672787832836) (lf 4228243487) (lf 132506789388489) (lf 1597470)) (node (lf 417827) (lf 43985364615176) (lf 8892402629997261095088) (lf 15436636262)) (node (lf 1532067) (lf 114912858284177) (lf 141304157569248) (lf 1532067))) (node (node (lf 22541666164741) (lf 1107989974287270038) (lf 17248821409) (lf 92368640737296)) (node (lf 17044108140563) (lf 680003) (lf 1958123) (lf 1597475)) (node (lf 88255274414894044026257412) (lf 1053962173398220994) (lf 2056371) (lf 138551887888456)) (node (lf 15906218149) (lf 14698602707) (lf 3227925) (lf 15906218149)))) (node (node (node (lf 1204357) (lf 3288719401) (lf 1827035) (lf 3309867)) (node (lf 7379454317793297612932) (lf 12819325083) (lf 1892455) (lf 123155503644696)) (node (lf 13745371906056) (lf 1630279) (lf 9298240007368015970476) (lf 16912449571)) (node (lf 15503515783) (lf 7449731087) (lf 8389615675) (lf 15435915366))) (node (node (lf 11074084997) (lf 3557187603) (lf 16980222109) (lf 3342663)) (node (lf 12013707411) (lf 68723570810925) (lf 9076870067985174806694) (lf 123155772080156)) (node (lf 33537050976269) (lf 127008023109831) (lf 1974385) (lf 123157382692916)) (node (lf 8560118009301034123400) (lf 62127843418185) (lf 16980484285) (lf 8560118009301034123400))) (node (node (lf 10134560903) (lf 103916265447573) (lf 6376054815) (lf 3195245)) (node (lf 10537312403) (lf 4228243487) (lf 128108474212521) (lf 15301640222)) (node (lf 1466531) (lf 8560226109437932765320) (lf 1007715) (lf 16107044931)) (node (lf 3288703013) (lf 114912724066449) (lf 3227907) (lf 3288703013))) (node (node (lf 40134926016521) (lf 12416622761) (lf 106993846205060452603936802) (lf 123154966773776)) (node (lf 47830433718279) (lf 1728707) (lf 68727060930661) (lf 13423108168)) (node (lf 125905424130181) (lf 7315497029) (lf 1126035161941164210) (lf 14362173526)) (node (lf 3288719399) (lf 14094467220) (lf 3293463) (lf 3288719399)))) (node (node (node (lf 1335431) (lf 62125695672361) (lf 16846119067) (lf 3227955)) (node (lf 113261375774854) (lf 1548349) (lf 56631426072614) (lf 15771828248)) (node (lf 101715631349911) (lf 47833655336967) (lf 62129856897103) (lf 13087604776)) (node (lf 22542605918217) (lf 16040730831) (lf 16980598971) (lf 16107044971))) (node (node (lf 13221666949) (lf 12148170899) (lf 6510338139) (lf 3293515)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 128108608659625) (lf 131951865233436)) (node (lf 52231030431767) (lf 8486466157489704943750) (lf 62129789829168) (lf 13423370312)) (node (lf 483373) (lf 62128917192777) (lf 8188182590) (lf 483373))) (node (node (lf 11208417415) (lf 828761849185206420) (lf 123710025162959) (lf 3309935)) (node (lf 10268876933) (lf 4161241136) (lf 136904835670185) (lf 16107044894)) (node (lf 55528357437477) (lf 630851) (lf 811059) (lf 16913031292)) (node (lf 4094009381) (lf 8265082710607389065360) (lf 3318163) (lf 4094009381))) (node (node (lf 92919001325703) (lf 16711622825) (lf 59930162520101) (lf 131951059927056)) (node (lf 10268893331) (lf 55530236715013) (lf 68727060930605) (lf 15033720928)) (node (lf 6641602578041397330052) (lf 1679557) (lf 16577781975) (lf 138552827412566)) (node (lf 7449468967) (lf 51682885648406) (lf 3293467) (lf 7449468967))))) (node (node (node (node (lf 155653) (lf 11745419407) (lf 999917328870719638) (lf 3211559)) (node (lf 110511187370117) (lf 1116994424494424216) (lf 59380406452260) (lf 10939990040)) (node (lf 14429642899) (lf 15369576645) (lf 110016824868412175078228012) (lf 876579)) (node (lf 56627600613383) (lf 1695823) (lf 1153058410315186360) (lf 131956428636256))) (node (node (lf 1409359877) (lf 7583703057) (lf 1843405) (lf 3195205)) (node (lf 114910844690577) (lf 4094074925) (lf 127008828350631) (lf 10940022812)) (node (lf 828750302635278472) (lf 98531217785703672605851654) (lf 7449927727) (lf 11275165736)) (node (lf 26391030824968) (lf 16040714383) (lf 68727664902204) (lf 138555109113976))) (node (node (lf 1543577607) (lf 33538661834789) (lf 6510338127) (lf 3293521)) (node (lf 29139004497941) (lf 1564735) (lf 136904835915945) (lf 11274616862)) (node (lf 1335331) (lf 43985364631620) (lf 141303419363537) (lf 15301640259)) (node (lf 1433763) (lf 101553901350691461298487312) (lf 141304224686305) (lf 1433763))) (node (node (lf 22541666164743) (lf 12819161239) (lf 6510329936) (lf 83572547584016)) (node (lf 12147925125) (lf 1597507) (lf 876643) (lf 12080021539)) (node (lf 55528894275589) (lf 1695939) (lf 2023635) (lf 13422649416)) (node (lf 15906250925) (lf 1761491) (lf 3293453) (lf 15906250925)))) (node (node (node (lf 548883) (lf 16040452239) (lf 9076798001593970114710) (lf 3195179)) (node (lf 110512261243017) (lf 12819341499) (lf 1044961022799544484) (lf 13087473688)) (node (lf 13745439023113) (lf 125907840311429) (lf 139104127590605) (lf 16107044899)) (node (lf 11342766215) (lf 6375989319) (lf 2056315) (lf 15772450916))) (node (node (lf 4630683653) (lf 1080961229026328744) (lf 2072781) (lf 3162439)) (node (lf 1812127763) (lf 8389107757) (lf 8781695141208057757862) (lf 13087506460)) (node (lf 10404369013426501148690) (lf 127008023060679) (lf 131407143362735) (lf 13087703092)) (node (lf 8560118009301034123428) (lf 62128917192783) (lf 16980599021) (lf 8560118009301034123428))) (node (node (lf 2617434119) (lf 29140413874196) (lf 6376087583) (lf 3318163)) (node (lf 10182836931262867980292) (lf 516143) (lf 132506789388457) (lf 13422362654)) (node (lf 811043) (lf 128106595131529) (lf 9445818464107209818288) (lf 1925187)) (node (lf 1925307) (lf 132506252353743) (lf 3162371) (lf 1925307))) (node (node (lf 40133852209157) (lf 1107986675349635222) (lf 1153045214564843680) (lf 13087408144)) (node (lf 47830433718291) (lf 811075) (lf 1925347) (lf 1335363)) (node (lf 99517413531813) (lf 5436448837) (lf 1859795) (lf 123159664394326)) (node (lf 12684992653) (lf 14430134419) (lf 3277077) (lf 12684992653)))) (node (node (node (lf 1335429) (lf 62125695688745) (lf 1794259) (lf 3326251)) (node (lf 42333143965709) (lf 16845889723) (lf 61029808136231) (lf 125354526933016)) (node (lf 1677901832) (lf 47834058006599) (lf 9298226494919463764140) (lf 16912769148)) (node (lf 8486285992611741450374) (lf 4058707078566841466894) (lf 1007707) (lf 15772467302))) (node (node (lf 13221568645) (lf 11289668610479358230546) (lf 1135030266031079580) (lf 3162443)) (node (lf 14161191059) (lf 68723570810909) (lf 132506789404901) (lf 125354795368476)) (node (lf 270231922305826828) (lf 127008023044231) (lf 62129856946257) (lf 15772057652)) (node (lf 8560118009301034107016) (lf 44535388905489) (lf 8255299647) (lf 8560118009301034107016))) (node (node (lf 11208302727) (lf 101716973625493) (lf 6375989279) (lf 3309933)) (node (lf 12147925139) (lf 12819316910) (lf 136905372803273) (lf 15435874334)) (node (lf 1859747) (lf 1044945627757707400) (lf 1007699) (lf 16107724912)) (node (lf 4094042157) (lf 132506252353737) (lf 3252619) (lf 4094042157))) (node (node (lf 40134926082057) (lf 12416622745) (lf 15504023779) (lf 125353990062096)) (node (lf 47830836371475) (lf 1859779) (lf 62129722662989) (lf 14362001443)) (node (lf 125906229502117) (lf 486432745389064204) (lf 16712130791) (lf 15772336214)) (node (lf 4228259887) (lf 1761367) (lf 3326231) (lf 4228259887)))) (node (node (node (lf 1597575) (lf 7583703085) (lf 1843419) (lf 3277107)) (node (lf 1187857) (lf 4094124085) (lf 60480052314150) (lf 131951596797976)) (node (lf 101715631349909) (lf 56629748359175) (lf 62129856897071) (lf 109962437656616)) (node (lf 26940786647049) (lf 14966972615) (lf 16846119099) (lf 16108052592))) (node (node (lf 13221798021) (lf 1532083) (lf 53332690034719) (lf 3342667)) (node (lf 1220629) (lf 103915996946589) (lf 136905372803303) (lf 136349911810076)) (node (lf 279240221072211982) (lf 1646665) (lf 62129789599792) (lf 14362001475)) (node (lf 10994736881380318609442) (lf 53331750363153) (lf 8188051518) (lf 10994736881380318609442))) (node (node (lf 13355901063) (lf 846776247694688404) (lf 123160269373646) (lf 3342703)) (node (lf 12147957909) (lf 507964) (lf 8855486620552901755048) (lf 16643981342)) (node (lf 29139809902597) (lf 876621) (lf 679987) (lf 117661166649416)) (node (lf 7315234853) (lf 8855446076609906966672) (lf 3326211) (lf 7315234853))) (node (node (lf 110511187370119) (lf 16711622809) (lf 59930162274341) (lf 138548129792016)) (node (lf 118207768879251) (lf 11953832472922519257092) (lf 62129722466349) (lf 15301640227)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 2023655) (lf 125359358771296)) (node (lf 7449600047) (lf 47834259308566) (lf 3178789) (lf 7449600047))))) (node (node (node (node (lf 286725) (lf 16040452263) (lf 1108007568553951382) (lf 3227943)) (node (lf 110512261111941) (lf 4228358203) (lf 128108474179749) (lf 92369177608216)) (node (lf 14429642887) (lf 13490495621) (lf 139104396091621) (lf 1925155)) (node (lf 10846892702916925472774) (lf 5436465223) (lf 140754200477880) (lf 138553498501216))) (node (node (lf 2483101701) (lf 91882494582086001678942224) (lf 2072801) (lf 3227973)) (node (lf 7674638247921714299016) (lf 4094074909) (lf 131407143297191) (lf 92369446043676)) (node (lf 828750302635262088) (lf 118211393167559) (lf 110620845065368920025317422) (lf 15771959336)) (node (lf 101716168335525) (lf 1712209) (lf 8389607484) (lf 101716168335525))) (node (node (lf 2617319431) (lf 33538661720085) (lf 6510338079) (lf 3342673)) (node (lf 29138736029701) (lf 4228341791) (lf 128108608430249) (lf 12080021534)) (node (lf 303139) (lf 40136872591368) (lf 132507057660081) (lf 15302418532)) (node (lf 1532079) (lf 123709085573321) (lf 141303956250849) (lf 1532079))) (node (node (lf 40133852209159) (lf 855785096216887446) (lf 794704) (lf 9663963152)) (node (lf 6641530511650192507012) (lf 565315) (lf 1007723) (lf 12080930868)) (node (lf 88253503491431971867082756) (lf 1794255) (lf 2023603) (lf 15772221512)) (node (lf 12684992677) (lf 1794259) (lf 3326221) (lf 12684992677)))) (node (node (node (lf 9518817198302440767492) (lf 8781505959783715618958) (lf 6376087579) (lf 3244331)) (node (lf 6198790635083801870468) (lf 12685107355) (lf 1062975421309026468) (lf 109961363914776)) (node (lf 13745371906056) (lf 15369543813) (lf 139104127590573) (lf 16107462768)) (node (lf 15503532199) (lf 5302181903) (lf 1024123) (lf 131956697071716))) (node (node (lf 4630814725) (lf 1466419) (lf 1679517) (lf 3227975)) (node (lf 5570224147) (lf 8389107741) (lf 9076843046387410583718) (lf 109961632350236)) (node (lf 119859250954395) (lf 118210990497927) (lf 1080995317913600174) (lf 109963242962996)) (node (lf 8560081976655523119240) (lf 62127843434513) (lf 17249050861) (lf 8560081976655523119240))) (node (node (lf 4764917767) (lf 32988905898004) (lf 6376054863) (lf 3309923)) (node (lf 99516071190675) (lf 516127) (lf 136904835899593) (lf 14362001438)) (node (lf 1351843) (lf 1044949476249747652) (lf 9445818464106941382832) (lf 1597547)) (node (lf 1053944579064430754) (lf 123709085556937) (lf 3187075) (lf 1053944579064430754))) (node (node (lf 22541666230281) (lf 1107989974287171734) (lf 1859683) (lf 109960827043856)) (node (lf 17044108140551) (lf 1614019) (lf 2056427) (lf 1597603)) (node (lf 99517145063557) (lf 7315529805) (lf 1859763) (lf 125358687682646)) (node (lf 15906349229) (lf 14698569875) (lf 3227927) (lf 15906349229)))) (node (node (node (lf 1597573) (lf 7583703087) (lf 2056411) (lf 3178801)) (node (lf 9887797121270329483268) (lf 12550824091) (lf 60480052543558) (lf 126454038577176)) (node (lf 1677885448) (lf 56630151028807) (lf 1957999) (lf 98967321215016)) (node (lf 1384489) (lf 14027448519) (lf 1007675) (lf 131956831289446))) (node (node (lf 11074117765) (lf 1482931) (lf 1826911) (lf 3195211)) (node (lf 12013723795) (lf 95509714816837451367415836) (lf 136904835916005) (lf 126454307012636)) (node (lf 15944663597068) (lf 7896134315035445444742) (lf 62129856946225) (lf 138550545711156)) (node (lf 385069) (lf 62128917192781) (lf 7449862207) (lf 385069))) (node (node (lf 13355786375) (lf 846777897163571364) (lf 105784551419033653416149022) (lf 3342701)) (node (lf 10537345173) (lf 4228358193) (lf 136905372803241) (lf 876574)) (node (lf 1351717) (lf 1044949476249747592) (lf 1007667) (lf 16644595832)) (node (lf 3288702989) (lf 132505178546321) (lf 3260675) (lf 3288702989))) (node (node (lf 79791760605864921497911300) (lf 16711622837) (lf 8634112179769926238370) (lf 126453501706256)) (node (lf 47830836371463) (lf 1613893) (lf 62129722662957) (lf 14362632278)) (node (lf 125905692565637) (lf 1712333) (lf 16712130775) (lf 131955757547606)) (node (lf 7449485359) (lf 52232641470535) (lf 3244315) (lf 7449485359)))) (node (node (node (lf 1335443) (lf 3288670225) (lf 2072795) (lf 3277117)) (node (lf 216182128902242312) (lf 4094124061) (lf 128108608643271) (lf 138548666662936)) (node (lf 720660063086346376) (lf 56630687948871) (lf 7584211023) (lf 117659019165736)) (node (lf 26391030841380) (lf 16040714439) (lf 1135045110511911098) (lf 16912449643))) (node (node (lf 7231862348606289805445) (lf 1466515) (lf 53332690001999) (lf 3178833)) (node (lf 15944596496403) (lf 139100905971885) (lf 132506789404873) (lf 138548935098396)) (node (lf 88521223381137) (lf 40136939708425) (lf 62129655382064) (lf 14362894422)) (node (lf 1433773) (lf 62127843385361) (lf 7382745150) (lf 1433773))) (node (node (lf 13356032135) (lf 12416606375) (lf 1843297) (lf 3252619)) (node (lf 99516339626117) (lf 4161241136) (lf 1925227) (lf 16912449566)) (node (lf 55528894308389) (lf 12175328519692063703106) (lf 67076786634802) (lf 123158724870216)) (node (lf 7315365933) (lf 1728595) (lf 3350935) (lf 7315365933))) (node (node (lf 110512261111943) (lf 101716973658265) (lf 59380406698052) (lf 85772107743256)) (node (lf 10268893319) (lf 11953940561512599404548) (lf 68726792429645) (lf 15302156388)) (node (lf 8412526040113556504708) (lf 1941709) (lf 2023639) (lf 126458870415456)) (node (lf 11879702695) (lf 51682885550102) (lf 3227941) (lf 11879702695))))) (node (node (node (node (lf 286727) (lf 12819226767) (lf 1108003719927611542) (lf 3309863)) (node (lf 92919001391241) (lf 4094124083) (lf 1062977070778040516) (lf 98966247473176)) (node (lf 963853893275631750) (lf 125907571875973) (lf 132507057823949) (lf 1335403)) (node (lf 10847144907794593103878) (lf 6376005711) (lf 136905708339384) (lf 126459138850916))) (node (node (lf 4630585349) (lf 132503030849705) (lf 1843357) (lf 3293509)) (node (lf 7674638256168252833928) (lf 8389107765) (lf 9076870068535266394310) (lf 98966515908636)) (node (lf 10404224882845128286226) (lf 127007486189767) (lf 132507192058063) (lf 131952670539816)) (node (lf 128104447402149) (lf 53331750412361) (lf 8389492796) (lf 128104447402149))) (node (node (lf 4764803079) (lf 32988906012708) (lf 6376087639) (lf 3211615)) (node (lf 29139004465157) (lf 516155) (lf 136905372803301) (lf 548894)) (node (lf 319523) (lf 43985364631560) (lf 9445818464107210014928) (lf 15435874371)) (node (lf 1925295) (lf 132505178595529) (lf 141304157634784) (lf 1925295))) (node (node (lf 13745036271621) (lf 1107989974287270054) (lf 141302345490593) (lf 10939924496)) (node (lf 1237015) (lf 581699) (lf 1941739) (lf 548899)) (node (lf 88255274378863047984037892) (lf 1794243) (lf 2056403) (lf 131954818023496)) (node (lf 11611185293) (lf 1728659) (lf 3178773) (lf 11611185293)))) (node (node (node (lf 1106053) (lf 1450033) (lf 549490837693284378) (lf 3260715)) (node (lf 7379382255801213173892) (lf 16845873339) (lf 1062977070777794724) (lf 117657945423896)) (node (lf 1677901844) (lf 8412634141899923931268) (lf 130307497500845) (lf 16644333688)) (node (lf 15503581351) (lf 7449862223) (lf 8389615707) (lf 138553766936676))) (node (node (lf 10000343173) (lf 3959857203) (lf 2072733) (lf 3293511)) (node (lf 10134659219) (lf 33538661785629) (lf 9076870068535266164902) (lf 117658213859356)) (node (lf 1286173) (lf 127007083520135) (lf 1076488969238724782) (lf 117659824472116)) (node (lf 8560118005452542083208) (lf 53331750395977) (lf 17249050813) (lf 8560118005452542083208))) (node (node (lf 4765048839) (lf 103916265447589) (lf 52232641437727) (lf 3178861)) (node (lf 10268876947) (lf 4228341791) (lf 136904835899561) (lf 15033171998)) (node (lf 1368227) (lf 936859236700815496) (lf 9445818463007429755056) (lf 1925315)) (node (lf 1417261) (lf 132505178579145) (lf 3195139) (lf 1417261))) (node (node (lf 40133852274697) (lf 1107989973884518550) (lf 6913040483) (lf 117657408552976)) (node (lf 47830836387863) (lf 1630403) (lf 1941613) (lf 13422362659)) (node (lf 125906229469349) (lf 5436448781) (lf 1728691) (lf 126458199326806)) (node (lf 15906218125) (lf 1728661) (lf 3277079) (lf 15906218125)))) (node (node (node (lf 1204359) (lf 3288703017) (lf 16846151899) (lf 3211569)) (node (lf 9887797121271134789636) (lf 16845856923) (lf 60480052543526) (lf 10201423896)) (node (lf 88520954929289) (lf 56630687899719) (lf 7584211047) (lf 11274838056)) (node (lf 26940786663461) (lf 14966989007) (lf 16980599003) (lf 138553901154406))) (node (node (lf 11074183301) (lf 12550840499) (lf 53332690034775) (lf 3244363)) (node (lf 14161207443) (lf 103916399665309) (lf 128108608659657) (lf 15771861020)) (node (lf 12684894365) (lf 8486430125394151096454) (lf 62129789829200) (lf 13422362691)) (node (lf 368675) (lf 62127843418129) (lf 8188182622) (lf 368675))) (node (node (lf 13355835527) (lf 846777897163571348) (lf 123710025195735) (lf 3285391)) (node (lf 99516071190661) (lf 4161241136) (lf 132506789159081) (lf 1925150)) (node (lf 29140078370853) (lf 1044949476249731208) (lf 811091) (lf 16912449603)) (node (lf 7315267629) (lf 132506252353681) (lf 3293443) (lf 7315267629))) (node (node (lf 84122371432583) (lf 12416524441) (lf 1876069) (lf 15771762704)) (node (lf 10256777031044682629126) (lf 55530505183301) (lf 68727060930637) (lf 15033172003)) (node (lf 125906229436549) (lf 15906513101) (lf 2040055) (lf 136353804124246)) (node (lf 4228243495) (lf 51682885648454) (lf 3277083) (lf 4228243495)))) (node (node (node (lf 1597587) (lf 7583703081) (lf 1794205) (lf 3350935)) (node (lf 360314359609671688) (lf 8389107771) (lf 131407277777095) (lf 10469228572)) (node (lf 828750302635278484) (lf 56630687883271) (lf 7584210991) (lf 123156577386536)) (node (lf 22542538801160) (lf 13893165199) (lf 2072701) (lf 16913358972))) (node (node (lf 1105927) (lf 12550824083) (lf 6510338135) (lf 3211601)) (node (lf 29138736029715) (lf 139100905971869) (lf 132506789404841) (lf 286750)) (node (lf 123705863905425) (lf 44535120453641) (lf 141303419363565) (lf 15033172035)) (node (lf 1417379) (lf 62128917192721) (lf 141304224751857) (lf 1417379))) (node (node (lf 1122313) (lf 12819308695) (lf 6510329936) (lf 3187075)) (node (lf 10537312389) (lf 507952) (lf 893035) (lf 11274616867)) (node (lf 55528088969221) (lf 1695949) (lf 2056439) (lf 125357748158536)) (node (lf 11879686309) (lf 6107619411) (lf 3178761) (lf 11879686309))) (node (node (lf 84122371432581) (lf 136901614280857) (lf 59380406698020) (lf 10200793112)) (node (lf 118207768879239) (lf 13758963909) (lf 68726792429613) (lf 15435874339)) (node (lf 1368103) (lf 1679501) (lf 2039929) (lf 15033262176)) (node (lf 12819243183) (lf 122609976631495) (lf 3309861) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1aea3d2c31707ed 0x159413646bb885e 0x8d4134426584ca 0x1e9e2c685ba84db) (w 0xff23d4c5530b75 0xc5c1fe47ab8882 0x15942b684a88f5b 0x1ebe28b85b88acb)) (q (w 0xcda3d8c06f0225 0x1ece20184050af2 0x10223dac58d0b49 0xfc2201c4030ac6) (w 0x1ede0718409860a 0x12523d5c0ef0f55 0x198431a47b988de 0x1ef626884868f77))) (q (q (w 0x16da3dfc32b080d 0x1f0e1fb87c18aa6 0x5ac0b7878b0399 0x5ac0e647c5829a) (w 0x1f2606d86a68f8f 0x13643e5c5770b0d 0x17662ec85f08f9b 0x18e22f8c0db0e69)) (q (w 0x6ec1ae86110c96 0x1f462ba85848f9f 0x16123e9c18b04d5 0x8e412b47d58aee) (w 0x34c01047d781a6 0xe341c887c28fb3 0xe4626c8586871b 0x184e0dd85dd0c25)))) (q (q (q (w 0x12023e1c18b04c9 0xb0c16f47db8ab2 0x17b632e85ec8fbb 0xda23e4c0d50f91) (w 0x1c523efc41f085a 0x17ca3f0c27304ee 0x1d5401045f38bba 0xcb4203470f8e1e)) (q (w 0x1f8e21f84628eab 0x16ea3f2c2bf04ad 0x15bc13547e78b26 0x18440dd47e98ac6) (w 0x1fae28b85bc8c23 0xfe23f6c5550495 0x1b2401047ef8f52 0x15f413546c98d82))) (q (q (w 0x1fce0a781510fe3 0x1d6a3f2c2350fc9 0x9223fac331064e 0xacc2d247f7854a) (w 0x1fee0ae824c8ff3 0x1c723ecc0e30fb1 0xda23fec18d0ff6 0xdc1f883e506fa)) (q (w 0x122c0d281e902f2 0x1ff43b68303090e 0x53c39780c3054a 0x6962b985870ee6) (w 0x6923fec4150ae1 0x6962b9858704ea 0x6960d287df0d5d 0xb823ffc21f05bd))))) (q (q (q (q (w 0x17c1ab4801841e 0xf8c2024803874a 0x9ec13a8686900b 0x20262c585a4900f) (w 0x1a74153825d0ae2 0x202e40383e304f6 0x91a406c5a90ae1 0x88c170480f82ba)) (q (w 0x204e181848a9023 0x20560aa815d0d26 0x91a40bc59b0ae1 0x10ac34e88150566) (w 0x20662aa85a4902b 0xa94215869d102a 0x161c34382790d0a 0x206e13a8586902b))) (q (q (w 0x162c2cb87f90d39 0x207e12e8570903b 0x20541b483e5103a 0x1f7c33e881b0d0e) (w 0x15cc17783270b0e 0x205634c84a30942 0xf7440ec43f07ed 0x161c188881f1043)) (q (w 0x20961dc84629047 0x1a342df869b087e 0x169434e48278b02 0xa94411858b104e) (w 0xda420a881e9047 0x208c347833107c6 0x205434c84a305de 0x1a1c25085730b0e)))) (q (q (q (w 0x161c215880a903f 0xbbc40f835f066a 0x15cc40a84a300ba 0xa9c2d2480b8942) (w 0x1a1c2c5842f0d3a 0x1a3a405c80b0cfa 0x15c41ee83e3103a 0x1f7a40ac31104ba)) (q (w 0x128c40a47df85de 0x202c25085730b0e 0x205615682e09017 0x15cc2c382751015) (w 0xb3416f480b8942 0x208e0388662903f 0x34306865d0ba1 0x122c0f48510904f))) (q (q (w 0xaf40e64829890e 0x13bc2d1482b8572 0x1f1e3e38258905b 0x11fa417c30d1051) (w 0x8d412c48318aa2 0x20d610f853c9067 0x15c241bc50b090d 0x120211fc23f0b32)) (q (w 0x1114231483982ba 0x176e2ee85da9077 0x7322eec2390171 0x3743f2483d8476) (w 0x1f962cb857081bb 0x151a41fc3b908c9 0x16022a6c54d03c6 0x210e25088418ae6)))))) (q (q (q (q (q (w 0x151e2a3854d0a25 0x6822a6c2a705c1 0x211e0398845843e 0x212603983b9068d) (w 0x2122425c073068d 0x13e42d1484d8622 0x21460778112909f 0x1c54362885380e6)) (q (w 0x153610f854c8e2b 0x3242ac0e70225 0x44a2e8c5d30ba2 0xfa440b45d380da) (w 0x215e0398344902f 0x43a42cc6130cb5 0xdc42d0485b81ce 0x63c41e826890bb))) (q (q (w 0x8d412a483d829e 0x8ec149857090bf 0x63c0a781cd107a 0x209e41381ba907b) (w 0x6ea430c2751065 0x154423e460d8c1a 0x18de31b835c90c7 0xade15d82b70399)) (q (w 0x1f1a432c4f10b4d 0x15a62768569051e 0x95a3e3c05f0229 0x79412b4867806e) (w 0x21ae13a885e90d3 0x21b6039806f0cd1 0x16ea437c27504d9 0x172c00648718aaa)))) (q (q (q (w 0x2dc2b845cb8b9a 0x21ce07383fc8b9b 0x39c43ac0bb021d 0x1494163885890ef) (w 0x21662db85bb03f6 0x45243cc8510db1 0x209438d487b818a 0xb5e16682d690fb)) (q (w 0x21fe222843f0d99 0x211c3fa81a50eb5 0xbbc3b987750e3a 0x69625184a102fe) (w 0xcac19883e30f65 0xbbc2c38261034a 0x634250805d0ae6 0x1c74423875a8f67))) (q (q (w 0x10fc3d947f58eea 0x21e2440c5bf086a 0x1c9c3b3887980e6 0x211c3d586ca9107) (w 0x1eae441887d0622 0x1ecc3fa83ff1019 0x16fc251817f0f56 0x63440588431102)) (q (w 0x12842b9858704ba 0x20741ee880c87ff 0x9741ff832b034a 0x15cc188818d0b0e) (w 0x210c2df84a30942 0x15cc40d41a59016 0x11823d5c4a107ff 0xc3424547b3887e))))) (q (q (q (q (w 0x203603981128feb 0x922423c15d033d 0x8b4124487d9032 0x30c15382489103) (w 0x20343b348839032 0x1fe62c687f8910b 0x1b72443c0c30229 0x1da4444c07310a2)) (q (w 0x634394880b064e 0x1e3a445c1a50ef2 0xf541ab83030ff6 0x45402f806d0cf6) (w 0x223606182a50f42 0x2234447c21f05c1 0x1f7c19a86bd054a 0x128402e82ef1116))) (q (q (w 0x634394879f1016 0x221c35e488b834a 0xcc43b487df00e6 0x1e7c394888b0656) (w 0x222e405818d034a 0x1182446c0730229 0x9842028891886a 0x12842b983e30b0e)) (q (w 0x222c15388089127 0x225616182da9013 0xb84107882d0a91 0x6942e4858d054e) (w 0x1284252839508ba 0x1cc423482d9116 0xf9c11e8570912f 0x1cbc38a872c9133)))) (q (q (q (w 0xcc43d5880b105a 0x11043624715864e 0x210c0c687148e5b 0x202e15687b48e2b) (w 0xcd2353c6a70e6a 0x17438a82ef1126 0x1cbc3968460905b 0x1cb6416832b0f56)) (q (w 0x20842b848438ff2 0x210c40486af1043 0xcac25183110fbe 0x20b42c3871504ba) (w 0x1c5639684a10ae6 0x1c5427688210ee5 0x97419584a30622 0x12842b9882d0b0e))) (q (q (w 0x128c44587348947 0x161a0d2c1a50f56 0x12842b984a384f6 0x13c42d041a5834a) (w 0xa5c14a85708e2b 0xa5e16685ba852b 0xac42d1472d8b1a 0x1eec32347ab89f2)) (q (w 0x874170464786ba 0x7960f282c08f77 0xfc23efc0730341 0x114414b480987c6) (w 0x20b62ac847e9043 0x11441fe48438496 0x155c24a488b862e 0x145c2db489387f6))))))) (q (q (q (q (q (q (w 0x6f40e082d29137 0x12d423984ac913b 0xa2c160489f8ae6 0x8d4433886a9143) (w 0xfa422b840090cf 0x40c1f5840690d7 0xf8c20348a38afa 0x1cc036866c914b)) (q (w 0x22a617a848c914f 0x188a455c46f092d 0x22b631f86238cc2 0x70411b817b04a9) (w 0x16c02e826a915f 0x22ce1ce852c9163 0x22d629085230f9d 0x1f6245bc5570931))) (q (q (w 0x11cc25447d985de 0x22ee26085869173 0x9a445882010325 0x22f6080840704d6) (w 0x125a45fc5171155 0xc412c48c18a2e 0x962461c0d7024a 0x16342db48c581b6)) (q (w 0x1fce08087f2918f 0x116423548bd917a 0x13c42d143cb8796 0x1de422886dc88d7) (w 0x101c250826a9193 0x48c017811e9197 0x15cc25a8586919b 0x95c14581e4919f)))) (q (q (q (w 0x36c12b41e584b2 0x234e1ee83fa91a3 0xfc246ac4510f4d 0x145c46348d781b6) (w 0x236e1f188d691b3 0x16822edc5db0019 0x15e425648dd8b1a 0x123246fc4730966)) (q (w 0x64413541e383c6 0x238e18b83fa91c3 0xb4a472c3170935 0x71416048e78516) (w 0x23ae0bb825891d3 0x9aa476c20504cd 0x23be11a826d0402 0x239a478c5170a75))) (q (q (w 0x962473c26d11de 0x87c16e486990d2 0x5fc161826485bb 0x23d628b853891e7) (w 0x492233c4670245 0x11bc24c48f788d2 0x208247dc31711f3 0x239c12b48fd8b1a)) (q (w 0xc0c0bd48ff846a 0x15c2480c25907e2 0x16413340b38166 0x141c18084869207) (w 0x241e23984a6920b 0x1ab2484c58d0b71 0x5ea485c769055a 0x79e0a6803503ce))))) (q (q (q (q (w 0x14ba2cec4ed0b39 0xbbc19c452f89d2 0xcde17783368673 0xcd223ac2f308e9) (w 0xbb4187433585de 0x64e0a78192861f 0x1442296c4e90a59 0x139c289451189ce)) (q (w 0x5ee0a6817a8a27 0x5f20bcc14d02f1 0x15dc437417d829a 0x24362ba858090df) (w 0x22ca487c5750b0d 0x137c28148b389d2 0x140626f85008a07 0x61a0c2c1470309))) (q (q (w 0x5241194187828e 0xbf617282fc8467 0xc8a190c2e70641 0x5140b2432385ce) (w 0xbee17282fa82cb 0x11c2292c4e10a49 0x5140b3447189c6 0x5a60a2816882cf)) (q (w 0x22ea433c27510cd 0x9e43e648bb8ae6 0x222e077888a8f9b 0xe32457c1c9115d) (w 0x138445a438d889a 0x20f62bd883c916b 0x322ebc5d70019 0x175400645cf8b9e)))) (q (q (q (w 0x175630481ba801b 0x6ea304c60b0375 0x186411941bb8c1e 0x8ce30d82328c17) (w 0xd72307c63306b9 0x18e41ae46198c6a 0xd7631d835c8c37 0x18aa238c64d08e1)) (q (w 0x197c2ea462b8cbe 0x183e32f860e8bab 0x173a319c6610ca1 0x198430445cf8cc2) (w 0x186633086188c13 0x17f22f4c65d0bd1 0x197430245fd8cba 0x189632e86248c0b))) (q (q (w 0x182a316c65d0c59 0x195c320460b8cba 0x3632b800c8c6b 0x17820ddc6570375) (w 0x192c2f145e18c96 0x17e632585f88bc7 0x18ba313c64b0c4d 0x192c321462f8c96)) (q (w 0x175e32585d68c73 0x180230dc64b0c35 0x187c2f246018c3e 0x187e3a780208bcb) (w 0x821b1c3630041 0xbb401042f185e2 0x18ee374802085db 0x82320c74d0041)))))) (q (q (q (q (q (w 0xbbc01042e385c6 0xbce179802085df 0x821b0c3610041 0x1c64010436786ce) (w 0x192e3a280208c87 0x82326c7390041 0x1d4c01046518eb2 0x197639e80208caf)) (q (w 0x8232fc7490041 0x1d0401046618d16 0x1ba639580208d17 0x82335c66b0041) (w 0x7c1b440218d56 0x1aae3768368803f 0xda200ac01506d1 0x1c24355401b8036))) (q (q (w 0x187e384861e86d3 0x18ea23ac15308e9 0x1c1c320463b8286 0xb8e37582e28c83) (w 0x11c2179c15305e5 0x1b8432144718296 0x192e37e864a8c87 0x1942326c6f10c99)) (q (w 0x1c3432b46518e26 0x197637a865c8caf 0x198232fc7010cbd 0x1be434546618d06) (w 0x1aae37286e88d17 0x82333c6670cd5 0x15f445e40218d46 0x1ba60ae88428cd7)))) (q (q (q (w 0x1bb60ae87db048d 0x1c2615282a70d79 0x1c66118822f104d 0x1cae126824902b6) (w 0xf4c264830306ad 0x21a4018817a8e73 0x15ec256473d84b2 0x9623a2c18d0e83)) (q (w 0xb6a3a4c16f0472 0xa94170474d859a 0x1d4e152874c8e9f 0x137c0eb83710f9d) (w 0x17423acc47f0902 0xfe41fe83e10632 0x24c1d983728633 0x186a049c4fd05ee))) (q (q (w 0xb7a1d9c44f0892 0x5b412c44498446 0x12a2421c235089f 0x155440748bd831a) (w 0xa64170491188d6 0x245601b82549227 0xbea457c8af046e 0x11f4307815f0c42)) (q (w 0x15442d0491788fe 0xee41a4491988fe 0x24761da84649237 0x209e0c08183104d) (w 0x8de11b88af04ad 0x22be1d583b506b9 0x157248fc4f306b9 0x164c2db49218b66))))) (q (q (q (q (w 0x13cc29b4923915e 0x249e2b38406924b 0x118a494c0c10229 0x138429c492b8b6a) (w 0x5140ce492d89be 0x342f7492f828e 0x24c602585ef81ee 0x24ce30d86530a05)) (q (w 0x187249ac43908c1 0x17aa49bc2b50376 0x30449845eb801a 0x45408981a1017a) (w 0x11fc0af82fa9263 0x207c34f493988fa 0x184a49ec42f1277 0x25409982850596))) (q (q (w 0xaa417041338bca 0x2f408780ab0266 0x24c403480630bb6 0xed41df82cd125e) (w 0xb7c4968935115e 0x16ea099c93d08ca 0x162e202858b086a 0x1d5249ec1dd126d)) (q (w 0x38c08782e301ce 0x8d412d80bb01a6 0x1cdc24081550afa 0xb9417587431092) (w 0x4ce1f1813305ce 0x4cc3aac81f0d99 0x2126194834e8267 0x125249fc0bd0bad)))) (q (q (q (w 0x250e23789418a2e 0x25160d1847b0a79 0x251e03983b90692 0x16ea099c9130265) (w 0x3b40894913859e 0x1bea4a5c0631293 0x25360a2814b08fe 0x11f2099c21f0265)) (q (w 0xbac3a1875709e2 0xe3c231494f85ca 0x24b4457835d0a76 0x15442c7891692a3) (w 0xcac3dc8796922f 0x13942d049538622 0x12640cc847e92ab 0x1e5c299811308de))) (q (q (w 0xc44195895301ce 0x22442be8401080a 0x1e3c4a3876908ca 0x245c2d0419987c6) (w 0x251c29e83ab076a 0x1b421d5c92d09e2 0xa7c30989510876 0x1184496892f05c2)) (q (w 0x1b4221dc465076a 0x10ee21d82df0592 0x169a299c5910b49 0xeac21d84f90556) (w 0x4cc4a7821f0332 0x1de410f83aa8333 0x4cc4a781990eda 0x146c0c084968267)))))))) (q (q (q (q (q (q (q (w 0x7cc0fa85b88333 0x10ee05d81148757 0x67a28dc23504b5 0x164603181130096) (w 0x245e307864f0a01 0x251e26f81d706da 0x120a48bc4df122d 0x183c31e494f8056)) (q (w 0x186417589388c7b 0x18661e0863f0c46 0x25462bc832b0801 0x18a24a9c1d70a01) (w 0xb9401582fb0bb6 0x1864271893892af 0x18fc311863312a6 0x15f440246198782))) (q (q (w 0x18ce08980e70c47 0xdac1b684830336 0x18ca49cc33b0c32 0x10d421c893900da) (w 0x11842328133070e 0xb9c17288568c67 0x138c2f9835c9273 0x16462c8847f01ee)) (q (w 0x13743c8818f1055 0x9bc455814f0f9e 0xb6c16185b5058e 0xa642be82350422) (w 0x5540e881970a36 0x2a4073894d0b22 0x45408989470176 0x1b2c03983af1272)))) (q (q (q (w 0x10e422283870266 0x17ce271847e8b23 0xa26144860b0c19 0x119423086330b21) (w 0x18ce22286dc8b23 0x254e08281030ca1 0x164623085910c65 0x1f3a4aac4df12a9)) (q (w 0x14542a587510e16 0xb5414f85c70b72 0x16341d5859f041e 0x5140cf495983a6) (w 0x13f44ac495b828e 0x1ed421c85a109de 0x2554099845d0b1a 0x25662328387074a))) (q (q (w 0x14ca4aec1d30b4d 0x218c2d04533853e 0xf024afc4fd06d6 0x11e42ae48ad915a) (w 0x17ae2f580ca88f3 0x146a2c8c9590b21 0x1644230496182aa 0x258e02684988b23)) (q (w 0x25960fa81f11155 0x12524b3c46f08fd 0x258a4b4c38b071e 0xdac17d49638096) (w 0x25b6237847c92d7 0x253a4b7c073033d 0x13842db494f82be 0x16542dd497189ca))))) (q (q (q (q (w 0xcac2534973858e 0x25de237896292eb 0x110c23183890b6d 0x17ce26f85f292f3) (w 0x25ee27f81d30b45 0x168a4bec2c705b5 0x2a42f5486390c6 0x260601d82ec92ff)) (q (w 0x260e14f82c505b5 0x25ee27f883112f5 0x192c03987b70ebd 0x39c08281030226) (w 0x26162be880507c6 0x26124c3c029033d 0x192a4c2c461086a 0x262600a801f0036))) (q (q (w 0x25722c8c5911309 0x1a40d1495d83ae 0xb2c16f498582be 0x454025897e9317) (w 0x263649781a10226 0x68a4c7c0e30ca1 0x2ec4b0499182aa 0x26024b0c1150346)) (q (w 0x10d42014981829a 0x24c24c9c46101ce 0x24bc49c84610272 0x24c603982df0226) (w 0x14cc15582cb0c11 0x255449782e105be 0x257c1e0863f0b22 0x4cc2328461070e)))) (q (q (q (w 0x17b407b463f80da 0xb7c29981f70c1a 0x6840258955125e 0x265608981150152) (w 0x5644ca813905bd 0x265623081130346 0x16444ca80730c7d 0x25ac1b588ac8c7f)) (q (w 0x120c0fb893c915b 0xa14497819d0be6 0xd6c1658936927b 0xad430e86350782) (w 0xe1c497893d02b2 0x18140c342b5850a 0x7dc306846f06b7 0x24bc0ce85f30902))) (q (q (w 0x1794322461d85be 0x2561b780950782 0x18d400683590781 0x2ac206812b0bee) (w 0x2ec0878095026a 0xaa430e81550a36 0x18c03688ad056a 0xb7c14c828512c2)) (q (w 0x2614497824105c2 0x362328461070e 0x55424181dd0c39 0x1b405d88ad0a36) (w 0xa6409c8961021e 0x261417082df058a 0x4cc006894b070e 0x18fc23084650b22)))))) (q (q (q (q (q (w 0x24e4498898c812b 0x2614120809500e6 0x16542dc40958b22 0x4d600f82ee8257) (w 0x164416f82cd0da1 0x196c2924095812a 0x84410b8610856b 0xaac16587ce86b3)) (q (w 0x14cc4af895905be 0x1dc439d86f30f6a 0x118421c8465070e 0x12a21b7c0950eda) (w 0x1492206c529031e 0x1964163812b12ee 0x1f3c05480c10ba2 0x44c08a86370c36))) (q (q (w 0x85c1088073075e 0x16c42d7854e8a53 0x1dbc05d84bd0a36 0x5540cd846f022a) (w 0x18641b5848308fa 0x8744a385290eb6 0x1cec3798775041e 0x11941d283870ee2)) (q (w 0x10bc35784610872 0x24c400645298ef2 0x111421786af0a52 0x4cc1b7877908c2) (w 0x1972006c0950eda 0x1dcc00f80150036 0x4ce1d38462812b 0xd221b7c07310a9)))) (q (q (q (w 0x164617a852980e6 0x8e406988691201 0x41420345e58f6e 0xb6a2fbc57d065a) (w 0x25cc3e74619853a 0x18d617c83448c3b 0x254231fc46f0901 0xc44201464587c6)) (q (w 0x22b619583548cb3 0x219a480c4bb121d 0x1054177859d051e 0x10042b881050206) (w 0x1f441f185bf080a 0x24c613a82350aea 0xa3c11b493d88ea 0x11d42b884170b3a))) (q (q (w 0xf8c48785bf0976 0xc3a4a3c5750fa2 0x34c4a5c3f106f2 0x12ec49e49518022) (w 0x8d413a890f128e 0x7241698266927b 0x24c24acc14f0386 0x15d44ac893d09d6)) (q (w 0x24c60ca8275046a 0x37415f817b10bd 0x217c433817a857f 0x12ec2c3493d84ea) (w 0x24c6498800c92c3 0x11824c6c1590905 0x13ac2b84995888a 0x15d41f1894709da))))) (q (q (q (q (w 0x24f24a3c275046a 0x239e43788e7113a 0xc3a4a3c195128d 0x265e1f88379002a) (w 0x24c600689471261 0x251e22184390c35 0x266622184390c6d 0x193420a80e3132d)) (q (w 0x127408283310ae2 0x2544202840109b6 0x1d942ba83e3121e 0x6540398275046a) (w 0xf8c42a8404893b 0x34498849d0aea 0x136e0718860893b 0x118a24ec8910939))) (q (q (w 0x53412a4931886a 0xc44205499b82a2 0x3840718020933b 0xc941968134933f) (w 0x268622d8400826b 0x1e6c00f801b0cad 0x269613a800c9347 0x1ffa4d3c2ad05b5)) (q (w 0xf8c3db49a9859a 0x26b615582e09357 0x11d24cfc0d3133d 0xd8c4d0447589d6) (w 0x25642f2836705de 0x26ac1f182350bee 0x15d44d2819508ba 0xfc224ec49d001a)))) (q (q (q (w 0xefc29e495981a6 0x245648a82569343 0x14e24d2c4150b39 0x65e23f88ab032e) (w 0x239a4d7c3eb05e1 0x1d6c039819510aa 0x3413a8577093a 0x1f2e13a87ca90ab)) (q (w 0x1d52473c5c90b09 0x134c3ba8755843e 0x161c24e800d10aa 0x127600682750aee) (w 0x65e2378517032d 0x44a1ccc3990a59 0x259416f485580ca 0xbdc27e847c9363))) (q (q (w 0x25a64b484629367 0x6b24dac04f0641 0xe1424a49b780be 0x25a64b489b98712) (w 0x16924ddc1db02c9 0xa9c2d149bd8aa6 0x27062208460937f 0x14da4e1c0e704c9)) (q (w 0x17042c249c58a2e 0x27262788538938f 0x272e04180d70249 0x23824e6c577138d) (w 0x15bc46b48e18af6 0x4824e7c8c30066 0x21924e8c26b00a6 0x40420249d3854e))))))) (q (q (q (q (q (q (w 0x4043f4840693ab 0x276603d82f093af 0xcda4edc3bf08c9 0x101c20289dd8736) (w 0xb3422287ea93bf 0x47c028812493c3 0x964434817a93c7 0x2796220845e82f7)) (q (w 0x9940bf88b70f49 0x22de3d682c301ce 0x1ed24f3c3170f4e 0x5cc24449e98532) (w 0x13c446e49eb8a12 0x129c0d284a893db 0x27c6239848893df 0x121a4f9c4c70b05))) (q (q (w 0x23b24fac4b508e6 0x64444f48ed8412 0x15dc481886e913f 0x16fc4f94903846a) (w 0x12d423989ee93e7 0xe341c949f78ae6 0xe4e28e8313071b 0xb824fcc1051149)) (q (w 0x15c24aec2ab12ba 0xa9c48849fb88e6 0x27fe061810e93fb 0x129a500c58d0ab9) (w 0xb9c40e4a03864e 0xb9c1fd4a0585d2 0x541714a0785d2 0x57431f4a09803e)))) (q (q (q (w 0xb9417383449417 0x283e2bc8406941b 0x20e617582e51071 0x482508c1e902f1) (w 0x15e43df4a138116 0x285618183f08f7f 0x101a50bc2810721 0x101250cc4050736)) (q (w 0xe6c22d4a1b8aea 0x13044204a1d880e 0xde61bc83f0943f 0xb7a510c2a7048d) (w 0x17142c24a23843a 0x15cc25d8580944b 0x210625a8840944f 0x1012514c3e30801))) (q (q (w 0x15d41f1840100b6 0x28b62e285809457 0xb9c1fb4a2f8aea 0xcbc1a94a3185d2) (w 0x28d61f187be9467 0x28263a5801b1411 0x122a51bc3e71429 0xba45004a3988e6)) (q (w 0xcac2574a0185d6 0xaac4274a3b8af2 0x28f610f8814909f 0xef611183bd0a75) (w 0x161a51fc1ed0a21 0xb9c24a4a418986 0x14ea521c51705d6 0xfac3df4a45843e))))) (q (q (q (q (w 0x2926045873c948f 0x200e08a880308c9 0xf1c26483030699 0xc9c1aa4a4b864a) (w 0x1ec1cb834e864f 0x10021aac0ff0806 0xb0c1374337866e 0x293e1f48404949b)) (q (w 0x29462be81011009 0x404528839b1149 0x1044202439b8afa 0x4041cd8a0907d2) (w 0x118439f439b8afa 0xf8c20284350846 0x121a504c1010afa 0x28241cd4a538ad6))) (q (q (w 0x122c50884868737 0xa9416d4a098ad6 0xfdc22886c69423 0xba41cd873b05ce) (w 0x29560678a368737 0x3f452bc07b0245 0x274607e89d094b3 0x9ba52dc2c305b1)) (q (w 0x16fc2c14a5d8afa 0x29860c6826a94bf 0xe601980390241 0x15f4029805513ad) (w 0x128e2bb84a293af 0x298e2bb84d50b0d 0x48a532c42f0d51 0x292409041238116)))) (q (q (q (w 0x299e13882569493 0x29a636380ef07f5 0x29ae138816f1065 0x24e61cd89390d11) (w 0xba617482e714d1 0xd3a534c2a705b5 0xccc4d740818102 0x26be2bc8403080a)) (q (w 0x5e2536c57b04cd 0x7e40c24a6f8076 0x1d12538c4950932 0x13dc2d0474588e6) (w 0xf9c06985dc94e7 0xf141e6801a94eb 0x29e621786b894ef 0x268e3cd80151345))) (q (q (w 0x29ee01b802f0351 0x123238cc7190491 0x12e43a2450f8a1e 0x1ec11c863a8e8b) (w 0x9fc09289cb0e7a 0x272e10f892e84ff 0x288253ec3170931 0x29fe37181450292)) (q (w 0x1fbe22882cd0fdd 0xfe42a988210d7d 0x95c057863a9043 0x99c0c4882b10ce) (w 0x1c140a1886f1206 0x2a0613a8577046a 0x210a410c43f1041 0x23ec37f4a7b94f6)))))) (q (q (q (q (q (w 0x130c37d88fb8dde 0x6c437984cf09b2 0x2a0e0a38051020a 0x51c26c84c311f5) (w 0x170441086f691f7 0x9d42bb88fb0b06 0x1d2437986fb1043 0x2a0c31d8103015e)) (q (w 0x23ee073827514f6 0x27cc53dc7ff0e15 0x1272541c2750aee 0x9fc3774a858f66) (w 0x29433281410776 0xe94430873d006a 0x3e431d846301ae 0x1114542868101fa))) (q (q (w 0x2a0c15f89c70dee 0x7fc35f88fb0dbe 0x6f44778201040e 0xb0c13a8577046a) (w 0xb4c4108236840f 0x41437980e70df6 0x8d412b80af0c76 0x81c415886704ea)) (q (w 0x2ca11bc1430e0a 0x73431d84750526 0x50c0b5818b031a 0x2ce2bb82350e0a) (w 0x1a0454289c70ded 0x1b7c06d82750aee 0x15dc11b826b0166 0x20ac12b886704aa)))) (q (q (q (w 0x8d40a18705040e 0x272c36f40b384ea 0x81c415825502de 0x1c2c11a81430e0a) (w 0x15dc13a80b313e6 0x2bc071863a8167 0x9d4059886f1206 0x87c16b86be840f)) (q (w 0x8d410382570532 0x27cc3858a810dbe 0x81e13a80b30aee 0x7f401a83a50149) (w 0x1cf423181410406 0x374461882b10c2 0x18ec222886701ae 0x2a1434080f90d7e))) (q (q (w 0x99c48185c10dee 0x21bc2bb823504ea 0x1c140a182070dbe 0x15dc2c280b31502) (w 0x223c385403584ea 0x2ce26c84d30dbe 0x99a06ec07312b5 0x9d42bb8235112a)) (q (w 0x11d42e641fd8532 0x6240c6863b0ad2 0x29ac0b681fd00b2 0x15dc0a180dd0dbe) (w 0x9d443b886104ae 0x2cc2c341fd846a 0x95c14c81fd0dde 0x9d42bb823510ee))))) (q (q (q (q (w 0xb0c14c82da8167 0x29ea0fec0b310de 0x1b7c06e86ef09a6 0x9541358587034e) (w 0x15dc161823503fa 0x2ce059886f04ea 0x1f520d3c4f11299 0x51c53e41fd84ea)) (q (w 0x69c37d42038296 0x52c0a388c0834f 0x8de46086fe840f 0x235a12ac4450d7d) (w 0x157424083dd05ea 0x1bec0a581450292 0x1a04103870b098e 0xd4388858d0166))) (q (q (w 0x9d42bb85870dfe 0x12d40d3870a8167 0x1c4405987cb0976 0x4042034035806a) (w 0x69e11b870a8167 0x52c0a384c9096e 0x36c4f48256840f 0xafe139823504ff)) (q (w 0x1b7c25c84cb034d 0x51c10386ef01ba 0xf7c19041a78296 0x125c24c85210c1e) (w 0x188425e862b0dfe 0x13f427882fb0e16 0x157437d894d0902 0x140a48147034e)))) (q (q (q (w 0x1b9c0a58145000e 0x1a0419d858d0e06 0x38c2274005857e 0x23bc2b48256800f) (w 0x9c411a810301a6 0x4143e942078afa 0x1c103863b05af 0x80c379857d0ae2)) (q (w 0x9c425f86ff08ea 0xf7427886df0e16 0x157437d80dd129a 0x1a0400286ef034e) (w 0x50c0a4858d057e 0x8da002c2350296 0x245a103c6ef098a 0x12641b88315126a))) (q (q (w 0x1bbc37f894d0902 0x132c26b84bf0df6 0x52c0a281470a62 0x8de00286e7036e) (w 0x81c38582551049 0x8dc385814b028e 0xb6c16686be840f 0x8d406d82570532)) (q (w 0x956340823784e6 0x1bfc31c89690781 0x1c2c28084bd0ca6 0x6dc0a5821f08c6) (w 0x1b406e86ef125e 0xdc40a28147033e 0x34240847f087e 0x1b7c12a81a70df6))))))))) (q (q (q (q (q (q (q (q (w 0xd40a58145040e 0x1094388400d800a 0x1600686f7000a 0x3607e80f90c75) (w 0x8d41018a490ddd 0x1bfc2be86f304e2 0xd606d8a6b0af6 0x3600680d7089d)) (q (w 0xd61388235006a 0x3613882350019 0x69e138803511fe 0x69c06680d70c75) (w 0xd4006826b0316 0x18ea006c271046a 0x62c0698035800e 0x69e138823504d6))) (q (q (w 0x6de0b6802f035d 0x41437987ef0d7d 0x1413181b70c76 0x6de05780e704e2) (w 0x6dc13380590069 0x9c411a81a7015e 0x69e07787ee80b3 0x15f437981b78d7e)) (q (w 0x166006868100b2 0x3600681b70d01 0x7fc31d816d0355 0x62447782670206) (w 0x15f413882d7000a 0x40c01a41b7846a 0x8d42be827105ae 0x1a01ac00d0de6)))) (q (q (q (w 0x732101c271046a 0xfac05c829110d2 0xd413682030c76 0x1bcc2be82d7036e) (w 0x8d43828143001a 0x22e2006c05904e2 0x1f041fc4035831e 0xc0c24086fa80b3)) (q (w 0x52c0a2835705ea 0x1410f870b07aa 0x374377805f125e 0x8dc340806d0cca) (w 0x1b7c0a28147033e 0x1b408a4005801a 0x1b62b78258801b 0x285205cc4350c89))) (q (q (w 0x11cc4ba40dd87c6 0x51e1b883428287 0x52e2c6843f0b6d 0xcd20dbc3e70bc9) (w 0x29fa103c4a9073a 0x15cc4b04237800a 0x15dc13c858684ab 0xa9421786a084c7)) (q (w 0x8dc38880050dc6 0x1b8c0a28149048e 0x154c40e4005800a 0xd20a2c979070a) (w 0x3ec52340358af6 0x5261cd868881f7 0x240a11bc2eb08e1 0xf8c50d429184ea))))) (q (q (q (q (w 0xe161388842857f 0x27ea1cdc57313dd 0x15f44fc43c18ae6 0xb5e2be82d6889f) (w 0x6da238c27714c5 0x137c49941b7803a 0x17362bd88ca8ad3 0xe4a2f2c1d112f5)) (q (w 0x15842574393889a 0xf9c4a844ab8956 0xe4e1d48392895f 0xea600280c1127d) (w 0x18ae45388230d19 0xbea31cc37105f5 0x92a31dc6370c4a 0x18c0cf465382c6))) (q (q (w 0x9e42c146658306 0x3ac1fd46818aee 0x1a8618b868987c2 0xc3a340c4d50d01) (w 0x1252187c03b090a 0x1afe2378485862e 0x61236fc78b1311 0x2a44ab46e3808a)) (q (w 0x1b9e00281150226 0x11f2377c0eb07f1 0x1bce2ab82f709e6 0x1eb237bc1d102d1) (w 0x13c44b346fb8882 0x1c0e22086d68dff 0x11ae278883108d5 0x1c160f881f90a75)))) (q (q (q (w 0x12ba385c23514cd 0x1f3a388c0d30e92 0x120423f837109ea 0xcac435473d800a) (w 0xc1404047498af2 0x164c22385b68103 0x111c22687ce8f5b 0x16fc2c047c1800a)) (q (w 0x1442c47cb8aea 0x208600288b48fab 0x209a395c0050e55 0x143ac4823800a) (w 0x172e00285ca8eb3 0x176a2e7c0050b9d 0x142e845db800a 0x175e00285d68ba3))) (q (q (w 0x184a308c0050c21 0x143064613800a 0x175600285d48c1b 0x6ea304c0050c11) (w 0x1418c41bb800a 0x17be00285ee8633 0x1f3a30ec0050c39 0x1414447cf800a)) (q (w 0xd6600283588513 0x17aa413c005126d 0x144bf45eb800a 0x1600287189063) (w 0x6c238cc4cf04c5 0x11f203cc0790316 0x16fc340484385ee 0x2166208845a8d03)))))) (q (q (q (q (q (w 0x18420a1c4b70285 0x130c13148678bae 0x63425c84a884c7 0x98425544c388e6) (w 0x1c72435ca350656 0x22ea437c76d02ba 0x19ea435c4c110d6 0x177a43bc7690776)) (q (w 0x6122efc0750b96 0x16f2453c60d0c0a 0x6c34548b5889a 0x22e63c0801f002a) (w 0xd3a460c5db06b9 0xbfc1bc802f06ea 0x232e138885e9187 0x23ee21e84370c6d))) (q (q (w 0x240e06b827311d5 0x1a497c57b14c1 0x16343d7400784e2 0x24ce0ae81a28f5f) (w 0x22f249ac18d0961 0x111436b48bd8af6 0x24fe28b89c8926f 0xcda454c1551151)) (q (w 0xcde2ba8a2b07c6 0x1f3a32cc6590935 0x15f42b844f989f2 0x13b627584ed07c6) (w 0xc44439494d846a 0x10bc35b487384de 0x121a4abc79f12a3 0x12324adc48914de)))) (q (q (q (w 0xb3436b4961861a 0x25ee3a686d692eb 0x1b5a4bfc8fd0dad 0x271e1078989903e) (w 0x8d44e4c2731189 0x1e2c3e284889397 0x13ac27381cb038e 0x13ac27488bc838f)) (q (w 0xa9c15289568397 0x1fa63f484048f8b 0x13ac274857b1269 0x5960148164917b) (w 0x255e0ec81dd08fd 0x1e924f7c279121d 0x8c441149f38f52 0x17444cc49f9845e))) (q (q (w 0x10d414b86d69437 0xa42f7429794a2 0x44c08a81830152 0x291e03981a10346) (w 0x292616180e704dd 0x1b5a530c0730345 0x1dcc34c8a63834e 0x270e16189c294cf)) (q (w 0xb82537c155048d 0x15dc2c04a7b848a 0x15dc13d858494fb 0x2a062c685a294ff) (w 0x2a0e1dc83171095 0x2a1e53885d70c0d 0x2a2639982a712f5 0x10ca545c2c30f5d))))) (q (q (q (q (w 0x1202546c3f101aa 0x18dc2e8815f05f2 0x13d427987ce951f 0x279e21f89e69523) (w 0x26ee24089bb08f9 0x91a460c0bf1181 0xac4184a93845e 0xf7c22383f6952b)) (q (w 0x8c42f74a97862e 0x56410b81a29533 0xf0e31e83c282b3 0x1dca31ec94d1511) (w 0x18f634c863d14c6 0x60e0c1831f11f1 0x127439987c512f5 0x13a42a484c914c6))) (q (q (w 0x1d9439289c709ce 0x18f43cf85c30f02 0x119218fc6990f36 0x1e0418f897b874a) (w 0x1e6c31e879f0b86 0xb6c14e8950863f 0xebc2324a63858e 0x251c1ac8a469513)) (q (w 0x11843a584dd088a 0x1c9454487b314c6 0x170c3c08699063e 0x291e3cd863d0f3e) (w 0x1ccc2e8804b108d 0x266448b849d129e 0x137421c8443087e 0x1e2c05480730e96)))) (q (q (q (w 0x18741ac898a8887 0xe9c3ea85930c36 0x564221897308c6 0x291c3c984b30f16) (w 0x454089874b09ba 0xc7c39280731512 0x1e7c2e187810d32 0x286a1d3c79b0c7a)) (q (w 0xd24231804d0056 0xe9c2a483a51096 0x44c08a80a91512 0x170c3c0831f00e6) (w 0x1d2c27384dd09d2 0x1e7c34c879b138e 0x209a18fc7250c7a 0x76416582450262))) (q (q (w 0x4540d180a1050a 0x87426e82e105be 0xf4c1eb86770c56 0x152c1d287250c7a) (w 0x271c27384e9063e 0x1e02050c6990f36 0xe94050813188ca 0x139c274831f0a96)) (q (w 0x1522050c79b138e 0x13a43b284d712f6 0x120218fc9c709ce 0x2a42e882f90052) (w 0x1d2c089811512ee 0x15f44ce43a788de 0xf5e30280e714e2 0xf5c08780bd12a1))))))) (q (q (q (q (q (q (w 0x1ac03285d107c6 0x1d2c26e8999074e 0x10fc3b9843508de 0x8b42768772874f) (w 0x2a241d3846087af 0xf5c12343a78f3e 0x55423187c5087e 0x71c24483a50e66)) (q (w 0x13a43c584cb0a92 0x71e4e384eb09ce 0x1ac03285cf0c2d 0x12fc0e543d7844a) (w 0xc7c0e383a70f26 0x1e7c2e18781032a 0x109409841c78f36 0x2840e3854b074a))) (q (q (w 0x13a43cd863d0f3e 0x28634c89c709ce 0x2622095c2c70255 0x4c60508725043e) (w 0x71e07580f10bb5 0xfdc3c983111179 0x164c1ef889b063f 0x18321d3c1310142)) (q (w 0x229c24b44438a3e 0x226c02c855101e2 0x1bcc3e740598a2e 0x1e2c3b283f70726) (w 0x22f426184c50622 0x1643c981cb0af6 0x137427482c7074e 0x4c40ca80a10e96)))) (q (q (q (w 0x16418f43938d32 0x28426e89730f52 0xe4c34c8131032a 0x166050821b042a) (w 0x13143c588430ec9 0x1e4c3e781cb0986 0x164c28b851d0a6a 0x16ec2de89730aa2)) (q (w 0x4c43a584dd09d2 0x15e405082150436 0x2842de85170f26 0x262402c877312ea) (w 0x72e10d82d880b3 0xc7e3c084250f3d 0xe4e18f870300b1 0xe4e1c9894d0ee5))) (q (q (w 0xe9e02c87030ee5 0x1f1412480c312a1 0xe9c276822d0d32 0x1e7c18f83930e66) (w 0x1e2c0aa846a8727 0x1c2c53582590532 0xe4c0988271046a 0x225413243a78142)) (q (w 0x187c07382ad0316 0x384069810f0d6e 0x8d41d380070176 0xe4c098869904e2) (w 0xb3c53987ce800f 0x2843a584dd05a2 0x112c22983930b1a 0x1c543c5405980b2))))) (q (q (q (q (w 0x1643d787930986 0x4c4274857d0dae 0x1eac1c9858d0142 0x299c05083930b1a) (w 0x1842003c0070e66 0x49202cc2cb058e 0x25fc18f40338066 0x28414b87728143)) (q (w 0x1e18f858d000e 0x226c050c551092d 0x179c06441318a2e 0x7ec24b40c98b96) (w 0x1184003429783ee 0xc7c49b8006863f 0xc7e077810e800f 0x168a119c2330ab9))) (q (q (w 0x7c40c3439389fe 0x61a1d3c19f0346 0x14dc3cc43f7836a 0x67c37b81a088d7) (w 0x1376152824c8987 0x58412644e782ba 0xaac1c944e98546 0x12f41e9834c8727)) (q (w 0x13b603d865089d7 0x183229ac21f1259 0x23cc3f5454986b6 0x64425641318262) (w 0x168e01189868a97 0x8e01180290345 0xe9a2e1c2730d39 0x165448945e78c06)))) (q (q (q (w 0x165414285ba8c3b 0xc5c30d82368b2b 0x84c30642378626 0xa8454942198432) (w 0xb14164860c8627 0x5440a782668c3f 0x55c157824c8c57 0x18f607e8650855f)) (q (w 0x5e233bc4b3090d 0x11cc33b46998a1a 0x73600381cc8cef 0x20f235bc007105d) (w 0x1c15b46d7800e 0x1bce0038828856f 0x20aa2a3c0070a8d 0x1c00a46f7800e))) (q (q (w 0x6e003801a802b 0x265a00fc007003d 0x1c09a4703800e 0x1e0038a76826b) (w 0x1942385c27304ad 0x7c3214725803e 0xa9c2d34733802a 0x1d962aa82468e97)) (q (w 0x1c923b9c4b91471 0x1842392c0150036 0x16923c0c29b0546 0xa7c16d478b8eca) (w 0x1dce0b787728f27 0x27fa3cdc0fd0f85 0x5bc465479f81de 0x7c00d80208f57)))))) (q (q (q (q (q (w 0x6c39947c3802a 0x1f1611a892e8e67 0x16e23eac2b704b5 0x76c12348298a3e) (w 0x20be28f85389057 0x175a103c2070959 0x17142c4483d81e2 0x15cc520484389aa)) (q (w 0x13e627b84f8912b 0x1b6239ec5510e79 0xc0424748bd81de 0x85441748cb8a0e) (w 0xd5c1ca8338905f 0x158424548f386a6 0x22c645882ee9227 0x187a496c4cf0b0d))) (q (q (w 0x3e4135492f8ba2 0x92c1518166926f 0x88c4d041678492 0x254616687ea929b) (w 0x4c24bac0250499 0x1caa4bdc3f901ce 0x13342c0497f855e 0x147c28e873c930f)) (q (w 0x187630e85bd0b76 0x1a6624386990915 0xc1e18381770915 0x7c00a801b0c99) (w 0x20de18088368e7b 0x27c24c4c5271405 0xdb42b449978966 0x266603181128ad3)))) (q (q (q (w 0x187a4cec2150f01 0x50a1adc2c906b6 0x8d448141438af2 0x1e6e13b879a8c3f) (w 0x232a3e2c2710f89 0x9dc03c48cb8992 0x10362bd840c80f3 0x1fa2481c4bd1311)) (q (w 0xbac11b47e98afa 0x13e626f84f8846f 0x8da4c4c4df1521 0x15a429d423789c6) (w 0x268603781148ad3 0xbba4e3c5bf144d 0xb0c2de49f1865e 0x12ac2b6851504de))) (q (q (w 0xfe418880e7095a 0x15b621f857b103a 0x6c00f801505e5 0x10bc26e867c9407) (w 0x8c412544dd82ba 0x9340b180049437 0xb6c1658a3989d2 0x291e21786ac9483)) (q (w 0x1e0a531c31f0db1 0x16b42434a67884a 0x14ea535c3030b02 0x27dc10f83b90a2a) (w 0xb840cd824c93ef 0x29de21786a28337 0x19f20a2c14508c5 0x63c0e64a91885e))))) (q (q (q (q (w 0x1ac4152819a9527 0x1b0c08a8425085e 0x267416f419b81de 0x2a6e02c899d85b6) (w 0x3bc36287b30335 0xc7c362419b821e 0x11cc25b8812953b 0x142c184848c953f)) (q (w 0x2a8e21286909543 0x7320cdc19b0f66 0x85451c41ff83fe 0x107421587c29473) (w 0x1ecc3584aa5885e 0xb6a553c2a5085e 0x924116810f1492 0x45410789b69493))) (q (q (w 0x2a9c126815505c2 0x86c02c49b7831a 0x26de4db8a9c954f 0x1fd2524c2a51491) (w 0x66a0b8c47302e2 0x159443949b7936e 0x16dc16185150956 0x10fc2b685530f52)) (q (w 0xdc43e045658af6 0x21c4414848108fe 0x90e2aa85590486 0x20bc45a87ad123d) (w 0x71c2e8860d0a3e 0x13a414d82430ca6 0xb62121c0f101d6 0x90e07882431472)))) (q (q (q (w 0x43a28fc425136d 0x3ac41e42438486 0x9ba2b6c653021e 0x1642b6822d10b6) (w 0x1b4427482430586 0x15ec36386d50db2 0x12e418f84bf031a 0xaa4308422d8336)) (q (w 0x2a9c1704243853a 0x8b4362456d85b6 0x1f6a116c51f063e 0x147e0b1865305f2) (w 0x2a6c2b681b50f01 0x8be11782488f53 0x131434d88250d19 0x6342b2843f097e))) (q (q (w 0x8b40cd84250d22 0x9340e882e08337 0xa94548422d8546 0x20a621286ce8fb7) (w 0x20f621281a70d9d 0x68a10ec21d0345 0xbb242dc07314f6 0xc241b4801b003e)) (q (w 0x87c42d4873861a 0x12fc0c6856490b7 0x20f63d9883c8acb 0x22d6506810b140d) (w 0x26622f3c5cf0bcd 0x3c442a491f81e2 0xb6c163835890ab 0xc44469435985c2)))))))) (q (q (q (q (q (q (q (w 0x3260a480c891a7 0x14f429d84fb0885 0x86631b82190762 0xec62e880f50631) (w 0x1f6c0648029048d 0x1fbc43880a901ea 0x11443438753059a 0x32641e819b0cfe)) (q (w 0x24ea07ac21f0e9d 0x88c334419b843e 0x207c3674443843e 0x1ac231bc21f09f7) (w 0x1d4c3674687885e 0x1b623f7c4250d0e 0x1094398493b8ea6 0x1d4c36147ef8fde))) (q (q (w 0xad24dbc6a51333 0xa9434342b58c26 0x28361408894940f 0xc0c2648a531429) (w 0x134c2c04a398a0a 0x107421588b894a7 0x1e7e3cf86d894f7 0xbc2548c0af01c9)) (q (w 0x2ec0884a9b86d2 0x2a9e21786b4953b 0x1fba554c42f0d3d 0xb7a3f7c2410f66) (w 0x36c38542118422 0x69c3a686910532 0x1c410e470b846a 0x87638586ce80e3)))) (q (q (q (w 0x1b3a30cc2c70c31 0x874398470b88a2 0x84210ec7ef0f66 0x78411542118596) (w 0x226c2a9897a8457 0x226c2a987a48fdf 0x25ee4cd86e48f4b 0x3ce18c80f30761)) (q (w 0x21ea18cc0691251 0xc743dc43b180d2 0x14d43cc45198a32 0x24a627a898c8a6b) (w 0xb820a2c43f0289 0x1492154c2a9042e 0xd5a292c5b703f6 0xf24399498d896e))) (q (q (w 0x71c08943d187a2 0x2aae00d82f09337 0x1eb2063c0c70a3d 0x13441ab451f8a2e) (w 0x1b2a556c3030116 0x13842354aaf8ea6 0x9c17e446b89be 0xc9a1a1c3470686)) (q (w 0x2fc2ed4ab18792 0xc0c1a84ab3818a 0xfd424a4ab589a2 0x21ec2eb45578aae) (w 0x2ade268881290f7 0x120e01280270905 0x295418189f106a5 0xbc20b8c1710116))))) (q (q (q (q (w 0x30c52449f1802a 0x25d64ba81149493 0x87255cc31710ad 0x1c2c3d2421d884a) (w 0xbf40e386288e17 0x1b4a55dc3190226 0x1e563ca821f103e 0xd32121c3a90485)) (q (w 0x19821d4c35700aa 0xf3c00a4abd81c6 0x1ac31a4abf878e 0x1bbe1f086ee8c6b) (w 0x2a1e18b86a1150d 0x19fa521ca430ea1 0x20ac47a4ac188a2 0x20ba415c21b0546))) (q (q (w 0x15a60da82150ad2 0x2582417c21f14c1 0x69c365496182ee 0xa943a686da9587) (w 0x16fc53f46bb8d76 0x2b163a686ca8db7 0xee410f89451235 0x18763f3861c9237)) (q (w 0x1c7c3f3c6370f05 0x2b1e3a686d8928b 0x1ab2564c93b0d71 0x5742f94aaf955e) (w 0x38c4754acb8f12 0x138c270849491d7 0xb0c21a85bc89c7 0x241a3f4c2650fd2)))) (q (q (q (w 0xb3436a49078a4e 0x2b3627084e50b72 0x1ee2567c2cd14d1 0x1c243da47b989c2) (w 0x2b4e27789be95a3 0x2b563c285c50f41 0x1da256bc10104dd 0x2b663c2878f0e72)) (q (w 0x924021806b1531 0x15c254cc10f022a 0x1bd256dc15102a6 0xc942004add843a) (w 0x2b8605085b895bf 0x2a4a56fc45915bd 0x2a4e23984b1029e 0x249a059c57d0165))) (q (q (w 0x40c17649278abe 0x85c4d64ae3820a 0x2b9606a8140935b 0x104e1f884130865) (w 0x157e2af85670b15 0x44c02280470931 0xbc4200456792ee 0x171c2a7458b85de)) (q (w 0x184c32a85028a9f 0xed61da89248a07 0xa6415687c904ad 0x12d424546558482) (w 0x1554569848e924b 0xa9c126824902aa 0x4840518ae495a7 0x23cc02d807914b2)))))) (q (q (q (q (q (w 0xc0c0b88aad06a6 0x1e6045827709a2 0xcac0a781530959 0x289a051c6f50af2) (w 0xf8c56d41718b8a 0xb4e169862a91e7 0x1fca315c505132d 0xb0c56b47f384ee)) (q (w 0x53c00c8206932f 0x23f4360420782a6 0x96a52cc21d0e26 0xa9c15686e50f92) (w 0x1f260a681510532 0x157a37aca590de9 0x5444cb88f30202 0x191c22a455f829e))) (q (q (w 0x1bd42bc855e8c8f 0xb34360455f8e02 0x1c4c3e487b48deb 0x101a380c683043a) (w 0x15f40808a5113ba 0x11ec2d348f387c6 0x23e401589f888f7 0xc44505880f0bca)) (q (w 0xb0c203864305b2 0x15f456b81010fe6 0x1c1c375814f02a2 0x4c32e87c907c6) (w 0x1b822f2c019003a 0x1794126815d0fe6 0x74009865d0f92 0x1d4c36045e58032)))) (q (q (q (w 0x7400c842f0042 0x157c2f287130026 0x1b8600c88f28bcb 0x15f456b82a514b5) (w 0x3543868021043e 0x204c06e84c90c86 0x179437e86e1156e 0x54c0a7814d02a2)) (q (w 0x7432e855f0922 0x1b922afc0190026 0x5340a8855f1392 0x142e285848c8abf) (w 0x54c0a685050919 0x1a0c380855e8bcb 0x53426488128abf 0xacc010468382a6))) (q (q (w 0x1ebc4e188928dc3 0x267c12d47018a2e 0x251c02c47078dca 0x118c22286c08f93) (w 0x38416047f38772 0x962449c97b04b2 0x53400c8151133e 0x246e039891a92f7)) (q (w 0xc94448857d0801 0x19741f187f30de2 0x6400e8013043a 0x265c20e8368932f) (w 0x26d424a49978856 0x18a417d499f892e 0x265c4328712936b 0x272414c825a9393))))) (q (q (q (q (w 0x2ec0a681510dca 0x91423d88629393 0x1c4c27889c91232 0xdf4288447b932e) (w 0x6fc431c303091a 0x11ec37e8153029a 0x265c3f986f10a62 0x6fc298886288f7)) (q (w 0x1fcc3788153029a 0x13bc3a54153932e 0x54c37e474b891a 0x1ba454286e482a7) (w 0x13c42af84770c86 0x265c389847b02a6 0x1ba600c801d0026 0x9c432f8a8b04c9))) (q (q (w 0x64009801d0f8a 0xb0c53446fd829e 0x197437e8a5d0d56 0x120c4a685df01d6) (w 0x43c08a80e70086 0x157c375814f02a2 0x1c4c23d815309e2 0x6400e8013132e)) (q (w 0x54e37481950fe6 0x11ee0b1882d0ca5 0xa6415382ad0e0d 0x5440df88928907) (w 0x6fe37281c9029a 0x53400c81510905 0x177e44786428907 0x1b960a984250df1)))) (q (q (q (w 0x1c4a374c6f505b5 0x6401086e51016 0x177a372c013003a 0xa64097897b04e2) (w 0x5340a880e104b6 0x1b9400c8013003a 0x108c20d83688bbf 0x1b96022811086d3)) (q (w 0x177c35582a70dd1 0x1bae00c801d0026 0xb3450884290d45 0x177c35581530df2) (w 0x1c4c00c801d0026 0x1b220a9c6c10dd6 0x10d42c545df859a 0x197c28a89348d47))) (q (q (w 0xbbc17987eb0b7a 0xb7c10f864302a6 0x15f40a986a28dd7 0x1bd42ef86ea8deb) (w 0x81429645df8afa 0x21f2102c4ad094e 0x35401086eb8566 0x246237aca150176)) (q (w 0x27f432546fd82ba 0x1bd60a982f10dea 0x2852383c4cd0de5 0x54c178842701ca) (w 0xacc21387c28fe7 0x1bd43f9864b1222 0xd8c1b383610482 0x109432846f582a6))))))) (q (q (q (q (q (q (w 0x270436446f58dea 0x22e42ef80950fe7 0xd841b186f5105b 0xd9c39e815306ce) (w 0x1bd60a9836106c6 0xd9c1b083631059 0xacc432482d82a6 0x22c1a984d10c96)) (q (w 0x109c328802101ca 0xbb41f8882d084a 0x90439e82f105de 0xd841b186f50c86) (w 0x1b2237ac15306ce 0xfc433080bb063e 0x1aac17882ed11ae 0xd8c2ef80950dea))) (q (q (w 0x1bd60a9836706c2 0x77c0f1473d907e 0x84159888283bf 0x25410e8651084e) (w 0xd9c1b083630bbe 0x78e416866102a6 0x5fc161827104c9 0x238c24d87af01ce)) (q (w 0xc5c28b889b0aae 0x874328858d0dea 0xd841b185df012a 0x192a2abc15306ce) (w 0x155c32f87730e2a 0x87432882ed0b1a 0xd841b185df012a 0x1aac321815306ce)))) (q (q (q (w 0x214436441e383c6 0x25433081e300e6 0xd9c1b083630bbe 0x1aaa0f1c6f502a6) (w 0x155e46b84270dc2 0x22e41dc843708bd 0xbb42c785a50aae 0x25410e865105e2)) (q (w 0xd9c1b083630bbe 0x155e0f186f502a6 0x13e410987050339 0x157425c82870c86) (w 0xc5c1fa82370cbe 0x123431281550686 0x13dc21e88fb0de6 0x168422f86df09de))) (q (q (w 0xbcc29887150b4a 0x194417682e30c82 0xd8c2ef8095043a 0x155c0a9836706c2) (w 0x1692109c6f50772 0x235c35584270dc2 0xbc417682131172 0x177c04a821d0ca2)) (q (w 0x54c1b3836106c6 0x29bc246421383c6 0x169c27784f10dbe 0xbb417980210566) (w 0x177c04a821d0ca2 0x54c1b3836106c6 0x22e2109c2130aaa 0xd8c109873d084e))))) (q (q (q (q (w 0x84e0a9836706c2 0xbb410988d70d55 0x78e0a981e305e2 0x7a109c55307f5) (w 0x11cc19885710832 0x122c2598a3e846f 0xc340bb89610a36 0xf9c14a428788e6)) (q (w 0xfdc0b4434394ea 0x172c2eb85fb0c0e 0x44c025802901d6 0x1cc3ef81a3022a) (w 0xc41a843f5843e 0x121c0f4837702f2 0x3641f843518de6 0x33406b865c87ef))) (q (q (w 0x3e407e865c88bf 0x146e05f85ce89ef 0xa5e23782971361 0xc3e1bc830f07e1) (w 0x2a1a1bcc819101d 0x241a2a9c06b00ca 0xacc12645578662 0xc0c50445cf8186)) (q (w 0x189603988868c0f 0x2852355c507090d 0xc447b46078c0e 0xdc1f846df81b2) (w 0x1002370c3e30076 0x1bce2bc84a70742 0x1bd61ce83a10805 0x1c162e880651291)))) (q (q (q (w 0x12e032804b0225 0x1c56216841f0029 0x75e0ee81d705c1 0xbf20eec3e712b1) (w 0x115c527473d86d6 0x203e23989248ee7 0x47a1fbc30507ed 0x134c3e5481984f6)) (q (w 0xdc05882ee905b 0x20c4c683388163 0x11a40194863801e 0x1c433d403387e2) (w 0x57447b872900fe 0x1ca436f88610e6a 0x27441784071939a 0x1c44a5856f07ce))) (q (q (w 0x29fc3b481090abe 0x1c64e6878f0aee 0x17c406a870905b1 0x233c394821f00e2) (w 0x1c64e682cd141a 0x2b5403887eb0f2d 0x273422882cd14fe 0xafc4eb846680e3)) (q (w 0x2b543ff872888a3 0x1b7422e82cd14fe 0x11444794467939a 0x285c03887790202) (w 0x15dc36e8467112a 0x1c64e6845d14fe 0xd2c05a830f1189 0x47c4f1812505da)))))) (q (q (q (q (q (w 0x278a05ac8d708d2 0x2d41f382f108d2 0x1b7c0368032816b 0xd942194033816a) (w 0xc9400a406d86be 0x82c04c40b5826a 0x82e2ba8a28826b 0x1b121a5c5bf14a5)) (q (w 0x3c0724445888a 0x1116222846081cb 0xb4416784f90b41 0x259a167c58d0c8e) (w 0xb4627a88f503a2 0x1602227c333089d 0xbd44044451898e 0x4e446344678176))) (q (q (w 0x105c2b841399212 0x13e62bc855688d3 0x4d22abc5070ced 0x1942e841358746) (w 0x15f44ea43a380d6 0x17c627889c48b43 0x1c1a323c5090ced 0x1b1650a83030ad6)) (q (w 0xcde1b28457066d 0x10ac18180b50699 0x1116222873088af 0x13e236fc08313b1) (w 0x14942dd44f98966 0x16ee1998a0e8a4b 0x15f411e810304d5 0x1f41948ab48e0f)))) (q (q (q (w 0x1fae49884048e63 0x28ac15f80af05dd 0x109435347ff8416 0x1d32222c445084e) (w 0x5c07246a7855a 0x74e0e982de81cb 0x14b2441c51715c1 0x2b8c51a48938412)) (q (w 0xedc04b489b860a 0x219a04bc09f013a 0x27623789650ace 0x7fa04fc0c50a35) (w 0x6a40ffc28b03c2 0x1a3c06186ae8517 0xbea397c72f0a37 0x2b643d042fb804e))) (q (q (w 0x3a4076892e90cf 0xb84089821711ef 0x3b42e848fb85b6 0x30c273490781d2) (w 0x246610e875689cf 0xcbe2bd832f0a95 0x17721f6c3ed0ff9 0x1ff611a825704c2)) (q (w 0xd4104c20904dd 0xcd201ac57b031e 0x22cc081801f120a 0x1d04254826f073a) (w 0x15c4149859b002e 0x15ec239823507ce 0x34c3fe4905838a 0x15c414a828f120a))))) (q (q (q (q (w 0x8d4239857b07ce 0x7b4069825a852b 0x63c0e681730912 0xa5400e823508e6) (w 0x122428488928ffb 0x9bc13581cd04a6 0x7411a80af006a 0x12a43a0839d052a)) (q (w 0x24162bd84730ffa 0x5cc24481ed04b5 0x20dc2cb801e83db 0x2dc19a8571134a) (w 0x7b40e680350206 0x1d04254839d120a 0x5c00e82950ffa 0x2de11a84730af6))) (q (q (w 0x5340a9862b0e19 0x1c34341820683db 0x1aac00d420782a6 0xa4c2b883e510e6) (w 0x129419a805b04de 0x10344f581cd046a 0x149c2bd820708e6 0x9cc4b786608527)) (q (w 0x193432182f10dae 0x5fc239815502ee 0x1fd417642958322 0x21d412b439d8916) (w 0x39c130827f0cc2 0x1d1428282950ca2 0x5dc1788571051e 0xa4c2568191073a)))) (q (q (q (w 0x27ac0e68235016e 0x15ec1038473081a 0x6441ce8981090e 0x2dc2398293095a) (w 0xe7213fc57b040e 0x129c0c882ef02ee 0x81c05b84730952 0x78c32b42938af6)) (q (w 0x12961ce8177052b 0x1d0402d80351165 0x8d423984a50322 0xa4c2bd8207016e) (w 0x121c2a0834c806b 0xcbc183830305de 0x81c149803504fe 0xd605b84730af6))) (q (q (w 0xd9c1b184eb08b5 0xc0c0518645094a 0x11cc19783070656 0x81e01a83f3016e) (w 0x237c330817f12dd 0x190c177864d11b6 0x5540b781771302 0xd405b839d094a)) (q (w 0x269205bc20708e6 0x15c405b81c903da 0x11cc11a803507c6 0xccc2a540b78af6) (w 0xd405b81ed8af6 0x54c386403588e6 0x54e1f487e4816f 0x5dc00a830b0a15)))))))))) (q (q (q (q (q (w 0x21b4447871a840f 0x24dc458427f8226 0xa4e11a861f04e6 0x1c7434788570eb5) (w 0xa4c43c869a8617 0x1c9c2bd80b70942 0x12dc25987670972 0xd42598775006a)) (q (w 0x1ca446a86c2865f 0xb0c10e82d9043e 0xe7c400820c873b 0xe74137805b066a) (w 0x127c25c84b7046a 0xcbc01a84a10af6 0x7ac052420d8532 0xa3c17081cd0886))) (q (q (w 0xa1c17780911132 0xcd41af839f072a 0x99c137825100b6 0xcbc25b823508e6) (w 0x15ec149822b0532 0x83437b84b90942 0x8ae01a84b3016e 0x87c39489a70d49)) (q (w 0x1bdc11582c305b2 0x12e414c820d056e 0xcbc01a84b3016e 0xfec1f083a2841b) (w 0x183436180ef10a2 0x1c8c38b83110f26 0x87439482930d0a 0x39c10985a48457)))) (q (q (q (w 0x8ac16182d504de 0x85438d821d0e52 0x12dc11a821f0436 0x2dc25083110972) (w 0xcbc2bd80350966 0x86e187825a8427 0x16c1fd87d907ba 0x834188823501ce)) (q (w 0xd425b84b3016e 0x8343ee826e841b 0x15ec01a84a1046a 0x7642b6420d8426) (w 0x18a4313860102d2 0x2984425802d0e7a 0x1dc43ad830b043e 0x11dc106871d0d1e))) (q (q (w 0xc4425c84b70482 0x2dc250857b0526 0xb619780350966 0x258420a837d0029) (w 0x1064216812c82d3 0x40c53a8343046e 0xf8c2b8816905de 0x15ec01683330662)) (q (w 0x12cc05b823508e6 0x5a6451802d806a 0x28fa106c5df0cad 0x258412d85ab06fa) (w 0xe84449421382ee 0x64420584b114ba 0x84a115c57b020a 0x5a4106421381c6))))) (q (w 0xf8c2b8822b0426 0x12cc11a84730af6 0x96a0b4c02d006a 0x822106c173057a) (w 0x15ec0e68a93031e 0xd425980b7046a 0x18f805a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,1013429776953188487),(6,22541666254865),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,26391030702085),(22,127008962568373),(25,636371608423541608464986087572),(26,127558852845749),(28,887310291930628229),(37,40134791864327),(44,222108462866476),(54,138553499181212),(56,1121520014622662780),(60,69219268278163374649655449),(64,936859236700397701),(73,4612140924325849178129),(74,981902380337037398),(75,5435965562736259444524163438542852),(78,17614360282423148789742580149585592324),(79,14499438108649850052614),(80,67627347927078),(81,1044962120633180246),(88,7342610376390283010182),(89,118211594469529),(90,8043748802220925706402),(91,1966243),(92,127008023060575),(99,454903698095841285),(100,1139537711398584407),(110,125908511432852),(114,810733705035423879),(121,119989355976491107170377732),(122,62125964075037),(125,1040449724912705683),(145,7416419872882147139734),(149,901179),(152,828744802392399966),(153,53332622827593),(154,16040190086),(156,68726858965015),(161,1071983720276877513),(162,6510272591),(163,490936345016475718),(164,548888),(165,68726859505751),(169,9335160511064878801074),(172,55528357437448),(178,10773132750418941878293),(179,88255274419400942389723140),(180,127008962699445),(184,136905372786913),(188,810742502202318980),(189,68915560935102388437680260),(190,1026919682631049348),(193,463926292795170823),(194,1324083581899038726),(195,1324114368627269638),(199,8523427188635210186902),(201,1035923583082487942),(203,508966138433806377),(204,508963389318750249),(205,85769490604060),(210,1121523314164293729),(211,5838725145),(219,905324692319305875),(221,1806001728584532012),(223,138550814466100),(227,15089828501747556081668),(229,62126568210477),(230,102266259734690),(233,4161249325),(235,892973),(238,13154820243),(239,1031448572636569773),(241,80273342496881),(242,76169374120719644240347284),(243,125355601207437),(246,1044962122311327879),(254,17181909173),(255,105016045478050),(257,12148088965),(258,74357793388417197140459718),(259,76473007717344430653874309),(261,136904097587398),(262,9335083925129450070164),(264,385065),(268,8032114009534794968867087099314217),(269,70427677525886399153586324),(270,2072663),(278,3557138452),(279,32989308690452),(281,120897083408414749952999442),(287,9335160511064274591891),(289,262463237855234218180017823750),(298,136905372786872),(305,16711999657),(306,104465954029718),(310,1107989974287294614),(319,60452489735320697919709206),(323,76170850062920168821129349),(324,32038858743756181790359570),(325,472950223541155074972583215240),(328,136901949825159),(329,74357387411401296009511065),(330,131951194325124),(331,6913040431),(340,3020234781),(343,238715522013962260),(346,277332120402588641210264829996),(351,136904097587350),(359,170159960956082824858320945074964460486719),(360,62129320009773),(361,1107987775263981731),(363,968375086901174407),(366,62126568210473),(369,80273342496835),(372,5839020057),(374,887298196832829572),(375,896305396087570564),(376,950348591616016516),(377,124804368744580),(381,1459208065542299657),(382,1459221259950268420),(387,8560320698774204096645),(391,1049454175321366676),(393,68723436593188),(396,22541934731269),(399,47830836387860),(400,12027664488512367419398),(401,12027736546106405347334),(403,8560329696078257004680),(410,963883583378350214),(411,9187514500331408646344),(412,1035945575865442438),(417,9076816000597370257555),(421,1139547611433148617),(424,343044507402265591544174252189366915236005),(426,64987400661665223802036359),(428,222108462841897),(429,32040297639329678275895302),(430,15053020595190753755202),(432,923326993851793540),(433,932334193106534532),(435,986377388634980484),(436,15101182115),(439,83018027180057),(444,563005482785480745),(450,99517144924293),(454,4058707082415199346758),(456,1121531560635859113),(457,68727664844845),(460,131957436063918),(461,9187550532977523703905),(465,14647043593583743614985),(467,10847144905045612494854),(468,1044949476249731207),(469,8187682863),(472,29139809804293),(473,122407650373614628820762655),(474,508967237811183693),(478,62129789542417),(480,9224493560170953719986),(481,2271892347914856037619194541916176),(485,9445818456958974943392),(488,8043721778971679006760),(491,152458630924802334858062705820768063848457),(502,1108009767845380243),(506,2292164855207008528115733818056729),(507,115462211051653),(511,136904768807093),(513,122060220711062),(516,115462211010693),(518,1085495069049110703),(521,9298167931629485654164),(541,9999425544),(546,1474612),(548,7583809553),(551,15503908999),(552,1153058410315260133),(555,626467786025530756280291500194),(559,7896021699202881994838),(563,14428971029),(564,9076816020391130185906),(565,16107003984),(568,136905372278937),(570,15436906723),(572,4501496501875354517541),(573,486444288650149893),(577,10939768893),(578,495452590436966473),(590,8412530502476195242009),(593,16712007833),(597,1071984270166769830),(599,125357748822163),(609,88255274414892394825711620),(621,136901345706117),(622,76470166355716405178073108),(625,7181492294),(627,454892702174257177),(628,55528894341140),(629,8892371098750475092164),(630,76169742915970285777748092),(635,963854443031330902),(636,1085494519158989007),(637,15033172016),(640,13429788193594314162220),(641,307042076882518952194490089516),(647,8449626711987856973988),(648,1135039063399170220),(649,1135037413527748780),(652,508963389520404559),(653,7895909108658213396501),(655,62129319927895),(658,13503566162689428013134),(660,360328106927792153),(662,131957436039342),(663,131407076245678),(665,1024059),(666,16107003945),(675,633901471333153050184327495884),(676,32040297616812779986280454),(678,68727060471849),(679,623996742093041386156436619440),(681,255045269985431162928828194825),(683,1085494519158907076),(687,1335320),(690,1085494515131490391),(691,463926293533237255),(692,307043285955912527111264944175),(709,74357129229031411410845828),(712,887253111956381721),(714,6308732987),(718,138555311210682),(720,122060220809369),(721,22542538678277),(733,1040449725516660871),(737,1135008823070654488),(741,1751936540138848260),(742,70428452356703584194543766),(743,562979092895604761),(744,1787965337157812228),(745,22541666271249),(746,1751958533056086060),(747,1823994134176776196),(748,3318039),(749,1842008532686258180),(750,7748447747163028619411),(752,3318025),(753,3318029),(754,1139543212245418147),(755,252559716803036370987714134020),(756,3252501),(757,19949194611137382822494212),(758,3252503),(759,25994340227052891329839108),(760,563012082741321808),(761,7181475876),(763,118211594494087),(764,3318043),(766,3252517),(770,3252519),(771,70126147051756743531069572),(772,1769972931565568044),(773,1787960941393371154),(774,1783483730447679532),(775,14352044320389790793794),(776,1819512527466643500),(777,1842030525603495980),(780,483357),(781,14942340130748496445506),(782,279806489139381407342678802463),(783,125906229338245),(785,14899929238),(786,328791912607883289),(787,3318085),(789,1139543212379906212),(790,3252551),(791,3318087),(793,138546787393631),(794,454903699236659205),(795,123152886399017),(796,1459226207484157956),(797,262470492037476336092465086468),(798,9297848146915528573052),(799,56631627382820),(800,80273342496875),(802,127008492937417),(803,1085494519158833325),(805,1026900988382969956),(806,900800198816596040),(808,1134987379439861884),(809,454892702778163205),(810,6789217068524472606781),(812,8191322725117680476198),(814,963850593599782998),(815,1035908187637710950),(816,684627416702812184),(818,463893304023654407),(819,657604719426961424),(821,69521167673649961417113753),(827,1085497268072390852),(832,139104932995241),(833,132506520723619),(835,139103254085660),(836,47833453633555),(837,1008886589873487968),(844,626467786025566774630070681732),(848,463918595274121235),(849,74356870735914802328141919),(851,8388861981),(859,76171182117838041390874757),(861,139104864895029),(863,495452590638293065),(866,76171514195260163705348244),(868,80273342496798),(877,139104932995225),(879,7785431311701242953865),(880,14429757573),(881,1324083581899038729),(882,175654130839355399),(883,2804229396311851466758),(884,1335356),(885,68723033743380),(886,454900949786730537),(887,51682885181459),(889,70126220951342273326080198),(890,131406069620886),(891,1139514621721690274),(893,3800466176181677580310),(894,563009333827641385),(895,563012082741321764),(896,55616712584317496348827718),(897,8412697197792869286036),(898,119988581118641326698676228),(899,118209849376915),(900,138548934582325),(901,8264650308411063984201),(903,1116972980930379896),(904,900821092691943571),(906,13825712261),(908,16711983273),(914,1135026966690889852),(917,2150098844208105591415721020260358),(918,8389378079),(919,7896017197252722999317),(920,8449545648294411444359),(921,981897982156013608),(924,1085493419378811016),(926,1459221260285812740),(932,1040455223679312073),(933,8449626707037906772021),(934,491551),(935,3557163037),(937,3557023773),(938,117655328178217),(940,2048766033420227578026672261546020),(946,67623992074276),(953,1108009218089869462),(960,1819512527668027438),(965,68723503702052),(970,131956831207465),(973,104464947290247),(975,8854941606371163086873),(978,508963389050642505),(979,8389378110),(980,222108932980789),(981,125906699329705),(982,7382720599),(983,68727060881470),(984,40133852315665),(985,794711),(986,1024060),(987,115462211281029),(988,58830785126470),(989,4026867729),(990,8707894651363880632489),(991,1040449725517078678),(992,262472003526792244406432153644),(993,981897982155915292),(994,127005741097110),(995,9194119188),(996,32040113316021723254480940),(997,1139547611097530583),(998,16711753897),(999,262470492037476332793191841836),(1000,140754200223928),(1001,9076626844464413065351),(1002,54710461162168716744695956),(1003,103366442524819),(1005,1139494272702521368),(1007,328789163828887577),(1008,101715093651496),(1009,6510272592),(1011,131956428505129),(1012,968375086095712366),(1013,9076766473643772092496),(1014,67623522172948),(1015,828724460756123735),(1016,968375086901149846),(1017,657599221734318167),(1019,29140413816852),(1020,8389042205),(1021,454896551270359060),(1023,9187478466033005797508),(1024,1450044),(1025,8560194581484982706196),(1026,135254830145686),(1027,136901613223960),(1028,14430011540),(1029,1024029),(1030,40134926082070),(1031,1121523316177797284),(1032,7583793169),(1033,1044961022799585444),(1034,8389001245),(1035,9076816018191838306482),(1036,1121484278414360724),(1037,136905708339381),(1038,53332153090118),(1039,393247),(1040,33551491928950896100589612),(1041,2150190453584585897409895756611588),(1042,62128917299273),(1043,307041168527758110209454997532),(1044,16979329054),(1045,508963386298875949),(1046,1139547611097391305),(1047,508946892819038233),(1048,19949194611138482535448580),(1049,101167217803412),(1050,62129655382057),(1051,9335097462319832735945),(1052,55529833930793),(1053,6510215199),(1054,16979255321),(1055,7584096329),(1056,140754200355045),(1057,1121528813467402409),(1058,62125158744072),(1059,454892702174330888),(1060,7674777890300112208007),(1062,7342313101425507639321),(1063,68727664943149),(1065,391853302507364377),(1066,47833654960135),(1067,328801260268757017),(1068,15034212558),(1069,4169292952570966515733),(1070,68727664648261),(1071,103366442524836),(1072,136901345706132),(1073,4645201700444790253693602452676741),(1074,68727060865084),(1075,76167344708617620161298504),(1076,828761849185280148),(1077,1121527164602867913),(1079,8412679160296561352741),(1080,6308741171),(1081,125908712800453),(1082,9999425558),(1083,9298059812248247607377),(1085,122406174444903458953822214),(1086,68723503702036),(1087,14362091615),(1088,98410317651988),(1089,62129319690278),(1090,8855337936881461698582),(1091,29139004497928),(1092,9297717507337063047193),(1093,463918595274170393),(1094,40134926082068),(1095,7583793193),(1096,1826913),(1097,131957436039359),(1098,136904701313193),(1099,3726571094801937383449),(1100,137455464104083),(1101,1040449724913066146),(1102,1564845),(1103,1121523316177813639),(1104,1135012122142802076),(1105,14430027923),(1106,135254360244374),(1107,32038674249289998237229062),(1108,1062975421307985957),(1109,60480052568102),(1110,8560329699926614810760),(1111,123314603042287727034376258),(1113,131957435981998),(1114,391853304252145685),(1115,55614388154938324832272447),(1116,1008926177124515936),(1117,136904701452472),(1118,1080925489058750487),(1119,62129320009766),(1120,17614096554156082120614521895129235460),(1121,945868635180155013),(1122,828761849185206425),(1123,8389509214),(1124,138552827412575),(1125,1085493418036633764),(1126,828750302635278469),(1127,136904701681848),(1128,846777897163571353),(1129,116011832107030),(1131,115461875736729),(1132,68727060881502),(1134,1024108),(1135,8892371100950437871782),(1136,1040432680938946695),(1137,463918595878494230),(1138,495452589698654246),(1139,9298280544712867446968),(1140,1135011021691650204),(1141,1031425481885761669),(1142,1108016912322150575),(1143,1107986675551035542),(1144,62129319837744),(1145,1035946125218226310),(1146,62129655570480),(1147,262463237929012188375112933380),(1148,56631627399206),(1149,262463237818318213133973389316),(1150,8389320735),(1151,1107986675550830740),(1152,1121528813870309560),(1153,9076883578784056991945),(1155,14647012049144898576388),(1156,8389509182),(1157,1135017067729715261),(1158,140754200363223),(1159,136904768676024),(1160,4612194980714644938793),(1161,1112516666678870180),(1162,846777897163571333),(1163,307042983687519092713074475052),(1164,8322211907),(1165,4169419077551936315417),(1166,7584096333),(1167,47831507476487),(1168,499953440211329074),(1169,1010193228270035548701096288322),(1171,138003139313814),(1172,508962287793840169),(1173,61029405556799),(1174,1121531562514907305),(1177,454892702644117512),(1180,4899495977),(1181,131948911960093),(1182,9187505472788638302376),(1183,563012082741321776),(1184,62129319985222),(1185,62129320009798),(1186,131956429095008),(1187,14942340134597927993410),(1189,1026936177184374916),(1191,486444287844851717),(1192,62129319952415),(1193,1135025313731870844),(1194,1024107),(1195,55531914371117),(1197,71335183677961894102401192),(1198,1024045),(1199,68726255394893),(1200,1062975421308903557),(1201,56631425687559),(1203,59380540940324),(1204,56631426293839),(1205,1459210814321369092),(1206,59380540940356),(1208,876638),(1209,770107),(1210,270245116378251269),(1211,56631627014151),(1212,8188076111),(1214,491579),(1215,2150098844208105591414070947512326),(1216,108312969494662),(1217,8389091359),(1218,454889953395154949),(1219,1153058410315161801),(1220,279807395833728110513388732462),(1221,393263),(1223,9297974246605583335548),(1224,90712930852872),(1225,118210788335639),(1226,794655),(1228,92362533830685),(1229,15089828501747555958788),(1230,1819516378978697269),(1231,98531513046213137300832328),(1232,40133852299281),(1233,1080983771162443888),(1234,16913490106),(1235,8389115933),(1236,7583637535),(1237,118210990350469),(1238,8388976681),(1239,8523395679379461947524),(1241,563005485335814217),(1242,1837510434241421316),(1243,92369446150184),(1244,56631426162767),(1245,88255311515560969450618884),(1246,8389287996),(1247,68727664902197),(1248,6510272543),(1249,101166210342935),(1251,139104932995303),(1253,12148048025),(1254,139104932864184),(1255,6789217058628868055173),(1257,68727060865077),(1261,7584096273),(1263,74357424376962982666748038),(1264,62129319976991),(1265,828750302635262087),(1266,53332153073695),(1267,6788964825709895409737),(1268,1548413),(1270,8389533797),(1271,136904768676009),(1272,65894242622850079749456006),(1273,463922444504735806),(1274,1121526065091354820),(1275,75264155698159163523276841),(1277,9224480049372071608498),(1278,563012082606710825),(1279,29139004497942),(1280,8389156914),(1281,124809201172684),(1282,6510272579),(1283,1139533857469997109),(1284,70126147096801536703266948),(1288,4161183773),(1289,7416419872881677353108),(1290,125908175888532),(1292,1108003719927685270),(1293,29139474219027),(1294,74357203052067294224728214),(1295,140754200355017),(1296,68723033915428),(1297,4161085457),(1298,1121531563320549560),(1299,140754200436967),(1301,136904097587335),(1302,1121531563320606945),(1303,1121528813937500375),(1304,6308945987),(1305,8560329692229227577479),(1306,127008023060630),(1307,125907571474579),(1308,1139543212245459092),(1309,8781695141207319584934),(1310,68727060373533),(1311,1135039063399170237),(1312,32040260759361126771359750),(1313,16106971203),(1314,62129789599785),(1315,139101643276316),(1316,1107976771355254809),(1317,1085493418707771593),(1318,1107983376009314367),(1320,14899929241),(1321,1153058410315260105),(1322,125907571515539),(1323,7416419867933875028103),(1326,968378385436033174),(1327,9335174032860353724600),(1328,328789163828871193),(1329,1080925489058750484),(1330,16979091484),(1331,139104327958624),(1332,8389115957),(1333,76473745677187069708615881),(1334,1040435979876712614),(1336,10847149439983603220486),(1337,68727664943181),(1338,99516138307731),(1339,16979877916),(1340,139104327958556),(1341,139103254986848),(1342,17181909224),(1343,17181909145),(1344,8389492796),(1345,34155954870289455863111705),(1348,6510190665),(1349,105011749986407),(1350,76170591758966841065111705),(1351,144296507065823687013159030495050421387270),(1352,6641530511650326749316),(1353,74357719596936201284042924),(1354,20856405592772658254225414),(1355,56630956449865),(1356,212947752088533837111462404116),(1357,65894242622850078675615876),(1358,81915294171144),(1359,127008962584740),(1360,1139536614974398628),(1361,139098422247448),(1362,16980230172),(1363,139103656787996),(1364,16978788380),(1365,65894242622850079749456004),(1366,1031438677367398553),(1367,109961632350261),(1368,8560329695528098078856),(1369,15089733919008555704326),(1372,3800421132488487018521),(1373,2028456384904139219182801154940936),(1374,6678405983749633261592),(1375,1085487370991116421),(1376,83569259765784),(1377,109957001838617),(1378,13422362684),(1379,16107044924),(1380,131951865233461),(1381,125351506649129),(1382,107),(1383,8389042207),(1384,138548935106613),(1385,8560320682276428357652),(1386,9482761497890326970464),(1388,76171218578922891765350472),(1390,16980295843),(1391,9076811512392852299977),(1392,60480052248614),(1393,968382232652865668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689844,get4 s2689844 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689844 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82639387bb0cf1 0x5cc12d82bb0259 0x29d41a18419031e 0x15ec44c80d3046a) (w 0x9fc104412d88e6 0x1a143dd86628413 0x23b454942098412 0x1f5c434828f039a)) (q (w 0xd425980b7046a 0x15ec44c80d3005a 0xa3c4d2421388e6 0x165c550801e8457) (w 0x94647e86c2846f 0x73429582370455 0xb413084b1016e 0xa3c01a84b3025a))) (q (q (w 0x93c239857b1132 0xe64052422b8426 0x8ac0de81e103d6 0x12c409a80110122) (w 0x11cc2bd821304c2 0x3e41048017005a 0x12cc25c812d01ce 0x8d410d8035096e)) (q (w 0x34c01a84b707ce 0x4414c821a8023 0xd425b83e7046a 0xd94296401181a6) (w 0x26942b840178b3a 0x2462bd8473046a 0x12dc048828f0435 0x11cc11a8571006a)))) (q (q (q (w 0x10ac04a40918af6 0x87454981cd0a56 0x2442cb8599041a 0xb401a84b3016e) (w 0x11cc11a857102d2 0x10b451f40918af6 0x2a8455540958582 0x93c2468095040e)) (q (w 0x2561f28873016e 0x24243bc81a70d39 0x20bc365412d859a 0x4b436186d90cfe) (w 0x5dc178801b0856 0x9cc04a825b02aa 0x73428a88ed0a56 0x8d4239857b1526))) (q (q (w 0x12cc05b84b9096e 0x440b4802d006a 0x1a7a04ac09107ca 0x68c40a81550faa) (w 0x874039821f0dba 0x1b0c36c867f0d96 0x1d9a09ac0b70d9a 0x7863ba872710a6)) (q (w 0xc240aa837d0919 0x87447e869c83d7 0xaac3b442078d1e 0x1d6c031821d06b6) (w 0x298416f81a3033a 0x82629a821f111e 0x78410481a70e39 0x11cc24881eb040e))))) (q (q (q (q (w 0xd425984b9096e 0x12dc11a813502d2 0x5a401a84b90966 0x1da20f0c095038a) (w 0x7ae3d0872907ea 0x81e38e88450ee9 0x12c20b9c1730a1d 0x12cc2bd81910a5a)) (q (w 0x7141af802d006a 0x11cc1848173012a 0xbc430f81e08413 0x12cc05b80910412) (w 0xc240b98011006a 0x714296409188e6 0x43c096867e83c3 0x39c47682531542))) (q (q (w 0x14540f0818f039a 0x36c1b081910962 0x15ec04880bb01c6 0xd425980b7046a) (w 0xd7c0088169005a 0x246239830902e6 0x24243ab81eb0ef1 0x18140c38206825b)) (q (w 0x1dd410c80730ad2 0x87438e873b0eb6 0x16e42728593025a 0xe0c096c9090256) (w 0x124423b82c31126 0xfc25984b90482 0x15ec0c884b10a2a 0x12dc0b4802d08e6)))) (q (q (q (w 0x1cc54e4173806a 0xb3436186cb026a 0x9042968383025a 0x21d404a412d8a2a) (w 0x11dc09681bd038a 0xfc25c84b30922 0x5a401684730962 0x9bc0738035096e)) (q (w 0x8d42bd819102e6 0x163456085b6825b 0x4b4347821d0d3a 0x644258851502d2) (w 0xb62bd8473005a 0x9cc096c0fd11c1 0x252016c235005a 0xa1c12d850d0572))) (q (q (w 0xa54071817712c2 0x8d42398091005a 0x4600880350966 0x502016c873090d) (w 0x107c0724035814a 0x1ed2048c3e507e2 0x3641b14095854e 0x108c3994135819e)) (q (w 0x15ac1f841698836 0x150c046802f0736 0x12f41a6835307aa 0x5ce0698abc811b) (w 0x1f3a0c3c3030c8d 0xb6c2d381f306da 0x63e4ae853305c2 0x71618c891f0ba1)))))) (q (q (q (q (q (w 0x51e46e836d028d 0x2da0f0c5e5016d 0x109453d41eb8d06 0x82608084f6840f) (w 0x5ca058c14d0161 0x137c281417381b6 0x84e19886f2841b 0x286a10cc4e10569)) (q (w 0x28c4079421b817e 0x8ae039855281e7 0x2aea11bc07311f5 0x17cc30e424f85ca) (w 0x63e4aa818e84df 0xa5213fc3010aad 0x6f44744287802a 0xbbc17880b2851f))) (q (q (w 0xad62638a2e8167 0x231a15bc3a30c19 0x279215cc389070e 0x87439442bb877e) (w 0x7dc0fd849a857b 0xd1c39e834483f7 0x1de446487a48583 0x1da216cc8950f2e)) (q (w 0x210c3d082d90f9a 0x284435e42d98e52 0xb341018735084e 0x10d44a843098dba) (w 0x1b74184894b0ffe 0x1e841c8871307c6 0x133c44a87971086 0x1ca416c85750b0e)))) (q (q (q (w 0x1c216cc72904f2 0x207c36e407184f6 0x1cc4c888608613 0x1da416c80710d3a) (w 0xc2c49987348617 0x1c434e8073043e 0x2ec3b482d90f1e 0x30c21386bc8617)) (q (w 0x117456a81fd0e6a 0x7f618580710d3a 0xb64038888d0d39 0xc220fec1fd0ed2) (w 0x114216cc2d9043e 0x7f416c87a115aa 0x294a0fec57708ba 0x15dc22e87a115aa))) (q (q (w 0x3bc36e41fd83fa 0xc2618f86dc81df 0x22ea0fec2d903f9 0xc3440442d984ea) (w 0xcbe0d386dc8617 0x18f2041c08309d9 0xd0e1c2833381f2 0x7321adc6fb0db9)) (q (w 0x1f5c434828d051e 0xa361f382390bba 0xe140f2879b0ca1 0xd0c389828d046a) (w 0xccc08f41e584fa 0x1fc03b8650823f 0x166c1f289fa80ef 0x240c0e687250476))))) (q (q (q (q (w 0x11cc389857b081a 0xd420c3c27f030e 0x9f62398a9f0606 0x47a1a8c1090b85) (w 0xd4406d8125139e 0xd461668a22823f 0x1ca408f813f0cf6 0x109c0f286dd0f0a)) (q (w 0x20a09fc0db0f0a 0x36c0908a13036e 0xa32041c1090b86 0x118a0dbc7d7026e) (w 0x6dc03b863310ee 0x1c4c04185c30242 0x47c09f80db0212 0xdd440080a480ef))) (q (q (w 0x50414784130132 0xa640f3813700da 0x187c48a88c51302 0xccc11a80f901fa) (w 0x4fc22e80db0686 0x47c03b81170232 0x10fc45b89f280ef 0x3fc52b4083862e)) (q (w 0x29611a87f08133 0x118421b88af08c9 0x7bc1c0851281fb 0x13fc4ab8a80822f) (w 0xbdc4af8348823f 0x282401888128243 0x95447340318ad6 0x63c23241378ae6)))) (q (q (q (w 0x7d424d413f855a 0x5060fd82df03e2 0x263a0c7c4b704f9 0x168c2f541b781a6) (w 0x79e44d835283cb 0xa5213ec5bb0529 0xa52066c17b019a 0x10220bdc0df01a2)) (q (w 0xca41a640df81be 0xa3e05d80dc851b 0x8f407d83eb0cd5 0x26409188cd052a) (w 0x8743d040998202 0x174029834e81f7 0x41408182948247 0xcce1598a8085ef))) (q (q (w 0x146029805104c9 0xcca029c4bd0145 0x76c12640a389de 0x23fa0edc2b11502) (w 0xac62b183e7020e 0x1dba199c0770d39 0x8743b54343843a 0xe0607b81108693)) (q (w 0xbea1c1c21d0ed9 0xbee4b3863f06e2 0x23021b8c5c91081 0x1e041ac4389818a) (w 0xe662eb83598422 0xb20c3c4b5030d 0x1cc44386bd083e 0x14fc0c387690a4e))))))) (q (q (q (q (q (q (w 0x12d4239839b1082 0x1c643948011088a 0x61e25a84a30d3a 0x19fa1cecacf0d99) (w 0x44222839f959e 0x221c20f86ae877f 0xc0c016875b00e6 0x105c2ce43e98e3a)) (q (w 0xfac1e0840507eb 0x7b45718981047a 0x7041df814b07d2 0x12244ad814d0076) (w 0x128c420853f090e 0x15cc29381870e32 0xe6c28a8011088a 0x1c720c3c4b508e6))) (q (q (w 0xdf44fa43bf93ee 0x12d423986b7061a 0x15cc44c829507d3 0x61c1b8440988e6) (w 0x128c34e418788ba 0x102e288895a86e3 0xefe38c83bf0eb5 0x14b40de85ad12b5)) (q (w 0x1c6448683e30426 0x84e23984b50022 0x61c06483bf0ee9 0x128c53582130022) (w 0x12d4239839b0ae6 0x61e0c389c7030e 0x260411e83eb0781 0x7b625a847303da)))) (q (q (q (w 0x5e2109c261080d 0x27d440781e90dc2 0xc3417b439b8022 0x1dcc2e4430d8736) (w 0x233c12e887302a6 0x12a4186839b1082 0x12d42b984a70662 0x22cc493415388e6)) (q (w 0x12244ad81ed037a 0x97600884b508e6 0x102c10281bd1165 0x9741bd89450b82) (w 0xc340a988410dea 0x12d423985730736 0x10220a9c1870022 0x7044598017113e))) (q (q (w 0x17042058017837a 0x210400884b508e6 0x1dac06485c8840b 0x8161bd820484bb) (w 0x1704102801712b5 0x128c420847304ba 0x26fa00bc011096a 0xfa40bc42058aaa)) (q (w 0x203c00889f503d2 0x3242e0876a83d3 0x7042ce840884bb 0xcd41af83650816) (w 0xc0c25a801108e6 0x23f433f430d83d2 0x129c0c8830c866b 0x9740f480170952))))) (q (q (q (q (w 0x11cc2b984a31082 0x1e1200bc011096a 0x54c00b419183fa 0x23f43674017830e) (w 0x26ba0f4c76b02a7 0xec0f68ae307ea 0x70428484870912 0x22e201dc473096a)) (q (w 0x734283823b102e 0x15cc27c803b12b6 0x11cc25a840d0022 0x7a40b886f9138e) (w 0x5c4e3819102e2 0x1ea200bc719030e 0x1d4c222403b928e 0x252c06780b282e3))) (q (q (w 0x36440440cf87c6 0x5c2dd80cf0072 0xca01cc3e31176 0x23f4368403381b6) (w 0xe406cc76d019f 0x61e00b827b016e 0x5c0c3810101b1 0x36600b89ed0d26)) (q (w 0x13c415382050491 0x70656786c2830f 0x153439041ed93fa 0x7b6131801703da) (w 0x24f2083c6e1020d 0x976148889d1142 0x218418786e10561 0x161c12e81e301c6)))) (q (q (q (w 0x4242cf8573095e 0x98c00b82751176 0x111206cc42701b2 0x7f206cc0d903da) (w 0x36606c81ed884a 0x1c9a158c8fd0db1 0x2b1a186c2a706f2 0xc340fe430f854e)) (q (w 0xc363c68445084a 0x38c430810711fd 0x161c12e8033052a 0x273421384af0b0a) (w 0x9d445d80b70ae6 0x98c00b80d9061a 0x36610e81368067 0x35c47f81010eea))) (q (q (w 0x9d411a812d019a 0x2212066c69b0ae6 0x127413a88bd1176 0x33606687270f06) (w 0x1e34083c2a706f1 0xcc06684450e4e 0x98c10e825d8f42 0xbdc13e430d802e)) (q (w 0xe6080803884fb 0x1c9c1b2c1070f41 0x5c131825c86f7 0xe605b803884bb) (w 0x1a6c039888714f1 0x97445d87670072 0xcc06684450e4e 0xc343ba801704c6)))))) (q (q (q (q (q (w 0x9f411e85cc84bb 0x265436c430d85ee 0x10441d089a28737 0xcac322886b1186) (w 0x10bc1b243bf87c6 0x1d9c03988870d72 0x1ae21b2c78d077e 0x252c03980d1110e)) (q (w 0xbdc13e87bf0ece 0xdea1b2c3e306ca 0x1a6c1b28775107a 0x334222825d04f6) (w 0x98c00b878d0e4e 0x246c3b440cd8066 0x1db212ec54d0f1e 0x974064875b1236))) (q (q (w 0x9d413d80cd088a 0x32434e425d802e 0xd96349868f13fa 0x9ec066801704ba) (w 0x1ca212ec275088a 0x1c7441e837b93a6 0x5c12e87210d0a 0x111413d80cd04c6)) (q (w 0xf44193425d84ea 0x17c334841f0e66 0x30c352842d1022 0x266c07e4327854e) (w 0x1ca40c380c5064e 0x1c84342871d107a 0x98c00b87230e2e 0x9d4222827b019a)))) (q (q (q (w 0x68a0c3c25d0982 0x1e7407e85db00c6 0x2fc062821f107a 0x3f622289fd02ba) (w 0x3f43bc842f0e5d 0x9d4222827b13fa 0x20f42a6878e81fb 0x9d422280fd0eda)) (q (w 0x27f441e875681fb 0xc9e22287430e76 0x107c2168ab10e49 0x454384867b00be) (w 0x13043c787fb001a 0x153413a8445107a 0x17ba1dfc275088a 0x43c16f88f71436))) (q (q (w 0x1fec1518acd043e 0x1db408a806300d2 0xc9c07e83bf10de 0x11140668263002e) (w 0xd940c3825d04ea 0x9ec0668017030e 0x1a7207ec275088a 0x1bb434989fd0fb6)) (q (w 0x9d422280fd08ce 0x1a1406680170d26 0x1a7426e826304f6 0x5c342869313fa) (w 0x111413d80cd04c6 0xe84255418784ea 0x100413e8261002a 0x1b4212ec8a3080e))))) (q (q (q (q (w 0x111415287fb0ea6 0x130441f86ac84c3 0x10ac552833104ba 0x5c2b98261083a) (w 0x3f41f18275019a 0x226c42d86ac84bb 0x97405d80c31012 0x9d422280cd016e)) (q (w 0x98c4db818701fa 0x2de2178275088a 0x9763af89fd0ed1 0xee4130c36f0fd5) (w 0x15cc1f18a1f04ba 0x9d422280cd002e 0xcc2e4818701fa 0xdec39040fd816e))) (q (q (w 0x9d422280b701fa 0x2de0668263002e 0x111207ec5c90fa1 0x1b842d7885f1332) (w 0x1f4448786a5061a 0x98c07e83e3085e 0xe207ec0b70066 0x286442c4187816e)) (q (w 0x15cc1f182bf04fb 0x5cc43043278066 0xd9437e844486cb 0xdbe34984f10dc2) (w 0x10bc1b281710cf9 0xbdc1b7869d0dc2 0x5c1938101020a 0x61c33f80fd019a)))) (q (q (q (w 0x61e24e844482e3 0x136a130c3e304c1 0x1d4c35643658dc2 0xdbe365825d085e) (w 0x11141b783b904c1 0x5c4066857306ca 0x2dc45d832705ee 0x97207ec0fd002e)) (q (w 0x1b320b8c75b043a 0x10bc357425d8e9a 0x3e403f81e284c3 0x4f440c812513c6) (w 0x20fc0b8407f81aa 0x22ec066801701fa 0x87438e40f9816e 0x1c8406680fd06f6))) (q (q (w 0x3e6131801701f2 0x4da092c0d90e39 0x1a3c4688a7f0b5e 0x49406c8235093a) (w 0x2dc07e80f9088a 0x2de0198263002e 0x3660f4821d0f09 0xd9418640f98ed6)) (q (w 0x3f607c83e3121e 0x1dac10e89fd0321 0x3f4222871f0072 0x5c13180cd0ef6) (w 0x1c7a01cc0b70066 0x98c07e844513fa 0x5c05b877b019a 0x139c35841258066)))))))) (q (q (q (q (q (q (q (w 0x1a440928785085e 0x1dec07e84450072 0xcc05b871f002e 0x119c376403984c6) (w 0x3243b584450ff6 0x281c22289fd0f0a 0x9d422289fd0f0a 0x1dec38f803904f6)) (q (w 0x98c01980cd016e 0x41c56a4033802e 0x1dec3e58531121a 0xe601984bb002e) (w 0x1dac10e81530321 0x9e448040398072 0x1c7c340819103d2 0xffa01cc0330072))) (q (q (w 0xcc01c84450976 0xcc25d8573145a 0x2de1538a408073 0x2fc2eb805914d1) (w 0xe4c42a80b7018a 0x15cc0d28212816f 0x12c2f340cd8072 0xca07ec073108e)) (q (w 0x25e410c4125944e 0x5740a583930626 0x4de222858d0422 0x2234054887b06b1) (w 0x21543a187890226 0x5c60398445026e 0x69629383310955 0xcc0f4c4bb0945)))) (q (q (q (w 0x111456786ca8427 0x1d6c4878275061b 0x3f2189c0330976 0x45405f80c51072) (w 0x1b4407ec07302ba 0x124424e8445159e 0x1112193c039002e 0xc9c48782750382)) (q (w 0x201a0e0c0330976 0x12ec0e0890f073e 0x61a0e0c3130066 0x1db4347871d01fa) (w 0xe400b84910382 0x95401941c18626 0x98c0f481c084ab 0x34432841c18066))) (q (q (w 0x113c0d287151296 0x1af448783e3019a 0x12740398445110e 0x84c34e80170976) (w 0x4942df87690ef2 0x1ca2066c0390066 0x7043bc80cd13de 0xcc09285bf0976)) (q (w 0xe40198565019b 0x223406285e68383 0x9d4222815d0436 0x1ca4039885504aa) (w 0x1d5c3b483710382 0x12ec00b84910f1e 0x33401981250b7e 0x1c8c05b872083d3))))) (q (q (q (q (w 0x5c40e087170b1a 0xcc29880170922 0xe4066824103d2 0x12ec251867e816f) (w 0x2dc0f48acf0066 0x70409b871a816f 0x124412080b70ebe 0xcc01c8531002e)) (q (w 0x111200bc1e9019a 0x12ec2b980171036 0x2de16c80178066 0x113c029889b0119) (w 0x49401c83f30656 0x12ec2c382790946 0x1de2029c5730066 0x111409285bf073a))) (q (q (w 0x5c0298033016e 0x1a7200bc0390f66 0x168c2eb4033873e 0x14e06d84448073) (w 0xf341e2800713e1 0x2de00a8a9a811b 0x33600f801b050d 0x2da06dc0e10889)) (q (w 0x10ac06640b78036 0xf3406640e1883a 0x13c0f888a6824b 0x5c613c89cc826f) (w 0x80c3268a8b0521 0x1d9c00b87610e22 0x9e44e681fd1086 0x9e44e681fd061a)))) (q (q (q (w 0x245422241c18f9a 0x80e192835483d3 0x21f2099c43d0265 0x8e42224213854e) (w 0x95610e879c8473 0x1d92131c0c30459 0x75c17089bf03a2 0xab439242758546)) (q (w 0x94c0d842878f86 0x5ac2224253835a 0x96612c844482d7 0x1112136c26d0889) (w 0x96c222425784ae 0x34e069844484b7 0x111206bc0d70889 0x5b422240e381c6))) (q (q (w 0x9c6138844482db 0x1112139c2730889 0x5bc2224235846a 0x5de0bb844482df) (w 0x5e2141c2410505 0x9040be41798482 0xa4642f844482fb 0x111216cc8d70889)) (q (w 0x23fc222430d8dee 0xc9647784448627 0x1112193c3850889 0x90450443318f6e) (w 0xd964d5844486ab 0x11121b7c8330889 0x1eac22243718f8a 0xe16120869886f7)))))) (q (q (q (q (q (w 0x1112183c3070889 0x1954222439f92c2 0x32612080c8877f 0x11121e0c2411521) (w 0x77422243cd91a2 0xf463eb844483bb 0x242008c0110889 0x5cc22240918482)) (q (w 0x39612080e482e7 0x1112149c2930889 0x29422243e991d6 0x1de03b8444814b) (w 0xc20c7c241031d 0x272c22240318482 0xcce199844487eb 0x11121ffc45f0889))) (q (q (w 0x90430341b7836e 0x94e12984448483 0xb3e2258453059d 0x1bfa092c3c50249) (w 0x15f456f416182c2 0xa1c2d243c587c6 0x109c1e287250b1a 0xa1e212841b0846)) (q (w 0x2021e2c21d0db9 0x440c34081874a 0x141c26484868803 0x9843bc43018602) (w 0x123a203c2a7054a 0xd5a204c4d102de 0x1b32205c4c9157e 0x1de43ba87af059a)))) (q (q (q (w 0x1dbc53f85c10b8a 0x1b32206c777002e 0xe443ad441393c2 0xe463bb85770502) (w 0x1dd220bc4710eed 0x1c643b6841713a6 0xef41c844178eee 0x1dd400b876f0a2e)) (q (w 0x1ddc20b87790d02 0x1abc3a986cc8723 0x1dd41c8866f00fe 0xa0420b87790d02) (w 0x8243e943918eee 0x35e11a80d707fe 0x35c19382090625 0x1ddc14085770722))) (q (q (w 0x82636d877681af 0x1dd406b89a90e39 0x1aba06bc7790412 0x21fc39642098ff2) (w 0x35e06b840d0ed6 0x1b321c8c5171489 0x8d412b40d781ae 0xffe2d88510877b)) (q (w 0x14c1de829904b9 0x35606a8a14877b 0x5d424681ef0079 0x1c7404a82bc807b) (w 0x1e5c2ac894082eb 0x5543c5824710ce 0x87440e8511091a 0x20ac10641ef88ee))))) (q (q (q (q (w 0x156447a82cb06da 0xb743da8a450256 0x1dd428b8495043e 0x7be23b81ef0ede) (w 0xa9c38484270f09 0x7bc203821d103a 0x2543d1417582ea 0xcec0ba41ef8d76)) (q (w 0xd7c18884c907ba 0x4d4177856b007a 0xd3c1ab84b70652 0x295436f8aad0606) (w 0x96a0bac1eb07c6 0x5d40bb839f07fe 0xca409a82ef007a 0xd3c2b5856f06be))) (q (q (w 0x7ac36f83570992 0xa4a01ec30314aa 0xf419c81230ac6 0xd3c1ab84b707c6) (w 0x29540f586df0606 0x5e40ef80348247 0x108c1be811d091a 0x16c43183ef085a)) (q (w 0x12dc1f1833900ae 0x1b7c181834f06ae 0x2dc091837f03d6 0x15ac52a83e5007a) (w 0xdd42194035955a 0x15e1ca8014807b 0x23c202dc2bb0db9 0x1df43c186710442)))) (q (q (q (w 0x63c232811d8e3e 0x2dc1e383c9072a 0xd404683a506ea 0x48e52a83e503d6) (w 0x92439585590331 0x1ac43bf82b3055e 0x4d638f877d0f06 0x56c2ac81990009)) (q (w 0x56e126824902ae 0xd4c1bb8395016d 0x15ac18184d10f7a 0x29540f586df07ca) (w 0x20dc02b4175806a 0x15e2b5835306aa 0x1abc33782210e9d 0xf8c10e871d0eea))) (q (q (w 0x132407083c9085e 0x1b7c181812300ae 0x29541f281eb006a 0x1f8c08e405782ea) (w 0x9cc1de411d874a 0xd4c25b811d0247 0x2dc1e383c9072a 0x2340ba805706ea)) (q (w 0xf941f186df006a 0xd652a830303d6 0x1c743ba840702b5 0xf6c036821d0686) (w 0x15e1d2837508d6 0x19ea046c2130ef1 0x47610987a113b6 0x47409ac1350f09))))))) (q (q (q (q (q (q (w 0x15c1a7832901c2 0x21240664057807e 0xc0c20d8423000e 0xfdc52a829500f6) (w 0xf244244007806a 0x110410986dc819b 0x384046813508c2 0x4240a48057019a)) (q (w 0xfe03d803f0176 0xf202bc4b71465 0x100c1a780e10822 0x1ec07f832d0406) (w 0x7ac03c803f011b 0x1ec02b8a1505b2 0x295414a8007011a 0xc0c01a80d507ee))) (q (q (w 0xd3403d82ee800f 0x1bac358403f86ae 0x6c20e846515b2 0x35419d847700f6) (w 0xdd41d28a150176 0x132401f83c707a6 0x1c0f58a5507ee 0x15e181803505b2)) (q (w 0xd4c219808b0709 0x15c177836705e6 0x132401f837507a6 0xb6406a83f7000e) (w 0xc0c0f58a55006a 0x280c282802c800f 0x221c348402d8866 0xe941e984650d62)))) (q (q (q (w 0xc0c1a9834d00be 0x27ea01ac4c9000e 0x105450a80b10af6 0x2a7c13f843307ca) (w 0xfcc10e806d0672 0x1a7a01fc45d006a 0x2ec1094057932a 0x10ac20e802c80f3)) (q (w 0x1a7203dca4b0992 0x2ec03c807b1006 0x1324003830301ba 0x200c347407988ba) (w 0xc0c01f80790a36 0xd2201fc4c9000e 0x5542e74079884a 0x1b419c8a9f011b))) (q (q (w 0x1c3c286b10d22 0x1b601f8079006a 0xbbc51b80bb0f8d 0xd4036873903d6) (w 0xbc0188a148163 0x2b4a018c303010a 0x2c451b869d0176 0x1b439c803105de)) (q (w 0x1c18181eb00f2 0xd601f80350992 0x20142b080a3090d 0x234465406d8606) (w 0xf0403684110866 0x1e1406e84c90062 0x1c34886b100f6 0x23601f8035050e))))) (q (q (q (q (w 0x1b606e80af00d9 0xd9c01b80a3091d 0xd5c01e841100da 0x1ec3c286b1011a) (w 0xfc01a80dd050e 0xd6264830303d6 0x1f418087390865 0x285451c82410ad6)) (q (w 0xd400780e50122 0x3e26480070606 0xd5417883c70e61 0xc0c0f583e7016e) (w 0xf1c14640358992 0x200c34540378036 0x285405d80d10cc2 0xdc2138007006a))) (q (q (w 0x1324007842d083e 0xc420540358606 0xc0c007841f006a 0xc1c1b1400f8992) (w 0x107c2b580b7006e 0x7ac06d842d142a 0xc0c00781dd0992 0xd341e9802c8063)) (q (w 0x7ac177836106c6 0xc0c00781dd0992 0xf3c1d4402d8062 0x15ac1984031806e) (w 0xc40164035860e 0x132400780350606 0xc62328690805b 0x1194338800d0e3d)))) (q (q (q (w 0x106c00383a50062 0xea41ea8a150176 0x7ac264803506ce 0xf94181800f03ba) (w 0x1514129400d805a 0x15402e800d0812 0x7ac01a83670752 0xb41f28a1503ba)) (q (w 0x3618184c9001e 0x17c1d281150061 0x106c003800d06a6 0xea41f28a150176) (w 0x7ac01a802d06ce 0xc0c264800f03ba 0x364ca86cc800f 0xa52007c43f0fdd))) (q (q (w 0x1c06e836501a6 0x1682018c5f7005b 0x1094394872d086a 0xada01ac6c307c6) (w 0x20544ae811303e6 0x1c8c05e8533134e 0x1c6c01a86850e2e 0xde2128729050e)) (q (w 0x43c01b84270d49 0x188c01a868501ce 0xd422c8168806b 0x1c7412882bc806b) (w 0xe1c2304035806a 0x16942c78465027e 0xd44ca871e806f 0x13c45340358d86)))))) (q (q (q (q (q (w 0xfe14d822e807b 0x282027c1d305b5 0xcda02ac3ab03e2 0x2ec12d405d802e) (w 0x13cc2ed89b480db 0x9e240847f004e 0x99a03dc3b10731 0xb2c3e0408d8516)) (q (w 0x1ebc46c8a730256 0x2462c6884f0a2e 0xe32050c3350d39 0x28e15c8521089a) (w 0x2012050c21d0141 0x95c2be843504be 0x28406d868f0f4e 0xab4153867d046a))) (q (q (w 0x163416185a50532 0x2de1bd80348163 0x17ba066c9a70cf9 0x221c13040d1809a) (w 0x61c3ad80d580e6 0x10943b584c709a6 0x3962bf80d70d1e 0x39607285bf14f9)) (q (w 0x39607286810069 0x3943ba87550069 0x1dbc209877481ff 0xc03a411d802e) (w 0x39408e407581ee 0x3940b8876a81cb 0x6cc01a40e581fe 0x4760b7803481ff)))) (q (q (q (w 0x4b209ac92d0069 0x244401a412d846a 0x6bc01a413f8382 0x5a61c7821882b7) (w 0x23d429d836d0419 0x220c45582cb05aa 0x7cc002416f8a2e 0xb8402182db04c6)) (q (w 0x30c1528115021e 0x5d61dc85f082e3 0xbc18681890119 0x9c411a832703d2) (w 0x9cc189402f82da 0x5e610e86ae811b 0x63e27e885d12d9 0xdc20ccc4250db9))) (q (q (w 0x100401a802f05ee 0x220a0d7c57d07e6 0x294136817f0586 0x14c4360802f05ee) (w 0xbdc13641b38afa 0xa6416f81e90586 0x6cc01a888f043e 0x1b0411a81af0da6)) (q (w 0x5ba0d7c57d0a62 0xb7c142819d03b2 0x5dc036416f843e 0x297407382f7021e) (w 0xb7c161816f02fe 0x1004369888f0532 0x9c401a821f030e 0xfcc0cc86cf035e))))) (q (q (q (q (w 0x1b629886dd046a 0x1b74036821d0d99 0x223400386ca80db 0x11b4454416f830e) (w 0xc6c4b1866510ae 0x1c365880d0bde 0x10bc34f8319017a 0x61c20085050da6)) (q (w 0x87436384250d9e 0x8740b74177806a 0x1b6401a81771052 0x732036c6dd00da) (w 0xdec0b58475047e 0xc941b8830d0522 0xbc364810307d6 0x15f4036827105ae))) (q (q (w 0x1b74360821d0d9a 0x70c169402f846a 0x2234060823680db 0x5ae49c87368183) (w 0x5be17684830dd1 0xbb40b784250e25 0x10e44b985d482df 0x5de28089170c9e)) (q (w 0x1b020ccc57d1499 0x5bc34582ed132a 0x1cc4438a7682df 0xfcc212868b030e) (w 0x6760b781e10abe 0x20b4141857d00d9 0x1a2c0c3819d0de2 0x72414a83f3084a)))) (q (q (q (w 0x78401a855f0212 0x87432e419d82de 0x676328819d035f 0x6b4107819905bd) (w 0x43c08a80e700be 0x66405d88088333 0x5340a8829509ae 0x5da0ccc16f029e)) (q (w 0xd04232417783ae 0x25a4544817708fa 0x12fc32f846f052e 0x199c02f8229035a) (w 0x78c14a89a1022a 0x1094345814f029a 0x6740cc86410c9a 0x5bc0f0864b05c6))) (q (q (w 0x9620a7c55f0ca2 0x2ec53b80c304e2 0x6740a68151029e 0x194456e86510abe) (w 0x19440d780b3029b 0x19443f98206829f 0x43a0a8c14d06c6 0xbbc40480bb1326)) (q (w 0x1a2c0a6814f0cc2 0x1974328816f084a 0x135c01a414d82a2 0xa943a98a98829f) (w 0x4961e9812482a3 0x1b12096c2730259 0x9ec03f4177800e 0x1b60e4806c80ff))))))))) (q (q (q (q (q (q (q (q (w 0x115a0ccc2a7077d 0xb9431d419d83d6 0x1560fa8054835b 0x159a051c31d0145) (w 0xa0401a41af88de 0xd20e0c5890367 0x133c01a41c389aa 0x74e26c80348393)) (q (w 0xd20efc4cb0069 0x134401a41e18972 0x7c625f803483d7 0xd20f9c4c50069) (w 0x8a401a41f584f2 0x84e11380348407 0xd2043c0870069 0x22c01a40898112))) (q (q (w 0x1f603e80348117 0xd20b6c16d0069 0x9c401a421984ee 0x6260c480348443) (w 0xd20c6c18d0069 0x62c01a4085810a 0x6ae0d580348317 0xd20d4c1a90069)) (q (w 0x6540c940358362 0x6560ca82828327 0x12b20d8c11d0915 0x22c1a94227831a) (w 0x5bc21d88088453 0x19841a9805f046f 0x5bc326814f0452 0x23a114c2ef052a)))) (q (q (q (w 0x8a419d809b0166 0x22c0a78352811f 0x26e0ef848a8117 0x28820a7c1090abd) (w 0x121c0aa84ef040a 0x5bc14a81df0136 0x197204dc14d05e6 0x1972102c5790fc6)) (q (w 0x14540a585b70d46 0xbbc1798205094e 0x3fa0a5c14d0b1a 0x19740be8219011e) (w 0x14bc35f81bd0426 0xd8c32582950a2a 0x171c2a3408f8cbe 0x167c14a814b011e))) (q (q (w 0xf6404d814d0afe 0xcec1b1845d06c2 0x1972047c6670776 0x197c10c89e711e6) (w 0x153a07fc33b029a 0x52c1d280a7022e 0x21c3fc8021027a 0x3fc0f8808f0406)) (q (w 0x26c2bf859f052a 0x892043c14d08ba 0x3cc30a83b30126 0x9d4308860d0baa) (w 0x269c16482c505c2 0x31c059865d0d92 0x192c0f1864105c6 0x109c01082b30136))))) (q (q (q (q (w 0x1934043868b029a 0x53c0b782ef0116 0xde40a64021852a 0x1e2c0aa874a810f) (w 0x5bc15380870c96 0x86010814d05e6 0x21e11a82730799 0x4242af82f107e1)) (q (w 0x860b7802100a6 0x89a045c1df0361 0x2894546408f8af6 0x167c0b7857704f6) (w 0x157c1b3836105e2 0x1c3c0a682950212 0x2540a640218042 0x26e143864c8127))) (q (q (w 0x29e21a872d0d91 0x2ce01082370cc1 0x15f4110806d0b15 0x198405980730126) (w 0x26c0a680a70042 0x1a2c4ca86c880db 0x6fc177406d80da 0x167c1798221011e)) (q (w 0xa540f88093029a 0xd740e387b0811f 0x26e40418a970786 0x18d41158221068e) (w 0x190417183171366 0x197c237809303c6 0x5340108661011e 0x26ea041c06d0cba)))) (q (q (q (w 0x9408a409b835a 0x84330809302ca 0x18fc17d86e6814f 0x188404d8001014e) (w 0xb8c30d860f0bfe 0x47c04180930c82 0x28c2c6818f08de 0x19740a6808f0cbe)) (q (w 0x20e010866100da 0x148c3d386ef0511 0xf7c3d684470aba 0x19042c6811f0106) (w 0x23c32f846f0126 0x19740a680210cc2 0x1bbc119408380da 0x63c30d87c107be))) (q (q (w 0x18442c6846f0146 0xda4177408f8376 0x26e14a816f09d6 0x1a2c21f81450a49) (w 0x197c2bd89030136 0xe4c309865b011e 0xb8c32682110a66 0xbcc14a81e30c82)) (q (w 0x197401086610126 0x5342c6808300da 0x152401c8610811f 0x3ac10885330726) (w 0xb8c48f888d0226 0x1634036865d0c82 0x20c0478073029a 0xe624880210cc2)))))) (q (q (q (q (q (w 0x1a840518a97151d 0xe432f846f0306 0xb8c04780730242 0x53401086610c82) (w 0x192c041806d0cba 0x223454a81128073 0xdac039824f123e 0x197c18b8ab9068e)) (q (w 0x1cc23b82e30022 0xe404580070c9a 0xa540b782f30126 0x1b432e80210cc2) (w 0xa944ba81708043 0x1d5c3ce80398186 0x20e4b1810c80db 0x1a72045c6290581))) (q (q (w 0x2b34167408f843a 0x16343d788d914e6 0x26e15181ca8127 0x11e023804d0221) (w 0x1361b281dd0d15 0x11d411e84690169 0x226c202868b114a 0x1be418282ff15c6)) (q (w 0x29e1f185f70afa 0x6cc059c1d30b0d 0x3ce1528880818f 0x3fe0f9832b03cd) (w 0x1962026c0a70099 0x4c43f4843502fe 0x72425140a78a2e 0x17dc016804c8213)))) (q (q (q (w 0x7d4059402d87c6 0x41450e8a2a809b 0x43620e83e30aea 0x64a08bc3e313bd) (w 0x40c38382690402 0x6240e6411f847a 0x3661f980d88243 0xd2098c11d06dd)) (q (w 0x8ba01ac18d03e2 0xe2c1fc41458542 0x34c010414b87f6 0x53e0e18a5e829b) (w 0x2cc3c1870b0eb9 0x5c3be8577029e 0x99c0ff81aa8167 0xb2c2918908829f))) (q (q (w 0x5be2bb804c82cb 0x82059c1f50165 0x5600f801b002a 0xf2c20d801b8846) (w 0x23dc2eb899c803f 0x62c08280a482e3 0x1b435e40a58442 0x10a435a406d8d3a)) (q (w 0x60e3f083bc82fb 0x17ba0c9c17f11c9 0x28f433e41ad92c6 0xaac44741b18d3a) (w 0x1be03783d68367 0x1ac2eb87810009 0x43c08a80ed01d2 0x3a40b841bb845a))))) (q (q (q (q (w 0x3b4035822d021e 0x52074c10f022a 0xab401b4171883a 0x4c00c8020806f) (w 0x17c0d44013803a 0x5b44a94019841e 0x8d40db831304b2 0x1a6a00ec0a50442)) (q (w 0x208c2a441a98362 0x8c14281d903ee 0x223c3ef8a6105be 0xe42011c88d043e) (w 0x10c400a41b18772 0x73c11d8120837b 0x19fa090c26904ca 0x15f402641bf8202))) (q (q (w 0x7360fa890e8397 0x12c24c41cf8392 0x7360e181cc83b3 0x4c161812100b1) (w 0x776025807a8243 0x29a0f1c4290ef9 0x1a4a053c10104f6 0xc6c1c4417582ea)) (q (w 0x107c00a41e7862a 0x30c0a84015885a 0x7de009830c82a3 0x7fa05ac0130169) (w 0x4c44d41ff8026 0x3fe00980fe8403 0x682009c013029d 0x16020a7c18100aa)))) (q (q (q (w 0x54435c41a18392 0x20fc3a883f3085e 0x17240fa87d08393 0x7260f781c908ba) (w 0xf8c07081bf1431 0x1a6c4f081ef0aea 0x7bc00b81c90d2a 0x1a740d081748407)) (q (w 0x1a5434d82030b92 0x7bc2ba80170392 0x2134452417588ba 0x16441f841c98aea) (w 0x72407381110176 0xe6c1f183b900e6 0x5c0d886948393 0x7bc0ba81c90d36))) (q (q (w 0x5d42178aae82eb 0x1d7c2e481a08363 0x15d40d8876913da 0x5d43b381ef08ba) (w 0x87c40f86ca8343 0x5d60ba81a10ece 0x3ca09ac1f50269 0x16a435885710186)) (q (w 0x10940fa87d1085e 0x15d400b81cf08ea 0x7bc212869107c6 0x2540c840f382ea) (w 0x7bc0ba80f30343 0x6c621287e681e7 0x68200dc4590035 0x3cc0f781750362))))))) (q (q (q (q (q (q (w 0x286407085c881e7 0x15d41f1810114fe 0x109404a81fc82eb 0x3ce0f780f302ea) (w 0x67405a83970415 0x2d6215841d01c2 0x38607981cb03dd 0x261c26680b50b91)) (q (w 0x1b7205ac45d0aea 0x25436884e71552 0x207c33f821f103e 0x2b2205ac21f016a) (w 0xc3c3d04175885e 0x3cc07080b502ea 0xa1c31b40b583de 0x38607980e1016a))) (q (q (w 0x3cc07082870f05 0x15d406340b5816a 0x31c00b8794818f 0x7bc07980b5014e) (w 0x4f41a88678814f 0x26436c87530d72 0x2d405380c704f6 0x1b7204cc1ef01e6)) (q (w 0x2d604a80a7932a 0x45c073880d155d 0x15d400b810d085e 0x7bc22e8099039a) (w 0x109434340b5816a 0x1cc0d08887018f 0x10940d040e183de 0x2640e680e10eba)))) (q (q (q (w 0x45a05ac0b503de 0x19f40868753037e 0x2d42ba8017085e 0x1c0a070c45d03de) (w 0x38401940f39432 0x2b4434e4033816a 0xcc3488425084e 0xfb422d4033816a)) (q (w 0x8415f8a19047a 0x1d4c35e80df12a6 0x17dc22e85750dba 0x1c23a809507c6) (w 0x68205ac82d002e 0x26401980b5105a 0x9f4528403383de 0x4042ba80b587c6))) (q (q (w 0x46408d80f281c3 0xad42e2801f144a 0x3841f1857500ba 0x7c26984a2803f) (w 0x7e0f780990066 0xc5c28b81930e01 0x6340f084a88067 0x2acc446405d88e6)) (q (w 0x118c54b83af06ba 0x266099843f10aa 0x38636983b913c9 0x1df2007c1f5001d) (w 0x1e0c3ae80f38e16 0x1ecc1048778821b 0x1ecc0724117803e 0x39408681ef003e))))) (q (q (q (q (w 0x45c0f78017003e 0x1dac00b80f2821b 0x7c08687830eba 0x3d40b740f383de) (w 0x43607981ef1276 0x5ba08bc1d30381 0x1ae407981ef0336 0x35c34740f3821a)) (q (w 0x4362bb813481af 0xa944f6888f0eda 0x3940c8801f03de 0x46622e81ef003e) (w 0x64444781f51399 0x46e0f782a508ba 0x434099c8650f0d 0x223c0fa8033002e))) (q (q (w 0x46608c81ef054a 0x24fc0b081371285 0x514086875f117e 0x5c3b087630186) (w 0x46c2a681ef0232 0x7c3cf87748233 0x4ca08cc0f30232 0x5c34a80170212)) (q (w 0x33a099c2a503de 0x4cc18b810d1286 0x33e00f80d703de 0x1a3409f81090ebd) (w 0x33e15281ef019e 0x33a084c8fd0da5 0x464079811b01ea 0xac403881ee819f)))) (q (q (q (w 0x46406b80cf0d36 0x132038c0f3003e 0xa940f78577111e 0x10940c8404d80e2) (w 0x3cc0f681ee80e3 0x1341588774819f 0x1a7a026c01f019e 0x1ad435c87af059a)) (q (w 0x7bc02680cf002e 0x33e0728778809b 0x38206bc8530da5 0x5bc3b040e1802e) (w 0x5c3be801701c2 0x38400780b281c3 0x3e00f81ef019e 0x7c067835b01c1))) (q (q (w 0x7bc00781910ed2 0x7bc00f80cf01de 0x164c30d40b3801e 0x3960b781ee81c3) (w 0x5ec23283a50751 0x2ca079c30302ee 0x172408b40b381ca 0x20943b440e58d3a)) (q (w 0x3c36e844101ca 0x7bc06780b301f2 0x10bc026400f803e 0x39626680f28167) (w 0x86c0d18063004d 0x3943c7846f02ba 0x1d5c10f804d085a 0x5c3cb8a830ed2)))))) (q (q (q (q (q (w 0x2cc0f7801f019e 0x10bc0c8400f801e 0x3e026800f03de 0x33c03f805b0cf5) (w 0x2cc34e81ef003e 0x7c026800f01f2 0x3c21787a0801f 0x10a4026400f809a)) (q (w 0x3e00781ef03fa 0x136042807d0041 0x33a007c095001d 0x16e00f81ef073a) (w 0x70c2bb81f50b05 0x1fe0f7800f00fb 0x175c073812113e5 0x10fc42a80bf018a))) (q (q (w 0x1da418b830907fa 0x1e743ab843f02de 0x16fc00b81910f2e 0x15dc02d800f00fe) (w 0x16a042c1ef03ea 0x17140a980b38f66 0x7bc02d800f00fe 0x16c06b807f810a)) (q (w 0x1e5a042c1ef002e 0x2143b0834b0212 0x7bc2bb800f002e 0x25c404c401780b6) (w 0x1ea042c43f140a 0x1fc40680eb01e2 0xb9455c407b80b6 0x114204cc07f00b6)))) (q (q (q (w 0x1dfc3dc87890b8a 0xc5c042809900f6 0x7bc2bb807f001e 0x1d7200bc01700b6) (w 0x3c1a5805b884a 0x2cc00b81ef0aee 0x131c516875c80f7 0x17145294085800e)) (q (w 0x216042875f0ef6 0x5c042810700fd 0x1ec0c8800f0aee 0x22a00bc1ef0166) (w 0x1c349407b838e 0x171403e407f8d1a 0x7bc00f80f9001e 0x3e403881ee80fb))) (q (q (w 0xde43494071803e 0xa9c2bb8581098e 0x7bc00b800f0b8a 0x3c2e2807114fe) (w 0x2cc07c807d03de 0x15ec02e400f803e 0x7e41f839a802f 0x31405f87050c19)) (q (w 0x3a404d829b042a 0x1c6166874d103e 0x1e0c39f877f0d9e 0x265433f401f803e) (w 0x7c042c69100fb 0x22340618686803f 0x2661a187968117 0x1b7204dc1790d79))))) (q (q (q (q (w 0x1c600f842500e2 0x1c4059c4250ead 0x1a7a00fcacd003e 0x25400f4071884e) (w 0x1940358004803f 0xf424b4005822a 0x42c03d403d892a 0x1e8401c8a7880f7)) (q (w 0xc3c00f87510f32 0x1540dd401f803e 0x7ec48440cf903e 0x51c0ed88210f9e) (w 0x51418b80a3152e 0x19f43a9867e81af 0x25400f869d085e 0x1e5c0a8817c803f))) (q (q (w 0x3a64ca86d281cb 0x3441a240f18efa 0x292455240d18226 0x7c40c681a50afa) (w 0x29c3c240f181e2 0x1daa078c01f01e2 0x3c607880f3801a 0x3c4212842700d9)) (q (w 0x3c621486ae80db 0x1b407ac21d065d 0x2fc17e80d080db 0xec454481078c4e) (w 0x5ac4ca8359111a 0x11dc3c880730676 0x57410d81dc8213 0x5ac0848787112e)))) (q (q (q (w 0x4263c8806d0676 0x5ac08480e50ef9 0x237a072c06d0676 0x67c42b817f0622) (w 0x18ac33b815505ea 0x41a084c0730a0a 0x22341d88a8901fa 0xcec0b5899506b2)) (q (w 0x7c0848acb00e6 0x354072806d0116 0x52045c42500da 0x1af43cb801f09f2) (w 0x1b404587790c4a 0x5407e878e802b 0x222200ac08b00da 0x2540368015043a))) (q (q (w 0x22ac49082de802b 0x185c0b3822508de 0x183430488a70bfa 0x22e02a898a80db) (w 0xa6c11880ad00d9 0x2b344ca80050bde 0x194116810f1342 0x16045811500d6)) (q (w 0x1014453843512e5 0x1cec2be849907c6 0x22c00282e705d6 0x45411680e700ca) (w 0x1b72002cacd021e 0x7c29880051052 0x5456680cf002a 0x1b6059873e80d7)))))))) (q (q (q (q (q (q (w 0x7c298800500d6 0x189c17e4005802a 0x16454480d1013a 0xb8416d806f058e) (w 0x265404580bf018a 0x6bc160406b959a 0x189c2eb83a30636 0xa6c3c080b38c1a)) (q (w 0x2fc0628acd00d6 0xcfc495406b8116 0x180c0c28a71092e 0x44a067c065013e) (w 0x91c2ac80cf035a 0xa8c02782e103a2 0x2fc062899500d6 0x29943ab406b8116))) (q (q (w 0xb02035c0c300d6 0x33e31385d70636 0xb1c02c806f013a 0x1be16d82e10596) (w 0x184204ec0bf018a 0xa6c04580b38166 0x314566809d0117 0x103c0f3409d817e)) (q (w 0xcf419f85b506e6 0x1b8c5388127092e 0x17bc30185f50226 0x30c062809f0ba2) (w 0xc6c0ec409f817e 0x15542ac855b013e 0x75c0e881d5048e 0x6e4566804f05c2)))) (q (q (q (w 0x274151874d036a 0x7c2988015000a 0x14c4002806b00da 0x1604a8015003e) (w 0x138c44580d70789 0x22c037406b862e 0x156c03d88e280db 0xb840e8824712ce)) (q (w 0x1a8403682a303ae 0x1ac18b84e3018a 0x194160406b8a62 0x17ec2ff85cb0c4e) (w 0x7e40ed88a680cb 0x22d42428499028a 0x1ac00482eb1232 0x7c002831709c6))) (q (q (w 0x264468005802a 0x208c3088897019d 0x314039833b02d6 0xa6c4be401f817e) (w 0x55c10b8a6080d7 0x53c566806b003e 0x1400a800900e6 0x1094348807d000b)) (q (w 0x1404a869d000a 0x2629987ce800b 0x19ca00ac42b02e1 0x19b433786750286) (w 0x15ec02e86d0803f 0x1e5c0f186b480bb 0x9c225838080d7 0x58c2ac88711312))))) (q (q (q (q (w 0xc000865308f6 0x10e0218114804f 0x43a036c4790495 0x7cc51d40438086) (w 0x4ec020811280df 0x10c03a4041920e 0x1e1a03ac10f022a 0x1743b0809901ba)) (q (w 0x164c457405d8a2a 0xec49185368117 0x24740958613041a 0x1bc365405d80ba) (w 0x1454369818d0d9a 0x16dc045846280df 0x4ac1da86130076 0x1d405d805d00de))) (q (q (w 0x1ea42f085d913b6 0x494456403b932a 0x1d7c3bd81f30e92 0x186a02ec0170eda) (w 0x1b429e83b7081e 0x2b405585b50b66 0x3dc11184490462 0x14742ec85e100ea)) (q (w 0x241a037c043021e 0x17403782cd004e 0x1ac087811500be 0x14542ec803f0072) (w 0x2243af40278a3a 0x5e02e801f002e 0x7cc195818d0955 0x7e36e86cd148e)))) (q (q (q (w 0x13cc03683ad01c1 0x2b429c853b02ce 0x3dc11180670462 0x43c2ec85e100ea) (w 0x1fb2021c043022a 0xb3448385b9004a 0x17f408781150086 0x1b343228a46804b)) (q (w 0x9c01240438dba 0xec01f86110c1a 0x44c0248096804b 0x4a2013c22300c2) (w 0x9bc020c0410896 0xb3414d82450c1a 0x9c00f80170e9a 0x1ea42f185f90bae))) (q (q (w 0x2fc01c803b00d6 0x81a00bc025018a 0x7e36e80430742 0x7c16680410b79) (w 0x17e42eb85150256 0x145409586110c1a 0x9406280bf002e 0x5e01c803b00d6)) (q (w 0x1400b82151315 0x7e4488644802f 0x265407486cd0d96 0x9e53387a0804b) (w 0x6f201dc05b0ed1 0x1ac40c681a50842 0x1e12020c1f1050e 0xe401d8041050e)))))) (q (q (q (q (q (w 0x10a43b54027804e 0x1ac01387790d5e 0x5c0028039004a 0x961438766802f) (w 0x1d8c3b880b90b6d 0x5c27284e10f22 0x13407f4017800a 0x1cdc39d832b1146)) (q (w 0x3d400280170e8e 0x8b40618aa6802f 0xa8c56240278f2e 0x3fa01dc005002e) (w 0x28d4073811100be 0x2ec10088088083 0x5c013803b0082 0x324151825c804f))) (q (q (w 0x5e0138099002e 0x5c01dc32f0ef1 0x3a40354017804e 0x9e56687470072) (w 0x1b2a020c005148d 0xe40204043932a 0x1060028737159a 0x7c39f80390d0d)) (q (w 0x9c0208acd050e 0x20ec040867a803f 0x254c3c286dd0ba6 0xcac51a828701ce) (w 0x1400f87690f2e 0xe40784017802e 0x343b5873b0ee2 0xec00b80990192)))) (q (q (q (w 0x286400a4017802e 0x15f41f189ff01ce 0x542178056802b 0x5410e800c802b) (w 0x6041658ae0802b 0x220c112401f8a46 0x3dc03382cd103e 0x4001810f022a)) (q (w 0x29c429083208007 0x229c0014027807a 0x185c30885d90002 0xe566803f0c12) (w 0x11c4b186e50931 0x59c2ac82310bae 0x18442ea85fb0006 0xe116803f159a))) (q (q (w 0x180c308862f004d 0xfcc00140278c12 0x1d74147877a8007 0x23e2001c003084a) (w 0x25dc0238111008a 0x2b3401f84e9004e 0x11fa013c46f07e6 0x914313863f0c72)) (q (w 0x20a201fc46f0f02 0x9c062803f0e9a 0x5c00a8acd0006 0x18b43244003800a) (w 0x12541c5899f08aa 0x16f440f85510b26 0x148c02a82cb0b72 0x1400a83f30006))))) (q (q (q (q (w 0xe00a8079002e 0x1cdc39f82870e75 0x47c01040279232 0x15f42fb86b101be) (w 0x12443ae803907c6 0x156403180828073 0x30c15287f712fe 0x2b342128038807f)) (q (w 0x10a40bc4039804e 0x9c00f8acd007e 0xc0ca80390692 0x5c00a80270afe) (w 0x29c001c005001e 0x1da4143803a801f 0xc00780050f0a 0xa1c3464003812a))) (q (q (w 0x1a42002c0050006 0x19fc0018005132a 0x282002c0030d1e 0x2d2001c0050006) (w 0xe2be80030202 0x2b3c35e4005884e 0x1ed436e400f8ea6 0x10940028709001e)) (q (w 0xf1436640038006 0x3e44ca80058006 0x1d4c002400f8006 0x26c213800e800b) (w 0x14001c0950006 0x232001c0030ff2 0xc029857d0202 0x1dc10e8122800b)))) (q (q (q (w 0xdba007c003000a 0xc029811d0fc2 0x5e4ca802e802b 0xc6444680bd0165) (w 0x1e5c00e8055053a 0xb3440f874d009e 0x1da436e80110afa 0x1de421382870d7a)) (q (w 0x3c3ce87570d3a 0x7600180a70f0a 0xb6c087818b1385 0x4c414c80bb036e) (w 0x3c34e8221016e 0xac03d40278006 0x2ae444683170226 0x3bc34e403980e6))) (q (w 0x234c1a7403b801e 0x44c05d805f142a 0x106c092803b021e 0x9c01c87690606) (w 0x741f980110132 0x1a7423b80a70f0a 0x760018757001e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,53),(2,1761433),(3,16175112393),(4,309517049676330112222436376620),(6,14362091606),(7,1253500),(8,15504023604),(9,609136623999642763803825045544),(10,15369183272),(11,68176230907929),(12,6789149506826500636681),(13,123710025187543),(14,16913309820),(15,6912598057),(16,9798992004),(17,279806488106237624678999015430),(18,1080987620056367176),(22,1008924527520645172),(23,68173210828825),(24,1031442526262337588),(25,6788964831207856201801),(26,8892371076208808493096),(27,68725986836509),(28,31133529595744747344175129),(30,272378848977474111987511558184),(33,13422567496),(37,40134791864327),(40,104465953792135),(44,222108462866476),(50,725463088860263129841326505988),(56,15099740188),(60,16980295776),(62,10201341976),(63,1085451079791476760),(66,15033630744),(67,12617719860),(71,83571205922840),(72,4612194983466309967938),(73,37783101291041364017430559),(76,126458199507046),(80,10201260056),(81,68726389661775),(82,118206560108584),(88,105013562023960),(89,17614360213098506589747773956352524292),(91,125906698272808),(96,262465353659949041510424748057),(99,16979329052),(102,702645113142624280),(105,10000425012),(108,15033172055),(109,10537312308),(110,125908511432852),(113,10000310324),(121,15034138710),(122,8322211865),(124,15034138720),(125,131949717749847),(132,626470506182461405077612863513),(142,125905154768936),(145,117658012532788),(149,901179),(150,127003861770292),(152,1031425479670136872),(156,68726858965015),(160,6912786479),(163,68724644716614),(164,548888),(165,47834259382294),(166,81922609938484),(172,55528357437448),(173,8560118003803140194344),(178,8389451823),(180,33854018585813373099032620),(181,13422321705),(182,90718635196456),(185,81922609283096),(193,963854438668599336),(195,8412152194057900466201),(196,11745419304),(197,11208286248),(198,15503515688),(199,563017030543646797),(203,508966138433806377),(204,828760198239723581),(211,5838725145),(212,9298239962832290783256),(213,8560118009300832780328),(217,68727060406313),(226,119989097627480888392753170),(239,132506789388328),(242,163423802734129352690551111686),(244,846777896961876020),(245,128108474212392),(251,139100905914420),(255,12819341489),(264,385065),(270,2072663),(272,12415565864),(282,1466420),(284,12013690932),(289,262463237855234218180017823750),(298,8322375767),(299,846777896961998900),(300,828760198978109492),(306,104465954029718),(310,1107989974287040564),(313,12416393268),(323,15101255881),(331,6913040431),(340,3020234781),(344,131949784858711),(360,62129320009773),(372,5839020057),(389,125908510998661),(393,1107986673470439476),(396,22541934731269),(399,47830836387860),(401,12027736546106405347334),(409,138546787024920),(449,139103523487844),(457,68727664844845),(467,10847144905045612494854),(469,8187682863),(488,103366442246196),(500,1031425481684066356),(506,11007107124),(609,88255274414892394825711620),(637,15033172016),(652,508963389520404559),(655,62129319927895),(660,360328106927792153),(665,1024059),(666,16107003945),(676,32040297616812779986280454),(714,6308732987),(721,22542538678277),(744,1787965337157812228),(747,1823994134176776196),(749,1842008532686258180),(756,3252501),(758,3252503),(759,25994340227052891329839108),(770,3252519),(773,1787960941393371154),(774,1783483730447679532),(776,1819512527466643500),(777,1842030525603495980),(780,483357),(794,454903699236659205),(816,684627416702812184),(836,47833453633555),(851,8388861981),(887,51682885181459),(934,491551),(938,117655328178217),(940,2048766033420227578026672261546020),(953,1108009218089869462),(979,8389378110),(983,68727060881470),(985,794711),(986,1024060),(992,262472003526792244406432153644),(996,32040113316021723254480940),(999,262470492037476332793191841836),(1026,135254830145686),(1029,1024029),(1034,8389001245),(1039,393247),(1043,307041168527758110209454997532),(1048,19949194611138482535448580),(1050,62129655382057),(1055,7584096329),(1065,391853302507364377),(1067,328801260268757017),(1082,9999425558),(1094,40134926082068),(1095,7583793193),(1132,68727060881502),(1137,463918595878494230),(1150,8389320735),(1156,8389509182),(1157,1135017067729715261),(1161,1112516666678870180),(1163,307042983687519092713074475052),(1164,8322211907),(1166,7584096333),(1167,47831507476487),(1172,508962287793840169),(1180,4899495977),(1187,14942340134597927993410),(1191,486444287844851717),(1205,1459210814321369092),(1217,8389091359),(1218,454889953395154949),(1220,279807395833728110513388732462),(1226,794655),(1236,7583637535),(1238,8388976681),(1246,8389287996),(1248,6510272543),(1249,101166210342935),(1268,1548413),(1270,8389533797),(1280,8389156914),(1310,68727060373533),(1313,16106971203),(1329,1080925489058750484),(1334,1040435979876712614),(1337,68727664943181),(1355,56630956449865),(1361,139098422247448),(1377,109957001838617),(1378,13422362684),(1382,107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689844 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x88405281730261 0x7410e800f0d1e 0xfa40a640278006 0x8d411080a50262) (w 0x244c009403b8006 0x8d408e830303d6 0x4e00180b70442 0x62416d89c3021d)) (q (w 0x4c414c81f70176 0x740138221016e 0xc434640278006 0xc201fc00307c6) (w 0x1d72018c00307c6 0xfc0188425002e 0xc6001801d001e 0x3c551800f00f9))) (q (q (w 0xc00b800f803a 0xaa430c80b2802f 0x2a421786b10632 0x5ac039888d0226) (w 0x1094084877d0676 0x1094084877d003e 0xc40078017159a 0x223a00fc01d004e)) (q (w 0x1e0c05480b3053a 0x44c10883190efa 0xaa40088425111a 0xc19d816b00e6) (w 0x3c00b8acd018e 0x7c00e80270062 0x3c00b8078801f 0x38c185400f803a)))) (q (q (q (w 0xc0c1868e802f 0x7e4e0867e803b 0x9e11c80d304b1 0x5a012c0250ee9) (w 0xc01340178006 0x1ab4213875c804f 0xa1c06d86b08063 0xfe001803101ba)) (q (w 0x6e40287730035 0x4a020c00303c9 0x4c434681730316 0xc08e83f50442) (w 0x9940c58172808b 0x3c11081310162 0x26f447140478006 0x2dc07386950532))) (q (q (w 0x3c00a80470022 0xc01d801d008a 0xc091868e802b 0xc1398084803b) (w 0x40c0828660808b 0x14058826d008f 0x8d42be804507d2 0x116001801d001e)) (q (w 0x15f400280470035 0x5e00e8045002e 0x3c00dc9e9010d 0xc00d401d8006) (w 0x3e400e801e8037 0x6a200fc01707e6 0x11dc00e807f084e 0x7600a800f0b3e))))) (q (q (q (q (w 0x28c54b81470011 0x5244d683170282 0xc00886950d2e 0x3c00f801d0036) (w 0x1b2a004c017002a 0x14200ac75b063e 0x8840d5815b03fe 0x1b3200bc0030316)) (q (w 0x1dd441f873b0126 0x5c0ef80110ede 0x62c0098015016e 0xfa408e80270042) (w 0xec09880bb046a 0x6e001800f0442 0xc11080330d69 0x205400c8114803b))) (q (q (w 0x298c00e80030442 0x36c05d80150036 0xec0c580130262 0x5c0ef800f0022) (w 0x8841f480270042 0xc08e80b7046a 0x1c02180308027 0x3743ba4015825e)) (q (w 0x24743e440178ece 0x1dbc3d788d90366 0x109c06e876b0e76 0x36c5668011001e) (w 0x29cc4a340198006 0x1ebc46c81b300b2 0x6439b87610062 0x2b34008800f0b1a)))) (q (q (q (w 0x5400b8003025e 0x5600180db0026 0x215c1d384930271 0xac01485a301ee) (w 0x17b430280cb0002 0x44c30680a90bd2 0x22344d682110a66 0x60018073159a)) (q (w 0x54009812f001e 0x242c56240158012 0x5e007859f000e 0xb200cc03f0d5d) (w 0x1dd40128751006e 0x6e00186b90ece 0x16446c891d128d 0xb7c35486b50032))) (q (q (w 0x6c10f8a3d0366 0x660018011001e 0x6e00182870059 0x2b3400980170031) (w 0xc6c03284c2802f 0xc6436985ef0096 0x2a400082ad0182 0x1cc566888d0226)) (q (w 0x5c001833b02d6 0x440078477002a 0x5600180090026 0x1b62003c0071585) (w 0x69c3698a430122 0x4c00880070a6a 0xc00780150012 0x214c01c86d2800f)))))) (q (q (q (q (q (w 0x1c23b80111272 0xc00480150026 0x260018258800f 0x34a007c00304ad) (w 0xc07140118006 0x5600182348027 0x209a00bc0030c15 0xc41840198006)) (q (w 0x7e0018186803b 0xc4a012c00303d1 0xc1e840278006 0xae00183328053) (w 0xba016c00304e5 0xc096402f8006 0xde001816c8067 0x21a01cc0030441))) (q (q (w 0xc052403b8006 0xa7c15581688007 0xfe3da87a71212 0x2e00580171401) (w 0x82021c00500f9 0xba014c029004a 0xa414c89950f6a 0x10c00f80390006)) (q (w 0x2200fc007002a 0x32004c013006e 0x40c013400d803e 0xc00480210022) (w 0xe2be80150072 0x14a41b6844b122d 0xbe44a785950716 0x400e80190c6a)))) (q (q (q (w 0x2b343a680ed0486 0x5640898211111a 0xc367800980e6 0x1400d86910eba) (w 0x343bd876b0e7e 0x7c27d400d800e 0x3cc0068003043e 0x4610e802a801b)) (q (w 0x1e3a009c7b30019 0x3200cc0070706 0x1d62006c01301b2 0x57c4c2855d07be) (w 0xc8a009c5d7002e 0x1a24089814b00e6 0x6e48f80eb07c2 0x1e3c00ec4250019))) (q (q (w 0xa1c006401f800e 0x1b4435386b2804f 0x7c003800d084e 0xa6212802a803f) (w 0x1433f82cd0199 0x1ed2002c00d084e 0x14347802d0332 0x160068029002a)) (q (w 0x112c01f818f0f9d 0x24243d383ab071e 0xe4c29982cd103e 0x1da2014c01f0b1a) (w 0x7c00287570012 0xc013800d084a 0x1832004c005005e 0x260c01483ab0016))))) (q (q (q (q (w 0x7c2c68393103e 0x3440580708017 0x260048acd0016 0x76004801d0ef1) (w 0x743b8800b0d99 0x83c01a40098012 0x39c08982df00be 0x63413382c304d6)) (q (w 0x2e00a80390af6 0x87401d89e90055 0x7600480a10012 0x1572014c0f50011) (w 0x18341ef86ef002e 0x59405187cf0f82 0x14cc369846f031e 0x69c36386d50016))) (q (q (w 0x7c004858d0726 0x22005c01d0052 0x5e00480f50022 0x28c3e086ef0025) (w 0x163400f846f031e 0x4e308860d0012 0x1a408a81c50081 0x4c00d85490ba2)) (q (w 0x1b54309860d0c62 0x14cc004891f05d2 0x23f42c683930422 0x5c00e8009003e) (w 0xac407d400b8016 0xf2004c00b0012 0x11bc14b82d10256 0xba005c0090a2e)))) (q (q (q (w 0x1400480031352 0x9c00080308027 0xc10f82e1055a 0x14004800d08ba) (w 0x21d400740018026 0xb0c07382db0532 0x15ec0c68a6d04d6 0x1db4002800b0ede)) (q (w 0xe400a80010ee2 0x40048755000e 0x4ac4c481968003 0xa5c00585190a3e) (w 0x145c00c82551232 0xe00083f30012 0x8401980f5011d 0xa640078025015e))) (q (q (w 0x29b413582c305b6 0x15ec00a8039031a 0x41f980030132 0x18a44b589288007) (w 0x17442ed80230c1a 0x20d429c85b50dde 0xa1410882551232 0x4448f8985111e)) (q (w 0x64004821f05be 0x16001800107e6 0x1643e086ef0bad 0x247c00284f509e6) (w 0xb7c1428011130a 0x2464108821f111e 0xfcc00c800904aa 0x7a000c0030002))))))) (w 0x800913da 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h63 h64 h79 h91 h96 h106 h108 h110 h122 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2689844 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1166 85),(R Z2217 u108 108),Z3496⟩,⟨Z180,Z1440,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3920⟩,⟨(R u91 Z548 91),Z1750,Z2777,Z4004⟩,⟨Z943,(R u101 Z1941 101),(R (R Z3099 u108 108) u122 122),Z4136⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z1201,(R u110 Z2365 110),Z3632⟩,⟨(R (R Z379 u16 16) u136 136),Z1507,Z2630,Z3941⟩,⟨(R Z615 u108 108),Z1787,(R u63 Z2823 63),Z4026⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1998 101),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z4163⟩⟩,⟨⟨(R u1 Z89 1),Z1288,Z2389,Z3692⟩,⟨Z470,(R Z1550 u96 96),Z2681,(R Z3962 u79 79)⟩,⟨(R (R Z827 u79 79) u96 96),Z1831,Z2888,Z4086⟩,⟨(R u85 Z1062 85),Z2034,Z3302,(R u85 Z1062 85)⟩⟩,⟨⟨Z146,(R u91 Z1375 91),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64) u176 176),Z3868⟩,⟨(R u106 Z504 106),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z3982⟩,⟨Z901,(R u101 Z1890 101),(R u121 Z2936 121),Z4107⟩,⟨(R u85 Z1104 85),(R u57 Z2080 57),Z3357,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u85 Z1170 85),(R Z2221 u108 108),Z3517⟩,⟨Z186,(R u21 Z1458 21),(R Z2589 u122 122),Z3926⟩,⟨Z565,(R u106 Z1755 106),Z2792,Z4008⟩,⟨(R u91 Z967 91),(R u37 Z1961 37),(R (R Z3104 u108 108) u122 122),Z4142⟩⟩,⟨⟨(R u1 Z43 1),Z1227,(R u110 Z2371 110),Z3641⟩,⟨(R u1 Z408 1),(R u32 Z1514 32),Z2642,Z3947⟩,⟨(R Z643 u5 5),Z1798,Z2839,Z4032⟩,⟨Z1036,Z2017,(R u110 Z3187 110),Z1036⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2395,Z3753⟩,⟨(R Z481 u42 42),(R u32 Z1561 32),Z2685,(R Z3968 u79 79)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2908,Z4090⟩,⟨(R u85 Z1069 85),Z2044,(R (R Z3314 u96 96) u127 127),(R u85 Z1069 85)⟩⟩,⟨⟨Z155,(R u91 Z1390 91),(R u110 Z2477 110),Z3900⟩,⟨Z513,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2742 85) 101),Z3990⟩,⟨Z908,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z4112⟩,⟨(R u85 Z1109 85),(R u121 Z2102 121),Z3415,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1187 32),(R u110 (R u101 Z2304 101) 110),Z3524⟩,⟨Z191,(R u85 Z1487 85),Z2594,Z3931⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1765,Z2803,Z4013⟩,⟨(R u91 Z982 91),(R u37 Z1974 37),(R u57 Z3112 57),Z4148⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1245 57),(R u110 Z2375 110),Z3651⟩,⟨(R u65 Z440 65),Z1518,Z2646,Z3952⟩,⟨Z688,Z1808,Z2859,Z4041⟩,⟨Z1040,Z2023,(R u110 Z3204 110),Z1040⟩⟩,⟨⟨(R u65 Z116 65),Z1326,(R u63 Z2401 63),Z3811⟩,⟨(R u106 Z492 106),(R u63 Z1573 63),Z2689,(R Z3973 u79 79)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1867,(R u57 Z2923 57),Z4095⟩,⟨(R u21 Z1077 21),Z2050,Z3321,(R u21 Z1077 21)⟩⟩,⟨⟨Z160,(R u91 Z1422 91),Z2511,Z3909⟩,⟨Z521,(R u101 (R u65 Z1703 65) 101),Z2764,Z3994⟩,⟨Z925,(R u37 Z1911 37),(R (R u121 Z2945 121) u122 122),Z4127⟩,⟨(R u21 Z1130 21),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3428,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1195,(R u101 Z2322 101),Z3557⟩,⟨(R (R Z352 u69 69) u79 79),Z1500,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3935⟩,⟨Z597,Z1774,Z2812,Z4021⟩,⟨Z992,(R u101 Z1987 101),(R u121 Z3138 121),Z4154⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1271 121),(R u63 Z2385 63),Z3668⟩,⟨Z455,Z1533,Z2677,Z3957⟩,⟨Z743,Z1817,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4080⟩,⟨(R u21 Z1046 21),Z2028,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1338 u122 122),Z2413,Z3824⟩,⟨(R u106 Z500 106),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2693,(R Z3977 u79 79)⟩,⟨Z896,(R u37 Z1874 37),(R u57 Z2927 57),Z4100⟩,⟨(R u21 Z1081 21),Z2059,Z3326,(R u21 Z1081 21)⟩⟩,⟨⟨Z175,(R u91 Z1429 91),Z2548,Z3914⟩,⟨(R u91 Z541 91),Z1728,Z2768,Z4000⟩,⟨Z930,(R u110 (R u101 Z1936 101) 110),(R u121 Z3039 121),Z4131⟩,⟨(R u21 Z1142 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3447,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1167 85),(R Z2218 u108 108),Z3500⟩,⟨Z182,(R Z1446 u96 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3921⟩,⟨(R u91 Z554 91),(R u106 Z1752 106),Z2778,Z4005⟩,⟨Z946,Z1958,(R Z3100 u122 122),Z4137⟩⟩,⟨⟨(R u1 Z37 1),(R u32 Z1202 32),(R u110 (R u106 Z2366 106) 110),Z3633⟩,⟨Z399,(R u32 Z1511 32),Z2636,Z3942⟩,⟨(R Z616 u108 108),Z1788,(R u63 Z2824 63),Z4028⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z2000 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4165⟩⟩,⟨⟨(R u1 Z90 1),Z1293,(R u63 Z2390 63),Z3694⟩,⟨Z471,Z1553,Z2682,(R Z3963 u79 79)⟩,⟨Z830,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2893,Z4087⟩,⟨(R u85 Z1065 85),Z2035,Z3304,(R u85 Z1065 85)⟩⟩,⟨⟨Z149,(R u91 Z1384 91),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3895⟩,⟨(R u106 Z505 106),Z1659,(R u37 (R u21 Z2719 21) 37),Z3983⟩,⟨Z903,(R u101 Z1894 101),(R u121 Z2937 121),Z4108⟩,⟨(R u85 Z1106 85),(R u121 (R u106 Z2093 106) 121),Z3378,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1171 85),Z2222,Z3519⟩,⟨Z187,(R u85 Z1475 85),(R Z2591 u122 122),Z3927⟩,⟨Z567,Z1757,Z2796,Z4009⟩,⟨(R u91 Z970 91),(R u37 Z1969 37),Z3105,Z4143⟩⟩,⟨⟨(R u1 Z44 1),(R Z1230 u96 96),(R u110 (R u106 Z2372 106) 110),Z3642⟩,⟨(R u1 Z417 1),(R u32 Z1515 32),Z2643,Z3948⟩,⟨(R Z644 u5 5),Z1799,Z2851,Z4037⟩,⟨Z1037,Z2019,(R u110 Z3192 110),Z1037⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u63 Z2398 63),Z3756⟩,⟨(R Z484 u42 42),(R u63 (R u32 Z1562 32) 63),Z2686,(R Z3969 u79 79)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1860,Z2909,Z4092⟩,⟨(R u85 Z1073 85),Z2045,Z3317,(R u85 Z1073 85)⟩⟩,⟨⟨Z156,(R u91 Z1391 91),(R Z2486 u108 108),Z3905⟩,⟨Z516,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2745 85) 101),Z3991⟩,⟨Z920,(R u37 Z1906 37),(R u121 Z2942 121),Z4124⟩,⟨(R u85 Z1110 85),(R u121 Z2106 121),Z3417,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1189,(R u110 (R u101 Z2307 101) 110),Z3525⟩,⟨Z262,(R u85 Z1488 85),Z2613,Z3932⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1770,Z2804,Z4014⟩,⟨Z985,(R Z1983 u167 167),(R u63 (R u57 Z3117 57) 63),Z4149⟩⟩,⟨⟨(R u65 Z65 65),(R Z1256 u27 27),(R u110 Z2379 110),Z3661⟩,⟨(R u65 Z441 65),Z1519,Z2674,Z3953⟩,⟨(R (R Z692 u16 16) u142 142),Z1811,Z2862,Z4045⟩,⟨Z1041,Z2024,(R u63 Z3226 63),Z1041⟩⟩,⟨⟨(R u65 Z117 65),Z1328,(R u63 Z2402 63),Z3816⟩,⟨(R u106 Z495 106),(R (R (R Z1603 u79 79) u96 96) u127 127),Z2690,(R Z3974 u79 79)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1868 u108 108),(R u57 Z2924 57),Z4096⟩,⟨(R u21 Z1078 21),Z2054,Z3322,(R u21 Z1078 21)⟩⟩,⟨⟨Z161,(R u91 Z1423 91),(R u121 Z2516 121),Z3910⟩,⟨Z525,(R u101 (R u65 Z1704 65) 101),Z2765,Z3997⟩,⟨Z927,(R (R Z1931 u46 46) u166 166),(R u121 Z3027 121),Z4128⟩,⟨(R u21 Z1131 21),Z2170,Z3430,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1197 32),(R u110 (R u106 Z2356 106) 110),Z3559⟩,⟨Z353,(R u32 Z1501 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3936⟩,⟨Z603,Z1775,Z2813,Z4022⟩,⟨Z1001,(R u101 Z1995 101),(R u121 Z3150 121),Z4155⟩⟩,⟨⟨(R u65 Z71 65),(R u121 (R u91 Z1274 91) 121),Z2386,Z3670⟩,⟨Z459,Z1543,Z2678,Z3958⟩,⟨(R (R Z745 u16 16) u143 143),Z1818,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4083⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2029,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1339 u122 122),(R (R Z2432 u79 79) u127 127),Z3825⟩,⟨(R u106 Z501 106),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2696,(R Z3978 u79 79)⟩,⟨Z897,(R u37 Z1876 37),(R u57 Z2928 57),Z4104⟩,⟨(R u21 Z1083 21),Z2061,Z3327,(R u21 Z1083 21)⟩⟩,⟨⟨Z176,(R u91 Z1430 91),Z2560,Z3916⟩,⟨Z542,(R Z1734 u42 42),Z2769,Z4001⟩,⟨Z932,(R u101 Z1937 101),(R u121 (R u91 Z3040 91) 121),Z4133⟩,⟨(R u21 Z1144 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3488,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1168 85),(R Z2219 u108 108),Z3501⟩,⟨Z183,(R u21 Z1449 21),Z2583,Z3922⟩,⟨(R u91 Z558 91),(R u106 Z1753 106),Z2790,Z4006⟩,⟨(R Z957 u27 27),(R u37 Z1959 37),(R (R Z3101 u108 108) u122 122),Z4139⟩⟩,⟨⟨(R u1 Z38 1),Z1205,(R u110 (R u106 Z2367 106) 110),Z3635⟩,⟨Z402,(R u32 Z1512 32),Z2639,Z3943⟩,⟨(R Z617 u108 108),Z1796,Z2829,Z4029⟩,⟨Z1017,Z2011,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z1017⟩⟩,⟨⟨(R u1 Z91 1),Z1305,(R u63 Z2392 63),Z3696⟩,⟨Z473,(R u32 Z1556 32),Z2683,(R Z3964 u79 79)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2901,Z4088⟩,⟨(R u85 Z1066 85),Z2042,Z3307,(R u85 Z1066 85)⟩⟩,⟨⟨Z150,(R u91 Z1388 91),(R (R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64) u176 176),Z3898⟩,⟨Z506,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2720 21) 37),Z3984⟩,⟨Z904,(R u101 Z1895 101),(R u121 Z2938 121),Z4109⟩,⟨(R u85 Z1107 85),(R u121 (R u106 Z2096 106) 121),Z3380,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1180,(R u37 Z2291 37),Z3521⟩,⟨Z188,(R u85 Z1481 85),(R Z2592 u122 122),Z3928⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),(R u106 Z1758 106),Z2797,Z4010⟩,⟨(R u91 Z971 91),(R u37 Z1971 37),(R u63 (R u57 Z3106 57) 63),Z4144⟩⟩,⟨⟨(R u1 Z45 1),Z1235,(R u110 (R u106 Z2373 106) 110),Z3645⟩,⟨(R u1 Z421 1),(R u32 Z1516 32),Z2644,Z3949⟩,⟨(R (R Z668 u69 69) u79 79),Z1800,(R Z2856 u127 127),Z4038⟩,⟨Z1038,Z2021,(R u110 Z3198 110),Z1038⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u63 Z2399 63),Z3773⟩,⟨Z488,(R u63 (R u32 Z1563 32) 63),Z2687,(R Z3971 u79 79)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1865 u108 108),Z2910,Z4093⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2048,Z3318,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z158,(R u91 Z1392 91),Z2488,Z3906⟩,⟨Z517,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z3992⟩,⟨Z923,(R u37 Z1908 37),(R u121 Z2943 121),Z4125⟩,⟨(R u85 Z1111 85),(R u121 Z2109 121),Z3425,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1191 32),(R u110 (R u101 Z2310 101) 110),Z3545⟩,⟨(R Z270 u5 5),(R u85 Z1490 85),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3933⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1771,Z2806,Z4017⟩,⟨Z989,(R u101 Z1985 101),(R u63 (R u57 Z3118 57) 63),Z4150⟩⟩,⟨⟨(R u65 Z67 65),(R u121 (R u91 Z1265 91) 121),Z2382,Z3663⟩,⟨(R u65 Z446 65),Z1525,Z2675,Z3954⟩,⟨(R (R (R Z693 u16 16) u46 46) u142 142),Z1813,Z2863,Z4048⟩,⟨(R u21 Z1044 21),Z2025,(R u63 Z3231 63),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1336 u122 122),Z2404,Z3817⟩,⟨(R u106 Z498 106),(R u32 Z1608 32),Z2691,(R Z3975 u79 79)⟩,⟨Z883,(R Z1869 u108 108),(R u57 Z2925 57),Z4098⟩,⟨(R u21 Z1079 21),Z2056,Z3323,(R u21 Z1079 21)⟩⟩,⟨⟨Z164,(R u91 Z1424 91),Z2537,Z3911⟩,⟨Z530,Z1712,Z2766,Z3998⟩,⟨Z928,(R u110 (R u101 Z1933 101) 110),(R u121 Z3028 121),Z4129⟩,⟨(R u21 Z1133 21),Z2181,Z3445,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1199 32),(R u110 (R u106 Z2361 106) 110),Z3602⟩,⟨(R (R Z374 u16 16) u136 136),(R u32 Z1503 32),Z2623,Z3938⟩,⟨(R Z613 u108 108),Z1782,(R u63 Z2814 63),Z4024⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1996 101),(R Z3155 u127 127),Z4158⟩⟩,⟨⟨Z87,(R u121 (R u91 Z1277 91) 121),Z2387,Z3689⟩,⟨Z460,Z1544,Z2679,Z3959⟩,⟨Z814,Z1822,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4084⟩,⟨(R u85 Z1060 85),Z2030,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1369 91),Z2435,Z3854⟩,⟨Z502,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2700,(R Z3979 u79 79)⟩,⟨Z898,(R u37 (R Z1888 u5 5) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4105⟩,⟨(R u21 Z1085 21),Z2064,Z3328,(R u21 Z1085 21)⟩⟩,⟨⟨Z177,Z1434,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3918⟩,⟨(R u91 Z546 91),(R Z1737 u42 42),Z2770,Z4002⟩,⟨Z934,(R u110 (R u101 Z1939 101) 110),(R u121 (R u91 Z3041 91) 121),Z4134⟩,⟨(R u85 Z1156 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3491,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1169 85),(R Z2220 u108 108),Z3505⟩,⟨Z184,(R u21 Z1452 21),(R Z2588 u122 122),Z3923⟩,⟨(R Z560 u79 79),Z1754,Z2791,Z4007⟩,⟨(R Z962 u27 27),(R u37 Z1960 37),(R (R Z3102 u108 108) u122 122),Z4141⟩⟩,⟨⟨(R u1 Z39 1),Z1215,(R u110 (R u106 Z2368 106) 110),Z3639⟩,⟨Z405,(R u32 Z1513 32),Z2641,Z3944⟩,⟨(R Z639 u5 5),Z1797,Z2838,Z4030⟩,⟨Z1019,Z2016,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z1019⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u63 Z2394 63),Z3752⟩,⟨Z476,(R u63 (R u32 Z1557 32) 63),Z2684,(R Z3967 u79 79)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2906,Z4089⟩,⟨(R u85 Z1068 85),Z2043,(R (R Z3313 u96 96) u127 127),(R u85 Z1068 85)⟩⟩,⟨⟨Z152,(R u91 Z1389 91),Z2471,Z3899⟩,⟨Z512,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),Z3989⟩,⟨Z906,(R u101 Z1898 101),(R u121 Z2940 121),Z4110⟩,⟨(R u85 Z1108 85),(R u121 (R u106 Z2100 106) 121),Z3412,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1182,(R (R Z2299 u46 46) u173 173),Z3522⟩,⟨Z189,(R u85 Z1482 85),(R Z2593 u122 122),Z3930⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1761,Z2798,Z4012⟩,⟨(R u91 Z980 91),(R u37 Z1972 37),(R u57 Z3111 57),Z4146⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1242 57),(R u110 (R u106 Z2374 106) 110),Z3649⟩,⟨(R u65 Z434 65),Z1517,Z2645,Z3951⟩,⟨Z671,Z1801,(R Z2858 u127 127),Z4040⟩,⟨Z1039,Z2022,(R u110 Z3200 110),Z1039⟩⟩,⟨⟨(R u1 Z104 1),Z1325,Z2400,Z3810⟩,⟨(R u106 Z489 106),(R u63 Z1569 63),Z2688,(R Z3972 u79 79)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1866 u108 108),Z2911,Z4094⟩,⟨Z1076,Z2049,Z3319,Z1076⟩⟩,⟨⟨Z159,(R u91 Z1393 91),(R u57 Z2490 57),Z3908⟩,⟨Z519,(R u101 (R u65 Z1698 65) 101),Z2753,Z3993⟩,⟨Z924,(R u37 Z1909 37),(R u121 Z2944 121),Z4126⟩,⟨(R u85 Z1112 85),(R u110 (R u106 Z2150 106) 110),Z3427,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1193 32),(R u101 Z2316 101),Z3546⟩,⟨(R Z272 u5 5),(R u85 Z1493 85),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3934⟩,⟨Z596,Z1773,(R u63 Z2811 63),Z4020⟩,⟨Z990,(R u101 Z1986 101),(R u121 Z3137 121),Z4152⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1268 121),Z2383,Z3665⟩,⟨(R u65 Z447 65),Z1532,Z2676,Z3956⟩,⟨(R u110 Z713 110),Z1814,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4079⟩,⟨(R u21 Z1045 21),Z2027,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u21 Z1045 21)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1337 u122 122),Z2409,Z3823⟩,⟨Z499,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2692,(R Z3976 u79 79)⟩,⟨Z894,(R Z1870 u108 108),(R u57 Z2926 57),Z4099⟩,⟨(R u21 Z1080 21),Z2057,Z3325,(R u21 Z1080 21)⟩⟩,⟨⟨Z172,(R u91 Z1428 91),Z2541,Z3913⟩,⟨(R Z538 u27 27),Z1724,Z2767,Z3999⟩,⟨Z929,(R u101 Z1934 101),(R u121 (R u91 Z3029 91) 121),Z4130⟩,⟨(R u21 Z1140 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3446,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1200 32),(R u110 (R u106 Z2362 106) 110),Z3613⟩,⟨(R (R Z378 u16 16) u136 136),(R u32 Z1504 32),Z2626,(R Z3940 u79 79)⟩,⟨(R Z614 u108 108),Z1785,(R u63 Z2815 63),Z4025⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1997 101),Z3158,Z4159⟩⟩,⟨⟨Z88,(R u121 Z1280 121),(R u63 Z2388 63),Z3690⟩,⟨Z462,Z1545,Z2680,(R Z3961 u79 79)⟩,⟨Z821,Z1825,Z2887,Z4085⟩,⟨(R u85 Z1061 85),Z2031,Z3301,(R u85 Z1061 85)⟩⟩,⟨⟨Z141,(R u91 Z1373 91),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3866⟩,⟨(R u106 Z503 106),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z3981⟩,⟨Z899,(R u101 Z1889 101),(R u121 Z2935 121),Z4106⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),Z3351,(R u85 Z1103 85)⟩⟩,⟨⟨Z178,Z1436,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3919 u79 79)⟩,⟨Z547,(R u106 Z1749 106),Z2771,Z4003⟩,⟨Z936,(R u110 (R u101 Z1940 101) 110),Z3052,Z4135⟩,⟨(R u85 Z1157 85),Z2207,Z3495,(R u85 Z1157 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
