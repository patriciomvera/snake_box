import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2739529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 57349) (lf 57349)) (lf 6641602578041397330052) (lf 127007486189767) (lf 69826438291503)) (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 14027448519) (lf 2072701)) (node (node (lf 29139004465157) (lf 13422362691) (lf 29139004465157) (lf 29139004465157)) (lf 101716973740197) (lf 1540282755446259734) (lf 3211543)) (node (node (lf 12550643867) (lf 16912449643) (lf 12550643867) (lf 12550643867)) (lf 103915996946589) (lf 17248821457) (lf 3539273))) (node (node (node (lf 1089541) (lf 123154966773776) (lf 1089541) (lf 1089541)) (lf 100616656707719) (lf 1477224663142154308) (lf 62129856946257)) (node (node (lf 6198790635083801870468) (lf 2031651) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819243183) (lf 62128917192777) (lf 14093884496544365527102)) (node (node (lf 12147990677) (lf 2031811) (lf 12147990677) (lf 12147990677)) (lf 101717107859607) (lf 1794203) (lf 3375401)) (node (lf 12819062935) (lf 140200551866551) (lf 129757741613220) (lf 3539287))) (node (node (node (lf 13221666949) (lf 117657945423896) (lf 13221666949) (lf 13221666949)) (lf 1333088032240467976) (lf 745539) (lf 1007715)) (node (node (lf 113811198713999) (lf 15771959336) (lf 113811198713999) (lf 113811198713999)) (lf 7583703081) (lf 123709085556881) (lf 141304358969585)) (node (node (lf 10268893319) (lf 126458199326806) (lf 10268893319) (lf 10268893319)) (lf 833265998702641304) (lf 2072733) (lf 3391797)) (node (lf 6509797393) (lf 811075) (lf 909419) (lf 3424615))) (node (node (node (lf 11208417415) (lf 13087506460) (lf 11208417415) (lf 11208417415)) (lf 1417379) (lf 1679557) (lf 17181909176)) (node (node (lf 5570207763) (lf 16644472884) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 1728659) (lf 3293443)) (node (node (lf 1677893641) (lf 15301697636) (lf 1677893641) (lf 1677893641)) (lf 9224227824150620029082) (lf 140202833862871) (lf 3375425)) (node (lf 29139809902597) (lf 125907571875973) (lf 110016824881924623630434348) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (lf 30239724216359) (lf 127007083520135) (lf 132507192058063)) (node (node (lf 110511187370119) (lf 1597603) (lf 110511187370119) (lf 110511187370119)) (lf 11611185293) (lf 14966972615) (lf 1711436586065690684)) (node (node (lf 10268876947) (lf 15033172035) (lf 10268876947) (lf 10268876947)) (lf 846777897163571348) (lf 122060220809414) (lf 3473689)) (node (node (lf 14698111123) (lf 16644964464) (lf 14698111123) (lf 14698111123)) (lf 1135011022429913244) (lf 15504023779) (lf 3260747))) (node (node (node (lf 4630585349) (lf 16644177936) (lf 4630585349) (lf 4630585349)) (lf 127005338427527) (lf 1477224663142137864) (lf 1657386792661942320)) (node (node (lf 86321394720901) (lf 17046683683) (lf 86321394720901) (lf 86321394720901)) (lf 11745419407) (lf 101553310987325458780586000) (lf 141304358887647)) (node (node (lf 30238247673875) (lf 17047249022) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552431766) (lf 14698569883) (lf 3506473)) (node (lf 12819030159) (lf 17114325175) (lf 1612349146651181094) (lf 3408225))) (node (node (node (lf 1543577607) (lf 10201423896) (lf 1543577607) (lf 1543577607)) (lf 101716705222823) (lf 1794253) (lf 811059)) (node (node (lf 927837190414786694) (lf 139649252048936) (lf 927837190414786694) (lf 927837190414786694)) (lf 97318524493969) (lf 132505178546321) (lf 141304224751841)) (node (node (lf 118207768879239) (lf 16644751446) (lf 118207768879239) (lf 118207768879239)) (lf 4228358203) (lf 69825498701915) (lf 3522869)) (node (lf 794641) (lf 1859779) (lf 1958123) (lf 3178861))) (node (node (node (lf 1122313) (lf 125354795368476) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 1679501) (lf 8523849851)) (node (node (lf 12013707411) (lf 13087719478) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 1728709) (lf 3416479)) (node (node (lf 101715094446217) (lf 138553766936676) (lf 101715094446217) (lf 101715094446217)) (lf 68723570860085) (lf 17114603743) (lf 3522881)) (node (lf 55528894275589) (lf 15369543813) (lf 139104127590605) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 10939924496) (lf 1335429) (lf 1335429)) (lf 56627600613383) (lf 127008023044231) (lf 140203773452495)) (node (node (lf 110510650499205) (lf 15033172003) (lf 110510650499205) (lf 110510650499205)) (lf 3288719399) (lf 14966972559) (lf 141304224653501)) (node (node (lf 86321931657349) (lf 15435874371) (lf 86321931657349) (lf 86321931657349)) (lf 1499191) (lf 999917328870719638) (lf 3490077)) (node (node (lf 4093878293) (lf 17047683198) (lf 4093878293) (lf 4093878293)) (lf 4228341815) (lf 1603340847750594628) (lf 3178833))) (node (node (node (lf 9463472261) (lf 10200834072) (lf 9463472261) (lf 9463472261)) (lf 8486285992611741450374) (lf 114912455598217) (lf 141303419363537)) (node (node (lf 112710479126669) (lf 11274838056) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 114912858284177) (lf 1153061709118554334)) (node (node (lf 47832447000599) (lf 126457259802696) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297269) (lf 1794205) (lf 3244331)) (node (lf 122058542629014) (lf 516157) (lf 127008828350631) (lf 3539297))) (node (node (node (lf 4764917767) (lf 138548666662936) (lf 4764917767) (lf 4764917767)) (lf 828759099802173604) (lf 1053962173398220994) (lf 2056403)) (node (node (lf 792713258540826760) (lf 109963242962996) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030833321) (lf 8855446076609906966672) (lf 1157564759124345056)) (node (node (lf 118209782145171) (lf 126458870415456) (lf 118209782145171) (lf 118209782145171)) (lf 12819341499) (lf 69825364451415) (lf 3473719)) (node (lf 417827) (lf 55530236715013) (lf 68727060930661) (lf 3342703))) (node (node (node (lf 22541666164741) (lf 16644276252) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 6376005711) (lf 8523833403)) (node (node (lf 12013756563) (lf 125356540198966) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 14094467220) (lf 3383707)) (node (node (lf 828746454143238280) (lf 131956831289446) (lf 828746454143238280) (lf 828746454143238280)) (lf 8389107757) (lf 140202699579599) (lf 3293509)) (node (lf 125905692598437) (lf 56630151028807) (lf 9298226494919463764140) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 9664225296) (lf 1597575) (lf 1597575)) (lf 88859811084653856798556166) (lf 8486466157489704943750) (lf 8855513644349823500462)) (node (node (lf 92919001391241) (lf 1335403) (lf 92919001391241) (lf 92919001391241)) (lf 7449468967) (lf 62127843434569) (lf 1720444884832075870)) (node (node (lf 10268876933) (lf 1597547) (lf 10268876933) (lf 10268876933)) (lf 1396149973036613654) (lf 8255135771) (lf 3309861)) (node (lf 12684861595) (lf 8523341871) (lf 129757741859012) (lf 3408215))) (node (node (node (lf 10000375941) (lf 100065759117336) (lf 10000375941) (lf 10000375941)) (lf 22542605918217) (lf 110514207752328) (lf 1153054011731837136)) (node (node (lf 1216014781417381894) (lf 123156577386536) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 3288703017) (lf 123709085556937) (lf 1148555359906676926)) (node (node (lf 10256777027746147745798) (lf 138551887888456) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 101716973658265) (lf 15101173917) (lf 3457325)) (node (lf 1946361873) (lf 1597507) (lf 127008761233574) (lf 3457381))) (node (node (node (lf 11208302727) (lf 92369446043676) (lf 11208302727) (lf 11208302727)) (lf 828759099802157192) (lf 7315497029) (lf 1728691)) (node (node (lf 936845489248256136) (lf 126455917625396) (lf 936845489248256136) (lf 936845489248256136)) (lf 1080961229026328720) (lf 6107586579) (lf 3195139)) (node (node (lf 118209782145159) (lf 16644833376) (lf 118209782145159) (lf 118209782145159)) (lf 12819325083) (lf 123710025195735) (lf 3391803)) (node (lf 1859747) (lf 125907840344261) (lf 68727060930605) (lf 3457393))) (node (node (node (lf 40134926016521) (lf 11275624488) (lf 40134926016521) (lf 40134926016521)) (lf 7315234853) (lf 5302181903) (lf 17114816731)) (node (node (lf 29138736029715) (lf 131953610063926) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136125476) (lf 52232641372183) (lf 3244303)) (node (node (lf 1270064574820999186) (lf 16107044971) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 68723570810909) (lf 9371954918371161194702) (lf 3408201)) (node (lf 99517413499013) (lf 56630687948871) (lf 62129856897071) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (lf 8412490009117514285188) (lf 113812943986823) (lf 110620845065368920025317422)) (node (node (lf 92918464454791) (lf 548899) (lf 92918464454791) (lf 92918464454791)) (lf 11879686285) (lf 14966989007) (lf 208915598884972)) (node (node (lf 10182728842672787832836) (lf 13423370312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 101716973740181) (lf 12617996332616565440534) (lf 3277079)) (node (node (lf 14698127515) (lf 16913358972) (lf 14698127515) (lf 14698127515)) (lf 139100905971885) (lf 140752589668560) (lf 3162443))) (node (node (node (lf 872488965) (lf 125353990062096) (lf 872488965) (lf 872488965)) (lf 127005875314855) (lf 12101424440460528091144) (lf 62129856946225)) (node (node (lf 7379454313395251101828) (lf 2031779) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702671) (lf 53331750363153) (lf 141304358985967)) (node (node (lf 12147925125) (lf 16912449603) (lf 12147925125) (lf 12147925125)) (lf 855785096552530086) (lf 14967070931) (lf 3408169)) (node (lf 14966546583) (lf 17114325179) (lf 1892455) (lf 3211615))) (node (node (node (lf 13221798021) (lf 123155503644696) (lf 13221798021) (lf 13221798021)) (lf 1333091880732508168) (lf 12175328519692063703106) (lf 1007699)) (node (node (lf 11745222791) (lf 131952670539816) (lf 11745222791) (lf 11745222791)) (lf 62125695639569) (lf 132505178579089) (lf 141304358969569)) (node (node (lf 12282175639) (lf 14362173526) (lf 12282175639) (lf 12282175639)) (lf 1116994424628740264) (lf 1135030266031079580) (lf 3424565)) (node (lf 794653) (lf 1614019) (lf 876643) (lf 3457383))) (node (node (node (lf 13355901063) (lf 109961632350236) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 15906480325) (lf 2039992)) (node (node (lf 82814444134824463330082835) (lf 138550545711156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959873587) (lf 14698602707) (lf 3318163)) (node (node (lf 1261021641035644936) (lf 15772450916) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1548349) (lf 15101321431) (lf 3408193)) (node (lf 55528894308389) (lf 15369609413) (lf 139104396091621) (lf 3391859)))) (node (node (node (node (lf 9518817198302440767492) (lf 83572547584016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 127008023109831) (lf 132507192058031)) (node (node (lf 110512261111943) (lf 13423108168) (lf 110512261111943) (lf 110512261111943)) (lf 15906218149) (lf 16040714439) (lf 208915598770236)) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (lf 828761849185206420) (lf 122060220809366) (lf 3522841)) (node (node (lf 981886983818403986) (lf 138554572243056) (lf 981886983818403986) (lf 981886983818403986)) (lf 1135011022429847708) (lf 8634112179769926238370) (lf 3293515))) (node (node (node (lf 2483200005) (lf 138548129792016) (lf 2483200005) (lf 2483200005)) (lf 127005875298439) (lf 114912455614661) (lf 1657386792527724592)) (node (node (lf 95117487743109) (lf 17046986878) (lf 95117487743109) (lf 95117487743109)) (lf 16040452263) (lf 101553901350691461298487312) (lf 141304358887615)) (node (node (lf 47830433718291) (lf 117661166649416) (lf 47830433718291) (lf 47830433718291)) (lf 855784546461073558) (lf 1843419) (lf 3522857)) (node (lf 14966841495) (lf 17114325167) (lf 1612345298024710182) (lf 3473761))) (node (node (node (lf 2617319431) (lf 15771828248) (lf 2617319431) (lf 2617319431)) (lf 101716168335497) (lf 1695939) (lf 679987)) (node (node (lf 1140973577) (lf 100067638165556) (lf 1140973577) (lf 1140973577)) (lf 132503030849705) (lf 132506252353681) (lf 141303956250849)) (node (node (lf 118209782161559) (lf 138552827412566) (lf 118209782161559) (lf 118209782161559)) (lf 8254906427) (lf 53332690001999) (lf 3359031)) (node (lf 1335331) (lf 1613893) (lf 1925347) (lf 3309933))) (node (node (node (lf 22541666164743) (lf 126454307012636) (lf 22541666164743) (lf 22541666164743)) (lf 1925295) (lf 15906480269) (lf 8389615707)) (node (node (lf 14161191059) (lf 109963377180726) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 1728661) (lf 3449251)) (node (node (lf 828746454143238280) (lf 139653278580836) (lf 828746454143238280) (lf 828746454143238280)) (lf 4094074925) (lf 140202699612375) (lf 3547567)) (node (lf 88255274378863047984037892) (lf 8412634141899923931268) (lf 139104127590573) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 92368640737296) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 7896134315035445444742) (lf 140203773452463)) (node (node (lf 92919001325701) (lf 15033720928) (lf 92919001325701) (lf 92919001325701)) (lf 4228259887) (lf 16040714383) (lf 17249050813)) (node (node (lf 99516339658901) (lf 15436636262) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973036711974) (lf 1794139) (lf 3178789)) (node (node (lf 10478020865789331144716) (lf 139654889193596) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 8523341883) (lf 1603340847750594596) (lf 3211601))) (node (node (node (lf 10000343173) (lf 10939990040) (lf 10000343173) (lf 10000343173)) (lf 8486322024707295297670) (lf 114362699792580) (lf 141303419363505)) (node (node (lf 112711552868493) (lf 13087604776) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 132506252353743) (lf 1153061709118554302)) (node (node (lf 47832446984211) (lf 13422649416) (lf 47832446984211) (lf 47832446984211)) (lf 101717107875993) (lf 1843405) (lf 3260715)) (node (lf 122058542629006) (lf 516145) (lf 131407143297191) (lf 3375461))) (node (node (node (lf 4765048839) (lf 139648178307096) (lf 4765048839) (lf 4765048839)) (lf 792726454291169416) (lf 1679437) (lf 2056371)) (node (node (lf 936828446616682632) (lf 117659824472116) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030833297) (lf 1728595) (lf 1157563659344281824)) (node (node (lf 12282159239) (lf 15033262176) (lf 12282159239) (lf 12282159239)) (lf 12685107355) (lf 69825364418639) (lf 3506487)) (node (lf 1351843) (lf 11953832472922519257092) (lf 62129722662989) (lf 3375473))) (node (node (node (lf 40133852209157) (lf 138548935098396) (lf 40133852209157) (lf 40133852209157)) (lf 3288703013) (lf 7449747535) (lf 8255135803)) (node (node (lf 14161240211) (lf 126456051843126) (lf 14161240211) (lf 14161240211)) (lf 6863008549520194945170) (lf 1761367) (lf 3211529)) (node (node (lf 101165338640520) (lf 16644882534) (lf 101165338640520) (lf 101165338640520)) (lf 8389107741) (lf 14967038159) (lf 3342661)) (node (lf 99517145063557) (lf 56630687899719) (lf 1957999) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 13087408144) (lf 1335443) (lf 1335443)) (lf 88859811120685952352403462) (lf 1646665) (lf 9372026984762365821102)) (node (node (lf 110511187435657) (lf 1925283) (lf 110511187435657) (lf 110511187435657)) (lf 7449600047) (lf 62128917192783) (lf 1720444884832075838)) (node (node (lf 12147957909) (lf 16107044931) (lf 12147957909) (lf 12147957909)) (lf 101717107957927) (lf 1827035) (lf 3211559)) (node (lf 10537312397) (lf 69823216705591) (lf 129757741858980) (lf 3424599))) (node (node (node (lf 11074117765) (lf 10201096216) (lf 11074117765) (lf 11074117765)) (lf 26940786647049) (lf 114362699792520) (lf 1153054011731837104)) (node (node (lf 9731956871) (lf 125355600674856) (lf 9731956871) (lf 9731956871)) (lf 62125695672361) (lf 132505178579145) (lf 141304359002361)) (node (node (lf 10268893331) (lf 139651399532616) (lf 10268893331) (lf 10268893331)) (lf 136901614280873) (lf 16980385949) (lf 3457327)) (node (lf 237593) (lf 565315) (lf 130857387475110) (lf 3539301))) (node (node (node (lf 13355786375) (lf 98966515908636) (lf 13355786375) (lf 13355786375)) (lf 483373) (lf 14027432133) (lf 137454121795762)) (node (node (lf 936845489248239752) (lf 12080472116) (lf 936845489248239752) (lf 936845489248239752)) (lf 1466419) (lf 12470404365078690807826) (lf 3227907)) (node (node (lf 7896026202252887867526) (lf 138553498501216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16845889723) (lf 140202833862875) (lf 3522875)) (node (lf 1351717) (lf 112713432342661) (lf 68726792429645) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 12080021539) (lf 40134926082057) (lf 40134926082057)) (lf 7315365933) (lf 7449862223) (lf 17114816699)) (node (node (lf 29139004465171) (lf 16644489270) (lf 29139004465171) (lf 29139004465171)) (lf 1387141674136125460) (lf 1540282755446358086) (lf 3490067)) (node (node (lf 1270064576834273307) (lf 16108052592) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 95509714816837451367415836) (lf 1843297) (lf 3424585)) (node (lf 125906229502117) (lf 56630687883271) (lf 69826572574799) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (lf 8412526037914533249156) (lf 127008023060679) (lf 110621361574202983892762670)) (node (node (lf 110510650499207) (lf 1597475) (lf 110510650499207) (lf 110510650499207)) (lf 15906250925) (lf 16040730831) (lf 1711436586065690684)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (lf 101716973625493) (lf 122609976631495) (lf 3293463)) (node (node (lf 120407060603027) (lf 17046683755) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971869) (lf 1859683) (lf 3195211))) (node (node (node (lf 1409359877) (lf 126453501706256) (lf 1409359877) (lf 1409359877)) (lf 127004935774343) (lf 1477220814650114056) (lf 1657386792662171728)) (node (node (lf 7379454317793297612932) (lf 16912449571) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16040468655) (lf 62127843385361) (lf 141304358985951)) (node (node (lf 6641530511650192507012) (lf 16913031292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855785096552530070) (lf 16846151899) (lf 3424553)) (node (lf 14966546575) (lf 12819292335) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 125354526933016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1333091880732491784) (lf 1695949) (lf 1007667)) (node (node (lf 13892706439) (lf 16644374568) (lf 13892706439) (lf 13892706439)) (lf 7583703057) (lf 132506252353737) (lf 141304358904033)) (node (node (lf 14429659287) (lf 15772336214) (lf 14429659287) (lf 14429659287)) (lf 1116994424628641944) (lf 1826911) (lf 3473717)) (node (lf 204817) (lf 1630403) (lf 1007723) (lf 3506535))) (node (node (node (lf 13356032135) (lf 117658213859356) (lf 13356032135) (lf 13356032135)) (lf 1925293) (lf 13758931085) (lf 17181909176)) (node (node (lf 10134659219) (lf 139650057355316) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 14430134419) (lf 3326211)) (node (node (lf 101715094462613) (lf 131956697071716) (lf 101715094462613) (lf 101715094462613)) (lf 4094124085) (lf 140202833862863) (lf 3440961)) (node (lf 55528088969221) (lf 13758931077) (lf 132507057823949) (lf 3424627)))) (node (node (node (node (lf 1106053) (lf 85771570872336) (lf 1106053) (lf 1106053)) (lf 30239321546759) (lf 118211393151111) (lf 140203907735759)) (node (node (lf 84122371432581) (lf 14362001443) (lf 84122371432581) (lf 84122371432581)) (lf 15906349229) (lf 13893165199) (lf 17249050875)) (node (node (lf 10537312403) (lf 15301640259) (lf 10537312403) (lf 10537312403)) (lf 846776247694688404) (lf 118211594469526) (lf 3195163)) (node (node (lf 1286173) (lf 139654083887216) (lf 1286173) (lf 1286173)) (lf 1135011022027194524) (lf 1876069) (lf 3342667))) (node (node (node (lf 4630683653) (lf 139647641436176) (lf 4630683653) (lf 4630683653)) (lf 6715398561535624495238) (lf 110514274869385) (lf 141303419363565)) (node (node (lf 112709673787525) (lf 98967321215016) (lf 112709673787525) (lf 112709673787525)) (lf 16040583343) (lf 123709085573321) (lf 141304358756543)) (node (node (lf 30238247673863) (lf 123158724870216) (lf 30238247673863) (lf 30238247673863)) (lf 101717107974313) (lf 15101288605) (lf 3162411)) (node (lf 104463940632718) (lf 1144019321196298414) (lf 1612349146650951718) (lf 3490145))) (node (node (node (lf 4764803079) (lf 131951596797976) (lf 4764803079) (lf 4764803079)) (lf 101716168319113) (lf 1794255) (lf 1666398938913718322)) (node (node (lf 114908697059465) (lf 12080144436) (lf 114908697059465) (lf 114908697059465)) (lf 132503030849681) (lf 8855446076609906966728) (lf 1157564759124410608)) (node (node (lf 12282159251) (lf 139652339056726) (lf 12282159251) (lf 12282159251)) (lf 8254873627) (lf 69825498701911) (lf 3408183)) (node (lf 303139) (lf 55530505183301) (lf 2056427) (lf 3211631))) (node (node (node (lf 40133852209159) (lf 10469859356) (lf 40133852209159) (lf 40133852209159)) (lf 1532067) (lf 1695823) (lf 8389615675)) (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (lf 12550856883) (lf 14161584277) (lf 3514795)) (node (node (lf 84122707067016) (lf 15435915366) (lf 84122707067016) (lf 84122707067016)) (lf 4094074909) (lf 14967070935) (lf 3178821)) (node (lf 88255274414894044026257412) (lf 1630279) (lf 130307497500845) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 98965710602256) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 8486430125394151096454) (lf 131407143362735)) (node (node (lf 110511187370117) (lf 15302156388) (lf 110511187370117) (lf 110511187370117)) (lf 7449485359) (lf 8781650092566125265038) (lf 1153060609606910140)) (node (node (lf 10537345173) (lf 876611) (lf 10537345173) (lf 10537345173)) (lf 1396149973036711958) (lf 6376087635) (lf 3195173)) (node (lf 103914386186389) (lf 4228309039) (lf 1603336999258325028) (lf 3277139))) (node (node (node (lf 11074084997) (lf 92369177608216) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 936859236700815496) (lf 141303419347153)) (node (node (lf 95118293049477) (lf 109962437656616) (lf 95118293049477) (lf 95118293049477)) (lf 62125695688745) (lf 123709085573265) (lf 1153061709118423230)) (node (node (lf 47832446984199) (lf 131954818023496) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297257) (lf 2072801) (lf 3309867)) (node (lf 122058542596238) (lf 499761) (lf 130857387704518) (lf 3391845))) (node (node (node (lf 9597689991) (lf 10469269532) (lf 9597689991) (lf 9597689991)) (lf 828755251310133384) (lf 5436448837) (lf 1859795)) (node (node (lf 7674638247921714299016) (lf 123157382692916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030800529) (lf 6107619411) (lf 3162371)) (node (node (lf 14429642887) (lf 15772418144) (lf 14429642887) (lf 14429642887)) (lf 16845873339) (lf 12913153249393756520526) (lf 3522871)) (node (lf 1368227) (lf 11953940561512599404548) (lf 62129722662957) (lf 3408241))) (node (node (node (lf 40134925950981) (lf 139648446742556) (lf 40134925950981) (lf 40134925950981)) (lf 4094042157) (lf 6375989319) (lf 17114833147)) (node (node (lf 7748434236364146507923) (lf 12214689846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 52232641470487) (lf 3293449)) (node (node (lf 101165338624136) (lf 138553901154406) (lf 101165338624136) (lf 101165338624136)) (lf 33538661785629) (lf 17114587351) (lf 3227975)) (node (lf 125906229469349) (lf 47833655336967) (lf 69826572574823) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 109960827043856) (lf 1597587) (lf 1597587)) (lf 100617059377319) (lf 44535120453701) (lf 9372022478413690945710)) (node (node (lf 110512261177481) (lf 16107044899) (lf 110512261177481) (lf 110512261177481)) (lf 91277957943850287122137102) (lf 62127843418185) (lf 1720444884831944766)) (node (node (lf 99516339626117) (lf 16107724912) (lf 99516339626117) (lf 99516339626117)) (lf 105015777091751) (lf 1794259) (lf 3227943)) (node (lf 12684861581) (lf 69823216672815) (lf 125909249589412) (lf 3473751))) (node (node (node (lf 13221601413) (lf 13087473688) (lf 13221601413) (lf 13221601413)) (lf 10920688686960707141640) (lf 114362699776136) (lf 1085498367919390896)) (node (node (lf 11745239183) (lf 126455112319016) (lf 11745239183) (lf 11745239183)) (lf 7583703085) (lf 114912724066449) (lf 141304359002353)) (node (node (lf 100615582834835) (lf 123159664394326) (lf 100615582834835) (lf 100615582834835)) (lf 136901614280857) (lf 2072781) (lf 3211569)) (node (lf 6509797401) (lf 581699) (lf 1071983720075411622) (lf 3359079))) (node (node (node (lf 11208351879) (lf 100066027552796) (lf 11208351879) (lf 11208351879)) (lf 10994736881380318609442) (lf 1712333) (lf 2097401)) (node (node (lf 1204243) (lf 15772057652) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 1761491) (lf 3252619)) (node (node (lf 1253401) (lf 139653010145376) (lf 1253401) (lf 1253401)) (lf 12550824091) (lf 15101321435) (lf 3277117)) (node (lf 29140078370853) (lf 15369576645) (lf 68726792429613) (lf 3506545))) (node (node (node (lf 79790579942186610048679940) (lf 12080930868) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 90673421238059478307602444) (lf 7449731087) (lf 16846119099)) (node (node (lf 29139004497941) (lf 138550679928886) (lf 29139004497941) (lf 29139004497941)) (lf 1387137825643986964) (lf 1540282755446358038) (lf 3178773)) (node (node (lf 1270064576834265106) (lf 2031723) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 103916399665309) (lf 193520556818512) (lf 3457353)) (node (lf 125905692565637) (lf 98530627489893313900199942) (lf 69826572574767) (lf 3359103))))) (node (node (node (node (node (lf 548871) (lf 3506559) (lf 548871) (lf 548871)) (lf 1368103) (lf 118210990497927) (lf 140203907735783)) (node (node (lf 92919001325703) (lf 1335363) (lf 92919001325703) (lf 92919001325703)) (lf 12684992677) (lf 14027448463) (lf 208915598884924)) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163571364) (lf 122609976533143) (lf 3408153)) (node (node (lf 12550627475) (lf 17047576702) (lf 12550627475) (lf 12550627475)) (lf 1135011022429913260) (lf 6913040483) (lf 3244363))) (node (node (node (lf 2483101701) (lf 131951059927056) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 1477224663142154248) (lf 1657386792662171696)) (node (node (lf 24740957888517) (lf 16912769148) (lf 24740957888517) (lf 24740957888517)) (lf 12819226791) (lf 62128917192721) (lf 141304358985919)) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (lf 828762948696850582) (lf 14967070875) (lf 3457321)) (node (lf 14966841499) (lf 140200551833775) (lf 1612349146651181126) (lf 3375457))) (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 101716168335525) (lf 1679555) (lf 811091)) (node (node (lf 13892968591) (lf 138549740404776) (lf 13892968591) (lf 13892968591)) (lf 91882494582086001678942224) (lf 123709085524113) (lf 141304224751857)) (node (node (lf 100615582834823) (lf 131955757547606) (lf 100615582834823) (lf 100615582834823)) (lf 1116994424494424216) (lf 53332690034775) (lf 3506485)) (node (lf 794649) (lf 1728707) (lf 1941739) (lf 3539303))) (node (node (node (lf 7305658333200028598407) (lf 123155772080156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433763) (lf 1941709) (lf 2056315)) (node (node (lf 10403094675) (lf 12214362166) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 14698569875) (lf 3350935)) (node (node (lf 101715094462601) (lf 16644866148) (lf 101715094462601) (lf 101715094462601)) (lf 8389107771) (lf 15101321423) (lf 3473729)) (node (lf 55528894341157) (lf 125907840311429) (lf 132507057823917) (lf 3539315)))) (node (node (node (node (lf 1204357) (lf 9663963152) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 127007486173319) (lf 140203907735727)) (node (node (lf 92918464454789) (lf 14362632278) (lf 92918464454789) (lf 92918464454789)) (lf 15906218125) (lf 16040845519) (lf 17249050861)) (node (node (lf 12147925139) (lf 15302418532) (lf 12147925139) (lf 12147925139)) (lf 846777897163456660) (lf 122060220711062) (lf 3293467)) (node (node (lf 1946378261) (lf 16913465468) (lf 1946378261) (lf 1946378261)) (lf 1564735) (lf 59930162274341) (lf 3359055))) (node (node (node (lf 4630814725) (lf 85772107743256) (lf 4630814725) (lf 4630814725)) (lf 8486322024707362447522) (lf 114912455614601) (lf 132507192107217)) (node (node (lf 95118293082253) (lf 100066832859176) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 132505178595529) (lf 140204578824383)) (node (node (lf 47830433718279) (lf 125357748158536) (lf 47830433718279) (lf 47830433718279)) (lf 101717107974297) (lf 2072795) (lf 3195179)) (node (lf 122056126677134) (lf 4228358193) (lf 13208364209366475784230) (lf 3514795))) (node (node (node (lf 2617434119) (lf 16644243480) (lf 2617434119) (lf 2617434119)) (lf 6789194545579406164104) (lf 1794243) (lf 2056419)) (node (node (lf 97316510998665) (lf 13087703092) (lf 97316510998665) (lf 97316510998665)) (lf 97318390276241) (lf 8855378520966094717072) (lf 1157564759124410592)) (node (node (lf 14429642899) (lf 125359358771296) (lf 14429642899) (lf 14429642899)) (lf 94905178124558541550665754) (lf 69825498701903) (lf 3424567)) (node (lf 319523) (lf 42336097181701) (lf 1941613) (lf 3285391))) (node (node (node (lf 40134925950983) (lf 131951865233436) (lf 40134925950983) (lf 40134925950983)) (lf 1053944579064430754) (lf 5436465223) (lf 8523833435)) (node (node (lf 14161207443) (lf 123157516910646) (lf 14161207443) (lf 14161207443)) (lf 12282388627) (lf 1613973) (lf 3547567)) (node (node (lf 101165338640532) (lf 15772467302) (lf 101165338640532) (lf 101165338640532)) (lf 8389107765) (lf 17114587355) (lf 3227973)) (node (lf 95119098552453) (lf 47834058006599) (lf 9298240007368015970476) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 100065222246416) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 8486466154191170060422) (lf 140203773255855)) (node (node (lf 110512261111941) (lf 15436374118) (lf 110512261111941) (lf 110512261111941)) (lf 4228243495) (lf 1712209) (lf 2089087)) (node (node (lf 99516071190661) (lf 1925187) (lf 99516071190661) (lf 99516071190661)) (lf 1396146124410372118) (lf 6376087579) (lf 3227941)) (node (lf 10537361549) (lf 8523341879) (lf 1603340847750348836) (lf 3359063))) (node (node (node (lf 13221568645) (lf 98966247473176) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 936859236700815496) (lf 141303419347121)) (node (node (lf 918828892453707908) (lf 117659019165736) (lf 918828892453707908) (lf 918828892453707908)) (lf 7583703087) (lf 132505178595473) (lf 1153061708313116862)) (node (node (lf 10256632912558071889926) (lf 16644636744) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 136901614297241) (lf 1843357) (lf 3326251)) (node (lf 999903581216882830) (lf 175926021685296) (lf 130857387704486) (lf 3424613))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 10134560903) (lf 10134560903)) (lf 828759099802173576) (lf 7315529805) (lf 1859763)) (node (node (lf 936845489248256140) (lf 125356405981236) (lf 936845489248256140) (lf 936845489248256140)) (lf 1080961229026328744) (lf 5839151123) (lf 3187075)) (node (node (lf 14429905047) (lf 131956428636256) (lf 14429905047) (lf 14429905047)) (lf 12819325107) (lf 12913288357932669026382) (lf 3359035)) (node (lf 1466531) (lf 13758963909) (lf 68727060930637) (lf 3441009))) (node (node (node (lf 22541666230281) (lf 11274616867) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 7449731143) (lf 16980599003)) (node (node (lf 1220629) (lf 15772074038) (lf 1220629) (lf 1220629)) (lf 33538661834789) (lf 47834326425623) (lf 3326217)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (lf 68723570810925) (lf 17114587343) (lf 3375433)) (node (lf 125905424130181) (lf 56629748359175) (lf 62129856897103) (lf 3441021)))) (node (node (node (node (lf 873787397950718084) (lf 117657408552976) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 40136939708425) (lf 1974385)) (node (node (lf 110512261243017) (lf 16107462768) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 62128917192781) (lf 1720444884026638398)) (node (node (lf 10537312389) (lf 2031683) (lf 10537312389) (lf 10537312389)) (lf 105015777091735) (lf 2056411) (lf 3309863)) (node (lf 846763051944411276) (lf 12819325111) (lf 1062975421309026468) (lf 3490135))) (node (node (node (lf 11074183301) (lf 109961363914776) (lf 11074183301) (lf 11074183301)) (lf 1333091880732508196) (lf 647235) (lf 1153054011731607728)) (node (node (lf 13892722831) (lf 11275165736) (lf 13892722831) (lf 13892722831)) (lf 3288670225) (lf 132506252353741) (lf 141304359002337)) (node (node (lf 118207768879251) (lf 125358687682646) (lf 118207768879251) (lf 118207768879251)) (lf 136901614182553) (lf 1679517) (lf 3375413)) (node (lf 237585) (lf 680003) (lf 893035) (lf 3408231))) (node (node (node (lf 13355835527) (lf 10469531676) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 15906513101) (lf 17181909176)) (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 1794259) (lf 3260675)) (node (node (lf 1677910037) (lf 126459138850916) (lf 1677910037) (lf 1677910037)) (lf 16845856923) (lf 123710025162959) (lf 3350935)) (node (lf 55528357437477) (lf 13490495621) (lf 110016382146554406048989228) (lf 3539313))) (node (node (node (lf 79791760533807327459983364) (lf 12214255651) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 100949364644900102929432590) (lf 9372081034554964132026)) (node (node (lf 29138736029701) (lf 139650191573046) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136010772) (lf 1540278906820018198) (lf 3293461)) (node (node (lf 10537361555) (lf 2031851) (lf 10537361555) (lf 10537361555)) (lf 139100906021045) (lf 17248821471) (lf 3490121)) (node (lf 125906229436549) (lf 118211393167559) (lf 69826438291535) (lf 3383707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21c24cac3f309f5 0x23400f49978a82 0xe0418749998102 0xc924cdc11d03f2) (w 0x7cc187499d85ce 0x19a434e499f823a 0x268e321869c9343 0x26960448095003d)) (q (w 0x1f543dac7f50f69 0x26a62b88508934f 0x1ddc4d5c7ff0f2d 0xfcc2128501135b) (w 0x26c63ff874a935f 0x1ea44d9c7f50fe5 0xc4a4dbc683136b 0x7ac12e839d0412))) (q (q (w 0x1b5c36e87130e62 0x26e600586d50db6 0x16da064c2af0191 0x17d434d49bb8cae) (w 0x26fe32886b0937b 0x270634e86450629 0x1bac37688030ea6 0x11424e1c79b0f3e)) (q (w 0x13f24e2c5670aba 0xb7418a49c78c96 0x272e0a2850a9393 0x1fc44e6c7ff0ff9) (w 0x5fc085819e939f 0x4ec0a0801e93a3 0x157c1ff850e93a7 0x275e1ef84f093ab)))) (q (q (q (w 0x276e32889d98246 0x1a0c4eec9b30fa9 0x3f417d49df8c4a 0x278e19d866293c3) (w 0x1d8a4f2c5870b4d 0x1fbc3c249e78fea 0x27ae3ff87a693d3 0x1f8432649ed8ffa)) (q (w 0xcf446247e18de2 0x1aec32e43398672 0x1d0e3f5874293df 0x27c626e85750a15) (w 0x27ce3e187db0f39 0xca24fac9b10e7d 0xea419249f78752 0x27ae4f5879693f3))) (q (q (w 0x1eb24fdc6f10e7d 0x279c3a047ad8f5e 0x14641a6817c93fb 0xd36202850c82fb) (w 0x1a6228cc5630a15 0x201a4ffc4fb0c86 0xcfc4704a018dda 0x1a5219cc339115a)) (q (w 0x101c2874a038cea 0x281e1cb869c940b 0x1d82504c33b0cc9 0x1fbc3864a0b8ffe) (w 0x28363ff87f08e1b 0x2162380c701026d 0x216a507c871067e 0x1d2c1894a118236))))) (q (q (q (q (w 0x28563ff87d29427 0x46c4654a178f7a 0x286e08d88e09433 0x1c42371c6e30e09) (w 0x46c47247058dda 0x28761ee88d68e23 0x1e2a50fc9a70c55 0x97422187350f4a)) (q (w 0x43c17583089443 0x2896087801e9447 0x11e623c847d13fd 0x11f612e86e70e6d) (w 0x165239bc9a309f5 0x15d44e549ff8c92 0x284608a8a109397 0x289e298853f08a1))) (q (q (w 0x28a621c845b0875 0x1d02515c27f04dd 0x248400f4a2d8fea 0xe1418449219146) (w 0xe841374a2f85ce 0x282e50587fc9463 0x952519c6bb0cbd 0x143a51ac1d303aa)) (q (w 0x1ffc3de4a378ac6 0x1a7251dc7b31473 0x19641934a3d8cde 0x290651d85aa947f) (w 0x160a39ac73504b9 0xcfc4ac4a438ad2 0x28543fe4a459172 0x1a6a523c629142b)))) (q (q (q (w 0x11842284a49942a 0x268c27e4a4b8a36 0x52409f801e949b 0x223c48389d2949f) (w 0xc9c44049d3828a 0x1fda528c1d503ae 0x294e17d87438e86 0x1fda52ac5751275)) (q (w 0x1d0c3434a578fd6 0x289252dc2ff14b3 0x147c32d4a258246 0x297e22e843c94bb) (w 0x138422889a507ae 0x18f436849a589be 0x14bc28f86b90be2 0xf7421584510a36))) (q (q (w 0xf144d284f107ae 0x464084801e8857 0x10ae1e2842b134b 0x5d2530c09b02d9) (w 0x59c0da4a6380d2 0x29960e4881f01b2 0x289c1f2851f0a85 0xbcc32d8a6789e2)) (q (w 0x13742854a69949e 0x59409f8a6894d7 0x269452584f094d3 0x1494352867e934b) (w 0x1a12525c26b04d2 0x5fc4cc4a6d939e 0x29be4d887f09333 0x29c626e89a50a15)))))) (q (q (q (q (q (w 0x15d44e586510d71 0x1a1c537831294e7 0x293a537c669072e 0x59626e816514ce) (w 0x293e41b83311071 0x293c19b833d1195 0xbcc346865a949f 0x1a3626e8a71027e)) (q (w 0x299e116826904d6 0x7a53ac3970625 0x211253bc111020a 0x29e62e785d10b36) (w 0x1fca53dc1c3105d 0x1fd439149e793ce 0xbe411f8a7d8e82 0x5d253fc1e30582))) (q (q (w 0x149c2bc4a818222 0x6d40d684890a4f 0x2a162008a269507 0x1940ea84010855) (w 0x1fb4396442b8b66 0x2a1e081825d0dfa 0x196a544c3dd0b39 0x1bbc3fd4a8b8cfa)) (q (w 0x2a3e52c82f8951b 0x289c53d4a9186f2 0x2a4e42583c50802 0x1d2c18b81270369) (w 0x214c3f886a70de2 0xb741b78a6f0d0e 0x214433382071072 0x76c53c4a95906e)))) (q (q (q (w 0x1284160823f0c56 0x19fc1af81b6952f 0x1f5454b884d0d82 0x1a1c3f986e90e46) (w 0xcd418e883506de 0x15044288a950642 0x289c226848d0912 0x16c410383c50cce)) (q (w 0x198c549883f1096 0x70c41788370cba 0x110c4f487cc952b 0x1fc434347cd8c06) (w 0x1e5c54dc6f11533 0x153433484fb153b 0x122435c8853153f 0x134c26e88410826))) (q (q (w 0xd0418e831b0cb6 0x1941f683c506de 0x8fa18ec83710a2 0xf145134aa183b6) (w 0x2a961a086629547 0x16cc11a85410639 0x20bc54a86630b62 0x1cda18eca930386)) (q (w 0x1bac37688030f3e 0x1534189874f0ea6 0x3644054737872e 0x1bc43b083b7058a) (w 0xe3c1b783130e96 0x1b0435c8851109a 0xb7439b88530d76 0x92c11182491072))))) (q (q (q (q (w 0x1224420831d106a 0x2a8c24684810816 0x20dc0e1882f152a 0x212c2d9820707da) (w 0x1a0a18ec65d0cc6 0x76c3748a790fe6 0xb0454b823f0faa 0xf2c18284f0952b)) (q (w 0x1dfc315842114f2 0x1ca437586ed0fae 0x19443338a950e4a 0x21441f684890d72) (w 0x1bae42682c10942 0x1bac376caa314f5 0x212c10386bb0d82 0xa9c41a865d107e))) (q (q (w 0x198c19d8331045a 0x1bb2375c06503aa 0x1fac3cd46ed9096 0x13ec53cc8030f37) (w 0x19143258a07152b 0x1bb239bc54d0e6e 0x214c39b88410816 0xc7417a8a4f0dd6)) (q (w 0x16cc10383ed0cc6 0x1dea18eca930b62 0x2a3434246eb8fd6 0x19d435846ed8eaa) (w 0x200c3f5874e8ef7 0x2a3634e83130e9f 0x1b6a549c0791015 0x2a5e00587310fd2)))) (q (q (q (w 0x16642ce828b0bdd 0x2aa633f865a954f 0x1c921c1c38304dd 0xdfc1c14aab8fd6) (w 0xe0e4db857c86ff 0xbbc32d86a70649 0x1ba43f98686936f 0x26d64da8686955b)) (q (w 0xbe2557c3e9154d 0x19042c94ab185ba 0x2ad6173830a9567 0x166255bc54d09f5) (w 0xb741894ab98bd2 0x2af60f185949577 0x6d40d783590759 0x1b9637386e4957f))) (q (q (w 0x9ba373c2eb01e9 0xc2c184839f050e 0x7a560c2e7133a 0xbb432d4ac38216) (w 0x2b1e4d587f0958b 0x1d4c564c7af0f3d 0x2b36048843c9597 0x9ba567c1e3047d)) (q (w 0x4745174ad185da 0x2b561cb8aba95a7 0x196a56bc3971519 0x19a43434ad98cee) (w 0x23c42e888f895b7 0x18fc142863895bb 0x8b256fc6390be2 0x9ba124c29f0492))))))) (q (q (q (q (q (q (w 0x2b2c18b4ae18cf6 0x2b8e2ec86849597 0x1ca4572c7af0efd 0x2ba6121842715cf) (w 0x1a12575c2c10942 0x1bbc3854aed8c46 0x1b7436d800a8e17 0x1b763788a128db7)) (q (w 0x17c2378c4670b31 0x284e31d863f08be 0x2a2a577c1810361 0x10c1004a8b89c6) (w 0x2bce03d842495e3 0x1a0a57ac47d0fa1 0x2b441924af788b2 0xc1a57cc1d5044e))) (q (q (w 0x1bbc3954afb85ce 0x1d5637787548e57 0x87c1374afd8626 0x1d263778748843f) (w 0x2bea54bca9704b9 0xcc455a4aff83f6 0x76c1e5859c956b 0x2c0e25084209603)) (q (w 0xc4a398c73104b9 0xe3c35c4b058c92 0x2c263208590960f 0x9ba3c3c7870885) (w 0x1f621bec38106fa 0x1aec4b547d98fb6 0x1b044c54b0b92d2 0x1b1c4c64b0d8d76)))) (q (q (q (w 0x1de2586cb0d1326 0xb045674b0f8f6a 0x2c4e3da87229623 0x1da431586ef0fbd) (w 0x2c5601a80a48ddf 0x1df258bc2870611 0x3c4179477d8fb6 0x1284253881c81e3)) (q (w 0x2bee1988afa9633 0x166a58dc3311339 0x191434e4b1d8bd6 0x1b5c36a800a963f) (w 0xc2401f8ac28dab 0xb9c198837d15f6 0x2b0e3ed87268daf 0xb74565cacb09fd))) (q (q (w 0x3944db4b218262 0xc2401f801f01d6 0x26de173833115f6 0x1ae2570c5cd15c1) (w 0x1b5a591c6790ade 0x114236bc1d5044e 0x19d43594b258306 0x9260ea8248964f)) (q (w 0xa6c301839315e9 0xc5a57ac6990d3a 0x71c18e4b2985ba 0x2cae1988662863b) (w 0x2cb627f864b062d 0x1972597c3e90b39 0x192c27f4b318da2 0x1d2c3cb8b2c9667))))) (q (q (q (q (w 0x90259ac131165b 0x19143434b3783c6 0x1d043f982fb1673 0x49c18b46e98dd2) (w 0x1a9429285788fe7 0x1ec59b4b3b8912 0x2cfe55e896a967b 0x2d0627082ef0cb5)) (q (w 0x4345a1c17f01e9 0x2d1e1d186b8968b 0x1cdc469840b0d19 0x8b435d826911ca) (w 0xcf419f88e311ba 0x198c32e8337149e 0xf141f681d5040e 0xc740ae85b100ca))) (q (q (w 0x36405884cc8d1b 0x2340694b4981a2 0x2d3603c8aea9697 0xc745a7c3370cc5) (w 0x2d4e271845096a3 0x1d2c5aac7ff0e41 0x197419f8a6696af 0xf140ea840b0cc6)) (q (w 0xbd418e85b100ca 0x22da346cb510d1a 0x23e2533c8af0e6e 0x198a5acc9470e6e) (w 0x2d7618e8b5b867e 0x1a403c80d9102d 0x1cdc4758b5f95d6 0x2d84532866296c3)))) (q (q (q (w 0x120424483ed16b2 0x1b1c31f4b59891a 0x299c14f82a716b2 0x7541038b5d045a) (w 0x2d4418e85b307da 0xf1434684130902 0x3644164a6780ca 0xa7c575806900f2)) (q (w 0x24ec5ae822d1192 0x75410386bb161a 0x12342408b5107da 0x197403283c50826) (w 0x10aa346c68d14ce 0x8b412f826b054e 0x198c32e833f0492 0x15ec03281d50d1a))) (q (q (w 0x5b2346cb51063a 0x20ac0a281ad1332 0xf140ea8a770392 0xfb439b894b00ca) (w 0xa9c0e18873040e 0x198c19f822d0552 0x266647e806503aa 0x1a403c8b491055)) (q (w 0x8b446382a915d6 0x24e4331833f0492 0x75410384050816 0x2c342bd806507da) (w 0xc744cc89930d82 0x2a12533cb510d1a 0x20aa53bc3c51306 0x2d34240806901b2)))))) (q (q (q (q (q (w 0x29dc49c841315d6 0x92411688c70552 0x7541038663067e 0x2c3403283c507da) (w 0x299c5a8831d1332 0x70c43949998d1a 0x1974346899914cf 0x266607381ae8d1b)) (q (w 0x6d253bc5d10d05 0x8b4542c2a9054e 0x1940ea8663067e 0x2d660ea8a709693) (w 0x2d642bc85231349 0x15ec03283c503aa 0x2d6c1164b598912 0x2d245ac826b16bb))) (q (q (w 0xc7403281d516a2 0xf142058a709693 0x2aa61798aa894e3 0x1e5c3ff87f10d05) (w 0x19a41f6854d0a02 0x18f42e78a65024e 0x9241e284130902 0x1374534479780ca)) (q (w 0xa9c21587970816 0x1b4412f82690552 0xcdc19f8249045a 0x1941e281d50cc6) (w 0xc742bd85b30b62 0x2d2417a868d0d02 0xd7c1ae865a8f2f 0xcfc134822c86bf)))) (q (q (q (w 0x4ec32d866305e6 0x2cec2bc85230286 0x1940ea85070912 0x9ac0a18b5c8a0f) (w 0x7545a485070f2e 0xc742bd85b100ca 0x49c565450785ea 0x148e1f6894d1506)) (q (w 0x3c42828a4b0cb5 0x9a40a281ad036a 0x2aa422684128a0b 0x148c09d84d30856) (w 0x75410385051506 0x15ec2d88065078a 0x23fc16e898705ea 0xa9c154826904be))) (q (q (w 0xcdc19f8249045a 0x1a0418e806503aa 0x15f2283c5070d1a 0x141c331452393d6) (w 0x110c4f487a28a0f 0x27a60548b4a8f2f 0x19ec11683a10d71 0x2d1a1d0c1d504d2)) (q (w 0x27c0ba49eb8cf6 0x2a6c5964a69867e 0x1ae433381b5024e 0xcfc11682a9054e) (w 0x1941f681d5040e 0xdbc283831d0b66 0x2a6e33183110d1a 0x2d7a554c06901b1))))) (q (q (q (q (w 0x10ac20988eb0902 0x22bc12f82a9054e 0x92447c88f7045a 0x2a6c3318337067e) (w 0xf141f681d5040e 0x1b0418e857b00ca 0x12045324a9b8a0e 0xaa4153842b0826)) (q (w 0xcfc124822d04be 0x2a6c4a28663066e 0x15ec03283c503aa 0x9ac2154a65863a) (w 0xcfc124822d04be 0x1ab42bd81d5066e 0x299424484130a0e 0x1ab618e8065078a))) (q (q (w 0x1c9c34287db0ff1 0xdbc53f8b110c8a 0x1ab43314a658ba2 0x26940b286b88d5b) (w 0x8b413582a714e2 0x198c26e8337067e 0x16cc03283c503aa 0xc7434686810af6)) (q (w 0x59628386ad0816 0x29c2283c33d0cc5 0x75428388dd028a 0x1a360b2831d00ca) (w 0x2d345758aa91029 0x10ac20988d10902 0x1941e283ed040e 0x1b0446f88dd0af6)))) (q (q (q (w 0xaa4153873711ca 0x924469822d04be 0x293c19e833f0672 0xfb40ea8207066e) (w 0x59418e815d00ca 0xa1c1c541658d1a 0x88c55a89b70742 0x1941e281d50dae)) (q (w 0x198a18ec5b30b62 0x98c1c6416582ca 0x285431343898712 0x59432e438d8d32) (w 0x17442cd894e82cb 0x1ffc3f886850b9e 0x2354098836f165a 0xe8642188ef127a))) (q (q (w 0x197a215c9f505f5 0x1234592468d8662 0xf144e281b50362 0xd0419085390d5b) (w 0xe3c0dd88750cc6 0x1c943f58765076e 0x261c49d807b0486 0xb040ae836f05ea)) (q (w 0x81c4c689931192 0xd42f682008daf 0xf6421e85990b3a 0xf7455347258972) (w 0x29944b586d70e4a 0x16c40ea82071192 0xbd4365898d130e 0x5944ae86c91326)))))))) (q (q (q (q (q (q (q (w 0x289c43a46d78cba 0x1ffc39f82fb01fa 0x253409883170e96 0xf1410384050802) (w 0x1b244c9836f130e 0xb7432e816512ba 0x269636b822311fe 0x3f44dbc53710e9)) (q (w 0x264c1b782fb144f 0x19740b2895d0d92 0x1b5c11188ff05ba 0x102c5a9850a94e3) (w 0x49c098894d138a 0x1d043fa874d062e 0x261c1e2820714e2 0x23fc16e816512ba))) (q (q (w 0x29aa4e2c6d70446 0xc5c0938a9b8ac6 0x1d0420987f50e9a 0x26944e28a71088a) (w 0x1b5c11188ff05ba 0x257403283c5040e 0x118c2cd46d782ca 0x104a4d2c59d0e83)) (q (w 0xf1422287250a0a 0xcfc19b86c905ea 0x2bc42cd45058cc6 0x1414392c5ef154e) (w 0xaa41538a6512d6 0xcfc11688c904be 0x7541038663066e 0x1b244c9898700ca)))) (q (q (q (w 0x214c17a86cb131a 0x5944ae85b10dae 0x6ec4db45058cba 0x141c4e2c8530daf) (w 0x5944ae850511ca 0x29c62e786268a0b 0x117c554c0950879 0xf642ce85990402)) (q (w 0x2bc4539841295e3 0x29944a78725088a 0xf140ea820711aa 0x8d44ad895500ca) (w 0x1cac11f472592ae 0xa9c283872494e7 0x7545a7822d04be 0x1aec2d985b100ca))) (q (q (w 0x1b0c0b286c1046a 0x253a392c65d0a0a 0xc7446a8a65154e 0x25542d8816301ee) (w 0x122422286bb12b6 0xf2c39387db0e12 0x1ca43d7877f084a 0x1c843ff8b3511de)) (q (w 0x255c160807b0486 0x24f4200892d0d82 0xfb439288430816 0x14143618165040e) (w 0xea40da431d8cba 0x2cd4477831d024e 0x1ec12187210ffe 0x102c200893d125a))))) (q (q (q (q (w 0xfb41038489091a 0x210c36089570582 0x197428286c30e4a 0x2a8c433431d82ca) (w 0x210c384c9550376 0x197428286c30e4a 0x13c218ec31d02ca 0x2914331472589ba)) (q (w 0x1414361831d0e4f 0xe82394c1650cba 0x2c8417c864303b6 0x1cfc46a836f05ba) (w 0x210c0988b2d0ffe 0x1ca44f188ef127a 0x255c2d883ed040e 0x88c35d895b0d82))) (q (q (w 0x1414361831d1172 0x219a1d0c1650cba 0x1b0c38445b18376 0x197428283a10816) (w 0x1c9c42143a182ca 0x141436181650742 0x1eca18ec31d0cba 0x14163a583a18ffe)) (q (w 0x1c2619b81430649 0x18ea393c6490b25 0x90a394c63f08be 0x2924313474b80f6) (w 0x169c32086a08eff 0x13fc32385a68d43 0x292606381b2948b 0x1a62532c0bd01b1)))) (q (q (q (w 0xe843fe4aa38bea 0x291e52386988743 0x2682578c7eb1005 0x1b2c32f4a019402) (w 0x2c962c485b89643 0x1a1452bca570f6d 0x2cd62af8508965b 0x2cee27185590a11)) (q (w 0x62a5a3c4dd0a19 0x1dc40e4b4989be 0x28343de407780f6 0x161c2e885a90d0a) (w 0xba41018306941b 0x1941934b4d84c6 0x122c30d4b5180c6 0x17fc3008a2096a7))) (q (q (w 0x2d7632385aa96b3 0x169a512c3c51449 0x16da5afc627142e 0x1fac3eb4b618b12) (w 0x8c25b1c7c10c4e 0x15445104b65854e 0x115c2ec839b073a 0x189c34d869908e2)) (q (w 0x1fac3e988030c52 0x16b43de87c10ffe 0x2d9e2fa8669041e 0x16a25b4c7d30c51) (w 0x2dae2e88b6396c6 0x2d925b6c05902e5 0x1434193832516a2 0x17d45064b658296)))))) (q (q (q (q (q (w 0x17d45b54a0d8cd2 0xd41854b6b8b0e 0x140a5b7c11702ea 0x269c3134b718c96) (w 0x2dd632085a696e7 0x1eda5bbc11b0615 0x295c2c947b78fd6 0x1a262ee81df0d12)) (q (w 0x1a523fec9fb0ff9 0x2bc43e049fb8b9e 0x2de62a2858295e3 0x1f0a523c669148d) (w 0x12cc2c147c38fb6 0x2df62b1858296f7 0x2d945bfc14b14a1 0x12cc2af858296cb))) (q (q (w 0x1ef65aa87bc9703 0x1a12540c0951501 0x1f6c3dc4b558ba2 0x5cc019816e8f73) (w 0x2e1601b84f09707 0xac25c3c113061d 0x89c19142b1817a 0x2e2e5ae84fe9713)) (q (w 0xc3a1b0c18106c1 0x28aa5c6c033006a 0x16c2dc4a2b8542 0x2e462a281b4971f) (w 0x291a5c9c11b09e1 0x27743154b958bea 0x193c3594b978d06 0x2e6e26e8b929733)))) (q (q (q (w 0x143a372c6e50015 0x8ac1934b9d8ac2 0x2e861f985ac973f 0xe2a518c3a71461) (w 0x7fc1854ba384d2 0x26741538326974b 0x161c2d4499d85ce 0x2ea6204843a974f)) (q (w 0xca258bcb170615 0x189a5d5c207071e 0xafc4134bad8bea 0x1dac3b44baf8582) (w 0x2ec61c783228ed3 0x16aa252c4a50c55 0xb5a5d9c3f30b0e 0x26745604bb584fe))) (q (q (w 0x2ede05f84949583 0x3423cfca010f3d 0xc8a500c05900ba 0x2bc434f4bb980c2) (w 0x1f063f587c09777 0x16625bfc31116fd 0x16d25dec5e507b2 0x29b44d04bbf8b12)) (q (w 0x2f060a1816e94db 0x21725e1c6690d35 0x21aa5e2c8fd06e6 0x27e25e3c97506e6) (w 0x80a5e4c2e70286 0x3225e5c03b0512 0x74c5e540c98926 0x8be0ea822e9797))))) (q (q (q (q (w 0x19fa179c1d705e5 0x172430e45cd8b9a 0x10661e284188c3b 0x105230cc5c90c31) (w 0xf242c54415878a 0x104e1e284128b17 0x8b21f5c3c307d5 0x754119422d83aa)) (q (w 0x8c60ea82308467 0x186a20bc3c5082d 0x171c2f7461b8b92 0x17c62e385f08bdf) (w 0x802101c1d30405 0x74c102420183a6 0x3c61ae80f0840b 0x28aa1aec32f1791))) (q (q (w 0x17245a9467f83a6 0x17862df85e09457 0x85a2efc5bf0bbd 0x73c10d4217839e) (w 0x8660e782188437 0xf5226dc3bf09b5 0xef41fe43d58776 0xf4e1dd83d287fb)) (q (w 0x180a302c5c10c09 0x7340f546038b82 0x7b60e681ec83d7 0x19825a9c3350cc5) (w 0x9b45a64bc98d92 0x11e62a98478969b 0x2d925acc5c116b1 0x7344dc4b658622)))) (q (q (q (w 0x1b86370800a9373 0x2a36cc6d90015 0x1bec071400b8dbe 0x1b7e396825c81c7) (w 0x97237dc72f04b9 0x1ce413e425d8e66 0xa7639d829c84fb 0xd3a396c757069d)) (q (w 0x1d6c1a7472f8eb2 0x1cce3c18442869f 0x110a39cc7850885 0x1e2c221473b8f12) (w 0x110e3c684428eaf 0x136a23fc78f08fd 0x1f8c32644db8f2a 0x1d6e3f2864c8eb3))) (q (q (w 0x1cb2326c7e70c99 0x1ffc23f472d8ffe 0x1cbe3fa872e88ff 0x9f23acc7f50eb1) (w 0x1f6c14e427d8fb6 0x1d6e3f5875a853b 0xd3a071c7af01c5 0x1fb436f434f8ed6)) (q (w 0x1cce3f687328dbf 0x1b6238ac7ef0e29 0x1fbc37d46d98fde 0x1ce63f787388df7) (w 0x1c7238bc7e90e2d 0x1fa43b7471d8fd2 0x1dbe3f487748ed7 0x972005c7cf0015))))))) (q (q (q (q (q (q (w 0x1f3c39d425d8f9e 0x1bd63d286f48e77 0x1c3a37fc7a50dfd 0x1e943b8470f8f4a) (w 0x1b863d286e08ee3 0x1bda3abc7a50ead 0x112c00f46f78ebe 0xf1e1e3801e8897)) (q (w 0x7a1e1c3c3003d 0x246400f475f910a 0xee61dc801e8eeb 0x7a1e2c3c5003d) (w 0x111c00f43c98792 0x113e227801e888f 0x7a3c1c8b3003d 0x240c00f4785921e))) (q (q (w 0x1e2e492801e8f13 0x7a3c6c929003d 0x241c00f478f923a 0x1e96474801e8f2b) (w 0x7a3d7c913003d 0x242c00f47cf907a 0x1f8e467801e8fb7 0x7a3f2c81b003d)) (q (w 0x74228401f90c2 0x1f9e4448450803b 0x1142009c01308a1 0x226c3f340198032) (w 0x162e0ec858a88a3 0x1d7a078c1d701e1 0x22643ba41cb8396 0xee644383b88ebf)))) (q (q (q (w 0x1e0a1e4c1d90791 0x22543c2477590f2 0x1e1644587888f07 0x1e323c4c8a70f15) (w 0x227c3c7478b9156 0x1e3e44787948f1b 0x1eba3cac8810f49 0x20cc3e747a5912e)) (q (w 0x1f3e44987da8f5f 0x1f923edc87d0fc5 0x215c00f47e39022 0x1f9657c8328803f) (w 0x195434585cf0b3d 0x27fc17c47e789e2 0xdbc43947e983c6 0xb7c54b47eb86da))) (q (q (w 0xbec0f087ed85c2 0xf7421e47ef85fe 0x80a3ffc4c50feb 0x20461858b17006a) (w 0x1fa651687b50fd1 0x4c00c801d1241 0x1c9c17c481b92fe 0x1fec3fb87490f6e)) (q (w 0x1c9e0f185d10d0a 0xc5241ec2230b71 0x221640488618eaa 0x129616285d10949) (w 0x222646883f311b1 0x140426b83f50db5 0x17d446c489b89fa 0x7cc18548b391be))))) (q (q (q (q (w 0x216a474c2e7119f 0x1dd2481c36f06e6 0x1f6a483c147027a 0x16da485c147027a) (w 0x1ee42c942238446 0x1c9c17c86410e8a 0x1914487c5d103c6 0xfc18347278e4e)) (q (w 0x24665a682e91227 0x26cc2c986410d05 0x1284214491d8f6a 0x82c1088a96924b) (w 0x27fe33a86b49253 0xc2257cc207047d 0x1b6a48cc2e91232 0x152451e4b4d8252))) (q (q (w 0x126c24f8442947b 0x2f3e328850c979b 0xd825e8c20f174d 0x1704313436185d2) (w 0x73411f4bd38b7e 0x53c07a4bd5839e 0x5fc1758bd789ca 0xb9418a4bd98216)) (q (w 0x206a094c12917b7 0x9743ae4bdd8ad6 0x9fc101425d86f6 0x1d762ba850886f7) (w 0xee25efc20f0b55 0x10d25f0c10f0246 0xffc4d44be38806 0x2f9e2fa85a697cb)))) (q (q (q (w 0x19141894be98b0e 0x2fb6106831697d7 0x261c00980190f15 0x2ec05780d097df) (w 0x2fce05680da97e3 0x2812096c12d1699 0x27344e04a0582aa 0x2d362e885909383)) (q (w 0xeec1e0890d1246 0x1714342898097eb 0x19a45aa4bf78b7e 0x2fee2b9850e97f3) (w 0x13c25fec66d0d0d 0x14fc40d4bff81ee 0xa4c14a869a9803 0x1ccc3e485e09807))) (q (q (w 0x1ccc3c845e18b7e 0x1e4620285088e67 0x30161e986e50ee5 0x27fa158c3a50561) (w 0x55c5354c078752 0x302e2e185929813 0x2ff2606c6490b55 0x1442d54c0f86ce)) (q (w 0xa541488ba680a3 0x14602780509823 0xc4a609c5751325 0x161c2c84c15871e) (w 0x17142e08698982f 0x306e03d84269833 0x1a12605c5bf1815 0x10c1e14c1d9612)))))) (q (q (q (q (q (w 0x30860158240983f 0x4c00e80190f05 0x1ae430386d29847 0x1c41224c258d6a) (w 0x13741a6407183ca 0x307e0e98c1e984f 0x30a61f685450a1d 0x150a615c6710d35)) (q (w 0x35a616c4f108c2 0x1252617c0bf096e 0x2fc25b86090816 0x5543c14c318ae6) (w 0x30d600e83c49867 0x1f2e3ab87cb0bbd 0x16da301c7d10c05 0x1e3a61bc60b044e))) (q (q (w 0x251400e80130032 0x1d844e6869c928b 0x101c0ac850c9873 0xfb426e85109877) (w 0x27064d889c0987b 0x164261fc20f0481 0x11543418a5794ae 0x11dc2d54c418bb6)) (q (w 0x310e107858717a2 0x10ea3c8c4dd0f21 0x12ec40d4c45880a 0xd5448c4c47895e) (w 0x13c423083ea9233 0x312e007810f1893 0x313605f84b701a5 0x307a627c3cb0849)))) (q (q (q (w 0x4c1f54c518032 0x3156278846118a7 0x181c358864f0b6d 0x193c2da4c578d82) (w 0x315c30381650d62 0x1d543e34c578d82 0x153c2a4875698b3 0x1b7636e87208a93)) (q (w 0x2fba62dcb130b29 0x19725f7c987003a 0x15d44934c5d8d82 0x280e35d8a0298bf) (w 0x1ae2630c5d10c55 0x12042664c638916 0x75c0e9830698cb 0x319e329830a860f))) (q (q (w 0x31a628886550b71 0x1432635c6670d65 0x31be0aa8c6d8822 0x31c60908123003d) (w 0x30d61ff84071869 0x31ce1868bcb033d 0x1e3263ac2cd01ad 0x31de4bd801d0032)) (q (w 0x31e63b089b10629 0x10f263dc4dd13b1 0x1a0a1edc4bd07b6 0x15cc2844c7d8cd6) (w 0x21421d4c7f87fe 0x31c60878c709903 0x8b24e0c3971381 0x320e2dc85b50556))))) (q (q (q (q (w 0x10ea1edc09107b5 0x162a642c0850992 0xdc2194c878b96 0x43c2784c898876) (w 0x244e48983089917 0x280a646c2ad0c31 0xd8c4fd4c8f88ce 0x324628f85cc93f7)) (q (w 0x164c5d382370c4d 0x13941e34c938fb2 0x325e3348698992b 0x3266090837d0611) (w 0x186a64dc6c70cb9 0x176c2c84c9d890a 0x1c7410c4c9f879a 0x14c1fe4ca18e62))) (q (q (w 0xe54109831287fb 0x329610a83169947 0x1cd439886e1025a 0xeec2108900994f) (w 0xc406b4ca9877a 0x15ac2844cab81b2 0x32be0a78782995b 0x16d4658c31d0b6d)) (q (w 0xdbc3424cb38d2e 0x32de2458414996b 0x14ac07280130789 0x32e603184f10a66) (w 0x32ee353835b0b99 0x35c06c8031016d 0x32f609383288063 0x25465fc11902e9)))) (q (q (q (w 0x330e25685829983 0x33162fa866913bd 0xe32663c7591001 0x19821c6c5f50cd2) (w 0x4240b74cc98d86 0x11a40cd80b69997 0x34c06c82830072 0x1744334877e8073)) (q (w 0x4ec0a087748eff 0xdc32c8b92999b 0x174460e4b6f96de 0x334602d8414999f) (w 0x2e3a28cc1450a31 0xdbc6674b8f80b2 0x174452b868a999f 0x150442c4a5786de))) (q (q (w 0x33560a5850a99a7 0x335e3348aad1001 0x5d266cc3791342 0x2344834cdb811a) (w 0x52c51f850c920f 0x337e360866499bb 0xf1a670c4a70c55 0x122420a4ce38112)) (q (w 0x1394672c50d0a16 0x504046877499cf 0x5040b94ce98276 0x169a676c08119d7) (w 0x1a7a1f8c5f707e2 0x15c0ba4cef8bea 0x2bc06d4cf182de 0x33d650b85ac99e7))))))))) (q (q (q (q (q (q (q (q (w 0x166a67bcb5d1329 0x16da67cc5e703f6 0x166a67dc5b502ca 0x2340b54cfd8b12) (w 0x16242cc4cff8222 0x2f414f80d09a03 0x1dd2682c22d1a07 0x2c92683c14d02a6)) (q (w 0x2ee458d4d098456 0x1841184bb985ce 0x34362c48cfa9a17 0x226c095812f0dc9) (w 0x11fa44dc7870886 0x26ac2fd83ef08f2 0x27cc2d343ef939a 0x11fe2c38b4c88f3))) (q (q (w 0x10ca5a6c9f30b55 0x28543124d0f880a 0x34460ed891c942b 0x29164d58a391489) (w 0x1a6a689c29f0461 0xe0457f4d1595e2 0x345e08e8ba495ff 0xc9a68cc159168d)) (q (w 0x164a68dc20702a6 0x13142c14d1d8b0e 0x348609884fe9a3f 0x1c9a691c5890cb5) (w 0xbac60f4d2586de 0x270a693c30f0612 0x249c694c54d072e 0xefc69081310d76)))) (q (q (q (w 0x2bb434d4d2b877a 0x1d8c40087f1076e 0xb741b787590fc2 0xe5c33483c1077e) (w 0x183e30786b695db 0x34b635b82af0369 0x16d2697c3dd1201 0x34ce3088d318802)) (q (w 0x2a6269ac4dd1395 0xefc16e836f0fc2 0xef427f4a998782 0x4c1dc4d37877e) (w 0x1b145214d39803a 0x160c24381b49a77 0xf041dd8abc9a7b 0x350614582009a7f))) (q (q (w 0x2f7a6a1c6110b79 0x13c26a2c3c1077a 0x15dc35b4d4787ba 0x26ac690460d8c1a) (w 0x39c08f83b89a93 0x218643087a081cf 0x15046a5c1c310bd 0x1eea6a6c5351212)) (q (w 0xcf44894a7394e6 0x35460e389089a9f 0x1eea6a9c4b50b05 0x12242864d558e92) (w 0x352c4844d578a16 0x356623084f09a97 0x243455783e90de1 0x245c360891b121e))))) (q (q (q (q (w 0x72440c46f19246 0x68435a490f811a 0x19a449386f10346 0x233416e836f1532) (w 0x5b419f833d1162 0x3534491890f02ea 0x194448f83b901ce 0xbe20d1c8e70caa)) (q (w 0xdbc0f18abd1aaa 0xcf445888cd05ba 0xdc4868175067e 0xeec0d184f107d2) (w 0x353449188e70782 0x39e1dc80e7123e 0x68e3a287b90b29 0x39c378c1c71075))) (q (q (w 0x26a2073c9091a96 0x5fc073490f8816 0xb7446640e79a96 0x35562f985a69a97) (w 0x14626adc669140d 0x2a644664d5d89ba 0x2a626afc669067a 0x331c6ad4a998cd2)) (q (w 0x1b0c32e4cc78cd2 0x357c6b1c9271ac3 0x26f457885a69abf 0x35961e083bd0bea) (w 0x248c0738d5f0cc5 0x357e473891f1a9a 0x359e3e188051ab5 0x19726b4cd3f1161)))) (q (q (q (w 0xe5c34d4d6b8d96 0x1ee43fc86829adb 0x248c48685d117ea 0xee40ff8b2e9adf) (w 0xedc1b9885f02fe 0x56a6b8c3970ed2 0x1e8c0da855509e6 0xd9c42f86fb02fe)) (q (w 0x10fc1db837306e2 0x248c22089151106 0x357c073857b1a9a 0x24042028904887f) (w 0x2aac18c874b0262 0x10fc3b087651362 0x81c11682a9054e 0x1a6c2f985fd0b6e))) (q (q (w 0x320c6b88809140e 0x22c41608d6f0b12 0x359446689110676 0x246c33183971532) (w 0x39c6af883b1ad6 0x247c6a689230cd2 0x4c4281443f91ce 0x200c3cd8563120a)) (q (w 0x248c1df83bd1ab6 0x20ec073843f0a8a 0x358c6a688e71abe 0x1eca073c91f01ce) (w 0x142221fcbf51a92 0x18c285444189ba 0x103428745038a12 0x13742814bf582aa)))))) (q (q (q (q (q (w 0x317c6b38d449a93 0x331c62f4d4d8a8a 0x15141e083bf05ba 0x317c4f188cc98bf) (w 0x317e6a48d4d1162 0x17d41cb8bbb0b4d 0x1b1c35d891b124e 0xf041de865d198f)) (q (w 0x35926a6c8e70a8a 0xef46634d5f872e 0x35344914cc78782 0x39c4738d4918be) (w 0x8a4247861a98bf 0x626a6c5b90b6a 0x1434287848309c6 0x164030843b1452))) (q (q (w 0x31be32a8c6e9453 0x2e742878d6b1a99 0x2e7620885b900c2 0x31bc2dc8061168d) (w 0x317c4888c6f8822 0x1842864c5f81ce 0x22c469288cc9ac7 0x20ea6b3c33f0a0e)) (q (w 0xef44868d67087e 0x80221fc923077e 0x16642ce8d718bda 0x196c294801907c6) (w 0x20ec19f850701e2 0x343430886a3038e 0x245c331843f0b12 0x2414073800d11ce)))) (q (q (q (w 0x1aec6b0890918be 0x14a632e8c5d1236 0xcfc4868d691199 0x17cc41d8d0d0a0e) (w 0xe5c4e1869f0262 0x1e6456487b5100e 0x35a655b854d0cc6 0x35ba6b9c3bf077a)) (q (w 0x10ea6b7c9230cd2 0x2e3c2da8229193a 0x10246b78589164a 0x3482114c91b124e) (w 0x20ec03d8425135a 0xef419d833d1162 0x198c4d6c3bb077e 0x2bb446682291202))) (q (q (w 0x1b2436589231236 0x19744938d731212 0x241407388e70a52 0x193c65940e798be) (w 0x246c3348d5e8453 0x1b2436589271246 0x2424488865d0d86 0x1ac464686b48a53)) (q (w 0x1f1c3aa8a749abf 0x35942d786451ae7 0x83c1e083bd0bea 0x39c29445af872e) (w 0x1f0c6a2452991ce 0xefc1de8d209aeb 0x35e62a68d5a9aef 0x2adc53c86c1124e))))) (q (q (q (q (w 0x1b0436389271246 0x1bc253cc3bf077a 0xb7417d4d7b96b6 0x1f9c07b82fa9afb) (w 0x23341ee82dd06de 0x248c3318507087e 0x24042508ca89aff 0x8fc0ed8d7f1b03)) (q (w 0x20ec49386bb0582 0x2b945648d77156e 0x1f1439587491366 0x246c6a287c70f7e) (w 0x35ec458820f14f2 0x39c48885290cba 0xefc1de8c5f120a 0x102421c40e791ce))) (q (q (w 0x29e632885028a53 0x247a502c5631409 0x6469c40e781ce 0x3dc0b64c5f922e) (w 0xa3e14785ee9a73 0x16726c1c4e11a8d 0x121435b4d858b12 0x137459a4d878906)) (q (w 0x248c576891a9b13 0x1b0c36486cb124e 0x35966b2891a9b17 0x220c15e82c11941) (w 0x2b8a003c007122a 0xe5c18a4ae386e2 0x36360988ca185ba 0x249a6c7c65d123d)))) (q (q (q (w 0x19a46b24a999532 0x26b46974d659246 0x35bc48b8589154e 0x3594488891b0cc6) (w 0x249c6c588cd072e 0x239c29986cb0d86 0x26b648f8d8f0d92 0x320c205852b18bd)) (q (w 0x16244d68905173a 0x2444331833b1ade 0x246c46683971aca 0x1b243658d8b124e) (w 0x239c2998d8f0d86 0x138c28149ad923e 0x1f145728ca8973b 0xcf43784d2f8b4e))) (q (q (w 0x19826b2c9ad1212 0xb043144d6f867a 0x16bc6b489109b17 0xef4331833f1162) (w 0x1b44695883b077e 0x26b4484861f0d2e 0x22c22d7c8e70cba 0x119c5534d2b8582)) (q (w 0x187c48b83dd1a02 0x1aec331843f0b12 0x239c32e85af124e 0x35a61b782f8887f) (w 0x1e743be843f1b01 0xef427d89ad1212 0x35d44584d81877e 0xef427d8d7b0f3a))))))) (q (q (q (q (q (q (w 0x26b448488e7077e 0x20ea6bacd811222 0x8fc6bb81db1afe 0x1cac3a489b31592) (w 0x35143e387bf0f8a 0x35ec45882c1041e 0x249c32e86bb11ce 0x35164d689090b5e)) (q (w 0x10fe6a2843f1221 0x1da41db838f0361 0x23341b78ca90f02 0x198c19f8d2b0a0e) (w 0x35dc69b883b024e 0x35d42a2892301ce 0x26b448489010942 0x16bc49386bb087e))) (q (q (w 0x1082073c8e70cba 0x1284073879d0efa 0xeec1de843f1202 0x3542073c9ad1212) (w 0x774543443f935a 0xbec0e18391072a 0x1d242d7c3b705f2 0xb0465487810ed2)) (q (w 0xdbc331833f1162 0x20ec28388cd05ba 0x1448a8883087e 0x239c4d689090012) (w 0x1d8439f85ae950f 0x2400289151106 0x239c16e89ad1212 0x34d41a0400586de)))) (q (q (q (w 0x1a0436880e7120a 0xbd432e861f135a 0x264d689091af6 0x140c233856b18bd) (w 0x351c1828be10b42 0x16be26e83dd17ca 0x1b442d780091199 0x2a1c07389050cc6)) (q (w 0x197430f89ad0d02 0x24346b386f08013 0x26b448486630012 0x242428386f08013) (w 0x3b453545af935a 0xee428f856b0cb6 0xf7c2038c5f0b16 0x10ec5f283d707ba))) (q (q (w 0xd0404e84dd087a 0x206424b891702ba 0x241433186d1094e 0x24250890101ce) (w 0x187c4d686811212 0x16aa2c5c5af0cba 0xb0410780051472 0x162c41d8b5b1162)) (q (w 0xef448885af119a 0x1bc2002c8e70782 0x14202843b0136 0x129c25088191202) (w 0x26b44848009092e 0xd32002c0e7120a 0x28a42dc400989ca 0x34fa2c5c4051906))))) (q (q (q (q (w 0x49c2a289c10f66 0x16241a68509121a 0x22c4466858b0caa 0x10fc41d8b5b0a0e) (w 0x249c4738917080a 0x197400289230d76 0x331a1a6c0e7120a 0x244426e85090a8a)) (q (w 0x14491865d069a 0xd36073890511ce 0xd341ff852f18bd 0x248c07389050a7a) (w 0x17d469740e7800a 0x29d21a6c3c1077a 0x18a432282b7000e 0x239c1cb869b1856))) (q (q (w 0xeec3118590800f 0x35ec48445af8782 0x44c0b746f1935a 0x70c6b2883b10be) (w 0x22c455e88cd038e 0x24341e083bb0de2 0x1f7400385f31a1a 0x1d543bb89cd15ca)) (q (w 0x32a43bc87b50f02 0x2404250834d1222 0x249c07389ad1212 0x197400289230d76) (w 0xb8c0e1825c8de3 0x220c55e8315076e 0x239c1e083bb122a 0xc5212ec9ad1212)))) (q (q (q (w 0x22c4331833b1a96 0x1754378812704ba 0x343448685af0c56 0x1f7400385f30bfa) (w 0x1da43aa87b5139a 0x1e043bc877715ca 0xd3448883971952 0x26b448489010942)) (q (w 0x1aec49388e701ce 0x1632e80051246 0x141c46686c11531 0x246c363892311ce) (w 0x1cda002c65d000a 0x2c406d4007841e 0x10fc41d40e78986 0x10ca002c91f000a))) (q (q (w 0xffc257825d87ba 0x10fe200843a869b 0x142a2d7c4150a11 0x19542cc46f189c6) (w 0x16746a085988e6f 0x247a40cc6550fbb 0x360a441c005066e 0x2240b948b18212)) (q (w 0x220c331891e91cf 0x24061d4832a9107 0x243601b804102e1 0x244602c805b19b9) (w 0x2f9a48ac09f02e5 0x86a1dec3c1077a 0xa2410043c18e3a 0x6160c280f49237)))))) (q (q (q (q (q (w 0xd82491c0910869 0x2b841be83618746 0x249e16982cd04de 0x143c28584111929) (w 0xe4406f8a96935b 0x27061898ca3062e 0xa1c514c0430401 0x2eda143c59b0b32)) (q (w 0x4841854a878962 0x1eba54cc2e70662 0x212c0098019003a 0x138408786e695cb) (w 0x2666072899897c3 0x625f3c3590315 0x31da62fc4ad0972 0xbca63bc97b0026))) (q (q (w 0x31da181c0e90606 0xbea63bc53f0a62 0x138c65647ed8fda 0x32a60a0816c992b) (w 0x1a1a5f3cbe7035d 0x143a656c66906f2 0x2fb40f54cc78296 0x1cc43708717026a)) (q (w 0x9e43454cdd8e6a 0xabc24986189a57 0xddc69582f89a5f 0xe1a695c9b3145a) (w 0x2f521c3c25f04d2 0x22a41608a7516ae 0x73c36586c3113a 0x15345264d3783a2)))) (q (q (q (w 0x71c4484d41872e 0xcf44188d371a8b 0xcec43b833110fe 0x7340e88d689a6f) (w 0x354619b816e9a97 0x15142a68a6b1119 0x354443f8397151a 0x359633481d1039e)) (q (w 0x2b0c11e806902d9 0x21fc1608a750ea2 0x73c19f833710ee 0x359e0b781cd03a2) (w 0xb04407809910ed 0x359c44e480f858a 0x3dc6b288a50d8e 0x35a607b816e9acb))) (q (q (w 0x21dc11e8a7d1a95 0x73c19e833f10f6 0x1a44078d69039a 0x1aec45286c1113a) (w 0x3dc0b68d651152 0x22746b388a89acb 0x359444886cb0d86 0x1d841db4d6581ee)) (q (w 0x50c56b887e9acf 0x21dc561823c95af 0x72c18b80930ea2 0x73c0a1813b10fe) (w 0x1a409381cd03a2 0x153456b41cb80ae 0x22a43348145111a 0x1b2c36088a51122))))) (q (q (q (q (w 0x72c407889d0d8e 0x5d20e5c1d1039e 0x22946a5887b067a 0x350445486bb101f) (w 0x1d4c564874d145a 0x73c18b87551012 0x1b244074ad783a2 0x1d345168ad71122)) (q (w 0x51443f888d062e 0x49c0e881cf0286 0x72e07b8d650396 0x16a20e8c2c117a9) (w 0x52c286480f8f7a 0x224609188ce911b 0x233e10e83a50651 0x224619682e71121))) (q (q (w 0x36256bc22716c1 0x19641854b618996 0x35960fd8b1c9a83 0x136a6b4c4dd1a8d) (w 0x2eec2d444db8e76 0x2eee69b865c8e77 0xe5c69bc74f0d35 0x2eee5dd86629aeb)) (q (w 0x1a626bbca390b51 0x22826bdc6690a9a 0x122c2094bbb9776 0x352a6c0c5b71aff) (w 0x363e5dd887b145a 0x36465dd8d4b10f5 0x16620e8c1d11139 0x181c6594d9388be)))) (q (q (q (w 0x365e364865c9b2b 0x1d626ccc09f02d9 0x1fec56d4d9b8cde 0x352c6cfc7491b3b) (w 0x1b0445288a906de 0x19745dd887b0d8e 0x36861f684389a97 0x35125ffc3cb17fd)) (q (w 0x229432e8da38d92 0x352c0e84da59b22 0x7466d287451586 0x1d346c78da31149) (w 0x2eec43d81cf15aa 0x21dc5a9887f0cba 0x1b0c6a241cf83a2 0x73e32e81cf1152))) (q (q (w 0x22941b6854110a9 0x21ec0e68d9105fe 0x2b0c5ea41cd9776 0x21dc16081cd0e8a) (w 0x1974331833f0396 0x352c44e81cf1062 0x2609f80088397 0x1cfa0e6c0690481)) (q (w 0x2bc455141cf9aee 0x72e0e588a083a3 0xa3a418c8831075 0xcc45dc428f88d6) (w 0x20ee19688e888d7 0xfba42ac01519cd 0x138462543ef8aa6 0xfbe24c83ee90ef)))))))) (q (q (q (q (q (q (q (w 0x314243dc5871579 0x2a4c41f487f803a 0x14454b407780ee 0xbe4149834901be) (w 0x2aec18b823f05fa 0xb743aa872b0e92 0xbe2149c1cb041e 0x1d24149823f04ea)) (q (w 0x9d610782dd0e56 0x304414d86dd047d 0x1b82149cbd1041e 0xc5c016805101be) (w 0x1ed44d882fd0b2a 0xb743918721145a 0x78c2c38311000a 0xbf2028c1cb041e))) (q (q (w 0xb743a48275004a 0xf4a13ac311000a 0x164c014841f08b2 0x90413a87bb0b2a) (w 0x16ac39a877100a2 0xb741498587041e 0x72c5e885c103c6 0x19cc26c864c80a3)) (q (w 0x1e1c3b583d28527 0xa4c602434988b2 0x116413b80510692 0x1eec2ca8593083e) (w 0x310c188800504ea 0x13411f8bd10b82 0x161c10785ab0482 0x7a417e42758396)))) (q (q (q (w 0x84403582408527 0xf4e10783168693 0xfcc26b812b09fd 0x68e0d182fc89b3) (w 0x169a326cb050b51 0x1b762c3867387e6 0x308a3b8c13102c5 0x12c10b488392c6)) (q (w 0x227609584fc8097 0x22860a4813f0f15 0x1ce639c87a30aad 0xc5a452c3f309fd) (w 0x336a454c13305ca 0x15bc40d4117822e 0x1a8c32d48e98aee 0x2a5e30986b89527))) (q (q (w 0x24d2578cab316a9 0x29ba582c4a70946 0x1dea5dcc2dd06de 0xeac5244bbb8d76) (w 0x2f5663c83b69493 0x4e2602c39705ba 0x4e618a8313009e 0x304602b805b0a1d)) (q (w 0x248a59dc4051675 0x154434c492387be 0x154c510466f8cde 0xeda611c1cb0aa2) (w 0x2bd2621c7fb0ed2 0x72c5b34af58396 0x2d660e58b5896cf 0x24a23f7c1cb0fdd))))) (q (q (q (q (w 0x72c36a49298396 0x2e0e5800a8dab 0x1b9236cc1cb0db1 0x72c36d46e58396) (w 0x1b860e586e08db7 0x11f239ac1cb0e69 0x72c398447d8396 0x1b7e0e586de8e63)) (q (w 0x288237dc1cb0df5 0x72c0964a218396 0x312e0e58ca6825b 0x270244dc1cb1135) (w 0x72c3f649c18396 0x72e0e58cdc8fdb 0x2482628c54110dd 0x10e263cc1050222))) (q (q (w 0x1c7c10c4ca787be 0x1b8439a471f8dc2 0x33761fb85aa99b7 0x309c20283210b75) (w 0x24fc0f188b699cf 0x339e67386629a8b 0x352e145827f0c79 0x35de2c385f50e75)) (q (w 0x363e0f586e10e31 0x85e398871d042d 0x1f3a6c8c4a10c51 0x255400e80130032) (w 0x369637284429b47 0x2aea6d3c6490b51 0x84c300839d1a6e 0x13940a8850a9b53)))) (q (q (q (w 0x36b60f182fc9b57 0x87a6d7c45d0869 0x3cc5a4421f83aa 0xbec0158d8e81e7) (w 0x1b643804b4985f2 0x89420885b88e03 0x152c2a387869b1f 0xc9410e8ad09b63)) (q (w 0x200a568c3350652 0x83c34d823f1556 0xc526d9c6690bea 0x104a6dac2dd0262) (w 0x1942da4db780b6 0x172c2e48db98b6e 0x5cc07281749b77 0x36fe1078aba9b7b))) (q (q (w 0x370609981351b49 0x1dfa6e1c6691379 0x13742d7477f8bea 0x30f42d64dc59a92) (w 0x371e2ec8a20987b 0xbe41cd827b00a1 0x26c451682dd1b7e 0x1ed42c987211472)) (q (w 0x9ee2c381e30e46 0x342e1918d0b0649 0x8fa539ca730b25 0x4540b5427b84f6) (w 0x372e1f984209b93 0xb741228a7d05f1 0x17443134a7d83c6 0x373e67d8da29b9b)))))) (q (q (q (q (q (w 0x28a62cd8a290b31 0x9962e585c704ca 0x374605483e90089 0x13f22cfc3e90b3d) (w 0x1841164dd38266 0x2db60308b6c9bab 0x375e2a68d290a01 0x5b408881050789)) (q (w 0xb9c1978b769bb3 0x172c2e482229bb7 0x28fe51f850a8447 0x26526eec1c71095) (w 0x377e4d589cd1346 0x25524fec9fd076d 0x2d4c47b4de1838e 0x78c13d4de3872e))) (q (q (w 0x26c21d427b841e 0x33de1f98cf69bcb 0x2e2e1fd81351715 0x912606cc0d0625) (w 0x33440b64de780f6 0xe3c65e4cd18a1a 0x358e0328d62997b 0x37a64d58a3919ed)) (q (w 0x28823e8c47d0fa1 0xcdc3304deb8bf2 0x172c2e3859a9bdb 0x2b3c3de8ba68b8f) (w 0x16dc6dd822c9bdf 0x347451d80509b77 0x17246dd4a3b83c6 0x28ea135c5cb04d6)))) (q (q (q (w 0x1744393837706d2 0x230446e826512c6 0xb0413d89629477 0x23dc460826511ba) (w 0x198c19b833f067a 0x1b1c4bd86bb130e 0x1b244aa8cfb12de 0x37742e585c90cba)) (q (w 0x36ee32e86c912aa 0x25ec5dc86c1130d 0x230446e8a3b041e 0xcdc19f833d11ee) (w 0x172467d896f0cc6 0x36ec4c1865d0b96 0xc5406f8b489477 0x85416e8dbf05f6))) (q (q (w 0xdbc56a8ae316aa 0x20243a487550cd2 0xe5c6e188011366 0x23dc1038ad49be3) (w 0x172c2e482230b6e 0x25bc6f18dc28447 0x27343fd87550446 0x261c3348b550fe2)) (q (w 0x141c46e836f0d86 0x28ec4aa86cb12f6 0x378e32e8dbb1306 0x25ec6f187271181) (w 0x23741b7865d0d96 0x260c51d89550a0e 0x2d6c1324a3b9b76 0x28ee2838a3b12c6))))) (q (q (q (q (w 0x37826f1c9ab1149 0x197451d884b0d86 0x28ee51d8ddc9097 0xe5c4b782c10efd) (w 0xcec47b826b1182 0x198c6dd89830662 0x1b2c4bd884b130e 0x377632e8a3b12aa)) (q (w 0x88c6f0cdf112dd 0x1fec19a875511ee 0xdbc3938b551182 0x198c48b8ddd11ba) (w 0x260c42589870cd2 0x2554365897b1b76 0x36ca111c65d1476 0x23041cb896f0582))) (q (q (w 0xcc419d88f704d6 0x261c3318dbb1306 0x2554365897b1096 0x171c0ed865d1476) (w 0x3782135c22312c6 0xcd412388f70b6e 0x171c13588dd04ca 0x1b2c4bd822312c6)) (q (w 0x212c4c38a3b12aa 0x19746dd89830cc6 0x88e48b85cb0b92 0x1f0468e82370b51) (w 0x1edc64942658f6a 0x1fc43fb87f91472 0x191c339426b8b0e 0x200c3cd87c1132a)))) (q (q (q (w 0x15f22e3c54d1af6 0x172e25085c98a9a 0x2d5431383af1379 0x1f0c4d987d3100a) (w 0x17d42e887bf1472 0x285c339484b8cd2 0x164458784209183 0x13c408a854291bb)) (q (w 0x245e20e862491ef 0x28824aac11502dd 0x22122e9c5d50ba6 0x22166ad89c3138e) (w 0x25be1cb89638262 0x19ca4bdca951545 0x25ec40186470f82 0x19ce1f985f51546))) (q (q (w 0xb746df89f505f1 0x260e0f182f892f7 0xeda4c3cc4316a9 0x10524e1cdc31416) (w 0xe3c6da4a0b80be 0x4b60968730942f 0x1a6251dc2df05f1 0x13ea2a7c54f0bfe)) (q (w 0x1a661f984d50aa2 0x9123e4c6df0f91 0x12aa54ac1df0572 0x5345a244ab8e66) (w 0x1b6a399c4e105de 0xeda587c731041a 0xda43424b458582 0x55c54d4c438cda))))))) (q (q (q (q (q (q (w 0x324e3348aa29537 0x36ce1b882bd076d 0x36ee10c86fb0e35 0x37761cc83930e69) (w 0x26f2111c22312fd 0x37862fa897f96ea 0xc626f9c0811951 0x19042d44df5840e)) (q (w 0x37e62fa8aa31bef 0x1b6a6fdc20f1bd1 0xe443984dfd826a 0x1b5437e81029bff) (w 0x2e2e10a8b8a8dfb 0xa5e14b829b0b51 0xedc55d823705f1 0x38063b487550e92))) (q (q (w 0x2e09c800b0e05 0x1b82381c11514c1 0x17c0d74e03841a 0x1ac09781629c0b) (w 0x11ec238862880d7 0x6460c883b69c0f 0x6d402e82a90461 0x24062b489010752)) (q (w 0x154c27d8477192d 0x914148821a88ef 0x14c120421b8482 0x382e33686849c13) (w 0x90a706c62512f1 0x79c17f4e0f8582 0xd9c7054e1186d6 0xf061e087309c27)))) (q (q (q (w 0x2eae6fc8bab19dd 0x30826fcc22b0b71 0xac1224c21804a 0x1c6c10d4e15804a) (w 0x7741b582fe9c2f 0x9de13b82449c33 0x78c16e81dd1371 0x19e05d80669373)) (q (w 0x28ea70dc607177d 0x19143414a3b86d2 0x6d424986b89c3b 0x38260268e089c3f) (w 0x13fc02780490481 0x11643154e099c12 0x246e01d891a88b3 0x11665e684590885))) (q (q (w 0x2f360eb81d50645 0xdd60ee837505fd 0x13fa071c13301c5 0x181c2db4e218266) (w 0x1092712c5891c47 0x16b2713c3f500de 0x4cc5ed4e29841e 0x17ae2f5820097b7)) (q (w 0x2aba137c22304dd 0x88c3f24aaf8446 0x2b061118ac08fcb 0xdf2509c2231425) (w 0x88c553437d8446 0x1ab611186ac954f 0x19fa56fc22315bd 0x88c518467f8446))))) (q (q (q (q (w 0xdfe111837e9463 0x62009c2230025 0x88c00e40198446 0x31561118c54803b) (w 0x3262629c22318a5 0x88c65c4c998446 0x30d61118c349973 0x249a2c5c2230b15)) (q (w 0x88c62f49278446 0x21fe111887e98bf 0x87a568c22315a1 0xb8c3f0421f8446) (w 0x7b613c81ec8447 0x38ae41880df0e01 0x88a716c13b0f11 0x4c3ed42238cda))) (q (q (w 0x38c6160862a9c5f 0x1e52719c3950e69 0x1e2271ac013003a 0x647174e37803a) (w 0x179c2cd4e2f803a 0x49c0b74e3983e2 0x4c00e87749c77 0x38fe1d5826e9c7b)) (q (w 0x5040628be70369 0x390e1b7868a9c83 0x38da722c64505f1 0xeda71bc0130032) (w 0x9ce17c8b4904e6 0x391e1b2836b0e69 0x2032722ce450d0d 0x74c1854e49838a)))) (q (q (q (w 0xeac6964e4b83ae 0x39361d586b69a5b 0x34254bc3ab152d 0x4443e74e4f817a) (w 0xb441374e51820a 0x1c4c0f542cb8596 0xe941cf826e85a3 0x7400c801e8e27)) (q (w 0x117c21b4e538026 0x42c08e87ae9cab 0x79c17c4e57905e 0x6471e436b86d6) (w 0x38d600c8e349c7b 0x1f3a72cc5f90c51 0x1a6a72dc14d02a6 0x9e417c4e5d8bfa))) (q (q (w 0x300e60183b69cbf 0x39860a9814d1241 0x16da6c0cd810b71 0x27cc4524e639456) (w 0x1684147804493e7 0x2d605a819e9ccb 0x2d5258ec1f11639 0x5044904e6793ba)) (q (w 0x182c2db4e698276 0x12d4260881a9cd7 0x9bc57083609cdb 0x34865a68d2086c3) (w 0x2fc2737c5671035 0x17d45ba4bf18106 0xe161c28b869ce3 0x33aa5c3c13b0f29)))))) (q (q (q (q (q (w 0x2c2453b4e73810e 0x39d6043878a9613 0x17ba73bc13b0f05 0x167473cc59b08c6) (w 0x44c1be830e9cf7 0x39f62f985b68227 0x39fe25085d111b9 0x2fc2740c74d0629)) (q (w 0x84c2d44bf1859e 0x175c6e342138bf2 0x3a0e09d87da9b8f 0x3a1629685390039) (w 0x189a702c0631c09 0x1ae2239c62b08e6 0x201c35046178c2e 0x13ec3ce8ac90f86))) (q (q (w 0x1a861fc85530bfe 0x3a1e2f283d90b41 0x87e137821f1cd5 0x1e32601c3991805) (w 0x5047164e898276 0x10f424084189c5b 0x17cc2dd4e8b8872 0x3a3e1f98be89d1b)) (q (w 0x34be0da8d2f0d71 0x9ca748c3f51b49 0x2e1a139c7690e92 0x4ec3c54b878282) (w 0x2d441e24e938282 0x95414f823296a3 0x123421a423384b2 0x177e3e485de9d2b)))) (q (q (q (w 0x148e25085231329 0xfcc4ca864108f1 0xe8c57744798ce6 0x2bbe259881a8f93) (w 0x3a5e56d89cf1af1 0x1c2274cc33f1641 0x1c746d84e9b8752 0x74c0ea82508e3b)) (q (w 0x3a7e32b85bc9d3b 0xeda746c3ed1d19 0x2fc06c46ef8dde 0x366e6cd88009d43) (w 0x336e1c8839519b5 0x3382751c4130b79 0xe447194ce1858a 0xbb4735826e9c67))) (q (q (w 0x39ae389832b0cae 0x11e2752ca2b1a19 0xaf410b44798bea 0x3322753c3930732) (w 0x28e413a4ea9867e 0x26e60f089b89d57 0x2afa756cac909f5 0x3abe30a848f0926)) (q (w 0xab41578a831649 0x169a758c61b0556 0x1cac7554eb38c92 0x78c2c987bb0f66) (w 0x27fa755c2dd0b0e 0x1ace33a86b3091e 0x320a4ffceaf1d61 0xdd43f74d7f9afe))))) (q (q (q (q (w 0x3ac62f98cfa86eb 0x9ba75ac6090b75 0x17ac2ce4eb78186 0x22449045eb8b32) (w 0xf840ff859c9d73 0x3af603085b89d77 0x222c51ac09f1469 0x398e73185b89117)) (q (w 0x7400980190f09 0x34f62b38d3c9d7f 0x2ae275ac4011d69 0x18245f74ab987b2) (w 0xb345324ec18c0e 0x3ae604a8eb894cb 0xbf2698c6091a61 0x23a46034b1f963e))) (q (q (w 0x3b0e0e4807e980f 0x166a762c00d0401 0x38fa763ca2904fe 0xfcc0034e3f8746) (w 0x3b2625880d2800f 0x3472593c619164d 0xa8c16b4b7396e6 0x1f92151c0db01a6)) (q (w 0xe8460547e58e26 0x50c0b943a19832 0x2aea766c3371d97 0xe541048b1116ae) (w 0x3b4619b8bc09d9f 0xbe21d6c2630759 0x32c05c49b99372 0x1d44561829d047a)))) (q (q (q (w 0x1be42fe820915aa 0xb0437086db1c8e 0x242c0b940b9872e 0x1acc59340cb9502) (w 0x2f4c460896c847b 0x38c214ec5c10b86 0x17ec5b445c3934e 0x24921f7c49907de)) (q (w 0x9470a86b395ce 0x1b6e3098ad6804b 0xbe237cc5f71bd5 0x27f417d48c183ba) (w 0x2482485c2dd072e 0xabc751496d8102 0x2e1a061c0c70186 0x15dc5244ae78286))) (q (q (w 0x2c9e3658d1e9493 0x38a380c8310e01 0xdf41b040e385ca 0xd867258ac085cb) (w 0x3aba5b4c0151c81 0x16fc6e34b878c22 0x174e2df85d29a3f 0x30a37cc5c10df1)) (q (w 0x78c13a40c38552 0x2bd660c8af484eb 0x38a1ddc3bb08b1 0x11345b440e389ae) (w 0xeee5e983ba88b3 0x2bf23b8c07b0ee1 0x33bc39d88090c92 0xcd441c473b8bea)))))))))) (q (q (q (q (q (q (w 0x35844294afd867e 0x81c4ff85b696d3 0x1a5c6508ad5024e 0x2b0c13a49ff8b12) (w 0x15747374bd39472 0x371e044843a9833 0x2a1a6f5cc590b55 0x1812543c5770c22)) (q (w 0x60c0d846058fa2 0x2c7e5168b1e8fa3 0x2c7a720c1e105f9 0x78c3918721139a) (w 0x330e2b28cc2963f 0x392e0e181c7105d 0x4c469086491595 0x2c447018e469a43))) (q (q (w 0x83c5754e039d9e 0x1ace35982449cdf 0x228c17288e91c99 0x15dc1d586169c9b) (w 0x3a8e046816c8c2f 0x32ca757c0bf1d91 0x3032764c5890c22 0x1e843ce87550f86)) (q (w 0x3b4e3ec8750981b 0x28ba4decdf71379 0x22aa517c82f1cae 0x388e0ea81d91c46) (w 0x6400e80130791 0x3a0e0a08e829dab 0x219a76bcc9b1145 0x6ec29a8ed98a82)))) (q (q (q (w 0x13845a14edb838e 0xbfc0f487ec9687 0x14d44ac4e119c22 0x3b7e6cb895c9dbb) (w 0x70c770c541105d 0x3b8c6cb88429dc7 0x23ba772cedb109e 0x1a3c2cc4ee7838e)) (q (w 0x313a774c3dd0cba 0x6ec76c4c4f87da 0x3bb60e38edc9dd7 0x19a777c1c711a9) (w 0x8ac2048153010a 0x75c0ea83269de3 0x6d23f2c7e51de7 0x3bde2b38ef5817e))) (q (q (w 0x36277cc5891511 0x3bee05f81b50906 0x21c277ec2a104dd 0x14f47294eff8376) (w 0x2cba780c5410a5e 0x20f2781c58903ee 0x384241ec3c9078a 0x38d2708c3990762)) (q (w 0xbb41954f0587ae 0x71c4ac4f079462 0x6400e83c29e13 0x3c2e1f483e308a2) (w 0x10a421383cd1d21 0x385e36c8e168853 0x72e0f181dd0395 0x2932748c0fd1db1))))) (q (q (q (q (w 0xe5c6508d290e9e 0xb740e54a4d8a9a 0x25720e5c311000a 0xdc0694d29838e) (w 0x3c3e1f58f0d807a 0x211237ec8310df9 0x3c460ed81e31df2 0x13f26e9c4d71ba5)) (q (w 0x13f637e8e2b09ae 0x1bf2012c02d0049 0x9409a80df0386 0x2aea715c2c1149a) (w 0x34a1cec39d0412 0x4d45f64f138176 0x180e23e860297db 0x253a76cc36d1db1))) (q (q (w 0x26c4516898313fe 0xe5c1db87610ec6 0x3b645a788ef05ba 0x2d6c45c82c109e6) (w 0x23544ae8c9b12ae 0x27fe7728edd1b2e 0x260a4fec9fd1305 0x28e40284f1585ba)) (q (w 0xf7439b8d469e2f 0x4243c647378bc6 0x36b408082749e33 0x1d445168ac30f86) (w 0x6d278dc2dd0e9a 0x2f477d81ad0a4e 0x3bee26f865a8a4f 0x1cac3a48c211b59)))) (q (q (q (w 0x78c7558d1d0f76 0x260a755c20f05ba 0x27ee16e8eab13f6 0x1ef65d987bd166d) (w 0x2b2c18b86471bd5 0x7646ca88969bd7 0x34843258dea9e3b 0x3c7e1078bb29a43)) (q (w 0x31e0638567036d 0x16560f283d10b29 0x348250bc755142d 0x3c861078d218262) (w 0x3c8e10783f31a41 0x13641f884d51b49 0x3940924da5914a 0x10ae2158db49e4b))) (q (q (w 0x2292228c451078d 0x31424a4db58c96 0x97c1668030818b 0x21ac0de88469e4f) (w 0xc605f80309e53 0xbfa795c2cd04dd 0x374c37e4f2d81ee 0x3cc614082d69e5f)) (q (w 0x11e6339864308f1 0x2b02183c30710f9 0x19ce08d832f0286 0x2492560c08102d5) (w 0x3c9a799c07507a2 0x1b543b64f27817a 0x12f42588e3c8dab 0x12f42588bee8edb)))))) (q (q (q (w 0x3cde16685269e6b 0x19ba79cc08d0f09 0x46478c466f8bea 0x3cee01586fc9e33) (w 0x38326fec1331bf9 0xf52706c5bf0b82 0x3cf621384210052 0x3cfe79e876b1b61)) (q (w 0x1bcc36c84d71c41 0x1084213802900fa 0x2e2e41883f31716 0x1b9221fc4b1087d) (w 0x3a82710c0ff01f2 0xf7421b4ea18962 0x3d0605d878a886f 0x9e01380290b2d))) (q (q (w 0x133422f845b0b31 0x165e00983c688b7 0x10ca7a1c3f315e5 0x214a7a2c43d00b6) (w 0x54c19547118e22 0x108422b85e09e8f 0x37f46524421982e 0xe4471987310dc2)) (w 0xbc3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,38387195238940657974698025),(4,1040449724912705683),(5,51509329287318229683920247373133037572),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(18,34155733401252737667211269),(19,1603340847749865477),(24,62871780490838325389918353),(28,936830645841281160),(37,10846928735012546469897),(40,886396201694690895436865437737),(51,7305658333200229924999),(53,10330568516986596392967),(56,10920927381589449711621),(59,900803498021822473),(90,6936754980772325261445),(92,11601929382710443779676135716488170385249289682948),(97,8523413693230765957263),(98,8781650092566125265031),(99,8301967182757513871510),(100,131401304367238),(101,497707513132744208684038553652),(113,15827698258648691277843),(115,8892253978219175354504),(120,100067639189659),(121,116010960257179),(137,55617266207344130883035289),(139,828761847507329157),(148,1396149973036507155),(150,2150098843603716468584700197396484),(156,767606847874518221259964350482),(178,1121523314164293729),(190,155039394127890),(194,66196437058138960729112723),(200,1441185968840482837),(209,30528992813381748808515604),(229,421967749017621098016838501415330152333316),(230,1333140808999944228),(231,1391672764910026790),(232,13245334269153927553118),(245,10773348923201055662084),(246,10773389486384832880644),(256,810742502202318980),(257,1026915284316102788),(258,1026919682362613892),(265,13208377720165357772847),(267,262460819745340580137078677510),(268,10847144907794660253702),(269,732949363068065805943653335046),(271,72846304045459243500118178),(273,15237573608719084118071),(276,1148555910400819431),(278,819750800968704134),(279,1035927981531660455),(280,1035923583082487942),(281,69520023849408354581545094),(286,77380661434356521609183406),(292,833265998501306502),(302,125908041670854),(306,8539926918379562255679575762018345),(309,115154353777909426801123369),(311,102266259734690),(313,71946493676245762537683182017566621702),(314,7261835529744121302002566739337220),(315,10920963408737201324040),(317,38387195256937462955900969),(318,128452353101016640017170444),(323,8707894651363075195048),(327,138554573168781),(329,11363649242107861958661),(331,1612345298024652847),(334,8486011239493997764656),(337,72543223797123918272233608),(344,8781474434586324025489),(357,1085469776657326242),(360,14315123785353289572356),(370,9408654724793481052317),(377,837769598330101906),(385,837771247731761301),(387,103366442377268),(398,1121523314164293758),(412,101715093651496),(420,10920936384940078211079),(422,1085493418707771593),(423,130870721258093759498174490),(430,140200014946457),(431,124258908332187),(432,828762948898046100),(437,1387164214124494893),(442,51177427936563469212387985891740778502),(445,1026918033095172228),(446,851279847053607069),(447,1139514621721690274),(449,4612235516962065334352),(450,9334881263145278742681),(451,138551150149807),(452,138551150149788),(454,38388006967749042118574128),(462,11437553313092724973609),(464,572015983326904356),(470,1144019320927797421),(476,80273342496835),(477,1010270297401675909507230244912),(478,1612358493171146819),(480,262474118076966323544475885574),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(489,11437445226701466705942),(490,1459221259950268420),(493,112713431916677),(501,1026932878649892996),(503,4685981949314176983088),(504,13208377720165357969481),(510,12027664488512367419431),(521,963883583378350214),(522,1035941177416278150),(523,1035945575462789254),(524,1035945575865442438),(528,32522068921623814226291946353555132791644333031468),(532,3657466509065925752195006043365936717879115780),(533,215420307399717210549720915988),(539,1031438677367636104),(543,1040445326866129032),(544,14899929286),(545,15053020595190753755202),(547,923326993851793540),(549,932334193106534532),(551,986377388634980484),(552,65894242622850078675615876),(556,999912927199961223),(557,72543998803600184572494024),(565,1121500773102297223),(569,1657386792527716400),(571,115465033918169381509677135),(572,4685981958111276752969),(574,1842030525603495980),(575,13134644792563942072388),(594,13577366650332836864017),(597,2271892347914856037619194541916176),(620,12618036865012607426579),(621,262470492332655769768214151186),(638,6936816843472385887573771271847940),(641,122060220809351),(642,2924855),(643,16711590041),(652,123709488251033),(657,34155954870293305093668937),(659,5152286701149666042906178862850184),(660,1040442027995627655),(676,122408425186410819356295234),(679,14093884496543895789647),(709,8523413693780588937384),(714,13134536697924534214661),(715,65894242622850079749456006),(719,1062975421308764293),(727,69521425950599287018160262),(728,123155772080153),(737,1607847196626649129),(739,38388006954235494054682697),(740,1585336894333050960),(741,12987079847173117632585),(742,1144052860663316666),(745,279807395833728110513388732462),(751,277331515939669825596911108140),(752,3456759802611396243639982158753626492445540356),(757,76473007717332334281031812),(759,1135039063399170220),(760,1135037413527748780),(769,277332120402588641210264829996),(770,311994441502579288907440308268),(774,1153061708514320574),(775,9445881516150320775343),(779,140204511453359),(780,1080995317645164718),(781,1144046262788145326),(782,1144045712428351662),(806,108210298332287599078989862),(823,14093884491596093415511),(825,100617461973145),(831,105015844151461),(836,37783433323428589301243945),(838,140754199961781),(844,12618144960200965808201),(848,4685936913318104653886),(854,8301953676907440742550),(857,279803768023152502811975254024),(874,1463706163987136516),(875,139653077254169),(876,1769950938648330244),(877,1148544913941913775),(878,13208364209366677250121),(879,1751958533056086060),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,7748447747163028619411),(884,1878069768117198868),(885,3449161),(886,1400688211777126460),(887,4169450593402741030960),(888,122060489285782),(890,3318025),(891,3350793),(892,279808000370424893023302664236),(893,1769972931565568044),(894,1033125766064871882756),(895,3318037),(896,1992356458997280194564),(897,905309847033135249),(898,3514653),(900,1121500773102272665),(901,3547417),(902,3219739),(903,3318043),(904,1143996227424518168),(905,105015642783906),(906,3219749),(907,3252517),(910,89162190343223924555874370),(911,252559716987521837668862312452),(914,14430011540),(915,4612194980714644938793),(916,1153054011731583152),(917,3547433),(918,124826092160020613624643610),(919,126035017979635242799349786),(920,1783483730447679532),(921,12282208403),(922,1819512527466643500),(923,1139543212245459092),(924,311992929976338370547801489474),(925,38387564200847577482453030),(928,1031448573240713380),(929,3121461),(932,3547445),(933,10920801280799883444249),(935,3137847),(938,3547447),(939,14942340130748496445506),(940,1878068121400131634),(941,1896082519909613618),(942,140202162667718),(943,80273342496875),(948,3547457),(949,3252549),(950,8043721778971679006760),(951,3252551),(952,84628017435285879810891796),(954,756685010740740136),(957,1153061709319880926),(958,3481929),(959,38388006967746293205024816),(961,1026900988382969956),(962,900800198816596040),(963,14610298737421724516418),(964,1134987379439861884),(965,1143994578694602878),(966,1080944183911415920),(967,963850593599782998),(968,127008492937417),(970,819735405523927094),(971,12950091770787864870978),(973,3449175),(975,1544804499565822014),(978,1035908187637710950),(982,3514721),(983,684627416702812184),(986,3416421),(987,3449189),(988,3481957),(990,255046176679795866753950859272),(992,3449191),(993,3481959),(996,1148539963320803478),(997,2271899778577775274351287710793772),(998,2271904730338006202848682145497134),(999,1008886589873487968),(1000,999919526551462038),(1004,3481969),(1005,810728206269186100),(1006,8449626707038980866180),(1008,1860053722890649650),(1009,657604719426961424),(1010,1040432681274671254),(1011,114856402354971227422957628),(1012,15385039458423552778281),(1013,138548934582325),(1014,51177427936563469212387987540404125700),(1015,51177427936563469212387987541813526534),(1017,1396198901304148006),(1018,125908041670792),(1022,3137845),(1023,1085493419378811016),(1031,1337629569381580838),(1032,68915560935102388437680265),(1036,8449559153044570308740),(1037,136354073264332),(1048,548888),(1053,824258248953725061),(1054,69822218352273219801628804),(1061,13245334270803194994789),(1066,1035946125218201747),(1072,1544768760739938326),(1083,125357748822163),(1085,13134545706772720951337),(1087,981897982156251301),(1089,1026940575633997924),(1090,38388006882169101574660118),(1092,8486403092793753395252),(1093,828755251108716616),(1094,968389381894627481),(1096,100617462030469),(1101,465523892125557326400555437718122614956036),(1102,12617996332616565071891),(1104,9371914347487110922366),(1106,12618036865013211799574),(1108,1396163716931960851),(1112,125907571515539),(1113,8855473082259450224692),(1120,11363464594523139973161),(1127,828762948495548566),(1134,32644723813294625893433412),(1139,905324690440110215),(1140,140204377366732),(1147,76170591758966841065111705),(1152,77077507516117049700319382),(1153,98966516506685),(1155,55314555042511816999641128),(1157,4685743240939995267092),(1158,887310291930628229),(1159,1148544913002610895),(1160,7932928714642126086279),(1161,846777897163571333),(1162,905324691513876630),(1163,111225344864161879969816645),(1164,9261292448533922095272),(1165,98967322140813),(1166,1878069771338817572),(1168,136349240836228),(1169,936859236700397701),(1170,12101573072442572177416),(1171,77077913146324988097437841),(1172,2150190453584585897409895756611588),(1186,981902380337037398),(1194,101165607100566),(1201,38388006882169101574660121),(1206,9150274191577006022788),(1207,4686035996358532849689),(1213,31132127521588059002183716),(1215,945894393560868001294238400574),(1217,11363649245956354228265),(1219,37783433377473434231472176),(1226,12618036868861838114889),(1227,16980574236),(1228,122055791108238),(1229,828761848849604741),(1230,828762948898250902),(1231,6936804533563372576901),(1232,1720444885033271358),(1233,1720444882952806462),(1234,125909249663140),(1235,3023205),(1236,1148536116574019782),(1237,3383639),(1238,8523395679379461947524),(1239,31133308234815862963617800),(1240,3383607),(1241,3416445),(1242,194072191909948),(1243,139653077254172),(1244,28320028710927873761728683886380505964400936632326),(1245,130857387319462),(1246,945894393560868001294238335014),(1247,1153061708313116883),(1248,421967749342159458715783104809592705564676),(1249,38388006967746290587762736),(1250,139653077467262),(1251,1540282755446104086),(1252,1396149973036736534),(1253,140202162667673),(1254,3383679),(1255,3137917),(1256,846776246285262988),(1257,84122774044758),(1258,1013428127551529110),(1259,115462211010693),(1260,115462211281029),(1261,138002199650437),(1262,3121521),(1263,4612235519711716933712),(1264,11363464594523139842073),(1265,16711590057),(1266,1612349146651205702),(1267,3121473),(1268,7674552683927042113669),(1269,140203706269883),(1270,3137889),(1271,17114833145),(1272,17114521750),(1273,13245226163519336554518),(1274,2548021),(1275,1148519072331514006),(1276,1148519072331612310),(1277,6247616059698610531864942471454761),(1278,30527664611779644701933609),(1279,9372085527155850346583),(1280,792725353370058887),(1281,1148557009912430780),(1282,123709488177287),(1283,1720444884831944759),(1284,140754199945385),(1285,1035941177416278159),(1286,38388006967746293205008422),(1287,833251703238492188),(1288,84122639171612),(1289,77380550699847784177467564),(1290,1724940787072729168),(1291,15975740603193746694169),(1292,819739254820618292),(1293,136349710721076),(1294,905331839077220404),(1295,1607847196626649136),(1296,262470492037476332793191841836),(1297,103366442524819),(1298,896315842521899142),(1299,9371959368633400107029),(1300,8707894651362471149736),(1301,1144046262788087982),(1302,3416373),(1303,626453277218428258123119820824),(1304,1148522920622260386),(1305,140204713124024),(1306,905324691513958553),(1307,123709488152726),(1308,3383655),(1309,1387177408666705956),(1310,1720444883154198590),(1311,8191322743814277611670),(1312,1607841698397339686),(1313,140754602959056),(1314,15237506057473788264470),(1315,38388006967750141026107440),(1316,140201625510042),(1317,1157563659545469103),(1318,4685909891718528278550),(1319,1121498015665127448),(1320,101166009729078),(1321,1715904446934171668),(1322,1004420927826411592),(1323,4612194980717195198517),(1324,169882936098876),(1325,4612235490570833002516),(1326,124259512500402),(1327,112713432334472),(1328,905307647808536721),(1329,101165338624009),(1330,1085481871150817416),(1331,138548935098465),(1332,1121506819476496532),(1333,14899929238),(1334,38388007008281438160666684),(1335,4686035977664687652902),(1336,1657454962584436784),(1337,32644723813277031559643172),(1338,1396185707164614694),(1339,1711436586065731685),(1340,138003609215111),(1341,85772108308504),(1342,30527590802285351592599560),(1343,34155880916661281571020838),(1344,905324690708570245),(1345,76775054650753708889129102),(1346,122057536102550),(1347,9408879922918737887377),(1348,125909249630372),(1349,1017933926738911410),(1350,38387896201690914952200230),(1351,4612235490570833117220),(1352,4612235486722340978717),(1353,9482775003198496850098),(1354,1333121018059104264),(1355,1148555359436914863),(1356,1121496924677243037),(1357,15101255863),(1358,188574633771068),(1359,38388006895679901799071804),(1360,1333156202632519718),(1361,14093884496544566927454),(1362,1121496374854353048),(1363,9298240002969432588484),(1364,936859236566245509),(1365,3449129),(1366,229256563998780),(1367,9298240002969432588421),(1368,1387141674270367780),(1369,1603349094557589540),(1370,1121496924677243028),(1371,12618144956902162448454),(1372,1139536614974398665),(1373,1396149973036736550),(1374,13134536697924198768681),(1375,9371945888628964769934),(1376,6789090952341408063623),(1377,3481897),(1378,1126024165750956215),(1379,3121495),(1380,3514711),(1381,26297162157928486757777430),(1382,936859236566179973),(1383,10920927384338698674214),(1384,75262642858011976906588310),(1385,9334881264245931221125),(1386,1396185707164639270),(1387,1071983720276615343),(1388,1139534965237235890),(1389,208915733127228),(1390,8855464076159572877366),(1391,77380550699847784177729740),(1392,1148555905367113890),(1393,1711436586065731629),(1394,981897982155882520),(1395,84122774044726),(1396,24181209932205710035435528),(1397,34155733401264832295256072),(1398,4686036006802551136309),(1399,9150670551779823460556),(1400,940942028867029695485570416676),(1401,12101392913613734617113),(1402,945824577910313307724025806892),(1403,1711436586065436741),(1404,1333157302144147492),(1405,1121499673590669476),(1406,1121498023382663192),(1407,8449437548707872874653),(1408,125909248548901),(1409,12101573072442572193860),(1410,1080973868241920017),(1411,1148555359906676799),(1412,114861087508182335874703428),(1413,9482747975546707083364),(1414,1157562001888608368),(1415,17613609726801645310645872814238875652),(1416,10920981453922841731110),(1417,2924841),(1418,7379454324941129851014),(1419,828761849185280148),(1420,900799097895395409),(1421,1121500773102297238),(1422,1139536614974136489),(1423,735374770456954323109096529940),(1424,136905372737720),(1425,140203706245310),(1426,127008962560166),(1427,1121528813467713737),(1428,1396146124611698710),(1429,16711606453),(1430,1607853794636169276),(1431,125909249327237),(1432,1144052860529279200),(1433,1540278906014556182),(1434,1013428127752904902),(1435,10920927384338228887560),(1436,208915598377011),(1437,1040455223679312073),(1438,89464237222577360865640473),(1439,881490083173019089726008107049),(1440,137454121574547),(1441,801727055402270867),(1442,1441214007326769193),(1443,14430027926),(1444,51177306242105847302383458256748167174),(1445,7674534665130284777605),(1446,1544791303614152742),(1447,16711606425),(1448,60150848751903525773131908),(1449,16711606441),(1450,14020088513050473963580),(1451,2548009),(1452,314470321470415540720478142508),(1453,16711491737),(1454,1612345297018077222),(1455,34156213174254881468891184),(1456,8892344050210917433480),(1457,34156213174254881468710950),(1458,569517405582540486678446145689),(1459,172884213875445638383925584918761343156265),(1460,1121520012474957848),(1461,38388006967746293204910118),(1462,101166278189191),(1463,828761847507263621),(1464,12617996332615759978518),(1465,34156213174254881670037540),(1466,1612356293946564678),(1467,828761849185206425),(1468,140752589553759),(1469,1153054010859307215),(1470,140752589611216),(1471,968375087236669593),(1472,1153054010859249871),(1473,101165338640517),(1474,115458654150789),(1475,1076487318427582614),(1476,8523251547150365376687),(1477,487341180580489076776048147448436835418128),(1478,846777897163235461),(1479,127008760733831),(1480,104463672131679),(1481,115461875736729),(1482,38388006967746292735410224),(1483,4612235519711582486576),(1484,1153061708313157822),(1485,118210654806169),(1486,122060489285767),(1487,8523224525002509566087),(1488,13208364209365737611302),(1489,1135011021691650204),(1490,8449437547608159715461),(1491,1612349146651205670),(1492,1040445876621869191),(1493,7748766889280406320438368174661726),(1494,13577375657532561612848),(1495,131951059410985),(1496,828762948696850495),(1497,13208332683068834390054),(1498,1080961229026295973),(1499,8781650092566125265041),(1500,572025875844210726),(1501,1148557009912447198),(1502,1085493419445952713),(1503,130857387729094),(1504,101167351931028),(1505,1720444885033402430),(1506,1135007172124975158),(1507,1135033560404377661),(1508,139104932864184),(1509,125355601207437),(1510,104465954168995),(1511,138003139313814),(1512,13208364209366676987945),(1513,8621046651157975999391358970568708),(1514,2287666511357552230422),(1515,968371786755506323),(1516,118209647976595),(1517,1396163717401862163),(1518,9408956492909435797708),(1519,13208332681418425950249),(1520,99516138307731),(1521,7674777890300112208007),(1522,1148536116574019785),(1523,67103426629301357362954382),(1524,13208440776058035019846),(1525,1396183508611162150),(1526,11437373169107428777991),(1527,1144034165945630846),(1528,779215654804922503),(1529,7674768869353539567749),(1530,122060220784775),(1531,208924121587772),(1532,14020097521898996146236),(1533,118211393142934),(1534,208915598377019),(1535,14093426709),(1536,136354073264285),(1537,14094753694022032130095),(1538,4685743240939995267094),(1539,9445881522749135487159),(1540,14899929271),(1541,195720251220004),(1542,12654930343813439741990),(1543,25502392379),(1544,122060220211335),(1545,1135029716073300092),(1546,1396220891536703526),(1547,1603340847884836932),(1548,136354543165644),(1549,12101424440460527869977),(1550,114861087508179586625601596),(1551,108312969494662),(1552,1333088032240345093),(1553,2576128491667288936085707345477676),(1554,631425591586668718407550746814),(1555,127008023060630),(1556,118207567093831),(1557,1720444884026376251),(1558,9298167939327006572692),(1559,1085481321462112396),(1560,1085494518219399313),(1561,8412683654554367066212),(1562,65894390187793823386845316),(1563,1085494518957400239),(1564,1445725307562344510),(1565,968389382095954055),(1566,108207052178234428816678950),(1567,10920936392636995239944),(1568,4612235513113841639501),(1569,1711436585125765173),(1570,1040449725382860936),(1571,1117025213370474697),(1572,1026936177184374916),(1573,3456759802610970293228846808983953707041439748),(1574,1085481319381696648),(1575,1477290092405530632),(1576,139104327958556),(1577,8412697195593711812805),(1578,8412697197792869286036),(1579,9408961006405741690977),(1580,2941239),(1581,1337624621243465764),(1582,17114800369),(1583,1013429776953188487),(1584,13577366650332836921392),(1585,9408965499558397796542),(1586,8855446076609772716231),(1587,1130504673687797908),(1588,8523395679381877997718),(1589,1153061708312854651),(1590,1040449725516660871),(1591,15503908999),(1592,99515802632220),(1593,564557484106178380711255556244),(1594,8892267488467496321164),(1595,131955221045360),(1596,1116979029519540358),(1597,118210990350469),(1598,208915598770267),(1599,118211594543305),(1600,936859236700397703),(1601,8523413684433464918150),(1602,1085478024403624071),(1603,15436906723),(1604,114362699792517),(1605,115461875736723),(1606,1080995317645164735),(1607,1148557009912176828),(1608,139654890217658),(1609,14093884498193834369118),(1610,140202431144134),(1611,1720444885033402462),(1612,6789217068525882196125),(1613,16980582641),(1614,1144046262788169902),(1615,13134644785966536564809),(1616,1396185707164639254),(1617,1396172513025081391),(1619,110514207260805),(1620,84122572750983),(1621,936845489248256133),(1622,1711437685778194461),(1623,8412683654553561759844),(1624,9187550532427432124542),(1625,1148554810150936802),(1626,1711436586065690677),(1627,1076486768202145926),(1628,68009825913684786888851607),(1629,1157563659545428159),(1630,828762947890700311),(1631,101165338525829),(1632,110513267875973),(1633,1153061707440578761),(1634,4686036006805302992976),(1635,999917328065290393),(1636,140204444491960),(1637,101165338640531),(1638,756688860172288040),(1639,114861087508182335404671029),(1640,569517405582639575214419263636),(1641,139099495530524),(1642,999917328870596761),(1643,210565000568892),(1644,4686035996356855111709),(1645,262463237929061735117369688068),(1646,13208332681418627137543),(1647,140204444623032),(1648,1657386792527863825),(1649,63778253305456582278062212),(1650,8486470663288422318214),(1651,9187550532426693943479),(1652,6198795142532256833576),(1653,101165338525831),(1654,101165338599559),(1655,14093884491596093440062),(1656,101165338624135),(1657,7674638263315883761800),(1658,1661888742552027174),(1659,108211478892378172974243878),(1660,1085493419445756077),(1661,1121527164602957921),(1662,129757876101284),(1663,6789108968389319204997),(1664,129757876101316),(1665,788221753742688392),(1666,55012323650655255618715782),(1667,824251100920053800),(1668,1040457421293019271),(1669,69520245219352135872135336),(1670,1121527164602982497),(1671,1040449725382860996),(1672,1878091762712281189),(1673,1035925232349929606),(1674,1616862093402554430),(1675,8449437547608159789189),(1676,118210789040263),(1677,828762948696596519),(1678,1603340847884836900),(1679,309519165997544756919495245870),(1680,3800421130838347137049),(1681,1126026915805282482),(1682,563012082606710825),(1683,7268863942938726662278),(1684,139653010145305),(1685,1878069767647412269),(1686,1153061707238989974),(1687,77078245453459833969164438),(1688,1085494518957596873),(1689,1148544913740783817),(1690,17114521753),(1691,1400689311288770622),(1692,84122706968597),(1693,140203907621072),(1694,1153045213558063254),(1695,1603336997177827369),(1696,950360688592978068),(1697,9408879933364501004454),(1698,8412679160296561352741),(1699,125908175888532),(1700,14899929223),(1701,1085498366040055973),(1702,76775645023140106882039943),(1703,9187325324955051303045),(1704,1121496922798080148),(1705,1153045214564835473),(1706,1612420065151172678),(1707,118211594543254),(1708,14094540948),(1709,1720444885033271351),(1710,15101255833),(1711,77380661420845722727334094),(1712,17114800353),(1713,118211594215559),(1714,1139536614974202029),(1715,226503556562992),(1716,125908511432852),(1717,16712081633),(1718,1720444884832075831),(1719,140754199945369),(1720,71637304344289428509073540),(1721,1616862088905768998),(1722,1400689311288770615),(1723,38387564200851427920691238),(1724,14093884498192760496183),(1725,14093884498193632993367),(1726,1387141674270367764),(1727,591805162583386717836973244550),(1728,8523413693230765883526),(1729,125907571474579),(1730,127008962543780),(1731,1153061706366836926),(1732,123709488226502),(1733,1657386792661942313),(1734,11437553330685045284889),(1735,1040455773166313607),(1736,13577312605487772540976),(1737,1031448573509214404),(1738,1148554810352263394),(1739,16980582625),(1740,905316444102901908),(1741,14130777971496369930290),(1742,237503035449404),(1743,169883070341180),(1744,110514073043015),(1745,1008926177124515936),(1746,267918644973839529901292241562628523247377052640264196),(1747,1612349146650796070),(1748,4686022490505305563183),(1749,122060220588179),(1750,11363649242107862130708),(1751,923348437818704008),(1752,119687567288493311217205314),(1753,1441220607819104301),(1754,12618036865012607639574),(1755,963883583378350217),(1756,130857387704455),(1757,262474118076930293647676858374),(1758,101165338615944),(1759,11437445230550093045801),(1760,2150158273491163044391432973639684),(1761,14093884498193834369086),(1762,1035949974515990728),(1763,936859236700463239),(1764,828748653367836808),(1765,12101528030949210136644),(1766,13577366650333441073200),(1767,616566079173800146065191190732),(1768,69217054412140212074381445),(1769,1540282755446136851),(1770,819750800968704151),(1771,4685909891719534927894),(1772,60150036978056947540492422),(1773,100617461989529),(1774,1819524075560099884),(1775,124826276812127629019258942),(1776,115465624213973144219205694),(1777,15237474523479968129046),(1778,936859236700463249),(1779,10920801280799883427865),(1780,15237474527328594370598),(1781,31133049903827740552118294),(1782,140754199961753),(1783,33249260523574189116170278),(1784,38388006967746290856157237),(1785,84122572824711),(1786,1396207697866973206),(1787,1612356293946564646),(1788,1040455772025577607),(1789,124825391327875845084078121),(1790,14647106643980540108804),(1791,14610298722576773791788),(1792,130868507639794965915516969),(1793,402913099930017104501879787373371544715268),(1794,122059146608775),(1795,1657386791655301168),(1796,103374078441400680801665031),(1797,1711436585125773371),(1798,202326246514768),(1799,1333127614860410888),(1800,6247296626734953736528353812447238),(1801,208915598770235),(1802,1333091880732368901),(1803,49183504813245866964854251157456994308),(1804,1387137825308483604),(1805,1148550411634647238),(1806,208915598770227),(1807,9408965499558397722774),(1808,15089733919008555704326),(1809,132506654630014),(1810,1148550411634647206),(1811,12101455965657785245703),(1812,13208364209364596613161),(1813,21103786585557416572518596517235458069),(1814,1134991228871409788),(1815,981897982156111924),(1816,1657386792527724585),(1817,1819512527802261548),(1818,981897982156128310),(1819,1135026966690889852),(1820,1085493419445690537),(1821,101165338624023),(1822,981897982156013608),(1823,140200551743650),(1824,11363433067675876753413),(1825,208915598770229),(1826,14020912673427993042980),(1827,1819512527668027438),(1828,85771570872345),(1829,10470228065),(1830,633902378285772162791825047709),(1831,792729751416569992),(1832,8264848494286016135264),(1833,981897982155915292),(1834,8744680039376146169992),(1835,6678405983748827086872),(1836,13577312601638340788271),(1837,1008906931979452512),(1838,14093884496544566591535),(1839,11363685274753373192237),(1840,136351724003460),(1841,9372026980363782176934),(1842,623994323798500117755466940549),(1843,13614260143428863828028),(1844,136349710737540),(1845,72846303851796762539081878),(1846,1117016417277452433),(1847,279805582297348170387500113928),(1848,13208440781556264263750),(1849,101166412406919),(1850,76773025234156882953797758),(1851,8412404431376664789092),(1852,76171182104325591294902436),(1853,9298240002969432326308),(1854,127008760971375),(1855,309519165702432890982991708228),(1856,1873531533537984534),(1857,810732055700734004),(1858,123708883837075),(1859,1085493418036633764),(1860,8855126289145694027888),(1861,8486466154740724072582),(1862,127004733988935),(1863,108203546837467422882717769),(1864,9335061360393679216661),(1865,1143998428126150782),(1866,7674777890300112265352),(1867,4686035998007800332343),(1868,1121528813467279513),(1869,1148554806459515033),(1870,101166882300067),(1871,1071983718196207782),(1872,932355635596632200),(1873,689133216293068933),(1874,628948804444721803116825395297),(1875,2576145826151499392545709246177286),(1876,1148554809278013593),(1877,3984960646211910934569),(1878,1932095923027591238),(1879,932355633516216456),(1880,1121523315975774305),(1881,1612349146650951731),(1882,1085494517682479270),(1883,837764099563708551),(1884,1117003218775326857),(1885,1031448572972146821),(1886,1040455772025315463),(1887,981897982156275784),(1888,8892407130847169839230),(1889,79792683087188193097859076),(1890,810742502202318983),(1891,8707894651362471190696),(1892,1148554809681158351),(1893,101167351931016),(1894,136901479833736),(1895,4169419054460850004009),(1896,136901479833748),(1897,3023159),(1898,124809201172684),(1899,16980517027),(1900,1139533857469997109),(1901,2072601),(1902,16980574304),(1903,1144053410284159072),(1904,139098421690392),(1905,139098422255640),(1906,2072728),(1907,123157516566553),(1908,1139547610292175049),(1909,139103254085657),(1910,16980574233),(1911,123157382332441),(1912,1040442027123286151),(1913,101167352012950),(1914,999912929481638033),(1915,1013423728363749521),(1916,127008962584740),(1917,137454121869490),(1918,860289795288826018),(1919,16644276249),(1920,16980230172),(1921,127008962322565),(1922,8043708268174743355446),(1923,77075920906969478210011286),(1924,16644833305),(1925,125908712800453),(1926,936857034120347781),(1927,68916446482412814499717262),(1928,69822882358438749249249304),(1929,936828446482432135),(1930,11363649245956488470569),(1931,1022569606016082725675769102377),(1932,1080948033208762480),(1933,93997782959210404992327709),(1934,1148554810351706214),(1935,108202661339699891323461673),(1936,3800421130838347161625),(1937,3800421132487614603289),(1938,6641530511650326749316),(1939,8892267504412428304529),(1940,1035913686403563617),(1941,8892168410377017901201),(1942,1387190602873348132),(1943,6936816843472422781061918690951172),(1944,1080967826297438376),(1945,99136086627477144262221829),(1946,9371927889075674161278),(1947,5152328794134201801638031211503752),(1948,60451936342023283242221640),(1949,1365185175439622160390),(1950,99143871148963304418385990),(1951,446468079699696563647250176208109058965570),(1952,9371603594714238976126),(1953,99135717629532080812924953),(1954,114362699776135),(1955,855784546461073543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739529,get4 s2739529 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739529 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a652c1091ce9 0x227273ac4af0976 0x93421e489d89ae 0x3d2e32b8c829e93) (w 0x3d1a74fc61b1d3d 0x1a441434f478456 0x1a4606f86fc850f 0x25aa2cfc1ff0b3d)) (q (w 0x2e27a6c9771d56 0x301a05cc24500ea 0x70c4cb4c078a7a 0x3d3e0e18870932f) (w 0x25622e1c5c31a39 0x366c51e4f51932e 0x70c43a4d9b89aa 0x3d560e1885c9ea7))) (q (q (w 0x24b27abc54d08f1 0x71c41a4f599e46 0x3d760988a4c9eb7 0x210a7afc1c71dc5) (w 0x71c41f4eeb9dd6 0x3d8e53d88429ec3 0x375a7b2c1bd10e1 0x6ec4274dd78262)) (q (w 0x3da664d8f509ecf 0x20327b5c65d1ea1 0x2e27b6c1c30392 0x27f458f81350266) (w 0xe5c52682dd1c56 0x20c4431885d07de 0x15340f183a10582 0xe860e1885a8173)))) (q (q (q (w 0x21ba1f7c1c310d1 0x6ec4214b1f8386 0x198c7a84e2b90ce 0xe5c76c89fc9edf) (w 0xcdc46a88ef05ba 0x25744a78f6f067a 0x3da44ab82c10d76 0x3b947a88f6b1172)) (q (w 0x23241cb88ae9edf 0x5bc084801e9ee3 0x33b47668143011a 0x70c40680b9066e) (w 0x2e61f7815d0392 0x5d40b7808d1d11 0x2c7a744cced1e32 0x15047a983a10172))) (q (q (w 0x70c66940b98d76 0x3b9428380b91ee7 0x3d447b58f691ede 0x3da60e188628173) (w 0x21c27b5cd970171 0x14d405c4f679ece 0x3bb6776884e8173 0x19c6338839b0d39)) (q (w 0x7a437d836505f1 0xdac10c871f0e36 0x2aec5ed8315026a 0x86616e87550e92) (w 0x1a845ac83cd0841 0xfcc33889a30d3e 0x377c3d9877708f2 0xf341e88dc08ce3))))) (q (q (q (q (w 0x1f0436e85ff0842 0x1ecc1b586711006 0x11e46ef873f0eee 0x15341cb8a4d1b36) (w 0x10862c383f305ba 0x19c64bc84a11c19 0x32d234ec1c712a5 0x78c60587b90ff2)) (q (w 0x32d2350c5c50b7e 0x1a7a2e2c5c50b7e 0xca451f838f0a8a 0x23d45a7897c947f) (w 0x366e3048bbe9817 0x158c47a8c091285 0x302c424869d1286 0x12ec30e8d4a8d3b))) (q (q (w 0x1a1230ec25f088a 0x2a12604c2e31a3e 0x19418c822d024e 0x16242da85b7040e) (w 0x2d542a285f311ae 0x27344d98d5b0d36 0x23643b087631362 0xe5c16089c3076e)) (q (w 0x1b2c47288df0cd2 0xdcc0e188d50d86 0x216c47188ad149e 0xcf419b833f02ba) (w 0x2c3e1048b0e950b 0xb041db8aad0ec5 0x19b45878aba9817 0x26c441880fb1816)))) (q (q (q (w 0x7840ee82fb0ec2 0x1d8c51682dd05f2 0x32d2605c2c1076e 0x21d42cd86690b9e) (w 0x21a443586c30b12 0x2fdc0ed8c0b10ce 0x28b416e89fd05f2 0x26c46df87631366)) (q (w 0x1fac16083b70ec2 0xab41578b9097ef 0x16dc2f98a2b0d3e 0x2b540938207164a) (w 0x162436189931942 0x2fdc4b4895b12ea 0xb744fe861f02ba 0x1d844d88dbf139a))) (q (q (w 0x2a143f582c1076e 0x219c3618874855f 0x219c365886e9723 0x256c365898a97ef) (w 0x1d241a789b89817 0x1fec0c7820d0eaa 0xb7407d8adb14de 0x367c17d418f8cd2)) (q (w 0x25e44c6818f831e 0x26e616e86c30d96 0x255c360818f12b9 0x2fdc60589b912a6) (w 0x1fac0ae8831055e 0x32d20c7ca8505ba 0x27343fd869b0c46 0xbec485873f0e92)))))) (q (q (q (q (q (w 0x1c7a157c66905ba 0x328456a8e5d009e 0x1fec3f88755139a 0xabc07d810115b6) (w 0x232446186691be2 0x216445c86c30d96 0x574418818f118e 0x63e54287eb067e)) (q (w 0x242e7b88d611171 0x1d543a481cb05f1 0x176434549b985ba 0x2fb45fbc6e11c66) (w 0x4044dc87fb05ba 0x352e1ca839101f6 0xfd451084990845 0x19ac2eb892d00de))) (q (q (w 0x1a2c1e583dd0dc2 0x7743f38e330d0e 0x1d3451682f903b6 0x26e43c087fb1a96) (w 0x3ec0808d35127a 0xb740ae883101ee 0x253c4a98391072a 0x2345f9406f9a4a)) (q (w 0x98c16b845b1b46 0x1234697858b0f9e 0x139407980bd00be 0x6c40da86510caa) (w 0x5144e586f10a1e 0x2fda16bcd610aea 0x1fec4a9815d1062 0xb7403782fb0e92)))) (q (q (q (w 0x1764053827c8847 0x64c0118244814f 0x38cc387868702fa 0x254c21181e1014e) (w 0x1d1c38287451586 0x1bc17d87490ff6 0x8e6b082c105ba 0x1aa460f81410361)) (q (w 0x16246808cb30b36 0x83c34589510b9e 0x37407188a902ee 0xb5c49e8bed0046) (w 0x26c43fd81bf1042 0xbec39f87470e92 0x255c692894f00de 0x1fac3608d6112b6))) (q (q (w 0x2e441c78a8505ba 0xcdc0c7890b072e 0x14ac7854023867e 0x83c37c81ce80df) (w 0x34040ed897705f2 0x11b403782dd0b42 0x1a1c320866b1a3e 0x34944b5815d1062)) (q (w 0x26342eb85d90b9e 0x253432a851880df 0xbec0ed8d4b0b36 0x1fec3aa874905f2) (w 0x57441885cf00de 0x26141c8839505ba 0xe5c4c68d2512d6 0x352c6ae894c80df))))) (q (q (q (q (w 0x20c43aa874905f6 0xe5c4c282dd02ba 0x29c3fd868a814f 0x264c365898d00de) (w 0x2e44485802312ba 0xcdc19f818f072e 0xeb2011ca850fd6 0x32d42e78a2904be)) (q (w 0x1d8c47989b30b12 0x19a41c783b71386 0x349447882c111fe 0xa3c2d0406f915e) (w 0x2b9c06983e90076 0x205c77b80bf02ce 0x14cc2c08e35037e 0x3494478885d0a56))) (q (q (w 0x1bc45788fd11f2 0x23bc36186cb11f2 0xcdc19f802311fa 0x8e54287eb067a) (w 0x16a40ed85850b35 0x1be56187c3047e 0x2d841ac82d304dd 0x299477b80bf035e)) (q (w 0x79c37c40a78966 0x1ed43e18d1d0dba 0x19ac27f87990f3a 0x17443428e0b0c86) (w 0x1fc43d98c9f07e6 0x16d4032822c82fb 0x194195418f8b6e 0x2cdc14882448327)))) (q (q (q (w 0x305a0e7c1e300f6 0xa24514427d8f6a 0x19542de42d78b36 0x120400c841486b3) (w 0x108e2af8d52875b 0xf0a28cc3dd0b41 0x2d22382c15902a2 0x13ea485c5d90ba2)) (q (w 0x348227dcc971d1a 0x308a4dcc21507f6 0x2f5259bc37106ce 0x9944014b499c66) (w 0x324c2fa838d1002 0x2342132c5d10b0e 0x1f8a5c8c8150136 0x2f5604d80950276))) (q (q (w 0x2f5440e813b1e71 0x2f560ba816f19e2 0x2fce70d80651c49 0x3562460c3771181) (w 0x3cbc27e4bf78cb2 0x6641a9838a89fb 0x308e32c850886a7 0x34861e283c70a11)) (q (w 0x17cc303869b0f15 0xe5c33489869a97 0xdcc5088308930f 0x347a6e0c2f506c6) (w 0x3642705c66d0cd6 0xb044e14cf599ea 0x5f62c3817c9c1b 0x10aa746c545192d))))))) (q (q (q (q (q (q (w 0x7642dc442b85ba 0x223c2028f2f83aa 0xdbc6cf89829e73 0x1e527b8c2dd1edf) (w 0x1f6c5bf8f759772 0x6c00880170a0e 0x3dd25bfcc9b114e 0x1f6c4538b7f066e)) (q (w 0x17d43c685071936 0x2dfe00b80110036 0x16742cd83d90bdd 0x27bc4538d25112a) (w 0x227c0ec81d304c2 0x1dd43ed8f7598ba 0x4400d833f067a 0x2dfa7bbc663002e))) (q (q (w 0x162c3ca87a5041e 0x6c19f83370eea 0x198c0ec80170022 0x36fa5bfcf771156) (w 0x1e543d283971a6e 0xcdc3ba858b0fb6 0x19a4331833f067a 0x5c008801b03b2)) (q (w 0x26f444f4d3796fe 0x1d543e188091936 0x1e941078dbf0ea2 0x1f6c3ca858b072e) (w 0x1dd40ec833d066e 0x6c00b801116b6 0x22ac69b88a70cc6 0xb625bfcf7716fe)))) (q (q (q (w 0x98412882330132 0x99c0ea81d3002e 0x349473d889484a3 0x7640e982610d02) (w 0xac38f42d9913e 0xa44027c04f01be 0x328455882fb046e 0x1da43aa8749076e)) (q (w 0xb745dc8d4b1012 0x5c008801b072e 0x225c1b78669110e 0x1e5419b8a50846f) (w 0x1c7e00b80110036 0x16e42db82371455 0x99c0ec81d5112e 0x2d6c43c4a519156))) (q (q (w 0x1c7c5288bb9041e 0x6c28387db028a 0x34d445580170022 0x25ee1cb897a94a3) (w 0x6c3ca814b0e3d 0x2dda38fc0170022 0x34de0e981d7067a 0x70c42bc54110ad)) (q (w 0x215a6a5cbc91126 0xb741cb89fd06da 0xb0438f8d370fb6 0x4419f8775113e) (w 0x2c9242bc01b002e 0x39ee13381d51d4a 0x17d46df8ed31b15 0x6c2508e7b0f4a))))) (q (q (q (q (w 0x22ac1cb80170022 0x365c4494e7b913e 0x22ac42b88951cf6 0x1dd438f8d370fb6) (w 0x6c00b8011067e 0x29444538d4b1936 0x6c5bf87851a6a 0x3c7a38fc0170022)) (q (w 0x359a42bcdbf18b2 0x15342108ddf06de 0x3a6474e88930566 0xe5c42b8879067e) (w 0x3bca210c899110e 0x6c3ca833715ce 0x229a528c0170022 0x222c36387751ee2))) (q (q (w 0x5c008801b0cca 0xd943e180509117 0x9ec4bd87510572 0xcfc3ba81e31b7e) (w 0x4400d84211116 0x22ac5288397002e 0x34dc3ed871f111e 0x317400d8011002e)) (q (w 0x3b5c11b88a68843 0x228c2db8f1d1156 0x294444b81d503b2 0x228c69b87db0842) (w 0x8de00d8011002e 0x7542db862d0cb9 0x10860ec81d30b36 0x22ac16e820f14dd)))) (q (q (q (w 0x2d6c62e87950eea 0x5c008801b169e 0x166c2f188a706de 0x10843d281d903a6) (w 0x34dc3ed8237112a 0x6c00880171146 0x94619f8250846f 0x228c52883110b46)) (q (w 0x20244de4421846e 0x36fc3a887550f86 0xe5c2108775041e 0x34dc3ed85f514a2) (w 0x227c00d8011002e 0xeda210c8a3046e 0x151467b488b86de 0x222c4538bbb12f7))) (q (q (w 0x1e141f985ad0be6 0x1f0c56487611eea 0x36fc3a887531362 0x10843c5871f111e) (w 0x83c4518d370fb6 0x5c008801b0582 0x8f23a9c237113e 0x37f46f5423d8d76)) (q (w 0x8fc46081e10e62 0x226444387210e7e 0xe441ca820f05ba 0x25ec35b49bd87e6) (w 0x26ac51c85ad0be6 0x347c5cb497b87e6 0x224c25089950a8e 0x1b0c2fb86410c8e)))))) (q (q (q (q (q (w 0x28e44bd85ad0b56 0x1e141f989bd1356 0xe4411e88a71eea 0xb043a9838f072a) (w 0x227c4438267041e 0x1c7c44785a3046e 0x34dc3ed84210f16 0x4400d88331146)) (q (w 0x94443c423d802e 0x168c11b8311047a 0x1e5211ec8a31066 0x10843c5823d1d36) (w 0x4400b88a303ae 0x28d211ec8330036 0x75400b8d81067e 0x1aec731425183b2))) (q (q (w 0x99c0ec81d50cba 0x9443ba82d9114e 0x1f6c11b823d112e 0x20cc451871f1a6e) (w 0x8f600b80110036 0x3602128cf0b07d5 0xb660ec81d5002e 0x261a1f5c7970aa9)) (q (w 0x74c2cd44218582 0x163c345455583b2 0x1c7e23a8a208b1f 0x1d4e0b78d990685) (w 0x1e5e0ec81d31511 0x32b244bc379003d 0x32f4522497b8e86 0x26f64e685f51b86)))) (q (q (q (w 0x17bc0ec81d31349 0x15246ee49a58b36 0xc2c090838a8a93 0x9844d24307860e) (w 0x1c9a4d2c1d903a6 0x4942784a3586f2 0x16a41fe85a694a3 0x1cfc5e9874487fb)) (q (w 0x71c11e45a785ba 0x2eee6b08a2a96ff 0x16e25e9cb250b6e 0x75430f85b71776) (w 0x2dfc449826703b2 0x75c130830683b3 0x75e43e826d03a6 0x2dac130cd611155))) (q (q (w 0x1dd43ca82c1041e 0x224c0eb833b0662 0x6c0ec87a516fe 0xbd445380170022) (w 0x19a4733862683af 0x30aa133c5d10bea 0x2f3410b89cd071e 0xaf402987f1066a)) (q (w 0x27945aa87950522 0x19a46f88a0d04ce 0x2264443884b0bea 0x21e41b781d90f4a) (w 0x5c008801b1a4a 0x1f6c5bf889304c2 0x4400d88a703ae 0x269444a4053802e))))) (q (q (q (q (w 0x224c6cb861f00a6 0x6c008892116fe 0x51451b4053802e 0x158c0298d2083af) (w 0xf1c1e2850c83b3 0x71c57289d300a6 0x112c22781d91b46 0x7662798053088e)) (q (w 0x85e1e383c50eb9 0x1642130c5d70d05 0xaac30d426d883a 0xff2183c5b90b6a) (w 0x2bc0cf43fd8ede 0x349455388828edf 0xf0c22783c90c3e 0x1a0402984470896))) (q (q (w 0x221c29a8788910f 0x15040e1801e9133 0x22646d188870f12 0x14c22784470896) (w 0x10e404e84d0910f 0xf0c30f88a78866 0x112c2278ebf078a 0x221c3ba8053088e)) (q (w 0x49404f8438934b 0xf0c27889a50a6e 0xbd475f83c7078a 0x111c22588870eea) (w 0x229a443c053089e 0x187c50484330b02 0x113c75f83c50786 0x1f6c02984470896)))) (q (q (q (w 0x1e92453c921110e 0xf24103820f0b72 0x1be422a8e30934b 0x1f642c881df17a2) (w 0x1d443da891d0f86 0x1be62e883b90e9a 0x29cc0ef81e50bc1 0x22a418982c1072a)) (q (w 0x7644a283b90ebe 0x320c3d28775134a 0x112c22788a70622 0xf2402983c5088e) (w 0x1904335866d0df2 0x2a9c3c185d10c8a 0x1dd430f83c30d02 0x229c1888c830f4a))) (q (q (w 0xf2402983c5088e 0x88c27b83168df3 0x22a4370873505c6 0x164c1fd81df03ca) (w 0x28e43db85f90b56 0x1fc43fb826b0eaa 0x1be42c38a770ff6 0x1d7c4d28c830f4a)) (q (w 0x229c3ba83c50772 0x1a0455387830ba2 0xc4430f83c90786 0x111c22581d9128a) (w 0x197a111c053089e 0x6ca27bc5b51526 0x97c154838b032a 0x1a9435383231a16)))))))) (q (q (q (q (q (q (q (w 0x24642e684f70cc2 0x229c30f83c3154e 0x1f6c19882e70cb6 0xf1c223844f110e) (w 0x2bec1e48053078a 0x1e9468e81db156a 0x1edc48c85cd09ee 0x196c3338a770fee)) (q (w 0x88c3ca833105ce 0x206c55387830ba2 0xf141e183c90c3e 0x111c225844f078e) (w 0x229c44387db00a6 0x6f46d141958d02 0x2e4c29a8c710f5e 0xf0c0ca878909e2))) (q (q (w 0x111c225844f078e 0x65644387db00a6 0x88e4d58a391b49 0x342a27bc1c70f5d) (w 0x196c65d85cd04d2 0xcc4173868d1992 0xf242d18f230f2a 0x2cac64145ab8eea)) (q (w 0xf2429a85ab0f4a 0x2e4c3d789e3078a 0x25140ca83c3078e 0x113c223844b03b2) (w 0x71c6d145ab80a6 0xf0c5c987af0b56 0x113c223844b078e 0xbdc34245ab80a6)))) (q (q (q (w 0x1ed44d987591a3a 0x17443348e8f0f7e 0x245c66742f78b0e 0x1d443da89b30fb2) (w 0x4c418b8acb0e9a 0xb742f98b5b0f5e 0x36043ca82070b6a 0x7644a283c5107a)) (q (w 0x1f6c20d844f0896 0x1e0c2e881950b56 0xf0c2238681154e 0x197e30f83c900a6) (w 0x1f12352cde302f9 0x1ae45d985451d5a 0x233c32982070c32 0xea419a89f913ee))) (q (q (w 0x1e941f981310f2a 0x3aa447b4619824e 0x1e94352861915ca 0x25141e383b90cbe) (w 0x654227844b03b2 0x111c3408aa70f06 0x187c1e480530786 0x18662d587db06de)) (q (w 0x1e2c17b865f0f49 0x1a0455387830c32 0x25141e183c90c3e 0x113c223844b03b2) (w 0x16ac3ed819500a6 0x18665ad8ee485ef 0x225a17bc2f70f12 0x368c27a817d0a6e))))) (q (q (q (q (w 0x3a3c2e384791472 0x7644a283b90bea 0x14c22784470896 0x5f60ca85ab0fb6) (w 0x197e754853714a1 0x1bac214806d0445 0x1fdc2fb84f50f5e 0x277c1c181150fe2)) (q (w 0x1d7c27885430d06 0x190c1e383c30772 0xf441e684d509ae 0xfcc6d184a111ba) (w 0x111c22581d9128a 0x1e242e88053089e 0x1e2c32f81950c8e 0xf24553878302fa))) (q (q (w 0x16ac17b87890c3e 0x14c22383c3078e 0xc5c769862480db 0x1ebc6d181310942) (w 0xc1c5ad85f30cbe 0x36043ca82070b6a 0x174403687a5107a 0x187c3c48aa70f06)) (q (w 0xf1c1e283c30792 0x111c22581d9128a 0x65420d8053089e 0x186417b864b0b56) (w 0x16ac44c87da80db 0x13da0bec06d0eea 0xf1c1e1868111ee 0x112c223817d1b46)))) (q (q (q (w 0x2e20bec053089e 0x1b40be87890bd6 0x25141e183c90b56 0x113c223844b03b2) (w 0x24840ca841b00a6 0x5f62b3845880db 0x2a9a0cac6791df5 0x46427841d99b26)) (q (w 0x4f40a3878e8447 0x234040878e85ef 0x10a607c86d88773 0x21d222cc0851e25) (w 0x2ce44c145ab8376 0x39122f5ca2d1366 0x1a1a30cca2d1366 0x13045f746258c82))) (q (q (w 0x6fc43a4647896a 0x191e323882d0a6e 0x366a32fc50711c9 0x3c8c49d46a58816) (w 0x2c3432e46f992ee 0x1d660e388528e6b 0x29ca3afc9910cbe 0x257241ec20f0b0e)) (q (w 0x197c429875f0dae 0x83c594465f9322 0x27143ac895c8ebf 0x225e1ee8818910f) (w 0x34244ccc4d0025 0x1662453c0db090e 0xd40ba48cf8bca 0x225c6a349178232)))))) (q (q (q (q (q (w 0x2466160823e912f 0x2ac41b6854110e9 0xb0411f8723145a 0x2324107898d0da2) (w 0x3440848f40923b 0x49c41681cd02da 0x26c456183170392 0xdbc558873f0e8a)) (q (w 0x83c48e861f161a 0x73616e857b1192 0x36dc48ec56d0de1 0x2e3c5c38c831e16) (w 0x2a424d2c3dd0b12 0x21d432d8b0d0cce 0x45418184ed0c3e 0xb745c3816d0c36))) (q (q (w 0xcdc4d2833711fe 0x34047498d0d0b12 0xa2432e81cd12ee 0x97c131827f0516) (w 0xbd40ed82050402 0x736331833711fe 0x150429f88990da1 0x70c0e48875105a)) (q (w 0x46427884df0af6 0x83c1f98dea840b 0xa26692899284ff 0x10c01d82050cb9) (w 0x3b7c0e6c1cd006a 0x1e2c0118cca840b 0x5f4102865d1d26 0x14dc295853317de)))) (q (q (q (w 0x160a181c1cd12ba 0xd40ba80230c8e 0x2fbc2b383030232 0x814299852b0a6e) (w 0x222a0e6c1cd12ba 0x73444342058582 0x32940b741cd9322 0xcfc48b8e9302e6)) (q (w 0x2d520e6c1cd1322 0x1d243fc82f90c8a 0x174468e87bb0f72 0x10c01f84f08607) (w 0x734443464789ba 0x14cc1d641cd8cbe 0x3c2a32fc5830a56 0x26b4286851b0912))) (q (q (w 0x123c284488789ba 0x123c28748998b6a 0x1ec61f49178916 0x277e2988874938b) (w 0x4a51bcebd1905 0x2cd2528c53f0a62 0xde417f4a918816 0x13846454acb81fa)) (q (w 0x1fce3f9816c9653 0xf5211cc0690472 0x15643784b3588aa 0x2dfe2b68f0a9673) (w 0x2902111c3df0445 0x29062c3887b041e 0xdb443a85411325 0xf442d34bbb86de))))) (q (q (q (q (w 0x290616e89831482 0xf746a386550b39 0x149c14f80669857 0x2efa293c0bb1506) (w 0x14325dfc5891962 0x11342a14c3f827e 0x2e4441b4c71888a 0x4a645c1c9038e)) (q (w 0x38ba61acc3507fe 0x329628d848308ba 0x1972658c52b1c5d 0x356a65ec681150a) (w 0x293c481c90319ae 0x14dc65e4ccf82ba 0x32f6330853511c6 0x335e26084b51c5d))) (q (q (w 0x17d41078da714e9 0x342e29c8e2e99ef 0x122c2f7825f031d 0xf8460f84130b36) (w 0x162451b8063154e 0x4440b64d37801e 0x345668a8bd09a97 0x234a6b3cd9711c5)) (q (w 0x212c5f44d818882 0x366629b80229b27 0x32f4364857b0cc6 0x14bc2988a84997b) (w 0x36960e48814950b 0x369e24684811696 0x341436886110b75 0x234c7b58da5189a)))) (q (q (q (w 0x38bc6d3814511aa 0x2a141f4803d07be 0x32f446a84f11ab2 0x2d3c741800d16b6) (w 0x2a1633181670cba 0x38bc20983e514bd 0x137c51b8cfb0916 0x59c542865509ba)) (q (w 0x32f446a8663169e 0x297e741800d16b6 0x2a1624689e918e1 0x347431583b50b1d) (w 0x1e743da89b30fb2 0x128427f88dd0f32 0x235446c858707e6 0x10621dac5d1197a))) (q (q (w 0x129c21a8815150a 0x25400688d5092e 0x12c474a89e891bb 0xf4c5274a85812a) (w 0x1f7c322875502ea 0x2054161862b172e 0x1a040ae8c71150a 0xb0e04a85d1197a)) (q (w 0xb0c71784191b5d 0x32f4006809511ba 0x13a4741868111b2 0x234426f8a5f024e) (w 0x134c1da8b5b115a 0xb0e52f88d3024e 0xed446883df1d05 0x1ee43fc86830c86))))))) (q (q (q (q (q (q (w 0xb0c27883cb182e 0x297c46c88d3024e 0xff439842c38ba2 0x83c5f58d14876b) (w 0xf4e5e887c70eaa 0x1cea1fec5410741 0x20da398c397041e 0xff4471473b838e)) (q (w 0x5540a78d2087fb 0x3409248dd935a 0x1644589824291c7 0x1d543e0864c950b) (w 0x5140ab83408c9b 0xff46b388d49627 0x14b42118d0a87fb 0x2f460dd885a8847))) (q (q (w 0x108c5f5c1c51029 0x108e65e883717a2 0x1c4c69081fd0b35 0x1ab47178655081a) (w 0x2ce40fec50b0a1e 0x6ec42d81570a72 0x232c46b85cf1b56 0x21f43988265071a)) (q (w 0x23641fe8cbd106e 0x7f2685c8ad0582 0x36ac0ab85390a26 0x173c2eb88d707d6) (w 0x189c6e68e071196 0x20143e087d919ee 0x236c466887d1006 0x22cc27983fd0af6)))) (q (q (q (w 0x22b416088d90c3e 0x14e435641fd9a16 0xe5c46581570a1e 0x1d540fe43eb871e) (w 0xff41f58dc31012 0x32f441b8bd111b2 0x1edc13689e483fb 0x161c3f887f71472)) (q (w 0xfae2088d1884db 0x33ea289c9b50af9 0x193440146ad9732 0x18aa326c69b1012) (w 0x15344b142bb8576 0x16dc0328248900b 0x63450840658b6a 0x142c292865a92c7))) (q (q (w 0x196a074c0e501d2 0x13c428f888701da 0x3a62c484dd01d2 0x3c2c076c5e51a01) (w 0x149600780e88a3f 0x221e64a8b9d0829 0x150a4dac1570a21 0x3a0c0d7818902fe)) (q (w 0x33404680810fb6 0x23da066c45d194a 0x2fcc2094b998caa 0x3a0c0d74bd19c36) (w 0x1bc264ac0a9032e 0x14c47174cf7828a 0x34564df89a89a17 0x2352690c5d1172d))))) (q (q (q (q (w 0x335c5f54d678a56 0x235465e88371ace 0x120468a4beb91c2 0x71c5f54cd7890a) (w 0x70c298885a9a2b 0x26fc47b4d6797d6 0x22245b383e911ca 0x297c15988d711b2)) (q (w 0x34419c8e830586 0x325446f817502da 0x233425b80cd0962 0x121c2428ca511b6) (w 0x37b446581151c5e 0x15ec6b3854309e6 0xff4340845d17d6 0x7245f5448791c2))) (q (q (w 0x2d9c243881496cf 0x12046528d81106e 0x71c22e8d671c5e 0x26c065448797d6) (w 0x20dc5a788e08197 0x342a5b3c8cb1a2a 0x32565f583a108ba 0x351c1ee8655154d)) (q (w 0x2c1e58383149a17 0x17225aecb5d1149 0x1b044728d7913da 0x23841fe8beb092e) (w 0x2e62243cb67090e 0x3a0c46b8aaf07d2 0x454066816d0586 0x7240e38815106e)))) (q (q (q (w 0x1134638848711be 0x1a0422e84f3192a 0x2fac2bd88e107fa 0xb0e2408440819b) (w 0x38bc0e38cf7106d 0x334469845d0586 0x3cf2066cca517d6 0x15646e242c38ed6)) (q (w 0x35844724487889a 0x28e44e6897e8b93 0xff4470497f8bea 0x2d9e0a28a6093db) (w 0x3c4a5ccc09519c5 0x16246c74beb8102 0x145407084da992b 0xbbc0a8832681c3))) (q (q (w 0x22c201843689b7 0x145608c8b84886f 0x9425c2cd3511c9 0x1c946ac851b085a) (w 0x355c02d87db0212 0x137453585150a1a 0x9f43ea4251828a 0x329625285d104fb)) (q (w 0x198a671ca1102d9 0x2e14671818d199e 0x23841fe8a6b0a8a 0x3bba128c251028a) (w 0x2e1612888370846 0x1a045c285630da1 0x32c2667c3fd0d2e 0x14245358cb908c2)))))) (q (q (q (q (q (w 0x137443e8a91199e 0xff43408b850da2 0x3acc18a487d8d2e 0x202440187550f82) (w 0x2d4c46583971ada 0x29ac0fe83ed024e 0x237c33484dd0a12 0xff43408b850da2)) (q (w 0x21f446c88b30d2e 0x1a0434b86d10afe 0x3bba0fecb8507fa 0x20dc5c281fd0d96) (w 0x3941e241fd84a2 0x21f62208d4914d6 0x238a5c2c18717ad 0x7f447048e3802a))) (q (q (w 0x32c633c8d5e83fb 0x238477786c30845 0x7f44728251106e 0x19343208b6283fb) (w 0x3072128c3970bea 0x186a211c7b51366 0x9f43134c1d855a 0x1c14613427d8bea)) (q (w 0xcfc428470587be 0x3fc2144ccf918e 0xd441408efc8853 0x116625e845886a3) (w 0x328409c80df05f9 0xe5c16e87510e8a 0x104c2448c6299c7 0x318e2048df88913)))) (q (q (q (w 0xb9c18483210dcd 0x2b5c156832a8dcf 0x2ef42094ad7844e 0x122c5158151003a) (w 0x542dc85b70656 0x196c570835b0cfa 0x6c2c482e709c2 0x1b9a68ac26304d2)) (q (w 0xd7c1aa8d15021e 0xb9c2c484e10cb6 0xd7e087830c86ab 0x9bc0fd859b051a) (w 0x6c1738589044e 0x179c60e422786aa 0x9bc18286af0b36 0x2b5c19583270cb6))) (q (q (w 0x6c17380e501d6 0x16dc2dc848b06aa 0xc32072c589044e 0x3ae0fd859b051a) (w 0x324455c86770039 0x54407784130cb6 0x3ac13786db15ae 0x16e42db848b01ca)) (q (w 0x5400d8355044e 0xb62072c2e70b12 0x233c00c42278f2e 0xd6c32d84df1e16) (w 0x16cc20980630656 0x30dc67c826f05ce 0xa3630482270b12 0xb6611581ff1241))))) (q (q (q (q (w 0xd562ce8b2f0785 0xd54316868d05b1 0x39414685b90456 0x307c2cc82270b12) (w 0xa342dc822b06aa 0xa3611380e50b12 0x8ac1e281ff06a9 0x3942c485b70b6a)) (q (w 0x1b43c642d9844e 0x16ce1aa81ff06b7 0x7ec07584ed0b39 0x28ac3578a310cb6) (w 0x16e40318ad70656 0xb9c2c485b30456 0x3ae16c822701ca 0x89e316868d1241))) (q (q (w 0x318c75d83dd0b32 0x162416c80eb051a 0x89c2da40eb81ca 0x7fc60f83c50b32) (w 0x162407283550b66 0x18b434688a281cb 0x14c44f85550b6e 0x3962c480e503aa)) (q (w 0x3940eac4111bf1 0x227a072c58901d6 0x138c56c405380a6 0x1734226861a81d7) (w 0x22dc7078946844f 0x18440ca8018851b 0x1dc5d78242832b 0xb66785859880ef)))) (q (q (q (w 0x3c1c13743558bda 0xd6c1aa801889db 0x14c36d84ed0b12 0x13b61ad80630456) (w 0x1abe5fb853f11c5 0x137c278853111c5 0xb646b88d848dcf 0x34023c6c5891e16)) (q (w 0x2e3c20483d91caa 0x1b0c346489f8b12 0x14ac2998e3c919f 0x2b66176867e95af) (w 0x268460ec6191001 0x318e36588430a9a 0x33ec68ac65509e1 0x132431880a10066))) (q (q (w 0x8026b3c4330872 0xf0c21c4d719552 0x12ec21e4d81878a 0x15e26d2c3d71b1f) (w 0x2b026d3c4450892 0x355435c4ac18282 0x325a6aac6670c82 0x206a14dc9a10536)) (q (w 0x2b6a6d7c52b0a66 0xdcc1db89e793ce 0xaa41164de3872e 0x383e0c081b29bf3) (w 0x14a722cf1d00a5 0x8dc0294e239c46 0xbde0a582f6846f 0x2e1267bc56d19ed))))))))) (q (q (q (q (q (q (q (q (w 0x139461f4b8585e2 0x335e2b88cd6987f 0x1a32576caed1be1 0x47c6e84df18d76) (w 0x226620588989ba3 0x9d2301c5c10c05 0x16245e9427585ba 0x2da65b4884e97a7)) (q (w 0x3342053c567014d 0xf640764cd19aae 0x3956259849481db 0x2e8a731c01306b5) (w 0x22343ca4ba384be 0x1a1a446c3c5078e 0x32742194e678cd6 0x185667d84010c2a))) (q (q (w 0x29da73dcb5b108d 0xde44f04e838cd2 0x4fc0a487ce93c3 0x24f47ac89509d2b) (w 0x48c3928d851856 0x366a615c1ff07d2 0xf1c00c8aa7081e 0x13c4594846709be)) (q (w 0x2c422c4d9b8b12 0x12d42608ebe88b3 0x3a7628388d09d37 0x2df2752c5610a05) (w 0x364c4784ea988ba 0x31d2756c8fd11fe 0xd440d94c758996 0x3ace4cc817f033e)))) (q (q (q (w 0x109275ec1c71d85 0x1f4259ac427166a 0x92c21d47d18ade 0x335e66b85829d87) (w 0x21ca769c45d0b05 0x197276fc5370376 0x3bce29b857b0046 0x3b7e7798edf10a1)) (q (w 0x198a779cb8f1951 0xe3c6c34edf9dbe 0x9442e7806e9b0f 0x1be2fa820f0582) (w 0xf4a128c0951a95 0x1b5459a43d38bea 0x1c2617787088dab 0xab420980631505))) (q (q (w 0x30e515848b0186 0x1782156c4131905 0x181c35645e19946 0x78437246ad8d82) (w 0x5d45b78e2c9507 0x2043c44d4b82de 0x4fc3c44efb811a 0xcf44c74efd8292)) (q (w 0x3c1c08d8d4a9e0f 0x38dc1f68d429a97 0x134c32a84df09fe 0x13fe2bb852689a7) (w 0xc9a293c14911cd 0x100c21d48e785ce 0x3c1e62e88e09a87 0xa6a78ec4c51a75))))) (q (q (q (q (w 0x6ec41b429b8a9a 0x14dc42d4f41997a 0x3d06470885b9e82 0x16142f98af90b6d) (w 0x1f6446c85931b9a 0x1fe4133872b0f6e 0x77c1b887fb0fee 0x2b8e33485d115c6)) (q (w 0x2be6340861f1661 0x32024d3c9a70b21 0xf2c5424c818812 0x10cc2c2820700d2) (w 0x100469985bb0876 0x14fc2988e2f0c22 0x174424b84a111a2 0x184467d4a8593da))) (q (q (w 0x14fc29886551c5e 0x71c41b8a1109e2 0x19043da85910796 0x2a143158b970faa) (w 0x235457c83a1031a 0xb044f685d11e82 0x11f22c8c8d911c2 0x19ac1dd8dcd0bf2)) (q (w 0x293c06543bb8cda 0xe845ef80cb9196 0x5742c885870f86 0xf2c21a83ed102a) (w 0x234424b8ce11722 0x27b42e88e310942 0x11f64708cbd11aa 0x29dc34583710775)))) (q (q (q (w 0x164446d847d0ff2 0x1744718849b0582 0x238465e88d513da 0x794026807e8777) (w 0x83c41e8bdf0486 0x110c37b80cb0b0e 0x1cac51c87f918fa 0x305c3dd87b30f72)) (q (w 0x128440a88d10776 0x38c4670849b093e 0x5742c888cd11b6 0x32f446a83a10582) (w 0x1364f685d111c2 0x234203fc66311c1 0xfb4034841f0872 0x293c1078bdf0486))) (q (q (w 0x28e460b83cb00fe 0x1f543e9872b0f6a 0xb04470804d0fbe 0x161c4f685d102ba) (w 0x1fe39d804d8b22 0x32e2fc820b0b51 0x31f423a82610ead 0x1dfc132826b1bba)) (q (w 0x19a45718be91166 0x174430f88cd11b6 0xb044f685910b46 0x7962c889ed1096) (w 0x8d402683470b92 0x238203fc07f11aa 0x794472807f1992 0x1fe02688371dde)))))) (q (q (q (q (q (w 0x174424e8a1f193d 0x9862a6896e83cb 0x26c44d58b330629 0x2c946278d84868f) (w 0x90c6f3820703b6 0xe8603d86eb1556 0x3caa1ddcb710629 0x122c56f441f85a6)) (q (w 0x137443e8c4888eb 0x101c04d8dd888fb 0x127e01987248937 0x2a22232c46501a5) (w 0x164632a8819006a 0x10f22d4c85b1ddd 0xeea066c3dd019a 0x10ec0b683ed024e))) (q (q (w 0x28440e488150992 0x200c0e187550f36 0x15346bc83971012 0x2d3c78388cb11ca) (w 0x216c46a807f11be 0x16a441b81fd11a6 0x1fe1fe80cd11ae 0x20dc03f8b5b1159)) (q (w 0x5d2066c0690b52 0x17260e183bb9422 0x20dc19c80690775 0x216c46a81c30b52) (w 0x235403485c88777 0x17262d4883710b6 0x192432589f317bd 0x236444486f784fe)))) (q (q (q (w 0x28440b6812714be 0xeec2e48a4f0386 0x235403480cd11a2 0x20dc0fe88d310b6) (w 0x222473740cd8b52 0x234c42d88d511b2 0x20dc19c80cd03fa 0xeee20d85a9149e)) (q (w 0x17266db8b8f1905 0x1bac1228b011249 0x36443ef87d70e56 0xeec2c48d0d0be6) (w 0xb04066885b11aa 0x20dc19c804d11ae 0x13450e43bb8b52 0x1cee2d488370672))) (q (q (w 0x2a9c145845f1ae1 0x1cec41ecd851a02 0xcfc1fe86810b12 0xce402688d70c3e) (w 0x36821fec5a9106e 0x16642c28bdf1916 0x1c8451c804d11ae 0x1cac3ef8e310b9e)) (q (w 0xb04527820f0486 0x23441fe88d9019a 0xce442d88d50776 0x10f2066c5a9106e) (w 0x33424b84a71722 0x235c1dd88d107ba 0xce442d88d5009a 0x2e42026c5a9106e))))) (q (q (q (q (w 0x20dc42d88d50392 0xce4468807f0b52 0x237a03fc5a9106e 0x5b2066c04d18ba) (w 0x1c50888d914be 0x216c46a80cd11ca 0x20dc19c81fd11a6 0x33603f85a9149e)) (q (w 0x312427889a51a19 0x23404087db09c2 0x1c0e488d9102a 0x7f4469885b11aa) (w 0x293c19b8339067e 0x20dc0b481670836 0x317447241698b52 0x237c03f80cd02d2))) (q (q (w 0x2ab2026c663009a 0x13203fc7a90c86 0x13642d88d50386 0x1f5a066c4891905) (w 0x34342f98d8b0742 0x2b120b4c2c10942 0x36420fec26f15c2 0x44475143a18be6)) (q (w 0x15f422b86828777 0x115e1ca86de87fb 0x347a253c5d90575 0x38e410f45a9872a) (w 0x32c2341c5890cfa 0x13447046df889a 0x1cee2468a0a809b 0x3af23d4c56516f5)))) (q (q (q (w 0x38c410680270942 0x1ee43ec823f048a 0x1bd40f18ce31586 0xb744fe8e470dc6) (w 0x3b3c4a183970582 0xc5406f8dac804f 0x28f440487550e92 0x3af46c885fb0ba6)) (q (w 0x391c37a83651c06 0x3b3c1cb82dd13fa 0xb0411f820d048a 0x27d4149420d83c6) (w 0x8340018e150272 0x24146718ac30fb2 0x27f472386e303c6 0x250c1cb82c105ba))) (q (q (w 0x33e2001c0271d9e 0x28dc28840278b12 0x13742d984111a9a 0x37fa09cc58900a6) (w 0x1bfc0818bdb072a 0xac0f587190e2e 0x8360a08e768207 0x9bc44184ff0f05)) (q (w 0x6d40c0818302fe 0x2bc1068895035a 0x54c3c141838162 0x15dc44142938e66) (w 0x159c44144ff8a62 0x55465745118aba 0x15cc2b688828abb 0x65c2ae81ae8ba7))))))) (q (q (q (q (q (q (w 0x2f405480b10ba6 0x1bd613088f08abb 0xa4c4b586ff908a 0x253c0d78a49041a) (w 0x14dc0cb89691106 0x253a38cc5410a62 0x2c438c47db838e 0x157449f80bd0152)) (q (w 0x60c0e388448e33 0x253c05e80a90542 0x211415886f48307 0x33e04080cf00b2) (w 0x25a4067818301b1 0x157449f80bd0a82 0x14444a784ff12d6 0x14c44418483091e))) (q (q (w 0x3122067c7190162 0x984422820d14c2 0x1384478854112d2 0x253c06787830e66) (w 0x1c6427f851112d6 0x2a4058855d127e 0x38fc2bb81b2819f 0x24fc5c28c328307)) (q (w 0x834478884504c2 0x225470781af0e26 0x13843c142a18302 0x5b453080811892) (w 0x6ac4788261108a 0x1bfa158c8950e26 0xac40d6820d0526 0x25ac15085d3127e)))) (q (q (q (w 0x14dc4b4894f0306 0x33c13781810a82 0x2fc05480af112a 0x66c05885311106) (w 0x14fc2988882819f 0x120c4414183817e 0xd4428d80d708ba 0x6bc0868895033e)) (q (w 0x60e0bf80cf0306 0x35c3ed84b51d09 0x6a40d588451d66 0x33c44a8183041a) (w 0x2fc2b381b28307 0x21140e3894f1d0a 0x66e0c1817f041a 0x6c428d853f1105))) (q (q (w 0x66c0bf81ad017e 0x15c45ee41838306 0x6ae7388aa28337 0x132106c14918d9) (w 0x22467542939ade 0xac609d835a8543 0x123e08f810d06b5 0x29b227fc11f13ad)) (q (w 0xfc3ee45118cd2 0x15761ee8d471512 0x2b2a2e9c607177d 0x53c53546f592f6) (w 0x1c6601584fc8dff 0x10ca3edc14f13a9 0x349c39248158806 0x216e448804c906f))))) (q (q (q (q (w 0xbbc00484e516c9 0x149c48a8b8306b6 0x12440d640098296 0x5441ad45278362) (w 0x14dc437488982b2 0x22560a6835a9123 0xca2456c3ff1b11 0x17c2459c05900ae)) (q (w 0x19cc02645f184be 0x2940a985268ce7 0x30bc06c8cab032e 0x2142293c4b7017e) (w 0xcc22548cb9a96 0x205c2c080da919b 0x1b445e9824b038a 0xa3c12f8afd0cba))) (q (q (w 0x7c42cd82851c72 0x7c63318589163a 0x7c4468cd611dcd 0x36120f8c66315fa) (w 0x2bf2469c5891cf2 0x1b42468c66311a2 0x2356468865d0a56 0x1b4446a85331c69)) (q (w 0x2c9424588d10cba 0x162433182470b6e 0x235623382d891a3 0x198c19f8ee511a1) (w 0x166c34788d291a3 0x7c432e858911a2 0x27346bd88ec91a3 0xbe43ca873f0822)))) (q (q (q (w 0x2c9432d82db05e2 0x76c123868309be 0x18242cd82d91e06 0xdbc67d85f30c5a) (w 0x87c47f88fd11de 0x234436086c70d96 0x162419d804d03e2 0x7c6331865d1102)) (q (w 0x17ba10fc20111a5 0x38d2123ca2908ce 0x5406642f186aa 0x2a9c54983dd05e6) (w 0x98c178844909be 0x91c35586a30b12 0x7c432e86d11d92 0x336477858919f6))) (q (q (w 0x166c6bd81db1839 0x334360862d11fe 0x23bc67d85f306de 0x134476865d0b12) (w 0x36641a040cd91fa 0x198c32e80cd0af6 0x366c68040cd83e2 0x3be41ee8ebb060a)) (q (w 0x2172123c6630b12 0x23bc178c1bb0a6e 0xbd452781690d07 0x23ac0f888af0cc6) (w 0x33444088f9048e 0x23443658ee691a3 0x198c06682f5149e 0x28dc63640cd8cba)))))) (q (q (q (q (q (w 0x2ca43c644118822 0x1e540748e351e16 0x137420888991102 0x2cba468c58903e2) (w 0x23462c488d10c8e 0x45477940cd819a 0x70c061885d1906 0x162467d88391dd2)) (q (w 0x23bc46886c703e2 0x3344f7865d0d92 0x18542978e348187 0x1b1c2c483dd1572) (w 0x33436488ef13de 0x5a406148d18cba 0x23e447788d111d6 0x22bc06686c70d92))) (q (q (w 0x28a2061c65d03e2 0x18fa066c61b04be 0x71c428416980ca 0x2372468cb4f03e3) (w 0x20046bd88411d1a 0x134429836f0c32 0x10c0ed81d301ca 0x16640e385890b36)) (q (w 0x23445a7865d0c5a 0x162467d85f31b2a 0xfa42338d0083a7 0xd6c46bc589155e) (w 0x236e0e988d691b3 0x18c2768521036d 0x2d041ad8d0900be 0x1a8c35586a911b6)))) (q (q (q (w 0x1b44764858919f6 0x74e2bd81d30cba 0x13b62c48b4111b1 0x139e33c84e71a45) (w 0x7f410080ef15a1 0x34046c285ed1462 0x1b6c273801d07b2 0xbbc07285891d92)) (q (w 0x7f62f78a2881df 0x30c5a78ee503a5 0xbbc2728d2283a7 0x7562c481d5183e) (w 0x1432272c0e9183d 0x191c10044e78642 0x3946808d850516 0x236612f81fc8db7))) (q (q (w 0x236e36d83e91111 0x3ae0758b390da1 0x3c2a1f3c3e70025 0x1974331831b01d6) (w 0x32cc2db88db0db6 0x3ae2c485b50816 0x97c5e786a31455 0x16242cd8a2903aa)) (q (w 0x368a0eac65d01ca 0x97c515431b923a 0x1b246b081fd060e 0x245c0ea84630636) (w 0x1b6c46d80eb0cba 0x30c0e980e50b12 0x89c68484ec81d7 0x75612f82631456))))) (q (q (q (q (w 0x3942c486c903fa 0x3b9436842278cba 0x89e23182268637 0x1b2411381d51451) (w 0x2d3c32e85890636 0x191465a41d581ca 0x6ec3e88866844f 0x1b0c35588431e16)) (q (w 0x19745a781d51d92 0x28ac36488d883ab 0xf841e280ef0636 0x122c031841307b2) (w 0x16240ea8321164a 0x19745a7805301ca 0x235c10040ef8cc6 0x36140728d010516))) (q (q (w 0x98c2e684ec83ab 0x104c222844d03fa 0x7541ee80e50b12 0x16dc2da8cb30456) (w 0x2d3c77281d501de 0x3b7c4ad40ef8b12 0x74c07580ee83ab 0x147469140eb8186)) (q (w 0x13a432d40ef8cfa 0x166c0ed82f905b6 0x98c2f38c910b32 0x257456d87fb0e92) (w 0x149a0fec1d506de 0x3bc6d185430802 0x18b431b82ed0b6a 0x28a413787130bca)))) (q (q (q (w 0x224c0e2882103fa 0x2d3c32e8d6b1086 0x3ac6ca8c371936 0x30c072804d0b12) (w 0x30e0618b5303a6 0x20e2072cb5b1071 0x23bc5ad80eb838e 0xbc457e41d396a6)) (q (w 0x74e0e98b530cc6 0x23ba0fec1c70d05 0x150442e85350386 0x23c447c8d2511fa) (w 0x22bc06181fd149e 0x42444641fd83a6 0x198a178c4dd1892 0xc6e59581fd83fa))) (q (q (w 0xcdc6a8890702e9 0x13b65a7883488c7 0x7f418d804d1a4a 0x5f474f451d83a6) (w 0x1e0c1158b9f00b6 0x2f0412f8b830212 0xcdc6648ecd0fca 0x7f40a180c303fa)) (q (w 0x30c28e88450a6e 0x89e11382fa8457 0x21a228ec1bb10b1 0x1340dd85279a4a) (w 0x8ac0e980c30a3a 0x3b7a115c31b0a6e 0x8ae115831b9b2e 0x17360df8e89104d)))))))) (q (q (q (q (q (q (w 0xcdc2f2c53710de 0x21340dd88908bcf 0x6ec42645e78bce 0x7f411585e68cb7) (w 0x179e1d38b888457 0x200233ec1c712ad 0x71c42646a38bd6 0x1b6e0e488271d12)) (q (w 0x21ba3f2c22b12ae 0x19f4426488d8376 0x8ac0fe87e5066e 0x349477288508fcb) (w 0x1f9406181c7108a 0x7f4198804d066e 0x7f419b81d31eb6 0x236e7af885091b3))) (q (q (w 0x237e1b185cf1405 0x252a46cc8d90cc5 0x23403648e19a4a 0x4f60ba8cf1027a) (w 0x208a472c1151aa2 0x4f40b749078392 0x24560e48812827b 0x17443da89b315e1)) (q (w 0x256c19b8eea92f7 0x198c198804d1a4a 0x1f9446c894f1172 0x30c0e981fd0456) (w 0x36c01980a483a7 0x3154052c0b30986 0x30c47358c6d1b46 0xacc1038157123a)))) (q (q (q (w 0x7146f382411042 0x106c03d85eb0e46 0x137411a81e31126 0x302c1b78b4f1086) (w 0x253c64d861f0cba 0x7f60e988ef0186 0x1c1467386311a1d 0x74c32e81fd125a)) (q (w 0x210a0fec8ef1126 0x2084115cb4f038a 0x3b323f2c92d0992 0xf7c56648d98136) (w 0x20824d2cc810f9e 0x1ccc4d289d5838a 0x2d3c42181bb10ce 0x23bc0e9892d0fca))) (q (q (w 0x161421481a28fcb 0xf042dc871b05be 0x2bcc71383ed0436 0x90410381cf0b46) (w 0x385a0d1c1e300f6 0x1ae0b1806b0256 0x1f3c0548c2f14a1 0x1ac07c8e17008e)) (q (w 0xacc39981a307a2 0x1c8c3bc8de7152a 0x242447785a30e0e 0x1ec49e81e312a6) (w 0x8ac41081e30c32 0x7541b78b4f1086 0x74c477894f0172 0x106c06181fd127a))))) (q (q (q (q (w 0x6ec43382350fca 0x11e4778b4f1086 0x23bc0238b531171 0x1ae595804c808f) (w 0x74c6b588ef008e 0x3ae28380ea808f 0x4ae0e98c5d11fd 0x2bd410382b9159d)) (q (w 0x1e64400847709f6 0x15341b785eb0e46 0x187c2d1812b0cd2 0x30c478804703a6) (w 0x315408c82f08257 0x2c4c67b8c6d1aae 0x23b433184dd0682 0x220406182f50256))) (q (q (w 0x132095c2350836 0x11c09581a381d6 0x68e0d180468257 0x68c62e8f6f11fd) (w 0x23c40e9812b0c96 0x394457412b8186 0x3d52095c12b01cb 0x71c09541a3821a)) (q (w 0x12ec71a412b808e 0x3ac1a041cf895e 0x59c71a8eb50496 0x73c6878c4507ae) (w 0x309c0e98663008e 0x1e442b688ed11d6 0x3ae09588eb11da 0x10f421d84011e09)))) (q (q (q (w 0x92c02c8df883fb 0x38d43048eb5092a 0x7f4219866307ae 0x74c09588eb039e) (w 0x13845cc8e4a8437 0x8ae44084f10a7e 0x8ac01981a30789 0x16c200842d1c6a)) (q (w 0x11c44081fd0436 0x74c09588eb039e 0x86e2988f548347 0x11a0d1c0470346) (w 0x17c431e421b8436 0xae6124822d0457 0x3ad40fe80590496 0x86c2bc81cf0c12))) (q (q (w 0x198c32e86c11b4e 0x1a04023857b0186 0x13cc0e9812b11d6 0x23f2075c1a301d6) (w 0x3ae0e980eb1936 0x21046bd836f0d45 0x4ae19b8835108a 0x3ac023816509cd)) (q (w 0x97c1668a1282cb 0x182420585ba8347 0x19546988a50839f 0x71c02341fd89fe) (w 0x202c16980a48437 0x39ac0e48ae518aa 0x5940e78157123a 0x8f41f5866309ba)))))) (q (q (q (q (w 0x3ac02380c30436 0x71c42040a583a6 0x29602380a502cb 0x292166cb5301d5) (w 0x29607582cd169e 0x197436388d101d5 0x3aa178c04703a6 0x382427e43c189da)) (q (w 0x260c17f83d10c96 0x1cac3a487e90f36 0x78c40488011006 0x11b4344860287a3) (w 0x16147a387af14a2 0xe4c2f98cfb0cae 0x26846bd829b071e 0x2114417873307a2))) (q (q (w 0x187c06185a3169e 0x70c1b780eb03a6 0x19a402380a50a9a 0x86c16683c105e2) (w 0x3ac5a7883e814b 0x29602381c7014a 0x13414dcb2b01d5 0x2d3c42040a5814a)) (q (w 0x3ce43828d66859b 0x11c279840507d6 0x198c19a8b4f0cba 0x207a178c0eb03a6) (w 0x1e3c2048c85038a 0x1bd4432873303fa 0x30c4a582cd1a8a 0xa6c026865d0d8e)))) (q (q (q (w 0x3ac0e98663066a 0x30b2166c0a505e2 0x3d607a85210e66 0x3bc439981fd0791) (w 0x17cc405882f19f6 0x1fec64b81c9195a 0x153439f8749139a 0x1b1c42880a5059a)) (q (w 0x11c14d804d0cba 0x86c07581d3169e 0x1954758812a8783 0xbc402380c309e2) (w 0xdbc1e082ff01ee 0x3c4432e86c710a2 0x198c19a821b106a 0x3ac0e98b4f014a))) (q (q (w 0x3d2095c29b009a 0xf7c3d784e1029a 0x3dc16d8f470256 0xe3c1e082ff1306) (w 0x20d4788836f18c6 0xb3410d8851108a 0x1343318b4f066a 0x11c2bd80c30536)) (w 0x74c32e86c701d6 0x47814a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,35559425033071141196817581785009692696),(2,1491011),(3,38387195238940657974698025),(4,8855405539813737554073),(5,51509329287318229683920247373133037572),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,77682782190751096599945312),(18,34155733401252737667211269),(19,1085494519158710445),(24,62871780490838325389918353),(28,936830645841281160),(35,136904700846134),(37,10846928735012546469897),(38,1474612),(39,252559716987521837670137520149),(40,886396201694690895436865437737),(41,1966243),(50,8781690634856899723441),(51,7305658333200229924999),(53,16711606324),(54,80273342496881),(55,128456817514859390782857257),(56,10920927381589449711621),(59,89469365989441437534855206),(63,194072191590460),(83,72846082598948770449334408),(90,6936754980772325261445),(92,1139536063473451095),(98,8781650092566125265031),(99,8301967182757513871510),(100,131401304367238),(101,13208377720165357707305),(102,5152326322788406886840010811015336),(103,1026907036435193956),(112,262472003489930288054682533909),(113,15827698258648691277843),(114,1121496366397587480),(115,8892253978219175354504),(116,69823915677937120580886660),(117,136904701296694),(118,1085494519158907081),(119,1040457422702338226),(120,100067639189659),(121,116010960257179),(129,421967749281364223386256700565464404918293),(137,55617266207344130883035289),(139,828761847507329157),(148,1396149973036507155),(150,2150098843603716468584700197396484),(156,5152326320370296930119134811062418),(158,6789226061979496620145),(178,117657945514070),(180,633898146676437117014570901686),(190,1013423726082072711),(193,8412422443576889213028),(194,66196437058138960729112723),(199,8781690634856698331304),(200,1441185968840482837),(201,7342659925882862485639),(202,77077839584555615481380999),(205,1148554259388358860),(209,77380550699847784177459345),(213,115465624213973144219402310),(229,421967749017621098016838501415330152333316),(230,17047003262),(231,1085494518219399334),(232,13245334269153927553118),(233,136905305677878),(234,138555176222816),(235,123709488152729),(236,9298240002969432629444),(242,37783101282035263670394928),(245,10773348923201055662084),(246,10773389486384832880644),(248,138548666663009),(254,1085494517279465605),(256,810742502202318980),(257,1026915284316102788),(258,11806479219254102499369),(262,1040449725516685447),(265,13208377720165357772847),(267,9408807840581996822660),(268,589386673847065438610858651662851745628200),(269,136904700248089),(271,623994323872435721635712270468),(273,115462211051653),(275,114859316620748507757060116),(276,1148555910400819431),(277,623994626362140554120622637231),(278,819750800968704134),(279,1035927981531660455),(280,1035923583082487942),(281,69520023849408354581545094),(283,1335449),(284,767569071230020001291464646665),(286,1335320),(291,76171514154727766857523362),(292,833265998501306502),(296,905309847033135237),(302,125908041670854),(304,4686035998007800291353),(306,38388006967746293205286953),(307,38388006967746293205008432),(309,115154353777909426801123369),(310,115154243088435036375621705),(311,102266259734690),(313,71946493676245762537683182017566621702),(314,886454532439467932373360123908),(315,10920963408737201324040),(317,38387195256937462955900969),(318,38387564223370526038982704),(319,31133049917338539434254358),(323,77682818994189793674821800),(324,76776087272057784441937961),(326,89469366052500624518725640),(327,138554573168781),(329,140754199715892),(331,1612345298024652847),(334,8486011239493997764656),(336,110513267875975),(337,72543223797123918272233608),(342,571996610354788228586070671494),(343,314474553079592963810383011860),(344,1080948033342980228),(348,343044673677457040960434250592501588353158),(349,13577312604387119833129),(353,119997989111268247358480454),(357,1085469776657326242),(360,14315123785353289572356),(363,8707894651362471116941),(364,1062975421309206734),(370,9408654724793481052317),(377,837769598330101906),(379,824242854582845526),(385,37783101291044111051563044),(387,9372026980363782439110),(397,16711950460),(398,1121523314164293758),(412,101715093651496),(419,15237402456538739040278),(420,10920936384940078211079),(422,1085493418707771593),(423,130870721258093759498174490),(424,105016045478050),(425,138551150084251),(426,8449626719135353905325),(428,1071983719068778662),(429,131951194325124),(430,140200014946457),(431,846776247694688403),(432,828762948898046100),(437,1387164214124494893),(442,51177427936563469212387985891740778502),(445,1026918033095172228),(446,851279847053607069),(447,1139514621721690274),(449,4612235516962065334352),(450,9334881263145278742681),(451,138551150149807),(452,138551150149788),(454,38388006967749042118574128),(462,11437553313092724973609),(464,13577880060690088665136),(470,8486484173537817460935),(474,487302628465916385529830490323858858819628),(476,7895895594564756512854),(477,707149264204210309),(478,1612358493171146819),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(489,38387564200851425773150249),(490,1459221259950268420),(493,112713431916677),(499,1031444175261311109),(503,125354795368545),(504,13208377720165357969481),(510,114860939934234693262360653),(520,69823804979455532377374855),(521,963883583378350214),(522,1035941177416278150),(523,1035945575462789254),(524,1035945575865442438),(527,1085469776657268881),(528,38388006967745190941876265),(529,15385147566807593812028),(532,14499438108649850052614),(533,26296424243129542303227924),(539,8449545648294411444359),(543,1040445326866129032),(544,14899929286),(545,15053020595190753755202),(547,923326993851793540),(549,932334193106534532),(551,986377388634980484),(552,65894242622850078675615876),(555,14352044305545041469484),(556,923348435066822791),(557,72543998803600184572494024),(561,75262384536030503792418856),(562,7674768880898411708552),(565,1121500773102297223),(569,1657386792527716400),(570,633901471333108000992504938695),(572,4685981958111276752969),(574,8412715214939754872964),(575,13134644792563942072388),(579,1035951624051941576),(580,77078245336349749439611014),(583,131951932645510),(589,532374972757682964120619630737),(591,118210654445701),(594,13577366650332836864017),(595,13577366650331427348521),(597,2271892347914856037619194541916176),(617,56829669458245687793955086457262235670),(620,12618036865012607426579),(621,968375087236694163),(626,4685803661178150183250208442335364),(635,684627416702812257),(641,122060220809351),(642,2924855),(643,16711590041),(648,4686036004055584063548),(649,4612235510914549940284),(650,115458989695109),(652,129757741654180),(654,92369446043673),(655,8892371100950639263949),(657,34155954870293305093668937),(658,8523427206779433664659),(659,68914527665196939723743260),(660,1040442027995627655),(676,314468810091802611547632033836),(679,14093884496543895789647),(682,15839568035),(686,8449626714736971645096),(709,8523413693780588937384),(711,14020088501502648746021),(712,69218788604267915004674185),(714,13134536697924534214661),(715,65894242622850079749456006),(719,1062975421308903557),(723,93393320049403090404974596),(724,2535581007851886648684505389809719),(725,139648446742553),(727,69521425950599287018160262),(728,123155772080153),(729,72543998803576541917888646),(737,34156139364759487774007332),(738,208915598762037),(739,38388006954235494054682697),(740,571996610354788228586070671497),(741,12987079847173117632585),(742,1080965075907248157),(745,9408961006405741748350),(751,277331515939669825596911108140),(752,421967749342211455522458759613479662010372),(754,1080987617976328304),(755,9408879910273146044591),(757,15385147562956551528489),(759,1135039063399170220),(769,33854018585804027250196524),(770,311994441502579288907440308268),(774,1153061708514320574),(775,9445881516150320775343),(778,5152348606011160997626634615423073),(779,140204511453359),(780,1878069768117198884),(781,1144046262788145326),(782,76775681912113108325081253),(786,208915598696508),(803,14429757573),(806,38387896273771049448300582),(813,131951596797981),(815,9445768917363543572679),(823,14093884491596093415511),(824,1657456611449118793),(825,100616186830900),(830,131956428636185),(831,105015844151461),(833,100062001020953),(838,140754199961781),(840,1033125767164584837124),(844,12618144960200965808201),(846,7181353014),(848,563008784071827497),(850,1085494519158989007),(854,9408961006405741428833),(855,923336891671183495),(857,279803768023152502811975254024),(874,6652877960071084024494451570294788),(875,139653077254169),(876,1769950938648330244),(877,131953744281697),(878,13208364209366677250121),(879,9445881515601102094555),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,986396082614501511),(884,1878069768117198868),(885,3449161),(886,1400688211777126460),(887,4169450593402741030960),(888,122060489285782),(890,4686035973815121715225),(891,31133049917346786107006998),(892,628943060570866151695617171481),(893,1769972931565568044),(894,1033125766064871882756),(895,14899929235),(896,1992356458997280194564),(897,905309847033135249),(900,1121500773102067859),(901,3547417),(902,3219739),(903,3318043),(904,1143996227424518168),(905,105015642783906),(906,3219749),(907,3252517),(908,846779399837861169223054827526),(910,89162190343223924555874370),(911,2150170653798176453410861072367660),(914,14430011540),(915,4612194980714644938793),(916,1153054011731583152),(917,3547433),(918,124826092160020613624643610),(919,126035017979635242799349786),(920,4685981958111276490793),(921,12282208403),(922,136897654390896),(923,1139543212245459092),(924,311992929976338370547801489474),(925,126457260597391),(928,1031448573240713380),(929,3121461),(932,3547445),(933,10920801280799883444249),(935,3137847),(937,74960817226978738568347796),(938,3547447),(939,14942340130748496445506),(940,139648178307169),(941,1896082519909613618),(942,140202162667718),(943,11437445226701668032534),(948,3547457),(949,3252549),(950,8043721778971679006760),(951,6936754980772325261457),(952,84628017435285879810891796),(954,756685010740740136),(957,1153061709319880926),(958,3481929),(959,38388006967746293205024816),(961,1026900988382969956),(962,900800198816596040),(963,14610298737421724516418),(964,1134987379439861884),(965,1143994578694602878),(966,571997517196726894896272965764),(967,963850593599782998),(970,819735405523927094),(971,15369576611),(973,3449175),(975,1544804499565822014),(978,1035908187637710950),(980,1153061708514468047),(982,3514721),(983,684627416702812184),(986,3416421),(987,3449189),(988,3481957),(990,255046176679795866753950859272),(992,3449191),(993,3481959),(996,1148539963320803478),(997,2271899778577775274351287710793772),(998,2271904730338006202848682145497134),(999,1008886589873487968),(1000,1148538314254688406),(1004,3481969),(1005,1013428127551529107),(1006,8449626707038980866180),(1008,1860053722890649650),(1009,657604719426961424),(1011,114856402354971227422957628),(1013,138548934582325),(1014,51177427936563469212387987540404125700),(1015,51177427936563469212387987541813526534),(1017,93697396390427831495442470),(1018,125908041670792),(1022,3137845),(1023,1085493419378811016),(1026,38388006895679900456771609),(1031,1337629569381580838),(1032,68915560935102388437680265),(1034,936862535437025415),(1036,8449559153044570308740),(1037,136354073264332),(1048,548888),(1051,7932946729592270520454),(1053,824258248953725061),(1054,41875550217527243889223946868826112153),(1061,13245334270803194994789),(1066,1035946125218201747),(1067,255046176679795871702692831273),(1069,100616656429108),(1072,1544768760739938326),(1083,125357748822163),(1085,13134545706772720951337),(1086,999917325649092740),(1087,981897982156251301),(1089,1026940575633997924),(1090,38388006882169101574660118),(1091,77077507502626044510847176),(1092,1080982120351064196),(1093,1441220604396478512),(1094,131951865233433),(1096,131956495745052),(1098,1080964526017396868),(1099,8449514108251398111364),(1100,1040455773166649551),(1101,465523892125557326400555437718122614956036),(1102,1540282755445891091),(1103,1040457421762928775),(1104,9371914347487110922366),(1106,12618036865013211799574),(1107,932341889620869256),(1108,1396163716931960851),(1110,123709488226505),(1112,125907571515539),(1113,855785096552194183),(1120,11363757328498919055401),(1125,138550612819992),(1126,7637681711578803675270),(1127,1148554809278128309),(1129,9298240004069145280676),(1130,1031448574113202381),(1131,1135039062996721797),(1132,1121506820416020625),(1133,83571206004760),(1134,1040453574143000708),(1135,1148557009911390269),(1136,76170222351147474696445993),(1137,810733705035423879),(1138,75262421497074844980879473),(1139,828762948898177174),(1140,140204377366732),(1147,76170591758966841065111705),(1152,77077507516117049700319382),(1153,6641530497904686121015),(1155,125353990062177),(1157,419248647526212502388084480795719975976966),(1158,887310291930628229),(1159,1148544913002610895),(1160,7932928714642126086279),(1161,846777897163571333),(1162,92368641204264),(1163,131406069620886),(1164,1333127614860410916),(1165,98967322140813),(1166,14698602646),(1168,136349240836228),(1169,936859236700397701),(1170,12101573072442572177416),(1171,77077913146324988097437841),(1172,2150190453584585897409895756611588),(1186,981902380337037398),(1194,101165607100566),(1201,86321931657268),(1206,9150274191577006022788),(1207,4686035996358532849689),(1213,15385147569556372815908),(1215,15237582624166085443646),(1217,11363649245956354228265),(1219,38388006967745190941876272),(1226,12618036868861838114889),(1227,16980574305),(1228,122055791108238),(1229,828761848849604741),(1230,828762948898250902),(1231,6936804533563372576901),(1232,1720444885033271358),(1233,1720444882952806462),(1234,69823731160949089929142368),(1235,1661887642906411076),(1236,1148536116574019782),(1237,3383639),(1238,8523395679379461947524),(1239,31133308234815862963617800),(1240,3383607),(1241,3416445),(1242,999917328870719671),(1243,139653077254172),(1244,463918594066161671),(1245,130857387319462),(1246,68625127698899583332016240310006505542),(1247,1153061708313116883),(1248,421967749342159458715783104809592705564676),(1249,38388006967746290587762736),(1250,89464311009554755215458329),(1251,1540282755446104086),(1252,1396149973036736534),(1253,140202162667673),(1254,3383679),(1255,3137917),(1256,846776246285262988),(1257,84122774044758),(1258,123154966773785),(1260,115462211281029),(1261,138002199650437),(1262,3121521),(1263,139652674600988),(1264,11363757328498918924313),(1265,16711590057),(1266,1612349146651205702),(1267,176480140107836),(1268,7674552683927042113669),(1269,140203706269883),(1271,17114833145),(1272,17114521750),(1275,1148519072331514006),(1276,1148519072331612310),(1277,6247616059698610531864942471454761),(1278,30527664611779644701933609),(1279,9372085527155850346583),(1280,792725353370058887),(1282,123709488177287),(1283,1720444884831944759),(1284,140754199945385),(1286,38388006967746293205008422),(1287,833251703238492188),(1290,1724940787072729168),(1291,15975740603193746694169),(1292,819739254820618292),(1293,136349710721076),(1296,262470492037476332793191841836),(1297,103366442524819),(1298,896315842521899142),(1299,9371959368633400107029),(1301,1144046262788087982),(1302,3416373),(1303,626453277218428258123119820824),(1305,140204713124024),(1306,4612194980714175078429),(1307,8523413684433464918167),(1308,3383655),(1309,1387177408666705956),(1311,945851176566060885467527635054),(1312,255046176163273525740431646761),(1313,140754602959056),(1314,15237506057473788264470),(1315,38388006967750141026107440),(1317,1157563659545469103),(1318,4685909891718528278550),(1319,1121498015665127448),(1320,13825712261),(1321,1715904446934171668),(1322,1004420927826411592),(1323,4612194980717195198517),(1324,169882936098876),(1325,4612235490570833002516),(1326,124259512500402),(1328,905307647808536721),(1329,101165338624009),(1330,1085481871150817416),(1331,138548935098465),(1332,1121506819476496532),(1333,14899929238),(1335,4686035977664687652902),(1336,1657454962584436784),(1337,32644723813277031559643172),(1338,1396185707164614694),(1340,138003609215111),(1341,85772108308504),(1342,30527590802285351592599560),(1343,34155880916661281571020838),(1344,905324690708570245),(1345,123615100264526885496700934),(1347,9408879922918737887377),(1348,125909249630372),(1349,1017933926738911410),(1350,38387896201690914952200230),(1351,4612235490570833117220),(1352,1040455223410835663),(1354,1333121018059104264),(1355,1148555359436914863),(1356,1121496924677243037),(1357,15101255863),(1358,188574633771068),(1359,38388006895679901799071804),(1360,1333156202632519718),(1362,1121496374854353048),(1363,9298240002969432588484),(1364,936859236566245509),(1365,3449129),(1366,229256563998780),(1368,1387141674270367780),(1369,1603349094557589540),(1370,1121496924677243028),(1371,12618144956902162448454),(1372,1139536614974398665),(1373,1396149973036736550),(1374,13134536697924198768681),(1375,9371945888628964769934),(1376,828746454008995975),(1377,3481897),(1379,3121495),(1380,3514711),(1383,10920927384338698674214),(1385,9334881264245931221125),(1386,1396185707164639270),(1387,123708883927080),(1388,860288146155643045),(1389,208915733127228),(1390,8855464076159572877366),(1392,1148555905367113890),(1394,981897982155882520),(1395,84122774044726),(1396,24181209932205710035435528),(1397,34155733401264832295256072),(1398,4686036006804967055413),(1399,9150670551779823460556),(1403,1711436586065436741),(1405,1121499673590669476),(1406,1121498023382663192),(1407,8449437548707872874653),(1409,12101573072442572193860),(1410,1080973868241920017),(1411,767599902602380218662916603926),(1412,114861087508182335874703428),(1413,9482747975546707083364),(1414,1157562001888608368),(1415,2150098843603716459575852614696964),(1416,10920981453922841731110),(1418,7379454324941129851014),(1419,828761849185280148),(1420,900799097895395409),(1421,1121500773102297238),(1423,131951865233505),(1424,136905372737720),(1425,140203706245310),(1426,127008962560166),(1427,1121528813467713737),(1428,13154820243),(1430,1607853794636169276),(1431,125909249327237),(1432,1144052860529279200),(1434,99143871148959455724503044),(1435,2576175536713622981926657091674158),(1436,123709756727446),(1437,1040455223679312073),(1438,89464237222577360865640473),(1439,881490083173019089726008107049),(1440,137454121574547),(1441,801727055402270867),(1442,1441214007326769193),(1443,14430027926),(1444,1000287590490664064107285938198),(1445,7674534665130284777605),(1446,1544791303614152742),(1447,16711606425),(1448,60150848751903525773131908),(1449,16711606441),(1450,14020088513050473963580),(1451,2548009),(1452,314470321470415540720478142508),(1453,16711491737),(1454,886468435086330460110831534102),(1455,34156213174254881468891184),(1456,8892344050210917433480),(1457,34156213174254881468710950),(1459,968384431072116881),(1460,123705259704344),(1461,38388006967746293204910118),(1462,101166278189191),(1463,828761847507263621),(1465,34156213174254881670037540),(1466,1612356293946564678),(1467,828761849185206425),(1468,140752589553759),(1469,1153054010859307215),(1470,140752589611216),(1471,1031446924644434117),(1472,1153054010859249871),(1473,101165338640517),(1475,1076487318427582614),(1477,487341180580489076776048147448436835418128),(1478,846777897163235461),(1479,127008760733831),(1481,115461875736729),(1482,38388006967746292735410224),(1483,4612235519711582486576),(1484,7785431311701242953865),(1485,118210654806169),(1486,122060489285767),(1488,13208364209365737611302),(1489,138551150108828),(1490,8449437547608159715461),(1491,1612349146651205670),(1492,1040445876621869191),(1493,7748766889280406320438368174661726),(1494,13577375657532561612848),(1495,131951059410985),(1496,828762948696850495),(1497,13208332683068834390054),(1498,1080961229026295973),(1499,8781650092566125265041),(1500,572025875844210726),(1501,139646432944181),(1502,1085493419445952713),(1503,1121527164602982526),(1504,101167351931028),(1505,1720444885033402430),(1506,1135007172124975158),(1507,1135033560404377661),(1508,139104932864184),(1509,125355601207437),(1510,104465954168995),(1512,77077913371533560258347208),(1514,828746454008397840),(1515,968371786755506323),(1516,118209647976595),(1517,1396163717401862163),(1519,13208332681418425950249),(1520,99516138307731),(1521,7674777890300112208007),(1522,1148536116574019785),(1523,67103426629301357362954382),(1524,13208440776058035019846),(1525,936832844864520327),(1526,11437373169107428777991),(1527,1144034165945630846),(1528,779215654804922503),(1529,1148550411634647175),(1530,122060220784775),(1531,13758783636),(1532,14020097521898996146236),(1533,118211393142934),(1534,208915598377019),(1535,14093426709),(1536,136354073264285),(1537,14094753694022032130095),(1538,4685743240939995267094),(1539,1153061709319962807),(1540,517249969381994377072934743620515988398126),(1542,12654930343813439741990),(1543,25502392379),(1544,122060220211335),(1545,1135029716073300092),(1546,1396220891536703526),(1548,136354543165644),(1549,12101424440460527869977),(1551,108312969494662),(1552,1333088032240345093),(1553,122060220711091),(1554,631425591586668718407550746814),(1556,118207567093831),(1557,567044244516922971351129858073),(1558,9298167939327006572692),(1559,1085481321462112396),(1560,1085494518219399313),(1562,8043748802220925706402),(1564,1445725307562344510),(1565,968389382095954055),(1566,108207052178234428816678950),(1567,118210788794515),(1568,4612235513113841639501),(1569,1711436585125765173),(1571,1117025213370474697),(1572,1026936177184374916),(1573,3456759802610970293228846808983953707041439748),(1574,1085481319381696648),(1576,139104327958556),(1577,8412697195593711812805),(1578,8412697197792869286036),(1579,9408961006405741690977),(1580,2941239),(1581,1337624621243465764),(1582,17114800369),(1583,1013429776953188487),(1584,13577366650332836921392),(1586,8855446076609772716231),(1587,1130504673687797908),(1588,8523395679381877997718),(1589,1153061708312854651),(1590,1040449725516660871),(1591,15503908999),(1592,138553499181212),(1593,564557484106178380711255556244),(1594,8892344049661161619596),(1595,131955221045360),(1596,1116979029519540358),(1597,118210990350469),(1598,208915598770267),(1599,118211594543305),(1600,1040445876621942919),(1601,8523413684433464918150),(1602,1085478024403624071),(1603,15436906723),(1604,114362699792517),(1606,1080995317645164735),(1607,1148557009912176828),(1608,139654890217658),(1609,14093884498193834369118),(1610,1040457422433755271),(1611,1720444885033402462),(1612,6789217068525882196125),(1613,16980582641),(1614,1144046262788169902),(1615,13134644785966536564809),(1616,1396185707164639254),(1617,1396172513025081391),(1618,37783101291044111924101137),(1619,110514207260805),(1620,84122572750983),(1621,936845489248256133),(1625,1148554810150936802),(1626,1711436586065690677),(1627,1076486768202145926),(1628,68009825913684786888851607),(1629,1157563659545428159),(1631,101165338525829),(1632,110513267875973),(1633,1153061707440578761),(1634,4686036006805302992976),(1635,999917328065290393),(1636,140204444491960),(1637,101165338640531),(1638,756688860172288040),(1639,9298280511169976664088),(1640,69521167673658755832266900),(1641,139099495530524),(1642,999917328870596761),(1643,9445881507354227957967),(1644,4686035996356855111709),(1645,262463237929061735117369688068),(1646,13208332681418627137543),(1647,140204444623032),(1650,8486470663288422318214),(1652,6198795142532256833576),(1654,101165338599559),(1655,14093884491596093440062),(1656,101165338624135),(1657,7674638263315883761800),(1658,279807698139001512914401493030),(1659,14698602649),(1660,1085493419445756077),(1661,1121527164602957921),(1662,129757876101284),(1663,6789108968389319204997),(1664,129757876101316),(1665,788221753742688392),(1666,55012323650655255618715782),(1667,824251100920053800),(1669,9298240002967956168852),(1670,1121527164602982497),(1671,1040449725382860996),(1672,1878091762712281189),(1673,1035925232349929606),(1674,15235317908),(1675,8449437547608159789189),(1676,118210789040263),(1677,828762948696596519),(1678,1603340847884836900),(1679,309519165997544756919495245870),(1680,4612235519711112724528),(1681,1126026915805282482),(1682,563012082606710825),(1684,139653010145305),(1685,1878069767647412269),(1686,1153061707238989974),(1687,77078245453459833969164438),(1688,1085494518957596873),(1689,1148544913740783817),(1690,17114521753),(1691,41875550217527243446515592201292144773),(1692,84122706968597),(1693,140203907621072),(1694,1153045213558063254),(1695,1603336997177827369),(1696,950360688592978068),(1697,936862535436533895),(1698,8412679160296561352741),(1699,125908175888532),(1700,14899929223),(1701,138550613057660),(1703,9187325324955051303045),(1704,1121496922798080148),(1705,1153045214564835473),(1706,108208269694890482143649862),(1707,118211594543254),(1708,14094540948),(1709,1720444885033271351),(1710,15101255833),(1711,77380661420845722727334094),(1712,17114800353),(1713,118211594215559),(1714,1139536614974202029),(1716,125908511432852),(1717,16712081633),(1718,1720444884832075831),(1719,140754199945369),(1721,1616862088905768998),(1722,1400689311288770615),(1723,38387564200851427920691238),(1724,14093884498192760496183),(1726,1387141674270367764),(1727,591805162583386717836973244550),(1728,7416320781044350500996),(1729,125907571474579),(1730,127008962543780),(1731,1153061706366836799),(1733,1657386792661942313),(1734,11437553330685045284889),(1735,1085480223628624008),(1736,13577312605487772540976),(1737,4686036006804967432262),(1738,1148554810352263394),(1739,16980582625),(1742,237503035449404),(1743,169883070341180),(1745,1008926177124515936),(1746,132504910110856),(1748,4686022490505305563183),(1749,122060220588179),(1750,11363649242107862130708),(1751,16644841678),(1752,119687567288493311217205314),(1753,1441220607819104301),(1754,12618036865012607639574),(1756,130857387704455),(1757,262474118076930293647676858374),(1758,101165338615944),(1759,11437445230550093045801),(1760,6789217068524472606781),(1761,14093884498193834369086),(1762,1035949974515990728),(1763,936859236700463239),(1764,828748653367836808),(1765,12101528030949210136644),(1766,13577366650333441073200),(1767,616566079173800146065191190732),(1768,8449347462419258081413),(1769,1540282755446136851),(1770,819750800968704151),(1771,4685909891719534927897),(1773,100617461989529),(1774,1819524075560099884),(1775,124826276812127629019258942),(1776,115465624213973144219205694),(1777,572025875844169757),(1778,936859236700463249),(1780,15237474527328594370598),(1781,31133049903827740552118294),(1782,140754199961753),(1783,33249260523574189116170278),(1784,1148557009911996597),(1785,84122572824711),(1786,1396207697866973206),(1787,1612356293946564646),(1789,124825391327875845084078121),(1790,14647106643980540108804),(1792,130868507639794965915516969),(1794,122059146608775),(1795,1657386791655301168),(1797,37783470270965980770877486),(1798,38388006967746290587762729),(1799,999903583431532686),(1800,6247296626734953736528353812447238),(1801,208915598770235),(1802,1333091880732368901),(1804,1387137825308483604),(1805,1148550411634647238),(1806,208915598770227),(1807,9408965499558397722774),(1808,15089733919008555704326),(1809,15503483006),(1810,1148550411634647206),(1812,13208364209364596613161),(1813,123155772538976),(1814,1134991228871409788),(1816,1657386792527724585),(1817,1819512527802261548),(1819,1135026966690889852),(1821,101165338624023),(1822,981897982156013608),(1823,140200551743650),(1824,11363433067675876753413),(1825,208915598770229),(1826,140204443983974),(1827,1819512527668027438),(1828,85771570872345),(1829,10470228065),(1830,633902378285772162791825047709),(1831,792729751416569992),(1832,8264848494286016135264),(1833,981897982155915292),(1834,72846562295392469364818062),(1835,6678405983748827086872),(1836,13577312601638340788271),(1837,1008906931979452512),(1838,14093884496544566591535),(1839,11363685274753373192237),(1840,136351724003460),(1841,8855419053362740609158),(1842,623994323798500117755466940549),(1843,208915598630972),(1844,136349710737540),(1846,1117016417277452433),(1849,101166412406919),(1850,1085487370991116421),(1853,1121522762394681368),(1854,127008760971375),(1855,309519165702432890982991708228),(1856,1873531533537984534),(1857,1711437685778686053),(1858,123708883837075),(1859,1085493418036633764),(1861,8486466154740724072582),(1863,108203546837467422882717769),(1864,9335061360393679216661),(1865,1143998428126150782),(1866,8265109703064537825376),(1867,4686035998007800332343),(1868,1121528813467279513),(1869,8302016732800453058632),(1870,1121506268646277172),(1872,932355635596632200),(1873,689133216293068933),(1874,1148541614467727495),(1875,2576145826151499392545709246177286),(1876,140752589611213),(1877,3984960646211910934569),(1878,628949710696143916159818317878),(1879,932355633516216456),(1882,1085494517682479270),(1883,837764099563708551),(1884,1117003218775326857),(1885,1031448572972146821),(1887,981897982156275784),(1888,8892407130847169839230),(1889,7674750867052342616231),(1890,810742502202318983),(1891,8707894651362471190696),(1892,1148554809681158351),(1893,101167351931016),(1894,136901479833736),(1896,136901479833748),(1897,140752589668557),(1898,124809201172684),(1899,16980517027),(1900,1139533857469997109),(1901,2072601),(1902,16980574304),(1903,138555177050236),(1904,139098421690392),(1905,139098422255640),(1906,2072728),(1908,1139547610292175049),(1910,16980574360),(1914,999912929481638033),(1915,1013423728363749521),(1916,127008962584740),(1917,9297848144166682435708),(1918,9298127371192272715900),(1919,16644276249),(1920,16980230172),(1921,127008962322565),(1924,16644833305),(1925,125908712800453),(1926,936857034120347781),(1927,68916446482412814499717262),(1929,936828446482432135),(1930,11363649245956488470569),(1931,1022569606016082725675769102377),(1932,1080948033208762480),(1933,93997782959210404992327709),(1934,140203907621065),(1935,108202661339699891323461673),(1936,3800421130838347161625),(1937,3800421132487614603289),(1938,6641530511650326749316),(1939,8892267504412428304529),(1940,1035913686403563617),(1942,1387190602873348132),(1943,15503769763),(1944,1080967826297438376),(1945,99136086627477144262221829),(1946,9371927889075674161278),(1947,5152328794134201801638031211503752),(1949,1365185175439622160390),(1950,99143871148963304418385990),(1951,446468079699696563647250176208109058965570),(1953,99135717629532080812924953),(1954,114362699776135),(1956,7674750865952830988453),(1957,8523287574847604195462),(1958,628943061603883831368224251945),(1959,16644276321),(1960,16980574432),(1961,139648446742625),(1962,100066027905078),(1963,4685981958111478079561),(1966,4685909891718528278553),(1967,16979787873),(1968,109961364119624),(1969,123155772538904),(1970,136349911621657),(1971,16644276376),(1972,109961632555080),(1974,10470162529),(1975,4686036000204541804585),(1977,139099495997480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739529 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c052cb4f10a5 0x1974360804701d6 0x18c464e404783a6 0x320c15580590876) (w 0x16240238311164a 0x3ae1608dcc8187 0x3d616e836f05f5 0x274095c1c51059)) (q (w 0x2fba0e9cb5b10a6 0x1b4410dc5330a56 0x94c0e2882d05aa 0x73432e831d0802) (w 0x74c5ad8ee510a6 0xa6e2c08d2884a7 0x214c32e82530876 0x5b20e9c1d316b6))) (q (q (w 0xc441a081091d26 0x14ac6944253801e 0xa6c21d840117de 0x141c08788531ab2) (w 0x198c0e984e104a6 0x3cc2129c0470cba 0x9242dd8633054a 0x197436b86d08537)) (q (w 0x34a2152c50710a6 0x141c42982a51ad6 0x2fba152c65d0d26 0x14c429f898d1d6a) (w 0xe1c1c48d25045a 0x1a4c4c982a5009a 0x74c46480150622 0x19740e68ef912d6)))) (q (q (q (w 0xbac1af42a5808e 0x20b415f8a7c859b 0xc441a08bbb0136 0x232477c896b0cc6) (w 0x134129806903a6 0x11c0e682a5059a 0x244042878a84a7 0xbc60de8874854b)) (q (w 0x3cd4263852f0da1 0x10246408c85063b 0x132418e435f8cba 0xd7c6c083df087a) (w 0xc76129865d1156 0x16041afc1c312b9 0x10046c08a5110ea 0x22ac21e84390812))) (q (q (w 0x2fbc1af89de870f 0xd7e2c086d1095e 0xc7441681c912b9 0x16144d38e30863b) (w 0x3b7c4c683070ba2 0xc746cb8d6b095a 0x3604204843b092e 0x22ac1c383cb07be)) (q (w 0x73477c896b0cba 0x74e12981d31192 0x13c402c80330f15 0x185424286550b76) (w 0x11741af8c9b09a2 0x10bc218858112ba 0x94c0e982a50cba 0xc760e28852860f))))) (q (q (q (q (w 0x10cc204878b012a 0x94c0e982a5105a 0x22418e4307860e 0x20b418383df0f16) (w 0x74e12981d3054a 0x24ec03d89251319 0x3d4a129c95d03a6 0x2d6c3ac42a5822a)) (q (w 0xeec04083c6860f 0x2e4144435f82da 0x355a144c23512d6 0x14bc62a8387828a) (w 0x13a40e9857b0da2 0x2a4462a438989de 0xe243ac43c18a56 0x13a427783c112ba))) (q (q (w 0x15cc220438983a6 0x294c34543d18816 0xb744c9836f0ba2 0x2d6c4f1804d1dca) (w 0x26cc58443eb808e 0x5d2216c5d10f6a 0x1b442bd85370046 0x10b4383877110a6)) (q (w 0xfac46480b91326 0x312401b8389129a 0x74c49d804712d6 0x263427784e90796) (w 0xcf418e882c87d7 0x545c782f301aa 0xc7602383111906 0x92c42980d50255)))) (q (q (q (w 0x124c691831d16b6 0x28ac30d8c91164a 0x97c1318285193a 0x166c347828f0bde) (w 0xfac2c48bbf0cc6 0x35623084e9039a 0x214c0dd89b704a5 0x134216833d0ef2)) (q (w 0x4ae4c683cb1a4a 0x365c2a08f5312b9 0x35432e42539326 0x190467e8b3e81ab) (w 0x1fec34586870b9e 0xbec3a287490f72 0x1d621f5c2dd06de 0xfac218c04d067a))) (q (q (w 0x257458683071192 0x187c6b5865d0cc6 0xf2c0e6804701aa 0x2efc316859a81ab) (w 0x2af21f5c1cd0b12 0x1d243dc87fb0c4a 0xb741b789830e8a 0x2322218c96b0862)) (q (w 0x2c341f58431060e 0x35ac32e866312ba 0xc1e1e580470c3e 0x2d6c43a80fd10a5) (w 0x349436888c90a6e 0x354129898d0d02 0x2e44c94253860e 0x23241c4812b129a)))))) (q (q (q (q (q (w 0x25ac129804d13c6 0x214a095c1d3060e 0x4ac33142538376 0x13451386d08257) (w 0xc745ad89e310a6 0x186c64884931a46 0x98c1428c9d1456 0x1a3c14785ef04be)) (q (w 0x16245df86630b36 0x118427481cd0256 0x35632e830701aa 0x4644508c6d0f15) (w 0xbc2095c4dd0212 0x2574637878b021a 0x74c455847d0afe 0x214c32e81cd1b0a))) (q (q (w 0xc1e06a87250256 0x214c183811f05e1 0x4ae06a87250256 0x4ac4ae8a910435) (w 0xa24464412b89ba 0x6ec429871116b6 0x74c278853710ea 0x35ac4c6812b129a)) (q (w 0x86e0e680d51b0a 0x23245bb82890099 0x74c5ad85370046 0x25340e680d51b0a) (w 0x1974364857b0256 0x86c32c8d6b131a 0x34a410dc9b704a6 0x17242348f1284a7)))) (q (q (q (w 0x182476086311afe 0x13c432a84df19f6 0x72441686d10622 0x25745ad894d0172) (w 0x361432e812b0436 0x11c0e980d5039a 0x214c152825310a6 0x35610d895d04a6)) (q (w 0x31220e9c2290d71 0x15dc0e9421b94a2 0xac40b741d38c22 0x94e5ad884c8453) (w 0xe8c57282cb0e51 0x1ab419f856f0aee 0x1b043038cdf18ae 0x94e2d18e4504a6))) (q (q (w 0xecc15b82190205 0x1d541888005057a 0x4d41fa85008207 0xa9633585128513) (w 0xe3c29f81d315c9 0x392c08185311116 0x212411a85a30386 0xbec129876905f2)) (q (w 0x71c1b782dd0e92 0x392a081c04701aa 0x162476482d90a62 0x94c2e785d1108a) (w 0x1fec72181c701aa 0x1a5c4f1804d0206 0x1d2448585108207 0xb741b781350266))))) (q (q (q (q (w 0x35e402688851012 0x143688a09072e 0x187c2bd80470622 0x3542a682350d02) (w 0xa4410c41038206 0x4d438c4291876e 0x1e6c65082f905f6 0x202440187550e92)) (q (w 0xe5c158cd7919b2 0xb7412980d50a9a 0xcec026836f008e 0xb2e29f8ae484a7) (w 0x73c52888dd0ada 0x2ee40e18207105e 0x94c4208c5d0256 0xcec0268833008e))) (q (q (w 0x326c667412b8c3e 0x2372095c2350256 0x20bc52882538aea 0x1b440e184dd121e) (w 0x15ec11e88410cba 0x40c19f812b1ebe 0x4ac4268f5f199e 0x35b2081c33f046a)) (q (w 0x81c4e685b70be6 0x19a456d8a6f0fe2 0x1f8427a8ca08257 0x1fec3f885850eaa) (w 0x14dc56d812b1206 0x1341b7866905ba 0x35642958ae485e3 0xbc442084dd1522)))) (q (q (q (w 0xdbc1cb82af01ee 0x1b0c42681d501aa 0x210c6b5865d0d92 0xcfc19d804d0206) (w 0xac3704103808e 0xbec1b58e33026a 0x2aec18b88a905f2 0xc4400287550e92)) (q (w 0x40c33142f185ba 0x1a7c3a78ca08207 0x14242868545024e 0x81c6344307872e) (w 0xc766508ad5024e 0x354a1c4c14906b5 0x6fc06a880b0aca 0x14cc4178ae51bc6))) (q (q (w 0xb04023852b0a6e 0x35ac4268103106a 0xdcc29b882e8747 0x1b0c06a898707d7) (w 0x211416080470746 0x40c41a8d6b109a 0x81c55088d28747 0x17cc0c785b704be)) (q (w 0x1d944e68aab0d36 0x11c2c483110ec2 0xfd41f583b687eb 0x358406a83970cd2) (w 0xb046cb88510746 0x20d40238d6b109a 0xe5430243a38206 0xe8c42143eb872e))))))) (q (q (q (q (q (q (w 0x11c1cb80d48747 0xab408a8ca887eb 0xeec06444318b92 0x51412981b5001a) (w 0x11de128889688c3 0xf8469b845d1551 0x11dc0b3813b1b02 0x162421886631ca2)) (q (w 0x368a23bc0470622 0x11dc44f81410fa2 0x8c35484610862 0x16243318ec9177e) (w 0xbd41b78727129e 0x11c45c86970622 0x1b044ab86bb03aa 0x1186283804c8863))) (q (q (w 0xfd46b0865d0862 0xe8c11e8103071e 0x10c64f781d487eb 0x31744ab894f1a4a) (w 0x198c19e804d1172 0x76c538859a88ef 0x1d9c51687d905f2 0x754445836f0ec6)) (q (w 0x16245df89ef0be6 0xcf402682dd08ee 0x31744ab82c10cc6 0xe8c34b80471172) (w 0x380223bc10307ea 0x139e6ce849385ba 0xfd41d18507009a 0x35402381031172)))) (q (q (q (w 0xdbc23044ed88ee 0x34e2276c3a309da 0x6fc41044f580d2 0x141c76c804c89f7) (w 0x13416d8d4e89fb 0x49c74a8ca1062a 0x368c2f48d0089ff 0x102c37889ad07ce)) (q (w 0x134143831d09fe 0x162402385070cba 0x81c73e869e850f 0xf9e28389fe863b) (w 0x1342a2831d15a9 0xf9c49e8507050e 0x27344d880d50b12 0x255c16083b70ec2))) (q (q (w 0x11c45c84fd1936 0x253c78a8460850f 0xedc3b18a2d050e 0x255c160804709fa) (w 0x13b40ea88b91936 0xe8c11e810308ee 0xdbc273428787ea 0x1f3428b872c863b)) (q (w 0x3521f3c47b0c06 0x11c18e84779ac2 0xfd41438d9703aa 0x11ec6b588c288f7) (w 0x26b223dc103050e 0x11ec23043898712 0xdbc56d447b8746 0x139e0ea833d009a))))) (q (q (q (q (w 0x2b5417c8e5d009d 0x1d543a489cd1942 0xc7427387fb0fe2 0x13416e836f055e) (w 0x168c3348663067a 0x11ec0238311000a 0xfd41438d9703aa 0x13e14384770746)) (q (w 0x20f2143c8370099 0xe8e1ee85890a0e 0x3b121fac26305e5 0x2a9c15685070bda) (w 0x16247648d011b0a 0x26b223dc0470622 0x1aa446b8389027e 0x139e1798d228713))) (q (q (w 0x18246bf85c91951 0x40c023831119f6 0x371c15c44ed809e 0x182425784011d6a) (w 0xd6602c83588573 0x102c27ec14517f5 0xc4417a8aa489ff 0x2b92289c103008e)) (q (w 0x7ec2cd85ed0a62 0x354308861305ca 0x1f4c41789cd1af2 0x8f441f8d910386) (w 0x20d41608841008e 0x34342f985890206 0x91c289804d009e 0x1a0411e8513009a)))) (q (q (q (w 0x13c2bd8b308a27 0x76c53945178d02 0x195c2c28207061a 0x100469986110b76) (w 0x17a630b837c8b93 0x2b9469985c90c9e 0x8f4090853f0a62 0x349402685d10582)) (q (w 0x17b62008a868b93 0x211430f85c90a2d 0x13c7258103106a 0x108c2c7897a8a2f) (w 0x86a211c9b30ba2 0x195c32c8cb30c22 0x163c688830c8b1f 0x134090842306c6))) (q (q (w 0x38c43ea8e4b1a4a 0x40c41a883f0942 0x35442285d1009e 0x38c43e989cd1af2) (w 0x174428b883f0942 0x20d40278513108a 0x144e4208103008e 0x3541cb854d0a21)) (q (w 0xdf430581a30d82 0x1a0411e804f06c6 0x34520d1c58d008e 0x12dc05f8cfb1e1e) (w 0x14c429f8ae50c12 0x7244058e4b0242 0x337c1a08511809e 0x145e08180470622)))))) (q (q (q (q (q (w 0xe5c18e85110099 0x20d420d851701aa 0x163442680470206 0xb345e589d08a2f) (w 0x7f464081a30f5e 0x11c18886630682 0x20fc264858d0206 0x392c0e4880b0a2e)) (q (w 0x31ca0d1c84d009e 0x68c42041a7834e 0x92431e41a38a26 0x320457286091d6a) (w 0x14c433184c90a7e 0x213402383110a22 0x70c41781c91016 0x20d41cb831d009a))) (q (q (w 0x11c081804f0b9e 0x20bc09081a683fb 0x195c31d83510386 0x181c62b86ad0682) (w 0x3543608cdf1b2a 0x16340d185cf03fa 0x11c188823d009e 0x68e289884d0206)) (q (w 0x14c40d3c51f15c9 0x34340e1882f0c12 0x21340d18845009e 0x18cc06d41a38a26) (w 0x34346bf865d0136 0x40c02383110b12 0x60c1ad41fd809e 0xa8c1428ec68307)))) (q (q (q (w 0x35fc04d850701b6 0x11c18885891a1a 0x2942142c04f0206 0x21a40c189e9017e) (w 0xe5c18e41838386 0x141c06a804d0547 0x22ec0c18c5d059b 0x60e0278103008e)) (q (w 0x2fac0c181fd0509 0x18b414741838346 0x162432e850705ae 0x7f602781031a1a) (w 0x60c0fe80cf07dd 0x60e0d1804f0d02 0x6520fecbe10099 0x1b4410f828587ea))) (q (q (w 0x166c283865d0c5a 0x15ec08180470622 0x540278d0d0b12 0x1cfc4e68d7885af) (w 0xb741b782f901aa 0x7ec179804d032a 0x1624023831104c6 0x76c00a804f1a1a)) (q (w 0x98e2838200832b 0x1a0408182d7032a 0xd540818262832b 0x98e22484450b12) (w 0x65413187411b09 0x40c02383111afe 0x13c68685890346 0x98e5c78ba8832b))))) (q (q (q (q (w 0x6242b786ab036d 0xf646bc887f01aa 0xa2c39f8d01139a 0x76c100813b05f2) (w 0x32477c8401078a 0xb741b782631906 0x65432e8507009a 0x8f408180470622)) (q (w 0x13c68685890346 0x35fc1f08aa88313 0x16246868189001a 0x13c08180470622) (w 0x35fc65941898346 0x241a0cac0470622 0x60e02781830312 0x13a0c4cc5d01a9))) (q (q (w 0x1d40f641b78392 0x2aec121823f0e2e 0xfac2eb82091b62 0x303c6c88e310c0a) (w 0x26c44d98aab0fb2 0x1d843b187650ece 0x172c1608311000a 0x199c5cb41ed8afa)) (q (w 0xe541c886b91a3e 0x151c0f68205071e 0x168c2e5857d01aa 0x11c4b08311000a) (w 0x13c08188bb0582 0xe441f58d9083db 0x1ec43d584930fb2 0x11c02785a303da)))) (q (q (q (w 0x40c45d82c112c2 0x1f5415d41ed86de 0xb740f685d91a56 0x120c4978507009a) (w 0x220c23684850962 0x22ec24b85310a7e 0x70c43480470206 0x7b60db8823009e)) (q (w 0x1d542498bed19b5 0x82616e8311000a 0x7b60d181ed0305 0xb3411fc56f18ad) (w 0x259425b84c31106 0x22ec0db882303da 0x68c0278103008e 0x18c432e41b78306))) (q (q (w 0x116a0f6c04f1a1a 0x343424281ed0746 0x40c0c181b70b12 0x68c340804f0af6) (w 0x6de28381a28307 0x361416b845b08c9 0x207c0ed8b870176 0x1f7c3a481c91562)) (q (w 0x36440068b8f0282 0x15ec188892b1afe 0x162402381a30d02 0x13c49f8d0d0be6) (w 0xb040db804d06de 0x40c0c188b7128e 0x40c0d186810746 0x3520f6c183127e)))))))) (q (q (q (q (q (q (q (w 0x7b40238d950546 0x24fc2c481b7009a 0x60e0818183116e 0x1ca431f84831289) (w 0x1b0462b823f0c0e 0xc744fe80d50566 0x40c45b8183009e 0x6de1b7804705ba)) (q (w 0xe3c1cb86ad01a9 0x11820f6c04f008e 0x6de0d181ed036e 0x6dc4a38d2508c1) (w 0x60c0d18103116e 0x196428a835a836f 0x5bc67888110276 0x8fe2c6804d02ea))) (q (q (w 0x40c11f8d250db5 0x8fe0c181a3009e 0x8a667681170451 0x4ec3ba808d1229) (w 0x8fc0ba816f19e2 0x8fe0d1804f0206 0x70c15dc11510b1 0x46e08d804c859b)) (q (w 0x8fc36d82cd1a4a 0x60c0d1804f0206 0x14c42f68e3c847f 0x72450788130a7e) (w 0x1b4402781030386 0x1a04027857b0cba 0x4d47098dba859b 0x86418a83130ff6)))) (q (q (q (w 0x18ac15e82b70766 0x1284211874d0faa 0x349445f82cd116a 0xc4400285a30ba2) (w 0x6dc0c1804f0206 0x1341b7804705ba 0x8660d1823f067a 0x2c1a166cab31969)) (q (w 0x31dc09386110aee 0x13c458f84e106be 0x199c3208abd0796 0x1ee439f89b105ba) (w 0x3c540e488270e8a 0x1d243fd868706de 0x2c7a1a8c36f1e2a 0x35411e8351022a))) (q (q (w 0x6dc39f89cd1af2 0x230c02381831e2a 0x1341b7804f0206 0x68c10c823f067a) (w 0x22fc3b482908433 0x35e45dc831d1012 0x6241b78311000a 0x13c08180470b46)) (q (w 0x11840f681b70306 0x2cc20c1c2190346 0x8f4027857b04a6 0x149a0d1c1830d02) (w 0x2164020803f1b0a 0x40c04683bb02da 0x3612020c04f0386 0x208c0b68037006a))))) (q (q (q (q (w 0x204c7b68d250222 0x40c0a281a30082 0x2a9402781c90306 0x11c0818311009a) (w 0x4e446b82528083 0x8f408180470622 0x1b4209cc1830d02 0x101432e86550eba)) (q (w 0x40c02383110b16 0x60c340804f0af6 0x1f541e5842c8347 0x38c409084dd09e2) (w 0x21142e8883f0942 0x20d47258bd90272 0x68c0c1804f0206 0x94c36841398082))) (q (q (w 0x51419e8d6f1706 0x13c2bd80410272 0x1060c18681047a 0xe5c6b7831d0099) (w 0xeec12980d50da2 0x230c4378827028a 0x70c0e48041109a 0x13c2bd8103008e)) (q (w 0x1060c18681047a 0x14342dd81271be9 0x9241158dd48273 0x73c25b8d571ac6) (w 0x35642988ae50c12 0x724417880b0242 0x141c33184dd0386 0x1a0402381030622)))) (q (q (q (w 0x16340208183009e 0x2f5c32b812a8347 0x35c22381a5020a 0x130c05889ad17d6) (w 0x33dc0a28e3d0776 0x20d44098859039e 0x8f45dc831d040e 0x7240e182dd0306)) (q (w 0xdbc02783b70566 0x1040f681a3009a 0x102058c0470206 0xa641f340d798ba) (w 0x268434d836b08a6 0x33dc4e68a2d1c7a 0x20d43b08763039e 0xc740588207117e))) (q (q (w 0x35c06a86691772 0x68c02682dd06de 0x40c18880050b46 0x7b430f8183008e) (w 0x18b416c40b18082 0x1624686865d19ee 0xc7410388bb039e 0x40c283804d1772)) (q (w 0x7b40c1804f008e 0x69a06bc0b10082 0x182c13782e91516 0x3434352804d19f2) (w 0x20d4422831d0b12 0x11c081823d01ae 0x1040f68183009e 0x10602081890162)))))) (q (q (q (q (q (w 0x2c602089ef12d1 0x343432e89ef0711 0x8f40278c5d0162 0xf8c00a82848163) (w 0x235c23d8195043e 0xc4428389ef0746 0x34342c48103008e 0x35e34b85d3009e)) (q (w 0x2c406b8b0b0cb9 0x2b92058c6970082 0x9bc64782e901de 0x184c1a08d6506fe) (w 0x16246868ec91466 0xc44058884510a2 0x8f40278103008e 0x10446d40b18082))) (q (q (w 0x28dc5c340d7809e 0xc540938b868307 0x1d544e6869b0c8a 0xc446c887df0fa6) (w 0x35402782c1072e 0x6262f980470162 0x24bc0cac5890305 0x11c08183110312)) (q (w 0xc440ca41898916 0x40c45d848b008e 0x6544b241898312 0xc44304848b0312) (w 0x24fa0c4c0470206 0x34344b480b909fe 0x13c02081030312 0x14f4441418981ae)))) (q (q (q (w 0x6560c4804112d2 0x1374347846711ed 0x13c2bd8f0b05b2 0x3320d1c65d0b12) (w 0x68c06b40cd9936 0x1e320d1c1950312 0xab400680190a0e 0x40c02383110346)) (q (w 0x6542c4818901ae 0x162428380cc8313 0x6567748e36819b 0x65455c80ed0da1) (w 0x343432e80c30916 0x13c2bd81030b12 0x15041f740c38082 0x3b60208969009e))) (q (q (w 0x30e05881890186 0x40c28384df0ab9 0x3b42c480c301ae 0x137c13484e68313) (w 0xc4464d86770c36 0x20aa0cac44d008e 0x18c448d81c917d6 0x141c0ca86d105ae)) (q (w 0x2c4020857b0cba 0x13c686844901ae 0x624156800d002a 0x30c22680ed0b12) (w 0x62602383110206 0x1134058868f0199 0x40c0278d0d0186 0x33607680d70cba))))) (q (q (q (q (w 0x166c680804309c9 0x104406686d10c5a 0x34340c484e30cba 0x2c406180ed0b12) (w 0x15ec08180470622 0x38da058c23d009e 0x30e020860919ee 0x1e2471b81050309)) (q (w 0x33677e8c6d1aae 0x102c55e85050271 0x444392821b0796 0x195c32a8585019a) (w 0x21cc2c680c319f6 0x13402381ed0386 0x40c46380b11a96 0x86a061c041009e))) (q (q (w 0x70c439858d09ba 0x1114020804f0162 0x70c43981150186 0x3122061c04f0082) (w 0x49c27683bb0caa 0x252c0e48a4d1056 0x70c43981150186 0x16340278c5d01aa)) (q (w 0x2c46a5804d008e 0x138477d40c38082 0x20ac1dd816d1892 0x33652681c9024e) (w 0x21cc1af81c91055 0x218426940ed8386 0x185c35c8dd5071e 0x294422286110aee)))) (q (q (q (w 0x138407681271c5a 0x70c43983110ca2 0x12042dd40ed85ba 0x20ac05f8f0d1a0a) (w 0xf2c01e86b300f2 0x13c4308800d0a2a 0x354076821b1892 0x8f4188894b019a)) (q (w 0xb040f189390b1a 0x262c0e18873022a 0x231c6a5804d0186 0x11c08180410162) (w 0xe1c10d40c3809e 0x21cc08a858d09ba 0x13c02080b10386 0x13fc62940c38186))) (q (q (w 0x1634392853d0a5e 0xd6a066c0c30162 0x137408c8109041a 0x3360618c9b019a) (w 0x1aec06a800308c1 0x2e445b89470cba 0x13c0618c9b019a 0x2c42c680470206)) (q (w 0x2e67af804e8007 0x10f2001c00301ad 0x10fc78040c3897a 0xc0278f6d0136) (w 0x13c0e185410172 0x3360e18c508173 0x14c429f82b91c6d 0x13c18881c310e6))))))) (q (q (q (q (q (q (w 0x11c00186630b1a 0x40c05c80b110a2 0x316c58840d78082 0x16ec27882070796) (w 0x100430886550b0a 0x14c429f8e371a66 0x1b440e18873022a 0x1340f180d71316)) (q (w 0x2e442888c71a96 0x13c2bd81030cba 0xe00180b10082 0x10605e83ab0365) (w 0x104172837d0edd 0xb92027c10b02fe 0x2c6020819f015e 0x302205cc071161d))) (q (q (w 0x27344d983151cba 0xedc3b087631362 0xe5c3348311000a 0x3b60dd880c81af) (w 0x40e299852b0031 0x40c1ad852b0039 0x1344ec85331ad6 0x21a41b98b448207)) (q (w 0x1da44d98e831176 0x8b2088c8091002 0x3062dd84950182 0xe5c6b681111119) (w 0x4e62f981118cd2 0x2842bf85370182 0xc0ae80470622 0x91c76f865d13c6)))) (q (q (q (w 0x3546b580531b2e 0x1004256843b1ac2 0x6261888b86830b 0x61402b80590b76) (w 0x40c25684010876 0x166026804713b2 0x12e42568c5f0b2d 0x14cc20080128207)) (q (w 0x40c13183c71906 0x16432a84df09c2 0x11c1888d6b00a6 0x6d202cc04d13c6) (w 0x32cc35586a90192 0x4c29e83db0da2 0xf1c641815b0802 0xc0ae80470622))) (q (q (w 0x137c32a865d13c6 0x40e02984e109ba 0x6162048b8f0871 0x65625d86311b9d) (w 0x2afa0d1c01308a1 0x11c18880910192 0x1e24130878e8193 0x56c67d860b0192)) (q (w 0xc0ae80470622 0x68c29f85b101aa 0x1b042bc8195087a 0x320c08184011936) (w 0x137427084e9030a 0x11c188865509be 0x32632e89e30006 0x1f3c3c78dd71c45))))) (q (q (q (q (w 0x13c45948a250207 0x40c1e2418587da 0x71c001410387da 0x14c40d2c5b1032b) (w 0xf5c081801d034f 0x10042028409030a 0x3244ec8003008e 0xc29885b08193)) (q (w 0x6ce2d88002830b 0x1b4414d819d185d 0x20840bf85ed18e6 0xc440d98541038a) (w 0x32432e8003008e 0x7408782eb002a 0x198c4f183dd030a 0x3260ca8b2907ae))) (q (q (w 0x10e422e808509a1 0x12c46d141858866 0x2084298853f134a 0x6540dd81c510ce) (w 0x16402680030192 0x3260e387ce80b3 0x1da0cec1a50005 0xd9c05c41a59586)) (q (w 0x36cc5fc82c10e96 0x21b4437885910d2 0xe5c188800510c6 0x1cac4d981290376) (w 0x202440087690eaa 0x6ec00140b9872e 0x24fc21089468253 0x1d4425a81a48367)))) (q (q (q (w 0x81c02e8319092a 0x1a6c2a285f30b7a 0x5741cb80b912de 0x696098840f0cd2) (w 0x21b42fe8453166d 0xdcc34d801910de 0xe5c05c896f034a 0x2e63348311000a)) (q (w 0x2e40d2c37310c9 0x12340698e488173 0x68c6418b1506e6 0x13ac1868bcb0172) (w 0xc4432c865509ba 0x14dc299852b02ba 0x17cc06240b986c6 0xd6c00c840f0222))) (q (q (w 0x44600180470246 0x1de18b8b5700ed 0x194246820701a2 0xb6c32b8f4b1376) (w 0x4c40ad830d0312 0x340218037007a 0x31242788c55034a 0x198c05c81110782)) (q (w 0x1604299852b02ba 0x35428e88770afe 0x14dc2bd81d50d86 0xc4400189e30a6a) (w 0x2e61b18d6b008e 0xb6c4dd820700ed 0x11c60f8f0f061a 0x31a03bc00302ba)))))) (q (q (q (q (q (w 0x16dc13482a70316 0x1dc2788655031e 0x4c4f18311091a 0x4c46b5887706b6) (w 0x16d203bc0470006 0x13741e040c78caa 0x31429b81388223 0x14cc2958019081e)) (q (w 0x1b0c06a857f0b02 0x278c29a857b03aa 0x3166b580470006 0x15440dd80d710dd) (w 0x35e098896f175e 0x11c188848d0181 0x13c406b8f0d13c6 0xd6c0918003008e))) (q (q (w 0x2afa060c46d10ee 0x31c24680771746 0x6cc0ad81890182 0xd6c09180130222) (w 0x21dc28e80b9018a 0xc0ae80470622 0x14cc2958d6b13c6 0x3542bf85810a6e)) (q (w 0x15ec29a81d50d86 0x348c1348c9080ef 0xd6c6bf82eb031e 0x2e62c480470622) (w 0x2e46dc840f0305 0x2a9c2748f0b1522 0x1b0c03b858911ae 0x35ac4f180470622)))) (q (q (q (w 0x1de29a85330a56 0x3640698283016d 0x1de03b865c816f 0x24f205cc0191cc5) (w 0x1dc0ce40c1838e 0x24b2062c04d00b2 0xc0407740c7838e 0x155467e82d904de)) (q (w 0x9c2c4860b0c5a 0x36e4655810281af 0x13c432a80650b6a 0x12dc61880bf1e1e) (w 0x182418881c51042 0x1dc43b81951b46 0x19633180470006 0xbac2708c911a45))) (q (q (w 0x36e40c787cf04d2 0x22e46158da30c12 0x162400180470622 0x343430480d681df) (w 0x1b04331806501de 0x19603b89e30cba 0x2a9c3688ec91e15 0xc3206bc5890cba)) (q (w 0x312427880430bd2 0x1844659864f0caa 0x48432e86d10b1e 0x35c43b80b900a6) (w 0x484298853f00ca 0x13403b80c50a82 0x14b405c404380b2 0x2e202cc5391d0a))))) (q (q (q (q (w 0x2c144134065803a 0x2e6090804c80ef 0x347a062c0190345 0x14f403240d78bf6) (w 0x3b6c00140ef8a5e 0x4860d380028223 0x137c52e4139803a 0xd5c28d81b08307)) (q (w 0x4c0c180f105e6 0x1014204815b0206 0xbd402383110272 0x3c6001815d0086) (w 0x8941258ca71b01 0xd040788f2f0b72 0x57402383110272 0x198c02182f50006))) (q (q (w 0x34c469986d081e3 0x3c6088865d01e2 0x3b52081c2f51205 0x2752078c0f10242) (w 0x16ec125843f032a 0xc441a086d10c22 0x11c02182f502ba 0x197433181110006)) (q (w 0x48630f80f10802 0x100475a84af1d85 0x11c18883410cfa 0x10c17a800302ba) (w 0x3c609080f10cc6 0x752090c1c703a9 0x56e0888139832a 0x60e1eb845d1a1d)))) (q (q (q (w 0x6263348d751941 0xf5c4ea809d0185 0x2a94001819501e2 0x10c17a815d0622) (w 0x2fe2061c003008e 0x342c3a688691366 0x219407b8d8d0a66 0xdbc6b58537055e)) (q (w 0x358406a83970376 0x10c08880c31dbe 0x6ec44880470006 0x3c606180031ad6) (w 0x137463f8d6b00c9 0x3c40618b3b0306 0x3c625c80648187 0x14ac2998f0b18a5))) (q (q (w 0x30c2208a6b1972 0x13745488d6b00a6 0xf4452841838ac6 0x3a429f801c831f) (w 0x113c1838ec0833b 0x6741ad83c5088e 0x15520cec4dd0be6 0x394a0d1c0530c5a)) (q (w 0x67400f80e911aa 0x3c0c32e88990346 0x1624021804709ba 0x1fec166401f992a) (w 0xbe43a287490f72 0x63c12940e986de 0x281c3fe8d7c8347 0x11f4624854501ee))))))))) (q (q (q (q (q (q (q (q (w 0x30c02384dd031e 0x354334804306de 0x68c08881d51126 0x30e0c1889310ce) (w 0x63c00f84110339 0x10c023831109ba 0x16247648cb30b12 0x7e43388930186)) (q (w 0xdbc00f812b01a9 0x4440ea804705ba 0x60c06185890086 0x219200fc129032a) (w 0x7c09480c38a6e 0x1a143a18d7c8253 0xc09480c08257 0x188c376401f803e))) (q (q (w 0xdbc6028d8d0312 0x10c094c6690262 0x11dc00f8003008e 0x63e0ca894f0307) (w 0x14c40cec53f00c9 0x3b246b088670347 0x63c0dd812901aa 0x187c0218047032a)) (q (w 0x6720c7c003003e 0x3542988cb30c22 0x10c0dd812910ce 0xc00f861f008e) (w 0x358409480d4833b 0x11c0218195033a 0x4aa0cec003003e 0x285c0e941a786f2)))) (q (q (q (w 0x14fc7218ed50ff6 0x7c0218003008e 0x4a443380d50a62 0x6740ca81830376) (w 0x10c00f8003008e 0x69a0c1c18f0ba2 0x60c09c418f81fa 0x397c34241118222)) (q (w 0x35ac4a9413986ee 0x6764d98ada8307 0x56c1b78d8d0e9a 0x11c0018043003e) (w 0x7e62e800381aa 0x65400f8d6112ad 0x132001c0030222 0x273c5fc401f8676))) (q (q (w 0x11e5a988ea8087 0x24d206ac57f0cb9 0xc4988aed1ad6 0xcd4475833b009a) (w 0x752088cd611276 0x15ec088815b8a6a 0x6560dd88628223 0x23aa023c129008d)) (q (w 0x2bb449581299536 0x24c44f1804d008e 0x3b7c59089350006 0x358449d81111792) (w 0x11c5ad883e808f 0x198c5768afc808f 0xc73d89e3009a 0x29a2088c57b02b6))))) (q (q (q (q (w 0x3a6419f8e731e32 0x2c9c42641a7808e 0x11c06a8111034e 0x9545b6823281ab) (w 0xcfc0018b4f039a 0x161c52b4111813e 0x3540888852834f 0x205a023c0471ac2)) (q (w 0xfec75340d5838a 0xf647a48e868223 0x83c48c41b38976 0x73e1c88456836f) (w 0x141c745800d112d 0xf7400184f11732 0xf7c74541d39162 0x86620f8caa83db))) (q (q (w 0x87e40487c71bc1 0x896001865f0881 0x1b7a115ce050831 0x1dea119c0030ab6) (w 0x8fe2b889a90916 0x387a123c9130099 0x15dc77a42498aee 0x1cc07f81628497)) (q (w 0x94e1ff84fc80e7 0x35ba12ac2bb1069 0x71c12a42638d86 0x1b046f642558386) (w 0x70c29f88588507 0x33dc1298e3c850b 0xa6658d804c8523 0xa4442a835f19a1)))) (q (q (q (w 0x21644098835028a 0x21e40e181c9038e 0x15ac44342918006 0x1b046b7429b889a) (w 0xa1414842ad809a 0x25bc457429184aa 0x23246668d07106a 0x132157c545116e)) (q (w 0x3a5c45742b985d6 0xdbc2bb87331192 0x204c6f988348577 0x20d2166c1c9038e) (w 0x7240e3881313d2 0x120c24882bb0eea 0x27a4157816e8577 0x204c41a85770672))) (q (q (w 0xb3415d81c9038e 0x38f42a184910906 0xa142bd88c70a36 0xabe14888b704aa) (w 0x34215dc5311c79 0x66414081af19d2 0x348445d4199815e 0x230c35c8dd10cce)) (q (w 0x125c24282b3176a 0x27a40d080d1189a 0x5fc3ba8ea3011a 0x97c0578199033e) (w 0x2fc0e188591be6 0xdbc74b88c9055e 0x95423188af118e 0x72440981c7106a)))))) (q (q (q (q (q (w 0x372a0ccc291116e 0x22d41e587f70dd6 0x125c3b684f10d0e 0x185c4f486510cce) (w 0x383c125826f199a 0x3a5c46481991c7e 0x113445e887906de 0x22dc15788af017e)) (q (w 0x70c42c88c70522 0x71c41a825508c6 0x66600181c91026 0xce40b781171999) (w 0x204c12a8199009a 0xaec0e388350392 0x66614281c310b2 0x5d40b78b6f1999))) (q (q (w 0x18320cfc04d0672 0xe0402642558d82 0x7e60fc804c84bf 0x132142c33d0099) (w 0x266c02642918616 0xaee184804c855f 0x132166c3310099 0xc3c02642d7861a)) (q (w 0xbce4cf804c85d7 0x132092c2f50249 0x42c026411d823a 0x41e083804c8217) (w 0x132087c10f0099 0xc1402641238246 0x7ce0f9804c85f3 0x132180c32d0099)))) (q (q (q (w 0xb9c0264305865e 0xba6174804c85cf 0x1320fac1f50099 0x7fc02641fb83f6) (w 0xc264ed804c83ff 0xd0a185c2f50681 0xbd4100430d85ea 0xc3e57d804c8403)) (q (w 0x13218ec3610099 0xdf4026432d95a6 0xcc655a804c865f 0x13219dcb8d0099) (w 0x2e4c026433d86ba 0xd0e5cd804c8683 0x1321a8cb170099 0x2e940264355933a))) (q (q (w 0xd765ec804c86af 0x1321afc83b0099 0x21dc02643619022 0xdfe4ec804c86fb) (w 0x1321c0cc990099 0x2bfc026438788d6 0xe8e68b804c8713 0x1321d5c2f51031)) (q (w 0x2a6402643c198f6 0xf5e493804c87a3 0x13208bc1170099 0x395c02643db944a) (w 0xb96172804c87c7 0x132089c1130099 0x39340264385870a 0xfbe75d804c87cf))))) (q (q (q (q (w 0x27fa1faca2f0099 0x167c02643ff85ea 0x10266e0804c8803 0x132207cdf10099) (w 0xbd43ee44118d1a 0x10b617a8f248843 0x13221fc2f50ea5 0x288c02644499652)) (q (w 0x114e467804c88a3 0x13222bc2f50d5d 0xbd4373445b8b66 0x119617a88e288c7) (w 0x132233c8e70099 0x319c026446b9a96 0x11ee17a859088ef 0x13223ecd410099))) (q (q (w 0x376c026448396de 0x1246465804c890b 0x13217ac2f5112d 0x8a40264027804e) (w 0x13e027804c8453 0x132058c0b10099 0xe74096404d84c6 0x902096c2dd062e)) (q (w 0x3902131c5f5101e 0xe6c096431781fe 0x27140f081dd1576 0x1cfc3a289b11586) (w 0xe7632e8948825b 0x2b9225ccb6d0f1d 0x1b0c11985331986 0x6fc41444bd909e)))) (q (q (q (w 0x20a40df887089a3 0x14dc77f84bc89a7 0x8cc6618064897b 0x12f629984bd0d86) (w 0x351a078c4ad01e1 0x16c1ed845b0caa 0xf6e2248433087a 0x2c60588041065d)) (q (w 0x116e1bb81e70605 0x2f92256c057168d 0x26cc11344e389ba 0x35ac4904227945a) (w 0x1f6c00e44e586b6 0x2332273c5330a56 0x10d627784351822 0x13c41ef8a0506b5))) (q (q (w 0x3c461a855f086a 0x14ac26e805300ca 0x36ba21ac4e70a66 0x10d621a8d6b115a) (w 0x139e33c856b0d61 0xee2274c56119ad 0x13ae0b78173020a 0x74a13bc1dd04ed)) (q (w 0x70c432811514d2 0xe5c1e941d3911e 0x13b61078bb887a7 0x354476681090771) (w 0x5940a181c9103e 0x252445b84ed11da 0x2504001894889df 0x39d421e44ef89de))))))) (q (q (q (q (q (q (w 0xdbc142833a89fb 0xcee1b1853b1296 0x29d414282db0521 0xdbc3f344ff95aa) (w 0x26c427f894d009a 0x90c39187211366 0x252c76888ed041e 0xc4a082bf1b2e)) (q (w 0xee440f88b700d2 0xcc01a80370126 0x32fa282c00f127a 0x14ec4a54507867e) (w 0x3c541b6836f10ca 0xcdc14288ed0b4e 0x84001894102ea 0x1fca288c507116e))) (q (q (w 0xa140ba451385ba 0x253403789468a2f 0xc4a086c30d96 0x83c28987510cba) (w 0x22dc001894111da 0x144449f85170a0e 0x2f02037c1191d9a 0x2532283c06f0066)) (q (w 0x1c844d88cc909fe 0xcc03482bf0486 0x3c1dc881f006a 0x22dc28388ed041e) (w 0xc4a0806f0126 0xcec1b68864801f 0x23b46a285a71562 0x24fc0078337050a)))) (q (q (q (w 0x1bc0498505116e 0x15ec00189410042 0x904014887a801f 0xa60218dc28043) (w 0x19343228d731bed 0x37da037c3970087 0x17d43a8864d0f86 0x1932121c39715aa)) (q (w 0xc7219dc20f072e 0x6961b781a512c6 0xc9419482ef0971 0xcdc0d289c3071e) (w 0x17d419d88ed05ee 0x25344a386690582 0x1b2436186cb1296 0xc4a088b70cba))) (q (q (w 0x25245ad8949001e 0x6962708c48801f 0x1e3a0e7c1cf05a1 0x33b46de81750232) (w 0x24f40e4881f0132 0xb464a4833f001e 0x362a17bc6c70525 0x50c27543b98bea)) (q (w 0x70c0e48865103e 0x252419b800f127a 0x253435d839c8973 0xb413a439d9292) (w 0xb616e8dad10f6 0xe741218c9b128d 0x250425c88ed041e 0xb4445b89490006))))) (q (q (q (q (w 0xa0e141894884eb 0x2aec1cec39100a1 0x177439f89b11472 0x12e61078eab1e2a) (w 0x23844a3828311da 0x25240018941127e 0x13bc4a6836f116e 0x3c49e82751296)) (q (w 0x31744a6428385a2 0x24f413a894b09de 0x13ae4a482d1001e 0x1c8c1468239036d) (w 0xb4445b820f0e9a 0x251c4a480031282 0x27041fb8aea89df 0xb04012820f0472))) (q (q (w 0x1a44e9816c8473 0x8e43a88ac3051a 0x23040ed87e707d2 0x28b44d98d7d1562) (w 0x70c432811509de 0x24144a181d31256 0x252c1b7800f127a 0x2504107828304ea)) (q (w 0x251c16e89490006 0x74e16888b709d6 0x252411cc1151da1 0x74c47681c310ca) (w 0x2524230800f127a 0x74e15c8b42801f 0x1fd213acf4f12b1 0xa0e45887971732)))) (q (q (q (w 0x20a2146c45d0a85 0x32c3f642d18392 0xbec0ee81e10c92 0xad472c43f785fe) (w 0x117c24080c4856b 0x19541ee85990872 0x22c43cb8b9909be 0x70443842838506)) (q (w 0xb444ac41c19052 0x317c5f1806488bf 0x2241ee852b0a66 0xa0c11188b106b6) (w 0x13be2588be289d7 0x19428d8521035d 0xd6c240806300be 0xa0c22e82231162))) (q (q (w 0x22c41ad80890872 0x10f41ee82830446 0xf74458835b0112 0xf1202fc2830446) (w 0x120621e84330112 0xf2421c809f0841 0xd044588797078a 0x1086141822307ba)) (q (w 0x148428d85290455 0x1204257845d0032 0xa0c3cb88b10446 0x17c0448439080e) (w 0xb6202fc42107ba 0x88e2a18ed50bc6 0x132431a865d0381 0x198c7b2884e8383)))))) (q (q (q (q (q (w 0x17c0e08519049a 0x20840dc88428383 0x131402f81c110ce 0x351c01980a10992) (w 0x1324257822309be 0x10e4219845d098a 0x88a0dcc05f07ba 0x7061a6853d0a5e)) (q (w 0x25c019847b1a8d 0x55c47d428387ba 0x21c44c88669031e 0x1974273884f131e) (w 0x29ac2e7862f0c6a 0xfc27e843d0b42 0x35a402f83dd0066 0xfc216850a807f))) (q (q (w 0xfe26e8d6900be 0x63e74381db0de9 0x3a1c0c785750399 0x10d40e0851b0a86) (w 0x18740d98200831f 0x6ce7438c5d0cc6 0x213c4c7818f10e1 0x3a1c21e80350366)) (q (w 0xfc28d8543051a 0xf7421a84050382 0x3d9a01fc1b900be 0x1b1c31c418f80be) (w 0x122c6b58c710bc6 0xc7458419085e 0xf740dc803f031e 0x2ef43ff8542807f)))) (q (q (q (w 0x1cdc17a86550116 0x3423284631a8e 0xfe02f83dd007e 0xeac1e384af086d) (w 0xf743cb84e1018a 0x642578814831f 0x93433289208367 0x166426486350142)) (q (w 0xf2421c84331512 0x63c6a3810d078a 0x14c40d9805f0f2e 0x2861ee803f0a7e) (w 0x14c4050828309f9 0x112a01fc3dd007e 0x195406281b307de 0x2e429f8d470a62))) (q (q (w 0xf7401f84490f2e 0x10cc26282228143 0x1e5c1e284470896 0x2841ee803f0892) (w 0x6cc25d8f44818b 0xfbc32a837e831f 0xf740c780c48367 0x8aa062c03f0366)) (q (w 0x140c2c48521089a 0x11243cb81b3089e 0x137c1ee803f0a36 0x1540d7418f818a) (w 0x146c0c7843900ae 0x6cc062844f0a42 0xf7401f84490f2e 0x213c0de895880ab))))) (q (q (q (q (w 0xbe431a866510e2 0x3d1402a8a890b32 0x14ac26f844f1a8e 0x112405081b3018a) (w 0x17c1ee8797007e 0x1560318192807f 0x256402bc53710e1 0x213c031c1c70376)) (q (w 0x3160868d828143 0xd6a0c7c08509dd 0xfc6b483c1021e 0x84410583748327) (w 0x1efc3fd85ad0e92 0x17d433486e90d0e 0x18845ba41b386f2 0xb5a0dcc68b0d0e))) (q (q (w 0xb5a0e0c25f03f2 0x2a461741f983f6 0x8fc07741fb87ae 0x20d429b851c8417) (w 0x2bb408d819e8447 0xc45e8b4f115e 0x2b5a0cfc223118a 0x67c46186cb16f6)) (q (w 0x6fc409419f918a 0x216456b8583096a 0x67c46486c30a6e 0x67e462831b118a) (w 0x88e0cf81c31171 0x334a115c65d1189 0x67c45c81990446 0x3dcc45c419f918a)))) (q (q (q (w 0x8aa111c8c51b2e 0x88c0cc88b90afe 0x121a0ccc19f118a 0x156440d419f8006) (w 0x7460e88be88447 0x66404780831241 0x8fe16f834e8457 0x7841fb892919b9)) (q (w 0xbfc32482df05c2 0x26fc285424d85f6 0x1b0c6648561063e 0xc7c48b8c8c8507) (w 0xa0e0018cc90506 0x1b1c2cd864f0d29 0x365c060428d8bc6 0x592060c00f1082))) (q (q (w 0x1a6a0b2c93d001e 0x225414c42d9942a 0x3044a442f5870e 0x96612c819885f3) (w 0xaea0fac1f50331 0xae414842ff8cb2 0x2c6403b4107820e 0xc7e62c8bde80ef)) (q (w 0xd3609f81491241 0x5c402d82ff0a19 0x33cc17242ff8292 0xd6a1a7ca6507ae) (w 0xdd66788175006a 0x6621d5c05f129d 0x83c5744087810e 0xc09f885487df)))))))) (q (q (q (q (q (q (w 0xfde7ab88f2827f 0x1016478805f11d5 0x11e02387270331 0x106629e852f0031) (w 0x10862b9856d1b45 0x10b629e852f1869 0x1a42217c5d71989 0x87419744378056)) (q (w 0xc041738bcd0646 0x2a401a8d02843b 0xcc41a887af05ca 0xa6419183e3029a) (w 0xea417382cd070e 0xd861b080d088c7 0x15dc528447b853e 0x392c231884e8903))) (q (q (w 0x70c0e4833d1016 0x114c4274463847a 0x118e19e84631086 0x27e2243c2e71201) (w 0x121e17384870602 0x121c1d4829912b1 0xd82243c463038e 0x344c11883a3017a)) (q (w 0x4740a982e70642 0x2562190ce5b0152 0xb9c1908323059a 0x87417943218752) (w 0x396c1d483210602 0x14dc10ec8671042 0x7140e381bb090e 0x114c43842f388c6)))) (q (q (q (w 0x6ec243821d05e6 0x87623181c5038e 0x213c10e80031dfd 0x14dc179c21d0006) (w 0x3c221b0c1430643 0x213c10e83610006 0xe021d1c21d0006 0xe8c18282370bce)) (q (w 0x38aa10ec21d05ce 0x87419e82379c96 0x92c165421d86c2 0x1f4442181c91016) (w 0x92c29f8da28597 0xb2c0e281c71042 0xbcc19083a90fa2 0x5ba10ec33d043a))) (q (q (w 0xb2e18281430236 0x2082179c4c71d35 0x210a190c80b038e 0x11ea1b0c1c50392) (w 0xc8c1c0885b017a 0xd5c15780a90e26 0x2802229c11d0747 0x2bc3e7830f0cfe)) (q (w 0xe7c08e810b065e 0xc7419383550e26 0xb9c44989590532 0x28041bd830e8217) (w 0xcbc1c480af17e2 0xd54389811d07c6 0x213c14c831d064e 0xb9c08581c7047a))))) (q (q (q (q (w 0xb2c1b08321031a 0xf8c1d187ae8217 0xa660c682e7047a 0x71c44984531cb5) (w 0x42c0a9814d0532 0xb2c17383610642 0x31d425a80588217 0x16605e80a91956)) (q (w 0x1647308b2106b5 0xc8c0a68153053e 0xe0202cc2e7074a 0x2c8445140bd85ce) (w 0x42c02c80bd00a6 0x2dac590884c80b3 0x66419182bf040e 0xd5c1af8713108a))) (q (q (w 0xfd43d783511dbe 0x211c0a9814d07c6 0x213c429880b0006 0xb2c10e82e7047a) (w 0x2f602c810b031a 0x81c5068b21104d 0x3b7c38983630646 0xcb415782471046)) (q (w 0x2094008811d06ae 0x54c0a680030fc6 0x2f40e28829105a 0x42c10e82e700b2) (w 0x16405c831c80b3 0x1643318f6680b3 0xb2c7b340598596 0x213a05ec059059a)))) (q (q (q (w 0x42e02c82cd0596 0xb344ac85370179 0x16608581c700b2 0x1962b5857100c9) (w 0xd6c1e18d6b1145 0x2f61e1823d0192 0x3263c48ed706b5 0x112c1ad8c9b1035)) (q (w 0x1e240648447089e 0x13c42a081248193 0x3c626280f08217 0x2fd20a6c6c30465) (w 0x158c210421d8ae6 0xa661b083208467 0x3712157c00310a9 0x59c24143218006))) (q (q (w 0xcbe0018d5e865b 0x23921aac03f1a15 0x10d41124357866e 0x8660088218844b) (w 0x30921afc5bf0bbd 0xdbc20443618006 0x3861df80e086f7 0xfaa1c4c5bf0f95)) (q (w 0x6c027439f8b82 0x35e2fe80d6809f 0x300a113c36f044d 0x440fd43a38cd2) (w 0x72e0f081ca83f7 0x6621dfc2dd1691 0xf0e332833f867e 0x662167c2cf0331)))))) (q (q (q (w 0xcd40cc41ef83de 0xb5616a8198866b 0x662164c2c90331 0x2740cc40998132) (w 0x27e04f8198813b 0x662049c0930331 0x20c0cc408f811e 0x22e04581988107)) (q (w 0x6620f9c1f30331 0xc040cc43338666 0x7de0fb81988603 0x66204bc0970331) (w 0x7c0cc42218442 0x93e1278198803f 0x8ba0ccc2570331 0x8d4116422f846a))) (q (w 0x8c611a8230845b 0x802101c2350405 0x8d41a24201846a 0x28e11a80a284af) (w 0x185c2350615 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,1491011),(3,38387195238940657974698025),(4,8855405539813737554073),(5,51509329287318229683920247373133037572),(7,14362550358),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,136901613223976),(16,7221270710536817952140875106910213),(17,77682782190751096599945312),(18,34155733401252737667211269),(19,1085494519158644788),(20,38388006967746293205024828),(22,7261984144513478249273217291558953),(24,62871780490838325389918353),(28,936830645841281160),(31,16175112393),(32,1148539962515472529),(33,4685968447310246895654),(35,5050877102110045638707539054338072),(37,10846928735012546469897),(38,1148554809277882420),(39,9408839363030676545588),(40,886396201694690895436865437737),(41,1966243),(42,896320791733747847),(43,16644841500),(44,1499188),(47,15369576601),(49,2031641),(50,1148549861341847756),(51,7305658333200229924999),(53,16711606324),(54,80273342496881),(55,572017632728244262),(56,10920927381589449711621),(57,10330505473188882989061),(59,1080973871396167761),(63,194072191590460),(65,79723788034088),(67,84121834545192),(69,110510113611816),(71,79723788017704),(73,84121834528808),(75,110510113595432),(76,84122371432488),(78,110510650499112),(79,110511187370024),(80,2031768),(81,7379346223155702169641),(82,1144051206831718424),(83,72846082598948770449334408),(88,631416521395984781813470076980),(90,6936754980772325261445),(91,62871669594184056575164548),(92,10537312308),(94,108311694327940),(96,139104932773974),(97,123709420126236),(98,125907571548307),(99,123158724673561),(100,80273342496892),(101,13208377720165357707305),(102,139104327958625),(103,1026907036435193956),(106,100065222246425),(107,314474553079813667132507963450),(112,32040039488516880866050069),(113,15827698258648691277843),(114,1121496366397587480),(115,8892253978219175354504),(116,4612172462716038299684),(117,13577366650333441073193),(118,85771570847760),(119,16980508878),(120,123709689569481),(121,116010960257179),(122,1387177408398270484),(129,5755956176875841577013),(131,828752501658509364),(133,76472306605925352959148085),(135,10000425012),(136,172882219891467661308025218158220500336679),(137,55617007907890002828402740),(139,828746453807570996),(141,10268876852),(142,86321663090740),(144,138555176222745),(145,10000310324),(146,5756068780064155664437),(148,1013428127080710198),(149,37783433354932895636430868),(150,420610109158903482080714641909616730226713),(156,114859316620756203868667949),(158,6789226061979496620145),(159,1121514518138265747),(166,1148554810285105371),(173,136904298168416),(178,15034138710),(180,633898146676437117014570901686),(190,1013423726082072711),(193,136905371770976),(194,72543814246074809807569031),(196,4686036005152478371862),(199,932355636938809479),(200,1441185968840482837),(201,1031442525657808948),(202,109961632350233),(204,828759099600601128),(205,1148554259388358860),(206,229256698241084),(207,1121520016971981000),(209,16107815069),(210,1026930676136566916),(211,4612194981816908152885),(213,115465624213973144219402310),(217,172884213875445638383298377598708943659028),(219,10920981455022487576612),(220,940942633329939500050036604988),(224,6567820099297731452980),(229,51509734987502575441508606129801043986),(230,17047003262),(231,262473513798528459466831339524),(232,38387896287281850947977286),(233,707147614802567220),(234,138555176222816),(235,123709488152729),(236,9298240002969432629444),(242,37783101282035263670394928),(245,10773348923201055662084),(246,8486466154736697524357),(247,95118829854760),(248,138548666663009),(249,90718635196456),(250,125905154768936),(251,125905155432488),(252,8449455560357066211380),(253,77077913263407582151745588),(254,84672462872628),(255,125905155432500),(256,774709854475821097),(257,1026915284114505769),(258,11806479219254102499369),(260,71946615422696261450314445896686911492),(261,9445881522748598706386),(262,1040449725516685447),(265,13208377720165357772847),(267,9408807840581996822660),(268,8892267494514810273925),(269,8412661166796424061076),(270,14430101639),(271,15938558898967048405054),(272,100616522227752),(273,9150598493086072553676),(274,1153058408905818327),(275,1878069771338424340),(276,8855265901834593771572),(277,1116972981668618280),(278,819750800901324841),(279,1035927981531652137),(280,1035923583015108649),(281,122609976574048),(283,15033663640),(284,136901479866521),(286,1335320),(287,130870721258093759498199066),(289,4685981958108659228710),(291,846777896961876020),(292,1148555357826039958),(293,1148531717184864401),(294,3992252637190523769439517654388392242075475988),(295,6789194543930004275240),(296,905309847033135237),(297,118211393167513),(298,1148554810352066750),(299,1116994424628510761),(300,828759099466383400),(302,125908041670854),(303,103915459944500),(304,4686035998007800291353),(305,314470925933361357588751745032),(306,38388006967746293205286953),(307,38388006967746293205008432),(309,115154353777909426801123369),(310,115154243088435036375621705),(311,102266259734690),(313,71946493676245762537683182017566621702),(314,16644833436),(315,10920963413135516311560),(317,38387195256937462955900969),(318,38387564223370526038982704),(319,31133049917338539434254358),(321,77078208559968937301237943),(322,136901614051380),(323,7932946729590055813172),(324,12617996332615961337863),(326,9335174030110768988324),(327,138554573168781),(328,828760198978109492),(329,140754199715892),(331,1612345298024652847),(332,15033630864),(333,1148544363515273416),(334,8486011239493997764656),(336,110513267875975),(337,572025875844210729),(338,4612122919274396909628),(342,1148554810351624244),(343,1121514518138241171),(344,172884213550897369327930348304761845334040),(346,13577312601638340780073),(348,12013690932),(349,846777896961998900),(353,119997989111268247358480454),(356,97318524297256),(357,12282175540),(358,136901614297140),(359,97318390079528),(360,16644178017),(362,132503030603816),(363,846774597487591476),(364,38387896287285699708321854),(370,9408623198495906701364),(371,12282388532),(372,12550823988),(373,846777896022474804),(376,1072088114281993254781722206246),(377,1013429776952729672),(378,9187559517083812266036),(379,1139547611096883252),(380,16980295766),(383,64986699608804486940778548),(384,101717106917416),(385,37783101291044111051563044),(386,101717107744820),(387,64987511328579828742283317),(388,138002199257140),(389,833265996822650921),(390,1116994424628641845),(391,1121499673590530100),(395,11363433067675876794373),(397,16711950460),(398,828762946817654836),(399,11474338738489728098345),(400,1121518367436030152),(406,689133765310586932),(407,77380661420850671200747726),(408,1121496923536261172),(409,101717107744808),(410,136901614297128),(412,101715093651496),(413,4686022494356817502249),(414,140200014716980),(415,136901614051368),(416,115461875507252),(417,118210654576692),(419,15237402456538739040278),(420,10920936384940078211079),(422,1117010915356762244),(423,631422265490750925730531573812),(424,828760199582089268),(425,138551150084251),(426,1135033013870600340),(427,9187302793761097130097),(428,8781690626611434561671),(429,131951194325124),(430,118208037281844),(431,33853944789819433645621292),(432,77078319285472674971369662),(437,1387164214124494893),(442,8855265908431999107218),(445,828760198239723581),(446,125357748543540),(447,115462210887732),(448,6789203555527171481652),(449,4612235516962065334352),(450,9334881253798960111668),(451,1121500773101920308),(452,277331515718263861816842534956),(454,38388006967749042118574128),(462,886396201694713413435002290217),(463,33551454981412405790564396),(464,13577880060690088665136),(465,14094753694022233456687),(469,1008916827718058080),(470,8486484173537817460935),(474,487302628465916385529830490323858858819628),(476,13577375657532225880105),(477,707149264204210309),(478,1612358493171146819),(479,1000287590490664065756553379862),(480,118210989957172),(481,140754199715880),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(488,1121496923536334900),(489,4685981958111746252841),(490,1459221259950268420),(491,77077913128302342915104820),(493,72543998722522746023329844),(499,633902378285772162791220944948),(503,255039829302720546188015509512),(504,13208377720165357969481),(507,569507428882049346893318266934),(510,114860939934234693262360653),(511,9372085527150213128245),(512,1062975421308510260),(514,819739251532431414),(519,1148557009911996468),(520,140754199961652),(521,963883583378350214),(522,1035941177416278150),(523,1035945575462789254),(524,16980230279),(527,1085469776657268881),(529,1878069771674361916),(532,14499438108649850052614),(533,26296424243129542303227924),(534,1139528916715233442),(535,4686036006804967260237),(536,140204443664480),(538,15101255881),(539,1365185175439756402694),(543,74960817226963894960029749),(544,14899929286),(545,15053020595190753755202),(547,923326993851793540),(548,13154541620),(549,932334193106534532),(551,986377388634980484),(552,103366442246196),(555,923336340103290933),(556,923348435066822791),(557,4612194981816908029997),(559,16644833424),(560,16711360564),(562,702645114753835061),(563,828762947891413044),(565,138548733771828),(569,1657386792527716400),(570,633901471333108000992504938695),(571,1130504672546816052),(572,4685981958111276752969),(574,950360687451996212),(575,13134644792563942072388),(576,140202699104389),(577,828746453270700084),(578,100616321048628),(580,77078245336349749439611014),(583,131951932645510),(584,138546787024920),(585,15975159623998408925225),(589,532374972757682964120619630737),(591,118210654445701),(594,13577366650332836864017),(595,13577366650331427348521),(597,2271892347914856037619194541916176),(598,118210788663431),(604,37782732347132897281876009),(606,1148549861475950744),(616,16644177949),(617,16644276368),(620,12618036865012607426579),(621,968375087236694163),(625,140202162643145),(626,123704857116804),(628,1153061707440644303),(629,1080989819751440537),(630,4686036001304187674665),(634,84122706026505),(635,684627416702812257),(637,123154966773789),(641,122060220809351),(650,115458989695109),(657,34155954870293305093668937),(658,8523427206779433664659),(659,68914527665196939723743260),(676,314468810091802611547632033836),(679,14093884496543895789647),(714,13134536697924534214661),(723,93393320049403090404974596),(724,2535581007851886648684505389809719),(725,139648446742553),(727,69521425950599287018160262),(728,123155772080153),(737,34156139364759487774007332),(738,208915598762037),(739,38388006954235494054682697),(741,12987079847173117632585),(742,1080965075907248157),(752,421967749342211455522458759613479662010372),(754,1080987617976328304),(757,15385147562956551528489),(758,1148544912465666193),(769,33854018585804027250196524),(775,9445881516150320775343),(779,140204511453359),(780,1878069768117198884),(782,76775681912113108325081253),(786,208915598696508),(803,14429757573),(813,131951596797981),(823,14093884491596093415511),(824,1657456611449118793),(825,100616186830900),(830,131956428636185),(833,100062001020953),(844,12618144960200965808201),(846,7181353014),(848,563008784071827497),(874,6652877960071084024494451570294788),(875,139653077254169),(876,1769950938648330244),(878,13208364209366677250121),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(884,1878069768117198868),(885,3449161),(887,4169450593402741030960),(891,31133049917346786107006998),(892,628943060570866151695617171481),(893,1769972931565568044),(894,1033125766064871882756),(895,14899929235),(896,1992356458997280194564),(897,905309847033135249),(900,1121500773102067859),(901,3547417),(902,3219739),(903,3318043),(905,105015642783906),(906,3219749),(907,3252517),(910,89162190343223924555874370),(911,2150170653798176453410861072367660),(914,14430011540),(917,3547433),(919,126035017979635242799349786),(920,4685981958111276490793),(921,12282208403),(922,136897654390896),(924,311992929976338370547801489474),(925,126457260597391),(932,3547445),(933,10920801280799883444249),(938,3547447),(939,14942340130748496445506),(941,1896082519909613618),(943,11437445226701668032534),(948,3547457),(949,3252549),(958,3481929),(959,38388006967746293205024816),(961,1026900988382969956),(962,900800198816596040),(963,14610298737421724516418),(970,819735405523927094),(973,3449175),(975,1544804499565822014),(978,1035908187637710950),(980,1153061708514468047),(982,3514721),(983,684627416702812184),(986,3416421),(987,3449189),(990,255046176679795866753950859272),(992,3449191),(993,3481959),(996,1148539963320803478),(999,1008886589873487968),(1004,3481969),(1013,138548934582325),(1014,51177427936563469212387987540404125700),(1015,51177427936563469212387987541813526534),(1026,38388006895679900456771609),(1037,136354073264332),(1048,548888),(1061,13245334270803194994789),(1067,255046176679795871702692831273),(1086,999917325649092740),(1090,38388006882169101574660118),(1092,1080982120351064196),(1094,131951865233433),(1101,465523892125557326400555437718122614956036),(1102,1540282755445891091),(1106,12618036865013211799574),(1107,932341889620869256),(1108,1396163716931960851),(1113,855785096552194183),(1120,11363757328498919055401),(1132,1121506820416020625),(1135,1148557009911390269),(1140,140204377366732),(1147,76170591758966841065111705),(1158,887310291930628229),(1160,7932928714642126086279),(1163,131406069620886),(1166,14698602646),(1168,136349240836228),(1169,936859236700397701),(1172,2150190453584585897409895756611588),(1194,101165607100566),(1201,86321931657268),(1206,9150274191577006022788),(1207,4686035996358532849689),(1213,15385147569556372815908),(1215,15237582624166085443646),(1217,11363649245956354228265),(1219,38388006967745190941876272),(1226,12618036868861838114889),(1227,16980574305),(1228,122055791108238),(1232,1720444885033271358),(1233,1720444882952806462),(1236,1148536116574019782),(1237,3383639),(1239,31133308234815862963617800),(1240,3383607),(1241,3416445),(1242,999917328870719671),(1244,463918594066161671),(1246,68625127698899583332016240310006505542),(1248,421967749342159458715783104809592705564676),(1249,38388006967746290587762736),(1251,1540282755446104086),(1252,1396149973036736534),(1253,140202162667673),(1254,3383679),(1258,123154966773785),(1262,3121521),(1264,11363757328498918924313),(1266,1612349146651205702),(1267,176480140107836),(1268,7674552683927042113669),(1269,140203706269883),(1271,17114833145),(1272,17114521750),(1275,1148519072331514006),(1276,1148519072331612310),(1277,6247616059698610531864942471454761),(1283,1720444884831944759),(1286,38388006967746293205008422),(1292,819739254820618292),(1293,136349710721076),(1296,262470492037476332793191841836),(1299,9371959368633400107029),(1302,3416373),(1305,140204713124024),(1306,4612194980714175078429),(1308,3383655),(1309,1387177408666705956),(1311,945851176566060885467527635054),(1312,255046176163273525740431646761),(1313,140754602959056),(1314,15237506057473788264470),(1315,38388006967750141026107440),(1317,1157563659545469103),(1318,4685909891718528278550),(1319,1121498015665127448),(1320,13825712261),(1321,1715904446934171668),(1322,1004420927826411592),(1323,4612194980717195198517),(1324,169882936098876),(1325,4612235490570833002516),(1328,905307647808536721),(1329,101165338624009),(1330,1085481871150817416),(1331,138548935098465),(1333,14899929238),(1335,4686035977664687652902),(1338,1396185707164614694),(1340,138003609215111),(1341,85772108308504),(1343,34155880916661281571020838),(1344,905324690708570245),(1345,123615100264526885496700934),(1350,38387896201690914952200230),(1351,4612235490570833117220),(1354,1333121018059104264),(1355,1148555359436914863),(1357,15101255863),(1358,188574633771068),(1359,38388006895679901799071804),(1365,3449129),(1366,229256563998780),(1368,1387141674270367780),(1371,12618144956902162448454),(1375,9371945888628964769934),(1376,828746454008995975),(1377,3481897),(1379,3121495),(1380,3514711),(1383,10920927384338698674214),(1386,1396185707164639270),(1388,860288146155643045),(1389,208915733127228),(1390,8855464076159572877366),(1392,1148555905367113890),(1394,981897982155882520),(1395,84122774044726),(1397,34155733401264832295256072),(1398,4686036006804967055413),(1399,9150670551779823460556),(1403,1711436586065436741),(1409,12101573072442572193860),(1413,9482747975546707083364),(1415,2150098843603716459575852614696964),(1416,10920981453922841731110),(1420,900799097895395409),(1424,136905372737720),(1425,140203706245310),(1430,1607853794636169276),(1431,125909249327237),(1432,1144052860529279200),(1434,99143871148959455724503044),(1435,2576175536713622981926657091674158),(1436,123709756727446),(1438,89464237222577360865640473),(1440,137454121574547),(1442,1441214007326769193),(1443,14430027926),(1445,7674534665130284777605),(1446,1544791303614152742),(1447,16711606425),(1448,60150848751903525773131908),(1450,14020088513050473963580),(1452,314470321470415540720478142508),(1454,886468435086330460110831534102),(1455,34156213174254881468891184),(1456,8892344050210917433480),(1457,34156213174254881468710950),(1459,968384431072116881),(1460,123705259704344),(1465,34156213174254881670037540),(1468,140752589553759),(1470,140752589611216),(1471,1031446924644434117),(1472,1153054010859249871),(1473,101165338640517),(1475,1076487318427582614),(1477,487341180580489076776048147448436835418128),(1482,38388006967746292735410224),(1486,122060489285767),(1488,13208364209365737611302),(1489,138551150108828),(1491,1612349146651205670),(1493,7748766889280406320438368174661726),(1494,13577375657532561612848),(1496,828762948696850495),(1497,13208332683068834390054),(1499,8781650092566125265041),(1500,572025875844210726),(1501,139646432944181),(1504,101167351931028),(1505,1720444885033402430),(1506,1135007172124975158),(1507,1135033560404377661),(1508,139104932864184),(1512,77077913371533560258347208),(1514,828746454008397840),(1517,1396163717401862163),(1519,13208332681418425950249),(1523,67103426629301357362954382),(1525,936832844864520327),(1526,11437373169107428777991),(1529,1148550411634647175),(1531,13758783636),(1532,14020097521898996146236),(1534,208915598377019),(1535,14093426709),(1536,136354073264285),(1538,4685743240939995267094),(1539,1153061709319962807),(1542,12654930343813439741990),(1545,1135029716073300092),(1546,1396220891536703526),(1548,136354543165644),(1549,12101424440460527869977),(1552,1333088032240345093),(1553,122060220711091),(1556,118207567093831),(1558,9298167939327006572692),(1559,1085481321462112396),(1564,1445725307562344510),(1565,968389382095954055),(1566,108207052178234428816678950),(1567,118210788794515),(1568,4612235513113841639501),(1569,1711436585125765173),(1571,1117025213370474697),(1572,1026936177184374916),(1573,3456759802610970293228846808983953707041439748),(1574,1085481319381696648),(1576,139104327958556),(1578,8412697197792869286036),(1582,17114800369),(1584,13577366650332836921392),(1586,8855446076609772716231),(1589,1153061708312854651),(1592,138553499181212),(1596,1116979029519540358),(1598,208915598770267),(1599,118211594543305),(1602,1085478024403624071),(1603,15436906723),(1604,114362699792517),(1609,14093884498193834369118),(1611,1720444885033402462),(1613,16980582641),(1615,13134644785966536564809),(1616,1396185707164639254),(1617,1396172513025081391),(1618,37783101291044111924101137),(1621,936845489248256133),(1626,1711436586065690677),(1627,1076486768202145926),(1629,1157563659545428159),(1632,110513267875973),(1634,4686036006805302992976),(1635,999917328065290393),(1636,140204444491960),(1637,101165338640531),(1639,9298280511169976664088),(1642,999917328870596761),(1644,4686035996356855111709),(1650,8486470663288422318214),(1654,101165338599559),(1655,14093884491596093440062),(1656,101165338624135),(1658,279807698139001512914401493030),(1659,14698602649),(1663,6789108968389319204997),(1676,118210789040263),(1677,828762948696596519),(1678,1603340847884836900),(1679,309519165997544756919495245870),(1681,1126026915805282482),(1682,563012082606710825),(1684,139653010145305),(1685,1878069767647412269),(1686,1153061707238989974),(1687,77078245453459833969164438),(1689,1148544913740783817),(1690,17114521753),(1693,140203907621072),(1694,1153045213558063254),(1695,1603336997177827369),(1697,936862535436533895),(1699,125908175888532),(1700,14899929223),(1704,1121496922798080148),(1706,108208269694890482143649862),(1707,118211594543254),(1708,14094540948),(1709,1720444885033271351),(1710,15101255833),(1712,17114800353),(1717,16712081633),(1718,1720444884832075831),(1723,38387564200851427920691238),(1724,14093884498192760496183),(1726,1387141674270367764),(1731,1153061706366836799),(1733,1657386792661942313),(1734,11437553330685045284889),(1735,1085480223628624008),(1737,4686036006804967432262),(1739,16980582625),(1743,169883070341180),(1745,1008926177124515936),(1746,132504910110856),(1748,4686022490505305563183),(1749,122060220588179),(1751,16644841678),(1752,119687567288493311217205314),(1754,12618036865012607639574),(1758,101165338615944),(1759,11437445230550093045801),(1761,14093884498193834369086),(1764,828748653367836808),(1768,8449347462419258081413),(1769,1540282755446136851),(1774,1819524075560099884),(1775,124826276812127629019258942),(1777,572025875844169757),(1778,936859236700463249),(1780,15237474527328594370598),(1781,31133049903827740552118294),(1782,140754199961753),(1783,33249260523574189116170278),(1785,84122572824711),(1789,124825391327875845084078121),(1790,14647106643980540108804),(1795,1657386791655301168),(1797,37783470270965980770877486),(1798,38388006967746290587762729),(1799,999903583431532686),(1800,6247296626734953736528353812447238),(1801,208915598770235),(1802,1333091880732368901),(1804,1387137825308483604),(1805,1148550411634647238),(1806,208915598770227),(1808,15089733919008555704326),(1810,1148550411634647206),(1812,13208364209364596613161),(1816,1657386792527724585),(1817,1819512527802261548),(1821,101165338624023),(1823,140200551743650),(1825,208915598770229),(1827,1819512527668027438),(1829,10470228065),(1831,792729751416569992),(1834,72846562295392469364818062),(1837,1008906931979452512),(1842,623994323798500117755466940549),(1843,208915598630972),(1844,136349710737540),(1846,1117016417277452433),(1855,309519165702432890982991708228),(1856,1873531533537984534),(1857,1711437685778686053),(1859,1085493418036633764),(1861,8486466154740724072582),(1863,108203546837467422882717769),(1864,9335061360393679216661),(1867,4686035998007800332343),(1870,1121506268646277172),(1872,932355635596632200),(1873,689133216293068933),(1874,1148541614467727495),(1876,140752589611213),(1877,3984960646211910934569),(1878,628949710696143916159818317878),(1879,932355633516216456),(1883,837764099563708551),(1884,1117003218775326857),(1887,981897982156275784),(1893,101167351931016),(1894,136901479833736),(1896,136901479833748),(1897,140752589668557),(1902,16980574304),(1903,138555177050236),(1904,139098421690392),(1905,139098422255640),(1906,2072728),(1910,16980574360),(1914,999912929481638033),(1915,1013423728363749521),(1918,9298127371192272715900),(1919,16644276249),(1924,16644833305),(1925,125908712800453),(1929,936828446482432135),(1930,11363649245956488470569),(1931,1022569606016082725675769102377),(1933,93997782959210404992327709),(1934,140203907621065),(1935,108202661339699891323461673),(1936,3800421130838347161625),(1937,3800421132487614603289),(1939,8892267504412428304529),(1940,1035913686403563617),(1942,1387190602873348132),(1945,99136086627477144262221829),(1947,5152328794134201801638031211503752),(1949,1365185175439622160390),(1950,99143871148963304418385990),(1951,446468079699696563647250176208109058965570),(1953,99135717629532080812924953),(1954,114362699776135),(1958,628943061603883831368224251945),(1959,16644276321),(1960,16980574432),(1962,100066027905078),(1963,4685981958111478079561),(1966,4685909891718528278553),(1967,16979787873),(1968,109961364119624),(1969,123155772538904),(1971,16644276376),(1972,109961632555080),(1974,10470162529),(1975,4686036000204541804585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739529 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80211ac2350619 0xa2e2cc859d0516 0x23da186c33f0cc5 0xa9c11643459642) (w 0x23dc19f8b2087c7 0x32434080bd06b6 0x8f42278447078e 0x1e0a1f5c15d1242)) (q (w 0x1e54145836f0972 0x2f40648337050a 0x248400187a50792 0xdcc74b428b87d6) (w 0xd6c14583448793 0xf1c0648681017a 0x248411e844f088e 0x1f3c27b80bd82ba))) (q (q (w 0x7c33140c989ca 0xb3c04780da847b 0x884064428b8156 0x194c08e81c0868b) (w 0x68412f80b48383 0x3a2a05ac11d1c7e 0x340f6411d9a66 0x7b62af82228343)) (q (w 0x7400c80130191 0x84401786d48027 0x2aac26c874b048a 0x3d0c03d83f30f36) (w 0x51c064401d8dd6 0x3220a3cdbd02e6 0x7aa0a3c1471166 0x28ec17d802b8056)))) (q (q (q (w 0x1c5437d836905be 0x88e08280c883d7 0xb7e08f810d0191 0xf1e295853315c9) (w 0xfae2a283ed0355 0x5cc0b789110445 0xbf2111cb830296 0x368a1fac0f905c2)) (q (w 0x322204c53f0a62 0x1ac20a0c1410276 0x15d40a2832f122e 0x111e08f887c8843) (w 0x295c227cc5d12ad 0x85c1f4894f0b0e 0x111c39283cb029e 0x254444985750a06))) (q (q (w 0x85e4f884dd0006 0xb941a980411041 0x194c0e08ca505ae 0x191c12a86b912ae) (w 0x224c2c68c49016a 0x1a044f8892d12a2 0x15c405c87250796 0x14fc6d189a90916)) (q (w 0xc14d84dd042e 0xfa40a780c88383 0x1c944f881c1129e 0x368c4d4840d0172) (w 0xc14d82170a7e 0x38a0a7c4dd12b2 0x7a4625870f02f6 0x19ac1ca8e330e8e))))) (q (q (q (q (w 0x3d4181874d0696 0x89c16e812b0856 0xcd4477845b06de 0x24242e88d250cc6) (w 0x255c001895112a6 0x63c4ea40e398ba 0x38c4a783dd0346 0x2e408f810d0192)) (q (w 0x256462e818d01ee 0x4360c7829881c7 0x32408e80910531 0x47627884e1021a) (w 0x1e1c3ab8dfd077d 0x1a1c345866b0bae 0xe440e5412b86de 0x5d424180a282f7))) (q (q (w 0x63e08a822919e2 0x27bc32e80230cc5 0x328c0bd81b68383 0x26c456183131152) (w 0x83c16e873f0e8a 0x72e26e820a82f7 0xab408d822909f5 0x2f7a105c867050a)) (q (w 0x28e410bc7fb0c4a 0x1ae212ac73f0e92 0x2f7c2f98649182a 0x83c4d88a391c52) (w 0xb9620384ac8537 0x11146ac84650829 0xd4e1f487248697 0x2784433853f0465)))) (q (q (q (w 0x81c61e440d85ba 0x27345d58a3f0a8a 0x28a20ac5f51472 0x36fa051c5151dea) (w 0x18741004453863e 0xf661ec8d8e8403 0x27346778c2912fd 0x11961f4834288c7)) (q (w 0x11ee5a88d190191 0xcc609186470661 0x118a241c3350cc5 0x1c8c3908a2d1c22) (w 0x37bc0f18211048a 0x3392122c2c10bea 0x16c5a3446389ba 0x121e00184dd19ca))) (q (q (w 0xa4201bc037093d 0xce41be82b903ea 0xc9415382308917 0xa9e177815109b6) (w 0xca41938ad90331 0x27dc17783448333 0x3adc064432793f2 0x6c40da817f0302)) (q (w 0x1f0c01683aa8653 0x1d4451687b51586 0xa1416e8a750e9a 0x198c19b88ef041e) (w 0xeae0018951061a 0x255a24fcd25089d 0x1aec62e89fb02f6 0x253c24f895b0cea)))))) (q (q (q (q (q (w 0x23bc1d5895d00be 0x254c3318337050a 0xeae186800312a2 0xebc3e3872b159d) (w 0x83c42b8f1f1482 0x2d3c47743af87e6 0xa140c7820a893f 0x63e62e830d0756)) (q (w 0x2ac40e0818d086d 0x4d4218836f01ea 0x63c16e817b04fe 0x5744a98c5d12ae) (w 0xc4a883ab125a 0x3554343418f861a 0x63e0c7849e8383 0x9fa105c8930ce5))) (q (q (w 0x46c0b781271b6a 0x23bc1078397181a 0xfcc18682850416 0xc4a883ab125a) (w 0xa32105c18f12ba 0xbf44ad836303b6 0xa3616e80f505f6 0x644558823b1669)) (q (w 0x1b9437e8e470ee6 0x18041468c210dc2 0x1df43e187611c52 0x4d40998a2d1586) (w 0x9fc3a687511362 0xb7456a894f12ae 0x83c1d783970486 0x25441f989531212)))) (q (q (q (w 0x115425541918006 0x82c0c8849e8477 0xeac496818f12ba 0x5a20c8c15d061a) (w 0x25620b4c589096e 0x2a0c22141918322 0x82e68f85d71476 0x90a146ca510191)) (q (w 0xa5c38f4243841e 0x2d6434d89e5192e 0x164a14bc6690b0e 0x177459685dd03ce) (w 0x3a942d742fd86ee 0x12cc00943778ac2 0xbbc0928bf68757 0x14ac5c0801285df))) (q (q (w 0xc5c44d43af9d52 0xc5e4ca864b09aa 0x10c629585670025 0x160c221c52b01e1) (w 0x15942ad801288ab 0x32222ac53308aa 0xd12049c0870126 0x93a0ccc19903de)) (q (w 0x24ca1a2c2210106 0x56423344ab8ce2 0x24f20acc3010442 0x32dc28442218322) (w 0x1ad435b865114f2 0x12b6073801288cf 0x12be0e380591071 0x4a25cc2071741))))) (q (q (q (q (w 0xb8c39744bb817e 0x1c3437d81790cda 0x3220bcc2c70e7a 0x4600d8011002e) (w 0x5e0e785d11c85 0x6e4d98a390381 0x24a0e0c2211085 0x36a0e7c1750276)) (q (w 0xa6a163c0af059e 0x142c287865107da 0xcac15582308537 0x8c2155c0550d72) (w 0x196415542a98552 0x2d141c78d2e8557 0x7e612f81f885c7 0x52c66a82ab0a1d))) (q (q (w 0x1ac432981f884bf 0x51e5c1814683f3 0x1fba02ec05d0551 0x162000c0011c2a) (w 0x2fcc1f142a9840a 0xb7446042ab9c4a 0xda61b48bfc87c7 0x2a3a262ce1d0625)) (q (w 0x23425644c786de 0xdbc24941fb83f6 0x1a4c17f82868927 0x10b422042878236) (w 0x14e029853d00ca 0xe3c1d983a10d6d 0x20c047835a85ff 0xe8672387ec86b7)))) (q (q (q (w 0x310a216c52f0025 0x2f212dc25b0712 0x46c6ac40bd8232 0x27c6d2438989ba) (w 0x39c25d80d8895b 0x136625b80128977 0x12ee16a80e70976 0xd7a1dcc4a10771)) (q (w 0xca226dc8c11306 0x4405480af1c7e 0x9bc17683248653 0x198a176c0110e26) (w 0x8441054325999e 0x21ac08a88468417 0x211408a886889bf 0xb042508b9489c3))) (q (q (w 0x2dfa272c84d107e 0xcdc11144e78ae6 0x13be0e1886a8447 0x88a27bcb4f11e1) (w 0xa7c11744fb8296 0x13f630f8734853f 0x139e36484e7129d 0x25721d7c6cb075d)) (q (w 0x13ec47744ff829e 0x5415344fb8486 0x130400940158006 0x90c42e42a7896a) (w 0x20c06444b590de 0x4b6107812c8107 0xb62164c2c91c9d 0x16145af42d98bea))))))) (q (q (q (q (q (q (w 0xd42d0859d0b9e 0xf84644843d07da 0x140e1a68d568983 0x35f2109c2130769) (w 0x14c400943b594b2 0x31fc14645058a7e 0xa3626e87331876 0xcaa283c91d0025)) (q (w 0x1cec4da865900ba 0x9be008826e80bb 0xf12286c01115c1 0x4422543c58022) (w 0xe0600883808897 0x1c4a1ebc01107ad 0x4408945118022 0x29e00880a68227))) (q (q (w 0x38fa289c0110a49 0x4420f45158022 0x126e008849a883f 0xf6a058c0110161) (w 0x441a743db8022 0x111e0088446869f 0x2d223dc01108f5 0xf2c0d340118022)) (q (w 0x13746ab80ee816b 0x17602e81b48a2f 0x62a28cc1090125 0x10543e9418b9646) (w 0x272c328825e8a3b 0x18a212fc5750752 0x28228ec5f50a3a 0x17228fc2751aba)))) (q (q (q (w 0x36ac0a58b3917ce 0x2a02eccc70e76 0x3d416e80fb0202 0x1fec10a87550e92) (w 0xdb41cb8adb14de 0x254100400b85ba 0x24a04ac3d91d0e 0x4160b9816f020a)) (q (w 0x8065608cff1241 0xb1c453845d0999 0x3002163c2cf0652 0x147c48e84dd1aae) (w 0x117605083d9828a 0x2cc228fc15708c5 0x14962bd845d1ebe 0x14a629289ef08b9))) (q (q (w 0x352422383530f5d 0x111e11b85750dfe 0x71c292852d8af6 0xcd41a2851e8a4b) (w 0x76c159880b1072 0x347463084a501ea 0x1d243db87d901ee 0x1fec3fb87f909e2)) (q (w 0x13740d38e430796 0x214429288450ba2 0x211c42684a10a52 0xd1622e8003038e) (w 0x72a10ec21d0895 0x49c28b41cb8d76 0x20e40ab85168797 0x213400188470486))))) (q (q (q (q (w 0x12940e58852894b 0x15244e144a5838e 0x1764160836f09ca 0x20c4429842f198a) (w 0x128400188471092 0x71c2528851109a 0x4c29f834a885f 0x71c296842e8697)) (q (w 0x10bc6928844885f 0x71c42684a510a2 0x382a1a2c45d068a 0xd147b0442f88da) (w 0x1d541e58ca0868b 0x17d418383ed043e 0x23bc4a8895d072e 0xc33183351b2e))) (q (q (w 0x72c6cb895709ba 0x3a020e5c34508ba 0xe5c1da8aad02be 0x87e1b782dd0cd2) (w 0x328c1f88e0b1c85 0x19043a687bf0ff6 0x3d41da86e90e92 0x289c183c36f05ba)) (q (w 0xed6001821f12ee 0x1cec01b803906a5 0x352403680d50b02 0xed42b186ff0882) (w 0x197419a86d1000a 0x331201cc0030cc6 0x17d42e88e8304da 0xc1c5ff81a680db)))) (q (q (q (w 0x1410f897712d6 0x35626e80030622 0x69e4a88a9b11e5 0x23bc136c3350cc1) (w 0x2a6c75643cb8da2 0x324c2a2844107da 0xfc656d87f1139a 0xf2c1f88a9b11fd)) (q (w 0xe406a836f034e 0x20e201cc1d50006 0x210c4298aed1536 0x7540018039108e) (w 0x87c54d88f88073 0xe44268957131a 0x1b0c274403983aa 0x15d419040d586ee))) (q (q (w 0x11740ea814f18e2 0x137400180d50643 0x11741a281cb0072 0x2bb424188ea8073) (w 0xc4988d971272 0x89206ac93b126a 0x24b406a85610d86 0xe61a2845d0072)) (q (w 0x3432e84e70215 0x55c53582af08c6 0x255c4ae824311de 0x163426e800312a2) (w 0x123c1a940d58a6a 0x352443386ff0f9e 0xb74096840d13c2 0xc4a889531212)))))) (q (q (q (q (q (w 0x15422b82328217 0xe3c5a38a6b08c6 0xb041b789c302ae 0x255c4ae810b11de) (w 0x3540ea800312a2 0x157c299801280ab 0xed410f898c8217 0x4b622e8311000a)) (q (w 0x217447980fd0365 0x3f600288f911fe 0x7741de87490499 0x1a1c52d87bf0ff6) (w 0x3f20e5c6690dd2 0xfb4096869d1536 0x67c08584410a6e 0x13cc06a81d500aa))) (q (q (w 0xe422e8003068a 0x23bc0ab824480ab 0x98c4ad820f1d22 0x253c0f1858700da) (w 0x254c4a8895712ba 0x35603d80031212 0x35407eca9b0615 0xe41a280550cc6)) (q (w 0x1d7c41c405588ba 0xd4c3fd88890eaa 0x6cc33480f70d0e 0xfb441781d506f2) (w 0x110429b8535024e 0x2124418810b14d6 0xc4238843109a 0x14d403681d481ab)))) (q (q (q (w 0x214c0cf80d5108a 0x154423884d1086 0x11740018039068a 0x24b4121812880ab) (w 0xc49889351276 0x117401c834500aa 0x1544f7832080ab 0xc2a036c45d068a)) (q (w 0x1b0c23386610506 0x15403680030ac2 0x5ca01cc45d0072 0xcfc09f8093028a) (w 0x355a02ac45d0072 0x13ba036c44b0292 0x35600180938a82 0x25d4102836f13cd))) (q (q (w 0xc4bb839701aa 0x3dc12a8d7c8253 0x641f68c131ab2 0x2d1c53585171aae) (w 0x2eec0a28cf719ca 0x137400181290486 0x2d1c1f58a6a8253 0x1f4c0a28a39139a)) (q (w 0xc47f88f30772 0x51a094c129169e 0x10543b08b45071e 0x23bc1b6814b066e) (w 0x257427d824310ce 0xc09f812912a2 0x2df475483ac8253 0x88c02e412d83ae))))) (q (q (q (q (w 0x1760a580030ac6 0xe402a8d5d0251 0x3344c5412988ba 0x336001897109da) (w 0x255c0668b4f11f1 0xa8c76f40cd931a 0x11744c680550a6a 0x52402e88f88293)) (q (w 0x117401c8129019a 0x17601c8d3500aa 0x2c646768b830f09 0x3346ae892c819b) (w 0x23ac0a583370a3a 0x24c409f893b0486 0x33649a82c10006 0xb8c35d836f1271))) (q (q (w 0xa6c32887610842 0x24c452a81451396 0x23ac34b89350006 0x15402e80cd169e) (w 0x3ba01cc45d0072 0x2cc401c84dd18fe 0x15601c843508ba 0x358411b84e30345)) (q (w 0x33637f87ae80bb 0x117401c805d00a9 0x3be241883880bb 0x198a094c43512b9) (w 0x10d442141498616 0xe402f805c8297 0x1c841b28f168367 0x17545888a7f03af)))) (q (q (q (w 0x90c7a6820f12d6 0xcdc00441dd85ba 0x88e21a88ee8013 0x257c692805312e9) (w 0x2c2a112c00312e2 0x1c841718b1106de 0x1944197829b0ec2 0x51412989cb0aea)) (q (w 0x89410786970006 0x349402988fc8487 0xc34004824311e2 0x1efc33680508013) (w 0x17ac26385dd00a3 0x3aac029898b06de 0x14e18681e305ba 0xc029825f11f1))) (q (q (w 0x8940048965061a 0x17418681b300aa 0x23ba004c45d0072 0x71c4ae81d5043e) (w 0x35ac3318c9b066a 0x328406f80f48073 0x1fec3a6874904e6 0xe5c56d8215155a)) (q (w 0xdbc5dc866905ba 0x326c19a8ccf1072 0x211c418858d0cc6 0x14e01c88530006) (w 0x2d1c48e8d570695 0x1374331830b02ae 0x382029c0530006 0x268c3f6854f193e)))))))) (q (q (q (q (q (q (q (w 0x20043a487b703d2 0x1fdc263875b042a 0x2ee46d48aad0ff6 0x2b6c17e82dd072e) (w 0x333c41c836f0cd2 0x13cc3318c9b066a 0x211c2c388491062 0x210a02ac83f0006)) (q (w 0x214c42280551ad6 0x2202ac0530072 0x23ba02ec45d1936 0x253a06fc30b1642) (w 0x34fc49440e19536 0x2a5451d83f50b2a 0x3840f18587167a 0x1d243db81a701be))) (q (q (w 0x1fec3fb869d0e56 0x7541b78adb0546 0xc279807b00ba 0x2c8206fc00908ba) (w 0x14c06f892d01fa 0x71c22e800900aa 0x37c1d7895c81bf 0x37e0e3845d0012)) (q (w 0x3dc48e8d5718a9 0x19a441c8a5b02ae 0x174428836f09da 0x78c4298003108e) (w 0x14c06f884500aa 0x317422e84dd0012 0xcaa029c45d0012 0x2d0465d8a4b0462)))) (q (q (q (w 0x3694019812505de 0x29ac48e8013185a 0x326c0ab8c7f051a 0xc01f8c870cba) (w 0x1374331830b1876 0x14c01c843500ab 0x10da01cc45d0012 0x29bc6508ab1042a)) (q (w 0x20e416e800b01ea 0x20c427980550906 0x1d243aa8003108e 0x19a41b786870ff6) (w 0x214c64d88510af6 0x2402980390296 0x2422e8c5d08ba 0x3d412a89768017))) (q (q (w 0x1fac5338f550206 0x3dc08a84191d9a 0x15141f680191ab2 0x2d1c23184871aae) (w 0xc3400184dd14d6 0x2a3200cccf7028a 0x25d201cc4530c82 0x15647980538546)) (q (w 0x33dc00186cb0259 0x754081849e80bb 0x8cc6ac8419022a 0x29ac2318d570a8a) (w 0x25740a2800309ba 0x6669a801900ba 0x10f424d83e11df9 0x21cc04d84c91bca))))) (q (q (q (q (w 0x7240e189691056 0x1ed456187c3005a 0x2b543a68751145a 0xb64ba8993041e) (w 0x78c2f58051098d 0x2547a6896b0bba 0x25dc1298cf70026 0xb74016836f0546)) (q (w 0xc3400c8c9b0006 0x2d9c0f18f2c805b 0x72404a881711e2 0x94c67b87490026) (w 0x19a41b786870ff6 0x2d3c01688ff11fa 0x6464d8003061a 0x7541518128805b))) (q (q (w 0xc3400c802d1936 0x640168b4f0446 0x1174004800b18ba 0x28e425c89bc8013) (w 0x742005c3f30bea 0x6633483f90aa6 0xb046c5801d0fad 0x14629b8958805b)) (q (w 0x229202ec1bb00ad 0x25626a8e67158e 0x155c3d18429060d 0x26e41b78131012a) (w 0x37e51d8928812b 0x5e2070c6bd180d 0x28b44d980f90272 0x6243a6842b052a)))) (q (q (q (w 0x4c46c68397180a 0x3de334836f05ba 0xdbc0b186e90e0d 0x2de05f80b681fb) (w 0x4a616e820f1bd5 0x136a096c1431b91 0x1cfc3d3868507fa 0x1fc29141398fe2)) (q (w 0xe203fc4a10afa 0xe616e83f3041e 0xe46d4839b0271 0x19a42a682dd1bf6) (w 0x90421b8d7c8073 0x109c3c0872b0e92 0x52e09a83f3041e 0x3cf40f086190ef1))) (q (q (w 0x13e46d8876b1bfa 0x12c44f48e6882af 0x265c4c74163817e 0x6262a0898e82f3) (w 0xe5c0bc836f0561 0x1534050815d05ba 0x69e00489491322 0x72441480990259)) (q (w 0xaa2096c8710666 0xe0a0d9c6691872 0xa940d9839301ae 0x12841b78669148e) (w 0x21c409681890582 0x28448f89890386 0x69c47d89910a9a 0x35e0048949126e)))))) (q (q (q (q (q (w 0x25b205ec1090179 0x3134282412d811a 0x6ce1d28f368313 0x9bc05d81810359) (w 0x2a405789210a22 0x1ccc09681b30312 0x2840e488290286 0x15ec00481a711f6)) (q (w 0x35e0e1887101ae 0x1ccc08a8eb902d9 0x70c43881818286 0x69c47d81ad8142) (w 0xf9426640d781ae 0x2ac0f788a7008a 0x36a055c2cf0516 0x12dc01840b38166))) (q (q (w 0x2a4164826e8063 0x383c0da8e690156 0x14120d3c1150132 0xb1a0d3c1a7017e) (w 0x2bc16780d10352 0x69c41440af8a2a 0x15ec0e188710392 0x20a404c80af0142)) (q (w 0x35c0e188710392 0x23a2057c0a10af6 0x35c05780d18a7e 0x4aa057c1c310e2) (w 0x26cc69583950002 0x1f5439587490926 0xb741b782c10fbe 0x1d5c0ab83be8003)))) (q (q (q (w 0x471884a70bae 0xb0425085470a96 0x1b82000cd2506de 0x3d47198dd3004a) (w 0x124c4d58bed07c6 0x1f7c3e987550e92 0x2ac2012c2dd0582 0x28b418a80f5086e)) (q (w 0x1d843b182891362 0xdbc24982050f42 0x34417f415785ba 0x247c000802502ae) (w 0x35c050815d12fa 0x15ec36981c310e2 0x2bc47d8997131e 0x244a48989126e))) (q (q (w 0x50c1258504815f 0x2bc0e488290752 0x70c43880d70142 0x107c6178504815f) (w 0x6220d3c3290f92 0x20a4050808d0152 0x70c43880af0392 0x39a406881a68313)) (q (w 0x21c406b80a10312 0x72441480af0386 0x33b405e8174815f 0x10fc0b1881a81a3) (w 0x21c408a853f0a62 0x2840e481c31052 0x5fc06440d7815e 0x35c0d680ae82c7))))) (q (q (q (q (w 0x40c1538b78815f 0x14d44c781bf1052 0x2bc4ac88710a56 0x35c29a86cc81af) (w 0x23ec4c880af12b2 0x40e73684d081af 0x2bc4ac852b1486 0xfa40fb8e6482ff)) (q (w 0x13420c4c16d1cd2 0x5f405e81890132 0x5fc35f80a11b5e 0x2bc4ac80d710e2) (w 0xe442f0839e8313 0x3d41db862701f6 0x1d543a487d90566 0x1fec3fc80d90ed2))) (q (q (w 0x1604721846d017e 0x79c0f480991b5e 0x17440df80e91052 0xb744be891f12ce) (w 0x2524050836d1312 0x21c40bf86bf131e 0x256406b88fb0012 0x256429b8189015e)) (q (w 0x2bc02840d7815e 0x366217868680a3 0x34ec299852b15dd 0x2d8405f8dae81d3) (w 0x6fc41482d50132 0x284057895901ae 0x5fe028887081af 0x146476540d781ae)))) (q (q (q (w 0x35c0c4c3331782 0x28c40d40d78142 0x5b40d8852101e6 0x69e11a80d68147) (w 0x424096c12d09a1 0x69c050817302de 0x4244aa88708213 0xfba084c0a1034e)) (q (w 0x4b40ba41a787e6 0x42409d8e690232 0x15c05080d7046a 0xaa2084c0af12b2) (w 0x34f43fd838f0ed2 0x14d44c786cd15b6 0x2bc4ac81091b5e 0x26244c8836d01ae))) (q (q (w 0x5fc08480a10286 0x2f433d80a28233 0x36bc299817d0492 0x35c0a185690752) (w 0x2bc4ac80a10232 0x2bc4ac85370212 0x12542f98bc28147 0x1fc420b838f139a)) (q (w 0x5f42b38ef7017e 0xde40a18daf15b6 0x26440048535131e 0x28c26984cb10e2) (w 0x28405789590212 0xe8c11f86028233 0x27345e1827102ee 0xe3c28881af0ed2))))))) (q (q (q (q (q (q (w 0x3bdc05f87fb0fe2 0x36bc56d846d0ace 0xde433484d10286 0x4642d183ff131e) (w 0x28400489491322 0x187c08480af12b2 0x256407488710146 0x256429b80a3015e)) (q (w 0x13ac4b340a3815e 0x39a421f4119946a 0x8d41508a8118f2 0x60405080a301ae) (w 0x4b605080a309a6 0x263a0bbc0af1db9 0x35c43881770232 0x28c05080af12b2))) (q (q (w 0x36ba028c0511312 0x4240288143014e 0x256409680a30136 0x218a028c0a1015e) (w 0x21bc43588751eae 0x28e2d881c08143 0x29e43281bd1081 0x213441f8f5710a5)) (q (w 0x29c05081bd1e52 0x28c02880030012 0x70c05040a78012 0x1440018009001e) (w 0x24053800f0322 0x28e43758b8a8143 0x27bc05040a79356 0xcfc06840a180a2)))) (q (q (q (w 0x13d46be40998132 0x9fc0bd81a7024e 0xb747b680990582 0x1284436800310d6) (w 0x2be439882f06de 0x34609e8ced0179 0x2bc42e83371eda 0x219443781c7105e)) (q (w 0x28402880090386 0x28600480a31ed2 0x2be42980991059 0x25a206bc9ef0649) (w 0x257a084c85100be 0x5ca08cc84700be 0xcfc43a8a4d024e 0x2443280d7013e))) (q (q (w 0x29fa06bc051105e 0x83c0ee8eab11be 0x21cc02f886901ae 0x144417800310d6) (w 0x17c29340d785ba 0x236442e80d7061a 0x21bc0e3882f1eda 0x28c05080510386)) (q (w 0x14cc21840a18012 0x28e29582a70b06 0x53406bc2a71485 0x3c420412d8d86) (w 0x15ec0ad8050827b 0x5ce0df882482b7 0x5de00188470132 0x3960bb8aed01c9))))) (q (q (q (q (w 0x5de0df80d71015 0x5fe42986c3029a 0xcfc66481bf015d 0x5ca057c0e502fe) (w 0x1b0c0a68a43054e 0xc47982a312ee 0x5d40468ae681cb 0x8c67680bd02de)) (q (w 0x20e40df88170146 0x606340857b15da 0x40410487c7042d 0x5ec46082fb01f6) (w 0x362080c36d05ba 0x125c2678e31056a 0x15a452180a31da6 0x1f643b189b30d86))) (q (q (w 0x1b0c06b40d98ece 0x35c0df881681af 0x60408088ff029a 0xb0414e80e507e6) (w 0x1440ad80af0006 0x240dd813d0142 0xbcc0df881c815f 0x24ec361814d1486)) (q (w 0x24c4475815b15da 0x2840288003015e 0x35e2418050815f 0x3b3405e808102e5) (w 0xc42383371782 0x362c238820a81cb 0x6ac5d0866f175a 0x1fe451c89cd0fb2)))) (q (q (q (w 0x72c07d8adb0fe2 0x17d47068d9f0732 0x3ee1f982c106da 0x144001829d02fe) (w 0x20c4004813d0582 0x6fc068882c8203 0x3ec08083371992 0x4f441880e5053a)) (q (w 0xb0402880030012 0x51a068c15b01ae 0xe3c072c7090286 0xcdc664893b1c1a) (w 0x35c0688931107e 0x14400180af02b6 0x2be0dd836d0142 0x8c05181bf104d))) (q (q (w 0x1a04028857b0b9a 0x6ec057884d02b6 0xcdc2e640238142 0x14418d80a08147) (w 0x23c4576896a815f 0x20e45768b6881a3 0x11c08c80d109d6 0x106c0018d610376)) (q (w 0x8c02883790142 0x2644264047815e 0x11c0df88270376 0x11e028848300a2) (w 0x115204cc4eb0291 0x46406880d78d86 0x1440018d250376 0x36fc3e3839c81a3)))))) (q (q (q (q (q (w 0x3aac78d82f10bba 0x251c47c8965041e 0x264068897112f2 0x28402880030012) (w 0x11c05783790046 0xc0dd811881a3 0x26641e240fb9a4a 0x3d14260848d06aa)) (q (w 0x10cc2bf83c70a66 0x14ac1ee865d01e2 0x17d41608681169e 0x211419b80e48203) (w 0x294706838f0202 0x3ec69283790376 0x284028802301ae 0x8e02380af01a2))) (q (q (w 0x123401989990249 0x97421e83550026 0x1974078857f0a66 0x196a019c52b07ba) (w 0x14406880230146 0x2bb46b088748047 0x120c42e800310d6 0x21bc05080af00a2)) (q (w 0x361c10240478046 0x14cc06c8a430026 0x26443a86c3029a 0x217c001886b096a) (w 0x2bc023852706de 0x144050802310de 0x2b6c09688748133 0x743fb81c501da)))) (q (q (q (w 0x21ac43782c110be 0x2f45e040a38006 0x38341c78ecb1166 0x20bc19b8cc910ea) (w 0x21bc692836f0146 0xca051c00310d6 0x264051886309d6 0x149c340800910ca)) (q (w 0x21bc02380af0142 0x252a011c0510046 0x150401140338182 0x2660288121008f) (w 0x454050c1cf0209 0x11c4288ccf0147 0x29602880230132 0x2be41f823911d5))) (q (q (w 0x1bf43708e190741 0x5ec67a80750bf2 0x83c09a81a70266 0x12841f988310582) (w 0x4a476888fc80eb 0xc4ba83f3022a 0x1d46a888fc8183 0x25d40c680c1024e)) (q (w 0x214408a89810006 0x34611c80508183 0x6dc4c1836b03ad 0x34447e82dd02f6) (w 0x30449c810903c6 0x11c4ba898110a2 0xc05280990382 0x2402880330046))))) (q (q (q (q (w 0x11e19f80a08067 0x31444c54099822a 0xc6c011818d0066 0x22c064403380a2) (w 0x100c0d1408b812e 0x31404584391d16 0x350a045c00307ba 0x25e22c80130962)) (q (w 0x29619381530191 0x3062e289dd0955 0x2e00587f115b5 0x1ddc07a8161084d) (w 0x12642fb8a450e7e 0xfcc5768131012a 0xb24707826e812b 0x2ac05480c5817e))) (q (q (w 0xea405281a3023e 0x1ccc005835b12ba 0xa6404a88ef066a 0xdbc0ae80230a8a) (w 0x14400189510066 0x24b4004893d1212 0x12741ea400b838e 0x109c212877308b6)) (q (w 0x2ac40b08e21002e 0x1df44e4807301ea 0x1d5438587491366 0x14043d087990f3a) (w 0xfcc1b781311372 0x2a42bb80c4802f 0xd6c0d1811f0156 0xcd439983a9014a)))) (q (q (q (w 0x257414c801711de 0x8c496800b08f2 0xc4a8803302ba 0x24f44a9890900a2) (w 0x25a005c009038e 0x208406e80c9013a 0x7144e485e107be 0x108c009874d023a)) (q (w 0x7a407185310a7e 0x4c4181845b12ba 0x321c4a782dd15da 0x2c241808b11de) (w 0x25444848953127a 0xc004836f038e 0x57402880330046 0x175c718400b8cfa))) (q (q (w 0x381c56d8739093a 0x743fb87d71cce 0x24241b782c11a4a 0x24b4001895112a6) (w 0x1d244d58316802f 0x1e043bb85f70bae 0xfcc60d802d1c62 0x3494160801d0fae)) (q (w 0x1f145648994805b 0xb434381b90c86 0xb04692801d0fee 0x24b41f9801706de) (w 0xc4a889531212 0xd540718b30802f 0x1a04692894f0a7e 0x71c004893d002e))))))))) (q (q (q (q (q (q (q (q (w 0x14401180330016 0x137c023400b8cfa 0x5e0c68003108e 0x34ac65183691441) (w 0x1e043bc87551366 0x151c6d8876b1e7a 0x7616e83f30a96 0x390c3f880a70fed)) (q (w 0x1284418801d0bae 0x109c2fc804a803b 0x1bac36e8bb31716 0x1fc43fb89ab1472) (w 0x12841f981c91c86 0xc3441f402d8ba2 0x390c13c802a808f 0x1de44d986e90c32))) (q (q (w 0x36c438b876b1e7a 0x1245ae402b86de 0x1bcc38d807d0096 0xf3c15b82bd03d6) (w 0x1f6458184270c56 0x1d244d58a390dd6 0x1fec3f887f70ff2 0x7401585d71c86)) (q (w 0x11c1f984a10392 0x26441f401d9062 0xf3438e802c8057 0x20c400e85871cfe) (w 0x1384050401d87e6 0x72016c18d108a 0x14400b802b0182 0x2c004813d0382)))) (q (q (q (w 0x5a00ec0330046 0x144015836f00fe 0x704019813d0046 0x7600e80090016) (w 0xae016833f1089 0x27404b80b51d15 0xcc01180030012 0xc34298829900a2)) (q (w 0x7400b808b0056 0x144011800b0012 0xb7403a827e803b 0x36c437582c28057) (w 0x1de400d8776805b 0x38c44ee8e428037 0x151400d8f3f0bae 0x34941b783f30942))) (q (q (w 0x20c41d4807f0037 0x20e41b78f5710a6 0x23ca023c8490056 0x211c4188ed10002) (w 0xe442d440018006 0x23cc01281571c62 0x724152882506ae 0x14fc009846d0002)) (q (w 0x137c49885310942 0x20c40c68003108e 0x11c41f400186de 0x2409e8023031a) (w 0x175c01640258066 0xdbc10286ef0eca 0xb62508d250582 0xfcc016838f0035))))) (q (q (q (q (w 0x6c76888fe8037 0x634015807f1eae 0x9408a836f1062 0xcc09e80c10002) (w 0x240e0801d00a2 0x270200dc0230016 0x4ac3fd875517da 0xf8c07a8ab103c2)) (q (w 0x2bc16e820f02f6 0x11b4160836f1062 0x14c400d853f0026 0xcc09e80c10002) (w 0x7400580090382 0x142000c02300a2 0x33c757401b8292 0x4c0e488230136))) (q (q (w 0x6c02f853f0a62 0xcc69280230622 0x2c0e08001003a 0x101441c401b8012) (w 0xd54086848e804b 0x21141ee81a30a7e 0x9411c8d250d02 0x420d8d250036)) (q (w 0xcc0118051003a 0x26442640018016 0x2c00080510046 0xeec0b181ae8037) (w 0x15dc03b8df3017e 0x14fc03480130296 0x9fc4c6812702da 0xdbc0c682dd0072)))) (q (q (q (w 0x7649a884d022a 0x6c00e8ed111f1 0xcc09e800312e2 0x45429880090382) (w 0x2c0288001109a 0x1d7c47c401b8046 0x5b40ba8127066e 0x1d340e488270136)) (q (w 0x17c4b2830d0bd6 0x21341b781150036 0x2c0e0800112e2 0x8c02880030012) (w 0x2d3c47940018066 0x15440e280f68017 0x14dc000401b92de 0x14c425d40018046))) (q (q (w 0x35ac49e401d811e 0x240008051038e 0xae25b8bb68047 0x9640d9819905d9) (w 0x23c041402d85aa 0x1974028402d805a 0x23f47ae81d48067 0x254c00d88ee8073)) (q (w 0x187c01c81c70376 0x401986cb0d8e 0x1b0469480510046 0x402880330d96) (w 0xb400e8e5a8037 0x71c11b82990e66 0x1b2c360815d0012 0x6c19a80010066)))))) (q (q (q (q (q (w 0x14dc435401b80a2 0x24ec01f896a803b 0xe66b589508067 0x1440008003038e) (w 0x1260e38950808f 0xcac55b82071699 0x12e16d86490c96 0x1ef417e874901bd)) (q (w 0x3e43d081e30b0e 0x464d805080e7 0x3d0c11d8c1a80eb 0x154c56d87f70dd6) (w 0xd7a03bc3f30aa2 0xe8c4d082770726 0x26cc4038cb515ee 0x1e6456487690e56))) (q (q (w 0xfcc4d785010f42 0x294a03ec66906de 0xdbc4ca8adb0c96 0x9dc1d187ee80ff) (w 0x1cac3a48227100e 0x1e843cc8ac90ed2 0x4bc0af807f06de 0x3fc039407f80f6)) (q (w 0x1fc07e850100fa 0xdbc33481c500ee 0x187c028807503aa 0x71c1f9807b0002) (w 0x1ce011801b008e 0x403bcd6b1211 0x60c039407b80a2 0x14400081c700f6)))) (q (q (q (w 0x248c64280c880e7 0x35ac496407b8992 0x35ac4a7407d807e 0x176c68e407f80fa) (w 0x27343db8a3b052e 0x1fc43fb87491472 0xdbc2a88adb0ff6 0x19a42c382fd03c6)) (q (w 0x377403886e08107 0xd2444e89a10766 0x17ac39187991002 0x78c011836f0106) (w 0x1fc2c3801b05fa 0x19a4023800100e6 0x1440e3807503aa 0x75403f80770d42))) (q (q (w 0x403981c700ea 0x257200dc0510036 0xfb403d40239ad6 0x6c62e8022808f) (w 0x6e0e380510002 0x6c001801709dd 0x3cec558401780a2 0x3b82038c2dd05f6)) (q (w 0x1ce00d80510786 0x1cc428836f00e1 0x377c09981350e7e 0x15341cb8a4d0386) (w 0xf0c429826d1072 0x6c09e801700a2 0x28c53340738012 0x6c03bc851199e))))) (q (q (q (q (w 0x1ee00080510d8e 0x4cc09a873f00e1 0xdbc1cb8a4d1bbe 0x6c09e854d0386) (w 0x26442e407f8012 0x1440e1807f1072 0xc34429407f8036 0x1ec028807f0107)) (q (w 0x1fe00d801700e6 0x22e1b7819d0f31 0x1404093802d0531 0x22c2a683f30af6) (w 0x214c0e1882f0e66 0x1ec03f8b4f066a 0x5c028800100e6 0x5e004801b027a))) (q (q (w 0x23fa016c0a310b9 0x51a039c853169e 0x50c66c838f0e12 0x1fe00d8ee280f7) (w 0x192c55b85eb0f31 0x2400d813d1ede 0x2a74280408b86de 0xfcc334836f0a9a)) (q (w 0x23e004801b027a 0x25638081e1098d 0x1e9c09c83fd04b5 0x2541088de90fe2) (w 0x187c34c8ab709ae 0x1c2a688310002 0x17fc300866906de 0x4f41f985c70116)))) (q (q (q (w 0x25604780090036 0x4e440383931341 0x187c04a89ab1592 0x19a41b7854d0002) (w 0x6c09e85c70c02 0xe3c3cf40958012 0x254325804b156e 0x1fc428808f024e)) (q (w 0x211c1f980071072 0x153400b80510006 0x12e004801b027a 0x3b4203fc0d500a1) (w 0x25d419b807b09be 0x5c001807f00aa 0x2400d813d0a9a 0x23f202ac0510096))) (q (q (w 0x4f40038f550a82 0x3b4203dc0090036 0x20ac03fcced017a 0x1ec6f683370d8e) (w 0x1ee0e480510002 0xdbc04a864b153d 0x5c02a83f300f6 0x12c004801b027a)) (q (w 0x14427e80008097 0x70c12a807080ab 0xb7413f8133026a 0x144001897707e6) (w 0xdbc004801b027a 0x5e00b804b00aa 0x724416833700fd 0x12c429801711fe))))))) (q (q (q (q (q (q (w 0x32200bc01b00a2 0x3174000404b834a 0x20a00bc051002e 0x6c09e80510a9a) (w 0xfc42240558012 0x1d403b407b907e 0x1c203bc0510036 0x4cc09a88090e92)) (q (w 0x214c0e18a4d1ab6 0xdbc004801b027a 0x15403b8051061a 0x2d3c0e1802c80ab) (w 0x14402a80ef067e 0x40288c5d0036 0x6c64d8850805b 0x25d202ac0510002))) (q (q (w 0x1c602880030126 0x49c43987031055 0x9ec52681c3057e 0x1d449c89930212) (w 0x154004813d00e2 0x1c600b801b005a 0x1c403a8b4f11f9 0x25da02ac05100aa)) (q (w 0x14e028800300a6 0x169c3dd87230041 0x78c78a82f10bd6 0x83c27689850066) (w 0x4f4000836f00a6 0x86340801b0012 0x72440580470115 0x20e40e1882f0e66)))) (q (q (q (w 0x6c41f885300f6 0xc00540338002 0x965a780248017 0x1b8c1708137138d) (w 0x22c6ee8f6f07f6 0x153433482fd1342 0x161c004801b027a 0x1e6440080730d42)) (q (w 0xcc00580250bd6 0x14402a802106de 0x3174016801b002e 0x2005c0510002) (w 0x2c0e080511ad6 0x702000c0090036 0xbe44a540099ad6 0x5e25f83aa8017))) (q (q (w 0x32200dc53d0859 0x31f451040218176 0x5141298506804b 0x14cc3d48ebe805b) (w 0x1ea400940338a56 0x146362852b0a66 0x3aba029c5a51ad9 0x2040644055832e)) (q (w 0x1ce7938abe80e3 0x17c08d848b00d9 0x1b6000846509ba 0x8342058c3f0191) (w 0xa4c142828680eb 0x119400d85030002 0x6e000846b09ba 0xce40fa83851e9d))))) (q (q (q (q (w 0x1de1868edd0002 0x265c03dc00105ed 0x24d4398893080ff 0x72411488248107) (w 0x42a68083000e 0x1ae000806a8107 0x1ac20283f711f1 0x265c00182850106)) (q (w 0x17c08d858d00fe 0x39a203bc00100ee 0x1a4c175407f8802 0xa141498a33039a) (w 0x3c08d8077132e 0x14d411040778002 0x4235801b00ee 0x1de000823c8037))) (q (q (w 0x263c0ea801b03e1 0x101c17284388107 0x22e00083dd0326 0x3b92047c12306a5) (w 0x16200dc0830036 0x146c5ce40838002 0x119408380130192 0x40fa833900da)) (q (w 0x213c036c0010712 0x8ac4144093827a 0x221409381c902d6 0x419c854d072e) (w 0x6c08d8339020e 0x24c427800103ea 0x93c0308170812b 0xfa414080c9010e)))) (q (q (q (w 0x41c1a082e90716 0xbac23e82910a6e 0x6c340811b0672 0x213c030c00103ea) (w 0x24c27980950382 0x13746ab8504810f 0x11941a681c310e2 0x17d419d40938002)) (q (w 0x24e049800e812b 0x32428980751e15 0x11941a184dd041a 0x1cc41440758002) (w 0xeb439d8989037e 0x14ac287809510e2 0x7b41a689730a6e 0xe24232807512b2))) (q (q (w 0x17c33486970622 0x21c00780010036 0x40e9400f8126 0x14145c3816880e7) (w 0x408d80730402 0x40ff8dd080eb 0x1b3c18880748127 0x6c34086970af6)) (q (w 0x1d42e5898880eb 0x1c0e1897310e2 0x24dc41481270f5a 0x35e40e48885100e) (w 0x6c02f854d072e 0x395405f84d080eb 0x21c460c817d082e 0x25cc19d85f30a6e)))))) (q (q (q (q (q (w 0x14ac00984f30cd2 0x2afc31b807e812f 0x20a405f80311e4e 0x21c460c8583037e) (w 0x25c2c480270a6e 0x17c00d86970622 0x14cc29580130966 0x9e00080750322)) (q (w 0x21c460c81030b05 0x1a0401386cd0a6e 0x14cc295801b0d2e 0x21c00780750322) (w 0x185c282400f909e 0x408d84770226 0x8844c88f4f004f 0x7d403680610672))) (q (q (w 0x1362018c001001e 0x324040834f01ce 0xf5c0fd814100e6 0x18600085310236) (w 0x348a036c3e91cc9 0x32435380f30572 0x46c751824b035e 0x430889eb017e)) (q (w 0x66c1a6850a80eb 0x4f426e838908ca 0xafc0d3407f8002 0x3d3a03cc4a300f2) (w 0x264403c882900c2 0x40ff8b2e8103 0x24840398c2c810f 0x113432880871cd2)))) (q (q (q (w 0x2fcc1558bd10912 0x2044b985891c36 0x46c188801b0d02 0x13cc1108991126e) (w 0x19a043c00100be 0x3c4c29f806798ca 0x25e6968329045e 0x32404b85770345)) (q (w 0x1a40498e6900e6 0x168c03c81a71052 0x1a04369811b0622 0x24dc25081c310e2) (w 0x6c279822100be 0x25e00089890582 0x15dc30881f907cd 0x25c4b98505088a))) (q (q (w 0x21c36981c310e2 0x46c00d86810442 0x21e00084f31322 0x39a40b381ff00d9) (w 0x290c24a86ab1dee 0x20a47368229017e 0x1a042d18417037e 0x3a460c805f0036)) (q (w 0x206c29b817d10e2 0x4295811b0a66 0x10041478b4a80db 0x2fc52180751cd2) (w 0x16240df88291cda 0x21c40be806d12e6 0x3a460c881b0a6e 0x13cc043852b0a66))))) (q (q (q (q (w 0x1a04018899100fe 0x213c000800f0036 0xc6000808e801f 0x1b64ac81c7001d) (w 0x1b429b8eff001d 0x3c02c88fa801f 0x3524066400f8002 0x2f7a036c9a10a8a)) (q (w 0x49c3248b4707da 0x1d543e083190626 0x83c03688091006 0x11845278847072e) (w 0x1b600080030cc6 0x442986d10525 0x3240328d4880eb 0x196000813f0712))) (q (q (w 0x1dc018806d0035 0x254426406d801e 0x214a03fc839108e 0x4043cc5d08c2) (w 0x1d40328446811f 0x22c018801b0d02 0x196007806d011e 0x42c6a486ff0191)) (q (w 0x22c032806d833e 0x196007813d0062 0x41ae821d0a09 0x71c0dd886700eb) (w 0xc4045806d0062 0x1dc0074031801e 0x24f40dd80c280db 0xc60328031038e)))) (q (q (q (w 0x2f52032c53709fd 0x4003883f050a 0xa1471d88848117 0xc05c808b108e) (w 0x42a681c9072e 0x13bc0038f688117 0x24003c0030116 0x1f4007400989e6)) (q (w 0x22c79180388117 0xfc00488050006 0xc400d800f00da 0x3c8c0ca4009872e) (w 0x22e0dd886a8073 0x1c398805f1099 0x23e007801b0a9a 0x41ee844307b5))) (q (q (w 0x25414285e4812f 0xc04781c100fe 0x1b401884f3001e 0x4004801b0cd2) (w 0x23c2308846811f 0x23e000800f0006 0x370c49a809712ad 0x83c18c87551012)) (q (w 0x6c40281311e46 0x25440dd801c8133 0x3c0018099003b 0x23c1cb801b100a) (w 0x2603680310012 0x21e0008087001d 0x19546a380b91c95 0x17c1ee83db03b2)))))))) (q (q (q (q (q (q (w 0x17e000801b0d02 0xa1411481c91039 0x23e000883f0236 0x2660008229104d) (w 0xa1404c8a6315d5 0x403c83f3041e 0x34c14f8066813b 0x15dc0018329114e)) (q (w 0xfcc37b4067817e 0x24c03380c88143 0x202c575807300d2 0x274009884d10a6) (w 0x83c05c853f0a62 0x49c03c83f30af6 0x21c02f808f0142 0xc4007806d0012))) (q (q (w 0x1a457540678002 0x46c14281710132 0x403c83f3041e 0x284093806714f6) (w 0x3c018805f011e 0x17e004808700da 0x21d40df82291059 0x46c1428cc90a6e)) (q (w 0x20ba033c001001e 0x1b0c0a6853702ee 0x17c0e0806710a6 0x21c01884f3001e) (w 0x4ec1ba405f8012 0x70c435802702de 0x46c1428cc9031e 0x21c02f884712ee)))) (q (q (q (w 0x24018800f0006 0x71c03e40278002 0xc403680271e46 0x1be46b08049001e) (w 0x1b40078003007e 0x2601880270012 0x61201fc1c7004d 0x2e40648c7107da)) (q (w 0x19546a3837f1e42 0xf6c04b844903b2 0x400d868107ba 0x24b429b80388037) (w 0x3c8c004803f0036 0x260368031004e 0x24013803f0039 0x2b9a004c00f0006))) (q (q (w 0x46c0b78175065a 0x3c0048839149e 0x1a0c0e3800f8002 0x402c8009001e) (w 0x3e1038bb08013 0x258c67881170191 0x244064401b8002 0x4148401d810a)) (q (w 0xc600082ba804f 0x2e201cc00105ad 0x4087403f8002 0x16600081228093) (w 0xc2202fc00105cd 0x450c40678002 0x1b60008a1a80d3 0xc7203cc001061d))))) (q (q (q (q (w 0x4527407d8002 0x21e0008460810b 0xd0a047c0010679 0x41a840918002) (w 0x25e000837c8127 0xe1a04cc0010701 0x4123409d8002 0x28e00082928143)) (q (w 0xf02052c00103f9 0x41e840a78002 0x2ae000840e8153 0x1142057c0010821) (w 0x416540b58002 0x2ee0008e9c8173 0x124205ec0010909 0x419640c18002))) (q (q (w 0x316000811a8187 0xb32066c0010609 0x402640cf8002 0x3460008284809b) (w 0x258a058c0010161 0x402740d38002 0x7e000801e809f 0xbd206ac0010671)) (q (w 0x40f940d98002 0x37e000830081bb 0x562071c0010559 0x419840e58002) (w 0x46000801081cf 0xe22074c001095d 0xeec03840018002 0x322038c0d302da)))) (q (q (q (w 0xa8466081411996 0x3b600d882881a7 0x2ee41f80bb126d 0x102077c1d5131d) (w 0x10613486130316 0x1e61b181db00f1 0x3122078cba30461 0x40a2890d005a)) (q (w 0x2426e80c50122 0xb605380748003 0x1d609e83d9109d 0x322048c959038e) (w 0x322050c0b50142 0x9a053c04900b2 0x1f205ac05901ba 0x2d4064804902a2))) (q (q (w 0x12602f80df01ca 0x198203ec0770121 0xfc62440b5803e 0x5d206ec00909ba) (w 0x71c01b883f01a2 0x24401f802d01ba 0x37e0688e4a805b 0xb601680910cc6)) (q (w 0x71c4268c4d0531 0xf4331809101a2 0x374392821b006e 0x106c04884dd007e) (w 0x11ea016c009005a 0xf602f803781ce 0x24406f80011c95 0xc7c18c402d805a)))))) (q (q (q (w 0x142c284812707da 0x202450340dd841e 0xc6406e87550a8a 0xda06ec397041e) (w 0x23bc02f80cf002a 0x355c334812701ba 0x13742a0850503aa 0xb44a8894f0b0e)) (q (w 0x2403e80910006 0x55416f8038805b 0xaa01bc50f1846 0xe5c02182990be6) (w 0x344000402b841e 0xb411b40018122 0x5401e402d8002 0x21141e98846802b))) (q (q (w 0x5441c40398012 0x17d4107806e807b 0xc04380388087 0x214000803c80df) (w 0x24403e802d00de 0x20c4774001838e 0xb403e83d3007b 0xc0008951129e)) (q (w 0x60b280090122 0x213a016c00912cd 0x265c060406f81aa 0x10ec23a801280fb) (w 0x2404f84ad188e 0x123 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033426006),(1,2040039),(2,1491011),(3,5050815205712986983352725206802456),(4,229),(5,14362312790),(7,828762948696006695),(8,1148522918877257861),(9,14631420108),(10,1121514517064769577),(11,132506252427473),(12,38388006967746293205229647),(13,828748653367804049),(14,110510717673609),(15,16711622696),(16,80274080784516),(17,1144051210724032608),(18,63140865368411048319630141179214282796),(19,101167016476820),(20,38388006967746293205024828),(21,40047537182479755304871321148479430697),(22,2031716),(24,103366442500244),(25,9445881516150522183752),(27,8191322751511194534045),(28,69518843010058864023642136),(30,15033172022),(31,1286293),(32,631419243692836833907371557009),(33,572019281995685929),(35,1085478020913963079),(36,14429904936),(37,1026930676136460420),(38,140204444491929),(39,1148539961307455633),(40,17114734817),(41,115457101795687592563761191),(42,7637857356362921681032),(43,16644841500),(44,1220741),(46,16644841497),(47,1499315),(48,1148550406667968657),(49,2031641),(50,7933000757940700815456),(51,16845971589),(52,100065827004470),(53,2039991),(54,16644251797),(55,136351857311768),(56,707149264204218513),(57,86321730322579),(58,16643702808),(59,2039848),(60,136901479079973),(61,139104932995225),(62,136347764138008),(63,594280738806909832929938317336),(64,41210956308894609097700591276063645737),(65,183),(66,136901613240344),(67,2039961),(69,126454307012633),(71,17114259609),(72,633901471591420970316749545512),(73,101167016550548),(74,4686022496006084943913),(75,15302459539),(76,101167016558749),(78,136901949841543),(79,110511187370024),(80,103366442500230),(81,17181909145),(82,10335994003),(83,1220742),(84,136901479923869),(85,140204713124023),(87,17181909175),(88,9408839363031146332305),(89,7674768869355418689672),(90,17181909032),(91,62871780490827328461537412),(92,1499289),(93,13422362648),(94,12282265753),(96,16912449560),(97,84122774085765),(98,1253525),(99,123158724673561),(100,9798992004),(101,13208377720165357707305),(102,12416639129),(103,16711622839),(104,16711622809),(105,13490389145),(106,12416393256),(107,140204444491977),(108,1121528261362770052),(112,1148557009845362871),(113,140204444623001),(116,10201342006),(117,13577366650333441073193),(118,9150413809213305405456),(119,16912449632),(120,76170812989267693664256041),(136,172882219891467661308025218158220500336679),(158,14362001432),(160,10268893316),(167,77077286110161513351192672),(188,16644014177),(190,1013423726082072711),(196,12282175528),(200,123155570753623),(208,1035945575529382021),(224,123159664394264),(231,828746454210347048),(234,138555176222816),(242,37783101282035263670394928),(257,1026915284114505769),(265,3991987216445864939026229294179097435582160940),(268,8892267494514810273925),(278,819750800901324841),(283,15033663640),(296,905309847033135237),(299,1116994424628510761),(304,4686035998007800291353),(306,38388006967746293205286953),(307,38388006967746293205008432),(309,115154353777909426801123369),(314,16644833436),(318,38387564223370526038982704),(332,15033630864),(360,16644178017),(364,38387896287284599861149758),(397,16711950460),(419,15237402456538739040278),(428,8781690626611434561671),(432,77078319285472674971369662),(445,828760198239723581),(454,38388006967749042118574128),(463,33551454981412405790564396),(484,4686035998007800291357),(489,4685981958111746252841),(516,123159128023136),(521,963883583378350214),(527,132503634845841),(529,1878069771674361916),(538,15101255881),(551,1148554809210437728),(559,16644833424),(569,1657386792527716400),(575,13134644792563942072388),(576,140202699104389),(606,1148549861475950744),(610,114859390407724802729500710),(616,16644177949),(625,140202162643145),(631,126454307012705),(635,1121521661809295414),(642,1687709),(646,140204578291884),(650,17114325164),(725,139648446742553),(737,34156139364759487774007332),(758,1148544912465666193),(775,9445881516150320775343),(875,139653077254169),(876,1769950938648330244),(885,3449161),(887,4169450593402741030960),(892,628943060570866151695617171481),(938,3547447),(959,38388006967746293205024816),(986,3416421),(992,3449191),(1048,548888),(1061,13245334270803194994789),(1090,38388006882169101574660118),(1094,131951865233433),(1207,4686035996358532849689),(1213,15385147569556372815908),(1219,38388006967745190941876272),(1227,16980574305),(1240,3383607),(1241,3416445),(1254,3383679),(1258,123154966773785),(1269,140203706269883),(1271,17114833145),(1286,38388006967746293205008422),(1308,3383655),(1328,905307647808536721),(1330,1085481871150817416),(1341,85772108308504),(1355,1148555359436914863),(1390,8855464076159572877366),(1403,1711436586065436741),(1415,2150098843603716459575852614696964),(1425,140203706245310),(1435,2576175536713622981926657091674158),(1450,14020088513050473963580),(1457,34156213174254881468710950),(1465,34156213174254881670037540),(1491,1612349146651205670),(1506,1135007172124975158),(1507,1135033560404377661),(1508,139104932864184),(1514,828746454008397840),(1517,1396163717401862163),(1519,13208332681418425950249),(1525,936832844864520327),(1532,14020097521898996146236),(1568,4612235513113841639501),(1572,1026936177184374916),(1574,1085481319381696648),(1582,17114800369),(1584,13577366650332836921392),(1589,1153061708312854651),(1621,936845489248256133),(1656,101165338624135),(1677,828762948696596519),(1678,1603340847884836900),(1684,139653010145305),(1690,17114521753),(1709,1720444885033271351),(1710,15101255833),(1712,17114800353),(1717,16712081633),(1718,1720444884832075831),(1723,38387564200851427920691238),(1737,4686036006804967432262),(1739,16980582625),(1751,16644841678),(1761,14093884498193834369086),(1777,572025875844169757),(1801,208915598770235),(1857,1711437685778686053),(1863,108203546837467422882717769),(1872,932355635596632200),(1910,16980574360),(1919,16644276249),(1924,16644833305),(1934,140203907621065),(1935,108202661339699891323461673),(1936,3800421130838347161625),(1937,3800421132487614603289),(1945,99136086627477144262221829),(1959,16644276321),(1960,16980574432),(1962,100066027905078),(1969,123155772538904),(1971,16644276376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739529 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x24404b81c901d9 0x21c2048c0090a62 0x403780910792 0x1a04367884f0d02) (w 0x71c4c4869700fa 0x23ec0c4884e80fb 0x1f603b81c700fa 0x2214093807300e1)) (q (w 0x1b40e483971052 0x15340e18871109e 0x1b405c88fa80db 0x71c0bc8001109e) (w 0x20bc03d886e80db 0x1ee049820280e3 0x3042a081c300e1 0x1a4c018407180da))) (q (q (w 0xc605780cf00be 0x20e2038c1c700e1 0x2f7a048c06b010e 0x161c01f8073008e) (w 0x21144238a7b1016 0x240938003010e 0x3440628bd4808f 0x22143e08047109a)) (q (w 0x7246ad83971006 0x42a6841b0122 0x11e038806d00fa 0x205a003c0070001) (w 0x20c7aa801b0392 0x2140748009012e 0x1b403e8047000e 0x2112003c1c700e2)))) (q (q (q (w 0x13ba00dc009010e 0x1dc036404787a6 0x1504023801a80e3 0x1b400180070182) (w 0x211200dc1c700e2 0x3d52023c00909ee 0x1c62a080c50062 0x3641c78d1b1aed)) (q (w 0x17c0188059014e 0x15340388839108e 0x187c02380850006 0x1b400d81c70182) (w 0xe200dc001000e 0x98400180b50146 0x1a04368806d0002 0x1a5c003861f0036))) (q (q (w 0x23cc56e838c8063 0x153405a80af0582 0xc400480030c3e 0x1a5c30f86810da2) (w 0x4003806d0036 0x15040c88236800f 0x6e003895b0002 0x27341a380530631)) (q (w 0x1c0e081311362 0xc61cb800109e6 0xfb40158409046d 0x25bc2a280771e42) (w 0x6c0c884f30382 0x1c00189510002 0x1c4ab8959007a 0xc43f88e828003))))) (q (q (q (q (w 0xc4a8894f0cd2 0x6c000800712b2 0x3c6e1402b8012 0x6c51c89cd174e) (w 0x253c00189510bea 0x23bc067805f0002 0x2400389590056 0x2fe403c8d1c801f)) (q (w 0x23bc00787f10f66 0x256400189510056 0x253c00d80010ba2 0x5ba000c009000e) (w 0x31406a8007839e 0x6e0438988801f 0x3d9c015c5370001 0xac446403182ba))) (q (q (w 0x1e0628006807b 0xc4007c00f109d 0x5bc061804a808f 0x3140ba8cf101a6) (w 0x14d400040538012 0x20a404d8ea080b3 0x21c46f181bf0566 0x14ac29985370026)) (q (w 0x2fc655406d8002 0xacc15f804b1052 0x5c6d78de302fa 0x14ac036802b10e2) (w 0x1640608001018a 0x23ec004884f008e 0x5e018884f0172 0x9e004807b004d)))) (q (q (q (w 0x5e0008d6b002d 0x2622023c09f02e9 0x2132036c087002e 0x5e00b806d007a) (w 0x27419180f10141 0xf6067805f0006 0x2021c043002d 0x213c036c13d1aba)) (q (w 0x23c4021895e80e3 0x2f1c4c340798012 0x10e00b82c10086 0x1b441c803900ed) (w 0x1ac0388003002e 0x14dc77f806d80e2 0xc6c00040718002 0x1f603b807080f7))) (q (q (w 0x5c478809512bd 0x14dc02140918012 0x24e34080010087 0xfb41b181db006d) (w 0x99c2b18b7310ba 0x23cc2fa81bb1b26 0xb0404885d10126 0x4001801700fa)) (q (w 0x1b4038807b0cd2 0x33c00a8048806f 0x2c00ac071006e 0x84c20e847e8017) (w 0x20041b3846f0f6a 0x370c01482d9057a 0x161c6c9884b0efe 0x1c400189410bea)))))) (q (q (q (q (q (w 0x5c00586690ba2 0xe5c00a8943127e 0x20c00a88ed0012 0x259c00180788017) (w 0x244b380770012 0xde00f806e802b 0xdc5e48007109d 0x7c77640498002)) (q (w 0x3bb200fc04902ba 0x57400f806d9792 0x1b6200fc0010092 0x11fc2c98793005e) (w 0x1d543da84a917b6 0x202440082c51882 0xe5c6b6877f05b2 0x174433480010af6))) (q (q (w 0x3a3c2c385f50032 0x5c6c983fb1096 0x1a402340198016 0x3a3c05d80191072) (w 0x1400580171096 0x15ec00f80ef002a 0x211a017c0370002 0xbc01b8003000e)) (q (w 0xbe0188007801e 0x15ec07780190115 0x44401440198002 0x23cc50682671b26) (w 0xac00c8bc511ea 0x3bc003802f0006 0x5c000857b003e 0x1e00a80050016)))) (q (q (q (w 0xc06880390109 0xdcc02b4019802e 0x164077801f930e 0x400a857b11f6) (w 0xa600b80070582 0x3bc334805300fd 0xa400180191792 0x1c000861f0af6)) (q (w 0x365c12b4019802e 0x1c000806d0002 0x3ba00cc01902ba 0x4001857b0086) (w 0x32c57b8b368053 0x9f4132826704d6 0x23cc2fa85871096 0x14001802911ea))) (q (q (w 0x3bc00a85d10cd2 0x5c160857b0032 0x1600080070016 0x3bc002801f11f5) (w 0x5400382c10032 0x20c00b80010af6 0x16031800e8003 0x214a003c4e30a09)) (q (w 0x1dc002400b810e 0x3e0008990800b 0x442980871321 0x22403980c8802b) (w 0x5e01f825102da 0x213c0e480611051 0x256400a82751312 0x20fc07189348033))))) (q (q (q (q (w 0xa606880d2803f 0x6400f8c5d109a 0x3c744c44019802a 0x5400c80bb009a) (w 0x7e62e884e8033 0x71c00a8019109a 0x263401189908033 0x2562011c0010032)) (q (w 0x660118019089e 0x183a015c3a90079 0x26401383a70902 0x33c02f86c1007e) (w 0x2ac0158027800a 0x6478e80228057 0xbc06b8988805f 0xca017c0190046))) (q (q (w 0x6401189350d8a 0x71c00a4019805e 0xd62011c00112ba 0x240258c4900b6) (w 0x107c0c380a4805f 0x11a45f580db0192 0x181c59180130986 0x130c05940318282)) (q (w 0x840d7403385a6 0x4c2b78521014a 0x50401885150066 0x111425b80b68043) (w 0x181c062802f0042 0xf9405680448043 0xc611685ba805f 0x4c2b78679152e)))) (q (q (q (w 0x1400686070826 0x2fc4f582188067 0xbc01984b70aee 0x181c0628021011a) (w 0x130c5328030805f 0x3430384130066 0xd401d8c4d000a 0x117a006c02f0042)) (q (w 0x7e00f806101c6 0x7244b9800d1051 0x256447d813d0102 0x1420d80e31a6a) (w 0x6400f8f630002 0xac427400d8046 0x14011800d011e 0x3c8c0a7893c801b))) (q (q (w 0x25640ea800312a2 0x106c2a081c711de 0x1400c8023001a 0x66006815d046e) (w 0xf200fc0ab01c1 0xea40e38959004e 0x8c0068019003e 0x1844282400d800a)) (q (w 0x3400d884c8033 0x360068957038e 0x40068d6b1321 0x262200dc00d00a2) (w 0x3400d898d1ac2 0x6840a0400d8002 0x19c00883608037 0x5c28281410aee))))))) (q (q (q (q (q (w 0x1c69a82368023 0x6c53040078176 0xb4400bc0c50136 0x6c0088f4e8037) (w 0x4601481c1132e 0x2c4027801d00a9 0x14c429f80130aee 0xa6411b801b807e)) (q (w 0x8c05d80070022 0x21c400b84d0800f 0x168c21a804d0a6e 0x4406b884e8023) (w 0x4600380bb002a 0x4c0df85ed1051 0x14cc29b887112e6 0x211a009c52b009a))) (q (q (w 0x44009884f0006 0x1e00380bb002a 0x6c4ea4011838e 0x1c00881bb10ce) (w 0x4600380c70046 0x4e49d8d61126d 0x57430f84bd1321 0x4008800d000e)) (q (w 0x35c00086d6802b 0x4c0088007002a 0x302003c0010022 0x400540119ea2) (w 0x30400889ef0017 0x4e0008d288023 0x4c0e389ef12b5 0x1312008c0111e12)))) (q (q (q (w 0xdc41d88bdb161e 0xe3c6354013800a 0x6400986ef16aa 0x384c78f8f3312e6) (w 0x1d544d98a390dd6 0x1f7c3ea87d30fae 0x23ec43885d118c2 0x70c007897d12ce)) (q (w 0x1b4c41882c100ea 0x128400886810c3e 0x14003800d12b2 0x25ec3ea40138012) (w 0x33463081db06f6 0x17c4278967017a 0xb044ac84a10026 0x240068011000e))) (q (q (w 0x384c0124013800a 0x77c4d985f70bf2 0x170c3ea81e516c6 0x17446308587041e) (w 0x21144248839108e 0x1425088310582 0x2a453d40158012 0x174425085c303b6)) (q (w 0x21144218847002a 0x1c0098003010e 0x24002800d0022 0x219a00acf090027) (w 0x3c8c0dd893d00ca 0x106c0e388ef12a2 0x1ac00280010006 0x1c0088013002a))))) (q (q (q (w 0x4e29a80c08023 0x15a4020850d0d71 0xe7c4b985f304e2 0x3ac239838f0722) (w 0x1efc3ea83b71e3e 0xdcc41484230ec6 0x25c29b8871037e 0x3c01685d111f6)) (q (w 0x34160801300ea 0x1400880070836 0x20c008805d0012 0x446b0800a8013) (w 0x1942d5400b8012 0xc6c2bd8d61129a 0x44003841b0002 0x23fa006c00b0012))) (q (w 0xc6b086f900d6 0x2c00680050002 0x1c20d80110012 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h52 h58 h59 h64 h79 h96 h106 h108 h110 h116 h122 h123 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R u1 Z3 1),(R u1 Z3 1)⟩,Z930,Z1797,Z2824⟩,⟨⟨Z172,Z3986,Z172,Z172⟩,(R u85 Z1104 85),(R u101 Z1985 101),Z3158⟩,⟨⟨Z476,Z4079,Z476,Z476⟩,Z1316,(R (R Z2195 u44 44) u59 59),Z3424⟩,⟨⟨(R u79 Z647 79),Z4158,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1543,(R u110 Z2475 110),Z3660⟩⟩,⟨⟨⟨Z35,Z3909,Z35,Z35⟩,Z970,(R (R Z1839 u44 44) u52 52),Z2862⟩,⟨⟨Z188,(R Z4011 u60 60),Z188,Z188⟩,(R u85 Z1157 85),Z2028,(R Z3237 u59 59)⟩,⟨⟨(R u106 Z504 106),(R Z4098 u60 60),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1375,(R u110 (R u101 Z2311 101) 110),Z3508⟩,⟨(R u79 Z762 79),Z1592,(R (R Z2593 u116 116) u122 122),Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3930,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1882 37),(R u57 Z2923 57)⟩,⟨⟨Z336,Z4029,Z336,Z336⟩,(R u32 Z1200 32),Z2052,Z3295⟩,⟨⟨(R u79 Z543 79),Z4126,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1441 u96 96),(R u110 (R u106 Z2374 106) 110),Z3564⟩,⟨(R u16 Z792 16),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z3787⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3948,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1061 85),(R u110 (R u101 Z1936 101) 110),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z415 1),(R Z4047 u60 60),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1245 57),(R u121 (R u106 Z2100 106) 121),Z3325⟩,⟨⟨(R u16 Z576 16),Z4142,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1496,Z2414,Z3614⟩,⟨Z897,Z1754,Z2777,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,Z941,Z1801,Z2838⟩,⟨⟨Z176,Z3992,Z176,Z176⟩,(R u85 Z1108 85),(R u101 Z1995 101),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u106 Z489 106),Z4085,(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1337 u122 122),(R (R Z2217 u108 108) u123 123),Z3436⟩,⟨⟨(R u79 Z657 79),(R Z4162 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z1549 u96 96),(R u121 Z2516 121),Z3666⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3915 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z981,(R (R Z1844 u44 44) u52 52),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z284,Z4015,Z284,Z284⟩,(R u85 Z1167 85),Z2033,Z3245⟩,⟨⟨Z515,Z4102,Z515,Z515⟩,(R Z1392 u123 123),(R u101 Z2320 101),Z3514⟩,⟨(R u79 Z767 79),(R u79 Z1598 79),(R (R Z2616 u52 52) u59 59),Z3759⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3934,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1020,(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨(R Z349 u69 69),Z4033,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1214,Z2056,Z3302⟩,⟨⟨Z547,(R Z4130 u60 60),Z547,Z547⟩,(R u21 Z1449 21),Z2385,Z3570⟩,⟨(R u32 (R u16 Z797 16) 32),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z3810⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,(R u85 Z1066 85),(R u110 (R u101 Z1940 101) 110),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z440 65),Z4052,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1268 121),(R u110 (R u106 Z2148 106) 110),Z3331⟩,⟨⟨Z605,Z4146,Z605,Z605⟩,Z1507,(R u79 Z2418 79),Z3619⟩,⟨Z903,(R u106 Z1758 106),Z2796,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3899,(R u65 Z22 65),(R u65 Z22 65)⟩,Z946,Z1811,Z2849⟩,⟨⟨Z180,Z3999,Z180,Z180⟩,(R u21 Z1130 21),(R u101 Z1999 101),Z3199⟩,⟨⟨Z496,Z4089,Z496,Z496⟩,Z1341,(R Z2222 u123 123),Z3456⟩,⟨⟨(R u16 Z683 16),(R Z4166 u60 60),(R u16 Z683 16),(R u16 Z683 16)⟩,(R u32 Z1554 32),(R (R Z2562 u52 52) u58 58),Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3920,(R u65 Z62 65),(R u65 Z62 65)⟩,Z985,Z1857,Z2893⟩,⟨⟨Z288,Z4020,Z288,Z288⟩,Z1180,Z2044,(R Z3258 u123 123)⟩,⟨⟨Z522,Z4107,Z522,Z522⟩,Z1424,(R u110 (R u106 Z2362 106) 110),Z3521⟩,⟨(R (R u79 Z773 79) u80 80),(R u32 (R u16 Z1609 16) 32),Z2636,Z3764⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3938,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1037 u116 116),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121)⟩,⟨⟨(R Z400 u80 80),Z4038,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1221,Z2061,(R Z3314 u96 96)⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,(R u85 Z1475 85),Z2394,Z3577⟩,⟨(R u21 (R u1 Z847 1) 21),Z1728,Z2764,Z3825⟩⟩,⟨⟨⟨Z155,(R Z3958 u60 60),Z155,Z155⟩,Z1076,(R u37 Z1960 37),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z449 65),Z4057,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1280 121),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3341⟩,⟨⟨(R Z615 u108 108),Z4150,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u32 Z1515 32),Z2425,Z3639⟩,⟨Z922,Z1771,Z2804,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3904,(R u65 Z27 65),(R u65 Z27 65)⟩,Z959,Z1817,Z2855⟩,⟨⟨Z184,Z4007,Z184,Z184⟩,(R u21 Z1142 21),Z2017,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u106 Z500 106),Z4093,(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2296 37),Z3495⟩,⟨(R u110 Z707 110),(R u32 Z1562 32),(R (R Z2588 u116 116) u122 122),Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3924,(R u65 Z66 65),(R u65 Z66 65)⟩,Z992,(R (R Z1868 u108 108) u116 116),(R Z2906 u116 116)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4025,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u32 Z1193 32),Z2048,(R Z3263 u123 123)⟩,⟨⟨(R Z534 u15 15),Z4112,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1434,(R u110 Z2370 110),Z3531⟩,⟨(R u16 Z788 16),Z1659,(R (R Z2644 u116 116) u123 123),Z3780⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3943,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1041 u116 116),(R u37 Z1911 37),(R u121 Z2944 121)⟩,⟨⟨(R Z404 u80 80),Z4043,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1232 u96 96),(R u57 Z2083 57),Z3319⟩,⟨⟨Z558,(R Z4138 u60 60),Z558,Z558⟩,(R u85 Z1487 85),Z2409,Z3591⟩,⟨(R u85 (R u65 Z875 65) 85),Z1750,Z2768,Z3829⟩⟩,⟨⟨⟨Z160,Z3982,Z160,Z160⟩,(R u21 Z1083 21),(R u37 Z1971 37),(R u121 Z3143 121)⟩,⟨⟨Z462,Z4061,Z462,Z462⟩,(R (R Z1310 u28 28) u58 58),Z2188,Z3385⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4154,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1519,Z2429,Z3653⟩,⟨Z926,Z1782,Z2813,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,Z932,Z1798,Z2829⟩,⟨⟨Z173,Z3989,Z173,Z173⟩,(R u85 Z1105 85),(R u101 Z1986 101),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z481 u42 42),Z4080,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1317,(R Z2196 u59 59),Z3427⟩,⟨⟨(R u79 Z648 79),Z4159,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1544,(R (R Z2486 u80 80) u108 108),Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3910,(R u1 Z36 1),(R u1 Z36 1)⟩,Z971,(R Z1841 u52 52),Z2863⟩,⟨⟨Z190,(R Z4012 u60 60),Z190,Z190⟩,(R u85 Z1158 85),Z2029,Z3239⟩,⟨⟨(R u106 Z505 106),Z4099,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1389 u123 123),(R u101 Z2313 101),Z3509⟩,⟨(R u79 Z763 79),(R u79 Z1595 79),Z2594,Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3931,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1014 u28 28) u52 52),(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z343 79),Z4030,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1201,Z2053,Z3296⟩,⟨⟨(R u79 Z544 79),Z4127,(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1442 u96 96),(R u110 Z2379 110),Z3566⟩,⟨(R u32 (R u16 Z793 16) 32),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z3789⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),(R u101 Z1937 101),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z429,Z4048,Z429,Z429⟩,(R u57 Z1248 57),(R u121 Z2102 121),Z3326⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4143,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1500,(R u79 Z2415 79),Z3615⟩,⟨Z898,(R u106 Z1755 106),Z2790,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,Z1808,Z2839⟩,⟨⟨Z177,Z3994,Z177,Z177⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z491,Z4086,Z491,Z491⟩,(R Z1338 u122 122),(R (R Z2219 u108 108) u123 123),Z3439⟩,⟨⟨(R Z669 u69 69),Z4163,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1550 u96 96),Z2537,Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,Z1845,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z285,Z4016,Z285,Z285⟩,(R u85 Z1168 85),Z2035,Z3246⟩,⟨⟨Z516,Z4104,Z516,Z516⟩,(R Z1393 u123 123),(R u110 (R u106 Z2356 106) 110),Z3515⟩,⟨(R u79 Z769 79),(R u79 Z1599 79),(R (R Z2618 u52 52) u59 59),Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3935,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1023,(R u101 Z1894 101),(R u57 Z2928 57)⟩,⟨⟨(R u16 Z358 16),Z4034,(R u16 Z358 16),(R u16 Z358 16)⟩,Z1215,Z2057,Z3307⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,(R u21 Z1462 21),Z2387,Z3572⟩,⟨Z830,Z1712,(R u101 (R u85 Z2745 85) 101),Z3816⟩⟩,⟨⟨⟨Z149,Z3954,Z149,Z149⟩,(R u85 Z1068 85),(R u101 Z1941 101),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z441 65),Z4053,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1271 121),(R u110 (R u106 Z2150 106) 110),Z3333⟩,⟨⟨(R Z612 u80 80),Z4147,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u32 Z1511 32),Z2420,Z3620⟩,⟨Z906,Z1761,Z2797,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3900,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,Z1813,Z2850⟩,⟨⟨Z181,Z4000,Z181,Z181⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R u110 Z3200 110)⟩,⟨⟨Z497,Z4090,Z497,Z497⟩,(R (R Z1363 u28 28) u59 59),Z2276,Z3488⟩,⟨⟨(R Z696 u46 46),Z4167,(R Z696 u46 46),(R Z696 u46 46)⟩,(R u32 Z1557 32),(R (R Z2563 u52 52) u58 58),Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3921,(R u65 Z63 65),(R u65 Z63 65)⟩,Z988,(R (R Z1865 u108 108) u116 116),Z2894⟩,⟨⟨Z289,Z4021,Z289,Z289⟩,Z1182,Z2045,(R Z3259 u123 123)⟩,⟨⟨Z528,Z4108,Z528,Z528⟩,Z1428,(R u110 (R u106 Z2366 106) 110),Z3522⟩,⟨(R (R u79 Z774 79) u80 80),(R u32 (R u16 Z1614 16) 32),Z2639,Z3775⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3939,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1038 u116 116),Z1905,(R u121 Z2941 121)⟩,⟨⟨(R Z401 u80 80),Z4040,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1224,Z2064,(R Z3316 u96 96)⟩,⟨⟨(R u79 Z555 79),Z4135,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u85 Z1481 85),Z2399,Z3578⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1734 u42 42),Z2765,Z3826⟩⟩,⟨⟨⟨Z156,Z3959,Z156,Z156⟩,(R u21 Z1077 21),(R u37 Z1961 37),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z450 65),Z4058,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1282,Z2170,Z3352⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4151 u60 60),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u32 Z1516 32),(R u79 Z2426 79),Z3641⟩,⟨Z923,Z1773,Z2806,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3905,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,Z1818,Z2856⟩,⟨⟨Z185,Z4008,Z185,Z185⟩,(R u21 Z1144 21),Z2019,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u106 Z501 106),Z4095,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1369,(R u110 (R u101 Z2304 101) 110),Z3500⟩,⟨(R u110 Z715 110),Z1566,(R (R Z2589 u116 116) u122 122),Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3926,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1001,(R (R Z1869 u108 108) u116 116),(R Z2907 u116 116)⟩,⟨⟨(R u79 Z331 79),Z4026,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1195,Z2049,Z3291⟩,⟨⟨(R u79 Z539 79),Z4113,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1435,(R u110 Z2371 110),Z3540⟩,⟨(R u32 (R u16 Z789 16) 32),(R u37 (R u1 Z1666 1) 37),(R (R Z2645 u116 116) u123 123),Z3783⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1046 21),(R u101 Z1932 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z405 u80 80),Z4044,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1235,(R Z2086 u42 42),Z3321⟩,⟨⟨Z562,Z4139,Z562,Z562⟩,(R u85 Z1488 85),Z2411,Z3596⟩,⟨Z883,Z1751,Z2770,Z3830⟩⟩,⟨⟨⟨Z161,Z3983,Z161,Z161⟩,(R u21 Z1085 21),(R u37 Z1972 37),(R u121 Z3144 121)⟩,⟨⟨Z465,(R Z4062 u60 60),Z465,Z465⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z3408⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4155,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1525,Z2435,Z3654⟩,⟨Z927,Z1785,Z2814,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,Z933,Z1799,Z2832⟩,⟨⟨Z174,Z3990,Z174,Z174⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z486,Z4083,Z486,Z486⟩,Z1328,Z2207,Z3428⟩,⟨⟨Z651,Z4160,Z651,Z651⟩,Z1545,Z2488,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3911,(R u1 Z37 1),(R u1 Z37 1)⟩,Z972,(R (R Z1842 u44 44) u52 52),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z191,Z4013,Z191,Z191⟩,(R u85 Z1159 85),Z2030,Z3240⟩,⟨⟨Z506,Z4100,Z506,Z506⟩,(R Z1390 u123 123),(R u101 Z2316 101),Z3510⟩,⟨(R u79 Z765 79),(R u79 Z1596 79),Z2613,Z3756⟩⟩,⟨⟨⟨Z87,Z3932,Z87,Z87⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1889 101),(R u57 Z2925 57)⟩,⟨⟨(R u79 Z344 79),(R Z4031 u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u32 Z1202 32),Z2054,Z3298⟩,⟨⟨(R u79 Z545 79),Z4128,(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1445 u96 96),Z2382,Z3568⟩,⟨(R u32 (R u16 Z794 16) 32),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z3791⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1064 85),(R u101 Z1938 101),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R u65 Z434 65),Z4049,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),(R u121 Z2106 121),Z3327⟩,⟨⟨Z594,Z4144,Z594,Z594⟩,(R u32 Z1501 32),Z2416,Z3616⟩,⟨Z899,(R u106 Z1756 106),Z2791,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3896,(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,Z1809,Z2840⟩,⟨⟨Z178,Z3997,Z178,Z178⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R u110 Z3187 110)⟩,⟨⟨(R u106 Z492 106),Z4087,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1339 u122 122),(R (R Z2220 u108 108) u123 123),Z3443⟩,⟨⟨Z671,Z4164,Z671,Z671⟩,(R Z1552 u96 96),Z2541,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3917,(R u1 Z44 1),(R u1 Z44 1)⟩,Z983,Z1848,Z2887⟩,⟨⟨Z286,Z4017,Z286,Z286⟩,(R u85 Z1170 85),Z2042,Z3247⟩,⟨⟨Z520,Z4105,Z520,Z520⟩,Z1422,(R u110 Z2359 110),Z3517⟩,⟨(R (R u79 Z771 79) u80 80),(R Z1601 u96 96),(R (R Z2619 u52 52) u59 59),Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3936,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1029,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z386,Z4036,Z386,Z386⟩,Z1218,Z2058,(R Z3312 u96 96)⟩,⟨⟨(R u79 Z550 79),Z4132,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u21 Z1467 21),Z2388,Z3574⟩,⟨(R u21 (R u1 Z836 1) 21),Z1724,(R u101 (R u85 Z2746 85) 101),Z3820⟩⟩,⟨⟨⟨Z150,Z3955,Z150,Z150⟩,(R u85 Z1069 85),Z1958,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z446 65),Z4055,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1274 121),(R u106 Z2152 106),Z3337⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4148,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u32 Z1512 32),(R u79 Z2421 79),Z3632⟩,⟨Z908,Z1765,Z2798,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,Z1814,Z2851⟩,⟨⟨Z182,Z4002,Z182,Z182⟩,(R u21 Z1133 21),Z2009,(R Z3206 u122 122)⟩,⟨⟨(R u106 Z498 106),Z4091,(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2287 37),Z3489⟩,⟨Z703,(R u32 Z1558 32),(R (R Z2565 u52 52) u58 58),Z3703⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3922,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,(R Z1866 u108 108),Z2899⟩,⟨⟨Z290,Z4022,Z290,Z290⟩,Z1189,Z2046,(R Z3260 u123 123)⟩,⟨⟨Z532,Z4110,Z532,Z532⟩,Z1429,(R u110 (R u106 Z2367 106) 110),Z3524⟩,⟨(R (R u79 Z775 79) u80 80),(R u32 (R u16 Z1620 16) 32),(R (R Z2641 u116 116) u123 123),Z3776⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3941,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1039 u116 116),(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨⟨Z402,Z4041,Z402,Z402⟩,Z1227,(R u57 Z2076 57),Z3317⟩,⟨⟨(R u79 Z556 79),Z4136,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u85 Z1482 85),(R Z2404 u15 15),Z3579⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1737 u42 42),Z2766,Z3827⟩⟩,⟨⟨⟨Z157,Z3960,Z157,Z157⟩,(R u21 Z1078 21),(R u37 Z1969 37),(R u121 Z3132 121)⟩,⟨⟨Z455,Z4059,Z455,Z455⟩,Z1288,Z2183,Z3357⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4152,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1517,(R u79 Z2427 79),Z3645⟩,⟨Z924,Z1774,Z2811,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3906,(R u65 Z32 65),(R u65 Z32 65)⟩,Z967,Z1819,Z2858⟩,⟨⟨Z186,Z4009,Z186,Z186⟩,Z1154,Z2023,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z502,Z4096,Z502,Z502⟩,Z1372,(R u110 (R u101 Z2307 101) 110),Z3501⟩,⟨(R u110 Z717 110),Z1571,(R (R Z2591 u116 116) u122 122),Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3927,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1010 u28 28),(R (R Z1870 u108 108) u116 116),(R Z2908 u116 116)⟩,⟨⟨(R u79 Z334 79),Z4027,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1197 32),Z2050,Z3292⟩,⟨⟨Z541,Z4124,Z541,Z541⟩,Z1436,(R u110 (R u106 Z2372 106) 110),Z3546⟩,⟨(R u16 Z790 16),(R u37 (R u1 Z1672 1) 37),(R Z2646 u123 123),Z3784⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3945,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u110 (R u101 Z1933 101) 110),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z406,Z4045,Z406,Z406⟩,(R u57 Z1239 57),(R u121 (R u106 Z2093 106) 121),Z3322⟩,⟨⟨Z565,Z4140,Z565,Z565⟩,(R u85 Z1490 85),(R u79 Z2412 79),Z3602⟩,⟨Z894,(R u106 Z1752 106),Z2771,Z3831⟩⟩,⟨⟨⟨Z162,Z3984,Z162,Z162⟩,Z1102,(R u37 Z1974 37),(R u121 Z3150 121)⟩,⟨⟨Z471,Z4063,Z471,Z471⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3412⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4156 u60 60),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1532,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3656⟩,⟨Z928,Z1787,Z2815,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3885,(R u1 Z11 1),(R u1 Z11 1)⟩,Z936,Z1800,Z2837⟩,⟨⟨Z175,Z3991,Z175,Z175⟩,(R u85 Z1107 85),(R u101 Z1988 101),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z488,Z4084,Z488,Z488⟩,(R Z1336 u122 122),Z2214,Z3433⟩,⟨⟨(R u79 Z656 79),Z4161,(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z1548 u96 96),(R u57 Z2490 57),Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3914,(R u1 Z38 1),(R u1 Z38 1)⟩,Z980,(R (R Z1843 u44 44) u52 52),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z264,Z4014,Z264,Z264⟩,(R u85 Z1166 85),Z2031,Z3241⟩,⟨⟨Z512,Z4101,Z512,Z512⟩,(R Z1391 u123 123),(R u101 Z2317 101),Z3512⟩,⟨(R u79 Z766 79),Z1597,(R (R Z2615 u52 52) u59 59),Z3758⟩⟩,⟨⟨⟨Z88,Z3933,Z88,Z88⟩,Z1017,(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z346 79),Z4032,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1205,Z2055,Z3301⟩,⟨⟨Z546,Z4129,Z546,Z546⟩,(R Z1446 u96 96),Z2383,Z3569⟩,⟨(R u32 (R u16 Z796 16) 32),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z3792⟩⟩,⟨⟨⟨Z139,Z3952,Z139,Z139⟩,(R u85 Z1065 85),(R u110 (R u101 Z1939 101) 110),Z3105⟩,⟨⟨(R u65 Z437 65),Z4051,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1265 121),(R u121 Z2109 121),Z3328⟩,⟨⟨Z599,(R Z4145 u60 60),Z599,Z599⟩,(R u32 Z1504 32),(R u79 Z2417 79),Z3617⟩,⟨Z901,Z1757,Z2792,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3898,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,Z1810,Z2841⟩,⟨⟨Z179,Z3998,Z179,Z179⟩,(R u85 Z1112 85),(R u101 Z1998 101),(R u110 Z3198 110)⟩,⟨⟨(R u106 Z495 106),Z4088,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1340 u122 122),(R (R Z2221 u108 108) u123 123),Z3447⟩,⟨⟨(R u16 Z672 16),(R Z4165 u60 60),(R u16 Z672 16),(R u16 Z672 16)⟩,Z1553,Z2560,Z3680⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3918,(R u1 Z45 1),(R u1 Z45 1)⟩,Z984,Z1851,Z2888⟩,⟨⟨Z287,Z4018,Z287,Z287⟩,(R u85 Z1171 85),Z2043,Z3252⟩,⟨⟨Z521,Z4106,Z521,Z521⟩,Z1423,(R u110 (R u106 Z2361 106) 110),Z3519⟩,⟨(R (R u79 Z772 79) u80 80),(R u32 Z1608 32),(R Z2620 u59 59),Z3763⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3937 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1036,(R u101 Z1898 101),(R u121 Z2939 121)⟩,⟨⟨Z391,Z4037,Z391,Z391⟩,Z1220,Z2060,(R Z3313 u96 96)⟩,⟨⟨(R u79 Z551 79),Z4133,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1470,Z2390,Z3575⟩,⟨(R u21 (R u1 Z842 1) 21),Z1725,Z2753,Z3823⟩⟩,⟨⟨⟨Z151,Z3957,Z151,Z151⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z447 65),Z4056,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1277 121),(R u110 (R u106 Z2161 106) 110),Z3339⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4149,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u32 Z1513 32),(R u79 Z2424 79),Z3635⟩,⟨Z921,Z1770,Z2803,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,Z957,Z1815,Z2852⟩,⟨⟨Z183,Z4004,Z183,Z183⟩,(R u21 Z1140 21),Z2011,Z3211⟩,⟨⟨Z499,Z4092,Z499,Z499⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2291 37),Z3491⟩,⟨(R u110 Z706 110),(R u32 Z1560 32),(R (R Z2567 u52 52) u58 58),Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3923,(R u65 Z65 65),(R u65 Z65 65)⟩,Z990,(R Z1867 u116 116),Z2900⟩,⟨⟨(R Z298 u69 69),Z4024,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1191 32),Z2047,(R Z3262 u123 123)⟩,⟨⟨(R Z533 u15 15),(R Z4111 u60 60),(R Z533 u15 15),(R Z533 u15 15)⟩,Z1430,(R u110 (R u106 Z2368 106) 110),Z3525⟩,⟨(R u79 Z776 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2642 u116 116) u123 123),Z3778⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3942,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1040 u116 116),(R u37 Z1908 37),(R u121 Z2943 121)⟩,⟨⟨(R Z403 u80 80),Z4042,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1230 u96 96),(R u57 Z2080 57),Z3318⟩,⟨⟨(R u79 Z557 79),Z4137,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u85 Z1484 85),(R Z2406 u15 15),Z3589⟩,⟨(R u85 (R u65 Z873 65) 85),(R u106 Z1749 106),Z2767,Z3828⟩⟩,⟨⟨⟨Z158,Z3981,Z158,Z158⟩,(R u21 Z1080 21),(R u37 Z1970 37),(R u121 Z3137 121)⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,Z1293,Z2185,Z3359⟩,⟨⟨Z618,Z4153,Z618,Z618⟩,Z1518,(R u79 Z2428 79),Z3652⟩,⟨Z925,Z1775,Z2812,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,Z1822,Z2859⟩,⟨⟨Z187,Z4010,Z187,Z187⟩,(R u85 Z1156 85),Z2025,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u106 Z503 106),(R Z4097 u60 60),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1373,(R u110 (R u101 Z2310 101) 110),Z3505⟩,⟨(R Z718 u80 80),(R u79 Z1591 79),(R Z2592 u122 122),Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3928,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1878 37),(R Z2910 u116 116)⟩,⟨⟨(R u79 Z335 79),Z4028,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u32 Z1199 32),Z2051,Z3293⟩,⟨⟨Z542,Z4125,Z542,Z542⟩,Z1440,(R u110 (R u106 Z2373 106) 110),Z3563⟩,⟨(R u32 (R u16 Z791 16) 32),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z3786⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3947,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z408 1),Z4046,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),(R u121 (R u106 Z2096 106) 121),Z3323⟩,⟨⟨(R u16 Z566 16),Z4141,(R u16 Z566 16),(R u16 Z566 16)⟩,(R u85 Z1493 85),Z2413,Z3613⟩,⟨Z896,(R u106 Z1753 106),Z2776,Z3832⟩⟩,⟨⟨⟨Z163,Z3985,Z163,Z163⟩,(R u85 Z1103 85),Z1983,Z3155⟩,⟨⟨Z473,Z4064,Z473,Z473⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3418⟩,⟨⟨(R u79 Z645 79),(R Z4157 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1533,(R u110 Z2464 110),Z3658⟩,⟨Z929,Z1796,Z2823,Z3881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
