import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2755836 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 3285391) (lf 141841429446662) (lf 141841429446662)) (lf 7315365933) (lf 972891882211819656) (lf 13429720636300764741676)) (node (node (lf 918828891648401540) (lf 12215148598) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550824083) (lf 114912858284177) (lf 16980599003)) (node (node (lf 990879889489084556) (lf 16644489270) (lf 990879889489084556) (lf 990879889489084556)) (lf 139101174472891) (lf 16846119067) (lf 3490073)) (node (node (lf 56628540137479) (lf 15772467302) (lf 56628540137479) (lf 56628540137479)) (lf 581699) (lf 1013431976446263456) (lf 3375433))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 1679437) (lf 13503584176538450182222)) (node (node (lf 10035389090457605750796) (lf 1925155) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1396149973036711958) (lf 712787) (lf 139105000063196)) (node (node (lf 999903581619568790) (lf 13423370312) (lf 999903581619568790) (lf 999903581619568790)) (lf 35738356244535) (lf 139103322218653) (lf 3506473)) (node (lf 8486322024707295297670) (lf 125907840311429) (lf 13134550210374361710628) (lf 3342673))) (node (node (node (lf 11208417415) (lf 109960827043856) (lf 11208417415) (lf 11208417415)) (lf 26941189333009) (lf 14832738445) (lf 15973843152)) (node (node (lf 14161207443) (lf 123156577386536) (lf 14161207443) (lf 14161207443)) (lf 136901614297269) (lf 122610110882003) (lf 140204511576254)) (node (node (lf 303139) (lf 17047249022) (lf 303139) (lf 303139)) (lf 140200686117039) (lf 140202833862875) (lf 3309875)) (node (lf 92919941079177) (lf 118211393167559) (lf 13208364209916567371846) (lf 3211615))) (node (node (node (lf 110512261111943) (lf 1278019) (lf 110512261111943) (lf 110512261111943)) (lf 11879686313) (lf 13893165199) (lf 1859795)) (node (node (lf 118209782145159) (lf 15436513382) (lf 118209782145159) (lf 118209782145159)) (lf 94905178124558541550665754) (lf 123159866687688) (lf 3547567)) (node (node (lf 125905424130181) (lf 138552827412566) (lf 125905424130181) (lf 125905424130181)) (lf 175926223028272) (lf 53332690051153) (lf 3277119)) (node (lf 1417379) (lf 57729259987013) (lf 57731273498665) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (lf 12684992677) (lf 745551) (lf 15906676909)) (node (node (lf 1216014783430647814) (lf 1335363) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 103916265447589) (lf 123709085556937) (lf 16846119099)) (node (node (lf 990895282853224588) (lf 13087801408) (lf 990895282853224588) (lf 990895282853224588)) (lf 106115557138605) (lf 68725987057755) (lf 3277083)) (node (node (lf 100617059377319) (lf 2031723) (lf 100617059377319) (lf 100617059377319)) (lf 1630403) (lf 106993846205060452603936802) (lf 3490121))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 6241755205) (lf 16040911055)) (node (node (lf 114909770817679) (lf 2031779) (lf 114909770817679) (lf 114909770817679)) (lf 101717107957927) (lf 14430134419) (lf 139104060407996)) (node (node (lf 10805813393) (lf 15033983072) (lf 10805813393) (lf 10805813393)) (lf 69823350956079) (lf 1826911) (lf 3244331)) (node (lf 57727112241189) (lf 1630279) (lf 129757741858980) (lf 3473749))) (node (node (node (lf 1122313) (lf 126453501706256) (lf 1122313) (lf 1122313)) (lf 35737416605713) (lf 5436465223) (lf 15973613744)) (node (node (lf 1237015) (lf 15771959336) (lf 1237015) (lf 1237015)) (lf 136902151184565) (lf 119311441649815) (lf 3187075)) (node (node (lf 1351843) (lf 126457259802696) (lf 1351843) (lf 1351843)) (lf 17114325179) (lf 15101321431) (lf 3473719)) (node (lf 828759099802173604) (lf 118210990497927) (lf 13208364209916567142438) (lf 3375457))) (node (node (node (lf 110512261177481) (lf 15033663584) (lf 110512261177481) (lf 110512261177481)) (lf 12953460905) (lf 1712209) (lf 2040024)) (node (node (lf 18925174811) (lf 16912908412) (lf 18925174811) (lf 18925174811)) (lf 12819325083) (lf 1794139) (lf 3244301)) (node (node (lf 6641602578041397330052) (lf 15033262176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691389105) (lf 1585320401457348688) (lf 3440961)) (node (lf 1532079) (lf 12101424440460528091144) (lf 1621353597059530792) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 1679555) (lf 139104127590605)) (node (node (lf 113811198713999) (lf 14362001443) (lf 113811198713999) (lf 113811198713999)) (lf 103366241173668) (lf 123709085556881) (lf 1711436586065690716)) (node (node (lf 10805764239) (lf 125357211287616) (lf 10805764239) (lf 10805764239)) (lf 139101174472877) (lf 68725987057741) (lf 3227941)) (node (node (lf 127005875314855) (lf 17046683755) (lf 127005875314855) (lf 127005875314855)) (lf 5167980613) (lf 59930162520133) (lf 3244363))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 100344827939109294114897932) (lf 16040714415)) (node (node (lf 6493974569610265067656) (lf 17046986878) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 105015642742935) (lf 186923151409220) (lf 1720444884832075870)) (node (node (lf 15100813457) (lf 15436636262) (lf 15100813457) (lf 15100813457)) (lf 11732696719070832541742) (lf 69825498701911) (lf 3359023)) (node (lf 57727649128457) (lf 47833655336967) (lf 1892455) (lf 3408215))) (node (node (node (lf 40134925950983) (lf 138548129792016) (lf 40134925950983) (lf 40134925950983)) (lf 106114751783081) (lf 7449731143) (lf 1007667)) (node (node (lf 47832446984199) (lf 12215287862) (lf 47832446984199) (lf 47832446984199)) (lf 1116998273120780456) (lf 999917878962176150) (lf 3260675)) (node (node (lf 1351717) (lf 138551887888456) (lf 1351717) (lf 1351717)) (lf 17114325167) (lf 140202699612375) (lf 3391803)) (node (lf 828759099802157192) (lf 127007486173319) (lf 127008828350631) (lf 3490145))) (node (node (node (lf 147339658756109) (lf 2031772) (lf 147339658756109) (lf 147339658756109)) (lf 1466419) (lf 53331750395977) (lf 16711876792)) (node (node (lf 14698127515) (lf 13087719478) (lf 14698127515) (lf 14698127515)) (lf 9224227824150620029082) (lf 104576584825608357357961242) (lf 3490065)) (node (node (lf 30239724216359) (lf 139653010145376) (lf 30239724216359) (lf 30239724216359)) (lf 7121298999747529801888) (lf 123710025179345) (lf 3547567)) (node (lf 3288703013) (lf 114912455614661) (lf 1007723) (lf 3211625)))) (node (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 1794255) (lf 9298226494919463764140)) (node (node (lf 927837190414786694) (lf 15301640227) (lf 927837190414786694) (lf 927837190414786694)) (lf 34638307680279) (lf 14027399313) (lf 1711436585126035516)) (node (node (lf 14966546575) (lf 16644571200) (lf 14966546575) (lf 14966546575)) (lf 139100905971869) (lf 123709890977949) (lf 3375401)) (node (node (lf 127005875298439) (lf 139654889193596) (lf 127005875298439) (lf 127005875298439)) (lf 11953940561512800755778) (lf 57731139018789) (lf 3391821))) (node (node (node (lf 13355786375) (lf 92368640737296) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 14832738501) (lf 140203773255855)) (node (node (lf 7674638256168252850312) (lf 11274838056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 855785096552431766) (lf 1540282755446358086) (lf 14093884496544365527102)) (node (node (lf 123708011454621) (lf 2031811) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372719) (lf 12913153249393756520526) (lf 3309873)) (node (lf 10920940888539839889416) (lf 56630687883271) (lf 57731273252903) (lf 3539287))) (node (node (node (lf 4899282953) (lf 11275567144) (lf 4899282953) (lf 4899282953)) (lf 12953460911) (lf 16040730831) (lf 1666398938913718322)) (node (node (lf 118209782145171) (lf 13423247432) (lf 118209782145171) (lf 118209782145171)) (lf 4094124083) (lf 123709622509769) (lf 3416479)) (node (node (lf 99517413531813) (lf 126458199326806) (lf 99517413531813) (lf 99517413531813)) (lf 1441187619047702576) (lf 14967038159) (lf 3244349)) (node (lf 876591) (lf 8486466154191170060422) (lf 127008761233574) (lf 3375461))) (node (node (node (lf 112711552868493) (lf 11275624488) (lf 112711552868493) (lf 112711552868493)) (lf 12550840499) (lf 12396576851988690042896) (lf 8389615675)) (node (node (lf 103914386186381) (lf 125356540198966) (lf 103914386186381) (lf 103914386186381)) (lf 1423172670715281452) (lf 14832853147) (lf 3375385)) (node (node (lf 56628540153895) (lf 16644866148) (lf 56628540153895) (lf 56628540153895)) (lf 869299194036617376) (lf 1013431976714764496) (lf 3211591)) (node (lf 4094009381) (lf 972891882211819716) (lf 2056427) (lf 3244397))))) (node (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 972891882211803272) (lf 13429788191944845393964)) (node (node (lf 918828892453707908) (lf 12885426211) (lf 918828892453707908) (lf 918828892453707908)) (lf 6863008549520194945170) (lf 15101206735) (lf 16980598971)) (node (node (lf 990895282853224602) (lf 138550679928886) (lf 990895282853224602) (lf 990895282853224602)) (lf 103916399665309) (lf 9224371956933029675162) (lf 3522841)) (node (node (lf 88858040197222780681601030) (lf 16644882534) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 680003) (lf 1013430876934635680) (lf 3408201))) (node (node (node (lf 882795696314450053) (lf 3506557) (lf 882795696314450053) (lf 882795696314450053)) (lf 4228243471) (lf 5436448837) (lf 13503516619794991923246)) (node (node (lf 10035389090457605750792) (lf 1335403) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1396146124410372118) (lf 745555) (lf 139105000063164)) (node (node (lf 999903581619568782) (lf 14362001475) (lf 999903581619568782) (lf 999903581619568782)) (lf 69823350956091) (lf 139103053652125) (lf 3522857)) (node (lf 1384489) (lf 918844288368394372) (lf 13134568224772871192612) (lf 3375445))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (lf 35737416622097) (lf 15906480269) (lf 15973843120)) (node (node (lf 12013756563) (lf 125355600674856) (lf 12013756563) (lf 12013756563)) (lf 136902151184567) (lf 119311441748167) (lf 140203706269886)) (node (node (lf 319523) (lf 117661166649416) (lf 319523) (lf 319523)) (lf 17114341567) (lf 15101321435) (lf 3359031)) (node (lf 101716705222823) (lf 127007486189767) (lf 13208364209916567371814) (lf 3277151))) (node (node (node (lf 92918464454789) (lf 1597596) (lf 92918464454789) (lf 92918464454789)) (lf 106114751766673) (lf 16040845519) (lf 1859763)) (node (node (lf 963870385950048390) (lf 1474667) (lf 963870385950048390) (lf 963870385950048390)) (lf 12819341499) (lf 136354476007638) (lf 3383707)) (node (node (lf 99517413499013) (lf 139652339056726) (lf 99517413499013) (lf 99517413499013)) (lf 175926223011888) (lf 1585320401457348688) (lf 3350935)) (node (lf 1532077) (lf 44535120453641) (lf 57731273269289) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 11611185293) (lf 876623) (lf 16980484301)) (node (node (lf 9731956871) (lf 1597603) (lf 9731956871) (lf 9731956871)) (lf 846777897163571364) (lf 14027432137) (lf 9372081034554964132026)) (node (node (lf 10805797015) (lf 109964048269376) (lf 10805797015) (lf 10805797015)) (lf 106115557138589) (lf 8389369947) (lf 3293467)) (node (node (lf 96218610196615) (lf 2031851) (lf 96218610196615) (lf 96218610196615)) (lf 1728707) (lf 15504023779) (lf 3539273))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (lf 12819243183) (lf 7315497029) (lf 16040911023)) (node (node (lf 114908697043081) (lf 16912449571) (lf 114908697043081) (lf 114908697043081)) (lf 105015777091751) (lf 14698569875) (lf 2089087)) (node (node (lf 12953329821) (lf 15301640259) (lf 12953329821) (lf 12953329821)) (lf 69823216705591) (lf 53332690034775) (lf 3260715)) (node (lf 26940786663433) (lf 47834058006599) (lf 125909249589412) (lf 3490133))) (node (node (node (lf 1140924423) (lf 9664552976) (lf 1140924423) (lf 1140924423)) (lf 35737416572945) (lf 6376005711) (lf 15839396016)) (node (node (lf 3691175943) (lf 16644374568) (lf 3691175943) (lf 3691175943)) (lf 136901614280873) (lf 118211661586583) (lf 3195139)) (node (node (lf 1368227) (lf 13422649416) (lf 1368227) (lf 1368227)) (lf 12819292335) (lf 140202833862863) (lf 3506487)) (node (lf 792726454291169416) (lf 127007083520135) (lf 13208364209366475784230) (lf 3408225))) (node (node (node (lf 756683911430455428) (lf 15302099044) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879653521) (lf 53331750412361) (lf 2039992)) (node (node (lf 18925436955) (lf 17047126142) (lf 18925436955) (lf 18925436955)) (lf 16845889723) (lf 6376104027) (lf 3244303)) (node (node (lf 8412490009117514285188) (lf 15772418144) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691389089) (lf 193520556818512) (lf 3473729)) (node (lf 1925295) (lf 12101532526851584983048) (lf 893035) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 8707709976289488437388) (lf 1794253) (lf 139104127590573)) (node (node (lf 11745222791) (lf 14362632278) (lf 11745222791) (lf 11745222791)) (lf 103366442524836) (lf 14027432081) (lf 1711436586065690684)) (node (node (lf 12819112087) (lf 126456722931776) (lf 12819112087) (lf 12819112087)) (lf 139101174472861) (lf 8389369933) (lf 3309861)) (node (node (lf 127004935774343) (lf 17047576702) (lf 127004935774343) (lf 127004935774343)) (lf 55530505183301) (lf 55531981545509) (lf 3260747))) (node (node (node (lf 9597689991) (lf 10470162448) (lf 9597689991) (lf 9597689991)) (lf 11745419407) (lf 14027432133) (lf 140203773452495)) (node (node (lf 7674566190327676371080) (lf 12080971816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 855785096552530086) (lf 1761367) (lf 1720444884832075838)) (node (node (lf 15101075617) (lf 876611) (lf 15101075617) (lf 15101075617)) (lf 106115691405495) (lf 69825498701903) (lf 3178801)) (node (lf 10920688686960707141640) (lf 56629748359175) (lf 57731273482279) (lf 3424599))) (node (node (node (lf 2751602697) (lf 139647641436176) (lf 2751602697) (lf 2751602697)) (lf 97318524493969) (lf 7449862223) (lf 811091)) (node (node (lf 1252047979033059334) (lf 12886376512) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 1116998273120764072) (lf 972895731106496662) (lf 3293443)) (node (node (lf 55528357437477) (lf 139651399532616) (lf 55528357437477) (lf 55528357437477)) (lf 9371810785588751548590) (lf 14967070935) (lf 3440955)) (node (lf 385069) (lf 127008023044231) (lf 131407143297191) (lf 3514795))) (node (node (node (lf 86321394720901) (lf 16912711804) (lf 86321394720901) (lf 86321394720901)) (lf 3959873587) (lf 44535388905489) (lf 2056315)) (node (node (lf 120407060603027) (lf 109963377180726) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 14967087323) (lf 3522833)) (node (node (lf 25841275035655) (lf 126459138850916) (lf 25841275035655) (lf 25841275035655)) (lf 869299194305118384) (lf 123709890961617) (lf 3178821)) (node (lf 4094042157) (lf 119310502125765) (lf 1941739) (lf 3228009)))) (node (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 1925327) (lf 1957999)) (node (node (lf 1187857) (lf 15302156388) (lf 1187857) (lf 1187857)) (lf 30239992635415) (lf 15101206673) (lf 139105067180253)) (node (node (lf 12819030159) (lf 138551351017536) (lf 12819030159) (lf 12819030159)) (lf 139100905906333) (lf 139103053766813) (lf 3408169)) (node (lf 6715398561535624495238) (lf 125907840344261) (lf 59930162274341) (lf 3178833))) (node (node (node (lf 10134610055) (lf 12080775184) (lf 10134610055) (lf 10134610055)) (lf 8781505959783715618958) (lf 15906480325) (lf 9372022478413690945710)) (node (node (lf 7674638256168252833928) (lf 13087604776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 855784546461073558) (lf 1540282755446358038) (lf 140204578824415)) (node (node (lf 123708011454609) (lf 16912449603) (lf 123708011454609) (lf 123708011454609)) (lf 12953575607) (lf 12913288357932669026382) (lf 3326257)) (node (lf 10920940892388331929608) (lf 98530627489893313900199942) (lf 61029808365639) (lf 3359067))) (node (node (node (lf 9740205152083120300038) (lf 1474716) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879702673) (lf 14027448463) (lf 2056419)) (node (node (lf 12282159239) (lf 14362771542) (lf 12282159239) (lf 12282159239)) (lf 8254890043) (lf 136904298930391) (lf 3449251)) (node (node (lf 125905692598437) (lf 14362173526) (lf 125905692598437) (lf 125905692598437)) (lf 1441187619047702576) (lf 17114587351) (lf 3277117)) (node (lf 876603) (lf 8486466157489704943750) (lf 130857387475110) (lf 3391845))) (node (node (node (lf 95118293049477) (lf 1474595) (lf 95118293049477) (lf 95118293049477)) (lf 12148170899) (lf 12396644407632502292496) (lf 8523833435)) (node (node (lf 121506572230797) (lf 126456051843126) (lf 121506572230797) (lf 121506572230797)) (lf 1423205656064114732) (lf 14967070931) (lf 3408153)) (node (node (lf 56627600613383) (lf 138553766936676) (lf 56627600613383) (lf 56627600613383)) (lf 869298094524989600) (lf 8302034753247350751392) (lf 3227975)) (node (lf 3020201997) (lf 7969930299079227113608) (lf 1941613) (lf 3309933))))) (node (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 647245) (lf 16980484325)) (node (node (lf 1171471) (lf 12886237248) (lf 1171471) (lf 1171471)) (lf 103916265447603) (lf 123709085573265) (lf 17114816731)) (node (node (lf 8117414157133615939724) (lf 139650191573046) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021045) (lf 1810525) (lf 3162395)) (node (node (lf 88859811084653856798556166) (lf 138553901154406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 811075) (lf 1859683) (lf 3424585))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 6241787981) (lf 13503584176538449985582)) (node (node (lf 10035389090457605734408) (lf 1925283) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1396149973036613654) (lf 6107619411) (lf 139104999932092)) (node (node (lf 999903581619536014) (lf 14362894422) (lf 999903581619536014) (lf 999903581619536014)) (lf 35738356211759) (lf 1135030266232520908) (lf 3162411)) (node (lf 26940786663461) (lf 1026930679425286276) (lf 13134568226422339960868) (lf 3391829))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 35737416605737) (lf 8707854109071898083468) (lf 130857723101360)) (node (node (lf 14161240211) (lf 126455112319016) (lf 14161240211) (lf 14161240211)) (lf 136901614297257) (lf 122610110881991) (lf 1148555359906676926)) (node (node (lf 417827) (lf 123158724870216) (lf 417827) (lf 417827)) (lf 12819325111) (lf 123710025162959) (lf 3408183)) (node (lf 101716168335497) (lf 113812943986823) (lf 108202919607636519910162470) (lf 3318163))) (node (node (node (lf 110510650499205) (lf 13423050824) (lf 110510650499205) (lf 110510650499205)) (lf 12953460909) (lf 16040714383) (lf 1728691)) (node (node (lf 188425) (lf 1925300) (lf 188425) (lf 188425)) (lf 16845873339) (lf 136354006221000) (lf 3178761)) (node (node (lf 125906229502117) (lf 125359358771296) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421881) (lf 1585320401457348688) (lf 3375425)) (node (lf 1925293) (lf 57729796874309) (lf 57731139051561) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 12175328519692063703106) (lf 16980484269)) (node (node (lf 11745239183) (lf 13422362659) (lf 11745239183) (lf 11745239183)) (lf 103366442524850) (lf 114912724066449) (lf 2072701)) (node (node (lf 10805797007) (lf 117660629778496) (lf 10805797007) (lf 10805797007)) (lf 139101174472885) (lf 6510321741) (lf 3326235)) (node (node (lf 127005338443943) (lf 16912449643) (lf 127005338443943) (lf 127005338443943)) (lf 1859779) (lf 8634112179769926238370) (lf 3162443))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (lf 11879702671) (lf 5167947789) (lf 17114718415)) (node (node (lf 114910844559501) (lf 16912769148) (lf 114910844559501) (lf 114910844559501)) (lf 101717107859607) (lf 981902380672499858) (lf 69827243532351)) (node (node (lf 15100813469) (lf 15302418532) (lf 15100813469) (lf 15100813469)) (lf 69823216672815) (lf 69825498701915) (lf 3309867)) (node (lf 57727649128487) (lf 56630151028807) (lf 1062975421309026468) (lf 3539285))) (node (node (node (lf 2751537159) (lf 15771762704) (lf 2751537159) (lf 2751537159)) (lf 11215841098488869093392) (lf 7449747535) (lf 1007715)) (node (node (lf 5838659591) (lf 138549740404776) (lf 5838659591) (lf 5838659591)) (lf 136902151184553) (lf 122609976533143) (lf 3227907)) (node (node (lf 1466531) (lf 15772221512) (lf 1466531) (lf 1466531)) (lf 140200551833775) (lf 15101321423) (lf 3522871)) (node (lf 828755251310133384) (lf 127008023109831) (lf 131407143526599) (lf 3440993))) (node (node (node (lf 900799099506311300) (lf 15436316774) (lf 900799099506311300) (lf 900799099506311300)) (lf 12953460881) (lf 44535523123217) (lf 16711876792)) (node (node (lf 10537361555) (lf 105565330604086) (lf 10537361555) (lf 10537361555)) (lf 12550824091) (lf 6376087635) (lf 3293455)) (node (node (lf 8412526040113556504708) (lf 16644833376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557171377) (lf 193520556802128) (lf 3506497)) (node (lf 1053944579064430754) (lf 12101532530700077023240) (lf 909419) (lf 3506535)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 1925325) (lf 130307497500845)) (node (node (lf 13892706439) (lf 15033172003) (lf 13892706439) (lf 13892706439)) (lf 1499191) (lf 15101206729) (lf 1711436586065559612)) (node (node (lf 12819062935) (lf 12885778496) (lf 12819062935) (lf 12819062935)) (lf 103915996946589) (lf 12839492374438441861196) (lf 3326245)) (node (node (lf 100617059360903) (lf 16913465468) (lf 100617059360903) (lf 100617059360903)) (lf 6778593349) (lf 59930430971973) (lf 3293515))) (node (node (node (lf 10134560903) (lf 9663963152) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 14832771277) (lf 140203773452463)) (node (node (lf 7674638247921714299016) (lf 100066832859176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 855785096552530070) (lf 52232641470535) (lf 1720444884831944766)) (node (node (lf 106113677893777) (lf 1597547) (lf 106113677893777) (lf 106113677893777)) (lf 12953575611) (lf 69825364451415) (lf 3211569)) (node (lf 10920940892388331929636) (lf 56630687948871) (lf 61029942616135) (lf 3473751))) (node (node (node (lf 4899086345) (lf 1277987) (lf 4899086345) (lf 4899086345)) (lf 11879702697) (lf 14027448519) (lf 811059)) (node (node (lf 12282159251) (lf 1474627) (lf 12282159251) (lf 12282159251)) (lf 1531963) (lf 999917878962077846) (lf 3326211)) (node (node (lf 1315075283132653602) (lf 123159664394326) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 1581121) (lf 17114587355) (lf 3522875)) (node (lf 483373) (lf 7896134315035445444742) (lf 130857387704518) (lf 3539297))) (node (node (node (lf 95118293082253) (lf 17046929534) (lf 95118293082253) (lf 95118293082253)) (lf 1378133375436873762) (lf 53331750395921) (lf 8523849851)) (node (node (lf 981886983818403986) (lf 117659958689846) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311931) (lf 14832853203) (lf 3227927)) (node (node (lf 56628003282983) (lf 15301697636) (lf 56628003282983) (lf 56628003282983)) (lf 869299194305118368) (lf 123709890961569) (lf 3227973)) (node (lf 3288702989) (lf 119311039013063) (lf 1958123) (lf 3309929)))) (node (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 1794243) (lf 69826438291535)) (node (node (lf 44533509398537) (lf 15435874339) (lf 44533509398537) (lf 44533509398537)) (lf 34638307581975) (lf 8265082710607389065360) (lf 139105067180221)) (node (node (lf 855771900466610318) (lf 139650862661696) (lf 855771900466610318) (lf 855771900466610318)) (lf 9298023808194401632412) (lf 139103322218701) (lf 3424553)) (node (lf 8486285992611741450374) (lf 112713432342661) (lf 13134568226422340206660) (lf 3211601))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 13758931085) (lf 16040960209)) (node (node (lf 10403111059) (lf 109962437656616) (lf 10403111059) (lf 10403111059)) (lf 106115288719541) (lf 1540278906820018198) (lf 140204511707358)) (node (node (lf 1008911880453062800) (lf 16913031292) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 140200686117047) (lf 12913288357382577635406) (lf 3227955)) (node (lf 10920940892388331913224) (lf 98531217785703672605851654) (lf 61029808365607) (lf 3391835))) (node (node (node (lf 92918464454791) (lf 12215091254) (lf 92918464454791) (lf 92918464454791)) (lf 106114751766697) (lf 14966972615) (lf 2056403)) (node (node (lf 14429642887) (lf 15033860192) (lf 14429642887) (lf 14429642887)) (lf 4228341811) (lf 136903762043081) (lf 3482023)) (node (node (lf 99517145063557) (lf 15772336214) (lf 99517145063557) (lf 99517145063557)) (lf 175926223028284) (lf 17114587343) (lf 3309885)) (node (lf 10994736881380318609442) (lf 1646665) (lf 1071983720075411622) (lf 3424613))) (node (node (node (lf 112710479093893) (lf 1474723) (lf 112710479093893) (lf 112710479093893)) (lf 12550856883) (lf 123709085573321) (lf 8523833403)) (node (node (lf 121508719730829) (lf 12214689846) (lf 121508719730829) (lf 121508719730829)) (lf 106115557187765) (lf 16846151899) (lf 3424537)) (node (node (lf 30239724199943) (lf 139653278580836) (lf 30239724199943) (lf 30239724199943)) (lf 1597507) (lf 1013431976714764448) (lf 3293511)) (node (lf 7315234853) (lf 936859236700815496) (lf 68726792429645) (lf 3342701))))) (node (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 745549) (lf 15906676941)) (node (node (lf 25839664226311) (lf 548899) (lf 25839664226311) (lf 25839664226311)) (lf 101716973740197) (lf 14027448465) (lf 17114816699)) (node (node (lf 990895282651873420) (lf 12885450816) (lf 990895282651873420) (lf 990895282651873420)) (lf 139100906021021) (lf 6510321755) (lf 3244315)) (node (node (lf 88859811120685952352403462) (lf 139653412798566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1614019) (lf 6913040483) (lf 3457353))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (lf 91277957943850287122137102) (lf 7315529805) (lf 17114718439)) (node (node (lf 114908697059469) (lf 2031651) (lf 114908697059469) (lf 114908697059469)) (lf 11437260579116744491030) (lf 14698602707) (lf 1139548160517701820)) (node (node (lf 999903581216882830) (lf 15033172035) (lf 999903581216882830) (lf 999903581216882830)) (lf 69823350956087) (lf 1008927827197264028) (lf 3195179)) (node (lf 22542605918217) (lf 1026932878448541828) (lf 129757741859012) (lf 3424597))) (node (node (node (lf 7305658333200028598407) (lf 125353990062096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941055115281) (lf 1695823) (lf 130857723101360)) (node (node (lf 945853788618670227) (lf 11275165736) (lf 945853788618670227) (lf 945853788618670227)) (lf 106115288703145) (lf 122610110881943) (lf 3162371)) (node (node (lf 811043) (lf 125357748158536) (lf 811043) (lf 811043)) (lf 140200551866551) (lf 140202833862871) (lf 3424567)) (node (lf 101716705222821) (lf 127008023060679) (lf 13208337187768711561254) (lf 3342687))) (node (node (node (lf 110512261111941) (lf 14362574934) (lf 110512261111941) (lf 110512261111941)) (lf 11879686289) (lf 8781650092566125265038) (lf 137454121795762)) (node (node (lf 18790662152) (lf 2031796) (lf 18790662152) (lf 18790662152)) (lf 12819325107) (lf 136354476007624) (lf 3178765)) (node (node (lf 125906229436549) (lf 126458870415456) (lf 125906229436549) (lf 125906229436549)) (lf 106115691421873) (lf 193520556818524) (lf 3408193)) (node (lf 1433763) (lf 12101532530700077023300) (lf 1621353597059760200) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 1695949) (lf 15906480301)) (node (node (lf 13892722831) (lf 13423108168) (lf 13892722831) (lf 13892722831)) (lf 101167217918116) (lf 15101206733) (lf 68726792364093)) (node (node (lf 14966595739) (lf 123158187999296) (lf 14966595739) (lf 14966595739)) (lf 106115557073053) (lf 8389402717) (lf 3178789)) (node (node (lf 100616656707719) (lf 16913358972) (lf 100616656707719) (lf 100616656707719)) (lf 1613893) (lf 1876069) (lf 3195211))) (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (lf 16040468655) (lf 7315628109) (lf 17114718383)) (node (node (lf 97317584773257) (lf 17046683683) (lf 97317584773257) (lf 97317584773257)) (lf 105015642841255) (lf 761925) (lf 69826438225983)) (node (node (lf 12953329809) (lf 15435874371) (lf 12953329809) (lf 12953329809)) (lf 11732696719620923932718) (lf 53332690001999) (lf 3326251)) (node (lf 57727112241161) (lf 56630687899719) (lf 129757741613220) (lf 3359063))) (node (node (node (lf 4899020807) (lf 16644177936) (lf 4899020807) (lf 4899020807)) (lf 11215908654132681342992) (lf 6375989319) (lf 1007699)) (node (node (lf 5838921751) (lf 139649252048936) (lf 5838921751) (lf 5838921751)) (lf 864792845495992488) (lf 999917878962176198) (lf 3252619)) (node (node (lf 1859747) (lf 16644636744) (lf 1859747) (lf 1859747)) (lf 17114325175) (lf 17114603743) (lf 3359035)) (node (lf 828759099802173576) (lf 118211393151111) (lf 131407143526567) (lf 3473761))) (node (node (node (lf 900812293645844612) (lf 1278059) (lf 900812293645844612) (lf 900812293645844612)) (lf 7084346957107568115856) (lf 53331750412305) (lf 16711876792)) (node (node (lf 12550643867) (lf 12214362166) (lf 12550643867) (lf 12550643867)) (lf 16845856923) (lf 8255168603) (lf 3440913)) (node (node (lf 1368103) (lf 138553498501216) (lf 1368103) (lf 1368103)) (lf 106115557105825) (lf 123710025212121) (lf 3522881)) (node (lf 1417261) (lf 12101532530700077006856) (lf 876643) (lf 3539303)))) (node (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (lf 3288719399) (lf 1695939) (lf 139104127393965)) (node (node (lf 13892968591) (lf 15033720928) (lf 13892968591) (lf 13892968591)) (lf 34638307680295) (lf 123709085524113) (lf 14020088513050138345532)) (node (node (lf 12819062927) (lf 15772155968) (lf 12819062927) (lf 12819062927)) (lf 139100905971885) (lf 139103322218715) (lf 3309863)) (node (node (lf 127005875364007) (lf 17047683198) (lf 127005875364007) (lf 127005875364007)) (lf 6778626117) (lf 59930430971941) (lf 3342667))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (lf 12819226767) (lf 15906513101) (lf 131407143362735)) (node (node (lf 7674638256168252850316) (lf 105564391079976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 828762948696850582) (lf 52232641372183) (lf 1720444884026638398)) (node (node (lf 123705863938193) (lf 2031683) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117051) (lf 69825364418639) (lf 3244337)) (node (lf 89464347790445215167578120) (lf 56630151012359) (lf 61029942616103) (lf 3490135))) (node (node (node (lf 40134926016521) (lf 1335452) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783057) (lf 14966989007) (lf 679987)) (node (node (lf 14429642899) (lf 1597620) (lf 14429642899) (lf 14429642899)) (lf 4228358203) (lf 999917328870719638) (lf 3350935)) (node (node (lf 1315106069726666786) (lf 125358687682646) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 35738356260913) (lf 140202699579599) (lf 3178813)) (node (lf 483375) (lf 8486430125394151096454) (lf 130857387704486) (lf 3342691))) (node (node (node (lf 112710479126669) (lf 11274616867) (lf 112710479126669) (lf 112710479126669)) (lf 12282405043) (lf 53331750363153) (lf 8389615707)) (node (node (lf 103914654638235) (lf 123157516910646) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311917) (lf 16846135515) (lf 3277079)) (node (node (lf 30239321546759) (lf 15772450916) (lf 30239321546759) (lf 30239321546759)) (lf 869299194305052832) (lf 123709622460577) (lf 3293509)) (node (lf 7315267629) (lf 119311039013061) (lf 1925347) (lf 3178861)))) (node (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (lf 3154436111) (lf 1053962173398220994) (lf 69826438291503)) (node (node (lf 10035244958226898321416) (lf 15436374118) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1396149973036711974) (lf 1728595) (lf 139104127525053)) (node (node (lf 999887088542466190) (lf 13422362691) (lf 999887088542466190) (lf 999887088542466190)) (lf 1564735) (lf 123709890863261) (lf 3457321)) (node (lf 8486322021408760414342) (lf 125907571875973) (lf 13134568226422340206628) (lf 3244369))) (node (node (node (lf 13355835527) (lf 105562780467216) (lf 13355835527) (lf 13355835527)) (lf 35737416622121) (lf 15906611405) (lf 16040960177)) (node (node (lf 12013723795) (lf 117659019165736) (lf 12013723795) (lf 12013723795)) (lf 101717107974313) (lf 1540282755446259734) (lf 140204511707326)) (node (node (lf 1335331) (lf 17046683715) (lf 1335331) (lf 1335331)) (lf 12953575599) (lf 123710025195735) (lf 3277107)) (node (lf 101716168335525) (lf 98531217821735768159698950) (lf 61029808136231) (lf 3277149))) (node (node (node (lf 110510650499207) (lf 12886179904) (lf 110510650499207) (lf 110510650499207)) (lf 97318390276241) (lf 16040714439) (lf 2056371)) (node (node (lf 14429905047) (lf 15302295652) (lf 14429905047) (lf 14429905047)) (lf 8254906427) (lf 136904298930377) (lf 3514795)) (node (node (lf 125906229469349) (lf 16644751446) (lf 125906229469349) (lf 125906229469349)) (lf 1441187619047702576) (lf 1843297) (lf 3211583)) (node (lf 1433773) (lf 44535120453701) (lf 57731273498697) (lf 3457381))) (node (node (node (lf 112711552966797) (lf 12214255651) (lf 112711552966797) (lf 112711552966797)) (lf 12282388627) (lf 14027448521) (lf 17114833147)) (node (node (lf 846764701413228684) (lf 15772074038) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115557187741) (lf 14698569883) (lf 3473689)) (node (node (lf 56628540203047) (lf 15435915366) (lf 56628540203047) (lf 56628540203047)) (lf 565315) (lf 1013431976714698912) (lf 3342663)) (node (lf 4094009357) (lf 972888033719779464) (lf 68726792429613) (lf 3211631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e24cdc3af0971 0x1f324cec3b50a5e 0x268637e899f9026 0x268e0b183150525) (w 0xa4a4d2c2770569 0x19d435a49a782ba 0x26ae25084ba9353 0x26b6104820b01fd)) (q (w 0x26be348864f0961 0xcde19b834103d9 0x119a4d8c64f0d69 0x8bc2a681250086) (w 0x20743ed49b38456 0x1b8c3d784be936b 0x133a4dbc0e70df2 0x20a43d749b98aae))) (q (q (w 0xa8a4dec7811377 0x1fac3a585c70caa 0x1ed43db86dd0dbe 0xebc2f18179097e) (w 0x26fe41487428dbb 0x207440d49c18df2 0x1a444e2c7cb1387 0x17f428889c78ace)) (q (w 0x10f421c81069393 0x273602680009397 0x1be24e7c65d0d79 0x194415049d19376) (w 0x20b43a589d38d6a 0x1ecc3db86db0dbe 0x15342a1841e93ab 0x276632b84ba93af)))) (q (q (q (w 0x209a4edc67f0d41 0x277e40c89dd9052 0x13524f0c0ed01fd 0x23aa4f1c5450782) (w 0x237a4f2c8e913b6 0x7b24f3c8e90c0a 0x17024f4c335067e 0x19fc35249eb8b0e)) (q (w 0x1ebc41487a293db 0x25b4099891893df 0x27ce40e876693e3 0x1e3a4fac62f0475) (w 0x12542bc49f7902e 0x27ee41487c893f3 0x27fe2b589fd904e 0x202637188090cb1))) (q (q (w 0x11a500c35103d9 0xd0c3604a038792 0x1fac40387b4940b 0x28261a782b8940f) (w 0xad2505c6530b41 0x20743d24a0d869e 0x169a508c7cb141f 0x27ec3d74a138c0a)) (q (w 0x28563e987d093f7 0x28344764a178eda 0x204c3d34a19923a 0x287632786b09437) (w 0x135250fc67f0d45 0xc9c35a4a218792 0x289641487649447 0xdea513c9bf0ec9))))) (q (q (q (q (w 0x1d0c14f4a2984d2 0x28b624a85829457 0x1a8a517c6050d51 0x289c1b04a318cbe) (w 0x1cb43e287949467 0x7b251ac1dd081a 0xa3251bc5f50c5e 0x9a41b94a3984f6)) (q (w 0x28f61e480149477 0x1a9251fc1590525 0xbcc3524a41861a 0x77436b872e9487) (w 0x26c64d884b88e5f 0x7b2522c3190d49 0x204437a4a478d06 0x15ac50b83608deb))) (q (q (w 0xffc21984009493 0x293610181ec9497 0x24e645489390029 0x293e291860b0d51) (w 0x29463ef88070f51 0x7b2529c3190519 0x28944134347868e 0x291252ac361144b)) (q (w 0x1f4c3d54a578cbe 0x296e165866a94b3 0x73251ec3891479 0x1aa252ec1490296) (w 0x20a43f24a5f8bf6 0x298e33d86b494c3 0x140a532c6050c81 0x14143524a678d02)))) (q (q (q (w 0x29ae28d841e94d3 0x2912396c72d03b9 0x3c408f4a6d8a42 0x29c622f863a94df) (w 0x140a539c43b0c81 0x192a079c4ab01e6 0x294a53ac60d04c2 0xf0c4a14a5384ee)) (q (w 0x7a41414a77879a 0x52c16682c90336 0x29ee513835c94f3 0x29f637187430545) (w 0x207a53fc55b12a5 0x26fc40c4a819026 0x19d41938695053e 0x2a16193829e9507))) (q (q (w 0x29ee1938a7b053d 0xd744f9c9f31035 0x1c744098768950f 0x2a2e34486669513) (w 0x2a3634a86e11049 0x188c20689f70ffd 0x20b43db89b0951f 0x1d1c3a586db0dbe)) (q (w 0x26c61938531053e 0x20b43d9c8130f65 0x288c549c4b91523 0x14c44d886510cae) (w 0x2a5640987849363 0x2a661f68a978f9a 0x70c3244a9b8ad6 0x2a7e33f86bc953b)))))) (q (q (q (q (q (w 0x20b43a3c8130e8d 0x2a8e35a829f1543 0x2a960cd82290c91 0x1ca4553c8110d99) (w 0xc5c0f64aa98002 0x2ab6409871c9557 0x1e42555c3051555 0x2a9e2068001154e)) (q (w 0x199c15a82eb0d15 0x271434a4aaf84fe 0x1e42559c56d1563 0x9dc1474ab59022) (w 0x2ae629884b8956f 0x2aee3d2881d0f05 0x2af6078851b0a05 0x7b255fc32706c1))) (q (q (w 0x29aa560c3070636 0x27f435a4a6b8a46 0x47c17483529587 0x1b5c36a4ac5824a) (w 0x1b5e13d80c68dab 0x2b1e25886530b39 0x2b2636c87a50fb6 0x8240f64acb8f06)) (q (w 0x2694147828d068a 0x9f43334acd84ee 0x199c280868a959f 0x1324265866f14f2) (w 0x1140918125017a 0x2b464dd88188997 0x1d2c569c7d30f6d 0x2b5e33986b495ab)))) (q (q (q (w 0x159a56cc27d03d9 0x2b6e3d786e30f92 0x2b7e2508add8972 0x185c0f64ae18a1e) (w 0x1a943408683083e 0x2b8e5358ac10d52 0x190a572c5fb0c81 0x11a43244ae78bf6)) (q (w 0x2bae33a869495d3 0xdd24e2c9c50ad9 0x11a45724aed8666 0x2bc61fa864895df) (w 0x2bc41ea4af389c2 0x159c50b835c95eb 0xb2c56f88da95ef 0xea4334866b098a))) (q (q (w 0x12c256fc5290a1e 0xe544854af98cae 0x181c2d34afb9222 0x2bfe25084b895fb) (w 0x13841fa8adf1549 0x52c2af8669098a 0x1a5256fc5d3008a 0x183c20f4b01950e)) (q (w 0xe24324864308aa 0x66c0f681c31607 0x1a1434382310cd6 0x2b7c35e86c30bf2) (w 0x2b7e2e980450296 0x159a582c60f0c81 0xfd45824b079562 0x19a40f684c509c2))))) (q (q (q (q (w 0x17e43428687083e 0xaac36186bf08ba 0x2c160a5855f0712 0x2c2632482070c81) (w 0x2b7c0cb8b050cd5 0x131435e4adf8ba6 0x1b0c2628668960b 0x190458486189617)) (q (w 0x2c3e5788668961b 0x2c4611481c30335 0x2c3c10383f50c81 0x1a1c1ea81ed0cd2) (w 0x1b0c35f845d0bf2 0x2c4e34381ec961f 0xa8a58ac9f30d25 0x11543244b1795aa))) (q (q (w 0x1f4c3c44b1987aa 0x1c0a58ec7211637 0x154c26847038dc2 0xde418789e8963f) (w 0x12c2590c12b06f6 0x11a42b64b23872a 0x206c36c86490f96 0x23ac57386750d22)) (q (w 0x174c33582cb0386 0x286c40f4b258a1e 0x1b3c3668000964f 0x28ae3718a2a9653) (w 0x2cae118822906ed 0x19aa596c33b0569 0x14040634b2f8586 0x59c33380150d16)))) (q (q (q (w 0xa1e0f581e9050e 0x199c3458501024d 0xb3c0b4800514f2 0x7ac1198231050e) (w 0x52c0cd81df03d2 0xfaa280c66b0d1a 0x10dc30c4a799576 0x8a4598c6430c92)) (q (w 0x66c0ef81eb1667 0x2cde2f283ea966b 0xb040cd81df1665 0x52c46f89771667) (w 0x232459988b29673 0x167259dc68d0296 0x6ec329823d15ce 0x1e943ed87210962))) (q (q (w 0x1e0c3c486d90dbe 0x1642f283eb0fb7 0x5bc59c83951676 0x1a2a573c50f0d1a) (w 0x23940b4841303c6 0xaa416083a30cce 0x16a42d385010042 0x52c33a86910bf6)) (q (w 0xe3c4d74b398d1a 0x16a42d585fb1677 0x23ac160819b050e 0x52c3d2881b1672) (w 0xfa259ec50f0d1a 0x8a42d5838f15d2 0xea41c4819b0a02 0x482280c0450296))))))) (q (q (q (q (q (q (w 0x7b40948ae981de 0x11a423b8b091076 0xaac472885b0ada 0x16428081970582) (w 0x1f2c3c1850f0296 0x13142648b3d0db2 0x157c33484e10986 0x2c941ee83a915ce)) (q (w 0x1142e985d115be 0x3941524b3f8712 0x22d428088b7064e 0x22cc46782c10592) (w 0x1b643a28783167e 0x130c26284c9167a 0x157c1c4866909c2 0x2b9c1ee85d102de))) (q (q (w 0x1142e98adf164a 0x1a52280c66b0752 0x14c45704ae785e6 0x23641e388db15c3) (w 0xb0459a4b3f8752 0x174c022814b167e 0x2c94280866b0d1a 0x2ccc4754b3595be)) (q (w 0x1140a58b351326 0x2c94335868d0ba6 0x14c0734b3395be 0xb041fa8aa4966b) (w 0x1140a588eb12a6 0x2a9633586690ba6 0xa7a579c55f15e5 0xe3c3d3c7a715f2)))) (q (q (q (w 0x1b642d586db0e8a 0x2cf41438327103e 0x130c48588f31672 0x2bcc1e384c50992) (w 0xb04164819b0452 0x19ac5998aa5167e 0x143c59285010cd2 0x5bc0a5838915be)) (q (w 0x1a342e885d3008a 0x1b6c3a187a6850f 0x140640c881f0dc6 0x1e9e01084330745) (w 0x107c552c4a71515 0x17cc304860703da 0x2bce02c8b3695bf 0x2be646c839511bd))) (q (q (w 0x43ff88170d95 0x32c29985ed0c46 0xa9451186b3028a 0xe544794b25853e) (w 0x10ac3484b3391f2 0x216402c8864966f 0x65c56c82b49673 0xabc56f4b3d8296)) (q (w 0x18240a58197167a 0x105455742af8be6 0x8400a83a30826 0xabe15785a70b52) (w 0x1c72557c2770515 0x1b84391471d933e 0x267e370874c8e47 0x7b256fc18d03d9))))) (q (q (q (q (w 0x2aa40ee4b3d81de 0x2cfe2fd86909553 0x2ada5a0c165155d 0x2a5c2b64b438582) (w 0x1ca639481dc968b 0x16725a3c655053d 0x1641f54b498c9a 0x1e463c8840c9697)) (q (w 0x7b25a6c2fd03d9 0x1a525a7c3150606 0x1e9440d84b10c9e 0x2a5c1f346d98db2) (w 0x2c14334481b8ada 0x254c4a88b058cfe 0x296c58288e896a3 0x2c2c15582310336))) (q (q (w 0x2d4e022814b0cd6 0x7b40cd8683159d 0x192458482290386 0x17944674b558296) (w 0x23ac3c28a5b07ce 0xe542b687cd0db6 0x1b6c2348b548db7 0x25f4334866b0986)) (q (w 0x2d445a989991326 0xa4236dc0450752 0x1e1618c8a450cbe 0x1c840dc815111d6) (w 0x17941f587890dbe 0x2b8c0c688cf00b2 0x264c4be8875072a 0x52c1d483891332)))) (q (q (q (w 0x140a5a9c50502de 0x2d5e342855501e2 0x70c5988b03094e 0xaac4c788730336) (w 0x19ac5858b050462 0x1140a58b5116a6 0x14141e683c70ba6 0xf1c2e885d30db6)) (q (w 0x7b430a85a88db7 0x1a1434381bf083e 0x8c415586bd0336 0x19a43358b0b098a) (w 0x2664022814b0712 0xf342e885d3131e 0x2d4630285a88c2b 0x2d5430287a70b4d))) (q (q (w 0x2c14261899316a2 0x1b6c30a86690cd6 0x17442e980450712 0x26d43c14615878e) (w 0x1e9e09480ba8db7 0x1ba582c9b50e35 0x8241464b538032 0x197c534856c96b3)) (q (w 0x2b8e571885a94d3 0xf340a5838911ca 0xb343354b5b831a 0x2d6e52d8b5a96bb) (w 0x28ce1938a331509 0x1bfc3c3c8070f0d 0x30e061828296bf 0x288a141c0750425)))))) (q (q (q (q (q (w 0x209c5428b618ca2 0x1f245b1c6e30e86 0xb045574b658ad6 0x2da63b4836096cf) (w 0x2dae02c80551071 0x16a25b6c2c11349 0x1b843ea4b6f8c26 0x2a14179874d14d2)) (q (w 0x49a370c27114f6 0x1aa23a6c2c90186 0x2d5421a8b03040a 0x107c0f68617008a) (w 0x199c2fc86810d06 0x19ac0a583890552 0x65c1e685d10ba6 0x29a626186688c2f))) (q (q (w 0x7a43a646178c2e 0x52c0cd82310466 0x1b8442e474d808a 0xa143528a6b10be) (w 0x1a04333874d059e 0x190c234860b083e 0xe2426284c916aa 0x7ac1e685d302de)) (q (w 0x1140a5819b0452 0x18545ad86170cd6 0x1ad2142c5d1050e 0x39a30bca850ca2) (w 0xa1433446e19382 0x854592428594d2 0xc9c0b78a850ca2 0x29a650786fa8e9b)))) (q (q (q (w 0x2535c50d0961 0x15b2363c6c90d8e 0x47a1f2c3e5095e 0x41405386690992) (w 0x1414439812901e2 0x15b424e841f0a52 0x1924234843716ca 0xd7411e82f30c86)) (q (w 0xe243b287c906c2 0x29e193898f0abe 0x23a452d874d0335 0x29c3718743104e) (w 0x5bc0a585b11206 0xf341e385d3008a 0x23a2053c6151276 0x52c15746c98582))) (q (q (w 0x5445a188e8855f 0x1e2436f87210372 0x25ec1ca85e515e6 0x19bc26484c3055e) (w 0x64446680590d92 0x5bc1d48389014e 0x1aac1e685d1008a 0x29e1e389510c2a)) (q (w 0xabe0538b2f1235 0x181c24e812f0995 0x8a432186491662 0x77c0f482330462) (w 0x19ac26282cd0336 0x52c2af82af0cd2 0xf1c2e885d3008a 0x263c30a86ab079a))))) (q (q (q (q (w 0xa1c14280a71236 0x4a424c80b8814f 0x8a44a8885110e6 0x66c02c80530466) (w 0x52c33582cb119a 0x19aa142c049008a 0x1be407342af8582 0x17463d786e30997)) (q (w 0x240c14280cf097a 0x258425083a9055e 0x201c38f4285814e 0x23a2364c6ff0c2b) (w 0x2c5c25e4285850a 0x1b8e2fc8b128dbf 0x1c7e34285550d89 0x43a1c0cb01cd))) (q (q (w 0x1b3636786cd139a 0x107a142c2870509 0x204c37e428781e2 0x2ae237ec7690d9f) (w 0x6ca3a6c53115b6 0x19fc35f478982a2 0x27360a58b10931f 0x174c0228adb8c92)) (q (w 0x2c4e18f82a49623 0xb04155898f11d5 0x1d3256dc66b15b6 0x257435084a10a0a) (w 0xb0457185f30bf2 0xe2456d8b11032e 0x174c022814b0752 0x13841e183f50cd6)))) (q (q (q (w 0x157c05382850cd2 0xa162af84e0814f 0x2b6e25e86570545 0x39a571ca890365) (w 0x2a343b74b1180b2 0x19d41938b00951b 0x2c9607681029603 0x15aa382c8150e09)) (q (w 0x39a5adc4bf13f6 0x99c05b4b5f96be 0x22fc29888ce96e3 0x2dd61a486c496e7) (w 0xd845bbca170ad9 0x1f4c3f085a496f3 0x2df6414871896f7 0x199a5bfc0f10205))) (q (q (w 0x15b2177c2ef05da 0x1f463e984770fa2 0x27de20689f70f81 0x1a1c5ba4b818a7a) (w 0x266119809896eb 0x12f25c1c24b06c5 0xa9e1538ad595aa 0x1a425a6c3091699)) (q (w 0x2bd43344b858a02 0x8c458586c308ba 0x27341c4814b0336 0x2c0c3714af5808a) (w 0x2e1e0a585f90d0a 0x289e1b08a270549 0x2e1c5c4c54f0d79 0x174c4e68af5031a)))))))) (q (q (q (q (q (q (q (w 0x2bd452d88dd008a 0x2c3a57ac5d3014e 0x2bd40cb82ab1616 0x174c02283890296) (w 0x137c3344af58cd6 0x8a426d8b189617 0x23ac52d819b0cd2 0x25c458583890296)) (q (w 0x174c0538af5008a 0x174c15788ea8ba7 0x118414345d395ea 0xe244eb81250242) (w 0x2bd62a4857a850f 0x2c3e2d5843b0b51 0xe540dd8b1d07d5 0x20a43ec4b1980b2))) (q (q (w 0x192421b8642963b 0xf341e184e0970f 0x2e3602c81ba9717 0xde41ba82571699) (w 0x2e4626d866c971f 0x2e25c9c25906f1 0x2c744134b95811a 0x2e5e409882c904f)) (q (w 0xfba5ccc58b0bb1 0x2a043ee4abb9576 0x2e6e2a284ce9503 0xa320dbc723036d) (w 0x14fc2674b9d84ee 0x36449c4b9f894e 0x2df43d74ba18082 0x16402988409747)))) (q (q (q (w 0xbfc18781ec974b 0x2e9e2a786c085ff 0xdea5d4c26503d9 0x137c3374bab84ca) (w 0x2ebe50384bc975b 0x32450c45c98b92 0x2ec609c837a9433 0xada5d9c81d0fcd)) (q (w 0xfaa5dac043008a 0x187c51a4bb78db6 0x194c2e34bb98c3a 0x2ef64de83ea9777) (w 0x171a5dfc58b0bad 0x1edc32a87d30fda 0xdec19c82fe8f6f 0xbfc5764bc186f2))) (q (q (w 0x2f04132825903da 0x2f0612c8b4c95db 0xa9e25e87b7054d 0x1f723dbc3091755) (w 0x2a042cf47dd9026 0x2eae2ff81530d2e 0x1a8a5e1ca510b39 0x2e5c3f44bc58bf6)) (q (w 0x235c47289d6972f 0xdec13289e893af 0x201c3f54bc786ea 0x1e965d987a48fd7) (w 0x2ece24185450b01 0x15f25e4c51f0b05 0x1f925e5c53f0a32 0x2dec3d547e596fa))))) (q (q (q (q (w 0x169454086968f57 0x5bc06482b696f7 0x1f7e40387de96fb 0x27a4403c22906f1) (w 0x27a25e6c309169a 0x2f3e1ba837b04c6 0x95c5e8c08d0475 0xc245a68bcd13d2)) (q (w 0x197c1464bcd979e 0x12c42828bd38d4a 0x197c5e285a497ab 0x2f16149828d02a2) (w 0xdec19983391751 0x65c1594ba986ea 0x2eee5dd84bc97af 0xbc25ecc3a90b8d))) (q (q (w 0xe3c1fd4bdb81de 0x2f7e19e82b297bb 0x66a5f0c0ef0205 0xac611882b10082) (w 0x25625f1c6050d45 0x2c743d74be58942 0xebc1ca84bd0b42 0x8ac52647af8b0e)) (q (w 0x2c7601c85d8949b 0xa3414982791499 0x196c35f4be786f6 0x2e4e19b8b9297d3) (w 0x1af25f5c6630515 0x198c1474bed8c4e 0x2fc621b858297df 0x25f9c4950c91)))) (q (q (q (w 0x15c1f746d58daa 0xde419c8b4c97eb 0xebc1534bf786f6 0x2fee3f385c297f3) (w 0x2e25fec08d0249 0x189c0ce4bff8116 0x300635f82b30c5e 0xa3a1a3c34d068d)) (q (w 0x8d41594c0382ce 0x19fc1a686bf180b 0x269411882b6980f 0x161c2e14c0984ee) (w 0x2d665ac828e9817 0x1dba606c2e50ccd 0x303e1af876f8ee2 0x126c05d4c119062))) (q (q (w 0x305600e81089827 0x305e1d785870b8d 0x2692566cc091599 0x23c2334c09867a) (w 0x9dc6038aaa9833 0x306e37186be980f 0x307601b803d0161 0x307e09989e906f1)) (q (w 0x1fa2610c0410565 0xe6c2d347e99026 0x8bc3714c238c0e 0xc4418081ec984b) (w 0xc04117898e8603 0x309e2c585d48623 0x1aca614c9bd07d9 0x18bc3714c2b8cea)))))) (q (q (q (q (q (w 0x1b02616c6c30d82 0x19cc1508c2f863e 0x2ad43ba4c318ca2 0x30b23bac399081a) (w 0x28063138b751402 0x2ad65fb8bc11751 0x1b025d4c65b0b59 0x2f0637181ed0692)) (q (w 0x2f9c32f85f30d45 0x2f9e1868375051a 0x2fde4a8839512f5 0x30ce00e820b02d5) (w 0xac204cc03d0131 0x52461942b18296 0x67e0a5819e9867 0x18ea345c5f90d15))) (q (q (w 0xe241ed463b8bea 0xf5e1c483d687b7 0xf522c6c38d0b19 0xe2c25643d58712) (w 0xe9e1c383a6895b 0xe921d1c3870745 0x13644f143a5870e 0x66e0a5819a93c7)) (q (w 0x6720d0c14b0341 0xe241ec419d8296 0x18662f9861887b3 0x5a20b5c14902d5) (w 0x5240b641698292 0x29c62fa8a7082db 0x3022061c2ed0185 0x52452642ed857a)))) (q (q (q (w 0x180e2f58602949b 0x60a300c5eb0c01 0x50c0c341838286 0x6160a18184830f) (w 0xe6213ac14504e9 0xe041dd439986fe 0xefe1c083be8777 0x5521dec3810779)) (q (w 0x17b431241558282 0x18862f686208c4b 0x1622311c5ed0c45 0x5040ab45898bde) (w 0x30261608b9c82af 0x2c0a60bc5df182d 0x33c50c4b0383ca 0xa1e09682869433))) (q (q (w 0x2c625e7c12f179d 0x17b45dc4b198bca 0x2f360978bcc9773 0x2116c22d1365) (w 0x1b2c00046d38da6 0x636880008d97 0x772368c72503b9 0x1cac0ee47258e4e)) (q (w 0x89e398822683bb 0x9d2393c73d04e9 0x1d0413a472b8e7e 0x1cc63a782e084eb) (w 0xb8239ec75105c1 0x1d54170473f8ea6 0x1d063c6840c85c3 0x10323a7c78f0819))))) (q (q (q (q (w 0x1e5420647518f26 0x10363cb840c8ea7 0x13c2218c7990861 0x1ef427847558f76) (w 0x16263eb858889e3 0x19623c6c80b0cb1 0x203c32c478f901a 0x89e41482268cb3)) (q (w 0x1d52398c8290e61 0x207439e47559052 0x10c640e84308e7b 0x1e32278c81d09e1) (w 0x204c3c7478d903a 0x1bc63e986f08f1f 0x1bca380c7d30e01 0x1dc417046f38ee2))) (q (q (w 0x1b4640a86d085c3 0x1b2a3a0c8150e81 0x205c39246cb902e 0x1d3e40b874e8e4b) (w 0x1dea388c8110e21 0x20443f947719022 0x1c9e40887268ef7 0x772000c8010001)) (q (w 0x20043a841dd9002 0x1bb63e286ec8ea3 0x1dda385c7c50e15 0x1f143be47778f8a) (w 0x1b4e3e286d28efb 0x1c523a9c7c50ea5 0x1d8c38647158ec6 0x1cee3b1873a8e1b)))) (q (q (q (w 0x5220bc4170029 0xe1c00a438b8716 0x1d8e49a8014870f 0x521bec37d0029) (w 0xe3400a43898712 0x10462088014871b 0x5220ec41d0029 0x24b400a47939176)) (q (w 0x1e5e49080148f2b 0x523ccc9090029 0x250400a47bb927a 0x1f1649280148f7b) (w 0x523e9c8f10029 0x24a400a47d79262 0x200646b80148fe7 0x107a00ac8630029))) (q (q (w 0x222c20f40138026 0x26004841e9017 0x202a007c00f083d 0x53c2c6441f914a) (w 0x30e0a680c28b1b 0xdf23b1c8a30ec5 0x53c1c6437d9112 0x16260a38588871b)) (q (w 0x1e523c9c8790f25 0x223c3cb47959136 0x1e6644287988f2f 0x1ef23ddc8ad0f75) (w 0x224c3e247bd9162 0x1f4e44087d28f8b 0x1fca3ebc89f0fad 0x21f440047f3912e))))))) (q (q (q (q (q (q (w 0x5642b80149003 0x1eba188c3670621 0x640b543678bbe 0x202e1478b590f5f) (w 0x2400780131271 0xe7c201480d9316 0x267c150480f892a 0x1902409c8311023)) (q (w 0xa3a40ac607091e 0x28d240bc15f04f6 0x16842f581f70856 0xebc470481d8b3e) (w 0xec4594482991b2 0xe544a94863897e 0x27544d5488992fa 0x22961028c249117))) (q (q (w 0xc04188834106f1 0x186c359431186ea 0x235e17983629177 0x1a42478cc330211) (w 0x26d44e1859f0c9a 0x24862518aa69213 0x1682492cb4507dd 0x12c4329829302a2)) (q (w 0x24b650789b51253 0x291a498c52909ad 0x24d635486a5040e 0x24f60ba817b1551) (w 0x26924a0c67f0d81 0x9e414649b381be 0x98c12b81ec968b 0x1954139881c84af)))) (q (q (q (w 0x20762968a6284c7 0x302a0d5c1ab0549 0x9e45ed4a6382f2 0x95c61ac683184b) (w 0xa740dd4c3786ee 0x9cc5544c3981ce 0x6d261ec29f1877 0xbc261fc1430282)) (q (w 0x7b4076827b0d02 0x23c0468939101a 0x1cc03b80750116 0x262c45480bb0172) (w 0x154c2538abc9883 0x12344064abd8d02 0x164620894f0902 0x35c0634c418092))) (q (q (w 0x310e076827b0952 0x30e639187031871 0x1bde06980010ded 0x1c0c07381bb005a) (w 0x12c2622c723187e 0x32c36a4c479242 0x1b52625c0e71893 0x313e6258c4d809a)) (q (w 0x2074628c9fd0acd 0x1b52629c5070a5a 0x313662681bb02ee 0x9dc15e80df1659) (w 0x141c2584b2d9202 0x141c296856698ab 0x31662ad894098af 0x250423185511019))))) (q (q (q (q (w 0x195c1504c5b931e 0x317e0a8829098bb 0x1d6e17d81dd0eb5 0x31865568c5f0379) (w 0x318e41f812910bd 0x1032632c1790b8d 0x1c8c6264c67989a 0x31ae21f86a498d3)) (q (w 0x316e33f8a1f18b6 0x31b62ac85531019 0x2400780130f31 0x31c6328829e98df) (w 0xfba131c1a504c5 0x1ef2639c059072a 0x31d64c98009001e 0x31de03980650175))) (q (q (w 0xdda5ffc05f17fd 0x32c5944c798686 0x288606e8a2098f7 0x274a63ec9dd0df1) (w 0x1f543e4899f13ba 0x31fe287856c93a7 0x17ac2f886931319 0x320e3ab82f89903)) (q (w 0x1a42642c1630425 0x19dc5c04c878be2 0x19e434a4c898d2a 0x31dc5ff89389917) (w 0x35c06e8938991b 0x86410d86b2991f 0xe0c1bf84b09923 0x325633988ba9927)))) (q (q (q (w 0xa4c148827705a1 0x39c01681b8992f 0x32663918703009a 0x180a64dc12b18f1) (w 0x109c64ec7410fee 0x2c8a64fc5eb03ee 0x17ac64e4ca18946 0x3242651c1f7193b)) (q (w 0x31c610c821718e2 0x93c652c6d10e65 0x1a8c64a8646994f 0x1e6e3a0879a992b) (w 0x7dc3014ca988f2 0x9dc15e828c8c07 0x2f461a58bd09957 0x2bca656c34f1281))) (q (q (w 0x1ca2657c38106fe 0x30b2393c2dd0e4e 0xcf4658c3730612 0x1cec2064cb3857a) (w 0x86410b82a4996b 0x321e2f58c86996f 0x6e265cc5870f19 0x1a6265dc1430282)) (q (w 0xe5c5644cbd83e6 0xbd46454cbf8bfa 0xa6e14d88089917 0x1a4263cc12f18f1) (w 0x2d262fe84231692 0x302a660c151192d 0x1702661c21b042e 0x21ca662c44f08a6)))))) (q (q (q (q (q (w 0x1cda663c30d0616 0x195415047379652 0x332e21386029993 0x1922666c55b1331) (w 0x161c2ce4ccf8c4e 0xaf41868aae99a3 0x1024203847899a7 0x335e06f82ba99ab)) (q (w 0x27a266cc0cb0d95 0x197c3524cdb8c1a 0x337e1868cdd8522 0x1ac2651c42f1945) (w 0x1ad2670c5f10bda 0x1672671c3230cfa 0x33641514ce58caa 0x329c12782730e6a))) (q (q (w 0x3366217859c994f 0x1752673c6270d85 0xd72674c627078e 0x17ec3504ceb85e6) (w 0x33be02c83ec99db 0x14cc2b5844d0d61 0x33ce191835c99e3 0xe1a67ac55b1209)) (q (w 0x1a3c2d24cf78042 0x33ee23b83ee99f3 0x1d0a64ccc5f1931 0x3c3ca4743809a) (w 0x1a4267ec0090026 0x7dc65e4cff8c02 0x340631386c4997b 0x6f2681c6150375)))) (q (q (q (w 0x189c2ed4d058d92 0xff421e83a69a0f 0x330666081bc9a13 0x33da478c8f1192d) (w 0x1c8c6604cf78292 0x245c6374cc18346 0x342e0a885a498df 0x14c23c8b290f3d)) (q (w 0x2b223cfcc93009a 0x1a42686c423084e 0x1e4425884ef0b36 0x6ec0168b291242) (w 0x321c3cf80e7037a 0x27a687c44b1926 0x14cc35a4d118112 0x1ca437a80d29a27))) (q (q (w 0xd846458c39043a 0xb46438c3f0ede 0x1c0c07387230376 0x17ac2f7859c81a7) (w 0x30fe33e86b28deb 0x287a68ac62d153d 0x346618b8d178c1a 0x2da68dcb4503d9)) (q (w 0x1564243811f01f6 0x3ee06e808b001e 0x34760478487016d 0x3ec3cb80730012) (w 0x27a461a4d1f929a 0x20cc426883703da 0x20de132826d04b2 0x121c31483cd08cd))))) (q (q (q (q (w 0xe22426c559011e 0x109c4d74c358026 0x9941bb4d218846 0x348e1a1812b185a) (w 0x34963a987fb0c01 0x1e52693c8050c45 0x17ec3254d298012 0x34b617b8aa89a57)) (q (w 0x1a442b684271469 0x19d428782f719e2 0x1a0c5ed4d2f98ae 0x34ce4d080e69a63) (w 0x336e1bb8cdb0c95 0x33ca69ac62f1555 0x9143964cf385ea 0xca451a4d37847e))) (q (q (w 0x175a69cc36105ee 0x27b269dc62b032e 0x143c4b088670632 0x34fe1858c9a9a7b) (w 0xcf465982651859 0x2400787c49967 0x213a6a0c95d0026 0x2a5c1f74d438252)) (q (w 0x1dbc6794a978ad6 0x1d944ee86b49a8b 0x35260948c8c9a8f 0x8f424c8d4b9886) (w 0x253a6a6c24b109e 0x2a546a68d4f98e6 0x21c46a8c56d0f9a 0x2ec60e8b529aa7)))) (q (q (q (w 0x183c1094c1d9866 0x30740f6880d00ea 0x494077808d011e 0xd3c09481210576) (w 0x11c45c084e901be 0x22a40d18d4d129e 0x257c49b898b1312 0x8f4294899704ee)) (q (w 0x112c234824b109e 0x25e44af8d5310e2 0x96c59e4c1d9202 0x4a4646812104ce) (w 0x37c029884f0932 0x262c45480d31886 0xbdc3e589c312be 0xd8c4388361063e))) (q (q (w 0x14a46aac7d50ede 0x15b43e68a951a9e 0x207c64587249a9f 0x1e7c23c8a1b0f3a) (w 0x1d84198479f80a6 0x1dac0ee83610663 0x6ec41286151916 0x2cf23b0c79f188a)) (q (w 0x4a4646812104ce 0x175259ec98b1152 0x189c6abc4d70cc2 0x1bdc0734d59878e) (w 0x6ec39087011ab7 0x674427802500a6 0x24dc45381a3167a 0x5bc480895f01be))))))))) (q (q (q (q (q (q (q (q (w 0x1d8417b8baa9abb 0x260c2c38d5d042a 0xd3c15d816f1ab2 0x2e0433b8c4301be) (w 0x9dc49b8989114e 0x353c22584690a52 0x257c4a789971202 0x2cf410a87248ec3)) (q (w 0x14f462180df0f82 0x14a44af8989114e 0xbdc18f844b08d2 0x1d9c1b1836105ea) (w 0x101c23a8cbf109e 0x253c4808d4f0ec2 0x99c642476190e2 0x20340f680730c1e))) (q (q (w 0x23404780ef1272 0x13a409281210116 0x310c06f834f0252 0x262c4c488a91702) (w 0x14a44cb895f126e 0x21c44808d4f0896 0x1d842388477109e 0x24044bc8c1d1a9e)) (q (w 0x257c6a98d4e9757 0x35344384c1d9202 0x1e3a6a7c95f190b 0x1bdc01783eb0b26) (w 0x39c0b781b90e4e 0x1c8c54a82bb06ba 0x37c1a7876f0e06 0x19dc34a8825103e)))) (q (q (q (w 0x1642388b8109da 0x8fc1228d4f129e 0x257c49b8989114e 0xbcc4cb890104ee) (w 0x32222c9cc1d0896 0xd8c23887671386 0x307422585930ec2 0x24dc4c48bab05e6)) (q (w 0x128c278459392f2 0x11ac3a9867701d2 0x35346a8894f1692 0x229c69b870b10e2) (w 0x26d44af89371312 0x159c3e589c31916 0x35523b0c9790b26 0x1e3e2b3895f0ab6))) (q (q (w 0x1e3c4a7805901a5 0x270c3b0836305ee 0x159c3ea87cb0ede 0x164e48089970b26) (w 0x32fc3b0ccf31469 0x1e3e3ea87cb0ede 0x207c50d87dd158d 0x32a42fe84230d22)) (q (w 0x2624453878f0ada 0x1d823c7c675126e 0x24943ea83930ede 0x1d8629685330ada) (w 0x1f7664589f319e5 0x28d402c84710ec1 0x92c11f82450f1e 0x1f7449b8989114e))))) (q (q (q (q (w 0x6ea3b0c52d0a66 0x5cc50dc3611512 0x2ca417b8a350652 0x14c622882515d6) (w 0x2b1e3ee87911952 0xd8417b83290f1d 0x11d465f876706c6 0x253c6aa856d158e)) (q (w 0x14a449b8989114e 0x24043b0852d0a66 0x1641ca89248f1f 0x2eae1798aea958f) (w 0x1d9c3b489c318c2 0x34e669c8362983b 0x1645638471183a 0x14cc29687610f1e))) (q (q (w 0x9dc49b8989114e 0x26a23b0c7dd1202 0x46407f478f86ae 0x4a463680770166) (w 0x253c4278d550932 0x34c024805900a6 0x270c4ee88710f1e 0x1f2c3e482f305ee)) (q (w 0x1d842b38b070faa 0x240428785930cea 0x34e48c897912be 0x4664af8c85129d) (w 0xd743a183211551 0x1a54412876f0e06 0x24b437d86cc8b27 0xbd43b0c729072a)))) (q (q (q (w 0x2e0433b859305e6 0x4646a9844b08e2 0x2624453823f048a 0x68c14a82d1126e) (w 0x257c48c80d30a1e 0xc94696411992f2 0xd841b187431916 0x1dbc38189c30f1f)) (q (w 0x262445387d50f96 0x2d246444c1d926e 0xd8c3b389b51386 0x1f1c29e4c898896) (w 0x2e0465f86fb189e 0x1d0a696c56d0896 0xa4c59481511a0a 0x343a3cfc7290f3e))) (q (q (w 0x283c4e186cf155a 0xc941b087670ed2 0xbdc69684070f3e 0x112c64482f305ea) (w 0x26244538c1d0ada 0x286a3cfc50f126e 0x1d84687c171064a 0x322417982f505ee)) (q (w 0x4643cf8059158e 0x24dc4c488a70a1e 0xa54168891912f2 0x1cc208cc1a301a6) (w 0x9cc1ae876501d6 0x1cc617a86790642 0x1d8611f82451551 0x1d0c49b8989114e)))))) (q (q (q (q (q (w 0x270c64587d50e06 0x307428785670f96 0x246408c850f0ace 0x1c0c366411981a6) (w 0x28d42fe8691104a 0x1e7e11f82450e52 0x1a4462685fd0819 0x1d9c3b489c3155a)) (q (w 0x14cc296879f06c2 0x1e7e3ee83270cea 0x1e7c60ecc511445 0x46433a850f1913) (w 0x24dc4c488a701a6 0x1b12069c91912f2 0x175415881198cb6 0xf1c3138d071ab2))) (q (q (w 0xbcc4e18aea9a5b 0x6469c8c970ece 0xe743a983fd1a6e 0x203449c84210916) (w 0x17542ec86290332 0x135c33084a9094e 0x1f74299852d01be 0x68c2948d2d132e)) (q (w 0x246449b8989114e 0x34b269cc50f078e 0x68c4cb8d4f8ab6 0x192c24c884e9aa3) (w 0x4226a9c23d0496 0x4a41fe8c6d0872 0x213c24c8073167a 0x6cc49c804900a6)))) (q (q (q (w 0xaec0b781970332 0xd8418f80df1886 0x17ec2cb88711aa6 0x19d4575869105e6) (w 0x1dbc39189c31aa2 0x34e42b387d50f96 0xf1c48c890104ee 0x253c28785e11306)) (q (w 0x2e122cbc9790bca 0x354c51a85fb072e 0x229c0d6823f048a 0xc9c33a89371312) (w 0x265c29685330fba 0x260c2f2894f1a9e 0x2bba5c2c1a30bc2 0x1acc348856d0c36))) (q (q (w 0x1db44ee89c3142a 0x2bbe33a87650ece 0x2bbc1b08b851839 0x353c4cb8675064e) (w 0x260c4a7850f0b2e 0x68c06985e10bca 0x34e48c897912be 0x21c418c812911e1)) (q (w 0x24640d1824b109e 0x235c66045978a0a 0x1e2c63948d78ede 0x165e2b0859711ae) (w 0x253c02c89790bca 0x2a642b648f19232 0xea453c84b09533 0xe5426884d5093e))))) (q (q (q (q (w 0x37c478894f09ce 0x34c4ca855f0a52 0x253c02c89790bca 0x316a478c95f1202) (w 0x34641a3898f1a6a 0x29e64ca898b1152 0x2a9a577cd4706b9 0x20c435a4b859932)) (q (w 0x28d4191867d170a 0x21c454b831908d6 0x9142868507072a 0x24dc4c488a7047e) (w 0x1644bc85e5132a 0x29e44cb8277129e 0x8042d24c1d9232 0xd8c19182fb02a6))) (q (q (w 0x1d5c630876906c2 0xe5443887410632 0x15ac212846b0a0e 0x307446b87d50fc6) (w 0x17944ca89371312 0x9dc4a7805912f2 0x307648c8a79132e 0x179454c802f0ded)) (q (w 0x159c3ea870301ce 0x338c51a4c5b80b2 0x338e25184b09983 0x11ac2388ca11981) (w 0x277411f824518b6 0x1f2c3e488d7141e 0x265c60e85670faa 0x229c48088f114f2)))) (q (q (q (w 0x24644af89371312 0x1644bc85e501a6 0x2aac68d48f1929e 0x191c21a86a0983b) (w 0x155c115880d0c16 0x18bc54f86bf0aa2 0x22a433f8d19183a 0xd7262dc9951316)) (q (w 0x2652650c6cf0ed2 0x1644bc85e50b2e 0x1b343c845979232 0x1f541c987030d9b) (w 0x1642f2856d124a 0x24b437d8c4e9a37 0x229c4388319072a 0x262420689790bca))) (q (q (w 0x165c68d8471126e 0x262445385330a5a 0xb444bc8995126e 0x2a5a2cbc1a3052a) (w 0x1c0c6274d35872a 0x330420688311a73 0x141c6a3c245047e 0x265c49b8989114e)) (q (w 0x2ab46334d4f98b6 0x20c43b4881d18cf 0x11ac6a788d706c2 0x26244538d35084a) (w 0x1644bc85e5126e 0x265c2cb8919064e 0x68c14a82d118b6 0x288c33e875a9a6b))))))) (q (q (q (q (q (q (w 0x353e1ae823f048a 0x1f243b788d713ba 0x165c69a85670faa 0xb4462d8997064e) (w 0x179402c88f1052a 0x262445381a3129e 0x34c48c895f12f2 0x29e41688c5a8b2f)) (q (w 0x2cf41a281ec91af 0x4a4646826704b6 0x23c64c588a90932 0xd8c05281ff00e1) (w 0x1e2253cc7690dde 0x39c5538291005a 0x29e43c4c6cf155a 0x23c442780530496))) (q (q (w 0x21c437383191886 0x229c2b0850d0e82 0x14a413b89371312 0x265406f852d0a66) (w 0x37c62188f08dcf 0x29e6427887111e3 0x2cf6480895f00a6 0x23c4427824b0145)) (q (w 0x39c37b88710056 0x15b43ea87030de6 0x24044af8937114e 0x1c0401580e698b7) (w 0x6f40ff8721013e 0xc8c19481510eb6 0xd841b182911652 0x92c63087690dde)))) (q (q (q (w 0x1f429184448ddf 0x203449c860b073a 0x17542ec86290332 0x260c1e384d70cc2) (w 0x310c55e86ef0bc2 0x262445388710632 0x265406f8277126e 0x11a453c84750f22)) (q (w 0x14b43738b3d18b6 0x24dc4c485290a66 0x352a222c90112be 0x1bbe43886e7847a) (w 0x291e12d8a470d4d 0x7bc6368c410c16 0x1d6c4788abd0252 0xd8c18f83230652))) (q (q (w 0x1f543b786ef06c2 0x262c4c488a71152 0xc64029884f0932 0x1ada377c99510e2) (w 0x1b9c4274a7993ba 0x289435b46e780a6 0x99c5234b3d86c2 0x4a46368c410c16)) (q (w 0x22a418f88f1157a 0xc64029884f1316 0x11343738b3c948f 0x213c24c86ef0ad6) (w 0x14144388a4700a6 0x91466046e7932a 0x1dbc4ee8361047e 0x32a42b587d50f92))))) (q (q (q (q (w 0x14344388a470dce 0x262445385050a0e 0x14c1ee8995126e 0x148c28d880c8dcf) (w 0x213c11e87a68ddf 0x148c63688f08f4f 0x30cc3d38361148e 0x1dbc43883190522)) (q (w 0x126437385670faa 0x26540248053109e 0x235c4cb844504ee 0x240448c80d30346) (w 0x1b9e4bc895f0b2e 0x1d6c0b781530365 0xc8c19480c90576 0xd841b180e7063e))) (q (q (w 0x1e9e3b787030e46 0x24d2478c6830d4d 0x11bc4278d4b04b6 0x1e9c3ea856b08d2) (w 0x14144388319190a 0x262c4c488a71152 0x1e9a49ac277132a 0x291e2b387d5190a)) (q (w 0x9dc4c488a7126a 0x32a44ff8cc0926b 0x3106125823f048a 0x2a9c0ff802b013d) (w 0x1c043b580e706c6 0x6cc39086150de2 0xaec397816f02a6 0x103418f83230652)))) (q (q (q (w 0x1e243b4836101be 0x1e9c3ea856b1952 0x143443883191882 0x24dc4c488a70a0e) (w 0x24d45238277132a 0x240413b84450dce 0x265c4bc8989114e 0x68c4af80d311ae)) (q (w 0xae2cb83dd1232 0x1b3c3b48d4d06c1 0x14342068871189e 0x7fe49b8989114e) (w 0x1264222cd4b10e1 0x2af4426880c8dcf 0x213c2f088711306 0x103421084751a1a))) (q (q (w 0x1b3c50a8c4f0ada 0xd843b387690eda 0x14cc29681ff190a 0xc9c49b8989114e) (w 0x113420641ff9232 0x1b3c50a8c4f0ad6 0xd8459e87690eda 0x2624453850d190a)) (q (w 0x1bc61938c53126e 0x1dbc4ee8d4f06c1 0x1bc42b387d50f92 0x165c015832703fe) (w 0x26544bc8989114e 0x257c06988d7132e 0xa82015c9190346 0x34e4df89dd16c2)))))) (q (q (q (q (q (w 0x1aec5ce836f170d 0x15442ab8c01101a 0xbb46598ab501c2 0x22a413b82bd067a) (w 0x1c0c07341ff9316 0x165e69f887086df 0x6ea35dc3371859 0x5e453186f18fca)) (q (w 0x1e2630d86271306 0xfba3d3c3430d85 0x1a5a3f2c6ff0f0e 0x7c40f9859f0c9a) (w 0x1a5e4e189b503ee 0x306a2cbc23d0b2d 0x235e1328259066e 0x165c3c4855b0f4d))) (q (q (w 0x253c02c89790bca 0x265c0d181ff1202 0x93a0ffc02b12be 0x1be434b89bf196e) (w 0x6e2127c0e70df6 0x5e42d08597960a 0x31ec12747898b0e 0x11c43c8840d0e76)) (q (w 0x1642f28d1b08ee 0x1bfc30a8c4c849f 0x11c42068c4f0e77 0x2cb4287824f1a36) (w 0x262445385330a5a 0xac1aa895f126e 0x7fc4a789790bca 0x21c41858caa849f)))) (q (q (q (w 0x8941958aa88f4f 0x1a4435889a90bfe 0x1c0c4e189dd0e86 0x159c3ea87cb0f92) (w 0x1e9c48089358a1e 0x26244538675049e 0x7fc4bc802b126e 0xddc0958870849f)) (q (w 0x1a0c4f481ed04b2 0x141435486a50c1a 0x346a3d3c98b1152 0x98a523c52d0a66) (w 0x291a131c2a1196e 0x1e9c49b8989114e 0x265418681ff165a 0x257c015894f049e))) (q (q (w 0x4bc66d4ab592f2 0x11a423b884f16c3 0x262c454823d156a 0x93c4ca830d129e) (w 0x229c68d4ab58056 0x253c4bc89371312 0x32525cec52d0a66 0x27a4634860d1062)) (q (w 0x9b40978377063e 0x11dc238884f081a 0x1e9c55a8b9d08d2 0x22a4299852d165a) (w 0x24dc4c58989114e 0x25e44a785e512be 0x93c4ca830d03fe 0x5e40dc41ff8056))))) (q (q (q (q (w 0x1f3454a8c72956b 0x2d825cec5e50aca 0x11a423b884f04da 0xc340ff87a7173a) (w 0x22a44a7824f132a 0x7fe01589791316 0xc240298c79109d 0x262c29486bb04ca)) (q (w 0x317c0dc424f9152 0x1e9e53187ef0e46 0x1b0c360861b0cbe 0x262c35d83090686) (w 0x34b44c181791152 0x2cb40d18529132e 0x1b841524b9d92be 0x265c1278b9c8dc3))) (q (q (w 0x265c69689830bc2 0x93e294895f0346 0x1e435186811019 0x26541bb89e90c1a) (w 0x4bc136898b1152 0x213c13686e6973b 0x1b32600c0530dcf 0x1c0c4e186910bfa)) (q (w 0x262445387d50f96 0x229c63d46cd926e 0x9cc1504c1b926e 0x1a5c65b872d0656) (w 0x1bec37c873b137e 0x10343a98c1b01ce 0x24dc4c488a70f22 0x1a5c23a86e68d2f)))) (q (q (q (w 0x143c33a86cd0ada 0x11fc233469792be 0x203431880970782 0x1834341868103da) (w 0x22a435486a50c16 0xf0426b46e79316 0x2af4258880d093e 0x10344388421072e)) (q (w 0x283c0738c4f0192 0x229c3ea87cb0e06 0x313239dc9371312 0x26fc30a82a504c6) (w 0x1bec37c86ff136a 0x1e442068c1b189e 0x98e49b8989114e 0x12c42fd81510f55))) (q (q (w 0x199424f86a30522 0x317425847ab8cba 0x1bec37c8a0f137e 0x1eac26b80c901ce) (w 0x21c455e880d0782 0x98e1318421072e 0x313c12381531a09 0x1eae654840d146a)) (q (w 0x11d442788370889 0xcb42b684690f56 0x229c39d82630656 0x14cc1ee89371312) (w 0x1b9c2828b2d0a5a 0x298a131c529061a 0x26fc53082a50d5e 0x11160bc80e70df2)))))))) (q (q (q (q (q (q (q (w 0x30f239dcc490819 0x298c63881f10d5e 0x29844ee8c610372 0x1f243e6899f0e46) (w 0x32c0bc856d0faa 0x4bc1bb47ab888a 0x98c4ca483784da 0x2cb429685330d2e)) (q (w 0x1b9a131c24f12be 0x14142878995061a 0x195c19582a08d2f 0x17fc2ca84b105f2) (w 0x270c4df86950d22 0x313c37d86f9141e 0x1d042068c1b0eae 0x24dc4c488a70f22))) (q (q (w 0x9b46a546e78cea 0x1b9c23a884f10e2 0x19d4366856d08d2 0x1e32366c69706aa) (w 0xa5c2ec85851242 0x54c0d9816f02ee 0x1ab4196872d048e 0x5dc59446ad8656)) (q (w 0x1ab630a86ad054a 0x1b9e136849916c1 0x1be437f89bf0d59 0x1d4c60d8c4f0df6) (w 0x26244538791081a 0x2732356c3c7126e 0x19242ed8467007a 0x2f9c406847f0c52)))) (q (q (q (w 0x1084438812b157a 0xc34373884f0d5a 0x260c1e386cd132a 0x14b460082630bc2) (w 0x2cb414a824f0a66 0x25e44c588a90a52 0x93e0ff802b12be 0xe74245880b07f5)) (q (w 0x131c2668ba1101a 0xbb45ef85510aae 0x22a413b82bd1966 0x298c22885c684c7) (w 0xe760bc85870bc2 0x186c32f80530f4d 0x31e436186c1109e 0x9942f081790686))) (q (q (w 0x34b435d89830612 0xfee4c588a90346 0x235c263c627170d 0x156c1fd44cd8c4e) (w 0x68c4cb82631202 0x7fc015895f12f2 0xfee1e084ce84c7 0x2774324861b0d61)) (q (w 0x19d428785670f92 0x9e401082908d5b 0x183430581ed074e 0x192432583fd0c56) (w 0x24405c46bb878e 0x1a0409a81ed101a 0x21c4306860b0d06 0x22a428286a90d4a))))) (q (q (q (q (w 0xeea366c26d1316 0x313c1ce85c70efe 0x1f543e4870314c2 0x171a3abc1790b0e) (w 0x32a41dd8d0d0fce 0x1e8466a877f0b0e 0x4bc5ce80ba8f4f 0x2654186826d088e)) (q (w 0x1e9e36a87a69017 0x1b343ab85651016 0xc3435d898302f2 0x229c45486ad132a) (w 0x25e449b898b1312 0x257c1278b2d07ba 0x9b4026804904c6 0x14c42784990056))) (q (q (w 0x44405a46ad83fe 0x129c00f84d70176 0x18a421d880d074e 0xf1c1fe86490c96) (w 0x126435685e11306 0x124029884f04da 0x257c01581ff12f2 0x4462878566816b)) (q (w 0x262445386751269 0x8d40f646ad926e 0x196c34185d90baa 0x1aee35486a50c1a) (w 0x148c2ea86291019 0x135c4388661094e 0xbc2366c0e70192 0x7b427c827913d2)))) (q (q (q (w 0x1a6c314862b101a 0x192c324860d0c16 0x202e186898b1152 0x1a0c2ed863f0d45) (w 0x9640dd81ed02de 0x159249ac23d04ca 0x24d43e6880b08d2 0x1b3437f86cf0c2a)) (q (w 0x22a41e386bb0a0a 0x1d0a49ac30d1316 0x2d863ea87570e06 0x24d44c186970ace) (w 0x24dc45386ad132a 0x66a34bc3dd12be 0x20342ed8467007a 0x1a8c27c860b0c7e))) (q (q (w 0xda4341827905e2 0x99412c8c1d03da 0x1f342b284691016 0x1aec28286cd0d9e) (w 0xf1c3568995061a 0x2d434b85e11306 0x22a40d18b2d052a 0xac4af89791316)) (q (w 0x2d6131824f03fe 0x203234bc3c70801 0x31b2366c47f0916 0x7b434186a30c16) (w 0x1b34405826504b2 0x265418686bb09e6 0x262c45483c70d5a 0x1f5464c87569017)))))) (q (q (q (q (q (w 0x1aa432f85050ace 0x2654186860b0d46 0x260c2f08c6d0d5a 0x25e449b88a71016) (w 0x93c05a8b2d07ba 0x98c4af802b03fe 0x2d6527880c8057 0x1a8a0ffca8715d5)) (q (w 0x1654348424f8d06 0x195c50789c30962 0x6bc1b08a330ece 0x6c633a83270362) (w 0x1e7c131cc511351 0x6c628783270362 0x196c3428b030ba9 0x280431382670d7a))) (q (q (w 0x5e42f087a68d5b 0x1e9c22585668f4f 0x202e2f087570ada 0x6c44a986ad1292) (w 0x2e94029804d0a1e 0x2534447894b111a 0x2f02356c059123e 0x34644a08a9f0472)) (q (w 0x240078796926b 0x2a1e4a68c43157a 0x17843ab87a70ad9 0x2ce4543884d1292) (w 0x14b455384210a1a 0x14c02681a30a66 0x247c4a5888d174a 0x182c5434b9d80b2)))) (q (q (q (w 0x2a9c18c84470d52 0x68c282850d1672 0x247c4a5888d009a 0x6ac1b04b3980b2) (w 0x3943ea876f133e 0x6ae6298b390ace 0x24d44a98327173a 0x223c4a386ad12a2)) (q (w 0x1ab602c88f3129a 0x1dbc679876106c1 0x2ce619389a91062 0xc9c59c81ab12a1) (w 0x1ab4294855b12a6 0x13401582af11e6 0x247c4a5888d1216 0xabc47941ab80b2))) (q (q (w 0x2e7631585da8d5b 0x6e25d0cca101cd 0x18343514ba58d92 0x2dea600c1ed1556) (w 0x2dee0a982f70bfe 0x2ec05b80330fa5 0x30cc0b182030252 0x11a423b8291107a)) (q (w 0xc5432f850f124a 0x24d461686c11206 0x2174621888111fe 0x3a43aa87c88067) (w 0x1c2c29684a318ae 0x11ac238872d146a 0x143c33a892516f6 0x14345c24c1b8bca))))) (q (q (q (q (w 0x179463989250f16 0x1f8c50584b0983b 0x9140a98c450f5a 0x17942b08471146a) (w 0x30742828a569883 0x14cc2968c41124a 0x169252bc3190bca 0x28d43f185fb02a6)) (q (w 0x14142838b850d52 0x1c0c64c8d5a9883 0x310662085670faa 0x17ec2b38ac90f95) (w 0x197c52286a30a0a 0x2a5c23584711882 0x306c481831914ae 0xcc48283230652))) (q (q (w 0x23bc43f81a3063e 0x217447c85e511fa 0x3fc08b80b694af 0x20f4094826700ea) (w 0x2f04492846908ee 0x240c1a8850f169e 0x220447f89350066 0x5cc0dd403390ba)) (q (w 0x1da42588aad1242 0x8fc62283610f5a 0x249460d846b08e2 0x5ce2f2850f0fba) (w 0x179454b85331839 0x7544188cc0983b 0x15842358c41170a 0x18340f68215183a)))) (q (q (q (w 0x2914354865f0d06 0x179428285070a1a 0x8f458c4b858632 0x23ec05b83b302f6) (w 0x148c004884d011e 0x943e980730212 0x31060948abd11fe 0x24840738a690961)) (q (w 0x11c441e8c410dee 0x2494234847708d6 0x5cc4818319170a 0x310c52b8033120a) (w 0x23f42f28b3310ba 0x21fc47f888111de 0x1ab40d182af11f2 0x2c1a019c02b0356))) (q (q (w 0x37c5664a578cea 0x221448b88ed0582 0x33da019c02b0066 0xca460d4a69801e) (w 0x5ce28781730fba 0x1f5462086f706dd 0x240c5c283190ace 0x11a423b883d02e6)) (q (w 0x217467a8c43152e 0x23bc47e85e51666 0x23b443f88ff1102 0xcc29482af11f2) (w 0xce0d5802b0d5a 0x1af40b9c65b0bad 0x196c2ea436f8c4e 0x189c05386ad8d7a))))))) (q (q (q (q (q (w 0x267c3f74b8586de 0x302c620c29f1837 0x1af4333861b04e2 0x31261a88c2c988b) (w 0xd72626c315169e 0x14b43a94c51962a 0x8fc6874c5b8a66 0x14cc296879098bf)) (q (w 0x188c41886b298c3 0x316c20688031a72 0x30f2642c52d0a66 0x267c4da85a102a6) (w 0x2a8c418882b0caa 0x30fc69b4c3d8d6a 0x1e2c3c08c6913ba 0x1dc431183bf15e6))) (q (q (w 0x316c630840d1006 0x14b429983270bca 0x1fbc1ab8c3898d3 0x7bc2878c0b0b26) (w 0x30b44a8861b0ce6 0xc944a086c30d82 0x223c4a5888d063e 0x32360bc85e1123e)) (q (w 0x112c50d824b0f4d 0x254428785670ada 0x1b840658757126a 0x25242f08179191a) (w 0x223c4a5888d170a 0x2a8a3abc91f129a 0x3184394867d04e6 0x1b8406583971652)))) (q (q (q (w 0x1e7e287879e9547 0x1cee299873b0dc1 0x197c4a487a70f55 0x347c54386a5109a) (w 0xc6439d84210a1a 0x14cc3cf8951157a 0x8f437080cb18a6 0x247c43281291886)) (q (w 0x92c420888d1296 0x29ea39dc3271436 0x19d43d3c67d0eb6 0x2a8c39d8c3d0ca2) (w 0x223462f8a1b048a 0x1b84065891f1296 0xe5c553473b864e 0x1a442fe8aa68f57))) (q (q (w 0x1eac28786750a02 0x140662986e10196 0x29ee3148a771aad 0x21945438421154d) (w 0x252c446850112a2 0x1b840658c53123e 0x9cc59c875a9547 0x1dbc4cf835d053e)) (q (w 0x2cf4418823f048a 0x14cc5b2844d0d6e 0x17844a48a7b1546 0x1b8406480cb0e76) (w 0xc9c48f894b111a 0x176a39dc75712a6 0x2ce253bc62914ee 0x293c543479f8f3e))))) (q (q (w 0x2a1e4328a7b8632 0x270c50a8d2f0d29 0x1d943b3876d13ba 0x1e7c3ee81ad06c2) (w 0x2a1c4a8850f0cea 0x5c40bb894914ee 0xc9c39d816f02f2 0x252c48f875712a6)) (q (w 0x19dc5bd473b911a 0x1b4c36a872d081a 0x143c492846b08e2 0x39a3abc3950bca) (w 0x1ca43818a7798f6 0x1e2460581530fde 0x250436189850c36 0xa87970a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832646),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,85771705958532),(21,9150611980787290652713),(25,4624921764302848915838807759568937),(76,113260906021007),(83,1121523314164293729),(90,9335169513865214394525),(97,100067639189659),(105,124826276771579287776452630),(121,9224371956933029240979),(125,38884401829038040719894438609274675335),(136,193522435891294),(140,1148548762098712766),(170,160531650773029),(171,160535408902181),(180,810742502202318980),(181,1026915284316102788),(182,1026919682631049348),(185,138004683088038),(193,10846928735012546469894),(194,10847144907794660253702),(195,10847144912193109417990),(205,819750800968704134),(206,1035923583082487942),(207,1035927981128999046),(208,1035927981531652230),(213,4624921764302848915838807759462409),(216,172884213733456389943807522951295639240713),(219,130870057112246264401264648),(238,14794766160564486242338),(255,4686035995257544884284),(275,124825649438156246720233486),(278,68009752131199995640807559),(295,139104060145851),(299,8633945523490613641361),(305,4686035998008270356542),(314,222105241567283),(321,71333560125763489279221905),(322,119311374549089),(323,70730462401132714161053846),(333,124826092322162294569361431),(339,2109625640725028670359478737354774),(343,16711606453),(344,105014636109975),(368,130870721258093759498174490),(374,1148524020133961878),(375,124258908332187),(383,8633945525139679756445),(384,9335106449725394895010),(392,631425893227580091183960178848),(408,14757962747159199006766),(411,9408893426020367302818),(419,9408893424920318804130),(435,31133566489237843035324438),(439,140203236507814),(446,80273342496835),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(460,1459221259950293061),(462,13208332683068297371689),(465,112163609419908),(466,125357748953220),(467,125358017388676),(477,12027664488512367419398),(478,12027736546106405347334),(479,12027736550504854511622),(490,963883583378350214),(491,1035941177416278150),(492,1035945575462789254),(493,1035945575865442438),(498,1585324799705030725),(509,8191327264458147487945),(518,15053020595190753755202),(520,923326993851793540),(523,932334193106534532),(526,986377388634980484),(527,119860593524899),(536,126034501605920164077404172),(546,2576123542325500028190274430877704),(598,119861130453138),(611,140203236368560),(613,27649032200),(614,9408893446912027926690),(632,126035018123768025208995866),(640,1416267478904474746423298042400878805844770824),(708,1837524729771876418),(710,128658297356515),(713,1393962650317358453577556232599342119989354530),(715,13171443665532405186568),(740,272378244514514778272773226518),(744,23018520584),(745,1121523314164293758),(768,1639370194458083372),(769,1639378441399271473),(778,3481897),(779,945879886450947032609458675750),(780,1135037413527748780),(784,1648386740300070990),(785,1648378493358686254),(786,1648386740299874350),(797,1144045712428351662),(812,1927607717301207090),(837,1144052860663316666),(843,8523368657784785150088),(854,1148548762367148230),(861,76473192207304264861057186),(867,213859441065990),(868,2433305),(869,216058464321542),(870,136354073288905),(871,3449113),(872,14352044302795457003554),(873,222655534088198),(874,224854557343750),(875,945855437886111891),(876,1878069770264805436),(877,2924873),(878,31133308234815862091358230),(879,26297162157928486757777430),(880,279253416017051656),(881,1148555905367113890),(883,76473192072181431961665681),(886,3318031),(887,1139547059999326365),(888,13245230645675735433224),(889,3547409),(890,1603340298196131908),(891,3173137247942545170438),(894,2629913),(896,3514649),(897,3547417),(898,3186971),(901,3318043),(902,3350811),(904,3252517),(906,3350821),(910,2892073),(911,140203706245310),(913,3547433),(914,14499618255385133416482),(915,32038858752763381045100578),(916,14610298719827390726178),(917,219906218311731),(918,14905446625006743552034),(919,15089914065743839068194),(920,10404526657007994232887),(923,167679952699398),(925,22747094906355283486981488617712459509678909759496),(926,126035017979635242799349786),(927,126941712344346214680379418),(928,14352044320389790793794),(929,153935319212039),(931,3449143),(934,4685909894469455069254),(935,14499618272979467206722),(936,14794766178158820032578),(937,14942340130748496445506),(938,124826092304153396034289690),(939,11419163618633395777780149291768920900097600978950),(941,37480611392548597035008034),(944,262463238002862224961412808710),(945,80273342496875),(951,3547457),(952,3252551),(954,262473514794756239832910438466),(955,3318085),(957,3252585),(958,3318087),(962,1139531664151838877),(963,3481929),(964,257522661737762751783578664968),(966,1878068121400131634),(967,4237577195675992614268627659351678560533553186),(968,14610298737421724516418),(969,756685010740740136),(970,1026900988382969956),(971,900800198816596040),(972,864771401797632064),(973,12433582936723997425730),(975,1416267478904535603561371709351873134454915078),(978,2941269),(979,172884047924770249819982208139668347994146),(981,262473817026211139641510477830),(983,1026915284316102793),(985,3449175),(987,869295895300382880),(989,1134987379439861884),(990,1143994578694602878),(994,963850593599782998),(1000,1932097572630503441),(1001,819735405523927094),(1003,1035908187637710950),(1005,6673502050495897377141297393221640),(1006,572025878327337019),(1007,3481957),(1010,10367538587771379154952),(1012,3449191),(1013,3481959),(1017,1008886589873487968),(1024,98965845491844),(1027,7121298997547902492832),(1028,1860053722890649650),(1029,9683596973185151151893863436209451870884716478470),(1030,136354073264332),(1031,8449622214435878797445),(1032,1950092727203282966),(1033,1724912745834758166),(1034,130857253478605),(1035,1031425481885687955),(1037,31435650392705809278091332),(1038,1720444883154198590),(1043,3137893),(1044,1035937877538299975),(1051,106115624304785),(1062,127008023109777),(1073,983027757818548728225922826262),(1092,1144039663100477509),(1093,4685896380920115945494),(1106,9408970012502665863330),(1117,1720506457818873918),(1131,9408911462958999412898),(1144,1139540462862303419),(1156,126035128867289459990429732),(1168,32039596730626465721499654),(1170,31435650392705809278074888),(1172,7221379674953011468427563125932100),(1174,1032498819066746064676133240900),(1176,968389381894357087),(1178,9408979016955356160162),(1180,136349240836228),(1182,262474420603587145679918915618),(1184,140204712902846),(1223,140204713033918),(1229,12618036868861838114889),(1230,12618036870511105556559),(1231,3547447),(1232,2892057),(1233,828761848849604741),(1234,855785096552554646),(1235,846777897163497605),(1236,1720444885033271358),(1237,188022797295638),(1238,779213455983091866),(1239,14021056788619290443844),(1240,38386973832966430800666662),(1241,968378385838825653),(1242,3416421),(1243,423386198426435592),(1244,9408812373322977894598),(1245,3383639),(1246,2810185),(1247,3383607),(1248,2547993),(1249,3416445),(1250,209463475404880),(1251,4612235516962065334364),(1252,4612235513113774637133),(1253,923346238124040346),(1254,833265998501306502),(1255,140203706269907),(1256,2810137),(1257,13023973324872827199510),(1258,12655038443398636167190),(1259,123710025072820),(1260,1540282755446104086),(1261,140204713017564),(1262,3383679),(1263,3137917),(1264,846764701413171340),(1265,1013428127551529110),(1266,1062970470419120252),(1267,130304208502884),(1268,1053948428495978658),(1269,13208364209916567396422),(1270,140204712886460),(1271,2810197),(1272,136350247157824),(1273,3121473),(1274,9408695258289840373902),(1275,12950091770787864870978),(1276,1013431976714764489),(1277,2892119),(1278,3137889),(1279,210562987049040),(1280,9408893446913168605346),(1281,64987179143083960426365063),(1282,140204511576257),(1283,2941271),(1284,1148519072331514006),(1285,13134550210373355077668),(1286,1148519072331612310),(1287,3416405),(1288,2892117),(1289,139103590695108),(1290,3514721),(1291,2892097),(1292,58035228545031334244384791),(1293,31434469665959508711882760),(1294,1720444884026638419),(1295,140204713017532),(1296,999917878962102407),(1297,14093884496543291547703),(1298,3137857),(1299,2398355982998929981462),(1300,869298094524932256),(1301,1860020734655873062),(1302,1013430876934578336),(1303,139103590645948),(1304,139104060145843),(1305,4685765758937930792998),(1306,2150158270771006118241827568320546),(1307,1148549309102653602),(1308,103366442524819),(1309,869299194305118377),(1310,7933005284632488460420),(1311,846777897163530409),(1312,1139548159443738805),(1313,139104999931965),(1314,1139548159443640477),(1315,1416241616613740123148559398469648600518696994),(1316,3579091732649453535280),(1317,972890232944377992),(1318,1053947328648847525),(1319,139101979771037),(1320,2924885),(1321,1139511873076895901),(1322,210560839303216),(1323,4686035998008270356540),(1324,3514709),(1325,16711590057),(1326,101166412488840),(1327,139102986403949),(1328,3383655),(1329,108202919607636520111366185),(1330,139104194699472),(1331,9335052421375286984858),(1332,70730204155725630730969234),(1333,1531277205123473476),(1334,1139548159779184797),(1335,8191340745016902598798),(1336,1144045712428294318),(1337,130855844028613),(1338,139102180974761),(1339,14647975838708622704648),(1340,1860056472475123774),(1341,76472491118428476956450888),(1342,1860016886029533206),(1343,1004420927826411592),(1344,3121509),(1345,314474552304843223513463930918),(1346,11437553318590417354790),(1347,859450743823417359986437923823001502994489685128037146454616522899464),(1348,2629929),(1349,1017933926403367090),(1350,1445724208050700348),(1351,274854729019115366590001463342),(1352,3137879),(1353,1724930340168548422),(1354,3449161),(1355,31435650401713008532815880),(1356,31435650392705809278091272),(1357,31435650401713008532832264),(1358,1071971072939991207),(1359,140204713033950),(1360,3137847),(1362,1017933926738911410),(1363,32039854985043497655222278),(1364,32038969451239472898523142),(1365,9335106447525834768546),(1366,3449129),(1367,846777897297813668),(1368,1589839396126556220),(1369,4612235510914415722556),(1370,89464348038150891455676424),(1371,101167352160420),(1372,12618144956902162448454),(1373,12581147876616525348872),(1374,139102919516317),(1375,1441221704109449264),(1376,9335106447525364908189),(1377,1589840495638200382),(1378,628940642424331266672850813070),(1379,31435797989182994630909993),(1380,15385071003414905454660),(1381,12138444046442024370244),(1382,8633904989444968300694),(1383,1126024165750956215),(1384,3121495),(1385,3514711),(1386,1400667318371532822),(1387,1720513054888411198),(1388,8633900483645847994530),(1389,103374594950228148538884118),(1390,3579091739247999860806),(1391,70730683680981960566825122),(1392,572025878663061574),(1393,11843025890646184722440),(1394,15973613677),(1395,1711471770639220828),(1396,8191210155471317213334),(1397,1711437685778513980),(1398,70729281719431206230294685),(1399,4686022485558174400572),(1400,1071976021816303792),(1401,12101519016052702871593),(1402,8302025743849005645984),(1403,3579091739246523301948),(1404,125357748813893),(1405,1026930679088717888),(1406,125909249663172),(1407,188022797295686),(1408,4686035995257544867895),(1409,1071976571437711533),(1410,2924841),(1411,4612235510914550038588),(1412,15973613741),(1413,16711950537),(1414,9298230998519091167436),(1415,125909249663140),(1416,153936527171606),(1417,1396220891536605206),(1418,1445724208050831420),(1419,1544764912113598486),(1420,3726571104148256006182),(1421,3514697),(1422,1040455769877717127),(1423,986407080080064662),(1424,8633945522391034904733),(1425,1531279404817858633),(1426,990895282853224595),(1427,3121493),(1428,218257487577094),(1429,869298093920936096),(1430,1117010918041362486),(1431,16711688375),(1432,9298230998519090905260),(1433,1026930678417629238),(1434,153934379532305),(1435,14020088513049064480837),(1436,21104029996757696461675474497342554118),(1437,14021056828202850025564),(1439,1711498158918287452),(1440,8449455563656272453805),(1441,136901480063140),(1442,103366643876021),(1443,1396170314471628838),(1444,940942028866989159240029577293),(1445,12101532526851584983081),(1446,8633945525140149616802),(1447,8633927506343123763357),(1448,139103590695076),(1449,900812295524917382),(1450,5132038959913071779916913369735302),(1451,1148538865957093533),(1452,101167217918125),(1453,3579091736498750930966),(1454,16711688361),(1455,22078996488),(1456,58654294939654369308502459203673464866),(1457,15237582613718174720038),(1458,38386973864497125750399014),(1459,1121499673590669476),(1460,230901804417072),(1461,92368641007625),(1462,1121500773102297238),(1463,1139536614974136484),(1464,7674624745369370738828),(1465,9371909852130196578344),(1466,140203706269883),(1467,176478126571600),(1468,3579082725450198794288),(1470,828762948695810071),(1471,990912327162527901),(1472,311992929939422362203222278210),(1473,1441187618913329169),(1474,1148554809681100897),(1475,15973589168),(1476,140204511707361),(1477,1040454673789214919),(1478,10920940906132697063462),(1479,579414276066945884368210755729),(1480,136904298913976),(1481,631420149317263367007408242848),(1482,7674638264415596716168),(1483,3137895),(1484,127008962560166),(1485,8302007728900404797638),(1486,127006881996966),(1487,1013430327178879174),(1488,292768064666255368),(1489,2810153),(1490,10367538566328553340936),(1491,140204511600830),(1492,1130533264211607716),(1493,1711471770773463132),(1494,136904298799288),(1495,1616840100485316630),(1496,8301904131263823216797),(1497,1013428677844263072),(1498,896317493198864519),(1499,13171443683126738976776),(1500,2576140873485644109582156943425570),(1501,886468435123296013548869959702),(1502,12654934849062871531528),(1503,130857387729062),(1504,9408893441962145054882),(1505,12581165904211053658180),(1506,881489779466085914582486655044),(1507,8633945524590595031200),(1508,8302007725051778171037),(1509,8302021240249377882269),(1510,71939720212592827265466513),(1511,8633945524590595031185),(1512,8781474434586324025489),(1513,1139531664621764789),(1514,102768029566522674045927492),(1515,8523251547150365376687),(1516,13208765030283403345958),(1517,9224227824150620029085),(1518,7969930299079226622021),(1519,9408708773487305965734),(1520,990895284665188509),(1521,139105000005820),(1522,126458199326803),(1523,9334921797192333410464),(1524,140203706310846),(1525,1022420481855627428),(1526,140204511650014),(1527,124806919266468),(1528,8744770121815262077088),(1529,130856984846512),(1530,99135754491495030840434705),(1531,1135032463845720133),(1532,2109625640725028683870277619466262),(1533,15348186522466875359270),(1534,8191210148874247389329),(1535,7674750854956036792455),(1536,76473782516606729610182818),(1537,1031425481885761669),(1538,8818399452329718202543),(1539,631425893227562073486848860322),(1540,136901815623861),(1541,13208364209916567396390),(1542,1017928977191755954),(1543,1950094376940568624),(1544,1724914395572043824),(1545,8301827554674377588872),(1546,8117414159882596360325),(1547,13208332683068834390054),(1548,8781650092566125265041),(1549,2941239),(1550,1152572103271505107843621441424609285399818035067934228488),(1551,70730462351584870983368866),(1552,7010591510958326341767),(1553,125909249663177),(1554,9224227824150620053661),(1555,130857387729094),(1556,12654934852911363571720),(1557,1720444885033402430),(1558,1148539963522252962),(1559,140204511576127),(1560,11438129865658947002390),(1561,125355601207437),(1562,579421832443704368047410167940),(1563,42041581928447505048841595253553340561),(1564,130870057179807956064346120),(1565,262463237633895816640764067846),(1566,778599035681753901123174434641411603865185205336578211846),(1567,1720444884026376251),(1568,1616826354777866278),(1569,118209647976595),(1570,347129557218599790628833484666825714622502),(1571,6896281736338068330283273264840710),(1572,1148539962515620002),(1573,15090697696477651943432),(1574,77077655076562139230781597),(1575,15090697696477652000802),(1576,4612235516959917588540),(1577,69825498669118),(1578,1531277205727494212),(1579,193522570109019),(1580,140204712845502),(1581,122408425186410819356295234),(1582,1396161518378606614),(1583,3837215531547090034696),(1584,119688342092277903713206338),(1585,105563921317904),(1586,108202698242201285109932073),(1587,573053120275397974171341591750930315157538),(1588,52250093302553666451073392942831008417849528618209562803984154630),(1589,1139548160584687804),(1590,136354408882380),(1591,981897982156210240),(1592,14094708658021262041135),(1593,12101532542245418901545),(1594,9371927887426608054398),(1595,62871559003799854209179781),(1596,1148524020469465233),(1597,1787965339641069591),(1598,3137817),(1599,193522435891280),(1600,208924121587772),(1601,1747431843885957164),(1602,11602029736067825480306511358052560633873868070946),(1603,208915598762076),(1604,11602063208964359515170906635075315605041716731938),(1605,1711436584052072507),(1607,136353871487108),(1608,1720444884831576111),(1609,22817767491),(1611,9150449855054633828516),(1612,130873156764304719021940743),(1613,1148524020469465245),(1614,37480722203628425615786028),(1615,37480722203630075017445425),(1617,37480722217145821701881905),(1618,11252991298412252332066),(1619,421967748591705351620477273124796323086352),(1620,262470492148165809933201719312),(1621,106115490046133),(1622,140204712902839),(1623,1477236208014221353),(1624,631416522539831549666054766754),(1626,11252991316006586122306),(1627,1396146124343336982),(1628,15385134053259932745778),(1629,1333122667058061320),(1630,1711436584051941421),(1631,15385147564608570753101),(1632,4259615213975922570278424086425014243451830306),(1633,13208337187768912715823),(1634,13208337187768711766095),(1635,106115557138556),(1636,1396170314471628822),(1637,1639378441399312433),(1638,1135029716073300092),(1639,140203236393136),(1640,13134568226422474448964),(1641,1139516820879220900),(1643,968378385771675814),(1644,107598235323386772811522116),(1646,1139531664621740196),(1647,1139531664957284516),(1648,210015244607582),(1649,186923151482948),(1650,13134568226422339960883),(1651,140203236507838),(1652,1148544913740849353),(1653,175934544551998),(1654,139104999932013),(1655,12101532530700077023273),(1656,14094897809210108289103),(1657,1441221708136063035),(1659,108312969494662),(1660,881451090740431394915691765796),(1661,99135754568056224505536520),(1662,8634103167071704154212),(1663,940944446718709452741915803692),(1664,1148555359436914878),(1665,15680200863405396246536),(1667,140203236311206),(1668,68916446468900912347807876),(1669,13134824933800324931652),(1670,15385052987366524461133),(1672,5517483923390293037753372413853702),(1673,14093884496543492988990),(1674,140204712902863),(1675,140204712624301),(1676,140204712566957),(1678,932341890627543180),(1680,14021056788618216611917),(1681,9408839382824637448349),(1682,269902968788186869195566759980),(1683,1837529677708247086),(1684,579424855200984272336336240740),(1685,13960085613),(1687,34897589212001704645187982327160547735670066888738),(1688,9334908288592877338781),(1689,23689609224),(1691,122105418783587037975224354),(1693,127008761110703),(1694,77077138531694874660151382),(1696,981902380337037398),(1697,136350247657488),(1698,1950128466028929083),(1699,1416241615450523607874734892459593020142329890),(1700,74961075566961964667256977),(1707,8781690632659889864854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755836,get4 s2755836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aec23b8505158d 0x179442683cd10a6 0x2aa2551c9931162 0x2a8c4c3878902a6) (w 0x310c55e8a4f18ea 0x2a1c4cc88750632 0xc7c1ca85e50eae 0x2a1e1928321064e)) (q (w 0x1d4c554c4a318a9 0x31cc69b846b08e2 0x283c30a87870376 0xe542f286fb0dfe) (w 0x2b1c3a18a86958f 0xd5c6404a878642 0x1f7c4a08c391042 0xc7c37a89910fc6))) (q (q (w 0x2e1444e4821864e 0x2cf60a088af0f12 0x2984497861b0b89 0x24fc3c08b850d86) (w 0x2a1c1c08385195e 0xc7c1938821167a 0x164a2e2c3950bca 0x143c3ab82f50cf2)) (q (w 0x24d22c9c5e518be 0x227e4c28981113e 0x1e1c2ce8ccb18e5 0xa7c3a28749136a) (w 0x2ca43fc872904e6 0x32c1ca85e50b0e 0x2e1444f47f98dc2 0x2a8c5278c74913f)))) (q (q (q (w 0x261c55e83191886 0x1fe444f899910ea 0x317c50d82450b26 0x2a1e37080cb0bca) (w 0x9cc515ca2b0e31 0x54c3fc87290376 0xe542f287891652 0xd623fcc6e10196)) (q (w 0x8fc17d81bb1512 0x2ca43ac87f903ae 0xe542f2878902a6 0x291a1acc6e10196) (w 0x30f4642850d08e2 0x1b8406583950bca 0x1d6432887a68eb3 0x317c50d8359048a))) (q (q (w 0x32c2f28a870f3e 0x24ea3acc5c50dc2 0x544282850f0f0a 0x1c8c50781b91926) (w 0x32bc430878b0f06 0x302c1df47858bca 0x2c6c62583eb0efe 0x1f643f0870314c2)) (q (w 0x102c2f686f50fc6 0x32c1ca85e50eb2 0x102e3c285c50dc2 0x51c65d8b050b41) (w 0x54c0de45c58282 0x1de43be87251a6e 0x31cc1f5846b077e 0x39c37f86150f0e))))) (q (q (q (q (w 0xe542e28321053a 0x5dc0b881790bca 0x1d5c0ea85928eb3 0x1d5e2f283950b8a) (w 0x31a454b846b1a8d 0x17941ca85c50a1a 0x11ac2388aa68efb 0x319a3cfcc53124a)) (q (w 0xd8454b876908d6 0x1e7c286877d18d2 0x17941ca85c518a6 0x1e9e0098c748efb) (w 0x1aec52283cd0d02 0xc6452789931162 0x1e9e4c987a68ff3 0xefc3d4878715e5))) (q (q (w 0x1b2c49087790962 0x1414492846b08e2 0x266443a89870ff2 0x5e43ab889f0efa) (w 0x102c3ac817702e2 0x1fe62f283950b8a 0x227e31483cd0bb5 0x26d41b081a50b41)) (q (w 0x32bc3c587830ede 0x1d643fc8a47870a 0x17941ca85c50816 0x277435989908ff3) (w 0x20844bf87d906de 0x1fe42f885ed0dea 0x1714205816f02f2 0xdbe39d85e5072a)))) (q (q (q (w 0x31ec0ab8ba501cd 0x30b40f787290e22 0xc7c193832112fa 0x24ac44c89751136) (w 0x9cc51581b88817 0x31ec387872902ae 0x24ac44c89750d8e 0x1b8450d82450196)) (q (w 0xd82205cc5f0816 0x1c3c69b815715c6 0x1f7417b86c70da6 0x1b84065850f1602) (w 0x3c694473b864e 0xf346ab47f992ee 0xc6452787f90c52 0x310c39d897b157a))) (q (q (w 0xc9c37080c910d6 0x178c4b98b8512fa 0x24ac44c89750816 0x29e43e4440b928e) (w 0x2a6c2b584510e77 0x2ca45538c6108d6 0x1fe2410cc530722 0x1aec3408c43079a)) (q (w 0x25ec18c8a45149e 0x1e7c43585050a1e 0x25d44bb889b1042 0xc9c4a3892b1132) (w 0x1cc469786d89043 0x270c1938c530a1e 0x293c44f87f88e63 0x1cc44bd8319157a)))))) (q (q (q (q (q (w 0x1c244358c4307ca 0x1db44ee8a150002 0x6b41b087650ece 0x2e144be83271042) (w 0x5e40b8817712e6 0x24ac4a3840b02de 0xac1b789751132 0x197c18a829086df)) (q (w 0x217c44286c1185a 0x9c440487a287cb 0x2a9c14884b10cee 0x249423584711242) (w 0x24d4626891b0a1e 0xf9418f86e10196 0x244c2c3878902a2 0x24544838883170a))) (q (q (w 0x217c2f28917110a 0x1e8c074875487cb 0x12c4384840d18c2 0x248400086d51652) (w 0x1c2665381ba8817 0x2b244df86150bfe 0x1d0c37d86f90dfe 0x11dc23584710816)) (q (w 0x17942878675124a 0x2492205c32d0656 0x1aec23b87318a0a 0x221442683cd107e) (w 0x11dc3844755922e 0x1bfc54b89bf0c2a 0x31ec07384450df2 0x244c3c481530e52)))) (q (q (q (w 0x2af45278c6f0eaa 0xcb4205891b0632 0x245448388830656 0x30f2205c85f0bca) (w 0x30740f68561042a 0x183432f86730d06 0x246c18c86a9148a 0x32c3cf85050a1e)) (q (w 0x247420586e118a6 0x2454483888307ca 0x217c2f28917110a 0x54c2d043e59222) (w 0x17643bc85850e4a 0xfac23583a9077e 0x1bfc4da878718e6 0xcac14e80e70df6))) (q (q (w 0x5c40bc816f0bca 0xf34637429d82ee 0x291452786bb0d02 0x1414287891b0632) (w 0xa743cf8917110a 0x5dc4898b85123a 0x179442f83e502f2 0x241c48a890b15f6)) (q (w 0xac1b789111106 0x185a14ec0330356 0x25f21b7c9bf13ba 0x26d437a43e58ab6) (w 0x2bcc69b87830817 0x1b4c3bf83bf1632 0x17942e287431896 0x102c5634445872a))))) (q (q (q (q (w 0x17942e284450df6 0x2b2c579440b872a 0x10341df86030a0e 0x17941ca877f0ffa) (w 0x32c2c986d5088b 0x76c19086e11436 0x17942e2840b03aa 0x156c4c841d5872a)) (q (w 0x2b1c53b87288817 0x164e1ca85e50b8a 0x1b841ac80cb0ead 0x54c20585930642) (w 0x11ac23881d50f12 0x179454b8c5f0b8a 0x14a453f83950f0a 0xd8450b856683ab))) (q (q (w 0x2a9c222850706b3 0x11c423587571896 0x11162f28395152e 0x11122c9c55b127d) (w 0x5dc0b881790286 0x328c2d244458eb2 0xd842b381a50a0e 0x1b3c4da87690f9a)) (q (w 0x164c3ab84450df6 0x17943ac8a9708d6 0x14a453f840b072a 0xf940ea817702e2) (w 0x1434238856483ab 0x21942ac8a7a87cb 0x1bd4553440b92a2 0x32c3c285e50b8a)))) (q (q (q (w 0x24ac55344458dc2 0x11ac22289751132 0x12bc287850d0816 0x32c3e487d90ace) (w 0x314c5b286e106de 0x102a1b7c529064e 0x14a44a5891f1672 0x11162f28a468817)) (q (w 0x1df437a882719c1 0x102c1ca85e5088a 0x5e40a18529064e 0x2a9a205c17702e2) (w 0x28542b583e508d6 0x20840d683610eda 0x25d4495894712e6 0x50c0bc81770816))) (q (q (w 0x7541938c5306de 0xc6452741d58a52 0x283c3a18c4686df 0x159c3ea87cb0e06) (w 0x31bc1b7891b0a1e 0x11ac23885530ab2 0x241c4418529152e 0x2bec2f2885f122a)) (q (w 0xa740ea89111216 0x2832019c1ab0066 0x1b2407341ab81be 0x30e41b041d58376) (w 0x2e3c11c8b4c853b 0xf960978bcf179a 0x1434205c4750ad9 0x99412c81ec888b))))))) (q (q (q (q (q (q (w 0x5340a4828a8acb 0x171668c83368b27 0x189230bc65f051d 0xb2433546c9900a) (w 0xce01580330e13 0x1d5626b86610bb1 0x1b623abc50f1205 0xdea3acc92d05e6)) (q (w 0x19d4644477d84da 0xf041e48c348f0b 0xa4461980fe8f3f 0x1d944df82a08ff3) (w 0x209e4f983629043 0x27ce1e4805f0801 0x285e52583a707fd 0x66a069c32701a5))) (q (q (w 0x28ae2ec85d5046a 0x6b4523c6cf16d1 0x6c43c286e101ce 0x16323c2c50f064e) (w 0x6c1fc458d8bee 0xe9c1fc4a4b8802 0x34c3b2836094ef 0x1c740dd4a79864e)) (q (w 0x29ee4df82a48e3b 0x1a9a53fc2f30d31 0x1aca21bc437086a 0x31ac50f4a8793ba) (w 0x2b1e30d8c0a9547 0xcc565c4dd0cd1 0x38426a40338056 0x12a41c543c98792)))) (q (q (q (w 0x159c4fe86b095c7 0x2c6633a86b093fb 0x6aa59cc2c90cd9 0xd2435f4b3d84ee) (w 0x99c12d86e303da 0x2da63168b0c96cb 0xa125bdcc2f1889 0xa1601586690066)) (q (w 0x2dee32f866516f5 0x2e3e12d808d016d 0x2e9631783510d7d 0x2f361608c071811) (w 0xa325e7c34b17ad 0xabc47a4bd7969e 0x1922603c0330056 0x202c4ac4b6596ca))) (q (q (w 0x210c24c8b650c4e 0x224c4ae804d00a6 0xf744ad89231122 0x1dbc11e829c983b) (w 0x159c6a087d5098e 0x2e14294855d0aaa 0x1fbc64c880a853b 0x219c30d8c4d14c6)) (q (w 0x257411e824b0c92 0x159c294895b1126 0x248c5b0856d08d2 0x2b1a405c50f1122) (w 0xc7c61c86c30fde 0x202a563c1791436 0x159c2948ac716f6 0x25642c6817916c2))))) (q (q (q (q (w 0xf744918891053a 0x301c015850f183a 0xcc4ab890d050a 0x270c11e878e853b) (w 0x1f2c263876f0e06 0x15542b38d410faa 0x25645c285290aba 0x2244287829d0bc2)) (q (w 0x2434603895b1246 0x2584015803312ae 0x5c4280429d8066 0x28546898aeb1a5e) (w 0x1d9c3b689dd1386 0x32c3b083610eca 0x143c3c281b10fba 0xa744b183270cea))) (q (q (w 0x301c4ad89231122 0xcc4ab8961121a 0x313c11e8a468363 0x11fc318840d0c92) (w 0x18346a081ed088e 0x291435486830d02 0x219c193836f0632 0x34f4286850712c6)) (q (w 0x2244449895d0a0a 0x199a14ec95b1246 0x163413c89ed09ea 0x189c6008aab1a82) (w 0x1924305862f0c5a 0x92c42184990c96 0x19fc449895d047a 0xc7c2948358898f)))) (q (q (q (w 0x35021acc98f153e 0x27b4551866709ea 0x3004555858d04f2 0xd64317862d0c4e) (w 0x224c4ae867f098e 0x35043188c0086b3 0xa4434d851b04f2 0x182c449895d19ba)) (q (w 0x4a463b816b0632 0x1924433860d0932 0x92c42184990c96 0xa140d881a3047a) (w 0x168a263c033121a 0x195c3298a330352 0x1eac68684270962 0x15b4594853318c2))) (q (q (w 0x1b3c50a87430ace 0x1da43b68a0f136a 0x314c26383610ece 0xa741ac8963064e) (w 0x255c4ad89231122 0x301c1428033121a 0xac38480338362 0x6a63bf83be8057)) (q (w 0x15aa142c05519f5 0xa7623583e7089e 0xd821acc3e301cd 0x17f42ce43e39986) (w 0x9540f644c78726 0x14063228b7504c2 0x15aa3b0c3a907d1 0x189c2804785998a)))))) (q (q (q (q (q (w 0xeee01883ba8a03 0x18041cc87770ff5 0x17f41cb89ae8eef 0x9323c7c9c3141e) (w 0x5fc14f47ab994a 0x60415147dd864a 0x1cb439486d318f6 0x113422485c09017)) (q (w 0x18923c2c78512bb 0x5c05b4aa38ffe 0x9241b14ac78172 0x2dee0c482b296c3) (w 0xede1db81810b8d 0x552600c551099d 0x174c2eb4c0783fa 0x307635585d50ba7))) (q (q (w 0x30be36887f70c01 0x20a61ac4770ad5 0x5e05b80b9002e 0x1534041c47d0b01) (w 0x30f63c6882a9873 0x1a82622c45d07b5 0xcf41884c478c0a 0x2b4c41786b28623)) (q (w 0x235e31388d69897 0x192a58ec0371639 0x27ec25d4c4f8c0e 0x18fc50f49fb8ace) (w 0x263c317830106e6 0x1edc19b837498ab 0x2fbe5f785aa866f 0xe6636387730731)))) (q (q (q (w 0x2ea3b9c9c50d31 0x5942d449c580ea 0x29c2eb4c5f8c12 0x162c2d44c678baa) (w 0x31ae2c585a698d3 0x1e4a602c2391809 0x22f263ac0d501b6 0x30845b64c8589ba)) (q (w 0x171462a4c2184ee 0x2b0e561856698ab 0x1b52644c58b18cd 0x1e442068863019a) (w 0x323650385c090c7 0x55464ac7110f21 0x328650385c69933 0x1b8a651c4dd0cdd))) (q (q (w 0xd1c36186c1180a 0x329e5438818994b 0x192a657c2290339 0x2a544164cb3892a) (w 0x2e5c3594cc387de 0x2d0618a8b40998b 0x142429584a513f5 0x32f665e83629997)) (q (w 0x5fc61d4cd585ee 0x160261dc2a50542 0x33d626c8cdb892a 0x33ee0a18145053d) (w 0x24aa682c0cf0979 0xb1c5144d0f8b46 0x346e2c586669453 0x22e2649c50f1925))))) (q (q (q (q (w 0x347e16580e700b2 0x2752694c4df13f1 0x3412696c531064e 0x1b0a697c3830702) (w 0x13642bc4d358c5e 0x2b9c1484d39892a 0x34f624d857e95cf 0x18cc69fc3c30ba9)) (q (w 0x352e2a586c29a8f 0x11dc4924d4d8c5a 0x354610681689a9f 0x31926a9c3130d51) (w 0xa4a632c3850702 0x1b0a6aac15f058e 0x15743614d578a9e 0x292c53b4d598c5a))) (q (q (w 0x356e40887b894ef 0x33c55c853113a9 0x226aec3830702 0x100c1ff8455086e) (w 0x35740b3803287ff 0xa3416582911172 0xce48383270632 0x2e9a21bc67f1749)) (q (w 0x23526aec67f06a2 0xb241464d5f8632 0x358e3c687449ac3 0x73a6afcd5f10c1) (w 0x178c6324d6584d6 0x2086410835c9acf 0x34ba6b4c24b06c1 0x35ae64987a31376)))) (q (q (q (w 0x2bca6b6c6751445 0x15fa6b7c7ed1636 0x33c68f4d718272 0x136c26f8923123e) (w 0x35ce33489369a3f 0x16026bac4db0cd1 0x10c2684d778262 0xf3c26a4d79899e)) (q (w 0x296c46a4d7b81ba 0x359c6bfc8b91afb 0x360664987a314c2 0x16aa6c1c0dd09ad) (w 0x123c2c14d858746 0x362630d85da9b0f 0x1ee43818d1f0cd5 0x138468fc8d51a5e))) (q (q (w 0x189c60e4d8b9246 0x363e3138c889b1b 0x189c35f865b1839 0x364e14485a89b23) (w 0x1540734d958d46 0x27e628289f89b2f 0x35e21e7c3cf09ad 0x2fc43544d998cba)) (q (w 0x366e2a48a2097e3 0x28a26cec4890af5 0x18141274d9f861a 0x36861158646849f) (w 0x299a6d1c58b0b55 0xf1c2ed4a678a7e 0x369e03b81049b4b 0x36a628f812d0af5)))))))) (q (q (q (q (q (q (q (w 0x35da6d5c3270541 0x129c6bc4d778a9e 0x136c68f89229b5b 0x347e49b8d7311de) (w 0x23ba6b9c9ff0d6d 0x248c68f89271ad6 0x19fc5f14d6b9596 0x26c4495893f1b5f)) (q (w 0xe0463281790bc2 0x26c668f892711de 0x287c5f185fb1a1d 0x31961c2837f0cfe) (w 0x30740a886630521 0x34b449f862718ca 0x35f445c89b1125e 0x1ed44da87eb11aa))) (q (q (w 0x33c6978d5f0f62 0x249c4778d6b1276 0x26c656589231a3e 0x241c33582c911a9) (w 0x1dc05d49b19362 0x362c3344c658926 0x343e4d888ef0966 0x24ec697c319145d)) (q (w 0x24ea6afc5050a1e 0x35ae179831903fe 0x24bc4ee88bb1911 0x324c33a8d810f46) (w 0x347c49389b1123e 0xcc1d148bb91de 0x2f8c32d865f0b4e 0x22ec49d860506de)))) (q (q (q (w 0x241c1938d5f1ad6 0x218446a802b0e12 0x347c49388ef1a1e 0xc645f140339362) (w 0x363c49748bb8cfe 0x324c3d18a611ace 0x343c01588bb1276 0x347c49388ef10c2)) (q (w 0x24fc46a89b1123e 0x1922019cd7f0066 0x1164321486188fe 0x221c3d548ef8c96) (w 0xcc49b47ab9266 0x221e31886428067 0x2c7a483c62d0c91 0x129c268491f894e))) (q (q (w 0x16ac6a885a6925f 0x26c630485ae9267 0x2c7e2ce850519d9 0x3452649c61b131d) (w 0x14a42bf4ced8a96 0x16a2687c4b90936 0xd3c15d4d1f8c12 0x357e18c82909aa3)) (q (w 0xfe4525843b074d 0x103c2418b689acf 0x35ae4ec82a296d3 0x2d3c612c3491849) (w 0x99c12d81ed0dc6 0x13441e98ae29afb 0x1dc0804ae389aa 0x9e414541018a3e))))) (q (q (q (q (w 0xe41ed428b82be 0x35fe1fc840308be 0x305c1d781a707d5 0x10bc275840c834f) (w 0x143c33a89c6885f 0x5a60108168938f 0x16a4104c5a70412 0x181451786a10cb6)) (q (w 0x362e18c885e9b03 0x36c60e882290399 0x17042e382210305 0x36ce2408c188307) (w 0x36d6287867513f9 0x23c60f68ac111e1 0x299a6dbc50f0db1 0x3d2533c517094e))) (q (q (w 0xd1c4c740f585d2 0x33c4ec82a09b73 0x7b26ddc9bb137e 0x1a94350820f05c6) (w 0x30062538c009b7b 0x1a8a6dfc72f1a4d 0x14926e0c65b0626 0x2cc103848d143e)) (q (w 0x42407881170162 0x2d3c5e0807501fe 0x22bc09486c106a2 0x14a42988855106a) (w 0x39c4d5804900a6 0x1e343808ad30ce6 0x33c15187450e96 0x137444a88910942)))) (q (q (q (w 0x21fc43b866909be 0x5140a182c10596 0x2c60a388a1027e 0xd9a09fc50f13f5) (w 0x2ebc2e343678942 0x2ebe15788a6906b 0xae26e1c3950b41 0x371e0c48dc58696)) (q (w 0x12ea5dfc197177d 0x182c50f4a1d943a 0x372e3028c689b93 0xe8a6e6c709114d) (w 0x169c28e8dcf82ce 0x162c51786050b52 0x178c2f2889d1132 0x19ac1658877111a))) (q (q (w 0x37464538b0b114e 0x22626e9cb0b114d 0x178c2f2889d1b96 0x37441448dd3111a) (w 0x229c33582cb10ee 0x19fc53688549133 0x1c644df8a85115e 0x5040a281430372)) (q (w 0x19ac16588771132 0x2ebc43f8dcd1106 0x2c2c4464899914e 0xb2c43b889900b2) (w 0xa8a44cc8a70cd6 0x2c5c25d4dcd819e 0x12fe06784be962f 0x324a6e8c0b10cd5)))))) (q (q (q (q (q (w 0x33ec2e188af063e 0x1c644df8a61150a 0x22342f180590372 0x5140a1889d1ba2) (w 0xb2444181470282 0x21fc52d88770cd6 0x241d14141975e 0xdbc3148abd0b4e)) (q (w 0x162c45088550c0a 0x215644c88951912 0x2152450c16516dd 0x21dc448802b09ba) (w 0x19a444c889514b6 0x2c444641418282 0x1d2c38080e700b2 0x19ac0a080cf0546))) (q (q (w 0x2ebc43f81450286 0x263a058ca5b10ee 0x2c445341418c4e 0x186c29486c28163) (w 0x170c088831f115e 0x298450a8cfb150a 0x32ec38c8721137e 0x19a426e888d00b2)) (q (w 0x21fc0a381450286 0x22ac1658877175e 0x220c6ba88950162 0x2b2c44641478592) (w 0xb2c43b81470bc6 0xc9c55086b2828f 0x5140a18675150a 0x2c44558baf10fe)))) (q (q (q (w 0x215431388ae90ab 0x51c44e8c890c36 0x220c6ba88950362 0x2c416582c910ee) (w 0x197426b40b18966 0xea449841478d8a 0x2c6058866a8363 0x50e0a281431b99)) (q (w 0x51633a85310d61 0x39c02c8a5b10ed 0x33c0a1874b0e02 0x2c44488dd1111a) (w 0x1a4a058cbaf10fe 0x181c1d141438c02 0x21de23b856c90ab 0x135a43fc18d1739))) (q (q (w 0x189c59848838192 0x1edc5c98b4c911b 0x2c44534337866e 0x224622f83d48163) (w 0x18b443048958bae 0x2c6058887a90c3 0x1a9243dc2c50cd5 0x115c2c148998a42)) (q (w 0x229e13e8bda913b 0x18ea455c4690ad5 0x22be321864b08b2 0x148c498c0210745) (w 0x263e35485a90b4e 0x293a5c9c51d17e1 0x1a2c3334b9d8626 0x30e17780c301e2))))) (q (q (q (q (w 0x2ebe09b849718ed 0x30821c2c3850b11 0x13646cd45898582 0x30861368c7897e3) (w 0x10ba080c1370201 0x144c3c7442f8bd6 0x2da620d8b688f1f 0x1e22639c5e518e5)) (q (w 0x4ac61b47898bc2 0x3ee09480fa986f 0x1332531c5e114c5 0x144c65f4415882a) (w 0x31e62128d0c899b 0x34825a4c4251691 0xc4c61b4c938a26 0x232c034884e986f))) (q (q (w 0x232c03089389977 0x10e421e8104997f 0x334e0ac8cd299f7 0x3436283850d0819) (w 0x29a2690c5211a5d 0xcb46174a698026 0x1a444d4820105ae 0x2b4c4e1882f190e)) (q (w 0xe5406789ab0f62 0x2022617c0b10722 0xebc14c86d5070a 0x12e425d89a90762) (w 0xa5401989bb13ba 0x30bc34a42998162 0x12841ca82991032 0xcb41008dbe8533)))) (q (q (q (w 0x1a541d583af05ae 0x26a43588ce10d22 0x26ec4ee88230972 0xa6425887a314b2) (w 0x12c214cc0b10942 0x12841ca83859576 0xe6605883989577 0x2472617c2670c95)) (q (w 0x22142948531126a 0x4b40844d2f922e 0x18a46334d9b9866 0x5e428d891318de) (w 0x197c33182a3148a 0x1eba6dfc36f04e2 0x2e2c31483fd1612 0x146c52247af88fe))) (q (q (w 0x14c0db4dcd8d02 0x5442f081790f72 0x337448989ab107e 0x34bc067823d04b6) (w 0x243c486864918ce 0x244426f84dd08fe 0xb2c45b8631145e 0x33720dbc2c111da)) (q (w 0x244457d878902a2 0x2d526e8c90b00b2 0x1aec2eb845507a2 0x19a40db8dd11226) (w 0x18c45178917110a 0xb0447682cb116e 0x1a0c30681ed0cd6 0x2914354865b0cba))))))) (q (q (q (q (q (q (w 0x6de18c8917110a 0x18145f1865b0b51 0x196c26e898e96ab 0xac3028be30cd2) (w 0xb2c45b8319121a 0x6dc290890f0cd6 0x37466e6836f18de 0x263c31883f70c81)) (q (w 0x196c0f686690b4e 0x18141278be302ca 0x298c489498f8632 0x19a432087af0c36) (w 0x11fc48888b70d36 0x1ebc2c686668d37 0x1400c83ff095a 0x1a6c351860d02d6))) (q (q (w 0x2c8c258890b071e 0x36fc148898f1222 0x1ed44cf8a0f0fd6 0x33c4d587b90f62) (w 0x37442598d2f0942 0x22dc18c8917110a 0x19ac16088ed0596 0x6dc290890f0a0a)) (q (w 0x6de6e6836f18de 0x1e1c3ef81a70b41 0x2c8c3d187a914c2 0x1aa21ffc5870942) (w 0xb04337469b8876 0x26fc4dd8d6a8f5f 0x6de0db885e931f 0x1392697c4391261)))) (q (q (q (w 0x35ae2be857f092a 0x26aa6dfc34f0d81 0x1eac39b49d193a2 0xa7a39bc0b1049a) (w 0x170a3d5c2d705b2 0x86c10c8b47968e 0x37461d785c08433 0x25dc67e4dd38b0e)) (q (w 0x1d3c3e0853a92ef 0x12f23e0c93f1322 0x26f46824cfd875e 0x375e25384d69bab) (w 0xe64206850b0961 0x12c26ecc0b10daa 0x270c5078513166e 0x7c60f881569bb7))) (q (q (w 0x15f26eec6350d89 0x147c2bf489d913a 0xd0c5d34ddf891e 0x378e17b86949bc3) (w 0xef26f2c131023d 0x14dc51a4de78efe 0x159a6f4c0b10a6a 0x2ee26f5c56b084a)) (q (w 0x2c449e4bb98162 0x1b1e05886c6927b 0x1b2a000c0b10001 0x2c449046cb8162) (w 0x1b5605886d49243 0x1b4a594c0b11651 0x2c439646d38162 0x1cbe058872e8e5b))))) (q (q (q (q (w 0x1b42394c0b10e51 0x2c439246d18162 0x77605881dc8e4b 0x330237bc0b10ded) (w 0x2c451a4cc18162 0x1c9e0588726946b 0x1d6a69bc0b11a6d 0x2c4553475b8162)) (q (w 0x31ee0588c7a954f 0x30ea405c0b11015 0x2c44314c3b8162 0x218e234864a8163) (w 0x37b636987170309 0x1b4c3964def8b6e 0x32a41248a349be3 0x37d632a85ca9be7))) (q (q (w 0x19126fbc63b0c89 0x1b926fcc20d0406 0x1fca02dc05b0d8e 0x25ac0098009001e) (w 0x182c24586408dcb 0xd8c1908d369bf7 0xeac1f34dfd86ba 0xbfc5d84dff88d6)) (q (w 0xa8c32a85c29763 0x1342700c99f14c2 0x422701c4a901b2 0x1a6a087c107021e) (w 0x640e4469b8872 0x83c0844e05839e 0x52c56f4e078422 0x2ede5db859c95bf)))) (q (q (q (w 0x81e107820706ed 0x1e420eec1dd0661 0x188a198c52f0a56 0x62456c4e098436) (w 0x2b6616282b9056a 0x16a2705c391154d 0x1752706c5a71262 0x17d4707c5d7008a)) (q (w 0x1dc41de4e118bee 0xf4c6c143bd8f22 0x19d429882988ee3 0x360e5dc86b28533) (w 0x2392709c6551ba1 0x19ac4c54e158592 0x385c70a898a9c2f 0x379e36a8de69c2b))) (q (q (w 0x169a693c72f1a4d 0xa420b4c5a902d2 0x126c3204e1785e6 0x17d4633896b1c33) (w 0x2b1270dc5f70be6 0x29e270ec043007e 0x262a53cc531019e 0x38540f2826f1c36)) (q (w 0x319c4c54e1b83d6 0x387e2fb85f512d6 0xf52710cc5d1a09 0x70c33884db09be) (w 0x262c2eb8e110baa 0x386c2fb841b0bea 0x8042cf441b9c3e 0x296c47241f983f2)))))) (q (q (q (q (q (w 0xb0447245f79316 0x239602c8a1a8ce3 0x19c447f8179064e 0x190424c894d0bc6) (w 0x245c11e85f30bea 0x9bc464841b1302 0x19ac0f58e1503ca 0xbdc51a441b8bee)) (q (w 0x262a464c2f50ce3 0x32415d441b8836 0x17d470c48ff863e 0x3445dd494d8be6) (w 0x11a452449818772 0x1af4320831f0a52 0x264c4a6896b0d7e 0x7942fb826f0836))) (q (q (w 0x17cc0f585f50bf2 0x79670a8917047a 0x7ae33b850b0d21 0x6f220dc179053d) (w 0x1141eb45f780b2 0x245e2f183fe8bf3 0x7942f985f50c85 0x276440986b683cb)) (q (w 0x14c406783271a5a 0x60c36987168be7 0x17d625084b08307 0x25362ce86db07cd) (w 0x204e4ea89d91025 0x25ae19380cf1ada 0x1a444c5cb271645 0xd8c54481bc9327)))) (q (q (q (w 0xfe01f83d69493 0x167225fc531097d 0xa7a544c5a1180e 0x18743584b2784e6) (w 0x17fc64c4bbb8a66 0x32662858ce2980f 0x14d425c4ce3872a 0x1fda708c3af094a)) (q (w 0x9140de4e158da2 0x1e6c23d4e1982a6 0xe4c66c856c8f37 0xc8c61f4e1b88e2) (w 0x388e110872e9c3f 0x1a4257ac4d915e9 0x1641f74e258a26 0x1ca40bb8b289c4f))) (q (q (w 0x19dc27586909c53 0x38b606686d49c57 0x2b6a717c50d0ad9 0x2b6e0678029004e) (w 0x1cb22d2c1550b49 0x492718c3290646 0x12846ed4e338132 0x354e2908d529c6b)) (q (w 0x102a71bc64d0b85 0xc941b0440b8a22 0x26060c089809c73 0x38ee10e82250b85) (w 0x282a71ec01b0745 0xa402d4a0b872a 0x38fe2a78cac80b7 0x38b436a83b90979))))) (q (q (q (q (w 0xe5c66c84b09c83 0x12e42288b1899b3 0x1efc28a4e438a6e 0x153c69e45158ea2) (w 0x39162ff86928f7f 0x362a723c3970961 0x14846b54d8b861a 0x19cc3584e498272)) (q (w 0x19e40a14e4b8d4e 0x19e434941438fee 0x393e19386b29c9b 0x7c60dc81f10375) (w 0x1d7417c81d3065d 0xbe636586d30ebe 0xcbe4688a0d11d5 0x23aa365c54f1ad5))) (q (q (w 0x234447488dd1c7e 0x9d636982748ebf 0x348e691830f1859 0x14dc33a8e350819) (w 0x378c3004e3f8a6a 0x394e70c8e309ca3 0x1b2a722c2f71c89 0xbd472646cb825a)) (q (w 0x395e1d58aa69cab 0x342a72cc1990bb1 0x342e3548cdd0bf6 0x396e2f885ef1011) (w 0x1032120c2410e51 0x1ad4228867b8cf6 0x184c2d64e5d8d6e 0x19f416b86b49cbf)))) (q (q (q (w 0x398e3138c269cc3 0x3996289850b0f21 0x222120c2470481 0xb7c40440898446) (w 0x19443484223853e 0x23841a1814085bf 0xe441d88e569ccf 0x39ae0968d6a9cd3)) (q (w 0x1802736c33d1281 0x39c634c8e6f8856 0x162c739c6270bad 0xec402883ea9ceb) (w 0x234473688d280a3 0x196c2d34e6d91d6 0x23ac73a88e09cef 0x39d44c24e7991be))) (q (q (w 0x234a73dc16f02f2 0x7940f64e679cce 0x27a60f289e883db 0x2c82566c1e51599) (w 0x7945984b2183ca 0x2b060f28ac09663 0x2d325a7c1e5169d 0x79417f4b4d83ca)) (q (w 0xa1e0f2828685ff 0x2f1a586c1e51619 0x7945004bc783ca 0x29360f28a4c9403) (w 0x307a1a3c1e5068d 0x7941804c1f83ca 0x2aae0f28aaa8603 0x225e0c1e51781))))))))) (q (q (q (q (q (q (q (q (w 0x79461b400983ca 0x95e0f28256986f 0x4a007c1e5001d 0x794373401383ca) (w 0x24d60f289348dcf 0x3ea35dc1e50d75 0x79462640fb83ca 0x2f5e0f28bd6989b)) (q (w 0x140262ac1e518a9 0x7941f2450183ca 0x15960f2856487cb 0x2f325b2c1e516c9) (w 0x79419b4bcd83ca 0x17160f285c4866f 0xc4246bc1e511ad 0x794576431183ca))) (q (q (w 0x1e7e0f2879e95db 0x36f2652c1e51949 0x7946dc4dbd83ca 0x35f60f28d7c9b73) (w 0x29a2478c1e511e1 0x7944464a6983ca 0x2b660f28ad8911b 0x2b7a5d8c1e51761)) (q (w 0x9cc40441e583ca 0x88e13982229013 0x18020fec1fd02ad 0x19e44044adf8402) (w 0x39f600488009013 0x1cb273fc0db0571 0x1b446414e81864a 0x2400987d29907)))) (q (q (q (w 0x3a1600987ba9d07 0x24009800f0fad 0x3a2632d86bc9d0f 0x318c097812b1065) (w 0x3a2e1a782b298c7 0x17261dc81810b91 0x28a2746c61b0c91 0x2c8a514c30b0272)) (q (w 0x112c1f34e8f941e 0x1edc60f4e91889e 0x27bc67e4e9384d2 0x2fbe0af8bee9d2b) (w 0x39f6009800f1cf9 0x26c268fc15b1a3d 0x29fc14849b182b6 0x16ac2d786630bf6))) (q (q (w 0x1014203853a94ff 0x164c2e28a3a880b 0x4c3c9453b861a 0x2e945e04a3b8012) (w 0x3a661a88d349d2f 0x1b1274dc35103d9 0x28de32f8279146e 0x3a766458cd50e59)) (q (w 0x3a1274fc0730045 0x1012742c009001e 0x18bc55544058f8e 0x2c4e5898ba69d43) (w 0xa3a751c3b10979 0x1682752c14d0292 0xd443614ea78b0e 0x37761a88ddc9d53))))) (q (q (q (q (w 0x1d7a751c0d11d45 0x4b442d475f8d1a 0x3ab602580e69d57 0x3abe12a826103d9) (w 0x7b2758c0ef03d9 0x29b2759c34b068a 0xbb450c4eb58cbe 0x192c1178aaa9433)) (q (w 0x182c2458dfb0d46 0x15542ae8c6e9d6f 0x3abc31786469d73 0x1a8c21a83051556) (w 0x3aee33f860b0d42 0x286275ec00f1001 0x13c250cc0c904ee 0x157437244f18cee))) (q (q (w 0x3c51d4ebf8aaa 0x3a0e0078e829477 0x612199c33303d9 0x11242064ec1843a) (w 0x15ac62b8deb1c5a 0xa32761c3810a62 0x63c73f4eb59d6a 0x3b1634181ec9cff)) (q (w 0x2a3a199c3390665 0x36c3f943398a16 0x8943114ec781aa 0x3b2e716840c9d93) (w 0x161c66c4ecd8a16 0x3ad2767c9b5141e 0x38241ad4eb58632 0x120c2bf4ed18d66)))) (q (q (q (w 0x3acc57481ec9da7 0x3b5e1348b209dab 0x3992576c12d15d9 0x2ef425c4ed99652) (w 0x181473b4edb875e 0x3a4a76ecc471cef 0x2d0c4544edf8266 0x2dea770c14910fa)) (q (w 0xa345ac8b4f1d66 0x35449c4b7b84ee 0x281c60b4ee381b6 0x2eb446c4ee599fa) (w 0x2dec43d88e69dcf 0x22542ec4b7b9dc2 0x2db406a8014912b 0x3acc0ae8e7f10e2))) (q (q (w 0x216c13b8b59051e 0x33f200acb7b1dc2 0x238441489eb140e 0x19ac4734a0787ba) (w 0x26ac76184b896f7 0x39fe2508ad3142a 0x3a4a761c2011905 0x1ec07f4e9393e2)) (q (w 0x3bae0ad8b6e9dd3 0x3bb616282bf11cd 0x1544274015802a 0x11a44068abb090a) (w 0x160428285190a3e 0x13944b585290afa 0x3bbe4a784b3025a 0x38fc5698ea30da9)))))) (q (q (q (q (q (w 0x3bc625087450e96 0x3bce7578cbf039d 0x22a40d180ef017a 0x2040348d649deb) (w 0x3bd407f81030882 0x8cc118812280d3 0x3a4e74989189acb 0x4fe2508531027d)) (q (w 0x2e82777ceef10e1 0x2d3c12a81cf0092 0x1a25d0c8a905e6 0x2e844d3829302b2) (w 0x2404193812d0192 0xa346b28b4e80d3 0x104071827b017a 0x4b44b5852900d2))) (q (q (w 0x24042598eef1152 0x4fc4b68e9310e2 0x1a600a88a90192 0x203205ec62b0bad) (w 0x377c2418d658a32 0x14a4749c5810afa 0x4b425984e512d6 0x8cc11881249ddf)) (q (w 0x3bd64548b4f1742 0x68c07780ed1de5 0x2d141a94ef39152 0x3bcc08f8121046e) (w 0xd5435589a7025a 0x33c4b585291dea 0x8de4808327025a 0x24e2779c3b90da9)))) (q (q (q (w 0x3bcc4c181931472 0x1d2c71f8ad3097a 0x8dc0b782a50e8a 0x25ac2948ef5134e) (w 0x12840968eef019e 0x8de48083270066 0x3bbe4b680cf027d 0x1a400a8901046e)) (q (w 0x22a476f406990e2 0x240403489191dde 0x2da46b24069802a 0x309211bcd6b1bbe) (w 0x5ca612c1ed0dc6 0x5ce0c68ddd0c6a 0x3b7e096854f046d 0x265c346858f0966))) (q (q (w 0x147c4064eef80d2 0x3a4c2c1854b0a82 0x34141ac856c9de7 0x1ec41acc7cb019e) (w 0x253c1ca87590df6 0x25b428789010942 0x1db466a8a348eb3 0x1c0419089c3099a)) (q (w 0x39c3708ef58df6 0x36c40e4804902de 0x34126d8c255042a 0x5bc1d48ef79942) (w 0x2e8250bc1cf142e 0x1240e080e71dea 0x9546d8815d142e 0x2d3c10a858f0942))))) (q (q (q (q (w 0x5cc4c185871152 0x14a466588a9169e 0x143c25089fb0a5e 0x9741288c248383) (w 0xc2c1a1812b06e2 0x28fc61243719232 0x62c0e74a179152 0x24e465f8a1704aa)) (q (w 0x33c0e089a71472 0x240401981a309c6 0xdc43ac896d0966 0x265c00a88a91dde) (w 0xd7a034c87100d2 0x202451a83250486 0x213c3ea87c90ede 0x70623484990ada))) (q (q (w 0x2d20e7c2691961 0x203205ac6810a9a 0x2d46b5435f8a9a 0x4b44ca831914da) (w 0xdc62a68ed2816b 0x21c43acc5210169 0x285e4ca84b312da 0x26aa51fc5551019)) (q (w 0x21c25d0c5311a5a 0x3a62522c505148a 0x27ec18c8c250a52 0x128468c8a4510e2) (w 0x265c658c67f1152 0x240450b80cf1742 0xc644384a17932a 0x128474a8b229b63)))) (q (q (q (w 0x24644f88d9e9d2b 0x29144178ad69ddf 0xc7c4d589fb15a6 0x9a44cb83730a62) (w 0x14ee18684a10a76 0x246256bc4a113f5 0x33c4ca8eef0a76 0x24040348a170a77)) (q (w 0x1243704069802a 0xc9c6ab8996942f 0x5bc11a8231142e 0x2d3c12a81d10392) (w 0x21c40af82931152 0x33c4b689791202 0xd4451b4a179202 0xa4c1478b4f062a))) (q (q (w 0x265c43889fb0a52 0x57c45484a1027e 0x240450b80cf0a1e 0x285e0348979002a) (w 0x73a514ca2910e1 0x2b5c4cb85290686 0x28a44b6850f027e 0x33c50b89191152)) (q (w 0xa4a09fc0151202 0x25e40af88710632 0x184c0f641cf932a 0x265c45d8870942f) (w 0x8ac0924a299742 0x2dbe5b781ec9ddf 0x73a77ac4390745 0x2dba034c069027e))))))) (q (q (q (q (q (q (w 0x8a4555828b17d6 0x1a5209fc1cd03a2 0x143c14c41cd9316 0x10344c086d4839f) (w 0x2ca4198428b933a 0x2f145288bd48533 0x1a633580689303 0x4fe0af8a5d027d)) (q (w 0x20424c5cce50541 0x26763d688118caa 0xa9468280311bcd 0x1f8c3ec899f1376) (w 0x3ad44324a51819e 0xee40c082a694bb 0x9cc61e8c3e96df 0x6046504bc58cfa))) (q (q (w 0x2a9c5eace410772 0x141c28684a11a1a 0x32861d48d04987b 0xa92672c0cf1741) (w 0x33c193896b1de2 0x20a45de8cfc9d6b 0x4a778c8d911c2 0x38fa77cc5190a3e)) (q (w 0x33f45b787b10daa 0x236406784a111c2 0x2dea71fc32712d6 0x2dbc705406980d2) (w 0x216a77dc0cf0942 0x2f0c2584ed79dae 0x2f562c38bd49787 0x12c2502c5291409)))) (q (q (q (w 0xc4c4694b1f963e 0x2e844694efd90b6 0x2a9a77fc8d1019e 0x12840678b6f0a26) (w 0x27744048d829e03 0x2f0c3d185ff0bfa 0x360e33a85870962 0x3c046c18397154d)) (q (w 0x2dbc44585350a6e 0x360e2508327019e 0x3a5428280b510e1 0x2fca05ac0cf0966) (w 0x3abc0f6880d0c62 0x1aa434186810c16 0x125453a88a90d4a 0x29d4290887094eb))) (q (q (w 0x26546d880b5129e 0xb1c48c80331b06 0x1a416580151202 0x21c40968e92816b) (w 0x222c29484b309ca 0x16925f9c0cf064e 0x29ea2d2c2f70d1e 0x3b44311876502fa)) (q (w 0x341253dc3270d66 0x267c3d982a50062 0x29ec6c1c831105a 0x128436a8a510b4a) (w 0x33c193888b0a6e 0x1c4440184af0cea 0x144c732840d0ea6 0xc9c44585350a6e))))) (q (q (q (q (w 0x36c453a4ed1819e 0xf742828ed1132a 0x246448080b517e6 0x1a40d182cb058e) (w 0x37a253ac0150066 0x322c6f182210bfa 0x208c15286b30d22 0x1e8c52c899f13ba)) (q (w 0x36c633a83270f5a 0x19141d481c30bb5 0x242456985fb1a0a 0x55415287450e96) (w 0x186c31182f702fa 0x33c0d186b314f6 0x200c6c18675064e 0x10343a987150daa))) (q (q (w 0x12846d884b1072e 0x222c29a85370066 0x33c1638919064e 0xb2c4c180151202) (w 0x1d644ca4a7b80d2 0x125453a887114f6 0xb1c48c80b517e6 0xb2c00a89010966)) (q (w 0xb2c4b6897900d2 0x17fc61d40b580d2 0x1ec44cf89b50b3a 0x3c041da8d050f72) (w 0x142c06784a116de 0x3b7c4384a758b0e 0x265c4b684b30d1a 0x29b44384a7b8596)))) (q (q (q (w 0x25b453d89950cfe 0x1a405a82cb132e 0x2c8c4f78ea2816b 0x26742d049ef8942) (w 0x5f4113499d8962 0x1f2451a80870486 0x12642b682f5109e 0x164428084690382)) (q (w 0x3322043c8a90bf6 0x21c484859f0e8a 0x30940f78155133a 0x253c5288173169e) (w 0x2f54310898313de 0x1d4c3888b291006 0x22a40198331081a 0x2e844cb897910e2))) (q (q (w 0x27ec29785291996 0x240406784a10a1e 0xb2c0d182c71232 0x21e05a801500d2) (w 0x5ce3a28cc91785 0x21c26685fd072e 0x5448080cf0942 0x143c03482cb12f2)) (q (w 0x1dbc5b04087816a 0x1dcc34c8ca9104a 0x2ca417b85ff13de 0x14bc6658331146a) (w 0x33c250850f13f6 0x89e41186908383 0x12c45e18a590c9a 0x702280c5fd072e)))))) (q (q (q (q (q (w 0xcc0438321064a 0x5448082c71232 0x25e405a850f0a02 0x21e25080690596) (w 0x706751804f0ba1 0x265c0438cb11329 0xb1c48c80b51742 0x1a41658901019e)) (q (w 0x12cc7354087802a 0xb2c294850510e2 0xeac6ea8e90816b 0xb2c05a896c8b23) (w 0x18862ed8982816b 0x3b62484c4b30d95 0x24244cb4a518756 0x21c428280b512d6))) (q (q (w 0x25b448082c71232 0x291c07340b58596 0x9c43288ae69213 0x9c470b835c948f) (w 0x29ee3b7899f0542 0x2094258838f14fd 0x12840af8a7b0f5a 0xb1c48c8a7b819e)) (q (w 0x18b44064a7f8596 0x35ac6ef86c30a32 0x265c18f84b30a52 0x1b4a573c96d025a) (w 0xa8c74e80e7004e 0x267c38189c3148e 0x26ac3dc87b10ede 0x29fc193832515ce)))) (q (q (q (w 0x57c0678033016a 0x2404163891910e2 0x26ec1ac40b58596 0x1eb43d18a0f0e06) (w 0x29ee2878a7a86b3 0xd6425881c11c15 0x33c25089fb0a5e 0x2b6c4058de68383)) (q (w 0x39c6828a4719aa 0x267c38189bb1046 0x1eb43d18a590ede 0x385c3b94359819e) (w 0x16ac211842b0cc6 0xd64258838f0eea 0x29ec19083250382 0x143c66589fb0a5e))) (q (q (w 0x246401984a1016a 0xb2c48080cf058e 0x21c205ac15f0b1e 0x7064b689951a42) (w 0x26540e080cf1451 0x24644808087016a 0x1a400a82c70596 0x3a8c1d88bbc810f)) (q (w 0x7065de8d04816b 0x2d436a840d0756 0x16941ae43598942 0x16446dd87650fb2) (w 0x1b54369840d0e26 0x144c2508359009e 0x27e22d2c4af0a16 0x23742d288d909be))))) (q (q (q (q (w 0xb34469852911ce 0xcc03488d111ce 0x169604381a3002a 0xa9465b80271bd9) (w 0x1be44cf836101ce 0x26ac6dd87b90eca 0xcc2578a750b4a 0x5446881a3019e)) (q (w 0x1a447382cd11a6 0x169604388df010e 0x26740c281d302a9 0x1f7c3898717054a) (w 0x1eb43d486d3133e 0xe5474a8b2313de 0x2c2c46c41858942 0xcc0c2c1850eeb))) (q (q (w 0x5446881a3019e 0x169404388dd11ce 0x39a2d2c08711be 0x4dc69e47e58fca) (w 0x1f9402a883b133b 0x164428a842513df 0xcc250852909d6 0x237400a88d1019e)) (q (w 0x12bc043885b0a0a 0x267c2fd898a93f3 0x36ec3dc89e50fb2 0x262e06789ab1116) (w 0x14a44fc8d2911b1 0x5446884af1316 0x239c46e85a511be 0x6122d2c505010e)))) (q (q (q (w 0x169447380cf0346 0x237400a88d10066 0x281a0c2c08711be 0x1dd430d84a10c4e) (w 0xc9c475854f0d86 0x33c46f8185063e 0xb34469801511a2 0x21c46e806911ce)) (q (w 0x32dc0f9824c830b 0x1d944cf836106ba 0x16446828dbb0f72 0x1b4c20687390756) (w 0xd6402a804f0daa 0x144c06784a1095e 0x26ec65043598a16 0xd643ba45a59732))) (q (q (w 0x1f921acc8e711ba 0x1efc41d8055095e 0x15fc26f846911b2 0x23ac334854f025a) (w 0x33c42d8359064e 0xd6628288e711ba 0x1efe42d80cf13dd 0x13ac2c88515084a)) (q (w 0x141446e84a10a52 0x239c16688d306b2 0x21c00a803311a2 0x164625781a300d2) (w 0x23ac4f68d5d1581 0x21f442d85911116 0x23a428288dd019e 0x239c16688d306b2)))))))) (q (q (q (q (q (q (q (w 0x54019806911a2 0x36f22c8c0870346 0x19fc4a08a9f0472 0x23742c887749317) (w 0x2e9a2c8c08711ce 0xc7c19388eb0cfe 0xcc1ac88e90b22 0x234c0d1801511a2)) (q (w 0x239c46e8069059a 0x5bc2d24359810e 0x12c475a8e3f0f46 0x1b522c8c3dd0942) (w 0x16ac0df8895004a 0x3bec20688e10b16 0xcc2c8838f0722 0x239c0c282cd11a6))) (q (q (w 0x14d429b83dd06b2 0x5446880cf1116 0x16462598069010e 0x16a421981610745) (w 0x1696350865b0b4e 0x382c682804f1851 0x15fc23487bf1cd2 0x128442d8521025a)) (q (w 0x14a429a85370066 0x5446880cf1116 0x21c46e859111d2 0xea45cc88288b23) (w 0x26ec1528d0502de 0x33c3d687a3133e 0x26ec67e8e788f7f 0x39c37086f902de)))) (q (q (q (w 0x33c24d883b00aa 0x27be2bf89e58b1e 0x20a430d8c8d19f9 0x16142c586bd11c2) (w 0x3af24fcc3dd0cb6 0x584324862d1df2 0x146428f85ab038e 0x12c41c789e513de)) (q (w 0x4b42a783dd0f7e 0x153c4fc88eb0942 0x23ac06784a110b6 0x5446880690b22) (w 0xd640c2808711ba 0x21c47388dd0eea 0xe3c4d88c2c838f 0x3a8c6f18df08b23))) (q (q (w 0x1e8c52c89bb1046 0x1efc2c884b08f7f 0xd6443e80330942 0x19cc2a783250642) (w 0x61433484df11b2 0xc7c5d3867f11d2 0x71c19388eb11ba 0xb34469801511a2)) (q (w 0x616043806911ce 0x341414580311bd9 0x26fc4dd8a61054a 0x2b041ae82150eca) (w 0x216c33f86a505e6 0x143c286850711d2 0x21f401984a10a0a 0x234c0c28ba111d6))))) (q (q (q (q (w 0x1a406788e7059a 0x21c00a88d10346 0xa2e5c288e0838f 0xcc42068b2917aa) (w 0x2e8447588e70a02 0x27ec295852f0a52 0x30ea1acc4a1019e 0x267c4118c311bc6)) (q (w 0x2f02280c7ad14b2 0xe3c4d885919892 0x23845b785010962 0xcc1ac88df170a) (w 0x14a45d088eb10fa 0x33c25081c713f6 0x1a447382cd11a6 0x61400a808711a2))) (q (q (w 0x14065608d1686b3 0x2f041a8887d10b6 0xd64474894106a2 0x12840e389fb0a52) (w 0x6145d088eb10fa 0x1a406782cd11a6 0x21c473801511a2 0xd6621b8ac0838f)) (q (w 0x23a442d867f0d4a 0x1efe43e85050a1e 0x186c39685c90da5 0x30b436188e103de) (w 0x1efc4fd8529170a 0x71c18f8321064a 0x234c0c28ba111d6 0x21f446882cd019e)))) (q (q (q (w 0xcc034808711ce 0x260a00ac4a1002a 0x3592034c52917da 0xe6c2d740878a3e) (w 0x152c40641858c0e 0x1a44d541c78a82 0x2c8c3d189bb1d2a 0x157451f40698942)) (q (w 0x1b3465f84028b93 0x68c6e689a71472 0xc3c3178b308f7f 0x79405e49e585fe) (w 0x27be32d868303da 0x267c3f58e130541 0x27e667e87b90f6a 0x281e28b851d1cf9))) (q (q (w 0xeac6b68a9115fd 0x12244064a298a6e 0x291e7598ad8947f 0x14c45758ad11355) (w 0x29ee6628c0a94eb 0x1eea25bc4b70b8d 0x28d253fc0d501b6 0x1802548c5130a16)) (q (w 0x120c4064ad19c2a 0x150c247880c95b3 0x22762c1857d113a 0x361a573c34b0575) (w 0x150c2a6880d010e 0x122c3254aff9d26 0x2ef626f8cda96df 0x2a9a431c5fb10c5)))))) (q (q (q (q (q (w 0x36225eac3b9076a 0x356c4d54bf38752 0x145c28e880c9817 0x30ee30681ec9853) (w 0x37ec2e44c498d52 0x323633f8bed0c4e 0x2d42650c3211d01 0x1b02658cc470cb6)) (q (w 0x22a43528ac106a2 0x184c50f4cbf8cfe 0x2b047578886998b 0x3abc4774307860e) (w 0xc1e3028307049e 0x23be291851b101a 0x32fc35086110b91 0x7b2477c8ef0cfe))) (q (q (w 0x198c13e8cbf817a 0x1aea664ceb30576 0x2c7a66dc87f1582 0x19a258fca0f136a) (w 0x5245a84d1789c2 0x356e00183a29a53 0x117622e84550afd 0x2fd26aec01d01fd)) (q (w 0x26fc1114bf588ee 0x1afc23189408447 0xe544c04d658cfe 0x237c57c83fe9303) (w 0x163c4f343ff87ba 0x2f9c2ba8bd29b07 0x6dc4694bd3861a 0x22464488a2a9b0f)))) (q (q (q (w 0x192431583010dcd 0x2cd441d826d0932 0x33c4d587b90e06 0x22cc298887d11a2) (w 0x1c2433582c3002a 0x36c659a883a9b13 0x157c2598d891a2d 0x138424c864a9b13)) (q (w 0x12647464dd58cd2 0x2cd441d85c304da 0x1b7437c865511b2 0x33c0bc898f162e) (w 0x26ac3da87eb1166 0x1c2447088d1019e 0x2cbc2988dfb8942 0x24c26c4c0151b12))) (q (q (w 0x360463585a90a3a 0x5bc5cc4e138c0a 0xdfc7054e158752 0x2c2c38488dc9c17) (w 0x23742708b389c7f 0x7b459580bc9673 0x354c32d86831c0e 0xc4c44c85210272)) (q (w 0x19ac164887d10b6 0x2f4e5e9866c9c0f 0x23640bc80cf1dc9 0x2972735c8e111a2) (w 0x39ac164830d1302 0x279c6a949818942 0x2f4a52ec68d10b6 0x2974164830d0b26))))) (q (q (q (q (w 0x38fc59c8e071302 0x1c2445949818966 0x3624597898114bb 0xc346b04981802a) (w 0x2cbe32f867f11d6 0x19ac1648e6711d5 0x37ea6b0c5b11673 0x5416488eb140a)) (q (w 0x26046b08b2f052a 0xc3442d4b2f8cd6 0x4ac2934d618626 0x27b4161831109e6) (w 0x21f44688e6d1b92 0x35842af870911d6 0x2f4a188c981165e 0x22c44b888eb0592))) (q (q (w 0x19fc6f088dc965f 0xc342c98c5497a7 0x26045978bd30592 0xb0c46843118622) (w 0x186c63345938592 0x2cbe29a840c9303 0xd445558cc51781 0xc446c34bd39282)) (q (w 0x245438488e28623 0x18a42ed43118622 0xdc1d383fc98ab 0xc4c3734cc58006) (w 0x2cd441d887d10b6 0x14c44d587b90e06 0xb344598593019e 0x157c259866909c2)))) (q (q (q (w 0x3752373c7090cd6 0x2ce42f089e704da 0x1ee43818b351076 0x19fc0678a051356) (w 0x1b9c45988eb0b26 0x12cc384866b059a 0x1b9e2af83110d1a 0x7b259cc65b0d49)) (q (w 0x1b9c6c34d8997b6 0x375652d88d28dcf 0x378647b84df11e5 0x1c2446e8e0711c1) (w 0x137c46c4dfb8dce 0x37ec45985e311ba 0x19ac16687090cd2 0x22da6fdc3110dce))) (q (q (w 0x242c2f28dd59baa 0x68c0db8e129c0f 0x381c4888dd50b16 0x1b9c334890f09be) (w 0x3752703cdfb0622 0x242c70389130bc6 0x19a46fd890f09be 0x2372188c3110dce)) (q (w 0x18a432446e79dce 0x203436685651bab 0x37ee45486810d06 0x1592703c6290c81) (w 0x24c0f64e1397b6 0x38fe279880c8127 0x162c3028b9d1c19 0xe7c0b385aa9c1b))))))) (q (q (q (q (q (w 0x39ae02085d89ccf 0x169c0b3869b0745 0x25e42c586050b52 0x190a736c3dd0bca) (w 0x11fc3254e798c36 0x1a042b2839b14d2 0x93c32d85a90b4e 0x175a534c60517c6)) (q (w 0x29a44bc4e818c6a 0x27a2746c8a90bc2 0xcec1bb4e939152 0xf0c2718d668677) (w 0x37ec40686a314da 0x21c46e68b9d0d9a 0x2e76188858f0966 0x253c4bc88a914d1))) (q (q (w 0x260c4a78b9d0622 0x14ea5cec31111ce 0x37ee16383110d1a 0x334c74ac3330565) (w 0x3a7616382770322 0x36225cecd611739 0x239a6c4c2bb032e 0x30844274eb58622)) (q (w 0x213c12381b49d7b 0x1b4c61b81510e5a 0x24dc4c488710522 0xee418f832d1152) (w 0x267c3f585c7054a 0x1c64138865504e6 0x263c58b87b90f6a 0x33c18884a11356)))) (q (q (q (w 0x3924438424782f2 0x91c294853112da 0x3ad41888e8d0966 0x30de6558900848f) (w 0x91e75a8311048e 0xddc10382591849 0x22a443883430256 0x91c4cb8207943e)) (q (w 0xcca123c3111d6a 0x14ec480433399a6 0xb1c13483730666 0x232c454868d11ce) (w 0xc444a78311048e 0x1e5a123cd61173a 0xcce0098009001e 0x26d459185051a15))) (q (q (w 0x39a29dc395141e 0x164250853b0df6 0x38344c14b9d819e 0x33c1ee86dd10e2) (w 0x160428b8ad88dbb 0x25b44f88b930afa 0x25e436e85290a62 0x12cc1ee84e5173a)) (q (w 0x91c1888eb5061a 0x178c73689828dbb 0x2e4e127856495b3 0x91c56c86dd186d) (w 0x1b761888eb5061a 0x1b744658dfb1d69 0x3a744804ad98622 0x25e42ef898315b2))))) (q (q (q (w 0x1b7446580151aaa 0x262475a830d048e 0x81a123c3111152 0xc444cb88e7061a) (w 0xf0c62a4207848e 0x11a4135864a848f 0x81c1888918861b 0x7b40f28e80840f)) (q (w 0xc4623f8dd483cb 0x19aa36ec60b0c95 0x32344cb4ad9859e 0x18a420f81ec973b) (w 0x1a043418c670c56 0x30de305860d0cb6 0x332475982a91b11 0x27ec42d80c91dc2))) (w 0x183461b86a50a0a 0x154c66b0942 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26911195142),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,92915846938711),(11,515044718053547161499015979150),(21,1026920227353051177),(25,1491011),(31,1035941177416278159),(40,99135754523020228232028167),(45,2656650938474286940169),(52,631424987049309829227648458774),(65,8302034751047723458720),(67,1117016417478754461),(68,1216014784571498502),(73,837764099563708551),(76,113260906021007),(83,1121523314164293729),(88,6936846556150277352341345514627138),(90,257517825333530543611818606599),(94,127008761045158),(97,628949710622483078592865738907),(105,15237582613718174720022),(121,9224371956933029240979),(122,981889732597473426),(125,547235391754325861582085693575),(128,1013422626637562001),(135,1004423675800428684),(136,193522435891294),(140,1148548762098712766),(159,9335083926778918805640),(160,140204712976574),(161,960756323050454903268911308844),(162,14093884498193632993367),(163,77077802650529023699435670),(170,160531650773029),(171,160535408902181),(180,8707894651362471149736),(181,1026915284316102788),(182,1026919682631049348),(185,69122046538574876714278362122954399766),(193,7261360160768925103073704722890758),(194,125907840344228),(195,10847144912193109417990),(205,819750800968704134),(206,1035923583082487942),(207,1035927981128999046),(208,1035927981531652230),(211,59489605699247644798192750719882567717),(212,15053002578593220976646),(213,1148536114828992690),(216,968389378672681031),(219,1139547607808778304),(224,257517825333530544712203034632),(227,1148554259522642124),(230,37783433323425292242985020),(231,4686035998007800438839),(234,3837138962656239206408),(238,38085074311363111413989420),(242,77077544414110445611589794),(245,208915598770267),(246,102266259734690),(248,89471284018450944886095880),(252,13134550210374361653293),(254,160536013340709),(255,4686035995257544884284),(259,16979255360),(260,71335072983966311997833381),(268,886458763716739078921877053478),(273,15237452002731508555814),(275,1927609368179474524),(278,68009752131199995640807559),(283,5172638445672789334601694935515293),(288,14610298719827592028177),(291,127007486189734),(295,139103590383803),(299,869296994543485073),(305,4686035998008270356542),(314,297269464867954694),(321,71333560125763489279221905),(322,12101532540045925842961),(323,8301953676907440742550),(325,9408960995956957692001),(332,32040113316027771239546886),(333,124826092322162294569361431),(334,106397573658627413702680644),(339,2109625640725028670359478737354774),(340,42041886273542674770671485693117317207),(343,16711606453),(344,105014636109975),(367,1711436585126035507),(368,130870721258093759498174490),(374,1148524020133961878),(375,124258908332187),(380,38083598576343563526160390),(383,869298643609600157),(384,1139516821281816738),(387,9335083939422497161373),(390,129753714663505),(392,127007486189744),(407,6789212564924643917878),(408,119687567288493311217205314),(409,981897982156275784),(411,9408708773487171616928),(412,2535576055185477931870795294326830),(413,869298094457880736),(419,1148522920622260386),(428,1148557005885292701),(431,1117016417613070540),(435,3800484190580187103254),(439,139101979713693),(440,123709823770784),(446,80273342496835),(450,31435465880229075908853768),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(460,3689691127900640133126),(462,13208332683068297371689),(465,112163609419908),(466,125357748953220),(467,125358017388676),(475,108202698242201285713911815),(477,12027664488512367419431),(478,2150187984958800258232302042628102),(479,12027736550504854511622),(484,8191327264457543311495),(487,8191322758109539254407),(490,963883583378350214),(491,1035941177416278150),(492,1035945575462789254),(493,1035945575865442438),(497,886461786031288140784655122479),(498,869295895300292753),(509,8191327264458147487945),(511,564555063413402752343442268201),(514,1837537923642941517),(517,1585335794821341201),(518,15053020595190753755202),(520,923326993851793540),(522,1148544912331382946),(523,932334193106534532),(525,11437445230550093021225),(526,986377388634980484),(527,119860593524899),(535,15053034108739421585474),(536,126034501605920164077404172),(539,17114833071),(546,193520556679185),(558,1013430876330582176),(598,119861130453138),(603,886396504000112941366606348311),(607,12618144956902162350135),(611,107599010100150317097787465),(613,27649032200),(614,1878069771070382157),(632,126035128804232467466305562),(640,9408978983966718836893),(650,307041169819187842248950251586),(669,1032518464258888754989898547273),(690,106115355779234),(708,1121500773102297223),(710,15436906723),(712,140202632118434),(713,136902151184438),(715,13171443665532405186568),(722,76473265985273361182818473),(738,9408978994413287415970),(740,140204377366732),(744,23018520584),(745,9187550532427432124542),(761,4685968444013389815863),(762,186923151450180),(763,10920940906132697063460),(764,1035941177416278183),(768,1639370194458083372),(769,1639378441399271473),(778,3481897),(779,138001058799780),(780,1135037413527748780),(784,1117023562760503398),(785,1648378493358686254),(786,1648386740299874350),(797,1144045712428351662),(812,1927607717301207090),(824,20771337592410081520240230993746149422),(829,123315119627687931564097602),(837,1144052860663316666),(843,8523368657784785150088),(845,139101979844796),(854,1148548762367148230),(861,9335092953770523852962),(867,26105888774),(868,1837537924649435182),(869,9408956494009283035293),(870,136354073288905),(871,3449113),(872,1751958533056086060),(873,27179630598),(874,27448066054),(875,945855437886111891),(876,1878069770264805436),(877,2924873),(878,139102181236912),(879,26297162157928486757777430),(880,279253416017051656),(881,1148555905367113890),(882,1008926177124515936),(883,1121497474365390920),(886,3318031),(887,1139547059999326365),(888,13245230645675735433224),(889,3547409),(890,1603340298196131908),(891,387345855461646342),(894,2629913),(896,3514649),(897,3547417),(898,3186971),(900,16711688373),(901,3318043),(902,3350811),(904,3252517),(906,3350821),(910,13023869716791220813832),(911,140203706245310),(913,3547433),(914,1769972931565568044),(915,3910993500093186162732),(916,1783483730447679532),(917,219906218311731),(918,1819512527466643500),(919,1842030525603495980),(920,66796988893368742708805640),(923,17531232372521121368637446),(925,1589840494832894014),(926,126035017979635242799349786),(927,126941712344346214680379418),(928,14352044320389790793794),(929,153935319212039),(931,3449143),(934,4685909894469455069254),(935,14499618272979467206722),(936,14794766178158820032578),(937,14942340130748496445506),(938,8523395679381877997718),(939,1135007168165814326),(940,76473708689113431288291452),(941,4575269945379467411500),(943,1139509670227738678),(944,12101960372664677203976),(945,80273342496875),(951,3547457),(952,1040453574143393927),(953,4612172460519632535612),(954,136904298627144),(955,4021840609817693560876),(957,3252585),(958,869298094524858513),(962,108211847831768195333365839),(963,3481929),(964,31133566403654604560826376),(966,1878068121400131634),(967,229256563826765),(968,14610298737421724516418),(969,756685010740740136),(970,1026900988382969956),(971,900800198816596040),(972,864771401797632064),(973,262472305868950137102397882384),(975,65894390187793823386845316),(978,2941269),(979,1144034165945630846),(981,1396149423549374502),(983,136903694672053),(985,3449175),(987,869295895300382880),(989,1134987379439861884),(990,1143994578694602878),(991,42041865939130522820538405863443210397),(992,76771438557433324471173196),(994,963850593599782998),(1000,1932097572630503441),(1001,819735405523927094),(1003,1035908187637710950),(1005,6673502050495897377141297393221640),(1006,11437445232199360462895),(1007,3481957),(1010,3837283095438514372616),(1012,3449191),(1013,3481959),(1017,1008886589873487968),(1020,564557484106178380711456907418),(1024,98965845491844),(1027,7121298997547902492832),(1028,15237573608719084118071),(1029,6287809451552621418575375735570476),(1030,136354073264332),(1031,8449622214435878797445),(1032,1950113068638199830),(1033,115759333124481663594061846),(1034,130857253478605),(1035,1031425481885687955),(1037,31435650392705809278091332),(1038,1720444883154198590),(1040,2398355985748178911254),(1043,209461327659056),(1044,1035937877538299975),(1050,257522661627167870579594543126),(1051,106115624304785),(1062,127008023109777),(1066,1067479019191574660),(1072,140201625723056),(1073,11812053073),(1083,1585320401322975249),(1085,16711606441),(1087,127006881996969),(1089,999917328870719511),(1091,129756265054383),(1092,1144039663100477509),(1093,4685896380920115945494),(1094,9408974511706863960236),(1096,591805162583386717836973244550),(1098,8523413693230765883526),(1100,1139548159779242141),(1102,1117016417411727520),(1103,127008023109798),(1104,1139536614974202029),(1106,9408970012502665863330),(1107,9224227824150620070045),(1109,193528073035870),(1111,1144044063160664238),(1117,1148557008569802909),(1124,2535563670948496279326200072478766),(1131,1148544911525945506),(1138,31434764827383183998001190),(1143,77078356169952519932625053),(1144,76473265944715673285705885),(1151,824256599484260375),(1155,140201692881072),(1156,292768063860949000),(1163,31133566511758589951508521),(1167,120411020517526),(1168,3911083585281550991366),(1170,31435650392705809278074888),(1172,7221379674953011468427563125932100),(1174,1032498819066746064676133240900),(1175,999919528296767638),(1176,112163609419941),(1177,8449626707038980866180),(1178,1148557008100040866),(1180,136349240836228),(1182,32040334546336321494130727),(1184,140204712902846),(1190,267426484283635819374929559620),(1198,13208337187768711651407),(1205,4686035996358532931639),(1211,1026940575633997924),(1216,1121523315975774305),(1221,1148557008100360354),(1223,15237433991081509568534),(1225,37783433354955438108065865),(1229,12618036868861838114889),(1230,1013431976714281105),(1231,3547447),(1232,2892057),(1233,828761848849604741),(1234,855785096552554646),(1235,846777897163497605),(1236,1720444885033271358),(1237,188022797295638),(1238,779213455983091866),(1239,14021056788619290443844),(1240,125907236135081),(1241,968378385838825653),(1242,3416421),(1243,423386198426435592),(1244,9408812373322977894598),(1245,3383639),(1246,2810185),(1247,3383607),(1248,2547993),(1249,3416445),(1250,62870636653085369849487496),(1251,572025879401341022),(1252,4612235513113774637133),(1253,923346238124040346),(1254,833265998501306502),(1255,140203706269907),(1256,154487692648470),(1257,13023973324872827199510),(1258,12655038443398636167190),(1259,123710025072820),(1260,1540282755446104086),(1261,140204713017564),(1262,3383679),(1263,3137917),(1264,846764701413171340),(1265,1013428127551529110),(1266,631425590774764258091859198109),(1267,130304208502884),(1268,106115691282594),(1269,13208364209916567396422),(1270,140204712886460),(1271,9335183031808640229538),(1272,136350247157824),(1273,7969961828125110313095),(1274,9408695258289840373902),(1275,12950091770787864870978),(1276,2231322579062905063612209149960214),(1277,3579091739247999860758),(1278,4686022494356415168604),(1279,210562987049040),(1280,1148544913472061602),(1281,64987179143083960426365063),(1282,140204511338591),(1283,1139534415615606964),(1284,1148519072331514006),(1285,13134550210373355118628),(1286,1148519072331612310),(1287,3416405),(1288,2892117),(1289,139103590695108),(1290,3514721),(1291,9335119980315284979874),(1292,631405037375569764925911334935),(1293,31434469665959508711882760),(1294,115465033918161135642271766),(1295,140204713017532),(1296,999917878962102407),(1297,14093884496543291547703),(1298,3137857),(1299,2398355982998929981462),(1300,38388006850639506874834999),(1301,8523413684433464918150),(1302,1013430876934578336),(1303,139103590645948),(1304,139104060145843),(1305,4685765758937930792998),(1306,262470492037476332793191841836),(1307,77077212210584783945040034),(1308,103366442524819),(1309,981897982156013608),(1310,7933005284632488460420),(1311,9150598490336890831049),(1312,1139548159443738805),(1313,139104999931965),(1314,1139548161322688605),(1315,9187302802008508219542),(1316,31434469656952309457125384),(1317,972891882211819653),(1318,105015844151461),(1319,139101979771037),(1320,309517049787051107412408287238),(1321,1139511873076895901),(1322,210560839303216),(1323,4686035998008270356540),(1324,3514709),(1325,16711590057),(1326,136902151045160),(1327,139102986403949),(1328,3383655),(1329,13208364209366676987945),(1330,139104194699472),(1331,1139534415481462938),(1332,9335083936125573103778),(1333,1531277205123473476),(1334,1139548159779184797),(1335,8191340745016902598798),(1336,1144045712428294318),(1337,130855844028613),(1338,38388006895682650913603606),(1339,8412688189493968707782),(1340,4685909891719199383600),(1341,314473646274736963223181312038),(1342,1860016886029533206),(1343,1135007721545826428),(1344,3121509),(1345,314474552304843223513463930918),(1346,11437553318590417354790),(1347,1860056473280561214),(1348,107605171312670936087953448),(1349,1017933926403367090),(1350,1445724208050700348),(1351,274854729019115366590001463342),(1352,309517049787010571166598676524),(1353,1724930340168548422),(1354,3449161),(1355,31435650401713008532815880),(1356,31435650392705809278091272),(1357,31435650401713008532832264),(1358,1071971072939991207),(1359,140204713033950),(1360,3137847),(1361,1765480330611507246),(1362,1017933926738911410),(1363,3911115110478942584838),(1364,186923487027268),(1365,1139514621721690274),(1366,3449129),(1367,846777897297813668),(1368,1589839396126556220),(1369,4612235510914415722556),(1370,89464348038150891455676424),(1371,101167352160420),(1372,12618144956902162448454),(1373,31435797966662247714988040),(1374,139102919516317),(1375,1441221704109449264),(1376,1139514621251829917),(1377,4686022487209388245054),(1378,628940642424331266672850813070),(1379,7674638256168252850309),(1380,15385071003414905454660),(1381,16711868617),(1382,828762948898144406),(1383,1126024165750956215),(1384,32947139744644019507281964),(1385,3514711),(1386,1400667318371532822),(1387,436900847076171798),(1388,1121501872546807976),(1389,12618969110134265028615),(1390,3579091739247999860806),(1391,1639370194458083389),(1392,572025878663061574),(1393,69823657410009289765077124),(1394,15973613677),(1395,824256600089084054),(1396,8191210155471317213334),(1397,1711437685778513980),(1398,8301904129064732737693),(1399,4686022485558174400572),(1400,1071976021816303792),(1401,12101519016052702871593),(1402,8302025743298780012704),(1403,3579091739246523301948),(1404,125357748813893),(1405,1026930679088717888),(1406,125909249663172),(1407,1117016417142833309),(1408,4686035995257544867895),(1409,1071976571437711533),(1410,2924841),(1411,4612235510914550038588),(1412,15973613741),(1413,16711950537),(1414,1135037963283595468),(1415,125909249663140),(1416,153936527171606),(1417,93701159985634958503100438),(1418,1445724208050831420),(1419,28412966863738020437475350),(1420,1720444885033402462),(1421,3514697),(1422,127008760733831),(1423,1032518466545938241309106651204),(1424,869295894964748445),(1425,1531279404817858633),(1426,990895282853224595),(1427,1396149973305188390),(1428,26642759686),(1429,869298093920936096),(1430,1117010918041362486),(1431,1010197459362780702218998349890),(1432,1135037963283333292),(1433,1026930678417629238),(1434,153934379532305),(1435,14020088513049064480837),(1436,139103456428220),(1437,14021056828202850025564),(1438,1148536114828992693),(1439,1711498158918287452),(1440,8449437548707872874653),(1441,136901480063140),(1442,103366643876021),(1443,886458763938104537795170590758),(1444,114861087508177387602452557),(1445,12101532526851584983081),(1446,869298644079460514),(1447,851279847053607069),(1448,139103590695076),(1449,900812295524917382),(1450,139103590383780),(1451,1148538865957093533),(1452,101167217918125),(1453,3579091736498750930966),(1454,16711688361),(1455,22078996488),(1456,1441187618913361937),(1457,15237582613718174720038),(1458,1148548760823152785),(1459,1121499673590669476),(1460,1148556458747240655),(1461,92368641007625),(1462,1121500773102297238),(1463,129756131041456),(1464,7674624745369370738828),(1465,9371909852130196578344),(1466,140203706269883),(1467,176478126571600),(1468,3579082725450198794288),(1469,1507508),(1470,828762948695810071),(1471,990912327162527901),(1472,311992929939422362203222278210),(1473,1441187618913329169),(1474,1148554809681100897),(1475,15973589168),(1476,140204511707361),(1477,1040454673789214919),(1478,10920940906132697063462),(1479,936844940499099788),(1480,136904298913976),(1481,9335083931727190958242),(1482,7674638264415596716168),(1483,3137895),(1484,127008962560166),(1485,8302007728900404797638),(1486,1139547060670374014),(1487,1013430327178879174),(1488,4685909891719199383574),(1489,2810153),(1490,17114808495),(1491,140204511600830),(1492,1130533264211607716),(1493,1711471770773463132),(1494,136904298799288),(1495,8301940153461960220805),(1496,68009198625294443101831325),(1497,1013428677844263072),(1498,896317493198864519),(1499,267426484283635815526437519368),(1500,314470321470415540720478142508),(1501,14093884496543895789647),(1502,1121520017173192864),(1503,1071983720276615343),(1504,1148539962448511138),(1505,32644834507279763912671300),(1506,38387453497858540018556983),(1507,869298094524874912),(1508,8302007725051778171037),(1509,8302021240249377882269),(1510,9408979025199076122786),(1511,1040432681274720431),(1512,8781474434586324025489),(1513,9408979014206577090722),(1514,32040334654438657617354818),(1515,6789217068525882196125),(1516,13208765030283403345958),(1517,9224227824150620029085),(1518,7969930299079226622021),(1519,9408708773487305965734),(1520,990895284665188509),(1521,139105000005820),(1522,126458199326803),(1523,9334921797192333410464),(1524,140203706310846),(1525,1022420481855627428),(1526,140204511650014),(1527,1031432079156879529),(1528,123709488177287),(1529,127004733988935),(1530,99135754568056224505733137),(1531,1135032463845720133),(1532,2109625640725028683870277619466262),(1533,15348186522466875359270),(1534,8191210148874247389329),(1535,7674750854956036792455),(1536,1148538315999994054),(1537,1031425481885761669),(1538,1076461478293684399),(1539,20771398479259925572409339057071783973),(1540,136901815623861),(1541,3468379733113528795158),(1542,1017928977191755954),(1543,1950094376940568624),(1544,1724914395572043824),(1545,8301827554674377588872),(1546,8117414159882596360325),(1547,13208332683068834390054),(1548,8781650092566125265041),(1549,2941239),(1550,1148554810150936802),(1551,8301904129064263057570),(1552,140200686092433),(1553,125909249663177),(1554,77075957791451526288654493),(1555,130857387729094),(1556,1139547060267884750),(1557,1720444885033402430),(1558,1148539963522252962),(1559,129756332138641),(1560,11438129865658947002390),(1561,125355601207437),(1562,1585320401457192977),(1564,1013428677307343008),(1565,1139541010336301218),(1566,17614380569794185444155662005837512759),(1567,1720444884026376251),(1568,1616826354777866278),(1569,118209647976595),(1570,1035950524204638342),(1571,139105000005852),(1572,9335043396581631312034),(1573,1544804499364626494),(1574,9408839380625144430749),(1575,125908041703600),(1576,4612235516959917588540),(1577,69825498669118),(1579,193522570109019),(1580,140204712845502),(1581,122408425186410819356295234),(1582,1396161518378606614),(1583,125909249466541),(1584,119688342092277903713206338),(1585,10805051408),(1586,7563957791726800871560),(1587,1121527164602957921),(1588,129757876101284),(1589,129757876101316),(1590,136354408882380),(1591,981897982156210240),(1592,14094708658021262041135),(1593,1477236208484032553),(1594,824251100920053800),(1595,62871559003799854209179781),(1596,1878058225996800077),(1597,218257487749143),(1598,3137817),(1599,193522435891280),(1600,208924121587772),(1601,3910998007541573992492),(1602,9187455948035270967336),(1603,208915598762076),(1604,1121527164602982497),(1605,1711436584052072507),(1607,136353871487108),(1608,1720444884831576111),(1609,1711554783766782029),(1610,10810269458237556883522),(1611,9150449855054633828516),(1612,186925366075460),(1613,1148524020469465245),(1614,37480722203628425615786028),(1615,37480722203630075017445425),(1616,14905446628856175190060),(1617,136903627710648),(1618,77077212183564285625335970),(1619,1715941285204705342),(1620,262470492148165809933201719312),(1622,140204712902839),(1623,1035925232349929606),(1624,139103590645924),(1625,129757473218736),(1626,11252991316006586122306),(1627,1396146124343336982),(1628,15385134053259932745778),(1629,1117003217700716560),(1630,114859759342597481028878381),(1631,8523413677835724046498),(1632,519972560299795235629690440237428496515116),(1633,14130674378808127684616),(1634,68916446482413364322820231),(1635,106115557138556),(1636,8523220015354763034774),(1637,563003285842878486),(1638,1135029716073300092),(1639,140203236393136),(1640,13134568226422474448964),(1642,14020966716625669070893),(1643,968378385771675814),(1644,107606942200102012205023309),(1645,76473081477288130128396445),(1646,1139531664621740196),(1647,1139531664957284516),(1648,210015244607582),(1649,1531292599561445449),(1650,572010484829003831),(1651,140203236507838),(1652,1148544913740849353),(1653,175934544551998),(1654,140204712927439),(1655,12101532530700077023273),(1656,14094897809210108289103),(1657,1441221708136063035),(1658,1013431976379097248),(1659,108312969494662),(1660,881451090740431394915691765796),(1661,7564052382712339865754),(1662,12618036865013211799574),(1663,940944446718709452741915803692),(1664,1148555359436914878),(1665,15680200863405396246536),(1666,1540278906820018231),(1667,140203236311206),(1668,68916446468900912347807876),(1669,881489780646695549698407440452),(1670,15053020599040051101762),(1671,846818997065841479015092338758),(1672,5517483923390293037753372413853702),(1673,14093884496543492988990),(1674,140204712902863),(1675,136904231796936),(1676,140204712566957),(1677,1126026915805282482),(1678,932341890627543180),(1679,125909249401001),(1680,1139536614907093149),(1681,9408839382824771666077),(1682,269902968788186869195566759980),(1683,33551602663459632861003820),(1684,139103590695075),(1685,13960085613),(1686,103670074941846170930438166),(1687,121509458256037),(1688,9334908288592877338781),(1689,23689609224),(1690,140202632265903),(1691,14905446628855839596585),(1692,1013431976714756297),(1693,127008761110703),(1694,1013431976714305681),(1695,1071983720075485385),(1696,981902380337037398),(1697,136350247657488),(1698,1950128466028929083),(1699,1148544913740783817),(1700,74961075566961964667256977),(1701,1148548761964372158),(1702,140202833731774),(1703,31435650392701960651415560),(1704,1148518522240155798),(1705,1139540463197888669),(1707,140203706294462),(1708,17114456254),(1709,112163609419911),(1710,6936718953624775114885),(1711,1139510223473770653),(1712,16980123837),(1713,1400686560898859058),(1714,140204712779966),(1715,8744783630414584029382),(1716,1441187619047546897),(1717,9150598492536652349600),(1718,14093884498192558989367),(1719,13245217148622695071785),(1720,8302034753246813757597),(1721,4685968444013859700798),(1722,16711950551),(1723,1148541614534819985),(1724,999917878962176135),(1725,999917878962151559),(1726,9408654726442077364369),(1727,72241804197143180798927044),(1728,1139536614571540648),(1729,130307497295996),(1730,8449626711438369521796),(1731,139104932593728),(1733,139100905971776),(1734,140204444541154),(1735,1148554809681158241),(1736,140204444541118),(1737,8707894651363075236021),(1738,76473782525637571384910005),(1739,153936527015953),(1740,1130525566757953671),(1741,68917073743762315646640285),(1742,68010268698602297154412704),(1743,1139516820744904864),(1744,1071986467646464175),(1745,127008962543780),(1746,1071983719337238694),(1747,66498484090639526938230929),(1748,8302034751047790600349),(1749,11437553318590417354774),(1750,999919528296767623),(1751,140204712960188),(1752,1261106861374251030),(1753,8781650092015966797969),(1754,572025879535558750),(1755,1878069770600349756),(1756,9408979019151762096290),(1757,1860038328989499447),(1758,9335178522162974015650),(1759,140204511576247),(1760,1139540463332106397),(1761,13134550210374361751588),(1762,828762948495523990),(1763,828762948495548566),(1764,140204712763580),(1765,139103724937380),(1766,139102919237789),(1767,8449527630047342928037),(1768,108202919607636519910301769),(1769,108202919607636520111628361),(1770,127007553347760),(1771,999919528229519510),(1772,56494725384532895556823128121882984454),(1773,1878069772278186061),(1774,1148555359436914863),(1775,1013431975707672733),(1776,9187455929888497270838),(1777,14020088513049064382509),(1778,8302034716959037333646),(1779,3763487111394867298310),(1780,2576128491667288936085707345477676),(1781,193520556818509),(1782,3763433053903607095302),(1783,33551565607824305462501382),(1784,3911007013090755969030),(1785,144294679032498808326202026140991415001134),(1786,13208364209364596580390),(1787,76775497444674020832575662),(1788,130855843766437),(1790,122113314174702019414515753),(1791,99135754568063921825587268),(1792,1072180899670766655730818007062),(1793,999917878961954963),(1794,828759099802173573),(1795,129757875929295),(1796,1648378493358686257),(1797,3911115110478741282822),(1799,130857387704455),(1800,12618144960200965808201),(1801,619028357324096065915231420573),(1802,127008961519655),(1803,99517749035069),(1804,89464348029149190027550728),(1805,881519697280694527872081698889),(1806,628940642682630724100044357767),(1807,1720444884026400827),(1808,103374594950228149008785430),(1809,15089936610131060293671),(1810,1711436586065690701),(1811,12101532530700077006889),(1812,262463237744594295481530916903),(1813,1711436585126060123),(1814,224855966892055),(1815,193520556703821),(1816,14905541226988472623148),(1817,67102983902946036691419280),(1818,1878069772278227021),(1819,13208422760010325221414),(1820,1441187618577842223),(1821,13208337187768711503919),(1822,112163609419913),(1823,1117015317967126732),(1824,15090976939997661904962),(1825,115465033918169381509677135),(1826,14020088513049668362285),(1827,1531279404817858637),(1829,945862663279975253389777682526),(1830,1711436585125773371),(1831,14093884496544365289527),(1832,7708216907519667877398570030694465),(1833,67132017694849742826171789060352581640),(1834,1711436585125814331),(1835,262470492369517729969127047174),(1836,1040455772025577607),(1837,227056332455986),(1838,8276168942867201469388755357417534),(1839,9335083949869669654692),(1840,1720444882952626235),(1841,140203236565190),(1842,14610384314611744227394),(1843,1031448572972146821),(1844,32039855025574245369946178),(1845,1040455772025315463),(1847,1639370194458026028),(1848,940944446718610369150523506732),(1849,140203236540582),(1850,140203236565158),(1851,139105067114692),(1852,15839133807),(1853,77078319190838247581622311),(1854,119860593524916),(1855,15827878430676097941591),(1857,981897982156128310),(1858,1135026966690889852),(1859,1035947774888738918),(1860,140203706310878),(1861,1148519072331612326),(1863,1878056576125386825),(1864,12101532538946816909380),(1865,136352395419820),(1866,58337460022481582682325154),(1867,1148555358832525474),(1868,17114579119),(1869,1148522920823586978),(1871,7231862353554427674757),(1872,9408979019701920637090),(1873,12617964804669790674951),(1874,12349513891),(1875,13134550211474074664996),(1876,140203706269871),(1877,15100969121),(1878,153933104422919),(1879,102266461036706),(1880,783720904035377307),(1881,105015642783906),(1883,9335178513917307953314),(1884,1148540514217754688),(1885,9408979001009685995682),(1886,1148554257374871568),(1887,1148541065248735328),(1888,10847144917140509089798),(1889,4021867624817649729582),(1890,1139548706112372898),(1891,1008906931979452512),(1892,1648378493358686271),(1893,32039855025576994484535319),(1894,309517049787051110161522901015),(1895,15385052988466640076877),(1897,1013431976714690720),(1898,549700692219197857197966205078),(1899,869295895233241250),(1901,257522661479593917990119702536),(1902,139103590645956),(1905,136351724003460),(1908,6936754982421794078853),(1909,1139536614974136489),(1910,12416639145),(1911,8191151602079091572878),(1912,4665449439261097546901724015542280),(1913,77078171598921847199236253),(1914,121509458256004),(1915,257522661627167870579594682406),(1918,139100905963584),(1919,7084369478401219371095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19cc633861b13f9 0x1aa435185050cb6 0x2b6446e85310552 0x239c10383551616) (w 0x189c31487a68553 0x23ac3138db8986f 0x32363068c5590fa 0x2b646468a1f11d5)) (q (w 0xaa45ce820706aa 0x1a0c69d8c488553 0xd240f64b9d8cb6 0xaa615488d89893) (w 0x315662a831b10b5 0xd8c2ed823d15e1 0x2b043b6862b032e 0x14c4179885b1cfe))) (q (q (w 0x237443e88e3040e 0x2bc63348b0b18aa 0x2c2415583f51a0d 0xd545788ad898ab) (w 0x96c5ca4af1840e 0xaa457888e6972b 0x332406d83d48553 0x4b40cb83710bb6)) (q (w 0xaa446c43719582 0x3c403f880c8553 0x34fa03fc1030212 0x8a43214af18c52) (w 0x32ae31580bd191b 0x157420f88a703d9 0x19fc656834f086e 0x19fc352851b149e)))) (q (q (q (w 0x2502453ca1f0c1a 0x229c1a3852709e6 0x1a9426f860d059e 0x19ac3348a1f1b92) (w 0x21f446c88eb0cfe 0x3972453c20706aa 0x1b4c39189dd1ca6 0x1f240668e2d01ca)) (q (w 0x27ec3a683970faa 0x17ec2828bc30ace 0x14c425086a30d4a 0xb743954397840e) (w 0x1e344ee80011cba 0x1f240668e2d1d9e 0x159c4fd874d0f96 0x629885870942))) (q (q (w 0x39fc25787e10b39 0x428286a90bf6 0x237429883970ce6 0x238c14a866909be) (w 0xb762c385e111aa 0x1cae10383551dfd 0x1d3646c88df05ba 0xb743a682cf0dcd)) (q (w 0x229c46c88df11c2 0xb76154820706aa 0x2b0418d862f1b71 0x1d3631886408dcf) (w 0x216a453c2351919 0x171a4a0c87d0dce 0x34dc49e86d30772 0xd741b18323048a))))) (q (q (q (q (w 0x14c473f876d0fda 0x137c46e894111d6 0x238c17982070cd2 0x161c2f088d911aa) (w 0xb7446f88e115b2 0xaa6154820706aa 0xd1c3168e3f0d81 0x1a94306860b1b72)) (q (w 0xb7633f88a9143e 0x192a154c2a911cd 0x16a41fb89418406 0x2bda646c5a702d2) (w 0x23ac29889fb11fe 0x216c56086e7114e 0x196c3318be305e6 0xb3c5858c8d11ba))) (q (q (w 0x19ac334887d11b2 0xd542508d810a0a 0xaa61548605040e 0x1b9e0b489410b51) (w 0x1a9a154c2a911cd 0x2fca453c6810a36 0xaa445948ff82de 0x1ac41918bb88553)) (q (w 0x12cc68b49418d6a 0x157c15483dd17e7 0xd261a48e9a991b 0x1a0c656cd3b03d9) (w 0x18ac1b84cc98cb6 0x226218dcac10636 0x21f442d8521173a 0x141452f8bb686e3)))) (q (q (q (w 0x238441483ff0b0e 0x17941ee8af906e2 0x281a1b8c05911be 0x226634f85731c0e) (w 0x19a444c831b10b5 0xc6e43e83dd0966 0x33429b86d5085d 0x161c76d8bb71133)) (q (w 0x23844148ef107fe 0x1643af83710636 0x2be446a84a1052a 0x237c2f288dd07ba) (w 0x81c1aa8c8d15b2 0x1a6c498431b8552 0x2f8c32d85a70b52 0x148442d43718c0a))) (q (q (w 0x4921ffc4b31a2e 0xf741ff475f9d66 0x22cc154831b1b02 0x11bc2b542a991ce) (w 0xffe3418a168637 0x5a2498c5551475 0xc7c5d34a078b16 0x297e02680e6942f)) (q (w 0x2b0435283ff0d51 0x290e3398a4287ff 0x2c7a5cec19715cd 0x26ac60587b10caa) (w 0xffa58fc3950942 0x13fc25643ff8a42 0x2b3c17880c5818a 0x15446eb427d84fa)))))) (q (q (q (q (q (w 0x13fe0a78d2885e3 0x24d2490c3831241 0xdfc1cc49358ab6 0x2b3e1c08de68733) (w 0x2b325d3cb4f1849 0xe041de4c0b9d4a 0x30961c08e68877b 0x2f5250cc6ab1431)) (q (w 0x5fc10c4bd58702 0x32361a18d228433 0x69a5e2c32b1789 0xb5c17c41a78bbe) (w 0x334e4908dd885f3 0x374a691c3191471 0xe5448b4d298bbe 0x28de0a68a36922f))) (q (q (w 0xaa24f2c31313c9 0x33144e64d3f855e 0x14a430d8a9e998b 0x2f4e2a78bd29aab) (w 0xc426c4c6051b29 0x11fc1e18247198a 0x2c2c6e6836f0dca 0x13ac28a4cc58cd6)) (q (w 0x190411781ec8a2b 0x196c23f88a10c96 0x374e15788b49b2b 0x1a9435486831875) (w 0x21ec4684c3b9582 0x379e1d185ae9bb3 0x16962d282550c95 0x1a9a1afc54306bd)))) (q (q (q (w 0x22a44774dfb8cb6 0x3acc13e81ec91df 0x2e744508aab1992 0x260c703c2770b16) (w 0x1d6634687589c1b 0x12ec4cd80c91c19 0x383645484a10966 0x2ff67598bfd1da9)) (q (w 0x1a6c320862b1555 0x169c0b383a3091e 0x1a6e302858b18d2 0x36e271fcc1b0b8d) (w 0x346445482dd1d42 0xb74067890085bb 0x29f653e86f89b73 0x91c18882290335))) (q (q (w 0x392600180090623 0x394e3d38ce51d05 0x91c188803707f9 0x11fc72483a71716) (w 0x433983968623 0x23ec68685e10b0e 0x241447e88b511f2 0x601980cf1c5a)) (q (w 0x1f8428284af1a15 0x14c473f85e113f6 0x23f445a88f911f6 0x28c21cbc4a1120a) (w 0x845e182910bf6 0x340a010c38f074e 0x39c19086ff1a6e 0x841fe80490dc2))))) (q (q (q (q (w 0x3bdc1d483b90da6 0x5e42f08587187a 0x233c4c8898712fa 0xc4400083971742) (w 0x3734729844708fe 0xcc250831906de 0x339443a4001840e 0x18c40f6402190ba)) (q (w 0x196c32088a10623 0x18141278d94872f 0x37340008e5317c6 0x81c010831906de) (w 0x2f5429a84ba8003 0x1d143a58ecf15a6 0x5e42f082a7054a 0x259466289670043))) (q (q (w 0x81c19389690942 0x2f8c1278396854f 0x1b9423f82a70c0a 0x33c18c836f1b9a) (w 0x378443488c112e2 0x2202000c3dd0002 0x444b88b119ca 0x195436f4001840e)) (q (w 0x2153c0cf1dee 0x2422000c2a91a7e 0x4334439780a6 0x2aea000c4b31a2e) (w 0x39843ad44af8a0a 0xd841ae823f048a 0x5bc69b81b29213 0x39406682bb0da6)))) (q (q (q (w 0x2cd46a14a318192 0x1ee428287030212 0x30cc51884bb13f6 0x54446589371312) (w 0x15ac30e8ca89787 0x1c0c3e48e4b166a 0x26ec28285070a1a 0x128425d89fb0f72)) (q (w 0x381c4c18a310a62 0x1c8445484b307ba 0x240413b8323063e 0x1db44178909064e) (w 0x239c34685311cfe 0x262449b82070c0a 0x38b42358d0c9463 0x1f24073856b0ace))) (q (q (w 0x38343dc89bb0e06 0x3b8c518894f00b2 0x240413b8bc302ce 0x242418f83270646) (w 0x20bc18c8c9702a2 0x39fc473876d0e42 0x2624250868d10e2 0xd5429888cb126e)) (q (w 0x44b68997040e 0x18bc20f8bc08003 0x107a484ca9f0c5a 0x10dc4848ba70aba) (w 0x24261b78dcd1a32 0x2aac2aa852713d9 0x346433f8eb71d2e 0x345c4848857086e))))))) (q (q (q (q (q (q (w 0x242600082a90966 0xa4a182c3051689 0x2aac0f68a1f041a 0xc146b283511d4a) (w 0x293c6e682d1101a 0xd54438831905ba 0x242400082a9040e 0x2e9c2e48ea88003)) (q (w 0xb76377862d1152 0x149c11584f30d85 0x311c3028eb70c86 0x2f8c555862f1176) (w 0x18cc60e43058cfe 0x366c66e45278b16 0x217245dc5210632 0x415488bb1a7e))) (q (q (w 0x14142fd81729213 0xe5435286a30a76 0x192412d883282e7 0x18ac3f2846908e6) (w 0x14d43c881731556 0xcc2508b1f0a6e 0x33c1038327052a 0x1ca20b9c39510de)) (q (w 0xa8470c817104e6 0x20ce3a2871b054a 0x14ec555869d1955 0x2ca40b9865b1066) (w 0x21ac2f28395016a 0x1284067805910de 0x81c19382950066 0x22ec585886510ae)))) (q (q (q (w 0x21b205ac8bb10b2 0x33c437886b0042 0xc9c42c80b50942 0x445d890910ea) (w 0x2172010c2a9040e 0x15fa05acd21055e 0x2a841524173825a 0x5e42f18bf88a77)) (q (w 0x1a7434d886c8d3b 0x12840678b0b10ca 0x2164103832710ae 0x405a8d2110ea) (w 0x12ea010c0210552 0x1fac5698a631aaa 0x5e458987490e96 0x1284067886b10da))) (q (q (w 0x8ac32440b58cfe 0x19a42b785711b7a 0x19fc5f681410c4e 0x2d433f8a6d10ae) (w 0x215c42c8bcd10ba 0x2f4a05ac67f14da 0x2d433f8a6d10ae 0x8600082a90042)) (q (w 0x2d615488bb0001 0x21c20a0ceef1589 0x15fa05ac021016a 0x239a154c12d06be) (w 0x434dc8711a42 0x39f2000c0b50042 0x146c3068e970aba 0xd6461d8a1f1b92))))) (q (q (q (q (w 0x19fc42d8ba510fa 0xd846dd87648043 0x1b3c56d80e6816b 0x1d943b489bf1376) (w 0x8601088ea86b3 0x84000887b0e55 0x1836585802191ba 0x1ee441d87031b2d)) (q (w 0xea43248d050936 0x30ec12a887f0c56 0x128446f85df11c2 0x33c43e885b0a42) (w 0x238c00a887b11a2 0x183446c80210002 0x1a344f385a48d3b 0x21f41ff858f0a42))) (q (q (w 0x4306869d10b6 0x860008a5b0042 0x4fc1cf8061070d 0x239a09fcbef102e) (w 0x3aec16e43ff8042 0xc644cb89ed1a32 0xafc438890119ca 0x25b400082071152)) (q (w 0xe9a15fc3ff0042 0x138c18c87bf134e 0x12cc4548ebb10e2 0x253c45482bf027e) (w 0x4fe00083ff0042 0x21c46728a531201 0x4fc4cb82dd8042 0x844b68207057e)))) (q (q (q (w 0xb74103413f87fe 0xafc01088e712da 0x25e44778870840f 0x19fc6dc8a4500d2) (w 0x44738207132e 0x21c2000c13f0042 0x401084b30eb2 0x10cc1d1400187fe)) (q (w 0x18bc320402187e2 0xc145f184951556 0xad2034c6050cfe 0x824634413f8cc6) (w 0x2c0c0f242078b16 0x39cc45841e59d5e 0x237a104c14b029e 0xd7215fc8b30bca))) (q (q (w 0x81c51742dd9c62 0x114456743058c0a 0xffe039810887e3 0x16962a6808f0249) (w 0x724702820d02d9 0x183611581ec82db 0x287234ec24306c1 0x277425f898f11fe)) (q (w 0x1cae29880cf1376 0x115c11d8eb10245 0x9b4324445988b2 0x52c0cb8c3a8eb3) (w 0x13c1d889b68f7f 0xa60148ace902f 0x205a419c0cd14bd 0xe0c55c4817819a)))))) (q (q (q (q (q (w 0x3cc00943838702 0x12f4297802890ff 0x26ec07380298976 0x6c05948ef8e06) (w 0x129425d4909803e 0x2344fa44bb8a6a 0x9a41638372934f 0x27d60678b3493db)) (q (w 0x287e4278055129d 0x38fa518cb5f07d9 0x195c36f82a30ca6 0x118c32346df854e) (w 0x29162a08bec88c7 0x119a527c55d1d31 0x9cc6f84097812e 0x1b7e06786de94bf))) (q (q (w 0xebc36f4adb82f2 0x196c6c94b1382f2 0x311c3358a2f1b02 0x107c1c54b1f8c0a) (w 0x2f0e4c786f896bf 0xd1a589c5e31625 0x293c6244bcd9612 0x8fc1b04a4f9ab2)) (q (w 0x96c0f6423f8652 0x2fbe6c58efc97a7 0x112441687b31571 0x3b243584ab999e2) (w 0x30760138b2897f3 0x30ce2f68d2912fd 0x305c3a782211545 0x1772551cc331a52)))) (q (q (q (w 0x12d42e045dd8cb6 0x22ac32444b58ca6 0x305e24c8b649157 0x1aca5a5c3af1695) (w 0xe41fc4c338c3e 0x36c15d4c3d8806 0x60e1d781829893 0x31225cbcb971ba1)) (q (w 0x29840c14c978332 0x15ac02787c90307 0x1cca655c3af1536 0x302a399c24d0da2) (w 0x306c1504cc58582 0x288a25ac657096a 0x1dbc4ee835d1486 0x288e19387d50f92))) (q (q (w 0x290e46783271169 0x306e33e832b0d69 0x1bd2681c3c70bb1 0x18a461346f5872a) (w 0x228c1608acc9a17 0x238c4ad80df1312 0x5c471448a391fa 0xcb40bf8a7a959b)) (q (w 0x1754022819a94f7 0xbf42b24d198bae 0xbf63db8bc7183e 0x24ba3dbc231100d) (w 0x44af8a670216 0x42e33485170afa 0xaea1a9c23906a5 0x446d4807808a))))) (q (q (q (q (w 0x307e1ca8cd094cf 0x5a2323c45f0c8d 0xfea0b4c5a90416 0x6ea1fdc54509b2) (w 0x292c1c54d21927a 0xf041fd83c91c06 0xf262a284d908fa 0x20a1fdc02d0ded)) (q (w 0x3502041c4d90a8a 0x3c1eb447d8002 0x123c73e4d2988aa 0x42e29f810a9a7f) (w 0x350e2a4813319e9 0xf62699c0591a65 0xf342ea43d98992 0xee436f4d558c66))) (q (q (w 0xbdc52446df8302 0xbd46f44a49848a 0x2742b54d6585ee 0x36ec37c87c901ce) (w 0x30740734d8b819e 0x1f544cf8703054a 0x362c297840d0816 0xbd412187290e5e)) (q (w 0x332c1ae836105ee 0x9c5534c1d819e 0xa9429780e70816 0x26fc6dd86cf142a) (w 0x30743b287690eda 0x1ca260ec0cf1996 0x2ea6c5ccd51916 0x39d26c9c49904ce)))) (q (q (q (w 0x32a26cace63008a 0x322c3384ca98486 0x37c2338c9c30db2 0x19942674027804e) (w 0xe241c584ce8db3 0x36e600088f49b37 0x2a8a4c0c9811631 0x29842638cfd09da)) (q (w 0x1be422589b51376 0x26dc0738a310df6 0xebc2ef85870b62 0x37460648c0a89db) (w 0x10cc6fb4e0781ce 0xac45f4df7881e 0x2662714c8db1c1b 0xafc7134e3f970a))) (q (q (w 0x392657c88d91166 0x392e0a5814f0bb1 0x394e2ab85511cf9 0x53c0a5800d1129) (w 0x27de4fb8538912b 0xf9e4ae83ad07cd 0x51a4aec51f1b39 0x51e092846108ca)) (q (w 0x197431683d709ad 0xf5a232c6c10d86 0x5245874d9d88aa 0xcac61f414f829e) (w 0x215c6af887c961f 0x17020a6c149029a 0x35421ddc5c30776 0x11741ea45c181be)))))))) (q (q (q (q (q (q (q (w 0x215e06f8bfc88bb 0x32826afc4db099d 0x13c52f4e5d85ee 0x1b3c3a380e70542) (w 0x297e1648b908e8f 0x1b0c1bc88a506e9 0x229603a80fe86f3 0x35e25c8c5451af1)) (q (w 0x7942ea4d798a7e 0x189c32d86850d0e 0xd0418e41e597da 0xd8218ec2e303be) (w 0x2f7a1a0cd371942 0x9dc15e82ed0082 0x161c71d83e285db 0x1d9c4e1869887c7))) (q (q (w 0x161c2f087849cc3 0x428789989cd3 0x26d450584b09cdb 0x13c0c14a0b941e) (w 0x11c4288856c8307 0x3a061e68d0a9ce7 0x77c101820d115d 0x3a6e58989529d1b)) (q (w 0x2dde23b8b771705 0x2d6e297846b16b5 0x39a55ac0591569 0x28aa74ec04f005a) (w 0xf345cd4e6b9cd6 0x3a8629f892e9737 0xdc2752c0591535 0x174c6134ea994d2)))) (q (q (q (w 0x16540da45d38b16 0x38d434883990b36 0x283c25084b11386 0x6cc2cc83988b37) (w 0x39f407284210376 0x14a42aa855d1356 0x23ac2cd86730d82 0xd84194831f043a)) (q (w 0x1dbc39189bb1b16 0x34dc25887d50f92 0x235450784a10da6 0x143c4e18c8b11c6) (w 0x44464983308733 0x236c41983990ada 0x238c46a82d309ba 0xf7428783550346))) (q (q (w 0x2ca433589c3141e 0x235446d84e31066 0x1c0c26e82d38abe 0x11921ccc8e70faa) (w 0xa541a786f7004a 0x12cc3358b85059e 0x68c46a855b0192 0x2b44348446586aa)) (q (w 0x11944758675047e 0x143c66a8c8b11c6 0x11ac017892088cb 0x17945918c7307d6) (w 0x1645888465072a 0x239c1cc88d909c2 0x1f343b78703152a 0x143c2af88e30faa))))) (q (q (q (q (w 0x1cb2232c9c3141e 0x2dba2ccc23f18b6 0xe643e5459b8c1e 0x295e2988a568733) (w 0x1e7e3cf83c10011 0x13cc22b84351cf9 0x2dbe699856a89e7 0x7b2699c61b1aad)) (q (w 0x10dc4744d578472 0x394c68a8e7c9d5f 0x36f442d85230a36 0x299c33f887d1d5e) (w 0x146c73e4d1591d2 0x299c68a8c589b7b 0x2b2c5334c5991d2 0x23a268ac8d911d2))) (q (q (w 0xc9c6ec4eaf8002 0x39f2758cc5911d6 0x3ad63248b87090e 0x39f403b8493171d) (w 0x2b1275bc1290c62 0x3adc31d8559011e 0x3aee13581291d6a 0x237c57c85df1249)) (q (w 0x2b0428283711d93 0x34541ee887d1876 0xc1c7644ed191d2 0x21f428285231cfa) (w 0x16dc5644ec987ba 0x1eac70588df0bf6 0x32c1b886a9187e 0x39c12482f30eb6)))) (q (q (q (w 0x2774299836106ba 0x288c3b7899f0e06 0x15b43ea87cb0f92 0x23ac1ee8c5311c6) (w 0x11dc02a88e918b2 0x1b546864a239a2a 0x2a5c3f285330196 0x2be261fc47700aa)) (q (w 0x39f276cc38f1dba 0xc1c76e864b0866 0x30fc2ef88df13ce 0x9547648a231db2) (w 0x15423b8ed1042a 0x21f455e8ebb1076 0xf742d888e311aa 0x316447583551a2a))) (q (q (w 0x23a443d88d11d62 0x20ea183ceaf11b6 0x11a423b86491d6e 0x3abc46d8abd1a2a) (w 0x3adc75a49e791d2 0x1bfc3c383e89d6f 0x30fc37080e70b72 0x279c75b883b00aa)) (q (w 0x141461d8ed904aa 0xc1c0648abd10fa 0x236c474887b11a2 0x34541ee8eb11d5e) (w 0x23544718c5911d6 0x3b240bf8a2293cf 0x2af402a84770dc2 0x21ec46883070192)))))) (q (q (q (q (q (w 0x3ac475788db11d2 0x18ea4f3c9e71a2a 0x1cc75a8eb71a3a 0x279c41d826b0252) (w 0xc1c06b80dd1002 0x236c47485b1157a 0x1b72183cc591d5e 0xc1c42d46dd8926)) (q (w 0xc1c5ae88d2860f 0x37406b8d9a860f 0x1b7473e49e795c6 0x1d8466d46dd909a) (w 0x11dc2b685051db2 0x1e2c1ee887d00aa 0x9ac36e4a238faa 0x32c6f687aa8dbb))) (q (q (w 0x924121875b15c7 0x1c0c1b0835d01ce 0x154511876f133e 0x235455e86dd1076) (w 0x23840d188e911c6 0x21ec468832710b6 0x23ac1838b5d11a6 0x3abc46d8d1518b2)) (q (w 0x92606f88d080ab 0x5bc2ce8b050375 0x176c2fd8585047a 0xc1e3208c670c92) (w 0x18ac61d85231b79 0x1efa2cec87d0c52 0xc1c2ed84690e62 0x1dbc67586a28dbb)))) (q (q (q (w 0xaec3c585fb063e 0x13240538af3176e 0xafc57c86dd0752 0xd5456c83dd11be) (w 0x19a402a88b300b2 0x319c2c286630cb6 0x3abc46d885b0b3a 0x167464488e91a2a)) (q (w 0x392236ec8e910b6 0xea43c1830708d2 0x17ec2828bb71592 0x319c2c28dc11672) (w 0x167446f82bf15f2 0x216c5f783dd06e2 0x23a436e88d300b2 0xc1e02a88b31a2a))) (q (q (w 0x16764cf87e9168d 0x216c189887d1d51 0x221c73e46dd91d2 0x148c41d851b04b6) (w 0xbcc560850516ee 0xf7443e83711b02 0x345442d80551166 0x360c36e88d311d2)) (q (w 0x1b763ac883a8a37 0x22cc7248bf508d2 0x307a398c3dd15f2 0x26d4283850d193a) (w 0x186c39887830fb6 0x178c46a8a63073a 0x1643c4815302f2 0x237c45983dd15f2))))) (q (q (q (q (w 0x39242358c9e873b 0x2c6c0dd8aa9183e 0x1fb43918a0f136a 0x5e41ce87ef0fce) (w 0x23842f188d50b26 0x237c1ee8af9060e 0x22cc68a80590a36 0x4d43be439d80aa)) (q (w 0x1a0c2b28b208a0f 0x26d460f85fb0d46 0x141c41d8bf50f06 0x21f44698bef073a) (w 0xc1c47085e310b6 0x2be447480551166 0x146c46f8d1507ba 0x39a470d8c9c873b))) (q (q (w 0x1f3c70c8aa9183e 0x1c8c50789b514c2 0x1e2c3c187810f0e 0x2aa2283c5870bc6) (w 0xecc5538c571422 0x3924579846b08e2 0x2be402c839d0a0e 0x23ac1ee88e311aa)) (q (w 0x22cc18388e118b2 0x146c46f8d1500aa 0x178c6b785c680ab 0x120c69f43078b0e) (w 0x141e6ba88dc873b 0x1564748a6700aa 0x21f428dc2cd1dad 0x1cc62c9866a8b8f)))) (q (q (q (w 0x22cc3988b130ee9 0x171c6ba88db11c2 0x19241078d568b8f 0xfaa3acc2e30c96) (w 0x2a1c3d147758766 0x2b240b78bfa8efb 0x192c30d85fb02da 0x5b62c385df0c92)) (q (w 0x1efe2878ab10ac5 0xdda3edcbe918cd 0x380440c488785fe 0x3141774a11904a) (w 0x2a1e1398acc9447 0x235c2c589e51935 0x2f0a4f2c87d1b1a 0x20ec3428b35140a))) (q (q (w 0x11fc24c848b1cfa 0x18bc4434ab1819e 0xd0c41d86bf04da 0x28144c786f9166a) (w 0x23840bc80cf10fa 0x22cc2c988db13ca 0x221e4738b7b059a 0x39f4317859b0dc5)) (q (w 0x1a142b288610c92 0x36c2343c87d0d0e 0x221c4c781350df2 0x23645588687140a) (w 0x27944708b1302f2 0xb342c988b3019e 0x4d647388db16f6 0x21f4343c55b1919))))))) (q (q (q (q (q (q (w 0x5dc53e4135826a 0x221e32b87430196 0x216a4f2c66911cd 0xcb46414135826a) (w 0x16744164a058656 0x338a2cec6b31062 0x2d744734a7d941e 0x21f4590885a9563)) (q (w 0xc3c3158b309583 0x204c4d44b0585fe 0xbcc41b883a9027 0x270c50a8695186a) (w 0x23ac33a882b105e 0x239c02a850f026a 0x271c1008a049637 0x2c6c35a835511c6))) (q (q (w 0x239c02a85930cea 0x1b7259cc13511d6 0x2ce43df846908ee 0x19d458d8b190c36) (w 0x4d447588e700aa 0x23407881228dbb 0x4bc41b82ff1d6e 0xefa3dfc87d04da)) (q (w 0x1dfc14283e90bc6 0x2a543a186d51c16 0x15b43ea87cd0e06 0x216a58dc05908ee) (w 0x14cc58d883b0f7e 0x235436e85290a5a 0x164c0e7850f11c6 0x239c02a813511d6)))) (q (q (q (w 0x39e236ecab11166 0x277434886b30bf6 0x19d437d86f91386 0x3fc0788e7c8f7f) (w 0x318403a84211a3a 0x23545888c7b10b6 0x27a41b5836511c6 0xc7c1b487bf10fa)) (q (w 0x164c02a850f0dba 0x23ac55888b311ce 0x2c6c41d4365826a 0x2354296853306ca) (w 0x143c55888b311c6 0x4d44758593039e 0x158a0e7c8e700aa 0x270c50a869110c6))) (q (q (w 0x73c4d4882b105e 0x19d436e831f06d2 0x154287813511d6 0x96417f41cf91ce) (w 0x4ac1b5cbc706cb 0x73c5bd46dd9642 0x21f41b58ac0839f 0x27ea1b5c85b0256)) (q (w 0xdac2c987bf819e 0x143c46d85310942 0x23ac0e788d909ba 0x27944738055026a) (w 0x14c40678812839f 0x216c43e8aec86d7 0xdd2431c1cf11ba 0x222c18f8b2106ca))))) (q (q (q (q (w 0x21f443188d1019e 0x216c09c813511d6 0x2c121b2c1cf11ba 0x154346887d0b1e) (w 0x239c0e788dd0b8e 0x218c50388de90c7 0xdb418786930bf6 0x171c02a867505e6)) (q (w 0x4d447581cf11ba 0x1172166c8e7059a 0x162c61385d7008a 0x1144e6430f9616) (w 0x384a022c5d50bae 0xddc43e865b0cc6 0x1140e788dd0272 0x2c6430d82cd06ee))) (q (q (w 0x2b4c18f89c3105e 0x33c4d5888b0f62 0x4e41b282c30b26 0x23742e3805510b6) (w 0x4d447588e7039e 0xa940f78a86859b 0xd9618f89e90542 0x21f4468859315d9)) (q (w 0xdb60e788dd11ce 0x141a22ec6291cf9 0x30a283c8e7039e 0x117458640c3818a) (w 0x15fc42d8ddf0a32 0x17942948abb08d2 0x1b52062c05911be 0xdb40e0845d8762)))) (q (q (q (w 0x314289885b081a 0x238c46a85e500b2 0x14dc29a80550d1a 0x2be446f84a111b2) (w 0xb342948133177a 0x23ac2e3850711b6 0x73c46e88e7026a 0x31428d88b2818b)) (q (w 0x39aa062c8e710fa 0xd9468281210752 0x1eb43d1899f1376 0x38c1434365819e) (w 0x26b40028a2b13d2 0x382c6d18933004a 0x12841b284b1071e 0x19ac1618b5d0b16))) (q (q (w 0x412071c1331bbe 0x18ac31e82ff02d2 0x38c282830f0afe 0xb0c459885b0186) (w 0x19ac2c58b5d0e62 0x4cc5de88d9018a 0xb3429485350a6e 0x23742e3850711b6)) (q (w 0x1a3409a88eb039e 0x238c46a88e700aa 0x122c62740c390fa 0x9641808b92818b) (w 0x41607780fe81c7 0x31aa09acc111351 0x36b41eb41cf8c0e 0x37c26b42879802)))))) (q (q (q (q (q (w 0xb360278b288587 0xc067318d9507a9 0x28121b2c9cf1371 0x146442d436d864e) (w 0x146e1a788d08a0f 0x146a283c50711b9 0x141c1ce451b819e 0x16e46f6450791ba)) (q (w 0xa946828cb70062 0x21ec00a88d1019e 0x128427083991166 0x157c47188d50966) (w 0x26ec3ea899f00aa 0x32dc39b45c78f92 0x32406f8b1111a2 0xbc61d483b305e2))) (q (q (w 0x85e3ee82171be9 0x85c3a380cb0e6d 0x2354459887b11a2 0x30c46988e711c6) (w 0x85c2f18cee842f 0x2e1404d88e105e2 0x236c26e88d9093a 0x106435e861b0b8e)) (q (w 0x1c0c4cf84350abe 0x1f3454a87c914c2 0x270c66a8c8b06c2 0x13dc360831f0f96) (w 0x15b43ea876f09e6 0x141c4f284690a0a 0x30c46988e700aa 0x186c7278dd88137)))) (q (q (q (w 0x23ac33a826b0c86 0x1d84161421780aa 0x11943358391059e 0x17ec10b88b300b2) (w 0x270c4ee8a950d22 0x12743e587c90f9a 0x11a426e856d11b2 0x157c21a84f30a0a)) (q (w 0x23ac33a84f50832 0x234c28380550136 0x9a10bc8e70186 0xa9407386b30436) (w 0x267c38189dd06c2 0x31fc3ea87c90ede 0xc9c58082f705ea 0x24bc06480df11a2))) (q (q (w 0x11a447188d5042e 0x23ac33a84f30a0a 0x141c47380550136 0x26aa013c0c311a6) (w 0xe6433442178a62 0x127415c82c51166 0x48409380a90132 0x26a418f82170192)) (q (w 0x1f2446889bb13ba 0x236c298856912d6 0x13cc2828469004e 0x234c283855f086a) (w 0x23ac27c84190186 0x149447380550136 0x141c2af868d086a 0x376a013c8e700aa))))) (q (q (q (q (w 0x393c1508bb90cae 0xff204dc675064e 0x155c54f40a98872 0xe4453542178c5a) (w 0xe665fc86b485e3 0x158a232c12910ad 0x15f224ec53308d6 0x12c2279c581004e)) (q (w 0x36415b44f79242 0x4c42bd44f984fe 0x158e03a8d1c8a0f 0x301a2b4c08b016d) (w 0x33442d08af3053a 0x1c0c4da87870faa 0x161c2ef86fb0dfe 0x15f609b857a853b))) (q (q (w 0x3baa2e3c2e90c19 0x10f41d146b58b16 0x814306401f803e 0x16c4551443d85c6) (w 0x1cc61e58e588c1b 0x1b5a39bc4ab1515 0x1b5e13b828d055a 0x65c5df82390575)) (q (w 0x4c61183d48473 0x162c2ec845f10af 0x218e25584a90016 0x9dc17182ab0519) (w 0xe8c57880128557 0xa242d585a90876 0x142c5827d134a 0x12ac06084a90cba)))) (q (q (q (w 0xaac43185d6800b 0x215a002c58b000a 0x175c15d845f01b2 0xbac344800b0bb2) (w 0x162c13b80050cce 0x199c17782e50dae 0x1613b858b000a 0x162c0cb8c5f03d9)) (q (w 0xa42060c0050022 0x3660b285a9041e 0x4400280c1197e 0x3032002c2770b16) (w 0x106414881ed095a 0x399c2d483d50c12 0x169a060c00302ce 0x181466486a51dea))) (q (q (w 0x176402182391556 0x228413b87310332 0x43e2427d8b16 0x372a13ec00504fa) (w 0x14c46da42ab8292 0x117e4cb895f12da 0x1762155c2ab1159 0x65c5df863707aa)) (q (w 0x59c73382911556 0x9dc2c5827d0006 0x9f622f82ab132a 0x52c0cc80c10711) (w 0x162c2eb85d5177e 0x189c060c00504ee 0x9dc2c580d888bf 0x169c31e857881b3))))))))) (q (q (q (q (q (q (q (q (w 0x13ec27a84130746 0x9f41758667095a 0x10c16082bb09ca 0x1cc40cc85d9176a) (w 0x186c00282770b16 0xabc49c41998182 0x7b40028199095b 0x15e20ccc0d908be)) (q (w 0x199c00484fb09ea 0x139417286290c7a 0xb041d0829104fa 0x399c60185ab0b52) (w 0x7b422f819902ce 0x30430d82770b16 0x399c1ea419981b2 0x8e42ec80430712))) (q (q (w 0x162c0cc81970c6e 0x306060800504ee 0x30606082af1151 0x39620ccc1670959) (w 0x18a4004423987a6 0x16aa13ec3870742 0x7b4552827d0332 0x1754725819701b2)) (q (w 0x8e400282770bb2 0x32b20ccc58b0182 0x16ac1d08009154a 0x9dc06c838902ce) (w 0xf342c58239000a 0x3612002c0c10332 0x140038149029e 0x162c0608199078e)))) (q (q (q (w 0x59418b8290800b 0x36600088be8183 0x257a0ccc1651cbd 0x142c278427d8002) (w 0xb5c76142e58946 0x117e0998be687a7 0x18146358d2f1b95 0xa8476082a2895b)) (q (w 0xd6c0fb869289e3 0x89458c44f585ee 0x2b5415242259352 0x48a27dc4a1019e) (w 0x153c75f463781de 0xf6602183d88d4b 0x35e22d2c1310b49 0x15740a346d7894e))) (q (q (w 0x1cc62f18b4a828f 0xd923acc43d0eb1 0x17ac1e943658aae 0x215e2f68d2687a7) (w 0x37da431c12917f9 0xeac5ad488b8876 0x24ce2f18ab49143 0xe5a4d6c3951415)) (q (w 0x76465443978496 0x1aee72586ba83b3 0x60a22cc45b08b1 0x7646f9418380b2) (w 0x116e6438d8a83b3 0x398a4dcc39b039d 0x4c00780090712 0x8a468c47a78f4e))))) (q (q (q (q (w 0x29124e6c6450bae 0x150c0b949cf8d0a 0x35940a141738a32 0x187c2f687411772) (w 0x28161a38c2c8287 0x1032503c2f716c1 0x33c71682751cb6 0x38b420681db019a)) (q (w 0x9d62a781e483b7 0x175a505ca731619 0x291632d86e30452 0xe62535c48308cd) (w 0x19ec402840d0a6a 0x19dc27586948733 0x19d427a8cfe89d7 0x270c418876f0a1e))) (q (q (w 0x32c36a467b9056 0xb34539c0e7100b 0x2a2e2998c61081a 0x1b5254fc4711c5d) (w 0x422551ca73009e 0x3a52558c5210632 0xe7c2d54ab5857a 0xb6416b82a09583)) (q (w 0x3c1e88d0a85af 0x273216cc58b15fa 0x17540b3815f0042 0x866358c690b16) (w 0x2736164830b06e9 0x16e42db8c4b1a09 0x38d427a8a3495ab 0x1ee43d8876f1386)))) (q (q (q (w 0x5e40bb8acf1a0a 0xa9429b853502e2 0x33c250832712d6 0x37f472e836082e3) (w 0x1dbc41986d31a6e 0x13d45664aed8e06 0x2bc61398651052e 0x18b4199851916fd)) (q (w 0x153c0968ddf0d7a 0x18b42418b08960b 0x377c58286850666 0x3a640968c4d1782) (w 0x23644a9888f0a9e 0x44ac433390ca 0x133c24483d6911f 0x197420785791b32))) (q (q (w 0xa8457882a48913 0x2bc614a8033064e 0x1e4449082cd0ee9 0x23a23bac4a307ce) (w 0x27e2582c8cd14b6 0x132a25ac327096a 0xc9c06780591b76 0x2c14294854f1332)) (q (w 0x25ec28a8b228997 0x1456250893b131a 0x39a4fcce0b07d5 0x341258cc0cf0e02) (w 0x5bc5cc83a90ba2 0xc9c58c874b054a 0x26d46e145d1819e 0x2b3470c81530e36)))))) (q (q (q (q (q (w 0xa84152865504e6 0x109428a4b198bca 0x2b4c5918c731356 0x1d243a58a0f0f0e) (w 0x7041d58b190e8a 0x17444bd8bf70bca 0x2c4c02c84a1130a 0x24ec4c68327019e)) (q (w 0x10961ee8b050abe 0x26ac1d58c790a29 0x33c02c81c118e6 0xe542f2858f0942) (w 0x1d243c38745141e 0x2c142af874b15a6 0x7bc31a86e28a2b 0xc7c65086c10d86))) (q (q (w 0x261458c83b10da6 0x33c58980590382 0x26342f283950a2a 0x132c58288ad1276) (w 0x132e25084251332 0x2c4c4c285270601 0x26641ee84b3160a 0x1096265897b084a)) (q (w 0x2c32265cd7512c1 0x75228aca630c36 0x1094265452780a6 0xa4a212cb0b12a2) (w 0x27341bd8b45149a 0x246c38480548997 0x2f3c4c24425884a 0x2d3c60580c906ce)))) (q (q (q (w 0x2d0c146887302a2 0x9dc1608961115a 0x136c4a8897b00aa 0x21421b3c4251206) (w 0x8f4125816f17a2 0x6f40dc891b180a 0x21cc0a88cc7169e 0x26ec38c8b43051a)) (q (w 0x26142f18dd119fa 0xb0413b8367000a 0x109448188ad00aa 0x1284582895100b2) (w 0x218a0dcc4db12c2 0x18a458485d7055a 0xd9e242854d0cd6 0x19a2212ccc511d1))) (q (q (w 0x140a0dccb0b0372 0x364a281c0f10a32 0x6e44ca45d180ea 0x18d46c7896e8c6b) (w 0x31541a346e3932a 0x6bc07349cd8c4e 0x1be43dc899f054a 0x240c0678dbb1356)) (q (w 0x14a43ed831f139a 0x19ac3348b850c4e 0x1b8c4bd85e512a2 0x265431a896f115a) (w 0x305c42841af919a 0x33c45686e100a6 0x2654157890302f2 0x35646118e848dc7))))) (q (q (q (q (w 0x1b0c35f865b09fa 0x2e9a27ec6e3063e 0x21cc0c280c50406 0x31645685551d0a) (w 0x2f04360865b18bd 0x2142371c8ad018a 0x16bc02983f7185e 0xc7c30481650dc2)) (q (w 0x18bc06286e31782 0x33c0bc84fd0c5a 0x19a445682af1206 0x254447480c5932a) (w 0x26142f085e312f6 0x29fa0d7c8cd035e 0xb0413b84251806 0x23342f0897b11d2))) (q (q (w 0x2f3c5a74425932a 0xb0413b8873051a 0x26144ca88ad11d2 0x25ba212c903084a) (w 0x214227ec63519ca 0x246a1f2c9f507ca 0x265447484fd0e12 0x6be21281af1332)) (q (w 0x25bc29485311c7d 0x2d92212c9950c6a 0x339424c89990c4e 0x1c24334891b09c2) (w 0x1ee438189f510a2 0x22b421280cf1356 0x233431a896f0966 0x10964ca898511d2)))) (q (q (q (w 0x12840738b110051 0xb241f244fd819e 0x33944c7891b0df2 0x22b406289990a62) (w 0x23a44ca863512de 0x2c4c4a880cf02f2 0x1b22062c425119a 0xa942e186d51c76)) (q (w 0x161c0bc89bf14c2 0x1f6466c8aa687cb 0x14c429583e50f46 0xa9c1da86df019e) (w 0xa9e2c381790942 0x54c2cf86030369 0x1b4c71d87fd0e5a 0x3b3c3f582a50daa))) (q (q (w 0x9cc38c87d9133e 0x263c3dc87b10f6a 0x161c15389ab162e 0x33c36f80c512f6) (w 0x25bc250893b131a 0x10940bc81af0c6a 0x34441a40c5919a 0x92c50d41af8772)) (q (w 0x240c1578054854f 0x1f6a062c995018a 0x155436043e58c4e 0x1340ea44258d0a) (w 0x1522cfc17b019a 0x3164ca80c514b6 0x154c26b82c31cd5 0x18d44b746c9894e))))))) (q (q (q (q (q (q (w 0x106e32b841a8c6b 0x132a371c277056d 0x257c09c830b0592 0x236c2c7802b12aa) (w 0x3a9a265c90d10ce 0xacc4ac816f0b2e 0x5445a78eb3179e 0x9dc5a1828d16b2)) (q (w 0x2e322cbc8930582 0xe123edcd37159a 0x101c28584a308f6 0xe5412580eb0812) (w 0x2ca438386d50f42 0xb841ad85e500b2 0x32843ed867904e6 0x163c46d802b12b6))) (q (q (w 0x1643918e190ede 0xb8649186d30bca 0x102647a859712bd 0x1641ca85e505c2) (w 0x1022170c86711b6 0x1b4c17082f50fb6 0x236c1ca895b1246 0x179402c87231c32)) (q (w 0x1d0c47a42e190ce 0x219c170895f0b2e 0x236c02c83950bca 0x22ec43342e18e06) (w 0x25540d182e112c2 0xb862c788db0056 0x219c01588bb12a9 0x25842c781a311b6)))) (q (q (q (w 0x194c26389208813 0x399459145978bca 0xbc2cb86799652 0x1f8c6398af30892) (w 0x132c170878b0f5a 0x10241ca895b1246 0xecc2638aa6805f 0x1b540d445978b0e)) (q (w 0x144c3298b228353 0x92c0ea44c7898e 0x131c3a7879d08f6 0x11242cb81a90062) (w 0x1f8c6398af319c6 0xb84015878b0f5a 0x236c20484cb005e 0x163c4ad892300b2))) (q (q (w 0x36fa017c3950bca 0x23ac34888d10ce6 0x14a4298842715da 0x208c0888c7f1916) (w 0x1eb45078a590f96 0x2792170c8d511c6 0x1f543e5870305a6 0xbc421188d918fe)) (q (w 0x31425082e10962 0x19a2170c8db14ce 0x6ca169c8d905a6 0xb4c02c8b2302ae) (w 0x159c10e87cb11ce 0x1cb469b833106c2 0x20cc3698b290e26 0x1dbc381872319aa))))) (q (q (q (q (w 0x128417088d511c6 0x236c53380c51916 0x1034720828a85a7 0x14bc29588e711d6) (w 0x1f5408885290a62 0x235447182d30f72 0x128453380c505c2 0xa64088428b91b6)) (q (w 0x1c0c50a82d39066 0x238c14588251046 0x236c53380c511aa 0x14ac553428b85c2) (w 0x1c0c3e582d28813 0xb8414587ad141e 0x23544718a67018a 0x39841b1428b91b6))) (q (q (w 0xb4e12282f70bfe 0xb8610884430c31 0xa2a263c5310449 0x334369428b8a1e) (w 0x137c14588dc8997 0x30c46988d909ba 0xebc57c8bb68ca7 0x161c2c78d7511b6)) (q (w 0x2f3435f470787ba 0x189c4e7865b073a 0xc1a41ac87d1b1a 0x1c1c428c5ff127a) (w 0x236c41a88e11052 0x179446a88e31aea 0xf742c78af900b2 0x239c06181a315b2)))) (q (q (q (w 0x2be44288bb68e0f 0xf742c788d511c6 0x21462c380590bca 0x22b62d883dd1052) (w 0x5d45078a9109ed 0x17f42ff878302f6 0x17945db8af3060e 0x357a474c58700b2)) (q (w 0x35d446d493b8a92 0x22b647388ad127b 0x20aa4e6c8d50da9 0x27341cc840d14fa) (w 0x27361d888d511c6 0x27962fe85131325 0x26ec67181db0979 0x2bcc3c18781141e))) (q (q (w 0x163c57c88d5139a 0x19d425089e507ba 0x2bcc4de84b883b7 0x12840ed83ab0a6e) (w 0x22b457c8d7511b6 0x163c473870711d6 0x146c36141db87ba 0x186c33a8e4e8d87)) (q (w 0xea468385db11d6 0x1543d8882b097a 0x303a383c0c311a6 0x12f42d187b90d1e) (w 0x13c41d581550caa 0x10340e98325196e 0x144c6f687130e2e 0x12c467186d30daa)))))) (q (q (q (q (q (w 0xf7446a88e315f2 0x237c06780c311a6 0x16c446881d380aa 0x1c0c74e87b9133e) (w 0x1c1c4da8a0f0f72 0x22b646880cf02de 0x393c418899f03a5 0x176c475861b0cea)) (q (w 0x12f475183a91a0e 0x30c4698055115a 0x1c1c4da8a0f0b62 0x74e46880cf02de) (w 0x22b606181a315b1 0x13ea4e6c53112d5 0x16e06786e100b6 0x1094130859b1cf9))) (q (q (w 0x293643e8d59185a 0x299e17a82731041 0x38821acc0cf06b1 0x393a53ec9bf1376) (w 0x13ec4cf85b51062 0x33c2508ad5054a 0x11742f44a7f864e 0x20c41cc87530fea)) (q (w 0x19d43a2899f1c6a 0x74c71a83bc88bb 0x5bc0188b990e0e 0x23541d4845d054a) (w 0xc9c06784a10346 0x23844b585350a6e 0x234402a867514fe 0x30c46988e3002a)))) (q (q (q (w 0x393c1398e228063 0x20bc27a82a10732 0x1d9440c899f1c6a 0x13ec3dc87b115a6) (w 0x29fc01884bd14fa 0x19d44b583270a6e 0x54250805511aa 0x33c06188d311c6)) (q (w 0x21f413a403191a2 0x37c20e9c03111d6 0x1e34139829709ea 0x270c0c0817f0b66) (w 0x195469985ca84eb 0xa8e15282a3063e 0x19443398a170541 0x74c47082a304ea))) (q (q (w 0x1ed43b7899f0fd6 0x235468287b90f62 0x238c00a84a100aa 0x234406780c311a6) (w 0x20a20e9c03111d6 0x2a72151c5b11616 0x19a43138d070ae2 0xa8c47081e50cd6)) (q (w 0x23ac0e9887d0752 0x7fa018c87b0062 0xe5c09a8c511132 0xc8c17a86750496) (w 0x190430d8e1e826b 0x31443b285fb13ba 0xc8c17a867506ba 0x7961338bd283a7))))) (q (q (q (q (w 0x17ec30d8ca71c99 0x126c0f2864b0c92 0xbd419181351076 0x22cc46a887d05aa) (w 0x30c46986750062 0xd9c73e413580aa 0x21f4303885b02e6 0x126c373849b0b16)) (q (w 0x39f2151c58b0062 0x1824303826f1baa 0xb562c581730dce 0x18f410381690211) (w 0x4b416a8027061e 0x162c69d82a310b6 0x23ac09a81db11be 0x12cc0618055106a))) (q (q (w 0x29ba0b4c0311166 0x216c75589d7010a 0x1bcc51880a30192 0x33bc41d878b0496) (w 0x11a424d848f073a 0x178c1ee882900b2 0x7ec688408591c2 0x6f40dd815702ea)) (q (w 0x33f2051c7230de6 0x14d4475862d0d86 0x1ee4398899b1c16 0x1c4c37580a30f16) (w 0x235447186d31652 0x178c2cf84a100b2 0x39f42828917088e 0x275c09681730afe)))) (q (q (q (w 0x1c8c5038d208147 0x23ac3dc81350ede 0x377c294854f1336 0x2354471812d0146) (w 0x21425088e10bc6 0x30c469885b0496 0x15401888b300b2 0x39f413385628147)) (q (w 0x21f40b988631bbe 0x205446f41758262 0x4d45c788510c76 0x275c2a688eb00ee) (w 0x4c404280550a9e 0x20a447080a31076 0x216c06188d307ba 0x16ba09ac0311166))) (q (q (w 0x29ac059863f16a6 0x237c0398ac71212 0x39f448b8801011e 0x14141ec80db01aa) (w 0x13cc2bf81751bbe 0x4c442d8173026a 0x234c04280a31076 0xf7401888b30186)) (q (w 0x22cc456816911c2 0x146400740858062 0x15432986688147 0xc604280311166) (w 0x24f2042c12d1791 0x277404d40318062 0x1f543e587c9133e 0x20ec3e8876c8137)))))))) (q (q (q (q (q (q (w 0x237411e826b06c2 0x2ce06188d30062 0x4c63d687031545 0xc446e850f00a9) (w 0x1c2c07482e4826b 0xbd417b8e311772 0x2c1c5618db50f96 0x32e2074c6750ace)) (q (w 0x1f2c22888570e4e 0x159c56e82f50652 0x27f41698a571586 0x33020b4c5310cea) (w 0x277411f8e451c86 0x1f243b789c31376 0x5d633a87d50f96 0x330451a8d451061))) (q (q (w 0x14c455c856a837b 0x9144138e4483b7 0x289411f41fb85ee 0x38c40de89a9040f) (w 0x14240ba81db0ea6 0xa5446a88e302d2 0x7ec29889c9115a 0x234c01888dd0cea)) (q (w 0x131a0b4c0550186 0x17d20bac23f144a 0x11a458441db8a1e 0x15ac23580b08547) (w 0x142428887b3142a 0x5144fe882d105e 0x19d42988c670c36 0x238c46d8d8d11d6)))) (q (q (q (w 0x237446c805511aa 0x27744c040b18062 0xc446e81110f92 0x1f2c54f414580aa) (w 0x2002172cddb05ab 0x291c27c82611c0a 0x21f406f82c50322 0xe76551840c86cf)) (q (w 0x20c441587030f1e 0x235447188d11c9e 0x15433a80c311a6 0xbd43b7859887b3) (w 0x38c435981ff1062 0xb4c492847118b6 0xd9c45982bf00b2 0x319c30d83d90472))) (q (q (w 0x2354471858f072a 0x15433a80c311a6 0x4d40a2852d0a66 0x38c2228c03111ba) (w 0x20ac33d89c31bc6 0x20ea22ec7fb0cea 0x7bc17b846516ee 0x11743598e3110b6)) (q (w 0x2354471887d18b6 0x14a402a8675026a 0x234c459803111ba 0x2a543b044c78186) (w 0x2a7c73e87cd0d92 0x237421084710722 0x393c46844f38062 0x13cc62d84c708ba))))) (q (q (q (q (w 0x235447188b300b2 0x15433a80c311a6 0x322430d8135028a 0x237c740803111ba) (w 0x2a7c54544f388a2 0x20c44178703142a 0x235447188d11c9e 0x15433a80c311a6)) (q (w 0x13e601888dd0a5a 0x13e411c836709e5 0xc446e8c890c36 0x23ac22888df028a) (w 0x2c66c680b111b2 0x51623583ab1535 0x7ec4e484a5037a 0x19d4298816902ea))) (q (q (w 0x237402a88d511c6 0x16406188d30062 0xd1c1518b6e82d3 0x189c1f285290a36) (w 0xafc0b488eb170a 0x237443e887b1166 0x5a646d88df0062 0x36ec11e87c91155)) (q (w 0xf94294831f016a 0x27344758b850c4e 0x15446d816911a2 0x30c469803111ba) (w 0x23742ad8b84816b 0x2b0c46e41698062 0x15433a81350062 0x2774648836082eb)))) (q (q (q (w 0x1f243b7878f0ce2 0x235447187d50f96 0x19d409a80c311a6 0x2cc56c41bd80aa) (w 0x21f458486491d66 0x2ce18f81350186 0x186c2e682c307b1 0x31fc23480b30473)) (q (w 0x14a4299852d037a 0xc446e831f02ea 0x237c0b488eb0cc2 0x1922059c0550b16) (w 0x11dc41d81e50472 0x6f45ed8c7f08d2 0x216c29485330a5a 0x21f40ff817505e6))) (q (q (w 0x30c469803111ba 0x23ac09a86610cc6 0x1542c588df02d2 0x2b944e341758cb6) (w 0x135c492852908d2 0xafc05385cf00b2 0x21ec06f8cd71166 0x2cc0ba832711a2)) (q (w 0x30c469803111ba 0x23ac09a86610cc6 0x29e02a858b02d2 0x86c380876d157d) (w 0x235446883d91546 0x29a059c0c311a6 0x2c42c580b515f2 0x10642fc40a791b2)))))) (q (q (q (w 0x2c632e868b0586 0xb945918bb90ef9 0x199a05ac50f0cea 0xbd405880b5093e) (w 0x3acc1a281ff03de 0x37c15a82b7063e 0x2c628786ab0d1a 0x2a8a05ac78f05a9)) (q (w 0x2cc46886710df6 0x14b420680b10167 0x2d407485290a66 0x21f42878af909c2) (w 0x236433488d511c6 0x30c469803111ba 0x238402a858d11be 0xecc47440b1814e))) (q (q (w 0x249423486d503a6 0x14b420685df00b2 0x5a605a80e90a66 0x5a445982c50165) (w 0x3a4299852d081a 0x2c409a8af9016a 0x237402a88d511c6 0x237c06188d30062)) (q (w 0x2c605388e111b2 0xa1463f830d1075 0x264c3c387cb0bf6 0x338c25187a9141e) (w 0x15401888dd0cee 0x167 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(2,127008962437301),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,92915846938711),(11,515044718053547161499015979150),(15,13423386765),(16,8781713155606768435381),(19,14832771252),(20,846781818058660489626998980617),(21,1026920227353051177),(23,963825851366449193),(24,16711950516),(25,1491011),(31,1035941177416278159),(34,8781690634856899723441),(40,99135754523020228232028167),(42,16711581820),(45,215423329935658702303404539920),(52,9408979014205167804578),(63,74961518311344329976971421),(65,1013428127551529120),(66,1013428677374484637),(67,1117016417478754461),(68,1216014784571498502),(73,837764099563708551),(75,8781650092566125265071),(76,113260906021007),(77,480499806122354439257585089273525694726166),(81,8302030241950336262279),(83,136904701444276),(84,8154397742015547228296),(88,9187505479385641009279),(89,5050765700804361928861389479813188),(90,563005485268705353),(94,127008761045158),(96,1139536611954278573),(97,1581236),(98,16912449623),(105,15237582613718174720022),(108,139102583586856),(113,1139536612759576738),(116,21104029996760417688598364715485773889),(121,9224371956933029240979),(122,981889732597473426),(125,547235391754325861582085693575),(128,1013422626637562001),(130,846779545021554828),(133,1139534415481471191),(135,1004423675800428684),(136,193522435891294),(140,1148548762098712766),(152,1842159719226556471),(154,16711581789),(159,1022421581367271574),(160,628940642424331268322118254734),(161,284361360622294463202537927752368376094232449506615340),(162,31435650401716857226207240),(163,9408807865323961450646),(166,2072739),(167,15369609379),(170,160531650773029),(171,160535408902181),(181,1026915284316102788),(182,310372082292195365176314762333488465649732),(184,3456788389986304574258016866180434643982409769),(185,123709756670109),(193,8376892688969767052955846305038345),(194,125907840344228),(195,10847144912193109417990),(204,9335083949869669720237),(205,819750800968704134),(206,1035923583082487942),(207,1035927981128999046),(208,1035927981531652230),(211,7261914757906635710466344683380773),(212,3763523143490421145606),(213,1148536114828992690),(215,257522661627167870578587910151),(216,968389378672681031),(219,1139547607808778304),(220,138555177050236),(224,257517825333530544712203034632),(227,1148554259522642124),(230,37783433323425292242985020),(231,127008962617540),(234,3837138962656239206408),(236,17614096561584327188257083269163991089),(237,1531292599292977220),(238,38085074311363111413989420),(242,102266460979345),(245,208915598770267),(246,102266259734690),(248,89471284018450944886095880),(252,13134550210374361653293),(253,4612235513111626752041),(254,160536013340709),(255,4686035995257544884284),(259,1724948480633724969),(260,15503483006),(267,140204712845519),(268,108210298305266000844955695),(273,15237452002731508555814),(274,1720444885033271343),(275,1927609368179474524),(278,68009752131199995640807559),(283,5172638445672789334601694935515293),(287,1441221704109383721),(288,14610298719827592028177),(291,127007486189734),(292,118209580818486),(295,139103590383803),(299,869296994543485073),(305,4686035998008270356542),(314,4650140956094955876829412828922515855153487911),(318,16980574422),(321,71333560125763489279221905),(323,631418941461512557183219908808),(325,7896017180206601609257),(332,32040113316027771239546886),(333,124826092322162294569361431),(334,3133424859191373303050019250168638054674759746),(339,31434469665955660219686920),(340,9150598491436335333533),(341,127008962273404),(343,16711606453),(344,105014636109975),(353,999917328870719671),(358,218257957601289),(361,4612140932571649646633),(363,1396149423549374486),(364,1040457422635303047),(366,122113314269300151913250860),(367,1711436585126035507),(368,138554371768461),(374,1148524020133961863),(375,124258908332187),(376,1531277205123473481),(380,4648876779338813906950),(382,8301904129064598519968),(383,869298643609600157),(384,9408879935014238273736),(386,9335092958719802507432),(387,31133566426180850846867494),(391,616566079173813657413963399328),(392,1076474122878681250),(397,1585320401457242129),(398,9408974489714014150812),(407,6789212564924643917878),(408,119687567288493311217205314),(409,123708480929864),(411,9408708773487171616928),(412,2535576055185477931870795294326830),(413,869298094457880736),(416,1000352269719158941944201445417),(419,1148522920622260386),(420,140200551743650),(425,9372022455321329352886),(428,176477455179783),(431,136354543165644),(434,9408911453064871403718),(437,4686035998007800348727),(438,4685950410921437749292),(439,139101979713693),(440,139103590482108),(444,631425288321948426100343586976),(446,80273342496835),(449,1540300898059345987),(450,31435465880229075908853768),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(459,292768063391186961),(460,8276168942867201505423600160178242),(462,693278461854797997441634811959),(465,112163609419908),(466,125357748953220),(467,125358017388676),(475,108202698242201285713911815),(477,7261909808262209505806627541467208),(478,262474119257666047147497807878),(479,12027736550504854511622),(484,8302003220902126739618),(487,8191322758109539254407),(489,490927547983831086),(490,963883583378350214),(491,1035941177416278150),(493,1035945575865442438),(497,108210667240147478123126831),(498,1148554809680838753),(499,886464203882927368394676707396),(504,499955638563561478),(509,387345855461777431),(511,8117414157133615865989),(514,1837537923642941517),(516,262472608284899503094551298054),(517,1585335794821341201),(518,15053020595190753755202),(520,923326993851793540),(522,1148544912331382946),(523,932334193106534532),(525,11437445242095434915881),(526,986377388634980484),(527,119860593524899),(530,17114554558),(535,15053034108739421585474),(536,126034501605920164077404172),(539,17114833071),(542,105016045478050),(546,193520556679185),(556,4239536171769933726358021562695837),(557,119697677108564913964982318),(558,67133782264491002992924332249137643585),(559,9335065917328413073570),(561,1062972121566273712),(562,67103315912816914985099409),(574,1139530566855147724),(580,621515421257923492424256774349),(590,12987079838376689000521),(598,1139537714687484104),(599,66796988911386989978787848),(602,21103725755664602682581972468791435286),(603,886396504000112941366606348311),(605,1540300897656692758),(607,12618144956902162350135),(611,338956964167768095885574215558185374810185),(613,222656943636503),(614,1878069771070382157),(629,1711436584253612092),(630,2555893126203498307718973206216712),(632,767611684168060962188527058950),(634,114859759342613973703311405),(635,102762605791361158047367174),(636,75262347696571255700054089),(637,391851654649405478),(638,103373488213152565930942505),(639,16980418723),(640,9408978983966718836893),(641,9224385468831423414429),(643,8302034753247350751377),(650,7261726628803544325791146861584425),(653,1148522920420237335),(659,3837138962656239206417),(669,1724912745834659862),(690,106115355779234),(692,7674638256168252833927),(702,68010268698602297355378833),(708,1121500773102297223),(712,140202632118434),(713,136902151184438),(715,484582861833043451931174489750185362120770),(716,435582533303409925842092692381444505698345),(717,112713432170669),(718,314473646274736963220564008998),(722,1013423728363749521),(736,1148536114761842854),(738,9408978994413287415970),(739,860284847150874779),(740,140204377366732),(744,7416370328338242347144),(745,1121527164602982526),(750,1130534363857469606),(761,4685968444013389815863),(763,10920940906132697063460),(768,1639370194458083372),(769,1639378441399271473),(774,59485508650031222213458178638443257922),(778,3481897),(779,138001058799780),(780,1135037413527748780),(784,1117023562760503398),(785,1648378493358686254),(786,1648386740299874350),(794,16912449632),(795,8191210155471317213326),(797,1144045712428351662),(803,1062963875161890992),(812,1927607717301207090),(828,6896328782291650120639407974793222),(835,1148536115432800413),(843,8523368657784785150088),(845,139104865788129),(846,1441187619047596049),(850,140202699489376),(854,1148548762367148230),(858,1139537714687090857),(861,1139537714083315900),(867,26105888774),(869,9408956494009283035293),(870,136354073288905),(871,3449113),(872,1751958533056086060),(873,27179630598),(874,27448066054),(875,1013430327178879111),(876,999917878962077875),(877,2924873),(878,106115221438621),(879,468430991934283783),(880,279253416017051656),(881,828762948898177174),(882,1008926177124515936),(886,3318031),(887,1139547059999326365),(888,13245230645675735433224),(889,3547409),(890,1603340298196131913),(891,387345855461646342),(894,2629913),(896,3514649),(897,3547417),(898,3186971),(900,16711688373),(902,3350811),(904,3252517),(906,3350821),(910,13023869716791220813832),(911,140203706245310),(913,3547433),(914,1769972931565568044),(915,3910993500093186162732),(916,1783483730447679532),(917,15238051006223510855735),(918,1819512527466643500),(919,1842030525603495980),(920,12101528030948740333609),(921,32038674262801896899411984),(923,1017933924859789459),(925,1589840494832894014),(926,126035017979635242799349786),(927,126941712344346214680379418),(928,14352044320389790793794),(929,153935319212039),(931,8539156908491013206538200059052054),(934,129756332417199),(935,14499618272979467206722),(936,14794766178158820032578),(937,14942340130748496445506),(938,8523395679381877997718),(939,1135007168165814326),(940,114362028630178),(941,4575269945379467411500),(943,67102135271651103980306574),(945,80273342496875),(951,3547457),(952,1040453574143393927),(953,4612172460519632535612),(954,487338849928804001879045708723054961000514),(955,4021840609817693560876),(957,3252585),(962,108211847831768195333365839),(963,3481929),(964,31133566403654604560826376),(966,1878068121400131634),(967,229256563826765),(968,14610298737421724516418),(969,756685010740740136),(970,1026900988382969956),(971,900800198816596040),(972,864771401797632064),(973,262472305868950137102397882384),(975,8043748802220925706402),(978,2941269),(979,69823915673428575969886334),(981,1396149423549374502),(983,136903694672053),(985,3449175),(987,869295894897680544),(989,1134987379439861884),(990,1143994578694602878),(991,3579091739247999860791),(992,76771438557433324471173196),(994,963850593599782998),(1001,819735405523927094),(1003,1035908187637710950),(1005,549945488530273530424690701457132863455273),(1006,11437445232199360462895),(1007,3481957),(1010,3837283095438514372616),(1012,3449191),(1013,3481959),(1017,1008886589873487968),(1020,564557484106178380711456907418),(1026,224854557515799),(1027,7342659925882862485639),(1028,15237573608719084118071),(1029,6287809451552621418575375735570476),(1030,136354073264332),(1031,8449622214435878797445),(1032,1950113068638199830),(1033,38388006882169101574660118),(1034,130857253478605),(1035,51682885574663),(1037,31435650392705809278091332),(1038,1720444883154198590),(1040,2398355985748178911254),(1043,209461327659056),(1044,1035937877538299975),(1049,153937466695687),(1051,106115624304785),(1062,127008023109777),(1066,1067479019191574660),(1067,4095636594410358423596),(1072,140201625723056),(1073,67102135271651103778979985),(1083,1585320401322975249),(1085,16711606441),(1087,75566055071188231870718099),(1089,999917328870719511),(1091,45633423876103),(1092,1144039663100477509),(1093,9371981930071911170222),(1094,9408974511706863960236),(1095,139103657705574),(1096,591805162583386717836973244550),(1098,127007955943587),(1102,1117016417411727520),(1103,127008023109798),(1104,436896997912944662),(1105,7181353014),(1106,6936754982421794078865),(1107,1139540462795194525),(1111,1144044063160664238),(1117,9335079445719279796381),(1124,2535563670948496279326200072478766),(1131,1148544911525945506),(1138,31434764827383183998001190),(1143,1072180899375587216559792783382),(1144,76473265944715673285705885),(1151,127001042673703),(1155,140201692881072),(1163,3800484193329905999913),(1167,120411020517526),(1168,477427195468939270),(1170,31435650392705809278074888),(1172,7221379674953011468427563125932100),(1174,1032498819066746064676133240900),(1175,999919528296767638),(1176,9408843893572164190248),(1177,10920936402533539455012),(1178,1148557007630278818),(1180,136349240836228),(1181,1121520016703504582),(1184,63473212966837899587181743815665393708),(1190,267426484283635819374929559620),(1198,68010268680581851062206621),(1205,4686035996358532931639),(1211,1026940575633997924),(1221,1148557008100360354),(1223,15237433991081509568534),(1225,37783433354955438108065865),(1229,12618036868861838114889),(1230,1013431976714281105),(1231,3547447),(1232,2892057),(1233,828761848849604741),(1234,855785096552554646),(1235,9408695258289840373905),(1236,1720444885033271358),(1237,188022797295638),(1238,15385052987366524395556),(1239,14021056788619290443844),(1240,125907236135081),(1241,968378385838825653),(1242,3416421),(1243,423386198426435592),(1244,127008962617545),(1245,3383639),(1246,2810185),(1247,3383607),(1248,2547993),(1249,3416445),(1250,62870636653085369849487496),(1253,923346238124040346),(1254,4686035998007800373303),(1255,140203236532443),(1256,154487692648470),(1257,13023973324872827199510),(1258,12655038443398636167190),(1260,1540282755446104086),(1261,140204713017564),(1262,3383679),(1263,3137917),(1264,846764701413171340),(1265,1013428127551529110),(1266,4612235513112767864905),(1267,8523395679932774629508),(1268,106115691282594),(1269,13208364209916567396422),(1270,869299194305093801),(1271,9335183031808640229538),(1272,136350247157824),(1273,7969961828125110313095),(1274,1261055728110870545),(1275,262472306053458114634320543810),(1276,6652892824721468474907511104798726),(1277,3579091739247999860758),(1278,4686022494356415168604),(1279,210562987049040),(1280,1148544913472061602),(1281,64987179143083960426365063),(1282,1148539963052490914),(1283,1441220604597739537),(1284,1148519072331514006),(1285,1135037963283595461),(1286,1148519072331612310),(1287,3416405),(1288,115154243070420634778779670),(1289,139103590695108),(1290,3514721),(1292,77075810226509978452623383),(1293,31434469665959508711882760),(1294,115465033918161135642271766),(1295,136352864796681),(1296,999917878962102407),(1297,124259176767643),(1299,2398355982998929981462),(1300,38388006850639506874834999),(1301,8523413684433464918150),(1302,1013430876934578336),(1303,139103590645948),(1304,3837283095438648590344),(1305,4685765758937930792998),(1306,262470492037476332793191841836),(1307,9408839381174900383916),(1308,103366442524819),(1309,981897982156013608),(1310,7933005284632488460420),(1311,9150598490336890831049),(1312,1139548159443738805),(1313,9371765736939972976680),(1314,77078282337941328869294242),(1315,9187302802008508219542),(1316,37782769078483210838769672),(1317,972891882211819653),(1318,9408839387222818324649),(1319,140201625485474),(1320,309517049787051107412408287238),(1321,1139511873076895901),(1322,210560839303216),(1323,4686035998008136097852),(1324,3514709),(1325,16711590057),(1326,136902151045160),(1327,1121520016703365301),(1328,3383655),(1329,13208364209366676987945),(1330,139104194699472),(1331,4611978786491987320854),(1332,9335083936125573103778),(1333,8781663611061588770958),(1334,1139548159779184797),(1336,1144045712428294318),(1337,1842126183652057096),(1338,38388006895682650913603606),(1339,8412688189493968707782),(1340,4685909891719199383600),(1341,314473646274736963223181254703),(1342,15237402456538739040278),(1343,38387896251253052989251639),(1344,3121509),(1345,314474552304843223513463930918),(1346,11437553318590417354790),(1347,32038969437731422795538471),(1348,107605171312670936087953448),(1349,46525555980964327598690101204445839415),(1350,1445724208050700348),(1351,274854729019115366590001463342),(1352,309517049787010571166598676524),(1353,1724930340168548422),(1354,3449161),(1355,31435650401713008532815880),(1356,31435650392705809278091272),(1359,193520556679241),(1360,3137847),(1361,1842126184121909303),(1362,1017933926738911410),(1363,3911115110478942584838),(1364,186923487027268),(1365,1139514621721690274),(1366,3449129),(1367,846777897297813668),(1368,9335065910729732497548),(1369,4612235510914415722556),(1370,58337423119986236008480930),(1371,101167352160420),(1373,31435797966662247714988040),(1374,139102919516317),(1375,1441221704109449264),(1376,1031448572972007557),(1377,4686022487209388245054),(1378,628940642424331266672850813070),(1379,7674638256168252850309),(1380,15385071003414905454660),(1381,16711868617),(1383,459410047777693702),(1384,32947139744644019507281964),(1385,3514711),(1387,436900847076171798),(1388,1121501872546807976),(1389,3837386685926659776553),(1390,3579091739247999860806),(1391,1639370194458083389),(1392,572025878663061574),(1393,6287799536849558841160718939914263),(1395,824256600089084054),(1396,8191210155471317213334),(1397,1711437685778513980),(1398,8782592875430738889167696606715945),(1399,4686022485558174400572),(1400,63144820938417884861338469123190235158),(1401,12101519016052702871593),(1402,8302025743298780012704),(1403,3579091739246523301948),(1404,125357748813893),(1405,1026930679088717888),(1406,125909249663172),(1407,1117016417142833309),(1408,4686035995257544867895),(1409,1071976571437711533),(1411,4612235510914550038588),(1412,15973613741),(1413,16711950537),(1414,1135037963283595468),(1415,1720444884026351671),(1416,153936527171606),(1417,463918595274367017),(1418,1445724208050831420),(1419,28412966863738020437475350),(1422,127008760733831),(1423,1139547610292125864),(1424,869295894964748445),(1425,1531279404817858633),(1426,990895282853224595),(1427,1396149973305188390),(1428,26642759686),(1429,869298093920936096),(1430,1117010918041362486),(1431,1010197459362780702218998349890),(1432,1135037963283333292),(1433,1026930678417629238),(1434,153934379532305),(1435,14020088513049064480837),(1437,14021056828202850025564),(1438,1148536114828992693),(1439,1711498158918287452),(1440,8449437548707872874653),(1441,136901480063140),(1444,114861087508177387602452557),(1446,869298644079460514),(1447,851279847053607069),(1448,139103590695076),(1450,139103590383780),(1451,1148538865957093533),(1452,101167217918125),(1454,16711688361),(1455,65894242622850078675615876),(1457,15237582613718174720038),(1458,1148548760823152785),(1459,1121499673590669476),(1460,1148556458747240655),(1461,92368641007625),(1462,1121500773102297238),(1464,7674624745369370738828),(1465,9371909852130196578344),(1466,140203706269883),(1468,3579082725450198794288),(1470,828762948695810071),(1472,311992929939422362203222278210),(1473,1441187618913329169),(1474,1148554809681100897),(1475,15973589168),(1476,140204511707361),(1477,1040454673789214919),(1478,10920940906132697063462),(1479,936844940499099788),(1480,8302007728900404797575),(1482,936844940499099784),(1483,115758705980227952252215369),(1485,8523409190731657134287),(1486,1040432131183337622),(1487,1013430327178879174),(1488,4685909891719199383574),(1489,2810153),(1490,17114808495),(1491,9408654724793481052317),(1492,1130533264211607716),(1493,1711471770773463132),(1494,136904298799288),(1495,8301940153461960220805),(1496,68009198625294443101831325),(1497,1013428677844263072),(1499,267426484283635815526437519368),(1500,314470321470415540720478142508),(1501,14093884496543895789647),(1502,1121520017173192864),(1504,1148539962448511138),(1506,4685968444562810036279),(1509,8302021240249377882269),(1514,3911173663871906447431),(1515,6789217068525882196125),(1516,13208765030283403345958),(1517,9224227824150620029085),(1518,7969930299079226622021),(1519,9408708773487305965734),(1520,990895284665188509),(1521,139105000005820),(1522,126458199326803),(1525,1022420481855627428),(1526,140204511650014),(1528,123709488177287),(1529,136904231682135),(1535,7674750854956036792455),(1537,1031425481885761669),(1538,1076461478293684399),(1540,136901815623861),(1541,101167352160406),(1545,8301827554674377588872),(1546,8117414159882596360325),(1547,1148548760353390737),(1548,8781650092566125265041),(1549,1720444882952609847),(1550,2535563673064448460008581669249041),(1551,13134568226422474448969),(1552,140200686092433),(1553,125909249663177),(1554,3911115115426543624261),(1555,130857387729094),(1556,1139547060267884750),(1557,1720444885033402430),(1559,129756332138641),(1560,11438129865658947002390),(1561,14093884496543895502895),(1562,1585320401457192977),(1563,1076487319165960318),(1564,1013428677307343008),(1566,972891882211803271),(1568,1616826354777866278),(1569,118209647976595),(1570,1035950524204638342),(1571,139105000005852),(1572,855784546461073543),(1574,9408839380625144430749),(1576,4612235516959917588540),(1577,69825498669118),(1579,193522570109019),(1581,122408425186410819356295234),(1582,1396161518378606614),(1583,125909249466541),(1584,119688342092277903713206338),(1585,10805051408),(1586,7563957791726800871560),(1587,1121527164602957921),(1588,129757876101284),(1590,136354408882380),(1591,981897982156210240),(1592,14094708658021262041135),(1593,1477236208484032553),(1594,824251100920053800),(1595,62871559003799854209179781),(1597,218257487749143),(1598,3137817),(1599,193522435891280),(1600,208924121587772),(1602,9187455948035270967336),(1603,208915598762076),(1604,1121527164602982497),(1605,1711436584052072507),(1606,1148539963723497629),(1607,136353871487108),(1608,1720444884831576111),(1609,1711554783766782029),(1610,10810269458237556883522),(1611,1040435979809603719),(1612,186925366075460),(1616,14905446628856175190060),(1617,136903627710648),(1618,77077212183564285625335970),(1621,141574580437472461531079393268395602788392),(1623,1035925232349929606),(1624,139103590645924),(1625,129757473218736),(1626,11252991316006586122306),(1627,1396146124343336982),(1629,1117003217700716560),(1630,114859759342597481028878381),(1633,14130674378808127684616),(1634,136901480063126),(1637,563003285842878486),(1638,1135029716073300092),(1639,140203236393136),(1640,13134568226422474448964),(1641,6896328782291613209135762467471366),(1642,14020966716625669070893),(1643,968378385771675814),(1644,107606942200102012205023309),(1646,1139531664621740196),(1647,1139531664957284516),(1648,210015244607582),(1649,1531292599561445449),(1650,572010484829003831),(1651,140203236507838),(1652,1148544913740849353),(1653,175934544551998),(1654,140204712927439),(1656,14094897809210108289103),(1657,1441221708136063035),(1658,1013431976379097248),(1659,108312969494662),(1660,881451090740431394915691765796),(1661,7564052382712339865754),(1662,12618036865013211799574),(1664,1148555359436914878),(1665,1040455773166575782),(1666,1540278906820018231),(1667,140203236311206),(1668,68916446468900912347807876),(1670,15053020599040051101762),(1671,846818997065841479015092338758),(1673,14093884496543492988990),(1675,136904231796936),(1676,8781690634856698331304),(1677,1126026915805282482),(1678,932341890627543180),(1679,125909249401001),(1680,49183586036982534820951426418556084232),(1681,1139511872942481555),(1682,269902968788186869195566759980),(1684,8486484173537817460935),(1685,13960085613),(1686,103670074941846170930438166),(1688,9334908288592877338781),(1690,140202632265903),(1691,14905446628855839596585),(1692,1013431976714756297),(1694,1013431976714305681),(1696,981902380337037398),(1697,123709488177345),(1699,1148544913740783817),(1700,74961075566961964667256977),(1701,1148548761964372158),(1702,140202833731774),(1703,31435650392701960651415560),(1704,1148518522240155798),(1705,1139540463197888669),(1706,1148544913740849359),(1708,17114456254),(1709,112163609419911),(1710,6936718953624775114885),(1712,16980123837),(1713,1400686560898859058),(1714,21104029996757999467943174895263260718),(1715,8744783630414584029382),(1716,1441187619047546897),(1717,9150598492536652349600),(1718,14093884498192558989367),(1720,8302034753246813757597),(1721,4685968444013859700798),(1722,16711950551),(1723,1148541614534819985),(1725,999917878962151559),(1726,9408654726442077364369),(1727,72241804197143180798927044),(1731,139104932593728),(1732,9335178527113125241013),(1734,140204444541154),(1736,140204444541118),(1738,140203236565127),(1739,153936527015953),(1741,67103352950414751847989380),(1742,1035942826683719814),(1743,1139516820744904864),(1744,1071986467646464175),(1745,127008962543780),(1746,1071983719337238694),(1747,66498484090639526938230929),(1748,8302034751047790600349),(1749,11437553318590417354774),(1751,140204712960188),(1753,8781650092015966797969),(1754,572025879535558750),(1755,1878069770600349756),(1756,139102583701558),(1757,1860038328989499447),(1761,13134550210374361751588),(1762,828762948495523990),(1763,828762948495548566),(1764,140204712763580),(1766,139102919237789),(1767,8449527630047342928037),(1769,1121495824292298792),(1771,999919528229519510),(1772,136901278638134),(1773,1878069772278186061),(1774,1148555359436914863),(1775,1013431975707672733),(1776,9187455929888497270838),(1777,14020088513049064382509),(1778,8302034716959037333646),(1779,8707894639269185355908),(1780,2576128491667288936085707345477676),(1781,193520556818509),(1782,3763433053903607095302),(1783,33551565607824305462501382),(1784,3911007013090755969030),(1788,130855843766437),(1789,1139540463332327612),(1791,99135754568063921825587268),(1793,999917878961954963),(1795,1261109063015899144),(1796,1648378493358686257),(1797,3911115110478741282822),(1798,8412679167448890220630),(1799,130857387704455),(1800,12618144960200965808201),(1802,127008961519655),(1803,99517749035069),(1804,89464348029149190027550728),(1806,628940642682630724100044357767),(1810,1711436586065690701),(1811,12101532530700077006889),(1812,1026938374059728982),(1813,1711436585126060123),(1814,224855966892055),(1816,14905541226988472623148),(1817,67102983902946036691419280),(1818,1878069772278227021),(1819,13208422760010325221414),(1820,1441187618577842223),(1822,112163609419913),(1824,15090976939997661904962),(1825,115465033918169381509677135),(1826,14020088513049668362285),(1827,1531279404817858637),(1831,14093884496544365289527),(1832,7708216907519667877398570030694465),(1833,1148540514956050612),(1834,1711436585125814331),(1835,262470492369517729969127047174),(1842,14610384314611744227394),(1843,1031448572972146821),(1845,8523413684433464918167),(1846,1143983581094977623),(1847,1639370194458026028),(1848,940944446718610369150523506732),(1849,1585335794821341257),(1850,140203236565158),(1851,139105067114692),(1853,77078319190838247581622311),(1854,119860593524916),(1855,15827878430676097941591),(1856,127008962699471),(1857,981897982156128310),(1859,1035947774888738918),(1860,140203706310878),(1861,1148519072331612326),(1862,139653413183653),(1863,1878056576125386825),(1864,12101532538946816909380),(1865,136352395419820),(1867,1148555358832525474),(1868,17114579119),(1869,76774168810668620150923305),(1871,7231862353554427674757),(1872,1013430327178879126),(1873,12617964804669790674951),(1874,31435650401713008532832297),(1875,13134550211474074664996),(1878,153933104422919),(1881,105015642783906),(1884,1148540514217754688),(1886,1148554257374871568),(1890,1139548706112372898),(1891,1008906931979452512),(1893,32039855025576994484535319),(1894,309517049787051110161522901015),(1895,15385052988466640076877),(1897,1013431976714690720),(1898,549700692219197857197966205078),(1905,136351724003460),(1908,6936754982421794078853),(1910,12416639145),(1913,77078171598921847199236253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a623583ad1035 0x2c4457983b30ded 0xb3c3818787052a 0x2cc3d687a91166) (w 0x30c02a88d519c6 0xecc36a40b38bbe 0x1e1c3e7811082eb 0xb144598af30a7a)) (q (w 0x5d414e8aa311a2 0x2cc20687510f86 0x4d457c80b502d2 0x237446a88e30966) (w 0x237c2ef80550062 0x2ce05388e111b2 0x6f63c08a610c19 0x1e440de82cd07d5))) (q (q (w 0x177c0b488d511c6 0x25320dec03111ba 0x2b720e9c4710bfa 0x6f211cc52b094a) (w 0x8e42ef858703a6 0x6f601888dd00aa 0x33c54c81830f91 0x14bc450846b0ace)) (q (w 0x13b20c1c5df0b0e 0x10343c88e2d059a 0x8e40de83930306 0x237402a88d511c6) (w 0x158451841838062 0x38b436a82cd102e 0x144420687910bbe 0x60c28488d511c6)))) (q (q (q (w 0x60e02a803111ba 0x11ac0678ea51955 0x20a40c1852f1142 0x237446a80b311b6) (w 0x237c2ef85870062 0x2ce05388e111b2 0x6f606480cf065d 0x20a40de88a10305)) (q (w 0x238446c803111ba 0x283c27b4183814e 0x31fc49287cb009e 0x5b6135816c837b) (w 0x29843c387751645 0x1bec37c86ff141e 0x74e2ef85871622 0x1e8c11187230fb5))) (q (q (w 0x13dc49086d30f5a 0x23440e981790196 0x5b445982d30356 0x6f423484771076) (w 0x4d457c80b502d2 0x23ac059818311b6 0x237446a88e30162 0x15406188d30062)) (q (w 0x236446f85df0b0e 0x159a058c0a711c2 0x1e1c3e58af30362 0xc1a059c7a9141e) (w 0x2cc27b83b3005a 0x177c0b481d30192 0xfac36d8a88805b 0x103402783b30e2a))))) (q (q (q (q (w 0x23544718ce309ee 0x177c0b480b50b0e 0x13e01888dd00aa 0x1ea43ef8d2b19a1) (w 0xb4459826b009e 0x6f423484771076 0x4d457c80b502d2 0xc446e88d511c6)) (q (w 0x236446f85df00aa 0x2c433280a711c2 0xb6334803109c2 0x2fca027c4b309c1) (w 0x38f40e840b18062 0x56c4d882611116 0xb1406f8dc7148e 0x26c54f8bb88167))) (q (q (w 0x26e1938c5314ce 0x1cb40b6c0cb0da5 0x13e430f809b05ea 0xc9c5808ac305ee) (w 0x23ac33a80b311a2 0x236446a88e310fa 0x30c469803111ba 0x4d401680a711c2)) (q (w 0x26e02a80b111b6 0x10cc42d8b571cf9 0x190c325862d004e 0x347c4d882610cc2) (w 0x156c74c8bc10c12 0x378c3a3402790fa 0x270c1b08cb71862 0x1f2c3e6876f133e)))) (q (q (q (w 0x9c46d40b38faa 0x9e04d802d0162 0x2f0404dc609185d 0x60e43e855b1d32) (w 0x2ee20d8c4c709f1 0x1abc0ff82f505ee 0x23ac074852d0362 0x11c423b883b0306)) (q (w 0x1642f18a9908d2 0x235447180271166 0x234c01888dd11b2 0x163c05388e10186) (w 0x2c446d8135005a 0x378c692402780aa 0x14b452c88230d22 0x11c41ef80e909ee))) (q (q (w 0x60e33a83ad0766 0x1b4c7188c330e59 0x1f2417a82f713ba 0x60c33a8c7f1566) (w 0x335430041838766 0x10343b7882303d6 0x5d43d68a590ffa 0xecc23883df09ee)) (q (w 0x18040f54175875a 0x135a0d8c7fd081a 0x195c24f87dd0492 0x6c421082f11ca6) (w 0x335436a86d30e5a 0x267c50789c31916 0x31fc3ea87cb0ede 0xeb41d983a902ea)))))) (q (q (q (q (q (w 0x163c09a818311d6 0x30c469803111ba 0x9c47188d500aa 0x238401680b111b6) (w 0x36d2013c8d9014e 0xb62988ae10b6a 0x128428787bf1bb1 0x30c469828b1166)) (q (w 0x236c01888dd00aa 0x29e334802709ba 0xd3c4688c1d00b5 0x29c2948a4d063e) (w 0xb447588d50b72 0x238c14588b3002a 0x9c1ee84dd11b6 0x234c01888dd0cd2))) (q (q (w 0x9d2053c0550186 0x13ec3b7899f1862 0x12f446887b90f62 0x293418f851b069e) (w 0x5401688eb11aa 0x14a4471828b1166 0x234c25080a715ba 0x143c26e88db0186)) (q (w 0x237402a8669004e 0x14a45c2402d8062 0x27343df88eb014f 0x143c06188d311a2) (w 0x128401888dd00aa 0x19a401384dd11b6 0x22cc43d802d11c2 0x19a401384dd0516)))) (q (q (q (w 0x30c469803111ba 0xf4c34a402780aa 0xc603a8b70805b 0xfbc3bf8449077d) (w 0x15607286d507d6 0x50a058c01f0425 0x19d44d484f50a6a 0x12645ff40c38c3a)) (q (w 0xe44713413584da 0x9e01388e68287 0x1b420a1c4710285 0xdc0d04175864a) (w 0x322c289833883a7 0x118401f422383ae 0x9262a58ed2807f 0x350213acb4d004d))) (q (q (w 0x2cda142c5170a3a 0x2e44007428b8852 0x162c62f429d8dae 0x9cc195873c8547) (w 0x3e45c742bf8cfa 0x3e604681290246 0xb162a1854d12ed 0xb562ac855312ed)) (q (w 0x34b429889d91041 0x2ae055846685cb 0x8b6242822d0171 0x18e411d80ad08cd) (w 0xe405540ad92fa 0x10422c80b88073 0x1efa055c795006a 0x44bd850f0942))))) (q (q (q (q (w 0x3245b689788477 0x23e4759802713f6 0x14a403a889b0476 0x44bd850f0942) (w 0xb144b282d512ae 0x2ac4bb423b80ee 0x49407880ed04ae 0x1dc09481230c6e)) (q (w 0x1d44f4823b00e6 0xa045ed40ab9136 0x7b417f87950d12 0x23c046808b12ee) (w 0x1d444d89e90156 0x2f6a055c07300ee 0x1a24079828101fa 0x22c4bb81ed0f2a))) (q (q (w 0x1d444d808f011a 0x3ce11d807300ee 0x8b44b28ba10159 0x10c02088f912ae) (w 0x1e5406d80dd006a 0x3b40f680c912ee 0x48c31b812501e2 0x1d4094889b01e6)) (q (w 0x244411d807300ee 0x33944ab40418156 0x1214023896501ba 0x8ac01c80b908aa) (w 0x24440f683530462 0xd244be8eb311f2 0x376c55340399136 0x119c30d86b31056)))) (q (q (q (w 0x19d44b584850a6a 0x1284672897b12ca 0x2b1406e89570002 0x111c01c81e91c3a) (w 0xc7c488892b12ea 0xd244be8eb311f2 0x259201cc0251136 0x126c4be8ce502e6)) (q (w 0x2ac4888ce512ca 0xd244be8eb311f2 0x25dc44d80750082 0x47c06e895700ee) (w 0x4a401c897701e2 0x104055823b00ee 0x54461403980ea 0x19d44ba8a7f1626))) (q (q (w 0x21fa056c00112f6 0x2e424283d50bba 0x3f4181843d06a6 0x1dc158806f0ff2) (w 0x25cc52d80bf00e6 0x1e5444d83dd015a 0x25944bc88df00e6 0x25f447c891119ca)) (q (w 0xb2c3fc40ad92ae 0x137c2bd80fd051a 0x237c0568947092e 0x25e40398795017e) (w 0x23e44888ce512ca 0x47c06b895712fa 0x4a401c879501da 0x3acc055823b00e6))))))) (q (q (q (q (q (q (w 0x226c03a80410692 0x12ac17380c68073 0x45c4bb81ed0f2a 0x46c047808d0116) (w 0x1dc03980410072 0x84a01cc89b00ea 0x3bc0f2404182a2 0x2dc31b81e48157)) (q (w 0x4b4242889b058a 0x146428f8977011e 0x2ac07f40ad8072 0x121405b80ad087a) (w 0x14644bb808f0072 0xe644d812d0a3e 0x12fa055c0c512c1 0x182445740ad8b7e))) (q (q (w 0x2fe1b489e9067e 0x215a079c6270ba5 0x1c2401340fd9772 0x7a62a185028237) (w 0x24ba116c42b0eed 0x267c62e423b8aa2 0xaf615e80268563 0x292a162c5471409)) (q (w 0x235c65742d5878e 0x135a173c37313da 0x12b4182430d8f3e 0x311a182cb5d0e12) (w 0x2b6435a89ef095a 0x2c7a182c3051102 0xc1452d832b895a 0xc1426e8db8860b)))) (q (q (q (w 0x2d3c5f043058cd2 0x4b4187862b03da 0xb3c62f888110ba 0x23dc26d858b0cd6) (w 0x114324432f8cd2 0x3a0c28c885c808b 0x10e46e74339887e 0x18a419c85a70b52)) (q (w 0xb3c1978573008a 0x23dc335866909be 0x15dc02242cf8b16 0x19ac2c982ce865f) (w 0xce652d8026859f 0x3cc48242cf859e 0xd1607789ca867f 0x3a0c0e7885d0606))) (q (q (w 0x317c0f68279154a 0x319c44086290c56 0xd9e468858b059e 0x3634482853113f9) (w 0x162c1678c670c36 0xcfa1b3c36711ea 0xc1448183670cea 0xb3c18289030a1e)) (q (w 0x254426e80aa859f 0xcfe39b8012860b 0xb3c002c005004d 0xd9e1d08008859f) (w 0x25521c9c1b912dd 0xbdc39743a18002 0xf560008866877f 0x21621ecc02b004d))))) (q (q (q (q (w 0x2b2c4a243df97ae 0xabe157802687df 0x1464004442991ee 0x196c5c4442b8a3e) (w 0x217221ecd8d0c4e 0xb24013443f825a 0x35e06b87d288a3 0x234222ccb0b0851)) (q (w 0x2d2423d4461855e 0x92c23680a4892f 0x38640388d0f107a 0x1e0439186f31376) (w 0x39941d58af30f16 0x23f401985050a26 0x10fc02c84a10bca 0x87c04f443f8dd2))) (q (q (w 0x11cc5c68071030e 0xeac24b80590496 0x1f7c4118e1915e6 0x296439186f30f0e) (w 0x2c8c55d87ad0f52 0x1c5c3d086e9087e 0x20cc36986d51652 0x16425085e50b62)) (q (w 0x2942038c03311f2 0x1e1c5918af300a2 0x1c437d86ff141e 0x36e42f284a10372) (w 0x35d447688b511ea 0x2ccc230870914b6 0x23f4019845911e6 0x10a415782cf11f2)))) (q (q (q (w 0x19a402783d880e3 0xf7416780710abe 0x27c19c88b4813f 0x11fc2458e82813f) (w 0x35e01a80d6830f 0x19842548b1d0fa5 0x1a5c16a80d709a6 0x13741e38553030e)) (q (w 0x35e04f88f311ea 0x340c0c381c50d2d 0x19bc33084a71cd6 0xf1c06b84d5099e) (w 0x27c47988f509ba 0x36d406683f081af 0x143c2508ae113f6 0x2e1448281c58a62))) (q (q (w 0x35c038809f0b62 0x21741158ba6843f 0xf9401386491612 0x61c0e289050c4e) (w 0x27c47988810b62 0x24120c3c0d700e2 0x27c2d881c50aaa 0x61c10f80d700e2)) (q (w 0x27c0008902813f 0x22d416588d0813f 0xb3c335809f07b2 0x2a9a038c2af00e2) (w 0x322c576409f8762 0xa540198e6d01af 0x1ee400080c51322 0x174a0c3c7b11386)))))) (q (q (q (q (q (w 0xe3c44481cf186e 0x1c0c5888952838b 0x33c25084bd0f72 0x1c419c88cf12c6) (w 0x137c0c38970843f 0x19a425084bd043e 0x258c0678339119e 0x324c51a421f80e2)) (q (w 0xc941908cd518fe 0x1b8450789c30faa 0x1bec381817706b2 0x113c27e8acf0052) (w 0x39b43df8ccb030e 0x16c41ee84df12e2 0x12844c882950066 0xce44678001018a))) (q (q (w 0xa60388963019e 0x5de289850b0f81 0x1c4c2fb81fd1c55 0x1b4c1f08d37184a) (w 0x5dc59184b11916 0x1bfc50789c30c2a 0x264414a80330df6 0xeac00080c50942)) (q (w 0x71425841778762 0x39a0c3c9630942 0x16403880cf02ee 0x258c4a98339119e) (w 0x87c01484e10abe 0x13a461241778cd2 0x2ca473284b1030e 0x5dc4d587b1141e)))) (q (q (q (w 0xa44a983ab0762 0xa5401980cf043e 0x406284a11322 0xa6038866912c6) (w 0x9c01487091239 0x5de6ba89708053 0x73a0c3cd750051 0x9e455287a7068a)) (q (w 0x3a043158b4f03da 0x174c2c588b118be 0x9c01484b30056 0x233a014c18712e2) (w 0xa643a80290672 0xa420c3c20f0c31 0x1db465e41c584f6 0xbdc37d87011386))) (q (q (w 0x83e1908a6683fb 0xc3a10fc55b13cd 0x1c414a80450ae6 0x116334866b0b16) (w 0xcc1508a870549 0x18cc6a5422b852a 0xb564948026859f 0xa2053c0a70051)) (q (w 0xe5445e430f87ca 0x143c0168690878f 0x1cac4098819065a 0x33c33a89cd0a62) (w 0x2341a8812287c3 0x2e9c5a788a48247 0x2e9a1a8c0ed0246 0x3fe09180ff00ea))))) (q (q (q (q (w 0x2bc21f8c6d31941 0x1ee43b28819133e 0xc9c0678d0514fa 0x245af44298942) (w 0x113e2ae86bc887f 0x255c42380cf072d 0x1186706895488b3 0x11ce4b2802b1185)) (q (w 0x15f223fc02f12ad 0x1d0c02a44918922 0xcc37d878301ce 0x368a02ac059052a) (w 0x35ca1b3c16706ce 0x2a8c545840d08d6 0x125e62982950066 0x1adc1b082450b31))) (q (q (w 0x1c044ee876d161e 0xc9c14a80330df2 0x27da252c327092e 0x3854682445388a6) (w 0x20b44cf87b3054a 0x33c1938e4f1062 0xac441844a980e2 0xac61938e4f0952)) (q (w 0x4b4081851f0145 0x1c406782b08147 0x28c433885f0207 0x18ac44881ed1446) (w 0x1c414a861b0c52 0x19d416582a3112a 0x13843358d8d0052 0x28e013858b0cd2)))) (q (q (q (w 0x1c414a832f0089 0x21546d140458b16 0x28c00182890b52 0xcac1c980451122) (w 0x1c414a866b0596 0x19a4270858b004e 0x11633a81028007 0x175c1d4816f09f5)) (q (w 0xc9c022861b184e 0xe840628d8d0052 0xc26f890f12aa 0xe2c5866900e2) (w 0x181c37280f110d1 0x8c411981270042 0x34645c584c9098a 0x1c414a8c270bae))) (q (q (w 0x136c0138a5b0b16 0x2d3c1a240458cd2 0x2a9437281cf10d2 0x3a0431581ed04f2) (w 0x225c2c580450546 0xc33484db004e 0x17ec56480548007 0x1754282865b0d46)) (q (w 0x1b945c586290d76 0x21a418c836f1b9a 0x19ac16588c10bca 0xe5425980270b62) (w 0xc4b284dd128a 0x116038866909b6 0x3634313855b1d11 0x198444186e080ab)))))))) (q (q (q (q (q (q (q (w 0x28e2ed85d502de 0x33cc11f87431be1 0xa54019876f0e06 0x14a430d80a28207) (w 0x2bcc6b68e4f0752 0x7ec081878b1062 0x1540148675064e 0xe544b488c100b2)) (q (w 0x136c4b284dd128a 0x296c1c980710cd2 0x136c4878045004e 0x2112022c0030cd2) (w 0x364418f8397182e 0x255406788970c4e 0x267c0b8405580e2 0xcc7278bc51062))) (q (q (w 0x5c633a84a1052a 0x37a401282150335 0x1d9411184f5077a 0x1d144df89c31c6a) (w 0x186c2ed816f054a 0x19d414a80330b62 0xea429a8537064e 0x5c440888308447)) (q (w 0x5c621482231c9e 0xa433a832712d6 0xf744b488c100aa 0x255403880cf018a) (w 0x243c27083a114b6 0x1560228669004e 0x5c2111c96b0665 0x22f41998675064e)))) (q (q (q (w 0x252c111866b0596 0x33c33484df004e 0x83c576417180e2 0x2ca47328b230f5a) (w 0x1640e083ab0762 0xa5401982238bca 0xac61ca84a1019e 0x146458686291475)) (q (w 0x4dc24d857f1bbe 0x1d642e38da6865f 0x36446678b09161a 0x15bc4b580290c4e) (w 0x126c09b832f0a52 0x395a197c68d00e2 0x26ec6718d051d46 0x1bec37c8a0f0f1e))) (q (q (w 0xcce25082950066 0xec41d584a10cf1 0xa940b78d06868b 0x39141cc8ca10052) (w 0xac4278865113ca 0x16c436a86d30e2e 0xeac1d484a1019e 0x27743d6899f0762)) (q (w 0xd1452c88230f46 0xac603882950066 0xcbe42c832f1071 0xcba158c2b102e1) (w 0x2bcc33588950596 0xac425e87b50f0e 0x137c01383331b2e 0xe5425080cf0cd2))))) (q (q (q (q (w 0x385a158c07102e2 0x168c640827102a2 0x12844da89c30f1a 0x17bc2f885eb072a) (w 0x212c294899c865f 0x1bec3d88d971356 0x21bc4c98505065e 0x5c415885eb0be2)) (q (w 0x1c4067868d004e 0x17fc11541718942 0x14d40f584eb05f2 0x33c4d582950066) (w 0xac45a4840c8563 0x1f7c4118c730daa 0xeac1a287a914b2 0x1e0c3d88d051d46))) (q (q (w 0x128414a80330e8a 0x283c1a242b18bca 0x179402c82b10382 0x242c57d8339116e) (w 0xcc2508171122a 0x19a426f8071052a 0xbc52d88be82e3 0x9c0b882b19286)) (q (w 0xac20b8c66909be 0x9c0b883930002 0x34f20b8c66909be 0x4b422c85290072) (w 0x10f4014832712d6 0x4062807110d6 0x24444ab83391186 0x114001805502e2)))) (q (q (q (w 0x2fca001c0270e12 0xe61ee80030abe 0xb645a782ef1395 0x9e45528e81001e) (w 0x18ac01382a303da 0x157c33484e11912 0x1162c583dd0006 0x2d3c022865d17b5)) (q (w 0x9c15181ed04f2 0x1160018c890c56 0x13241c482ef018d 0xd9c0228a2b0986) (w 0xa540f68279154a 0x9c151858b00e2 0x157c33484e11d02 0xc644862b07ba))) (q (q (w 0x53c1d18da2808b 0xf7402280070292 0x1566488abe808b 0x1be438089dd0eda) (w 0x14cc51a840d1546 0x7fc56182f705ea 0x143c33a80b518a6 0x22dc46388cd064e)) (q (w 0xcc022802b1186 0xa5408d8003004e 0x2a12022c03900e2 0x283c4df84b10cae) (w 0x1d6a063c6fb0df2 0xd740fa8c710f56 0x267c21889dd157e 0x1f543e587c90ede)))))) (q (q (q (q (q (w 0x2a8c2068a9f08e2 0x196c35185fb018e 0x1aec2ea816f0a0a 0x111c5c58629113e) (w 0x28ec4638c53078e 0x373401583271186 0x6dc195831906de 0xcc27080450d1a)) (q (w 0xc2af8669004e 0xa5408d803907ba 0xce4001830f00e2 0x1161ee804e8073) (w 0x9c022855b08c1 0x3cc19c855f0cd2 0x1160018b850d56 0x31bc38184211515))) (q (q (w 0x1acc13c8aa51062 0x186c1a98c531b6a 0x3a042c58c890cea 0x6dc486802b1236) (w 0x9c0198915116e 0xa414a831f0006 0xe419c804500e2 0x272c57e41718236)) (q (w 0x7d625384e0836f 0xcfc158c00f087d 0x346c0fa81b705b3 0xc2af86690b16) (w 0xb8c013827907ba 0x6de01c82e905d6 0x11cc46380b5092d 0x20c438181b70056)))) (q (q (q (w 0x186c31483531c9e 0xa5418f855f004e 0x46c01c833900e2 0xa433a800302e2) (w 0x5f427b41b7808a 0x2a8c37d80c7141e 0xbdc2998a35081a 0x2d45808ac305ea)) (q (w 0x231c1e38c530a1e 0x6dc644802b08e6 0x157c01380330cea 0x1c414a831f07ba) (w 0xa40b880390672 0x346a063c003008a 0xbac552842105b2 0x186c1a984a504f2))) (q (q (w 0xac740858b1912 0x9c466898d12c2 0xa5408d83390072 0x114014817100e2) (w 0x28a022c0c70006 0x18a4426855916d6 0x13840158a3b1716 0x1141b7832b1b9a)) (q (w 0xc2af8669004e 0xce4038831f07ba 0x157c334804f0072 0x345a01cc3dd0006) (w 0x1161ee80030abe 0x15b4238886f0949 0x143c727882f142a 0xa2027c8730cea))))) (q (q (q (q (w 0xe4038804f01e6 0xcac0018c890c36 0x114259802b07ba 0xe442f8003004e) (w 0xe442c40458236 0x321201cc339008a 0x19a40138e0d0056 0x3b12015c0390006)) (q (w 0xaac1518d890c56 0xb2c015858b1912 0x9c34680010cd6 0x40c41840458006) (w 0x19d458086b305ee 0x22fc027c029064e 0x322419c8d8d0c36 0xc14038850f0b16))) (q (q (w 0x19a401c8003008a 0x296c70640a392b6 0x137400180270146 0x29c3df40a38cd2) (w 0x1c428784a119ca 0x19a401c8045060a 0x186c02740a78006 0x22f42c58c891b1a)) (q (w 0xc14038850f0056 0x252c3348003008a 0x296c01c80a70146 0x305c41f402b804e) (w 0x14a46dd86f913ea 0x189c1f28b85063e 0xce445b83e10052 0x221448584dd121a)))) (q (q (q (w 0x46c02283050056 0xe4001866900e2 0x256c26e894a8007 0xcc3a186d48053) (w 0x137445f402b852a 0x1cec2b34039917a 0x13e1218728808b 0x1b92038c281067d)) (q (w 0x46c48540a38aa6 0x31e1658026814f 0x8bc0ef86191965 0x125453b8b0d14e2) (w 0x5c6190817481e7 0x9dc5ac854f1949 0x5d643c80270582 0xad415b834b0339))) (q (q (w 0x6de63a879304fe 0x2b1a0efc3a917b9 0x24d401341f583ca 0xaae18580268503) (w 0x28ea164c2c9066d 0xcd45ed42cb9766 0x28ea16cc30b04f2 0x24c2171c5510aae)) (q (w 0xa3401342e98aba 0xbae0bf82a4851b 0xbe60bf81811be1 0x1032182ca5d1195) (w 0xc465430b900a 0x137c465430f918a 0x1d468e8a3a8657 0x2e9c6be81731bbe))))))) (q (q (q (q (q (q (w 0x126c09b854f1d32 0x1c0c6cb883910b2 0x33c68280270f72 0xc46283af10f2) (w 0x1afa197c8bf0942 0x2a22199c62f1b42 0x283c4da8ce3192a 0xbcc0208dc2866b)) (q (w 0x183c3d481cd0fbe 0x19dc251807904ce 0x2e0474c8bc11552 0xcd43e581110a52) (w 0x5a40de84771072 0x22e41e385df0b0e 0xc4628879118e 0x22f428786ab0966))) (q (q (w 0x2f0203cc4211596 0x11a42948e99185e 0x21dc63f81111072 0x5a628788790f96) (w 0x5943008b3b0b5d 0x156c2c841bd83de 0x2a8c3fe81bd066b 0x230c28788791172)) (q (w 0x6f60b489c3141e 0x6c411e8e390e5d 0x444234844b0c96 0x7f43b687d518fe) (w 0x322c0de87010e06 0xb0445a81691386 0x1e4461866b0c0e 0x143c56588bd004e)))) (q (q (q (w 0x297445b88c71172 0x32dc51340798842 0x393c4188c7b133e 0xbd451a8bb902fe) (w 0x314c630853305ee 0x290c28780e903fe 0x231c45c87af116a 0x19d400188c50842)) (q (w 0x22dc0138079119e 0x165c4f5416994ba 0x11744da87e90bbe 0x2ee4359882b105a) (w 0x19d40ff82f705ea 0xb044d941bd8a1e 0x316c0de831f1486 0x143c074852d0a66))) (q (q (w 0x233c01381690072 0x233446388b900f2 0x297445b8003118a 0x22d203cc4b30842) (w 0x5a606480cf198a 0x11e219fc5090471 0x39c63f82cd0096 0x26ec3ce87030f92)) (q (w 0x2ca425e874f0f72 0x27ec5ea852f0662 0x22e445981691996 0xc4628421118e) (w 0x22fc466850f0942 0x2db4013407980f2 0x116c3ee8dd2868b 0xc46288b9059a))))) (q (q (q (q (w 0x297428788b3116e 0x135c17188ce86a7 0xfa406483a90306 0x195c24f835301ce) (w 0x283c4e18a9505e2 0x1f343b7899f0e06 0x2a7c23887d50f96 0x22e401c80b50722)) (q (w 0x22dc00188c5118e 0x19a428784b314ba 0x281201cc8cd00f2 0x60e160827716b2) (w 0x12c2171c0df1989 0x195c16f85df1cde 0x31ec22d87dd0432 0x1dbc28780b306c2))) (q (q (w 0x1f2c4e18a0f133e 0x2a8c3fe87c914c2 0x28ea059c7d50e06 0x28ea10ccd59084a) (w 0x20e45b284e90c5a 0x21dc234846b1702 0xc7c0598c7f0222 0x156c19a81ef0432)) (q (w 0x231443c88b90d56 0x231c28784b30006 0x6f2059ca5d116e 0x314c074853318b6) (w 0x143c45c88cf1486 0x22dc4638003118a 0xb8c45a80b314ba 0xe446688bd1166)))) (q (q (q (w 0xa1a01ccacb00f2 0x9a059c4190aa2 0x142458340e984f6 0x32456b41bd8cee) (w 0x339445a82c11816 0x297445b82e9119e 0x2334013850f0a52 0x86601c88bf00f2)) (q (w 0x1dca13dc50f1199 0x1b12143c5fd08ea 0xd2c6028b730d0a 0x9dc0b483df13f6) (w 0x21e425088b30582 0xbe402d42e3917e 0x3a5c18f81ef183a 0x83c46786850d82))) (q (q (w 0xf740b488b51742 0x19a427088b305c6 0x21e446388b91476 0x23142af8a5d116e) (w 0x347202dc8bf0006 0x20e4101820b0252 0x22d432f8c1d0522 0x1af4626831f0692)) (q (w 0x22e43168d590306 0x297445b8879118e 0x60c5b98ad68307 0x1e402d802702d2) (w 0x233401c88bf0432 0x9a02dc85904f6 0xd3c21240799812 0x80e18a80268307)))))) (q (q (q (q (q (w 0x9a0b1c163004d 0xa3c013415982b2 0x9ee4d180268433 0x9a147c9a5004d) (w 0xc2401342c18582 0xa46148802685c7 0x9a149c293004d 0x57401342c7858e)) (q (w 0x9de13b802682bb 0x9a13cc279004d 0x57c01342e98606 0x5960b2802682bf) (w 0x9a0b3c167004d 0xc6401342898512 0xc0e18b802685e3 0x9a184ca53004d))) (q (q (w 0x2d9c0134315955e 0xc666058026862f 0x9a1a9cb4f004d 0x2d6401343679686) (w 0xe6655580268727 0x9a1d0cc03004d 0x2cb401343df97d6 0xf96621802687c3)) (q (w 0x9a1f4c92d004d 0x3134013436f86de 0x10f666f80268863 0x9a21fccdd004d) (w 0x29b4013445997ae 0x11762c4802688b7 0x9a19bc337004d 0x2cf401344618b8a)))) (q (q (q (w 0x11e65a0802688e7 0x9a24bca41004d 0x35f4013449f956e 0x12966e680268947) (w 0x9a254ca37004d 0x2e9c01344ab9432 0x12fe51c8026895b 0x9a261cd9f004d)) (q (w 0x348c01344c59176 0x13267338026898f 0x9a034c069004d 0xbf401344d39c0e) (w 0x13c652f802685fb 0x9a176c2ed004d 0x317c013445f88be 0x306060802689e7))) (q (q (w 0x9a0ccc199004d 0x8401344f9956a 0x13f655880268043 0x9a281c6e3004d) (w 0x71401345098c2e 0xb9e1738026838b 0x9a151c2a3004d 0x3fc013435186a2)) (q (w 0xb26164802681ff 0x9a16cc2d9004d 0x82c0e2402782d2 0xda44f480f5016e) (w 0x2de2d2808f1bca 0x28d207ac58b1581 0x114c4d441698f1e 0x2f8a0e2c6750d66))))) (q (q (q (q (w 0x10cc2d7420b9cee 0xa42219c6070c96 0x160a174c27905d2 0x13640438bcb147e) (w 0xbd41df40838106 0x3fc0918352877f 0x150428c899c81ff 0x114e6ba89388247)) (q (w 0x640c28ea10011 0x377a00cc4d9101e 0x154435e451b825a 0x4062453d8d0a) (w 0x26d467c89ac818b 0xb5c3ad4543872a 0xc9c3b7899f06ba 0x2564001895e85af))) (q (q (w 0x5e4193859c8ac3 0x243408d895e8ac7 0xbf609982fc8adf 0x15c62c080af0c91) (w 0xff401b80350575 0x10e02188068ae7 0x15f630481650b5d 0x4622aec55d0231)) (q (w 0x15ca08ccc450c5a 0x4641ed40438086 0x5e473a89828233 0x5e4310457382de) (w 0x1d341cc458182de 0x26ec2988a1c8b13 0x16c465458d93ba 0xa422c9c8c10b23)))) (q (q (q (w 0x165e101816382c6 0x23022ccc1650521 0x22f201ccd750072 0x2304250899b1616) (w 0x2c7c01c805b117e 0x290a2cfc7b31196 0x3144d488cb055e 0x232a2d2c6ab117e)) (q (w 0x167c41685a50072 0x167c58f88ca8b3f 0xc1618288b68b3f 0x184451d459f8b3e) (w 0x3644ed85570aa2 0x21e4465805b1316 0x232a2a8c59f119e 0x155e2a888c11aea))) (q (q (w 0x22f40ba832f1169 0x232c2d2cb0b065f 0x233c2a888c10aae 0x10f22a8c30f0b3e) (w 0x1b5c1eb443d82ce 0xe21ebc4db173e 0x12246944039963e 0x122632e84cf0af2)) (q (w 0x230201cc0391195 0xcbe06c805b065e 0x232c02d85a51181 0x30a2abc03901b2) (w 0x1d9440c8ddb105e 0x33f453e87b115a6 0xc9c25083af096a 0x33c062867514fe))))))))) (q (q (q (q (q (q (q (q (w 0x30c5de88bc8187 0xc46285291172 0x163c52e88b7025a 0x364465805b1182) (w 0xe445f8557119e 0xabc45a40398aa2 0xe642c88cb0072 0x30e001841907ad)) (q (w 0x382c33b8e5103d5 0x283c4e184b10722 0x341436987b10ff6 0x3aca1ebc3af0942) (w 0x22d4160845d08f2 0x946ba88bf07ae 0x163c45c8879118e 0x147c28c8a3b088e))) (q (q (w 0xe42828521119a 0x6da22ec003118a 0xc13b82c10742 0x290c15241b788ba) (w 0x22d41eb8181065e 0x33f43dc899f036e 0x231c45f84a1004e 0x28ec223858f1172)) (q (w 0xc462851f0a32 0x216429088cd1196 0x35d445e80390a0a 0x1642013c3051196) (w 0x9e01388c10d1a 0x216201cc095008d 0x9c466837105e2 0x16c56580d8804f)))) (q (q (q (w 0x232a023c8cb004e 0x2304013832b0cd2 0x2b2c4654027808e 0x1ffc31283ba808f) (w 0x18b41b241b78ef2 0x140419a43058f3e 0x232c43c805b086e 0x2a7c1ce88b480b7)) (q (w 0xf9c55482f100f2 0x1c0c5308a59142a 0x16843f187d90fc2 0x16441e388b9118e) (w 0x9c46185df0b0e 0xc4628047117a 0x2a7c20640799196 0x1f843818a151546))) (q (q (w 0x197c148432f8fc6 0xcbc60f85fb0d46 0x111c45a8a4318a6 0xbc42528a3b062e) (w 0x164445c88c706de 0x230c2ef8a5d116e 0x231402388bd004e 0x16c46788cb0006)) (q (w 0x1e603c805b82a2 0x1e0c4da805b1d4d 0xc46285df00f2 0x11c1e388bd1196) (w 0xc3a02dc0271186 0x22f401388c30bbe 0x4b428d82ca80f3 0x136c02380c30a92))))) (q (q (q (q (w 0x11e465805b1182 0x3ca02dc2f10d51 0x30e51d800316d2 0x146407985410af1) (w 0x30a165c4950826 0x12541658085004e 0xc06c80270656 0x3992061c0471196)) (q (w 0x12c41f583e7059a 0x1ed450787870fd6 0x161c25080c50f62 0x390420642cb875e) (w 0x19d429a853713ca 0x12e445a8175119e 0x1e41d782cb1a0a 0x22e446388bd078e))) (q (q (w 0xc46284a1018a 0x230c02388bf1196 0x3642c980c3004e 0x9f2013c859008e) (w 0x3a1a023cd430236 0x25e203cc80d0006 0x14fc40640c39aea 0x252c37a897481b3)) (q (w 0x15145cd848882eb 0x15246cd42cb8cba 0xa740048013083e 0x1aa432e82cb0c16) (w 0x42c6b08047092e 0x4cc5d98c288217 0x130a085c10b09e2 0x1314438429d8266)))) (q (q (q (w 0x202187c4f10597 0x354c2218211087a 0xc3c43884fd0a42 0x28ba108c29d09e2) (w 0x358418782110aea 0x7b2085c29d0216 0x5e20780170122 0x5c0b280b10331)) (q (w 0x1a8c32d868304ae 0x323c05b40179ac2 0x95c13c829102ce 0x184c749837706ea) (w 0x12142bf8521002e 0x22a46b084190a8a 0x11c278810b0276 0x5c6148a2e802f))) (q (q (w 0x13c416584f11ac2 0x114422f4017853a 0x400b889304fa 0x11e19c827c802f) (w 0x33b42a782851315 0x223a048c89312c6 0x9f423f80031626 0x24e2023c047004e)) (q (w 0x2de013806300ba 0x42e070819515cd 0xa9a09dc45708c5 0x177c60f419980ae) (w 0x95e06a82ba8423 0x26ba14ec0cb0d8d 0xf52165ca0f1386 0x18c404b430f85e2)))))) (q (q (q (q (q (w 0x11f41f983f70a52 0x7b41cd86691586 0x82c28286730d02 0xdc458f8be3049e) (w 0x68c193889302ca 0x38a41878b54812f 0xa1424185888417 0x224c3028b55163e)) (q (w 0x11c5858942862f 0xc5e0d183170657 0x3a34532824f0621 0xa1418b84830b12) (w 0x1aac1958605163e 0x24400181a31126 0xa1619c80268123 0xabc47a40918122))) (q (q (w 0x82c4aa40918122 0x25a105c1a30122 0x224c0348963061e 0x23d4048895507b2) (w 0x19aa034c20b055e 0x1a404bc3710512 0x2444aa83d90416 0x46c4864069850a)) (q (w 0x2464af806980d2 0xa4a0e8c1d1004d 0x9a4013420b8556 0x57e0af802684d3) (w 0x31212cc25906f5 0x271425641db83b6 0x1b02187cb950946 0x18ac6d2431186f2)))) (q (q (q (w 0x28e2ac80a2862f 0x250a195c2650425 0x101c29c402f805e 0xd963c18730865f) (w 0x22a40a78b0b0745 0x2bc2004379870e 0x192c1ed858304de 0x10e421d811b0672)) (q (w 0xe9c24a84df081e 0x22a40018379074a 0xe1c0f381e108a6 0x298c3d281da815f) (w 0x2b2c01387d30f8a 0x190430d8339055e 0x1f5c05787f3071e 0xe9424587950006))) (q (q (w 0x78649c83a70876 0x2bb20dec4eb0379 0x208c3e980271caa 0x1eb452c82c1018e) (w 0x46c3e2888503b6 0xdf43b183a31596 0x1eec05787f3071e 0x17ec335814f16a2)) (q (w 0x7841c388a90b52 0xa42057ccf7071a 0x1eea0a7cdb705e6 0x24ec3f9414d829a) (w 0xe2419c802707b2 0x1eec20e847d0716 0x3140a684170822 0x78600982b0829b))))) (q (q (q (q (w 0x28a0f3c5591af5 0x2b8406240a38a92 0xac627f8a6884df 0x124209ac12f0269) (w 0x44406243398a3e 0xdee71a80c486f3 0x7d21c3c27709f1 0x17ac56841f5800e)) (q (w 0xe9630f8a7a8717 0x6ba0d4c3810351 0x17b454741af8302 0xeee2f58d248703) (w 0x512172c32705c9 0x28a406241458a5e 0xd460088350878f 0x3fa1eac5311cfd))) (q (q (w 0x126c2b840ff8252 0x100634f858887af 0x9a0a5c14b05cd 0x1fac3c381a7002a) (w 0xf742c781750f6a 0x33f43d889b51d4e 0x561ca85df0942 0x9a0bac25d004d)) (q (w 0x98401341a784be 0x5660ac802684bb 0x9a128c251004d 0x9ac013425f858e) (w 0x95612a802684c3 0x9a129c253004d 0x18c01341c38386 0x17602e802680c7)))) (q (q (q (w 0x9a030c061004d 0x3bb4013415d82ba 0x6260c4802684d7 0x9a0c5c18b004d) (w 0x64c013418d831a 0x6460c880268327 0x9a0adc15b004d 0x19c013416182c2)) (q (w 0x6fe0df802680cf 0x9a0c7c18f004d 0x72401340c7818e 0x9e0e580268393) (w 0x66a0cfc1a3033d 0x68c0ce419b8346 0x5ae0d1816a833b 0x1aa0e5c1a305a1))) (q (q (w 0x68c037406b8346 0x5360a6893880df 0x1eec1c680af1425 0x57c2d5414d829a) (w 0xb1e057838d0347 0x19d408188250d21 0xabc19a87d30f7a 0x46c3cc814d0ec6)) (q (w 0x46c3cc80591492 0x1e5c16385e30a1e 0x17ec10681511596 0x35d42d385ab0dca) (w 0x2bc1c6893900f2 0x105c20e8411029a 0x8c6118819a841b 0x2bc10681490b55))))))) (q (q (q (q (q (q (w 0xe242ea4149871a 0x1ef41c686270412 0x8366ba87f28413 0xf5a163ca0705b9) (w 0x35fc1fc806b188a 0x125426f80c70806 0x1ae00180af175a 0x1f4a168cb7d060d)) (q (w 0x1ac3cb8b13055e 0xb7600187d70966 0x1f4c173c0cf0029 0xb740d182af0f2a) (w 0xe34057806b0f2e 0x1ae25980030fae 0x341463f842317a9 0x1eb43dc87d503b6))) (q (q (w 0x332c250820f15da 0x19ac06380af819e 0x46c3cc82af0fa6 0x1d8c1be806b0fe6) (w 0x24e400187d7029a 0x536142893880d7 0x52603581490f89 0x5240a683d90419)) (q (w 0x1ae49c806b0f8a 0x304a0a4cc910e65 0x5360398261026e 0x83612e815b004d) (w 0x35441a781471c65 0x63c035414781be 0xdf632f859685bb 0xd2408a82031dd1)))) (q (q (q (w 0xfcc26841158226 0xe6c636838989ae 0x16bc1cf8c8f0b5e 0x2624001897e871b) (w 0xdce12f837287af 0xfce12e825503d9 0x1aa06cc54501b1 0x26009800f0012)) (q (w 0x123c30382690c95 0x4e045819c801f 0x1aa0a3c55b028d 0x176a030c06700c2) (w 0x19b2033c3cb0326 0x2954359419388a2 0x282413f82dc880f 0x24c03542dd941a))) (q (q (w 0x48409280ed01de 0x4860af849e8127 0x2c9a208c5950d31 0x9161228d371942) (w 0x5647638eb3051d 0x30aa209c89702ba 0x191a20bc3290c3e 0x6241c3441988aa)) (q (w 0xcca1c3c2e304ea 0x37243508399086a 0x19a199c67f0c16 0x5640e840678c4e) (w 0x10760c5803703da 0x2205ec18d0179 0x84220fc51d0a2e 0x9743254423936a))))) (q (q (q (q (w 0x57c2d744358c12 0x333c5848a44886f 0x4e46ef44398c4e 0x110e2418906887b) (w 0x2220ec41d0391 0x23400944538906 0xc560ac83148027 0x9ac0c780e10a05)) (q (w 0x9ac181831481c3 0xc0e2be8334831f 0x353418ac4250011 0x115e047800888ab) (w 0x110c004445d8062 0x7a2221c15f0866 0x1aa22fc685094e 0x1e0088007001a))) (q (q (w 0x2bd2006c6091bcd 0xe7c74f4011892a 0x16a4331829088c7 0x1464182800888fb) (w 0x34e426c80070a3e 0x19fc22d43058a8e 0x11fe170864a88b7 0x34d45c385550011)) (q (w 0x218413a831d0c5e 0x2218ec2ab1ac2 0x196c21c8d55091e 0x12164e7854717da) (w 0x85c199853d0011 0x7b413c8218842f 0x162c151815f017a 0x69c05d4333800e)))) (q (q (q (w 0x377205dc12900ea 0x3a2a0d3c0bd0cb6 0x64613b826b0322 0x351c0f680710411) (w 0x57c4dc80f5017a 0x19c355858b0546 0x110c0e1833280cf 0x2c0a038c9cf1cea)) (q (w 0x2dd450086ad07e6 0x3d64e786270a9e 0x6720e1c08d0339 0x3054148419d8466) (w 0xcce10185988413 0xa0a244c2791549 0x124617881650c26 0x118e0b3806508c5))) (q (q (w 0xa74072870f03e1 0x4760e1811c81cb 0x70e2aa80f101fd 0x36da0cec03d0339) (w 0xa7628789c31ce2 0x270c6db822d0d31 0x3654118422d8a1e 0x1a1400442319cea)) (q (w 0x125e2a38d4d0d82 0xe6224fc38b0d21 0x85e6d782170c5e 0x12c614a80330da5) (w 0xc6a25ac6091965 0x2054004431b8a5e 0xf3a25cc627139e 0x57c01343cf81ba)))))) (q (q (q (q (q (w 0x121600384848987 0x4a463284570171 0x115e24380088173 0x2e61308c650172) (w 0x17c42f68e4f1145 0x136e6fd8b50898b 0x23c01885590ebd 0x1c09480df090e)) (q (w 0x1d41a4809289d7 0x2e227cc00700e6 0x18746b940b98252 0x1a9a27ec53308d6) (w 0x2c42d744ff8cbe 0x2c612e860902b6 0x22280c5530011 0x140e30289b9114e))) (q (q (w 0x220b0c161004d 0x1524096851b1da6 0x92428d80088a2f 0x246a124c45f025a) (w 0x261228ec90f0a1e 0x27fc5dd45398a1e 0x31ec073453d88d6 0x1c34342cd859a)) (q (w 0x13ac48f80088a7f 0x106409d84ce8a83 0x28bc5f186ef0cba 0x1c189860501c6) (w 0x19940ce82ba81c7 0x2201fc03f0586 0x4ee26c89e31d42 0x27a20cec00703d9)))) (q (q (q (w 0x1c59041ed800e 0xc4e00383528587 0xbfa13ac00704e9 0x1c1a342ff800e) (w 0xd4e0038398868f 0xa021ccc0071781 0x1c20a4281800e 0x10660038430882b)) (q (w 0x1592218c00708b1 0x1c5b24459800e 0xcde0038336899f 0x1e7a230c00708c1) (w 0x1c2514545800e 0x154600388f08947 0x32322a9c0071761 0x1c7594555800e))) (q (q (w 0x12b600384ac8aaf 0x218a2acc0071da9 0x1c1e44565800e 0x119600384648793) (w 0xd222b8c0070eb1 0x1c0f24349800e 0x2fe00380be83cb 0x1b7210fc007043d)) (q (w 0x1c1864575800e 0xb1600382c4861b 0xb2219ac0070669 0x1c07f42c9800e) (w 0xbf600382fc81ff 0x28f2200c0070801 0x1c1884579800e 0xc3e003830e8623))))) (q (q (q (q (w 0x24a2c4c007149d 0x1c18e4093800e 0xfce00383f2863b 0xc0a20ec0070839) (w 0x1c21c4303800e 0xe1e00383868873 0x19a08ac0070229 0x1c07a4067800e)) (q (w 0x70e00381c281eb 0x20a003c007042d 0x152423240838272 0xfe01f8124842f) (w 0xf3a1bac1ed06e9 0x5d41ba45918cc2 0xfa0bac2c30256 0x74c0e8403f81be))) (q (q (w 0x99c2b241d38392 0xab4009812486eb 0xab61af85068027 0xaa620784830551) (w 0x141e6cb89a11869 0x164e02480b9143d 0x1cba2cbc0b70171 0x33cc1b1842f03ee)) (q (w 0x1db45758693082e 0x1be438089c313ba 0x11520fbc6750df6 0x35da217c34f0a36) (w 0x352222ac49b09ca 0xe22ccc49904c2 0x1bf459a4039878a 0x94417f43c59706)))) (q (q (q (w 0x265a0bac2c302ea 0x339a128c50f14ea 0xb0e1a184150b92 0x24a17fca930d61) (w 0x14a42aa441583da 0xcc619883788aab 0x18240d08d5b0b5d 0x320adc20d02b6)) (q (w 0xda4574400d8866 0x186c61541a188b2 0xda62a7842e841b 0x10be4ca80171231) (w 0x22034c06912c1 0x11c454c44818902 0x3a6c4c344718a22 0xb7406a806a8a23))) (q (q (w 0x14f216ec2dd01b6 0x2b44c7453d8a66 0x2b629889bb0b1a 0x16364798de11459) (w 0xdfc1c189bd0e61 0x17bc5cb8ce086ff 0xed417f43838bda 0x21b217fc5370c3a)) (q (w 0x2c241a3459f86d2 0x221a3cd4d0c5a 0x30f41ed45a19872 0x62415943db87f2) (w 0xfe66388dec8567 0x244a28bcabd0a2d 0x114a2d2c86d0aea 0x152401f4453891e)))))))) (q (q (q (q (q (q (w 0xb3c1a382308b4f 0x1572118c3010906 0x335a167cd470c66 0x123424043018aae) (w 0x12067408502868f 0x1aa246c0c51285 0x4bc136813518ee 0x9a432445038932)) (q (w 0x16a61b488f28abb 0x16ce06f895d0275 0x95a2dcc1850011 0x8bc31d425784fe) (w 0x152c21c8bec845f 0x393a13fc4b90906 0x142c0e244398b7e 0x148428b44b98a26))) (q (q (w 0x7861e681e08a2f 0x4821e6c82b1855 0x394588412184d6 0x152e0af8cb08a43) (w 0x260a2e2c2e90339 0x97c10542318462 0x171e33184f28417 0x20741ae8e731191)) (q (w 0x27743b687d5082e 0x14f437c87010e06 0x98426145cd8cea 0x2ca22e7c049143e) (w 0xeea2e9c2950066 0x6546244427884e 0xaf417e419584ee 0x171e2e383328bab)))) (q (q (q (w 0xe3c32584691249 0x176e304857d04ce 0x1f5438187230a41 0x11c476589b68a43) (w 0x164298853d067e 0xe0c33a85e3075e 0xcfe2f1853106fe 0x15c125871d10ed)) (q (w 0x5e46788e0880af 0x34dc12282db161e 0xc9c2628abf06ba 0x14b421342db9006) (w 0xdfe67885670ada 0x136a1c1cc570739 0x143c4ca860505e2 0x11f21cec15f0a0a))) (q (q (w 0x3f2213c9c3167e 0x393c638814908ea 0x1f2c4158abf18fe 0x14cc21387670e8a) (w 0xbd417b826318a6 0x57c580832705e6 0x82c48c40fd8cea 0xe740af898901fa)) (q (w 0xf4316846681fb 0x1ac2bc80090072 0xe7c03084e9191e 0x12cc18183e51702) (w 0x61429489971312 0xd64503403982be 0x1d4c20686d51942 0xe44af852b183a))))) (q (q (q (q (w 0x112c23489890816 0x253c1ce856718fe 0x4a4187403981fa 0x5261658744807b) (w 0xe44278cbb0079 0x11a407e8997129e 0xd4405b403998fe 0x21dc427803d0252)) (q (w 0x159c23485290072 0x3f44cb839d18fe 0x19443ee880a8073 0x19c1798983084e) (w 0x26242c7894f045a 0x19e4e18c8b02be 0x12b41a4862f0d89 0x11f433986070b92))) (q (q (w 0xa7417984270162 0x19c1ee8aa30ffa 0x267c38189c319aa 0xe43ea87cb0ede) (w 0x265c1ce815f0b1e 0x57c105403981fa 0x26541788b5480cf 0x57c03389190072)) (q (w 0x2654302805a8073 0x1a4202dc5050a1e 0x2094418806786fe 0x2c0417b81030faa) (w 0x12a414640b18cea 0x265c14981650692 0x83c51a40b78a52 0x14ac60e81fd064a)))) (q (q (q (w 0xcc4af80cf13ea 0x2e0a07ec9011312 0x2e0417984ef151a 0x102c07e84b3016e) (w 0x159c22589890066 0x31fc1aa81cb00b6 0x4a41a88d48816f 0x14a405b884f0946)) (q (w 0x265c63f856708d2 0x163c4c4805b0162 0x2de48080330072 0x12c46458cd50681) (w 0x1dbc38189c30e86 0x15a207ec7d50f96 0xd6094803509f2 0xe8413d81170951))) (q (q (w 0xd403580ff158e 0x128c01e812906a2 0x14a44a78877109e 0x31fc2b380b708d2) (w 0x163c058899701fa 0xd540e5805b1312 0xd648080330072 0x2de23a830b072d)) (q (w 0x213c6a4824f03c9 0x159c2b68533016e 0x265c1938c531312 0x181445386cd000e) (w 0x12c4122411785e2 0x267c3818abf0e86 0x5e408b87d50ede 0xbc44c484811306)))))) (q (q (q (q (q (w 0xb6a08bc007132e 0x1c044df89dd0eda 0x2a7c1c18c5b0df2 0x3182105c567093a) (w 0x2ca40d68c1b0286 0x1d0c25882451a6e 0x1c0c4ee8a95157e 0x1f243e6876f133e)) (q (w 0x45c4a7820b0faa 0x257c00384c7132e 0x16c01a80c5132a 0xe44c483550396) (w 0x265201ac0331202 0x16e282850f145e 0x45e3488adf0d29 0xac0a1c6fb1386))) (q (q (w 0x102c62d840d0ff6 0x257c1f28503109e 0x159c62b85310a66 0x89a015c6751312) (w 0x94419683d307aa 0x1aac4c480cf06d6 0x1fec0a141ad8cea 0x159c7398c5b0706)) (q (w 0x253c0a1c49d0cea 0xe44c4858f0056 0x265448c82ab00b6 0x265c2aa85668057) (w 0x2464155805b0056 0x376c20d89828057 0x344c30d83bb0042 0x8041b6881d1856)))) (q (q (q (w 0x19d434886950bf6 0xaac02d89890b1e 0x1f544cf89951232 0x1f244ee87cb1386) (w 0x240401c80350056 0x15544fd40218066 0x24044af80cf0942 0x16c01089970a7e)) (q (w 0x8601a89190556 0x9f415884e701c5 0xd448c80210556 0x19841c640218abe) (w 0xd63028b510057 0x1402010c02110e1 0x13240358a2103ce 0x162418a40399846))) (q (q (w 0x16e61184f30692 0x1a2071c6090505 0x79e01080c51596 0x25441b882f110c9) (w 0x2a8c4e082448403 0x89e2868d0d0ea6 0x82c3ea872301c9 0x13f437088e5044e)) (q (w 0x26144c681790bc6 0xc9c6298059018a 0x21bc50a820a844f 0xbcc282835d0eda) (w 0xdc404b8cb105e2 0xc2c78327044e 0x21d204bc201018a 0x82e4cc837105e2))))) (q (q (q (q (w 0x1064472823d0425 0x196c3608873063e 0x18242be84f3003e 0x178c666833502ca) (w 0x82c00389851cf6 0x1a40018201012e 0x246a003c285018a 0x1e08d80071b0e)) (q (w 0x240c1b882f110b9 0x8401981e7000e 0x25e316844e800f 0x2e940f3c5c70959) (w 0x1312100c05b0cb6 0x33940588c8713be 0xf1442940b18a1e 0x100c06482f300ca))) (q (q (w 0x59c1cf84d10522 0xe403586630cc2 0x137443a8a2107ca 0x4444b184690a52) (w 0x261c07e80af18fe 0x2c428780031322 0x2da105c58f050a 0x210c6a0831f09d2)) (q (w 0x26c04b86c1030a 0x16c1cc865b02ca 0x11a422585291d32 0xa407e8c7f0222) (w 0x19a414283dd0a1e 0x15c2014c20b1596 0x5942be829107ee 0x196c33183990d82)))) (q (w 0x1efc294805b1d32 0x82c33480290942 0xb416f40298a1e 0x2b458b832d1032) (w 0x33c33a853106d6 0x5b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,2040039),(2,15504023735),(3,125906296209505),(4,14631420108),(6,8449509602453083160708),(7,1031448023484866600),(8,1013430876867469472),(9,4665503911648129457602633107906601),(10,463926292795432982),(11,16980385985),(12,69219305176157872622583941),(15,13423386765),(16,136354811265121),(19,792724804889280552),(20,616563357983446435335420518455),(21,74962108710758923407794340),(22,21104029989330963879657689689478324262),(23,963880278198763561),(24,7674624745370176069774),(25,1491011),(26,9335169519913132433572),(28,8449626718036446224530),(30,1148532264726044808),(31,569519521387264314459261501481),(32,8707709976289488240677),(33,62871559093888341176107143),(34,4685968444013859799102),(35,1139536064412196919),(39,119687567144357779625836561),(40,99135754523020228232028167),(42,115464222261428487545348143),(43,257520848017014460008739684369),(45,140203102322889),(46,79723788034088),(48,110510717607976),(49,79723788017704),(51,520014602124716410714799125734804039417900),(52,136903559970902),(53,9798992004),(55,900795251014271017),(56,1148544913942257704),(60,119860593524838),(63,74961518311344329976971421),(65,9150598488687086411933),(66,1013428677374484637),(67,1117016417478754461),(68,1216014784571498502),(72,16980295766),(73,67102393526067036201074820),(75,17114808527),(76,113260906021007),(79,262470492369526738817783488578),(81,122609976574048),(83,136902620020800),(84,8154397742015547228296),(85,16913186940),(87,2535563674878206218888141754261545),(88,314474552600135247180098625577),(89,9408875425917187055816),(90,563005485268705353),(92,981871040161447976),(93,7674624743720103247912),(94,127008761045032),(95,9371981943265782390969),(96,139103590301869),(97,125359426822244),(98,1015895),(99,16711622696),(105,15237582613718174720022),(107,71952172897025009005837272509458079785),(108,1117016417613045964),(112,118209782013992),(113,69217939941437888223486097),(114,732891939017901185655462215703),(116,1466515),(121,628949710770138119617751122121),(122,140203236532264),(124,67103057689934427164221585),(125,547235391754325861582085693575),(126,106692315744441594454401065),(127,1148539961307512977),(128,1013422626637562001),(129,1072094462028075518264646926377),(130,846779545021554828),(133,968374537145409671),(135,1004423675800428684),(136,193522435891294),(138,1148522918877257861),(139,114861382656092462492909644),(140,77077507525141292794757254),(141,2040001),(142,4665424676533369262663500282511401),(144,15369429032),(145,1148541614735728785),(152,1842159719226556471),(154,110513871790215),(157,1013428127350202518),(159,1022421581367271574),(160,628940642424331268322118254734),(161,58488607990073012215261922839358881847),(162,3837359664329499680776),(163,9408807852129016610960),(164,1400688210837471300),(165,77076142299432357417246854),(166,8301741978034516303912),(167,15385386288375780876356),(170,160531650773029),(171,160535408902181),(172,11611185192),(173,4665521247040473219400144629334056),(174,11074052136),(175,15369281576),(176,8449401510561984847912),(177,103366039806085),(178,15369347237),(179,15369281669),(180,69288544843963013360125074415229976620),(181,1026915284114505769),(182,222655534260247),(184,14352044306644888641580),(185,123709756670109),(186,106115221397544),(187,1144051208979202144),(193,17114554551),(194,125907840344228),(195,1135037413527748797),(196,100617059360808),(197,96218475716648),(198,127005338427432),(199,139100503253032),(200,140203236188200),(201,16711876801),(202,104465886994567),(204,31434764827383183528214545),(205,819750800901324841),(206,12483674284),(207,1035927981061619753),(208,67102504265087619664421014),(209,125909249589288),(211,1148544913472086056),(212,459414446226857990),(213,1148536114828992690),(214,614056647492444299000879251511),(215,31435871780660140451487751),(216,8276163990502581445083038784962604),(219,65139433208091310841994807934703960110),(220,138555177050236),(222,1711436584387829820),(223,101716034101288),(224,257517825333530544712203034632),(225,140202430668945),(226,63473212974266446591045718230008610878),(227,1148554259522642124),(228,828759099600830504),(229,1116998273120780329),(230,37783433323425292242985020),(231,127008962617540),(232,828759099466383400),(233,69520023849412203543560232),(234,3837138962656239206408),(236,17614096561584327188257083269163991089),(237,186923486994500),(238,38085074311363111413989420),(239,7969930299075065339973),(240,8523377664984241242311),(242,12483698833),(243,140203101896861),(244,1126023616599310493),(245,208915598770267),(246,12953575596),(248,89471284018450944886095880),(250,7674683292164526555269),(251,46691709527481883953912084725322227772),(252,13134550210374361653293),(253,4612235513111626752041),(254,1265580220942393389),(255,4686035995257544884284),(256,140203102118045),(257,12684992669),(259,1724948480633724969),(260,8117414167029421940869),(262,1720506457818898494),(263,562985691509088278),(264,1603340847884836937),(267,8302003207706040836241),(268,12349489316),(271,1148544913069760644),(273,1393940871415006643718803301676320614366126102),(274,1720444885033271343),(277,93695662009130803884531734),(279,1144045712428351665),(280,631424381885982260543684919337),(283,5172638445672789334601694935515293),(284,436899747497435206),(285,1148538315999994006),(287,1441221704109383721),(288,14610298719827592028177),(290,1000349247404609903721594560550),(291,127007486189734),(292,9408852909568586080413),(297,97318524297256),(298,11879702568),(299,104465886920851),(300,869298094524981408),(302,11879686184),(303,12953526312),(304,11879456808),(305,4686035998008270356542),(308,12953460776),(309,12416639016),(311,69825498636358),(314,12953559214),(315,1499315),(316,1532083),(317,101166680875141),(318,16980574422),(319,140203236565217),(320,17114833111),(322,2039848),(323,37782658542159797596684305),(324,12685090981),(325,1711436586065436741),(326,12617973938),(327,104465954168982),(328,12617924772),(329,12617973924),(332,32040113316027771239546886),(333,124826092322162294569361431),(337,15504023725),(339,31434469665955660219686920),(340,1117016417411653789),(341,12953559197),(342,74961702841850857367634065),(343,2039991),(345,7010591510958326538280),(350,12953526455),(351,15385156547615750807578),(352,16711622839),(353,140204377432257),(354,1148541614467506348),(355,1000352270494192435406595129361),(356,140204444229792),(358,1788082988593463351),(359,1148544912465666238),(360,30575956024748320884496703448368357399),(361,4612140932571649646633),(362,881516073602662490435637444676),(363,8782597832631763190720330461446166),(364,137451907014813),(366,1148519072331235368),(368,138554371768461),(369,12953559213),(370,38386973832963681686052886),(371,463926292795433015),(372,12550701213),(373,11437445230550092996630),(374,140200686051463),(375,124258908332187),(376,16980091037),(380,32040334546336322232352807),(382,15101075640),(383,4686022490507453284431),(384,968374537145385126),(385,140203102232772),(386,1148541614467653789),(387,31133566426180850846867494),(388,139100570443933),(390,67103426737417438858125462),(392,9408839382824771846304),(393,12685000861),(395,1040449724912885926),(396,12349530262),(397,1585320400987480081),(398,1148528418851627184),(405,8707732500884695056524),(407,12913153249393488019533),(408,119696643127111072474562626),(409,125906028175517),(410,17114521772),(411,140200686059680),(412,8302034751047588880529),(413,869298094457880736),(415,38388006922706997457002537),(418,136901949841558),(419,119860794826897),(424,9408839364680615092369),(425,16980091054),(431,136354543165644),(434,15348154987921621418025),(435,16711606436),(436,140202833535133),(439,16980222109),(440,139103590482108),(441,869299194305052712),(442,8191178624776166097041),(444,193520556818519),(445,229256362385485),(446,138000320405637),(448,33551455035463848864268334),(449,58491711203694130967212266237131767863),(450,31435465880229075908853768),(451,106115557154856),(452,8191322758109136986262),(453,4021840609816753848364),(457,12349489325),(459,292768063391186961),(464,125906430869637),(465,112163609419908),(466,38387896246749454301323311),(467,125358017388676),(475,108202698242201285713911815),(478,262474119257666047147497807878),(479,15089999660526313381934),(483,4685864851325416120375),(484,1013428127551529143),(486,1873567272363999294),(487,999917328870793351),(490,1932114066244640855),(491,876646),(492,125350835830825),(493,69521204585165703364550852),(495,124807187726500),(496,136353871831094),(497,108210667240147478123126831),(498,14429692051),(499,886464203882927368394676707396),(500,126037453499316319074091076),(503,1121519466946756680),(504,32038969482774016877232134),(505,12483698728),(508,63476924660174464971092916294503424006),(509,387345855461777431),(511,8117414157133615865989),(512,1139532215719944381),(514,1837537923642941517),(515,4686022494354267422768),(516,262472608284899503094551298054),(517,1585335794821341201),(518,15053020595190753755202),(520,114852565022341691370676284),(521,8264970107969702985768),(522,67102504206531478458384516),(523,14093884498193162969135),(524,140202632257693),(526,6863017554519419576360),(527,139103322218702),(529,1878060425154437193),(530,17114554558),(531,126038966150377748726497372),(532,314474552821451142267362795561),(533,1013431426018943109),(535,136354542354496),(536,101167016558749),(537,125907840139428),(538,125908041441320),(539,129757741613096),(540,945824577910272758283002896423),(542,1013431975707943069),(543,139102986404004),(545,9408870925616228466728),(546,193520556679185),(552,16711688377),(553,15101280465),(554,9408956494008880267409),(555,119860794851473),(556,12953534641),(557,140204712927389),(558,65894131933361395673047185),(559,1148541614736203933),(560,140204712665279),(561,1031434826123714693),(562,8191322743263783526545),(568,37782769222615993248432136),(569,140202162454711),(572,1031425482019938461),(575,1135032464383017101),(578,140203236532439),(580,124259512541371),(582,117661166960712),(584,9335083922380335325329),(587,1148541614467678398),(591,7707625171273383367602563061235756),(593,140199612096657),(594,16980336797),(597,9408668240534460432407),(598,140199410892957),(599,66796988911386989978787848),(600,27179540486),(602,1031448023216292013),(603,886396504000112941366606348311),(604,7748194943147759593635159793483838),(605,1540300897656692758),(607,12617973907),(609,1031421082832273448),(612,125909249630341),(613,222656943636503),(614,1878069771070382157),(615,140203706155153),(617,153943977418760),(629,968387731620339857),(630,2555893126203498307718973206216712),(632,136904298913985),(633,15369781421),(634,114859759342613973703311405),(635,102762605791361158047367174),(637,391851654649405478),(639,1139540462862303411),(643,436900845800570897),(644,16845832356),(648,76775275948592059533156393),(650,7261726628803544325791146861584425),(651,139103322169501),(653,123709957972125),(654,1135030264285339712),(656,874017103496466068239607472166),(659,3837138962656239206417),(668,1135033556780458077),(669,1724912745834659862),(671,140202162528413),(672,65289927277976610376171665),(673,126035128849273410334203940),(674,981902929958609095),(677,139103590645800),(680,9335115471767049961629),(681,8301904129064263073949),(683,12819292332),(684,67102135280663800793243798),(686,130855843930152),(688,14362132566),(689,314473646274736963220765335593),(690,8191178622027387027601),(695,14362001472),(697,9408956496197231910951),(698,12953518237),(700,968384434159108228),(702,15369535661),(704,9150657026126594252839),(710,616562149758859835322598490166),(712,1022439175633887367),(713,9150566955240403566601),(715,9150566931600166232104),(716,9150490370406500933672),(717,112713432170669),(718,314473646274736963220564008998),(719,1148544363917664358),(720,8302016736649012650144),(722,126456186060864),(723,569520428081629025431142531113),(724,9408852897469729144886),(729,557140121031371559899413872797),(732,1031444175261343908),(736,1148536114761842854),(738,95669055684765),(739,15369347229),(740,140204377366732),(742,46691709527481883953921089175797899326),(743,9150616494836908621833),(744,7416370328338242347144),(745,26642669574),(746,15101075639),(749,567028829384426707685109997576),(761,4685968444013389815863),(768,1639370194458083372),(769,1639378441399271473),(778,3481897),(785,1648378493358686254),(794,16912449632),(795,8191210155471317213326),(812,1927607717301207090),(845,139104865788129),(846,1441187619047596049),(850,140202699489376),(869,9408956494009283035293),(870,136354073288905),(871,3449113),(873,27179630598),(874,27448066054),(876,999917878962077875),(879,468430991934283783),(880,279253416017051656),(886,3318031),(888,13245230645675735433224),(889,3547409),(891,387345855461646342),(894,2629913),(896,3514649),(897,3547417),(898,3186971),(902,3350811),(904,3252517),(906,3350821),(911,140203706245310),(913,3547433),(914,1769972931565568044),(915,3910993500093186162732),(916,1783483730447679532),(918,1819512527466643500),(920,12101528030948740333609),(927,126941712344346214680379418),(928,14352044320389790793794),(935,14499618272979467206722),(937,14942340130748496445506),(938,8523395679381877997718),(939,1135007168165814326),(941,4575269945379467411500),(951,3547457),(952,1040453574143393927),(957,3252585),(962,108211847831768195333365839),(963,3481929),(964,31133566403654604560826376),(966,1878068121400131634),(967,229256563826765),(968,14610298737421724516418),(973,262472305868950137102397882384),(985,3449175),(987,869295894897680544),(991,3579091739247999860791),(1010,3837283095438514372616),(1012,3449191),(1028,15237573608719084118071),(1030,136354073264332),(1033,38388006882169101574660118),(1043,209461327659056),(1049,153937466695687),(1051,106115624304785),(1083,1585320401322975249),(1087,75566055071188231870718099),(1091,45633423876103),(1092,1144039663100477509),(1093,9371981930071911170222),(1094,9408974511706863960236),(1102,1117016417411727520),(1105,7181353014),(1143,1072180899375587216559792783382),(1151,127001042673703),(1163,3800484193329905999913),(1168,477427195468939270),(1170,31435650392705809278074888),(1177,10920936402533539455012),(1184,63473212966837899587181743815665393708),(1198,68010268680581851062206621),(1205,4686035996358532931639),(1231,3547447),(1235,9408695258289840373905),(1236,1720444885033271358),(1237,188022797295638),(1242,3416421),(1245,3383639),(1247,3383607),(1249,3416445),(1254,4686035998007800373303),(1256,154487692648470),(1257,13023973324872827199510),(1258,12655038443398636167190),(1262,3383679),(1264,846764701413171340),(1266,4612235513112767864905),(1272,136350247157824),(1273,7969961828125110313095),(1274,1261055728110870545),(1275,262472306053458114634320543810),(1276,6652892824721468474907511104798726),(1277,3579091739247999860758),(1281,64987179143083960426365063),(1283,1441220604597739537),(1285,1135037963283595461),(1286,1148519072331612310),(1287,3416405),(1288,115154243070420634778779670),(1290,3514721),(1293,31434469665959508711882760),(1295,136352864796681),(1299,2398355982998929981462),(1305,4685765758937930792998),(1306,262470492037476332793191841836),(1316,37782769078483210838769672),(1317,972891882211819653),(1323,4686035998008136097852),(1324,3514709),(1328,3383655),(1333,8781663611061588770958),(1337,1842126183652057096),(1339,8412688189493968707782),(1340,4685909891719199383600),(1342,15237402456538739040278),(1344,3121509),(1345,314474552304843223513463930918),(1346,11437553318590417354790),(1352,309517049787010571166598676524),(1354,3449161),(1355,31435650401713008532815880),(1356,31435650392705809278091272),(1359,193520556679241),(1360,3137847),(1361,1842126184121909303),(1363,3911115110478942584838),(1366,3449129),(1373,31435797966662247714988040),(1374,139102919516317),(1375,1441221704109449264),(1377,4686022487209388245054),(1379,7674638256168252850309),(1381,16711868617),(1385,3514711),(1389,3837386685926659776553),(1393,6287799536849558841160718939914263),(1398,8782592875430738889167696606715945),(1399,4686022485558174400572),(1401,12101519016052702871593),(1403,3579091739246523301948),(1407,1117016417142833309),(1408,4686035995257544867895),(1411,4612235510914550038588),(1413,16711950537),(1414,1135037963283595468),(1415,1720444884026351671),(1416,153936527171606),(1417,463918595274367017),(1418,1445724208050831420),(1425,1531279404817858633),(1426,990895282853224595),(1428,26642759686),(1429,869298093920936096),(1431,1010197459362780702218998349890),(1432,1135037963283333292),(1450,139103590383780),(1457,15237582613718174720038),(1460,1148556458747240655),(1466,140203706269883),(1468,3579082725450198794288),(1472,311992929939422362203222278210),(1473,1441187618913329169),(1478,10920940906132697063462),(1479,936844940499099788),(1482,936844940499099784),(1486,1040432131183337622),(1489,2810153),(1490,17114808495),(1492,1130533264211607716),(1493,1711471770773463132),(1494,136904298799288),(1495,8301940153461960220805),(1499,267426484283635815526437519368),(1500,314470321470415540720478142508),(1506,4685968444562810036279),(1514,3911173663871906447431),(1516,13208765030283403345958),(1519,9408708773487305965734),(1522,126458199326803),(1528,123709488177287),(1538,1076461478293684399),(1548,8781650092566125265041),(1550,2535563673064448460008581669249041),(1552,140200686092433),(1553,125909249663177),(1557,1720444885033402430),(1562,1585320401457192977),(1568,1616826354777866278),(1576,4612235516959917588540),(1577,69825498669118),(1581,122408425186410819356295234),(1584,119688342092277903713206338),(1585,10805051408),(1586,7563957791726800871560),(1588,129757876101284),(1590,136354408882380),(1592,14094708658021262041135),(1597,218257487749143),(1598,3137817),(1599,193522435891280),(1603,208915598762076),(1605,1711436584052072507),(1607,136353871487108),(1608,1720444884831576111),(1609,1711554783766782029),(1611,1040435979809603719),(1612,186925366075460),(1616,14905446628856175190060),(1617,136903627710648),(1625,129757473218736),(1626,11252991316006586122306),(1627,1396146124343336982),(1629,1117003217700716560),(1633,14130674378808127684616),(1637,563003285842878486),(1641,6896328782291613209135762467471366),(1643,968378385771675814),(1644,107606942200102012205023309),(1649,1531292599561445449),(1652,1148544913740849353),(1653,175934544551998),(1657,1441221708136063035),(1658,1013431976379097248),(1659,108312969494662),(1661,7564052382712339865754),(1662,12618036865013211799574),(1664,1148555359436914878),(1666,1540278906820018231),(1668,68916446468900912347807876),(1670,15053020599040051101762),(1675,136904231796936),(1678,932341890627543180),(1680,49183586036982534820951426418556084232),(1688,9334908288592877338781),(1691,14905446628855839596585),(1697,123709488177345),(1700,74961075566961964667256977),(1702,140202833731774),(1703,31435650392701960651415560),(1708,17114456254),(1710,6936718953624775114885),(1712,16980123837),(1713,1400686560898859058),(1714,21104029996757999467943174895263260718),(1715,8744783630414584029382),(1716,1441187619047546897),(1717,9150598492536652349600),(1720,8302034753246813757597),(1722,16711950551),(1731,139104932593728),(1739,153936527015953),(1742,1035942826683719814),(1746,1071983719337238694),(1748,8302034751047790600349),(1749,11437553318590417354774),(1753,8781650092015966797969),(1754,572025879535558750),(1755,1878069770600349756),(1756,139102583701558),(1762,828762948495523990),(1771,999919528229519510),(1773,1878069772278186061),(1776,9187455929888497270838),(1777,14020088513049064382509),(1780,2576128491667288936085707345477676),(1781,193520556818509),(1782,3763433053903607095302),(1783,33551565607824305462501382),(1784,3911007013090755969030),(1788,130855843766437),(1791,99135754568063921825587268),(1793,999917878961954963),(1797,3911115110478741282822),(1799,130857387704455),(1800,12618144960200965808201),(1810,1711436586065690701),(1813,1711436585126060123),(1816,14905541226988472623148),(1819,13208422760010325221414),(1824,15090976939997661904962),(1825,115465033918169381509677135),(1826,14020088513049668362285),(1827,1531279404817858637),(1831,14093884496544365289527),(1834,1711436585125814331),(1842,14610384314611744227394),(1846,1143983581094977623),(1856,127008962699471),(1860,140203706310878),(1863,1878056576125386825),(1864,12101532538946816909380),(1868,17114579119),(1875,13134550211474074664996),(1878,153933104422919),(1884,1148540514217754688),(1886,1148554257374871568),(1894,309517049787051110161522901015),(1895,15385052988466640076877),(1905,136351724003460),(1913,77078171598921847199236253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755836 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c256865b1749 0xb4100891c8137 0x2b2c48684a110be 0xa4489828502f2) (w 0xa608d80030a1e 0x82056c2f30525 0x2b2c01040b7850a 0xca439386588417)) (q (w 0x36d41ea82f70b76 0x14c452b826f04c6 0x2412113c4a10cea 0x23d442e82270402) (w 0x23ec3ab88ed0416 0xcc08d802911fa 0x1c34680210006 0x2b60568b008053))) (q (q (w 0x192c33182050521 0xcd40b2860909e6 0x2bc63f894308d2 0x252c4a4895301fa) (w 0xa14058850f0006 0x164400442018b1e 0x7c03b806f0b56 0x2345c78b95158e)) (q (w 0x4a4174819d03ca 0x1b540d8406f8b8e 0x1ac38d80251386 0x5440b389331492) (w 0x1642c783e500de 0x11ac2348a9f0bc6 0x3f4088852918fe 0x2e0427488750a1e)))) (q (q (q (w 0x21dc54f846b10a6 0x258c07e8c7f0222 0x143c2888991130e 0xa42037c58f0162) (w 0xc7c3b3808d99d6 0x196c33186c1029e 0x5942be84f3071e 0x19a427083350ab6)) (q (w 0x157c142820100de 0x14840a1406f8006 0x24542c785e302f2 0x2c6346855f0a3a) (w 0x247419a85c710bd 0x2dc589890d0162 0xcc03780a71226 0xa408d80070006))) (q (q (w 0x38c42e6406f8042 0x1bdc3698b1103fa 0x59c2e240b1867e 0x20f40948073171e) (w 0x1ac54c805708d2 0x2c401283b302f6 0x23d442e83e50b8e 0x1643468757067e)) (q (w 0x8400188fb0bc6 0x20f202bc03311fa 0x15f42ed838f1a9e 0x241433484e1066a) (w 0x2dc02c85e300ae 0x23ec479875711da 0x1a34014811b00de 0x84001855f000e))))) (q (q (q (q (w 0x285454f8382800f 0x863b4876d0d9e 0x1aa014c0c500d1 0x321a02bc05f00ca) (w 0x33c05785ed1422 0xe202fc50f02f2 0xe626c866301d2 0x34dc3a289c31915)) (q (w 0x114417e4065848a 0x2541e88a6a80d3 0x66a037c54d0c52 0x2562eb8e0f1656) (w 0x2c6289850b13ed 0x2b2c1b882f110d1 0x267c122835a816f 0xefc0e288310ede))) (q (q (w 0x187c30e8753081a 0x144c285832702f2 0xbcc0a8842681d3 0x270c30a86951266) (w 0x127a088c7450e92 0x270c6ed876b09ea 0x9cc072871b0c2a 0x44454282a50cae)) (q (w 0x178c2b1861f01d2 0x12cc4b480330b1e 0xc4b3828502f2 0x2dc4b78675064e) (w 0x1c4b6811b121e 0x2de003896d07de 0xcd42ad8e8909e5 0x84c11e8b8c81cb)))) (q (q (q (w 0x21a43f782030e46 0x186c00f85850b86 0x594304857d09e6 0x25142f1833501ca) (w 0x5e405b89711596 0x25b40018967050a 0x376c66940b7800e 0xbfc1dc8745141e)) (q (w 0xc9c33a8429054a 0x2c4c0bc84a1019e 0x10940b285b881cb 0x26e18f809b1ab2) (w 0x1b544d5840519a5 0xed41dc8a0f15a6 0xa9427d87450e96 0x251407289710136))) (q (q (w 0x21a414281791626 0x259c4b480330b1e 0x26e00380cf0006 0x255404d811b121d) (w 0x1c4b680b70052 0x107c24184008137 0x26540af854b16aa 0x191205bc09b1aea)) (q (w 0x1d942fd89dd041a 0xfcc179835d18a2 0x125401c82e90522 0x13d2072c67502be) (w 0x93441581119386 0xefc163835b038a 0x1d3c3a9840d0e6a 0x19d4193861f0c3a)))))) (q (q (q (q (q (w 0x3ac38287f68287 0x395415f814f8c02 0x163c17c89c305ea 0xeb4553419b9312) (w 0x2a1406586550b96 0x1fa427a819b054a 0x20ac416899f1386 0x142c0a18c2b1062)) (q (w 0x19d400380330a26 0xc9c072894f1312 0x26c6ba84b3016e 0x270c5d584268287) (w 0xa6c6cb419b8cea 0x1e840f5847b1032 0x10dc36a89210bf6 0xfb41c783911c16))) (q (q (w 0x16fc2de85cf07d6 0xcc0b781810b6e 0x6064a78989000e 0x60454282710119) (w 0x1bec33a8c2b0c3a 0x35d40cd87450f06 0xc9c0af80b70136 0x3940a1819b1056)) (q (w 0x26c0af80b7064e 0x277425c819a811b 0xcc04687650ece 0x2dc4c48327000e) (w 0x26c6ba84b302be 0x23604d8d7510e2 0xbd472a814f0e7d 0x151c12440b784e6)))) (q (q (q (w 0x4ec089849681cb 0x44e2a3818519ea 0x34219801b02b5 0xcd41818e9904ba) (w 0x265c2a3811302be 0x26c6ba85b1011a 0x122403c400d82be 0x2f4634819d0c0e)) (q (w 0x260c2c582a31d02 0x35d4006808d82be 0x1a6c4ca400d8136 0xe82089cd75017b) (w 0x2fc41f2806b0072 0xe61aa8d750396 0x286c370816d00c9 0x158c0748059064e))) (q (q (w 0xe44a780658bc6 0x12cc003803302f2 0x44c43889890cea 0xe604d8d75001a) (w 0x20ac3b781110205 0x19d419381c51062 0xcc088c50b0a26 0x44c4c484b3000e)) (q (w 0x834707413b9aea 0x12fc081806b1062 0x2b417982f702ce 0x4ec2c583271602) (w 0x72c4c480391306 0x3408983551aea 0x151452540398136 0x444ae806b0a32))))) (q (q (q (q (w 0x152424a84d917e2 0xaa056c12d07ca 0xcd402d81650c12 0xf7c2d6402b9aea) (w 0x594304827b0746 0x151c19a84190a36 0xe44cb802b10e2 0x26c6ba800d0396)) (q (w 0x4048400d86aa 0x31c5d6402b8156 0x7dc1bd8d648073 0x16e29b86750df6) (w 0x12417483f30985 0x5bc0bf805b01ce 0x2ae4b580cf02be 0x1d14507837b19a5))) (q (q (w 0x33c27d82a50772 0xc9c2c780ab0227 0x21c44c483dd0cea 0x35aa055c96b0a6e) (w 0x4ee01c8247010e 0x4ec0af818d0b89 0x4b405589830546 0x257c438896b0a52)) (q (w 0x2ae01580330072 0xdec27a80b71bd1 0x1ecc0bf87651032 0x33f427d8a7d0f62) (w 0x33c33a8327075e 0x2de4b585350942 0x67400d818d02c1 0x181c17483a307e6)))) (q (q (q (w 0x162c1518c690346 0x253c43880b71306 0x2ac142898912be 0xac019858f02be) (w 0x44a00dc09b001a 0x179c0f840ab82f2 0xef43f8870f009a 0xdec30a874f0e82)) (q (w 0x5bc15287450e92 0x2ac4c1858b0bb2 0x25ac1d485350a6e 0x26244af80cf0852) (w 0x19d419380330b1e 0x34015801b07ba 0x3062089c09b1616 0xce415680870c52))) (q (q (w 0x260c42785290936 0x2c4c1cb896b0752 0x253c4388429019e 0xc9c4c4895f09ca) (w 0x256c03289428277 0x5e433a80070066 0xbfc4a580aa80cb 0x163c03284a11626)) (q (w 0x19633a83270066 0x103430d837b0799 0x1e404786d514d6 0x14d424d851b02e6) (w 0x25ac43688490a52 0xf1c1d483b1072e 0x25644a48429019e 0x4ec001806507ae))))))) (q (q (q (q (q (q (w 0xc9c33a801b0226 0x26c006802b0066 0x19674c84ac8037 0x71c21a811390e2) (w 0x125401c8185132e 0x48c221414382be 0x1c0c6cb884f04c2 0x260c4388cfd0f72)) (q (w 0x265c06784a100e2 0x50c142895f129e 0x353404386ca80e3 0x14a40324143863e) (w 0x1d2c56989ab0b8e 0x15cc4388143054a 0x1c44af8997019e 0x2c4c118414f9616))) (q (q (w 0x56e4af894f132e 0x5862a785c700c9 0x21920b6c96310ce 0x21b20c0cb1302c2) (w 0x5b4288818102c2 0x1c40a7815b0006 0x3604d800d0036 0x15740e982350391)) (q (w 0xbf200dc25f04d2 0x1b641d0407184be 0x126c6ce806d0aee 0x6c01b87b7092a) (w 0x7240e881d301b2 0x97c134800f0b62 0x340af8919011a 0x7b2007c09b1aea)))) (q (q (q (w 0x9c40d083770666 0xbf4152829f0192 0x203200dc5490556 0x1ac33081e9079e) (w 0x7c03d85ad1752 0xddc0f686090656 0x24cc0dd8151047a 0x253c2f1817900b2)) (q (w 0x146c1f282ab1aea 0x59c148401f8a92 0x68413c8c8f006f 0x6c18f837708b2) (w 0xaac00f8719137e 0x15240bc8d751a86 0x1c4f8887105fa 0x35d4007800d1232))) (q (q (w 0x1304177401b8136 0x73c21e858319f6 0x6742448079091e 0x4e404380950c56) (w 0x3a04151858b0556 0x6c4388d751306 0x35d40068919001e 0x2c2c053400f8136)) (q (w 0x246448682851626 0x18dc01d806a8037 0x2041af89e1082a 0xb6432d84c91846) (w 0xddc41b845904ca 0x2fc00fc8710556 0x1aac08d89f105fa 0x257c589894e8077))))) (q (q (q (q (w 0x6c038803b00d2 0x3400780070b62 0xc48c403b8136 0x7b400f406d9226) (w 0x46c4c182a313e2 0x4e457f401f80da 0x7c03484e510e2 0x3c003803b00da)) (q (w 0x12d200fc09b001a 0x153c089403b84ca 0x46c4a789970076 0x26c00d80711626) (w 0x3c006801f0ade 0x260c13f8996801f 0x7c007806d0236 0x532006c09b001a))) (q (q (w 0x5ec0f8400f80c6 0x45a00dc7150daa 0x7e3fe840d0a16 0x3447b8d751201) (w 0x5cc2d0403b800e 0x125428f8063825a 0x4b46f088f30b1a 0xa2c1b2406d91ee)) (q (w 0x2e8c720407986f6 0x7a00dc4a10036 0x334705407980f2 0x2a5425e8e110e62) (w 0x1e440c881f1376 0xebc02c85e30036 0xcc17f885d00da 0x23ec33a84a111fa)))) (q (q (q (w 0x1a4476406d8006 0x240403682848103 0xec6dc88f51206 0xee003800d0b1e) (w 0xec482816110b9 0x1e003800d11ee 0xbd415f870d01d5 0x38da006ca35081a)) (q (w 0xee2ce86511882 0xc42036cb2500d5 0x153c22883430266 0x18e0428062811b) (w 0x672042c121000d 0xf94035810b1a62 0xa24438809584ee 0x5940b38557056a))) (q (q (w 0x1c13b80df006a 0x1dc5c78550806b 0x4a424884930a46 0x1c06f86050a82) (w 0x21411e824b109e 0x5bc06083008137 0x178c02c82771436 0x1c0028983129e)) (q (w 0x59c04a40bf810a 0x2fc18f80c10522 0x139c43882f10136 0x26540038277006a) (w 0x64701806a806b 0xf2406f854917e2 0xd605e80348033 0x256056812d0b4d)))))) (q (q (q (q (q (w 0x213c232816501c5 0x214003823d0496 0x31fc6498bb88137 0x1db450789c3142a) (w 0x26c1b084070ece 0x14a417982f705ea 0x2b0c62981ff10e2 0xd42878675126e)) (q (w 0x25b400380051306 0x4c0948870817b 0x213c5838529017f 0x21433a824b06ae) (w 0x2f418f82b519ae 0xd428780df04ee 0x306003896d000a 0x270c4ee8a1500cd))) (q (q (w 0x19d438d87190e42 0x19c0ab81b480cf 0x2142c787290e22 0xbdc4138de281b3) (w 0x5bc06080d901c7 0xc7c194832319ae 0x9dc4b6850f017a 0x24dc14a84b31146)) (q (w 0x36600380350cea 0x152410b82030135 0x213c06c800710e2 0xcba04dc0850496) (w 0x1a441df838b0f8e 0x2c40ff8de31916 0x18744ee89c31352 0x101c3b287670c3e)))) (q (q (q (w 0x228c2c7809b06c2 0x19d449b82950966 0x1c0028983006a 0x21c204dc0d90abe) (w 0x36404d831f012a 0x2560428007000a 0x1b4a04dc58f02ad 0x26c0d9804d809a)) (q (w 0x38c439480670e22 0xa5425988a30b1e 0xca40608085126e 0x143c66b816f0646) (w 0x2f418f803512da 0x143c071800704ee 0xd433a896d0182 0x19c26c801880cf))) (q (q (w 0x21404a85e3129e 0x6600380051306 0xd3c2e0855b0025 0x92c427812908e6) (w 0x1c042800504ee 0x7a009c019132e 0x13bc0de8215077e 0x324c1998b81095a)) (q (w 0x285463f85670896 0x1d9c3b68a0f1386 0x163c438801306c2 0xa5425988a304ee) (w 0x644cb8937000e 0x4e01a896d0a1e 0x49c0b380f70521 0x79c085823300d6))))) (q (q (q (q (w 0x37c0a3813d07ca 0x156c00382770b82 0x11cc2e0855b017e 0x1413b8013063e) (w 0x265c0038355010a 0xccc43840138032 0xb1400fc00704ee 0x644cb80070026)) (q (w 0xb0406f83188027 0xa32009c0070026 0x4c4af401985e6 0x2c1a01ac007055e) (w 0x9dc298850f0032 0x660628675000e 0x26244b6850f044d 0x1c00282951306))) (q (q (w 0x24a033c035018a 0x10c0364093825a 0x1c13b839b0a3e 0x7c0494043825a) (w 0xda021c04306be 0x155a01bc00704ee 0x10a00fc007003e 0xd7c0924043806e)) (q (w 0xa2418981850466 0x1c13b82bb0086 0x2e0a021c495025a 0x213c17985fb162a) (w 0xe7c23180370b5e 0x10c771803782ce 0x2560428007003e 0x2a544198e1113f1)))) (q (q (q (w 0x206440f87031376 0xebc00d8079104a 0xbfc042858f00b2 0x1e606286750942) (w 0x24c09f8c2306bd 0xe8423c8ee30127 0x1e44a78095003e 0x260c49b867504ee)) (q (w 0x21c44c48007000a 0x1e601a80c500ce 0x24a01bc0370109 0xdc771804308f2) (w 0x1e42f1894f003e 0x19d4033898310e2 0x3140428007000a 0x60c366401f806a))) (q (q (w 0x181c2e48126806f 0x8cc035864501da 0xaec31781950452 0x10e003834f04ee) (w 0x19e26481191495 0x140f381950086 0x10e0038037069e 0x10c06d80671dc5)) (q (w 0xd3c0028871006e 0x265c00984e3000e 0x6c2064013803e 0x178c0a2823908e2) (w 0x4c4a78059075e 0x2142c7896d0a1e 0x144c18937018a 0x1601a8989000e)))))))) (q (q (q (q (q (q (q (w 0x14009c36910e1 0xabc003801f132e 0xf844af4005800e 0x1400382951232) (w 0x1600289188037 0x6c17e801912d9 0x660038005057a 0x265c50683a11dc5)) (q (w 0x9dc00282bd0032 0x1600382af000e 0x17408f80f10171 0x1e09480dd0116) (w 0xa3200cc15d0431 0x155c15c818906a6 0x6e1358277031e 0x283c671878f0389))) (q (q (w 0x2840258088803f 0x9e41464035814a 0x1f2c3278e8e8087 0x3422025cac30ace) (w 0xc3202ec0050af2 0x1f4332806798da 0xf94084805d0412 0x280c0c5888a80f3)) (q (w 0xe9c077810d07e6 0x1ac02e83fd020e 0x141f280610af2 0x13fc3058066810b) (w 0x43c3aa40678cca 0x5742bc805d010a 0x18403c8291037e 0x19c02ec6cd07ca)))) (q (q (q (w 0x39a03ccabd05e2 0x1be42b58361013a 0xc9c06989d30eca 0x19c03c828c810b) (w 0x10fa033cabd05e2 0xbc40338c8f02ba 0x1aac282850f132a 0xbe46f64079929e)) (q (w 0x2d8c1b08c7103f2 0x1dbc4cf89b513ba 0x1f543e587c90196 0x159c042864d0cfa) (w 0x2261938af71586 0x1741fe86650711 0xf940308dd70d9a 0xe94258872c80bb))) (q (q (w 0x262425387711306 0x2c0417a82f70cea 0x96002802512f2 0x9436680a90a49) (w 0x1aac2bc806b00ba 0x2c0417983e500c2 0x11fc011405d932a 0x135c1c484d107ea)) (q (w 0xba414883f30cca 0xf94030805d02ba 0x144ca8b0105e6 0x28d4121840680bb) (w 0xe9c50584210c36 0x1ac01286cd07fa 0x314c4c480330af2 0xbd417b8675064e))))) (q (q (q (q (w 0x144ca89011602 0x1f2c1218168804b 0x289a045cc7f16f2 0x76451a84070442) (w 0x174064808b08ea 0xbd4012815d0526 0x19d458082f305ee 0x1841938c53132a)) (q (w 0x213c04485330a52 0x1e44a783e50b32 0xcc480898912f2 0xe9a012c00512da) (w 0x15e403383fd0a46 0x1b341f28061191e 0x29ca02ec005157a 0x11142b6840d013a))) (q (q (w 0x28cc3a58701142a 0x9c4013816f150a 0x574174829107e6 0x94013c2f100ba) (w 0x166442780890a66 0xcc03c83e500c2 0x25b462989791312 0x253c48083270d56)) (q (w 0x31c46f74025800a 0x267c4ee8b6306c2 0x1f543e480cb0ede 0xc9c2b38045010a) (w 0x101c5dc85e8808b 0x11d463081d90ef6 0x2c0417b82f50116 0x14cc1938c530cea)))) (q (q (q (w 0x9c4ca405d808a 0x213c022853300ba 0x1e41f280610b32 0x25e44c48033004a) (w 0xc9c355896d18a6 0x96002894f1202 0x27745b183f906c1 0x32c2ef876f133e)) (q (w 0x141c54b87d50f92 0xe541938477186a 0x1162cb884e804f 0xf9455e8593004e) (w 0x9e00283dd12f2 0x75c58782110c45 0x1be417d89b513ba 0x2a8c30181f30df6))) (q (q (w 0x1fec401836106ba 0x316c0108d0d0eba 0x14344ca80270a66 0xc9c4bc89890a1e) (w 0x31f46484027800a 0x33cc2068a351546 0xd840f98675016a 0x176193802106ba)) (q (w 0x177c4cf8ae305ad 0x90c49287d50eb6 0x1140f9847710ee 0x1744ca8abd0b26) (w 0xf94010836106ba 0xcc013804b0a66 0x24041938c531312 0x144bc839507ba)))))) (q (q (q (q (q (w 0xf64438896d004a 0x8648c800512da 0xad4035827b0aad 0x9ac13b80df07ca) (w 0x143c131402581c2 0xf640128870804f 0x257c002802112da 0x358413483728043)) (q (w 0x1ac0ae82928097 0x32418c405d897e 0x1e60c6831680cf 0xf64438825f02e9) (w 0x86002802112da 0x24444bd8327004d 0xa140104027800a 0x20ac34784228113))) (q (q (w 0x277400f408b95de 0x39141f3800c803f 0x20b44e18a950fd2 0x142c28981c51056) (w 0xe9419383950b0e 0xb32049c6750bbe 0xbdc1f487290df6 0xe5458082f305ea)) (q (w 0x4140fa40938126 0x1ce094806b00e6 0x1404ac3d90111 0x211402982a68137) (w 0x174467b85c4813b 0x15c4f98b950806 0x4a41f284dd0932 0x2a142fd81488143)))) (q (q (q (w 0xa440f282710c86 0x195c0e640a585d2 0x292054c6751506 0x1e240a880a905e6) (w 0x2844a28059072a 0xec30d80e9013a 0x25942f08969124e 0x5e4487803b864e)) (q (w 0x26c4b382c111ee 0x1404480210006 0x296178843e8143 0x32426b86650521) (w 0x2a6422824b0a4e 0x1cc06e814101f5 0x2a40948487011e 0xf9405183a9014a))) (q (q (w 0xe543c4830702a2 0xdbc4a2800900b2 0x25bc1788acb094a 0xb0447b81790142) (w 0xc4b385e10d56 0x26c48789650042 0xea039c0050112 0xc04d896702f2)) (q (w 0xee00280890042 0xe543c481510525 0xbc4565894500b2 0xc4b3803b12de) (w 0x22404d89650042 0xc7c00f403b800a 0x134c1a286fb0df2 0x844b4892701be))))) (q (q (q (q (w 0x144b2808900b2 0x224184896e8113 0xec47b8ca3128a 0x26c487802100e6) (w 0x15d201dc09b10d2 0x21a4010803b08a2 0x2544aa40218136 0x25e2010c0050042)) (q (w 0x113465a403b800a 0x15ac1268deb0976 0x7cc10d89d313aa 0x17cc19382e5010a) (w 0x14c44c4891914f2 0x8406782950066 0x9ac0c48dc480e7 0x64771801a810b))) (q (q (w 0x2654480826b04ee 0x3014598401b80e6 0x9ac13b83930d1a 0x9dc218800504aa) (w 0x6c480887104d6 0xb200dc28500e6 0x1ec43c68813052e 0x14742c384a11356)) (q (w 0x33c4e680271226 0x19d434680210a62 0x23ec3ab8226804f 0x27ea016c68d11fa) (w 0x14c4250850f00ce 0x1ce062802080cf 0x38c2044c2070449 0xb4c4fd82630996)))) (q (q (q (w 0x26244bc84a10a1e 0x14c40398919126e 0x6e002801b0042 0x19a04ac4b30051) (w 0x273401680678582 0x8404a80030042 0x745c7402d8036 0xa341c9831302d6)) (q (w 0x14160827706ce 0x9c03388ec803b 0xc0168d871236 0x6b200dc0210036) (w 0x10c22c40278a1e 0x21c4155812b0676 0x1cc0138901057a 0x46c00d83550042))) (q (q (w 0x35740b5401b8036 0x29f421c82a4804f 0x8406789bf13ba 0x12dc4d4402d864e) (w 0xd1415b831f02de 0x298416082770192 0x391c6f4406793ba 0x3144b489271522)) (q (w 0x6c4b280210942 0x358c6d54073800a 0x33c06286750942 0x5fc29d409b8042) (w 0x26c1398073082e 0x1d9440c87a309ea 0xb44b5832705fe 0x259c2c3811b121e))))))) (q (q (q (q (q (q (w 0x1284067896d0006 0x6c062867512ca 0xd9a016c0050042 0x23dc4b682c10826) (w 0xc4a039c01b005a 0xa3424c855701f2 0x39c02988450726 0x2514434852900b6)) (q (w 0x105c03380151356 0x25a449389bb13ba 0x23dc2c382c104ee 0x84062890f005a) (w 0xc4b380730bc2 0x1400d896512da 0x16e4198df0805b 0x1d9437c8cf3047e))) (q (q (w 0x243c03981fb005a 0x19d44b28969124e 0x1400d8021018a 0x6e00d896d0236) (w 0x1400d80c312ad 0x144bd80010043 0x29dc1e0842a805b 0xf946d4801100d6)) (q (w 0x2fc424a84d9025a 0x2ac01c4011800a 0x128405b82ff128e 0x25d4495801b064e) (w 0x25e400189730cea 0x86002802d0042 0x25e401082af11f1 0x1a44884021800a)))) (q (q (q (w 0x144bc801b0042 0x1a4454082108043 0x19e038801a805b 0x1e007800700d5) (w 0x4e415582590aa5 0x21c2007c26904be 0x157c31a8d750a2e 0x157c31a80910036)) (q (w 0x2b443840698036 0x11b466140738036 0x142c2898e65038a 0xa54019801b0abe) (w 0x31c455f4091864e 0x20ac3b382f50e5a 0xbdc0aa85430e8a 0x31ec38980911602))) (q (q (w 0xcc4278a1f0da6 0x253c1ca8989052a 0x152400340918196 0x7c37c400787ca) (w 0x213c0488d970df6 0xcc00d855f000e 0x1cc4a78989052a 0x1a40108871064e)) (q (w 0x1f8c17982d48123 0x4440818b010f5a 0x19d400d855f03f6 0x26e1ca82950066) (w 0x267c4e184f50455 0x286418882b0ede 0xd540e589890135 0x1cc4a78091052a))))) (q (q (q (q (w 0x1fa048c02100d2 0x133427b409b8552 0x14540d440a3941e 0x28c3c187e707d6) (w 0x141404384470906 0x6841bb81ed0136 0x262434680c90196 0xe5417e813300b2)) (q (w 0x1428d82ab129e 0x2c8c44380a28137 0x15fc1f585050892 0x1bfc2348a0f0f0e) (w 0x16407387e50df6 0x253c099809b072a 0x19c2a488711312 0x6c03980911232))) (q (q (w 0x6a033c0690042 0x2502033c0671aea 0x1ce28586750116 0x4b42a484d90b65) (w 0x1bc03d806a8117 0xc4c2ac807f0212 0x24dc0398983173a 0x7ec00d812d04ee)) (q (w 0x144c282894f0cea 0x1e0c00f878080df 0x157c03789f71d22 0x253c1ca89370036) (w 0x26200fc5130a16 0x1ac223831307fe 0xfc64b8a35032e 0xca41918cd7024a)))) (q (q (q (w 0x142c289801f063e 0x9dc49b85490a0a 0x7ec09683e501be 0x6c0458675004a) (w 0x6641fd8396803f 0x1194043807e80df 0xbcc037884f09d6 0x246449b854903fe)) (q (w 0x253c012812d07c2 0x1be00d89010116 0x1ac18981630ab1 0x335c01f8c97032e) (w 0x22c00f806f063e 0x228c1f2812d004a 0x6c06f82770a92 0x21c448083e11232))) (q (q (w 0x1a400d80671aea 0x17944a7401f8042 0x13a007c00f0106 0x33cc55f8a07059a) (w 0x389201fc76f0e06 0x32640e2804f8bfa 0xfc3d688251062 0x1c480884f064e)) (q (w 0x253c2f28395004a 0x3c48c85490022 0x1a433a801b0abe 0x24dc4c4801f0042) (w 0x1e00d8d7510e2 0x31c01c80931285 0xe944ad89230abe 0xabc47a80210cea)))))) (q (q (q (q (q (w 0x1254031400f8036 0x3c486401189be 0x84008802f00e2 0x1c4af856100d2) (w 0x3e00388670036 0x177c2f080391285 0x1c4af8561001e 0x30aa003c0210036)) (q (w 0x277453e82a511fe 0x16fc615400f937e 0x26fc4ee8a7d054a 0x1ce4163824c8023) (w 0x33646b2875306b6 0x20643d187d91c8a 0x161c1d280110eca 0x19d419380cf0042))) (q (q (w 0x25ac29a85370942 0x1541c0401f800e 0x25ac29a85371856 0x3c40c804f0eca) (w 0x262449b801f1306 0x9ac48080cf064e 0x265433a825f1232 0x8400384b304fa)) (q (w 0x340be86d4804b 0x20c4415899f054a 0x3914027840d004a 0x7c4c1800f1032) (w 0x26244b585370a6a 0x19d419380cf126e 0x12cc13e89950042 0x240412f8919000e)))) (q (q (q (w 0x16d427d400d84d6 0x267c17540258b6e 0x393c5e288311bd2 0x2064722804f004a) (w 0xc9c06785870022 0x25ac25080210cea 0x2a8c2f44011800e 0x13c3c8840d0ef6)) (q (w 0x260c00788190df2 0x25ac29b85350022 0x9f44ca8675001a 0x240448c80cf064e) (w 0x12cc010826b04be 0x3649b8989000e 0x6c2af827d0c69 0x4400f40258966))) (q (q (w 0x32445508cb68023 0x25ac6b28abf003f 0x3c40c804f0eca 0x262449b80111306) (w 0x9433a80cf064e 0x93201cc021000e 0x19d41ad82c7003e 0x1ce41938007019e)) (q (w 0x13c72287530072 0x260c00787651032 0x25ac29b85350022 0x262401080cf064e) (w 0x1c0128675126e 0xa3c0ae8ee2801f 0x6477140118526 0x9dc0088313010a))))) (q (q (q (q (w 0x56410182928023 0x3c48080110aae 0x2462006c00d10e2 0x3600d800d00e2) (w 0x4040b5850910fd 0x352459280ed0406 0x14043812d175e 0x7941898042801f)) (q (w 0x186c6d9800f04b6 0xea4727884f0a52 0x1254050839712d6 0x19d4438813b0852) (w 0xc9c0e5827d132a 0x34259801b06aa 0x1c48080cf1312 0x8241e5806c801f))) (q (q (w 0x260c1238581010e 0x9c40b781790c36 0x20bc15082a50d72 0x26ac3dc8ad3133e) (w 0x5c4ca8675019e 0x46155801b0266 0xa943a28ecf17a9 0x33c2f08adb02f2)) (q (w 0x18a458640198942 0x10f404380191306 0x4429485351ae2 0x24044c4800d000e) (w 0x840078919002e 0x46002801b092a 0x3bc00280270521 0xddc22c826504f2)))) (q (q (q (w 0x1d1200fc2ab0266 0x8ac1d583b10146 0xe5444e81c10a0a 0x253c27285e500b2) (w 0xc7c0f6801103de 0x342598021003e 0x265448080cf1312 0x3c48c8133002e)) (q (w 0x21c400384a10036 0x26a47218b2e801f 0x1b544dd89dd06f6 0xd8406687650ece) (w 0x19d4250824b072e 0x1c0c02d4011818a 0x26a4577883105ea 0x5e06286750112))) (q (q (w 0x2c9477183751a91 0xd2c07c401f87fe 0x7d477140258626 0xc42ab85650c6e) (w 0x9400f8087011e 0x4442780170a52 0x21c409689371312 0x6c24a85d51232)) (q (w 0x1344e880e6803f 0x1bec41986d2804b 0x132c0128de906f6 0x7ec19483231c62) (w 0x8400380c50cea 0x15ec3cd84ae804b 0x126c2f2805913ca 0x14dc29a894f09ca))))))))) (q (q (q (q (q (q (q (w 0x5c00f884f0a52 0x7ec09680250022 0x314250867510e2 0x24dc00785d51232) (w 0x6c2af800d1312 0x3600384b30042 0x11c6dc400f850a 0x2540034011800a)) (q (w 0x8bc6594017801a 0x103c1ed843b1416 0x5c346801f81e6 0x12cc35584df092a) (w 0x6c0068003000e 0x442464017800a 0x14d400c40118372 0xc4a4894b12d6))) (q (q (w 0x1c010800f001a 0x279404f4019864e 0xf5c5f285350852 0x6458983c712d6) (w 0xcc00780030042 0x3400b80110cea 0x6600d80070966 0x245c4f282ff1d99)) (q (w 0x23cc47d84a1002a 0x4433a801911fa 0x12cc010801b002e 0x3c0068003000e) (w 0x125400f40118066 0x6c00186ab09be 0x11442d24017800a 0x3c0018b131226)))) (q (q (q (w 0x12cc0008017014e 0x204003800d0022 0xabc006801b0022 0xe1c02e4007801a) (w 0x3e1408996801b 0x12b2008c007036d 0x265200bc0bb04a6 0x4003895f001e)) (q (w 0xedc0084001932a 0x322c39687250da6 0xd72007c5871386 0x4200cc2f50642) (w 0x3c39287cb0f0a 0x64287858707c6 0x57403e8022801f 0xe3c1fe85790a8a))) (q (q (w 0x11bc5c084e91932 0x28542b38c7f08d2 0x1f9c3f68a0f0f1e 0x4600380610a1e) (w 0xff2007ca07001d 0x378c1c782f917b2 0x11a45c086771932 0x322c2b38c7f0f0a)) (q (w 0x283c4e1878f142a 0x161c00787670eda 0x3e00383dd0a1e 0x2e0464c85951c55) (w 0x1c3c789c3141e 0x7e192869c8037 0x159c63f846f0035 0x3ab438187d50037))))) (q (q (q (q (w 0x1cb428786d318f6 0x281c00c801f0e52 0x12c463d8eac8043 0x1cb439480210df6) (w 0x665038019003e 0x1d9c3b68a150035 0x213c008800f0032 0xcc1f2859900c2)) (q (w 0x2404287895f1312 0x3522007c03b0002 0xc144b64011802e 0x1c4af8997001e) (w 0x11dc022400f90e2 0x253c1f28593124a 0x139c1ca850f0166 0x177c4af89970b62))) (q (q (w 0x42af803b129e 0x5e4388007001e 0x190433985fb0059 0x24282862d012e) (w 0x117c28d80e508a6 0x257c00085470076 0x25b44cb800f129e 0x3e4388007002e)) (q (w 0x1ec44e184111b6d 0x3441dc81af097a 0x5e28784a10b0e 0x55401a842d0b45) (w 0x1f543e586f3136a 0x1c3c2fe840b08ea 0x32840b88a350dda 0x6619282f706ae)))) (q (q (q (w 0x6400b8287154d 0x83c6658587183a 0x143c3df852f019e 0xd1c00840178942) (w 0x32ec09481c306a2 0x1efc2948017109e 0x265c4c480330a1e 0x240400788710942)) (q (w 0x46003803b0002 0x1c0028237132d 0x444b6854f025a 0x12cc000868d10e2) (w 0x6003800f132e 0x33c0008015129d 0x601d800f1202 0x9ac13b834d0565))) (q (q (w 0x461898292801f 0x44cb826b05b9 0x444384017800e 0x9ac007801702ba) (w 0x60038001132e 0xc4c14681bf0521 0x33a403c8da50cc6 0x8ec0f0400f8c4e)) (q (w 0x45430784d509a2 0xdf403d8d010426 0x57418984ad07e6 0x156c10f81a716ea) (w 0x189c242800f09ce 0x265c4af80011306 0x1f22007c871000e 0x3072008c7d511de)))))) (q (q (q (q (q (w 0x70c212884f063e 0x183c6b383c30012 0x4463f84690c8a 0x157c271898907ba) (w 0x33c259802b10e2 0x265c4c186270942 0x1032008c007000a 0x143c05a8b230262)) (q (w 0x12b41f98010802f 0x265c31381a716ea 0x5c4a7852910e2 0x332c28787bf0a5e) (w 0x12cc01584a1019e 0x26244bc8901001e 0x1400089830066 0x3d44c1400f800e))) (q (q (w 0x3c4b689970002 0x6444c1400f800e 0x1c000800f132e 0x144354001850a) (w 0x460038996801f 0x9a418e834306e5 0x440008919129e 0xcd41718372802f)) (q (w 0x246400882690686 0x118402540198002 0xf7450f84ec8037 0x140038979019e) (w 0x107402e4021825e 0x22340f182e302b2 0x6c4ca80211306 0xcdc134801912be)))) (q (q (q (w 0x448c890104be 0x5c00280330022 0x5c176800c802f 0x4008891904be) (w 0x15c01e4001850a 0x92c293400d8932 0xc6c51a40178002 0x83c205801f140e)) (q (w 0x1c043b680cf1996 0x115a00cc7030faa 0x4a4251803d18ca 0x7e00189968037) (w 0x140008b1307b1 0x8e25983d88043 0x41ec801913e9 0x844c34019800a))) (q (q (w 0x860038971120a 0x400283d912d9 0x27842208b24804b 0x341402b81de804f) (w 0x1eb43dc80ed03b6 0x31fc57680ff08d2 0x138c1078529109e 0x21c43df801901fa)) (q (w 0x314250850f019e 0x24644a780250966 0x24044b689371312 0xc4a015c0010022) (w 0x9e03b8027171e 0x1eb452c882301ad 0x9406281db0a1e 0x2464480802b072a))))) (q (q (q (q (w 0x25b44bc89371312 0xf8a015c0050002 0xbd40ee821d0de2 0x14c1258b831ad2) (w 0x1c000850f05a6 0x3b406a811c805b 0x34094800b04ae 0x3482005c001069e)) (q (w 0x1da44e18aad1916 0x14c125802d0ece 0x260c005884f0063 0xb4c14a89371312) (w 0x406289790a1e 0x2854198400b800a 0x6ec06687211652 0xbd40ee821d002e))) (q (q (w 0x14c1258b831ad2 0xd60038001018a 0x9e0068129004d 0x2854419829906f1) (w 0xe63b4876d0d9e 0x1084013884f006a 0x189c38f82cf0012 0xa5449b89890016)) (q (w 0x3144bc850f05a6 0x14000834f006e 0x12b46fc82908017 0xbcc17a81dd042a) (w 0xb4c14a8b831ad2 0x9c42782770a1e 0x189c38f82cf0012 0xd3c00585e11306)))) (q (q (q (w 0xac4388989006e 0x94062897912da 0x40088919129e 0x108401c8005000e) (w 0x189c167871f0012 0xd3c00585e11306 0x24dc4bc898910e2 0x944a7802b1232)) (q (w 0x14000801112da 0x14420483788017 0x283c3c387cb1bfe 0x3140ed80b50f52) (w 0xe5449b8989004a 0x25b400589790bca 0x21c2005c0050002 0x444a7800b060a))) (q (q (w 0xd61a8800c8057 0xe5c42781370a9e 0x253c06788710286 0x4c000890112be) (w 0x4448c800b0056 0x146c5b480088027 0x2c2a3845b08be 0xae43880050022)) (q (w 0x33c1cb8455109d 0xf7400589190286 0x2404009802b12be 0x2c1b480010022) (w 0x2005c8710022 0x1c0bb80050046 0xf644a240138016 0x1e22015c0050002))))))) (q (q (q (q (q (q (w 0x24024860f0082 0x128c03a8d1d0036 0x10640e180010252 0xfc404e4009866a) (w 0x21a40a983b30012 0x17940bc8789060e 0x25a44b388f7072a 0xc1ec805912ca)) (q (w 0x12cc565802b0066 0x262ad80050002 0x2413b82c10355 0x243a004c0130016) (w 0x400280090046 0xa2004c00b1aea 0x25f42f0893f00be 0x258c0058003130e))) (q (q (w 0x1400080070012 0xb437e84d28027 0x1784004802900a6 0x6e000800b0582) (w 0x72011c00710e9 0x214c24c80230252 0x254c00989050036 0x258c4b88e6d122e)) (q (w 0xc4c8897d130e 0x1c000800b0012 0x2bc4b94013800a 0xc4ba896512ae) (w 0x400580090052 0x17c1ec401b800a 0x3200ec0050002 0x1d4011c12913c2)))) (q (q (q (w 0x5c0328419108a 0xa400e8955019e 0xcc00d85e10012 0x5e40058013055e) (w 0x4a401a402b8002 0x21142458026805b 0x33c01580170d4a 0x5e400e895510d2)) (q (w 0x6c00480290bc2 0x2c00982af0066 0xb4436401b8002 0x643df88490a52) (w 0xf5c2b08be50a72 0x1a34001801b12ce 0xabc01980090052 0xc200cc00b0026))) (q (q (w 0x6e00082d30bc2 0xb840c3802310b9 0x1264133864b0b36 0x12b442e401d800a) (w 0x1264267801d0c5e 0x23ec3ab801b107a 0x6447e88f911ee 0x1a3400182af0066)) (q (w 0x2c00980090052 0x2468b4013800a 0x902009c0130016 0x1be40ea88090ba6) (w 0x33c25089f500a6 0x3ae41a840198002 0x318c24c800d004e 0x5e442f8019107e))))) (q (q (q (q (w 0x245415788ed0dbe 0x242c2c385e1123a 0xa4346851d122e 0x2c00189131222) (w 0x40098009121a 0xba006c007000a 0x2c00489571616 0x4e0028001001a)) (q (w 0x25cc5898b0b128d 0x4c006800b0006 0x2a00dc001000a 0x117200ec00d1616) (w 0x48c2a780650a36 0x219442081370936 0x744a980cf002e 0xb9c2f08179001a))) (q (q (w 0x400380130036 0xa41ca8222802f 0xa5401980090942 0x5c06783d70036) (w 0x6e00080130016 0x5c00d801d1291 0x3a00bc00b0006 0x3447c897d06d2)) (q (w 0x3e0038005002e 0xb0400a83af05a1 0x24144a9888904ee 0x6e00280070002) (w 0x26d41b181a51d4d 0x1e2c3c1868f0ede 0x1645798307176e 0xa448b83af072a)))) (q (q (q (w 0x161c2f0800b0012 0x8e0008013001e 0x8c479834f0689 0x3c00e801b0192) (w 0x8e0058013002e 0x3400b801d0b51 0x6c011801510ca 0x5c005800f003a)) (q (w 0x167c47d400f8026 0xc00b800f130e 0x3e003800d0016 0x2444173801d1215) (w 0x243400580031226 0x4e0028009001e 0x12ac5d680151215 0x243400988ed0582))) (q (q (w 0x3c48e89111226 0x2c0018009001a 0xd54004c007000a 0x257c6a180248017) (w 0x9d2006c0090236 0x3084136819f134e 0x6442781350686 0x265c0bc85b1052a)) (q (w 0x17840d780c51312 0x3401d85870942 0x1c00080090236 0x4e47798996801b) (w 0x265a007c0070012 0x4e00480070236 0x3400982c31305 0x25c2006c0090236)))))) (q (q (q (w 0x1c4b183d909e2 0x4e00280010012 0xa544a9801f0041 0x3af200ac007001a) (w 0x143c1c282ab08ee 0x16406284a110e2 0x25b401283950bca 0x54006803b129e)) (q (w 0xb2200bc0010012 0x2400a80170256 0x138425983d910d2 0x1400680170326) (w 0x42002c0090002 0x5643880090a7e 0x399455d8469001d 0x21c41d583b11652))) (q (q (w 0x257c27284a10382 0x179402c8395002a 0xec217894f1312 0x1400682950066) (w 0x4a005c00b0002 0x2c001800d0a22 0x2c04680070002 0x52a000c009000a)) (q (w 0x9dc5ef833d05da 0x240088901057a 0x21c400482ab0002 0x408d80088003) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h10 h12 h15 h16 h28 h42 h44 h58 h59 h64 h79 h106 h116 h120 h122 h123 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u9 := (R u42 (R u12 (R u10 Z463 10) 12) 42)
  have u14 := (R u42 (R u12 (R u10 Z472 10) 12) 42)
  have u2 := (R u42 (R u12 (R u10 Z474 10) 12) 42)
  have u26 := (R u42 (R u12 (R u10 Z475 10) 12) 42)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755836 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z3823,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,(R u21 Z1085 21),(R Z1869 u116 116),(R Z2776 u56 56)⟩,⟨⟨(R Z296 u69 69),Z3986,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1280 121),Z2044,(R u121 Z3137 121)⟩,⟨⟨(R Z719 u74 74),(R Z4062 u60 60),(R Z719 u74 74),(R Z719 u74 74)⟩,Z1530,(R u101 Z2322 101),Z3437⟩,⟨⟨Z956,Z4149,Z956,Z956⟩,(R u37 (R u1 Z1672 1) 37),(R Z2486 u128 128),Z3652⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),Z1905,(R Z2827 u56 56)⟩,⟨⟨(R Z377 u16 16),Z4006,(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1364 u28 28) u59 59),(R u57 (R u42 Z2067 42) 57),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u79 Z773 79),Z4080,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1554,Z2371,Z3514⟩,⟨Z988,Z1757,(R Z2565 u58 58),Z3696⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3906,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1188,(R u101 Z1940 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4025,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1424,Z2197,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4102,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1588,Z2411,Z3560⟩,⟨Z1018,Z1796,(R Z2615 u59 59),Z3752⟩⟩,⟨⟨⟨Z177,(R Z3947 u14 14),Z177,Z177⟩,(R u120 Z1221 120),(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨⟨Z558,(R Z4043 u26 26),Z558,Z558⟩,Z1470,(R (R Z2271 u76 76) u106 106),Z3339⟩,⟨⟨Z925,Z4131,Z925,Z925⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2437,Z3610⟩,⟨(R u85 Z1061 85),Z1821,Z2651,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1107 85),(R u37 Z1879 37),(R u120 Z2792 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3991,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1325,Z2048,(R u121 Z3150 121)⟩,⟨⟨(R Z723 u74 74),Z4066,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1537,Z2332,Z3446⟩,⟨⟨Z967,(R Z4156 u60 60),Z967,Z967⟩,(R u101 (R u65 Z1698 65) 101),Z2511,Z3658⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),(R u37 Z1910 37),(R u120 Z2838 120)⟩,⟨⟨Z388,(R Z4012 u60 60),Z388,Z388⟩,Z1369,(R u121 Z2106 121),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u79 Z805 79),Z4086,(R u79 Z805 79),(R u79 Z805 79)⟩,Z1562,Z2382,Z3521⟩,⟨Z993,Z1765,(R (R Z2589 u116 116) u122 122),Z3712⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,Z1196,(R u37 Z1959 37),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z512,Z4029,Z512,Z512⟩,Z1433,Z2205,Z3318⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4107,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u79 Z1595 79),(R u79 Z2415 79),Z3577⟩,⟨(R Z1037 u116 116),Z1800,(R Z2619 u59 59),Z3758⟩⟩,⟨⟨⟨Z186,(R Z3952 u14 14),Z186,Z186⟩,(R u120 Z1226 120),Z2011,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R (R (R (R Z639 u5 5) u9 9) u14 14) u15 15),(R Z4048 u26 26),(R (R (R (R Z639 u5 5) u9 9) u14 14) u15 15),(R (R (R (R Z639 u5 5) u9 9) u14 14) u15 15)⟩,(R u85 Z1487 85),Z2276,Z3375⟩,⟨⟨Z930,Z4135,Z930,Z930⟩,Z1637,(R (R Z2459 u16 16) u64 64),Z3616⟩,⟨(R u85 Z1066 85),(R Z1840 u44 44),(R (R Z2672 u56 56) u60 60),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1112 85),(R u101 Z1890 101),Z2796⟩,⟨⟨Z336,Z3997,Z336,Z336⟩,(R (R Z1339 u74 74) u122 122),Z2052,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z755 79),Z4071,(R u79 Z755 79),(R u79 Z755 79)⟩,Z1541,Z2343,Z3491⟩,⟨⟨Z971,Z4160,Z971,Z971⟩,(R u42 Z1723 42),Z2547,Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),Z1931,(R u120 Z2842 120)⟩,⟨⟨Z400,Z4016,Z400,Z400⟩,Z1384,(R (R (R u42 Z2138 42) u44 44) u58 58),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z812 79),Z4090,(R u79 Z812 79),(R u79 Z812 79)⟩,(R Z1579 u15 15),Z2388,Z3536⟩,⟨Z1008,Z1774,Z2594,Z3718⟩⟩,⟨⟨⟨Z151,Z3916,Z151,Z151⟩,Z1213,(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨⟨Z532,(R Z4034 u26 26),Z532,Z532⟩,(R Z1445 u76 76),(R Z2219 u123 123),Z3323⟩,⟨⟨Z883,Z4112,Z883,Z883⟩,(R u79 Z1599 79),Z2420,Z3591⟩,⟨(R Z1041 u116 116),Z1810,Z2636,Z3762⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u14 14),(R (R Z3958 u14 14) u60 60),(R (R (R Z272 u2 2) u5 5) u14 14),(R (R (R Z272 u2 2) u5 5) u14 14)⟩,Z1235,Z2022,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R u79 Z648 79),Z4052,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1496,Z2299,Z3397⟩,⟨⟨Z941,Z4140,Z941,Z941⟩,Z1653,Z2466,Z3620⟩,⟨(R u21 Z1077 21),Z1845,(R u37 (R u21 Z2720 21) 37),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1131 21),(R u101 Z1895 101),Z2804⟩,⟨⟨(R Z349 u69 69),Z4001,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1353,(R u120 Z2056 120),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z765 79),(R Z4076 u60 60),(R u79 Z765 79),(R u79 Z765 79)⟩,Z1545,Z2359,Z3508⟩,⟨⟨Z982,Z4167,Z982,Z982⟩,(R Z1735 u2 2),Z2557,Z3672⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3900,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),(R u101 Z1936 101),Z2852⟩,⟨⟨Z404,Z4020,Z404,Z404⟩,(R Z1392 u123 123),(R (R Z2191 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨⟨Z819,(R Z4098 u60 60),Z819,Z819⟩,Z1584,(R Z2404 u15 15),Z3550⟩,⟨(R Z1013 u28 28),Z1785,Z2604,Z3724⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z3943 u14 14),(R u12 Z161 12),(R u12 Z161 12)⟩,(R u120 Z1217 120),(R u101 Z1987 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z554,(R Z4038 u26 26),Z554,Z554⟩,(R u21 Z1452 21),Z2254,Z3331⟩,⟨⟨Z920,Z4126,Z920,Z920⟩,(R (R Z1627 u16 16) u28 28),(R u79 Z2426 79),Z3601⟩,⟨(R u21 Z1052 21),Z1815,(R (R Z2644 u116 116) u123 123),Z3775⟩⟩,⟨⟨⟨Z289,Z3982,Z289,Z289⟩,(R u121 Z1268 121),(R Z2034 u56 56),(R u57 Z3112 57)⟩,⟨⟨Z705,Z4057,Z705,Z705⟩,(R (R Z1521 u14 14) u26 26),(R u101 Z2311 101),Z3432⟩,⟨⟨Z945,(R Z4145 u60 60),Z945,Z945⟩,(R Z1657 u128 128),(R Z2482 u128 128),Z3644⟩,⟨(R u21 Z1081 21),(R Z1865 u116 116),(R u101 (R u85 Z2746 85) 101),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R Z1870 u116 116),(R Z2777 u56 56)⟩,⟨⟨(R Z298 u69 69),Z3987,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1282,(R u120 Z2045 120),(R u121 Z3138 121)⟩,⟨⟨(R Z720 u74 74),Z4063,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1532,Z2325,Z3439⟩,⟨⟨Z957,(R Z4151 u60 60),Z957,Z957⟩,(R u37 (R u1 Z1677 1) 37),(R Z2487 u128 128),Z3653⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3878,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1143 21),(R u37 Z1906 37),(R Z2829 u56 56)⟩,⟨⟨(R Z378 u16 16),Z4007,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1365 u28 28) u59 59),(R u57 (R u42 Z2070 42) 57),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u79 Z774 79),Z4083,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1557,Z2375,Z3515⟩,⟨Z989,(R Z1760 u106 106),(R Z2566 u58 58),Z3707⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1190,(R u101 Z1941 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4026,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1427,Z2198,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4104,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u79 Z1589 79),(R u79 Z2412 79),Z3572⟩,⟨Z1020,Z1797,(R Z2616 u59 59),Z3754⟩⟩,⟨⟨⟨Z179,(R Z3948 u14 14),Z179,Z179⟩,Z1222,(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨⟨(R Z562 u76 76),(R Z4044 u26 26),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u85 Z1475 85),(R (R Z2272 u76 76) u106 106),Z3341⟩,⟨⟨Z926,Z4132,Z926,Z926⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨(R u85 Z1062 85),Z1825,Z2657,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1108 85),(R u37 Z1880 37),(R u120 Z2793 120)⟩,⟨⟨(R u79 Z331 79),Z3992,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1336 u122 122),(R u120 Z2049 120),Z3155⟩,⟨⟨(R u79 Z751 79),Z4067,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1538,(R u42 Z2335 42),Z3447⟩,⟨⟨Z968,(R Z4157 u60 60),Z968,Z968⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3660⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1157 85),(R u37 Z1911 37),(R u120 Z2839 120)⟩,⟨⟨Z392,Z4013,Z392,Z392⟩,Z1372,(R u121 Z2109 121),Z3211⟩,⟨⟨(R u79 Z806 79),Z4087,(R u79 Z806 79),(R u79 Z806 79)⟩,Z1566,Z2383,Z3522⟩,⟨Z995,Z1770,(R (R Z2591 u116 116) u122 122),Z3713⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3912,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1199,(R u37 Z1960 37),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R u12 Z520 12),(R Z4031 u60 60),(R u12 Z520 12),(R u12 Z520 12)⟩,Z1435,Z2211,Z3319⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4108,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u79 Z1596 79),Z2416,Z3578⟩,⟨(R Z1038 u116 116),Z1801,(R Z2620 u59 59),Z3759⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z3953 u14 14),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u120 Z1227 120),Z2016,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15),(R Z4049 u26 26),(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15),(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15)⟩,(R u85 Z1488 85),(R u37 Z2278 37),Z3385⟩,⟨⟨Z932,Z4136,Z932,Z932⟩,Z1638,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3617⟩,⟨(R u85 Z1068 85),(R Z1842 u44 44),(R u37 (R u21 Z2710 21) 37),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1128,(R u101 Z1891 101),Z2797⟩,⟨⟨(R u79 Z343 79),Z3998,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1340 u74 74) u122 122),(R u120 Z2053 120),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z756 79),Z4072,(R u79 Z756 79),(R u79 Z756 79)⟩,Z1542,(R u42 Z2346 42),Z3495⟩,⟨⟨Z972,Z4161,Z972,Z972⟩,Z1724,Z2551,Z3666⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3896 u14 14),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1167 85),(R u101 Z1932 101),Z2849⟩,⟨⟨Z401,(R Z4017 u26 26),Z401,Z401⟩,(R Z1389 u123 123),Z2170,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z813 79),Z4091,(R u79 Z813 79),(R u79 Z813 79)⟩,Z1580,Z2390,Z3545⟩,⟨(R Z1010 u28 28),Z1775,Z2598,Z3719⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3917,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1214,(R u37 Z1972 37),(R u57 Z2926 57)⟩,⟨⟨(R (R Z538 u9 9) u15 15),(R Z4035 u26 26),(R (R Z538 u9 9) u15 15),(R (R Z538 u9 9) u15 15)⟩,(R Z1446 u76 76),(R Z2220 u123 123),Z3325⟩,⟨⟨Z896,Z4113,Z896,Z896⟩,Z1601,(R u79 Z2421 79),Z3593⟩,⟨(R u21 Z1044 21),Z1811,Z2639,Z3763⟩⟩,⟨⟨⟨Z284,(R Z3959 u14 14),Z284,Z284⟩,(R u57 Z1248 57),Z2024,Z3105⟩,⟨⟨Z651,Z4053,Z651,Z651⟩,Z1500,(R u101 Z2304 101),Z3399⟩,⟨⟨Z942,Z4141,Z942,Z942⟩,(R Z1654 u128 128),Z2472,Z3632⟩,⟨(R u21 Z1078 21),Z1846,(R u101 (R u85 Z2736 85) 101),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),(R u101 Z1896 101),Z2806⟩,⟨⟨Z353,Z4002,Z353,Z353⟩,Z1355,(R u120 Z2057 120),Z3192⟩,⟨⟨(R u79 Z767 79),Z4077,(R u79 Z767 79),(R u79 Z767 79)⟩,Z1546,Z2365,Z3509⟩,⟨Z983,Z1750,Z2560,Z3689⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3901 u26 26),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1180,(R u101 Z1937 101),Z2858⟩,⟨⟨Z405,Z4021,Z405,Z405⟩,(R Z1393 u123 123),(R (R Z2193 u44 44) u59 59),Z3251⟩,⟨⟨Z823,Z4099,Z823,Z823⟩,(R u79 Z1585 79),(R Z2406 u15 15),Z3551⟩,⟨(R Z1014 u28 28),Z1787,Z2606,Z3733⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z3944 u14 14) u26 26),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u120 Z1218 120),(R u101 Z1988 101),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z555 79),(R Z4040 u26 26),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u21 Z1456 21),Z2255,Z3333⟩,⟨⟨Z922,Z4127,Z922,Z922⟩,(R (R Z1628 u28 28) u64 64),(R u79 Z2427 79),Z3602⟩,⟨(R u21 Z1057 21),Z1817,(R (R Z2645 u116 116) u123 123),Z3776⟩⟩,⟨⟨⟨Z290,(R Z3983 u26 26),Z290,Z290⟩,(R u121 Z1271 121),(R Z2035 u56 56),(R u57 Z3117 57)⟩,⟨⟨Z706,Z4058,Z706,Z706⟩,(R (R Z1525 u14 14) u26 26),(R u101 Z2313 101),Z3433⟩,⟨⟨Z946,Z4146,Z946,Z946⟩,(R Z1658 u128 128),Z2483,Z3645⟩,⟨(R u21 Z1082 21),Z1866,Z2753,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),(R u37 Z1873 37),(R u120 Z2790 120)⟩,⟨⟨Z300,Z3988,Z300,Z300⟩,Z1315,Z2046,(R u121 Z3143 121)⟩,⟨⟨Z721,Z4064,Z721,Z721⟩,Z1533,Z2329,Z3441⟩,⟨⟨Z959,Z4152,Z959,Z959⟩,(R u37 (R u1 Z1678 1) 37),Z2488,Z3654⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,(R u21 Z1144 21),(R u37 Z1907 37),(R Z2830 u56 56)⟩,⟨⟨(R Z379 u16 16),Z4008,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1366 u28 28) u59 59),(R u57 Z2076 57),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u79 Z775 79),Z4084,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1558,(R Z2376 u106 106),Z3517⟩,⟨Z990,(R Z1762 u106 106),(R Z2567 u58 58),Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1193,Z1957,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u65 Z450 65),Z4027,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1429,Z2201,(R Z3263 u123 123)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4105,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u79 Z1591 79),Z2413,Z3574⟩,⟨Z1023,Z1798,Z2617,Z3756⟩⟩,⟨⟨⟨Z180,(R Z3949 u14 14),Z180,Z180⟩,(R u120 Z1223 120),(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨⟨(R u12 (R u10 Z567 10) 12),(R Z4045 u26 26),(R u12 (R u10 Z567 10) 12),(R u12 (R u10 Z567 10) 12)⟩,(R u85 Z1482 85),(R (R Z2273 u76 76) u106 106),Z3351⟩,⟨⟨Z927,Z4133,Z927,Z927⟩,Z1633,(R (R Z2457 u16 16) u44 44),Z3614⟩,⟨(R u85 Z1064 85),Z1830,Z2663,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1109 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2794 120)⟩,⟨⟨(R u79 Z334 79),Z3993,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1337 u74 74) u122 122),Z2050,Z3158⟩,⟨⟨(R u79 Z752 79),Z4069,(R u79 Z752 79),(R u79 Z752 79)⟩,Z1539,(R u42 Z2340 42),Z3449⟩,⟨⟨Z969,Z4158,Z969,Z969⟩,(R u101 (R u65 Z1704 65) 101),Z2537,Z3661⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1158 85),(R u37 Z1912 37),(R u120 Z2840 120)⟩,⟨⟨Z395,Z4014,Z395,Z395⟩,Z1375,(R Z2112 u106 106),Z3227⟩,⟨⟨(R u79 Z807 79),Z4088,(R u79 Z807 79),(R u79 Z807 79)⟩,Z1571,Z2385,Z3524⟩,⟨Z996,Z1771,(R Z2592 u122 122),Z3715⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3913,(R u12 Z149 12),(R u12 Z149 12)⟩,(R Z1205 u56 56),(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨(R u12 Z521 12),Z4032,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1438,Z2214,Z3321⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4109,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1597,(R u79 Z2417 79),Z3579⟩,⟨(R Z1039 u116 116),Z1808,Z2632,Z3760⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3954 u14 14),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u120 Z1228 120),Z2018,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u79 Z645 79),Z4050,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u85 Z1490 85),(R u37 Z2287 37),Z3388⟩,⟨⟨Z934,(R Z4138 u60 60),Z934,Z934⟩,Z1643,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3618⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z1843 u44 44),(R u37 (R u21 Z2716 21) 37),Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1129,(R u101 Z1892 101),Z2798⟩,⟨⟨(R u79 Z344 79),Z3999,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1341,(R u120 Z2054 120),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z762 79),Z4073,(R u79 Z762 79),(R u79 Z762 79)⟩,Z1543,(R Z2353 u14 14),Z3496⟩,⟨⟨Z979,(R Z4165 u60 60),Z979,Z979⟩,(R u42 Z1726 42),Z2553,Z3668⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3898,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),(R u101 Z1933 101),Z2850⟩,⟨⟨Z402,Z4018,Z402,Z402⟩,(R Z1390 u123 123),Z2181,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z817,Z4093,Z817,Z817⟩,(R u79 Z1582 79),Z2394,Z3546⟩,⟨(R Z1011 u28 28),Z1782,Z2600,Z3721⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z3941 u14 14),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u120 Z1215 120),(R u101 Z1985 101),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z550 79),(R Z4036 u26 26),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1447,(R Z2221 u123 123),Z3327⟩,⟨⟨(R (R Z904 u2 2) u26 26),Z4124,(R (R Z904 u2 2) u26 26),(R (R Z904 u2 2) u26 26)⟩,Z1606,(R u79 Z2424 79),Z3596⟩,⟨(R u21 Z1046 21),Z1813,(R (R Z2641 u116 116) u123 123),Z3764⟩⟩,⟨⟨⟨Z287,(R Z3960 u14 14),Z287,Z287⟩,(R (R Z1256 u9 9) u26 26),Z2026,(R u57 Z3106 57)⟩,⟨⟨(R Z669 u69 69),Z4055,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1504,(R u101 Z2307 101),Z3425⟩,⟨⟨Z943,Z4142,Z943,Z943⟩,(R Z1655 u128 128),Z2474,Z3635⟩,⟨(R u21 Z1079 21),Z1849,(R u101 (R u85 Z2742 85) 101),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),(R u101 Z1898 101),Z2823⟩,⟨⟨Z372,Z4003,Z372,Z372⟩,Z1358,Z2059,Z3193⟩,⟨⟨(R u79 Z771 79),Z4078,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1550,Z2369,Z3510⟩,⟨Z985,Z1751,(R Z2562 u58 58),Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R u101 Z1938 101),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z443 65),Z4022,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1421,(R (R Z2194 u44 44) u59 59),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z829 u76 76),Z4100,(R Z829 u76 76),(R Z829 u76 76)⟩,Z1586,(R Z2408 u15 15),Z3557⟩,⟨(R Z1015 u28 28),Z1788,Z2607,Z3735⟩⟩,⟨⟨⟨Z173,(R Z3945 u14 14),Z173,Z173⟩,Z1219,(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z556 79),(R Z4041 u26 26),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u21 Z1458 21),Z2257,Z3335⟩,⟨⟨Z923,Z4128,Z923,Z923⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u79 Z2428 79),Z3603⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1818,(R Z2646 u123 123),Z3778⟩⟩,⟨⟨⟨Z291,(R Z3984 u26 26),Z291,Z291⟩,(R u121 Z1274 121),Z2042,(R u57 Z3118 57)⟩,⟨⟨Z717,Z4059,Z717,Z717⟩,Z1527,(R u101 Z2316 101),Z3434⟩,⟨⟨Z953,Z4147,Z953,Z953⟩,Z1659,(R Z2484 u128 128),Z3649⟩,⟨(R u21 Z1083 21),(R Z1867 u116 116),Z2770,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1106 85),(R u37 Z1875 37),(R u120 Z2791 120)⟩,⟨⟨Z306,Z3989,Z306,Z306⟩,Z1316,(R u120 Z2047 120),(R u121 Z3144 121)⟩,⟨⟨(R Z722 u74 74),Z4065,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1536,(R u42 Z2330 42),Z3445⟩,⟨⟨Z962,Z4153,Z962,Z962⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3656⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1154,(R u37 Z1908 37),(R u120 Z2837 120)⟩,⟨⟨Z383,(R Z4011 u60 60),Z383,Z383⟩,(R Z1367 u59 59),(R u121 Z2102 121),(R Z3209 u122 122)⟩,⟨⟨(R u79 Z776 79),Z4085,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1560,(R Z2377 u106 106),Z3519⟩,⟨Z992,(R Z1763 u106 106),(R (R Z2588 u116 116) u122 122),Z3710⟩⟩,⟨⟨⟨Z139,Z3910,Z139,Z139⟩,Z1194,Z1958,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z455 u74 74),Z4028,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1431,Z2203,Z3317⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4106,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1592,Z2414,Z3575⟩,⟨Z1026,Z1799,(R Z2618 u59 59),Z3757⟩⟩,⟨⟨⟨Z183,(R Z3951 u14 14),Z183,Z183⟩,(R u120 Z1224 120),Z2009,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z4047 u26 26) u60 60),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,(R u85 Z1484 85),(R (R Z2275 u76 76) u106 106),Z3372⟩,⟨⟨Z929,Z4134,Z929,Z929⟩,Z1634,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3615⟩,⟨(R u85 Z1065 85),(R Z1839 u44 44),(R (R Z2668 u56 56) u60 60),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),(R u101 Z1889 101),(R u120 Z2795 120)⟩,⟨⟨(R u79 Z335 79),Z3994,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1338 u74 74) u122 122),(R u120 Z2051 120),Z3178⟩,⟨⟨(R u79 Z754 79),Z4070,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1540,(R u42 Z2341 42),Z3488⟩,⟨⟨Z970,Z4159,Z970,Z970⟩,Z1712,Z2541,Z3663⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1159 85),(R u37 Z1913 37),(R u120 Z2841 120)⟩,⟨⟨Z396,Z4015,Z396,Z396⟩,Z1378,(R u42 (R u10 Z2135 10) 42),Z3231⟩,⟨⟨(R u79 Z811 79),Z4089,(R u79 Z811 79),(R u79 Z811 79)⟩,(R Z1577 u15 15),Z2387,Z3525⟩,⟨Z999,Z1773,(R (R Z2593 u116 116) u122 122),Z3716⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z3915 u60 60),(R u12 Z150 12),(R u12 Z150 12)⟩,(R Z1206 u56 56),(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨⟨(R u12 Z522 12),Z4033,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1441 u76 76),(R Z2217 u123 123),Z3322⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4111 u60 60),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u79 Z1598 79),(R u79 Z2418 79),Z3589⟩,⟨(R Z1040 u116 116),Z1809,Z2633,Z3761⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z3955 u14 14),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1229,Z2020,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u79 Z647 79),Z4051,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u85 Z1493 85),(R u37 Z2290 37),Z3394⟩,⟨⟨Z936,Z4139,Z936,Z936⟩,Z1646,Z2462,Z3619⟩,⟨Z1076,(R Z1844 u44 44),(R u37 (R u21 Z2719 21) 37),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1130 21),(R u101 Z1894 101),Z2799⟩,⟨⟨(R u79 Z346 79),Z4000,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1352,Z2055,(R Z3183 u58 58)⟩,⟨⟨(R u79 Z764 79),Z4074,(R u79 Z764 79),(R u79 Z764 79)⟩,Z1544,Z2358,Z3505⟩,⟨⟨Z980,(R Z4166 u60 60),Z980,Z980⟩,(R u42 Z1729 42),Z2554,Z3670⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3899,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1169 85),(R u101 Z1934 101),Z2851⟩,⟨⟨Z403,Z4019,Z403,Z403⟩,(R Z1391 u123 123),Z2188,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z818,(R Z4097 u60 60),Z818,Z818⟩,Z1583,Z2399,Z3547⟩,⟨Z1012,Z1784,Z2601,Z3722⟩⟩,⟨⟨⟨Z160,(R Z3942 u14 14),Z160,Z160⟩,Z1216,(R u101 Z1986 101),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z551 79),(R Z4037 u26 26),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u21 Z1449 21),(R Z2222 u123 123),Z3328⟩,⟨⟨(R (R Z908 u2 2) u26 26),Z4125,(R (R Z908 u2 2) u26 26),(R (R Z908 u2 2) u26 26)⟩,Z1608,Z2425,Z3598⟩,⟨(R u21 Z1050 21),Z1814,(R (R Z2642 u116 116) u123 123),Z3774⟩⟩,⟨⟨⟨Z288,Z3981,Z288,Z288⟩,(R u121 Z1265 121),Z2029,(R u57 Z3111 57)⟩,⟨⟨Z700,Z4056,Z700,Z700⟩,Z1515,(R u101 Z2310 101),Z3427⟩,⟨⟨Z944,Z4143,Z944,Z944⟩,(R Z1656 u128 128),Z2479,Z3639⟩,⟨(R u21 Z1080 21),Z1855,(R u101 (R u85 Z2745 85) 101),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1141 21),(R u101 (R Z1904 u69 69) 101),Z2824⟩,⟨⟨(R Z374 u16 16),Z4004,(R Z374 u16 16),(R Z374 u16 16)⟩,(R (R Z1363 u28 28) u59 59),Z2064,Z3204⟩,⟨⟨(R u79 Z772 79),Z4079,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1553,Z2370,Z3512⟩,⟨Z986,Z1754,(R Z2563 u58 58),Z3691⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3903,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1187,(R u101 Z1939 101),(R u120 Z2889 120)⟩,⟨⟨(R u65 Z446 65),Z4024,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1422,(R (R Z2195 u44 44) u59 59),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z830,Z4101,Z830,Z830⟩,(R u79 Z1587 79),Z2409,Z3559⟩,⟨Z1017,Z1791,Z2613,Z3746⟩⟩,⟨⟨⟨Z174,(R Z3946 u14 14),Z174,Z174⟩,Z1220,(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z557 79),(R Z4042 u26 26),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u21 Z1462 21),Z2266,Z3337⟩,⟨⟨Z924,(R Z4130 u60 60),Z924,Z924⟩,(R (R Z1630 u16 16) u64 64),Z2435,Z3608⟩,⟨(R u85 Z1060 85),Z1819,Z2650,Z3780⟩⟩,⟨⟨⟨Z293,Z3985,Z293,Z293⟩,(R u121 Z1277 121),(R u120 Z2043 120),(R u121 Z3132 121)⟩,⟨⟨(R Z718 u74 74),Z4060,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1529,(R u101 Z2320 101),Z3436⟩,⟨⟨Z954,Z4148,Z954,Z954⟩,(R u37 (R u1 Z1666 1) 37),(R Z2485 u128 128),Z3651⟩,⟨(R u21 Z1084 21),(R Z1868 u116 116),Z2771,Z3820⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
