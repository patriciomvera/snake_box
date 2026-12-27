import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2754804 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159664394326) (lf 57349) (lf 57349)) (lf 4228243471) (lf 51132995624981) (lf 3326217)) (node (lf 9731956871) (lf 4228341787) (lf 105181121517887267174711324) (lf 3195211)) (node (lf 1270064576834265106) (lf 869298094524989600) (lf 486445941139456068) (lf 11274616860)) (node (lf 127005338443943) (lf 1679437) (lf 15906513073) (lf 13423247412))) (node (node (node (lf 4630585349) (lf 15301697636) (lf 4630585349) (lf 4630585349)) (lf 35737416572945) (lf 999917878962077846) (lf 3326235)) (node (lf 1812111379) (lf 35738221912093) (lf 69825364451415) (lf 3178845)) (node (lf 2214830097) (lf 125908377215173) (lf 495453140528185382) (lf 11275624488)) (node (lf 468400752277356552) (lf 15906611405) (lf 2040021) (lf 123158187999296))) (node (node (node (lf 4764803079) (lf 138555109113976) (lf 4764803079) (lf 4764803079)) (lf 3959857203) (lf 1117012018962530504) (lf 3178801)) (node (lf 3557007381) (lf 1564735) (lf 14967070935) (lf 3178861)) (node (lf 303139) (lf 127007083520135) (lf 1941739) (lf 15301640227)) (node (lf 10994736881380318609442) (lf 16040730831) (lf 68727732019293) (lf 15301640259))) (node (node (lf 2751537157) (lf 4161159190) (lf 68725718605909) (lf 3309887)) (node (lf 712727) (lf 1581121) (lf 123710025113761) (lf 98965710602256)) (node (lf 88255274378863047984037892) (lf 630851) (lf 1957999) (lf 11274838056)) (node (lf 12685025453) (lf 123709085556937) (lf 17114710238) (lf 15302459492)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772336214) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 46734747664404) (lf 3260685)) (node (lf 1187857) (lf 12819325083) (lf 139103053766869) (lf 3342667)) (node (lf 33537319477269) (lf 680003) (lf 129757741613220) (lf 1597468)) (node (lf 1035923583015338118) (lf 6241755205) (lf 130857723101360) (lf 125356405981236))) (node (node (node (lf 4630683653) (lf 139653278580836) (lf 4630683653) (lf 4630683653)) (lf 11879702697) (lf 122060220711062) (lf 3227941)) (node (lf 3422740499) (lf 68723570810925) (lf 12913288357932668993614) (lf 3342685)) (node (lf 53328528777233) (lf 8412634141899923931268) (lf 130857387475110) (lf 12886237248)) (node (lf 101716705222793) (lf 5436465223) (lf 2072757) (lf 15772155968))) (node (node (lf 4764917767) (lf 1482805) (lf 8255152219) (lf 3309873)) (node (lf 5704687637) (lf 8523358271) (lf 17114587351) (lf 3162479)) (node (lf 1351843) (lf 8486466157489704943750) (lf 68726792429613) (lf 876579)) (node (lf 1433763) (lf 8781650092566125265038) (lf 68727664771132) (lf 876611))) (node (node (lf 110512261111943) (lf 136902151184565) (lf 68725987057749) (lf 3195205)) (node (lf 14429642887) (lf 35738221944865) (lf 1013431976714698912) (lf 116557896908816)) (node (lf 125906229469349) (lf 745551) (lf 13503584176538450182190) (lf 117659019165736)) (node (lf 15906218149) (lf 15101206729) (lf 140203706269886) (lf 16644636792)))) (node (node (node (node (lf 1335431) (lf 125359358771296) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 1761367) (lf 3326223)) (node (lf 2951695233922430500872) (lf 35738222026781) (lf 139103053717709) (lf 3260753)) (node (lf 51129237020685) (lf 1613893) (lf 61029808365639) (lf 15033171996)) (node (lf 57727112241189) (lf 6241755149) (lf 1007699) (lf 136351522422836))) (node (node (node (lf 10000343173) (lf 138553901154406) (lf 10000343173) (lf 10000343173)) (lf 11879686313) (lf 123709622509769) (lf 3309863)) (node (lf 10403111059) (lf 95509714830349899919622172) (lf 15101321435) (lf 3293535)) (node (lf 6510092321) (lf 56630687883271) (lf 57731273498665) (lf 1638435)) (node (lf 828759099802173576) (lf 7449731143) (lf 2039929) (lf 1638467))) (node (node (lf 11208417415) (lf 29140413874196) (lf 6376087579) (lf 3244349)) (node (lf 46732801122309) (lf 11732696719620923932718) (lf 53332690051105) (lf 3309935)) (node (lf 55528357437477) (lf 119311039013001) (lf 13429788191944845393964) (lf 16643981347)) (node (lf 3288703013) (lf 1513254010252525584) (lf 2089087) (lf 16644595832))) (node (node (lf 24740957921293) (lf 136352328261812) (lf 68725987057693) (lf 3342661)) (node (lf 2214764553) (lf 35738289045536) (lf 106993846205060452603936802) (lf 126453501706256)) (node (lf 56628003282983) (lf 1695949) (lf 16040911055) (lf 11275165736)) (node (lf 1433647) (lf 8265082710607389065360) (lf 3227907) (lf 123159530176596)))) (node (node (node (node (lf 873787397950718084) (lf 136354475212896) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941189333009) (lf 47834259308566) (lf 3277077)) (node (lf 7674638256168252850316) (lf 68723570860061) (lf 69825498701915) (lf 3227987)) (node (lf 3394471143134332092428) (lf 11953940561512599404548) (lf 495453140528414790) (lf 1925148)) (node (lf 216195324652584968) (lf 15906513101) (lf 679987) (lf 13087801408))) (node (node (node (lf 13221601413) (lf 16912449643) (lf 13221601413) (lf 13221601413)) (lf 12953460905) (lf 136904298930389) (lf 3244331)) (node (lf 5704425491) (lf 106115557138605) (lf 140202833862863) (lf 3228003)) (node (lf 15100813457) (lf 118211393167559) (lf 893035) (lf 14362001443)) (node (lf 385059) (lf 7449731087) (lf 8389615675) (lf 14362001475))) (node (node (lf 1140924423) (lf 4228276247) (lf 1810525) (lf 3162431)) (node (lf 188435) (lf 140200686117039) (lf 53332622934048) (lf 3219847)) (node (lf 55528894341157) (lf 972888033719779464) (lf 16980484301) (lf 17046683683)) (node (lf 4094009381) (lf 114912858284177) (lf 69827176546366) (lf 17047249022))) (node (node (lf 9887797121271134789636) (lf 4228358203) (lf 68725718491165) (lf 3260743)) (node (lf 2147647496) (lf 869299194305118384) (lf 55531981545509) (lf 138548129792016)) (node (lf 3154436103) (lf 1794255) (lf 140203773452495) (lf 139649252048936)) (node (lf 7449485359) (lf 6107619411) (lf 3326211) (lf 15772319828))))) (node (node (node (node (node (lf 155653) (lf 125358687682646) (lf 155653) (lf 155653)) (lf 7449600047) (lf 51132995510293) (lf 3178765)) (node (lf 11745239183) (lf 8254906427) (lf 105181121531399715324264476) (lf 3244363)) (node (lf 14698373275) (lf 1597507) (lf 486445941139456036) (lf 12080021532)) (node (lf 127004935774343) (lf 5436448837) (lf 15973843152) (lf 116560312827956))) (node (node (node (lf 1409392645) (lf 15772450916) (lf 1409392645) (lf 1409392645)) (lf 11215908654132681343016) (lf 122060287959190) (lf 3293473)) (node (lf 3422724115) (lf 68723839311917) (lf 69825364418639) (lf 3244381)) (node (lf 4362346525) (lf 117111478853765) (lf 131407143297191) (lf 12080021539)) (node (lf 101716705222823) (lf 14832738445) (lf 2039989) (lf 125357211287616))) (node (node (node (lf 1543626759) (lf 139654620758136) (lf 1543626759) (lf 1543626759)) (lf 3557187603) (lf 1794139) (lf 3211569)) (node (lf 5704491029) (lf 4362592315) (lf 17114587355) (lf 3195245)) (node (lf 319523) (lf 127008023109831) (lf 1958123) (lf 15302156388)) (node (lf 1433773) (lf 14966972615) (lf 68726792364093) (lf 15302418532))) (node (node (lf 2751602697) (lf 3355754518) (lf 51133398294557) (lf 3326271)) (node (lf 5838659603) (lf 35738356260913) (lf 1013431976714764496) (lf 9664225296)) (node (lf 88255274414894044026257412) (lf 745549) (lf 69826438291535) (lf 13087604776)) (node (lf 11879686285) (lf 14027432137) (lf 17114710206) (lf 15436677222)))) (node (node (node (node (lf 1106053) (lf 136353804124246) (lf 1106053) (lf 1106053)) (lf 16040468655) (lf 50583239688212) (lf 3162383)) (node (lf 44533509398537) (lf 104466222637210) (lf 123709890928845) (lf 3178833)) (node (lf 51129505521685) (lf 811075) (lf 1892455) (lf 1638428)) (node (lf 1384489) (lf 7315497029) (lf 15973613744) (lf 126455917625396))) (node (node (node (lf 4630814725) (lf 15435915366) (lf 4630814725) (lf 4630814725)) (lf 106114751783057) (lf 123709622509781) (lf 3309861)) (node (lf 5570224147) (lf 68723570810909) (lf 12913288357382577635406) (lf 3162463)) (node (lf 53330676293661) (lf 8412670172895966150788) (lf 15503769766) (lf 548899)) (node (lf 828759099802173604) (lf 6376005711) (lf 1876181) (lf 136352327729216))) (node (node (lf 4765048839) (lf 33538661720085) (lf 6241869851) (lf 3326257)) (node (lf 29139004465157) (lf 69823350956079) (lf 17114587343) (lf 3211631)) (node (lf 1368227) (lf 114912455614661) (lf 59930162339885) (lf 1925155)) (node (lf 1925295) (lf 1712209) (lf 563017030879117372) (lf 1925187))) (node (node (lf 110512261111941) (lf 136901614280873) (lf 53332555767837) (lf 3227973)) (node (lf 2214780949) (lf 35738289143856) (lf 1013431976446263456) (lf 117657408552976)) (node (lf 8412526040113556504708) (lf 876623) (lf 13503516619794991923246) (lf 123156577386536)) (node (lf 15906349229) (lf 123709085524113) (lf 3162371) (lf 16913072252)))) (node (node (node (node (lf 1597575) (lf 126458870415456) (lf 1597575) (lf 1597575)) (lf 8781505959783715618958) (lf 52232641372183) (lf 3178773)) (node (lf 2951695242168969052168) (lf 68723839311931) (lf 1135028616763703500) (lf 3293521)) (node (lf 2213753419977885646860) (lf 55531042086981) (lf 61029808365607) (lf 15301640220)) (node (lf 26940786663433) (lf 3984911095072614285324) (lf 1007667) (lf 138550545711156))) (node (node (node (lf 11074084997) (lf 139653412798566) (lf 11074084997) (lf 11074084997)) (lf 106114751766673) (lf 136904298930391) (lf 3326247)) (node (lf 1220629) (lf 95509714816837451367415836) (lf 123710025162959) (lf 3318163)) (node (lf 53330676293649) (lf 12027664488512300269574) (lf 66527500754985) (lf 1638563)) (node (lf 828759099802157192) (lf 5302181903) (lf 16711876792) (lf 1638595))) (node (node (lf 13355901063) (lf 32988905898004) (lf 4501428942933745877018) (lf 3277117)) (node (lf 83418980840616371454885892) (lf 12953575611) (lf 53332689952801) (lf 3342703)) (node (lf 29139809902597) (lf 972891882211819716) (lf 16980484325) (lf 16644333688)) (node (lf 4094042157) (lf 1513262256791076880) (lf 69827243532351) (lf 16912449603))) (node (node (lf 42333143965709) (lf 136351858458792) (lf 68725718556749) (lf 3162439)) (node (lf 2147663892) (lf 35738154827808) (lf 1876069) (lf 9664552976)) (node (lf 2751782919) (lf 1679555) (lf 16040911023) (lf 15771959336)) (node (lf 3288719399) (lf 5839167571) (lf 3252619) (lf 125358553464916)))) (node (node (node (node (lf 872488965) (lf 138553498501216) (lf 872488965) (lf 872488965)) (lf 35737416622097) (lf 51682885550102) (lf 3195163)) (node (lf 7674638256168252850312) (lf 35738221977645) (lf 53332690001999) (lf 3277139)) (node (lf 10805797015) (lf 117111747322053) (lf 495453140528414758) (lf 16643981340)) (node (lf 468400752277372964) (lf 14832738501) (lf 67076786634802) (lf 13423345728))) (node (node (node (lf 13221798021) (lf 16913358972) (lf 13221798021) (lf 13221798021)) (lf 11879653521) (lf 136903762026697) (lf 3260715)) (node (lf 46731190509587) (lf 139101174472885) (lf 15101321423) (lf 3342691)) (node (lf 15101075617) (lf 127007486189767) (lf 909419) (lf 14362632278)) (node (lf 483375) (lf 4058707078566841466894) (lf 8523833435) (lf 14362894422))) (node (node (lf 22541129293831) (lf 3422871575) (lf 53332555817045) (lf 3211583)) (node (lf 5838659603) (lf 17114341567) (lf 53332622835744) (lf 9663905808)) (node (lf 55528357404677) (lf 972891882211819656) (lf 16980484269) (lf 17046986878)) (node (lf 7315234853) (lf 15101206735) (lf 69827176415294) (lf 14228717652))) (node (node (lf 112161729912964) (lf 4094124083) (lf 105180088500219139439820828) (lf 3293511)) (node (lf 1270046982634954770) (lf 869299194305118368) (lf 59930430971973) (lf 139647641436176)) (node (lf 6912598055) (lf 1925327) (lf 140203773452463) (lf 105565196386356)) (node (lf 4228243495) (lf 5839151123) (lf 3350935) (lf 136353669906516))))) (node (node (node (node (node (lf 286725) (lf 126458199326806) (lf 286725) (lf 286725)) (lf 4058562945784431820814) (lf 50583239802948) (lf 3195149)) (node (lf 13892722831) (lf 4501284810151336230938) (lf 123709890978005) (lf 3260747)) (node (lf 33537319477275) (lf 565315) (lf 468429893160960036) (lf 12885426204)) (node (lf 783718705347707014) (lf 6241787981) (lf 15973843120) (lf 117659824472116))) (node (node (node (lf 2483134469) (lf 136354743648356) (lf 2483134469) (lf 2483134469)) (lf 11215841098488869093392) (lf 118761685827734) (lf 3326241)) (node (lf 5570207763) (lf 68723839311901) (lf 12913153249393756520526) (lf 3277149)) (node (lf 6509830173) (lf 117111747289221) (lf 15973802182) (lf 12080930868)) (node (lf 101716168335497) (lf 15906480269) (lf 2072805) (lf 126456722931776))) (node (node (node (lf 2617368583) (lf 139654889193596) (lf 2617368583) (lf 2617368583)) (lf 483379) (lf 6376104027) (lf 3244337)) (node (lf 3556941829) (lf 69823350956091) (lf 140202699579599) (lf 3309933)) (node (lf 417827) (lf 7896134315035445444742) (lf 1941613) (lf 15435874339)) (node (lf 1417379) (lf 16040714439) (lf 68727664902236) (lf 15435874371))) (node (node (lf 9740061023700435124228) (lf 4161060886) (lf 68725718605853) (lf 3350935)) (node (lf 5838659591) (lf 35738356260897) (lf 8302034753247350751392) (lf 13087408144)) (node (lf 95119098552453) (lf 876621) (lf 69826438291503) (lf 13423149096)) (node (lf 15906250925) (lf 15101206733) (lf 17114579134) (lf 1638507)))) (node (node (node (node (lf 1335429) (lf 138552827412566) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 14832804037) (lf 3211535)) (node (lf 1771031555610981269512) (lf 1548349) (lf 139103322218709) (lf 3211601)) (node (lf 51131384602653) (lf 1614019) (lf 61029942616135) (lf 14227767324)) (node (lf 26940786663461) (lf 5167947789) (lf 15839396016) (lf 12080472116))) (node (node (node (lf 2508919334607006007301) (lf 15772467302) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12953460911) (lf 119311441764553) (lf 3326245)) (node (lf 3025491222364862709779) (lf 68723570745373) (lf 123710025195735) (lf 3211615)) (node (lf 4362346513) (lf 1630279) (lf 130857387475110) (lf 1335363)) (node (lf 792726454291169416) (lf 7449747535) (lf 1876149) (lf 138551351017536))) (node (node (lf 11208302727) (lf 32988906012708) (lf 6376087635) (lf 3178813)) (node (lf 46731190509573) (lf 8523341883) (lf 1843297) (lf 3244399)) (node (lf 1351717) (lf 119311039013063) (lf 13429788191944845590572) (lf 1335403)) (node (lf 1053944579064430754) (lf 53331750412305) (lf 68726725247036) (lf 1597547))) (node (node (lf 110512261177481) (lf 136902151184553) (lf 68725987057741) (lf 3260741)) (node (lf 1543675913) (lf 35738289143840) (lf 1013430876934635680) (lf 123154966773776)) (node (lf 1368103) (lf 745539) (lf 13503584176538449985582) (lf 125355600674856)) (node (lf 15906218125) (lf 14027399313) (lf 3187075) (lf 17047289982)))) (node (node (node (node (lf 1335443) (lf 15033262176) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 51682885648454) (lf 3195157)) (node (lf 114909770817673) (lf 33539064504349) (lf 1826911) (lf 3342673)) (node (lf 3394345040695296950284) (lf 55531042021381) (lf 56631493189671) (lf 15435874332)) (node (lf 26940786647049) (lf 14027432133) (lf 811091) (lf 139650057355316))) (node (node (node (lf 13221568645) (lf 16643981419) (lf 13221568645) (lf 13221568645)) (lf 12953460909) (lf 136903762043081) (lf 3162411)) (node (lf 1946329107) (lf 106115557187765) (lf 140202833862871) (lf 3342687)) (node (lf 10625756967207516209168) (lf 12027736546106338197510) (lf 66527500738601) (lf 14227767331)) (node (lf 385069) (lf 7449862223) (lf 8523849851) (lf 14227767363))) (node (node (lf 13356032135) (lf 846777897163456660) (lf 14967087323) (lf 3309885)) (node (lf 98966046916740) (lf 140200686117051) (lf 53332555735073) (lf 3252619)) (node (lf 55528894308389) (lf 7969930299079227113608) (lf 15906676941) (lf 16912449571)) (node (lf 3288702989) (lf 123709085573321) (lf 69826438225983) (lf 16913031292))) (node (node (lf 9887797121270329483268) (lf 136352328261800) (lf 51132995575837) (lf 3211591)) (node (lf 1476558856) (lf 106115691389089) (lf 59930162520133) (lf 15771762704)) (node (lf 6912548903) (lf 1925325) (lf 17114718415) (lf 136350717116456)) (node (lf 4228259887) (lf 6107603027) (lf 3260675) (lf 126458065109076)))) (node (node (node (node (lf 1409359877) (lf 139653010145376) (lf 1409359877) (lf 1409359877)) (lf 35737416605737) (lf 122610110881991) (lf 3244315)) (node (lf 1204243) (lf 35738221977629) (lf 69825498701911) (lf 3293523)) (node (lf 12819112087) (lf 125907840344261) (lf 4058752127208773959718) (lf 16912449564)) (node (lf 468396903785332744) (lf 15906480325) (lf 2072825) (lf 116561118134336))) (node (node (node (lf 1543577607) (lf 17046683755) (lf 1543577607) (lf 1543577607)) (lf 12953460881) (lf 136904298930377) (lf 3309867)) (node (lf 46732801122323) (lf 139101174472877) (lf 17114603743) (lf 3211625)) (node (lf 123708011454609) (lf 127008023060679) (lf 876643) (lf 15033172003)) (node (lf 876591) (lf 14027448519) (lf 8523833403) (lf 15033172035))) (node (node (lf 2751537159) (lf 4228177943) (lf 68725987057755) (lf 3244351)) (node (lf 188423) (lf 17114325179) (lf 53332488618016) (lf 10939924496)) (node (lf 55528894275589) (lf 972891882211803272) (lf 15906480301) (lf 98967321215016)) (node (lf 7315365933) (lf 123709085573265) (lf 69826371108926) (lf 14362935382))) (node (node (lf 1215997189231337478) (lf 8254890043) (lf 105181121531399715726983196) (lf 3342663)) (node (lf 1270064574820999186) (lf 869299194305052832) (lf 57731139018789) (lf 286748)) (node (lf 6912532487) (lf 1794243) (lf 9372022478413690945710) (lf 12080144436)) (node (lf 3154436111) (lf 102157552558725185994768402) (lf 3178761) (lf 138552693194836))))) (node (node (node (node (node (lf 286727) (lf 14362173526) (lf 286727) (lf 286727)) (lf 11879702695) (lf 50583239802900) (lf 3244301)) (node (lf 13892706439) (lf 12819341499) (lf 139103322218715) (lf 3293515)) (node (lf 51131384569883) (lf 581699) (lf 486445941139210276) (lf 548892)) (node (lf 1035920284480454790) (lf 7315529805) (lf 130857723101360) (lf 123157382692916))) (node (node (node (lf 2483200005) (lf 138553766936676) (lf 2483200005) (lf 2483200005)) (lf 11215908654132681342992) (lf 999917878962077846) (lf 3178789)) (node (lf 1812127763) (lf 33538661785629) (lf 12913288357932669026382) (lf 3293533)) (node (lf 35736342732817) (lf 7822338331541218279556) (lf 15973802150) (lf 12885426211)) (node (lf 101716168319113) (lf 1695823) (lf 2072789) (lf 12885778496))) (node (node (lf 2617434119) (lf 417811) (lf 6241869907) (lf 3260721)) (node (lf 5704425477) (lf 4362592303) (lf 14967038159) (lf 3342701)) (node (lf 811043) (lf 8486430125394151096454) (lf 68726792429645) (lf 15436374118)) (node (lf 1925293) (lf 16040845519) (lf 68727664902204) (lf 15436636262))) (node (node (lf 110510650499207) (lf 106115288703145) (lf 53332555767885) (lf 3178821)) (node (lf 14429642899) (lf 35738356162593) (lf 1013431976714764448) (lf 13422952464)) (node (lf 125905692598437) (lf 647235) (lf 69826438094895) (lf 116559507521576)) (node (lf 12684992677) (lf 123709085556881) (lf 140203706269886) (lf 1925320)))) (node (node (node (node (lf 1597573) (lf 139652339056726) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 990910679573102740) (lf 3244303)) (node (lf 2951623176328392572936) (lf 35738222026805) (lf 139103322218701) (lf 3244369)) (node (lf 33537050976269) (lf 1630403) (lf 57731273252903) (lf 14362001436)) (node (lf 22542605918217) (lf 7315628109) (lf 1007715) (lf 15772057652))) (node (node (node (lf 9463472261) (lf 136354877866086) (lf 9463472261) (lf 9463472261)) (lf 11879702673) (lf 136903762043093) (lf 3211559)) (node (lf 10134659219) (lf 95507501207548606221221916) (lf 140202833862875) (lf 3244383)) (node (lf 6509830161) (lf 56630687948871) (lf 66527500755045) (lf 1597603)) (node (lf 828755251310133384) (lf 6375989319) (lf 1745077) (lf 139650862661696))) (node (node (lf 13355786375) (lf 32988906012692) (lf 8255168603) (lf 3195197)) (node (lf 46732801187861) (lf 8523341871) (lf 53332690051153) (lf 3285391)) (node (lf 29140078370853) (lf 114912455598217) (lf 13429720636300764741676) (lf 1925283)) (node (lf 1417261) (lf 53331750395921) (lf 139104060407996) (lf 16643981379))) (node (node (lf 900799099506311300) (lf 105565532881064) (lf 53332555702301) (lf 3293509)) (node (lf 2214780937) (lf 292768064666468384) (lf 6913040483) (lf 125353990062096)) (node (lf 3154452519) (lf 12175328519692063703106) (lf 17114718439) (lf 126455112319016)) (node (lf 8707709976289488437388) (lf 15101206673) (lf 3195139) (lf 117661971955796)))) (node (node (node (node (lf 1597587) (lf 15772418144) (lf 1597587) (lf 1597587)) (lf 35737416622121) (lf 51682885648406) (lf 3227925)) (node (lf 7674566190327676371080) (lf 68723570860085) (lf 53332690034775) (lf 3162451)) (node (lf 3394471143134332141580) (lf 11953868503918561476612) (lf 61029808136231) (lf 876572)) (node (lf 57727112224777) (lf 14832771277) (lf 811059) (lf 12885450816))) (node (node (node (lf 10000375941) (lf 16644923512) (lf 10000375941) (lf 10000375941)) (lf 106114751733905) (lf 123709622493385) (lf 3195179)) (node (lf 3556941843) (lf 139101174472891) (lf 15101321431) (lf 3195235)) (node (lf 12953329809) (lf 12027736550504384708614) (lf 1621353597059760168) (lf 14228414548)) (node (lf 483373) (lf 6375989263) (lf 8389615707) (lf 14228676692))) (node (node (lf 1122313) (lf 4228276263) (lf 122060556427418) (lf 3326269)) (node (lf 1237015) (lf 12953575599) (lf 53332622934096) (lf 3187075)) (node (lf 55528088969221) (lf 936859236700815496) (lf 15906676909) (lf 16912769148)) (node (lf 7315267629) (lf 14027448521) (lf 69827176546398) (lf 17046683715))) (node (node (lf 9887797121271134814221) (lf 1531963) (lf 68725718556701) (lf 3227975)) (node (lf 2147663880) (lf 7121298999747529801888) (lf 59930162520101) (lf 136349106503696)) (node (lf 56627600613383) (lf 1695939) (lf 17114718383) (lf 138549740404776)) (node (lf 3288719375) (lf 5704933395) (lf 3293443) (lf 14227955796)))) (node (node (node (node (lf 2483101701) (lf 126459138850916) (lf 2483101701) (lf 2483101701)) (lf 35737416605713) (lf 122060287959238) (lf 3293467)) (node (lf 1543675923) (lf 68723839311925) (lf 69825498701903) (lf 3342675)) (node (lf 1318945) (lf 112713432342661) (lf 468430992672604198) (lf 17046683676)) (node (lf 468400752277372936) (lf 13758931085) (lf 2040037) (lf 117660629778496))) (node (node (node (lf 2617319431) (lf 17047576702) (lf 2617319431) (lf 2617319431)) (lf 434227) (lf 1117015867454570708) (lf 3326251)) (node (lf 1946329093) (lf 1135012671898730668) (lf 140202699612375) (lf 3228009)) (node (lf 1335331) (lf 118210990497927) (lf 1007723) (lf 15033720928)) (node (lf 876603) (lf 14966989007) (lf 2072701) (lf 15033983072))) (node (node (lf 1140924421) (lf 4161159206) (lf 53332555816989) (lf 3277119)) (node (lf 5838659591) (lf 17114325167) (lf 123710025212065) (lf 92368640737296)) (node (lf 88253503491431971867082756) (lf 647245) (lf 9298226494919463764140) (lf 105564391079976)) (node (lf 11879686309) (lf 14027448465) (lf 572024230268092478) (lf 15034024032))) (node (node (lf 1216014783430647814) (lf 4228341811) (lf 105181121531399715726917660) (lf 3162443)) (node (lf 1270064576834273307) (lf 869299194036617376) (lf 59930162274341) (lf 1335324)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 16040960209) (lf 13087703092)) (node (lf 7449468967) (lf 1744981) (lf 3227913) (lf 139652204838996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x211e197849b0829 0x176a424c0c901e5 0xfcc20b484b8b6a 0x17142c88404909b) (w 0xb5416c81cc909f 0x21462c885da85ab 0x214e2d685af0655 0x8fc42ac0c9049d)) (q (w 0x2166262841e90af 0x216e28f859704c5 0x704167816f04bd 0x17cc313863902c2) (w 0x242f585f10bda 0x217e07080f290bb 0x105a430c59304c1 0x8fc13048638b32))) (q (q (w 0x219e1f9840690cb 0x21a625983390841 0xa74435c0c1049d 0x21be106818890db) (w 0x168c438c5a91081 0x206c09d87ac90e7 0xb4c16b81cc90eb 0x21de277851885a7)) (q (w 0x1e443c0843b0f05 0x1e6c21d879c90f3 0x4ec3d5487b8f56 0xfcc20a487d9032) (w 0x22062bb821290ff 0x732441c6d90d01 0xb6c2f2488585be 0x222619e852a910f)))) (q (q (q (w 0x108a445c33d0849 0x16442eb488d896e 0x109e19f8426911f 0xb242ed48918992) (w 0x225613585b29127 0x186a44bc52f1021 0x7f412f461b8db2 0xc6c20741fd8402)) (q (w 0x226e11f82509133 0x22762d1859d0f25 0x167444fc5a70ff5 0x228e11c85849143) (w 0x16a4452c5a70f05 0x18f43598686914f 0x1e02454c1c106de 0x62455c7e90b46))) (q (q (w 0x17ec31f48ad867e 0x165c282463f8382 0xd641ca835a915f 0x1d4c3e880189163) (w 0x22ce2ac85ce8fa3 0x6ca456c30f1159 0x15142e748b58472 0x22e61f98408916f)) (q (w 0x138a45dc5bb0bb5 0x166420448bd891e 0x18f631e81c0917f 0x15f2460c1830361) (w 0xe742c148c3878a 0x11541cd837e918b 0x231e27584ed0786 0x1612464c23905fd))))) (q (q (q (q (w 0x6c2465c1b303d2 0xa7412748cd8472 0x1722468c23f119f 0x94a469c4710556) (w 0x8fc12748d582aa 0x23662da85c891af 0x97a46dc2c905e1 0xa7c46c48dd8592)) (q (w 0x23862c985c891bf 0x97a471c599049d 0x127420a48e58582 0xdbc44186ca91cf) (w 0x224a475c56b11d3 0x23be46e88ed8b26 0x17c2478c29d05e5 0x2431c88f38daa))) (q (q (w 0x24479868291eb 0x15142e348f386de 0x23e611f824c91ef 0x140a47dc6d50d05) (w 0xfcc47348fd8b1e 0x240611f825e91ff 0x17e2481c1550a09 0x15142e245f98bf6)) (q (w 0x10142ca85008bf7 0x17ee2da85fa920b 0x3ea483c1550335 0x2402050c4070142) (w 0x165420440fb8592 0x11ac06784069213 0x24362a285849217 0x164c12f490f8b8a)))) (q (q (q (w 0x244e14f85c89223 0x1782451c5451145 0x4c426c49158992 0x1e1248cc77b122f) (w 0x132424a832d10fe 0x166412f487f8b46 0x3241608469080e 0x245a43fc16d10fe)) (q (w 0x21fc2f1491788d2 0x15741bf487f8a46 0xc3c2c58585077a 0x148c43f85e09237) (w 0x24762ae858290ff 0x247e2c581e50b05 0x732490c5830abe 0x248e2d087f91236))) (q (q (w 0x1fe40e6891d06fd 0x68c2d985a1069a 0xf0c26183451246 0x8340c282dd0bc2) (w 0x104402a814b061e 0x68e43f85230bc6 0x16842f084c90fdd 0x68e291887f0346)) (q (w 0x127443fc0e10835 0x16d4469870c923b 0x249626084229247 0x16843c189230ffd) (w 0x236a491c1a30b46 0x24343bd82150262 0x228e2da85c51146 0x1e52486c0c30e05)))))) (q (q (q (q (q (w 0x11a429185a31146 0x249e2da85c49147 0x215a494c591080d 0x942495c7af053e) (w 0x324205823f09fe 0x17c4004492d88d2 0x24b438945f18be6 0x11a42e285c90556)) (q (w 0x2540d945f38b6a 0xfc40f581e90602 0xd341de83990abe 0x16fc266858b0b0a) (w 0x9b42d98239107e 0x167c45185f30a46 0x228c2cf85f31256 0x5542cf8828812b))) (q (q (w 0xfc62cc8406869b 0xd3412845f38192 0x11a43bc80c90be6 0xd3649181a3012a) (w 0x6122f9c207121d 0x1542f981858296 0xd3423485b50a46 0x25649181a3012a)) (q (w 0x1e121a6c3f104a1 0x22ac3ca833d11fe 0xfc619685b10b46 0xfc22f9c06301ed) (w 0x2560d18923012a 0x1b4a0d1c0d704c9 0x35c07943f18c7e 0x22ae1c585c49147)))) (q (q (q (w 0x226a47fc1810399 0x23d40e0490f8192 0x248e2c9824e91eb 0x244e489829f0192) (w 0x97a31cc6390381 0x16442e2492b8b2e 0x164c2e2492d880e 0x24c62c78500925f)) (q (w 0xdba499c11f01f1 0xad40e646838d06 0x24de2c885c8926b 0x22fc1284939880a) (w 0x24f6061870a9277 0x243249fc0c904a1 0x30c205490d8192 0x4c409287049283))) (q (q (w 0x25162c985da9287 0x17ae2f685eb0011 0x1c722f6c33d0fd5 0x5544134947824a) (w 0x17b24a4c59f113a 0x101a2f6c0950b3a 0x38420c494b88d6 0x253e061871c929b)) (q (w 0x253c38e846b10cd 0x17b62f6880d12a3 0x13624a9c46b09b1 0x3244334955824a) (w 0xfcc4a6495788d2 0x256e26185e892b3 0x3da4aec0630dd5 0x2542f6495f81ba))))) (q (q (q (q (w 0xb0413245ed8b3a 0x258e1f9841892c3 0x80c2b582c507e1 0x98a1f8c5d70bb6) (w 0x15c07b4965847e 0x25a602a818492cf 0x25ae20c859904c5 0x1ff24b6c49d09b1)) (q (w 0x31407c4095812a 0x23de14f88f692df 0x2562ce85ed0129 0x25aa2f6c8e1049d) (w 0x16d4469497181c2 0x1c4a4b9c70511a7 0x8542c348d591aa 0x1da424e877892eb))) (q (q (w 0x25e6238870292ef 0x2524bdc2dd0bd1 0x33c12740958b42 0x11a42e4497d8556) (w 0xdbc44186ac92ff 0x1c124c0c4ab1107 0xae449a49838556 0x26162a285cc926b)) (q (w 0x17824c3c11f09d1 0x262e2918989897a 0x12544c5887f1001 0x148c04a832d0bc2) (w 0x1ffa291c523122a 0xcf440785a112b2 0x148e29187ed065a 0x103a43fc4b709c9)))) (q (q (q (w 0x48c17949158622 0x11dc2e4498b854a 0x263e2cb8502931b 0x11dc433499184a2) (w 0x162c1cc85849327 0x10642ca85188733 0xbec1158934932b 0x30c4c9499785fe)) (q (w 0x266611682fe9327 0x101a4cdc0830135 0x12cc20f499d88ee 0x2686256841e933f) (w 0x268e2d0884d0f05 0xc024d2c4bd0bc9 0x1b6433449a7846a 0x26324d4c68d0cd3))) (q (q (w 0x1594454498d8b6a 0x165428f49ab8ac6 0x26be1f4835c935b 0x269a4d8c43d0b65) (w 0xf8427649a78572 0xb4a4dac48f1367 0x26de17d8301046a 0x13aa4dcc4b709d5)) (q (w 0xbfa4ddc3db0966 0xae449a82d3040e 0xc0411982d2937b 0x20c109423385f6) (w 0x24d44de82d30456 0x1062109c2330572 0xcb428f422b935a 0x26f62158422935b))))))) (q (q (q (q (q (q (w 0x1f8a4dfc5610a49 0x13c29549c18a66 0x266616a89989387 0x162a4e2c56f0bc1) (w 0xe9403d49c787d2 0x17e62fc8008874b 0x178a040c0810135 0x13bc28d49c98ac2)) (q (w 0x273625a84229397 0xf224e7c4ef0a3d 0xfa41ad49d1810a 0x4ec16982fe93a7) (w 0xaf415b81cc93ab 0x26fe19689be856f 0x17624ebc0cf1339 0xa9438a49d98b6a))) (q (q (w 0x1c2a4eec83113b7 0x17924efc7eb054a 0x23ec33549e18582 0x179247dc31906de) (w 0x22162b7897b110a 0x278e0e682dd0bc9 0x15f20c3c14b030d 0xc3c1a4457d8a86)) (q (w 0xd1e18783468693 0xcaa1a2c30f0689 0xc34429432b861a 0xc9e186832690a7) (w 0x21a2194c30d0651 0x52c0c448698862 0x157e2a0855e8313 0x21ba0b5c14902d5)))) (q (q (q (w 0x150c461486f8296 0x25262ce89489187 0x153a2a8c5390aa1 0x14e42a6454f8a72) (w 0x5fe0a1817e8a9b 0xc621fec30907f9 0xc1c1994319860a 0xcde18383368667)) (q (w 0x57a19ac3070669 0x14ec2b6415f8282 0xc5e18283168adb 0x15aa2b4c53b0ad1) (w 0x14f4278456b8a76 0x5860a0816089e3 0x22420b1c14102c5 0x1a4460489181d2))) (q (q (w 0x232e11888ca9183 0x246a463c30d118d 0x4dc11941c7838e 0x246e29d89aa8467) (w 0x268a109c1370425 0x50442e49a38b46 0x17de2fb800890bb 0x222f7c5ef0011)) (q (w 0x18d40e040098bea 0x18d631b81c08beb 0xdba0e0c63b0381 0x1a041b746378cfe) (w 0x19fe342836e8c77 0xdba340c68706dd 0x1a741fe436f8d12 0x1a1e34c83fc8d0b))))) (q (q (q (q (w 0xff2344c69b07f9 0x1a5c1fe46998d3e 0x1a5e35c84f087fb 0x13c234dc6bb09e1) (w 0x1b5c32c44f18d6e 0x182e36b860a8cb3 0x1aaa339c6d70ce5 0x1b5c364469d8dae)) (q (w 0x17d636b85f48d3f 0xff231bc6d70c6d 0x1b6430243fd8dae 0x185636c86148c0b) (w 0x1b0a327c6d90c9d 0x1b642f746ab8db2 0x18d636c86348bdf 0x13c231dc6d90c75))) (q (q (w 0x1b542ff44f18db2 0x185e36a86168bff 0x19aa314c6d50c51 0x1b5433b466b8daa) (w 0x1ade36a86be8cef 0x1a5a343c6d50d0d 0x1b3c33646978daa 0x182636786088cdb)) (q (w 0x19e2323c6cf0c8d 0x1b3c34846798d9e 0x2636780088d23 0x19fa0e0c6cf0381) (w 0x1acc30f467f8d9e 0x188e35986228c3f 0x19ea337c6b30cdd 0x1acc349467b8d66)))) (q (q (q (w 0x1a9e35986a68d27 0x17da358c6b30d61 0x1acc34045f78d66 0x1a1635986848d03) (w 0x1842331c6650cc5 0x199431646118cca 0x188633286208c5b 0x1802319c6650c65)) (q (w 0x199432b46018cca 0x189633286248caf 0x62325c6650c95 0xc3400c437786ee) (w 0x19963e68018861b 0x62181c3030031 0xdcc00c430f861e 0xdf61be801886e7))) (q (q (w 0x62359c7630031 0x1ecc00c46b98f86 0x1afe3db80188d77 0x62361c7990031) (w 0x1f6400c46c98faa 0x1b563dd80188d9f 0x6236bc7c70031 0x1dfc00c46d98f7e)) (q (w 0x1b9637280188ec7 0xdfa00cc7090031 0x1cbc1bf4017802e 0x3e007837e8e13) (w 0x1c22009c01306fd 0x1d34332437f8e9e 0xc0e39683028ccb 0x13c234dc1470d35)))))) (q (q (q (q (q (w 0x51c34b44f1828e 0x1ace39086b28d2f 0x1aea35cc7430d71 0x1cdc35f46bb8e66) (w 0x1b0e39486c28d7f 0x1b3a364c7570d91 0x1cec36a46cf8eb6 0x1b5e3a386d68dab)) (q (w 0x1d8a36cc73f0db1 0x1b7437247098e4a 0x6637f80188dbb 0x141a372c1551321) (w 0x22bc126472182aa 0xa7c38e472f82aa 0x14d43f0473f853a 0x90c12088f48e9b))) (q (q (w 0x94c12781530e9f 0x4c00b87d08ec7 0x4a3bfc837001e 0x5aa3ccc4af0972) (w 0x60c46081af03be 0x75c1c588a88307 0x77e28185050a72 0x1ece14f82a50e05)) (q (w 0x12e43dbc3db09c5 0x1efe26488868f77 0x17123e1c667062d 0x23ca3e3c5030b1e) (w 0x9823e6c3f707ea 0x11ac4a047d5931e 0x22be0a685048fb3 0x10a2460c05d0f99)))) (q (q (q (w 0x22fc1274941892a 0x264606c85f0931f 0x22ea4d5c1750a35 0x97407a48bb8932) (w 0x29c07e49e5833e 0x3d40c98264814f 0x27a605f80f893cf 0x23ca4f5c1751395)) (q (w 0x91447a48f381b2 0x50c0a0819a93db 0x5cc05c88f493df 0x67c4f2815102ae) (w 0x4dc37749e58342 0x101c03088c093e3 0x230623580c301f2 0x101c4f9c0eb04c1))) (q (q (w 0x27de1c5840a93eb 0x2e44fcc0dd0bf1 0x27ee07c80f7018e 0x27f606c80b901e5) (w 0x27fe030805d0bf1 0x9824fdc9fd13f6 0x18fc2fc824501b2 0x55c0a8817302de)) (q (w 0x982500c1a1033e 0x281606c8a03848e 0x27fe50289ff1401 0x228a500c16f0c71) (w 0x126426c4a07823e 0x1792505c45b1413 0x16641304a0d8992 0xacc0e08652941f))))) (q (q (q (q (w 0x284600486188567 0x2822509c0d301ba 0x55c18b4a0988be 0x45250ac5010a06) (w 0x2d40794a17816a 0x5d428f4a1981b2 0x216619c88589437 0x1b0a50ec0b50bed)) (q (w 0x287e0078013002e 0x672510c0d70845 0x5140a0826301de 0x5cc1314a238286) (w 0x31c0b989ec944b 0x28144f3826504c2 0x3c00986ce93cf 0x19c0404a27907e))) (q (q (w 0x20616d82fc80cf 0x5040a385030e81 0x264606e89909453 0x34c07a4a2b84c6) (w 0x55c5158259048e 0x109a12cc617033a 0x2fc4fc442781d2 0x185e07c8a1901ee)) (q (w 0x20e24fcc46909b9 0x28ae29c853f0b8e 0x17d4516c64d055d 0x17c2518c27d145f) (w 0x18e40b980c70172 0x16442dc8263080e 0x9e45174a338b26 0x28be4f38a330b92)))) (q (q (q (w 0x63431c825904bd 0x163c2dc8503032a 0x70432f4a338b26 0x28c251ac27905a2) (w 0x28c62e685c50a7e 0x260251bc53f0b89 0x236451cc5c90b6e 0x18f413c85d89477)) (q (w 0x166a51ec6811302 0x16e42e44a3f848a 0x18d2521c2991483 0x89c4f38643059a) (w 0x17624f3c1d70a72 0x1012522c1f503f2 0x1772523c309060a 0x17aa524c1f503f2))) (q (q (w 0x3dc0ce8143008e 0x18c06380b909fe 0xfd41e88407080a 0x1b0436286370d26) (w 0x13641c383ab0aa2 0x292e29c8a4709ba 0x494526c5a90e39 0x292e0eb8a4b149f)) (q (w 0x27d62c9859113e9 0x1764528c5610b11 0x29564fd869494a7 0x67252bc27504a9) (w 0x296602e80f7008e 0x1c7252aca5507a1 0x137426c83ab1182 0xc4c2d48839128e)))))))) (q (q (q (q (q (q (q (w 0x291c5258a29120a 0x15443558642928f 0x75c1c38a4b844e 0x18dc360855094b7) (w 0x297e030819c94bb 0x75c52ec53914b9 0x7cc4888a4494c3 0x15ac2eb491183ea)) (q (w 0x29962c784ef14c7 0x299e11385f50c81 0x1a2a534c0290a0d 0x97a535c3d10c6e) (w 0xc2c50a4a6d859a 0xf4434686690c76 0x29c619e841e94df 0x29b2539c1d70aa1))) (q (q (w 0x14142fa818d048a 0x1cac182830b0d82 0x154629c8a5d0aa2 0x29b618b85f90ce1) (w 0x285253ac3050052 0x1aac5398a6f0a7a 0x29de1e8868d0cd2 0x98a53cc42d0845)) (q (w 0x3e253dc0f70326 0x1842838a7d8052 0x36406e85ef02ae 0x28a450a859714f6) (w 0xdb433486ab14e6 0x29de1e88a770d1a 0x1e9253fc53d0a05 0x17842b0856f13d6)))) (q (q (q (w 0x15ac2ec4a818f5e 0x2a162cb851e9507 0x3dc53d88310326 0x107c06b832d067a) (w 0x1ff43f5842d14f2 0x293c26c84950b52 0x192c1b74947928e 0x74c29c8547044e)) (q (w 0x126424f85c5148a 0x992325c5b511b2 0x28bc543c1f503e6 0x190c0f98226945f) (w 0xc5427f85ef033a 0x3ac06c80dd0816 0x291c0eb8a2f01de 0x27d40fa8a30945f))) (q (q (w 0x27d62e685c503a6 0x288c4fa8539145d 0x4bc09881250492 0x299c13d859a93eb) (w 0xc2439587c90616 0x23643258a4503a6 0xb42f8464b8b6a 0x13dc07780eb01ba)) (q (w 0x166c130807709ea 0x190c322827b0c0a 0x28d41138a67140a 0x55c0ce402d83ae) (w 0x194c07780dd0012 0x7cc1578a0504ca 0x113401681bb03ea 0x151c4c08a3b0b6e))))) (q (q (q (q (w 0x97a004ca2303ae 0x28cc0c6807783ea 0x17143e381d30b26 0x28141fe47c78b9a) (w 0x16e42e4802d146a 0x75c1138a670c82 0x17c4328402d8a8e 0x6742e48157055e)) (q (w 0x97c07780dd0b26 0x7cc5028a2f84ca 0xda401681bb03ea 0x288c3e381d70012) (w 0x1f1e29c8a368013 0x27d432587070011 0x9240928131025e 0x18c32540098f8e))) (q (q (w 0x5140a088dd033a 0x291c1b789fb0286 0x126426e83ab0f8e 0x28ce2da85c50a8e) (w 0x16d410a82e314a5 0x15ac277859a946f 0x1b444548a3d048a 0x5040ce4a3d8d02)) (q (w 0x1a2451e4a898286 0x16bc3da4a3d8cfe 0x3dc04f8a89147a 0x28dc325806301f2) (w 0x74c2a285471466 0x236424c85c5148a 0xeac1e587c70b6a 0x151c1e8464b89ba)))) (q (q (q (w 0x19242dc86930b8a 0x28ce3e3822714ce 0x74c2e64a378756 0xf42545c549147b) (w 0x230415786530d22 0x13741d587c71476 0xc4c4824a8d948e 0x6ec5464a8f8a8e)) (q (w 0x2a3c26e8a8b146e 0x2a3634983d0946f 0x28dc0dc82270c92 0x2a3c26e83ab1516) (w 0x2a36546863c946f 0xeac3e38a3b0526 0xa4c5204a91948e 0x2a4654884dc9527))) (q (q (w 0x1d1454ac56f0b0d 0x1a7c199856d0a3a 0x15141e8868b0ce6 0x1c0a387591452) (w 0x28dc10b8a910286 0xeac1e58a8b042a 0x166a345ca8f09ba 0x13fc27a819d04b6)) (q (w 0x28c42db83f5080a 0x3dc54480c31302 0x18c110821901f2 0x1f1c5238a8f0d16) (w 0x1a2e26e83ab1516 0x13741d58a8b1465 0x1d450b82ae9467 0x1a34302864f0bde)))))) (q (q (q (q (q (w 0x1d6030805d07a2 0x3742f8868f07a1 0x3dc0ce80d902ae 0x260451d845100ea) (w 0x18161d587c70492 0x24d450bc1370101 0x1f2c3cb86e30fae 0x2a52302c6050e5a)) (q (w 0x147428087c50a8a 0xc1c182830b0fae 0x181630284dc8a3b 0x151c1c189310b89) (w 0x6ec0f986048e5b 0x2a2c10a8a3303e2 0x181600484dd0e5a 0x89c18b866f0c91))) (q (q (w 0x5040a381b90a0a 0x1cb45458605000a 0x2a32302c00909ba 0x137439683ab0f8e) (w 0x26a41e847cb9526 0x51c28283171353 0x85c3e580050282 0x1cb41d58a8b0c0a)) (q (w 0x166a302c00909ba 0x28440694a3389ee 0x1c3453c870a9423 0x35c24a8a43146f) (w 0x2fc06e85f0951b 0x12ac1b68a3b055e 0x17d431c86b10c9a 0x1f1c1248a8d0c7a)))) (q (q (q (w 0x3e407b8a89013e 0x181403182210432 0xeac325868b0e5a 0x2a2c124800909ba) (w 0x288c5334009928e 0x23644258a4904f2 0x2a3626487ae8c0b 0xf441b383690059)) (q (w 0x89c51886490d26 0x28ba016ca8b0f8e 0x7e40f98a050a3a 0x2a2c10a81bb03ea) (w 0x4bc0988125005a 0x27d4511872d0796 0x135c098812f0c0a 0x1f1c545800909b2))) (q (q (w 0x147a004c249128e 0x7cc4e5402d8092 0x37453d460583f2 0x299c32182450bde) (w 0x31c07c4947844e 0x140a517c06113eb 0xc4c3e64a9189de 0x2a5652384070816)) (q (w 0x2a5e1d783b50a31 0x17e253ec06114f9 0x55c07c80f7013e 0x11c0164a99832a) (w 0x74416887d4805b 0x191411381b703ae 0x140a3eaca870cba 0x2a1c0ca859714b6))))) (q (q (q (q (w 0xc5a54dc0f714f6 0xe1c5394a9d8706 0x2a862648844953f 0x6e60dc8a5b1451) (w 0x2a8e3f688891065 0x1402552c56f0b15 0x55c5344aa789de 0x17ac54c8a5e94d3)) (q (w 0xf4252fc6c10d8e 0x2972554c36906c6 0x77c28181b7071e 0xe241c7850683bf) (w 0x2e405a84809557 0x19fc2f886a5155b 0x2941fe4aaf8d06 0x292a052c401088e))) (q (q (w 0x3642f7440183ae 0x3dc3218a4b81ba 0x7440ca8157044e 0x23cc53d4ab18282) (w 0x141c2cb853d14fa 0x2aac5308a290a06 0x44403c48f394b2 0x180c03f808f0722)) (q (w 0x3642f785eb0c1a 0x2ac407b80f901ba 0x5040e8819502ae 0x133c222849f11e6) (w 0x279c280411189a2 0x98c12c85970806 0x6340ca80f504ca 0x292c0e882270c8a)))) (q (q (q (w 0x7440ab82270c86 0x1b2c334831684b3 0x19b418b43918ad6 0xe441b484810d4a) (w 0x64c07a8a690806 0x9740ce439184c6 0x176c2eb839101de 0x140c28385970b1e)) (q (w 0x96455584011522 0x2444092812f1446 0x1b341d6856a84b3 0x163c53e85f10bae) (w 0x140c2838a5901b2 0x6e45588a9b1522 0x14020dcc91114b6 0x29941c8ca150806))) (q (q (w 0x297c33886d3153e 0x180e1c2818d1532 0x674479825d1175 0x2a2406e80d90c06) (w 0x18c1e680f701f2 0x9620dcc4db0372 0x96600484d10492 0xc2c1b084010a01)) (q (w 0x13445248259060a 0x44212cc009025e 0x29240dc41119222 0x44612c80090222) (w 0x1e5c28082bb116d 0x444182830b0fa6 0x2982088c00908b2 0x1b2c54141b9871e))))))) (q (q (q (q (q (q (w 0x14f4454863b058a 0x2aac2818a910b1e 0x29cc31f86c684b3 0x14ec2eb44018a72) (w 0x117c06946038a7e 0x163c2eb445f88b6 0x117c45483ad0722 0x70431f86190ce2)) (q (w 0xa3417682c50802 0x3e4059809f14ae 0x5040ca815701ee 0xb840c58249029a) (w 0x136c1c2821d042e 0x22ea306c6030262 0x191620081b9058a 0x140c548858f07e1))) (q (q (w 0x140a322c6030c8a 0x175c162858f0802 0xe1432283ad0bba 0x50c0a288dc8803) (w 0x15ac27783908c8b 0x19ac16285bd0bb2 0x18ec34188a90d96 0x22de2d787fc8ce3)) (q (w 0x65407c867108ce 0x111424f81b904b2 0x20e410e82170262 0x183420041b98eaa) (w 0x16a43aa81b909b6 0x87410b81310012 0x154428041b98222 0xc14185836106da)))) (q (q (q (w 0x85c10e81b906ce 0x16a441c41118222 0xd8622289808373 0x98a1b6c40314e9) (w 0x89c12286431496 0xe3c280440194ce 0x18362b785e68aa3 0x19c642288311542)) (q (w 0x27aa479ca8d1501 0x19c44f3c5e70ac2 0x16a44228aa105b6 0x1a8c240467191e6) (w 0xdb418b80b50cd6 0xdb4282466b8806 0x29ec0798597048e 0x19c21b6caab14b2))) (q (q (w 0x16a43aa46718222 0x23ce2d487d28d47 0x15bc50ac33d0a49 0x2926277802c9447) (w 0x29cc31d853d0721 0x185433486ab08be 0x77a1c8c3d10d1a 0x2aac22283610a7a)) (q (w 0xc5c539850683bf 0x2e434686690d56 0x77c26d839107a2 0x3dc03080f31556) (w 0x297c3538aac83bf 0x19ac2838a730d8a 0x1840c981df06d2 0x2aac52c80f701e6))))) (q (q (q (q (w 0xd861f6835683bf 0xb0c31c8a0d1079 0x95414682ed0582 0x36406e80b30be2) (w 0x6540ab80f701f2 0x95610e8217029a 0x64c536840301f1 0x14f431e82c304be)) (q (w 0x29cc28385030b2e 0x85c2fc85f70d8e 0x136a1c8caab043a 0x12041b4844514ee) (w 0x2fc53986c50d4e 0x28bc53e80f90a0e 0x77c06c839100c2 0x9d412a8a591556))) (q (q (w 0x444004818b0492 0x85c110813105c2 0x44635188f30ce2 0xff405280ab01e9) (w 0x9e42e384f70b36 0x180c3208a6704fe 0x4bc26882271096 0x16d4522845d08d2)) (q (w 0xf3453140a583a2 0x1e4113808f099e 0x186434f86090c8e 0x34c0218a490c26) (w 0x3dc07c809f1422 0x7440ca8157014a 0x2914238846d08d2 0x152428340438b6a)))) (q (q (q (w 0x19043338227062e 0x136c1d685d6814b 0x14e453f41df893e 0x15240e985c684ab) (w 0x299c166884a84eb 0x16d4522812f09a2 0x5d412e8a828723 0x89c031819d01ee)) (q (w 0x18dc31d86410d96 0x10c12a839103be 0x291422e846d0492 0x284a021c5b504ea) (w 0xe4607b80f9013e 0xbb222fc19502ae 0x22a42e18481858a 0x77c22f825504b2))) (q (q (w 0x11a412480430262 0x2914238845d08da 0xaba021c5b504ea 0x190c0df8a2b0c9e) (w 0xeea12cc2270802 0x19f41b78337866e 0x181450280dd0bf2 0x7d40fc81f7150e)) (q (w 0x13542688259037a 0x11b42df8249025e 0x11c438386fd08ba 0x7de0ab818d03a2) (w 0x171a12cc5c11465 0x7dc1c843bb9262 0x11c438386fd0492 0x7de0ab819508d2)))))) (q (q (q (q (q (w 0xe4625583d109b5 0xbb41dd827f04b1 0xe441b585f50526 0x1bf422e846d062e) (w 0x1a4434e846908e2 0x184c30c83fd0cda 0x3dc07c809f01a6 0x7dc0988221042e)) (q (w 0x9240e8819502ae 0x1c1c37e804308ba 0x2842069c46908e2 0xec1864195813e) (w 0x165c161825e8077 0x3e4282863d0326 0x9540ca8a6d0bee 0x7de06c821d042e))) (q (q (w 0x141c12e85c305d9 0x7dc0308a7d033a 0x9240988a5906da 0x11c438386fd08da) (w 0x2408880d308d2 0x165c03b80a483ef 0x17ac07c85050326 0x29606c819514da)) (q (w 0xa14321861b01f9 0x75c2e18a67044e 0x7cc12d825d0b1e 0x29f40ce85050a0e) (w 0x36412a80a500c2 0x2a8c2648a36814b 0x64e0ce816d02ea 0xdb406b80a500c6)))) (q (q (q (w 0x1174236824914b2 0x11a423886fd0e0e 0x152447e8274814b 0x35c0778192832b) (w 0x1f42b483368327 0x182c34f817302ea 0x190c32082630c76 0x299c1138677048a)) (q (w 0x6540c98a870faa 0x29409784d509a2 0x10c069825503ee 0x117423887070dfa) (w 0x24088846908da 0x2423887128013 0x1f602e895e8087 0x209a052c46b0e25))) (q (q (w 0x49438940d38b52 0x2402180d28223 0x1fcc53c87e08087 0x64e013819c81a7) (w 0x17da069c0d701a5 0x29ec07b824700c2 0x1d04410863d01a6 0x1c4a0cac07d0f82)) (q (w 0x65416182ed0522 0x65610e82170262 0x7de05c80ab080d 0x17dc314816314b1) (w 0x1c4a12cc63d0c72 0xfd4255425b8186 0x1a6c2b5859b0bb2 0xbb412f827d02ea))))) (q (q (q (q (w 0x1ad436982c3048a 0x28bc4fe89fb04b2 0x137424a83ab032a 0x4c410b821d09b2) (w 0x1f043a088210492 0x34e24a80d2832b 0x1a3c08b8aa90201 0x17c40ea81d30c3a)) (q (w 0x1840318a1114ce 0x3dc0798245048e 0x13740698a8714f6 0x2084124807d09b2) (w 0x4440ca87c10e82 0x1712069c0090086 0x9641e785b90a9e 0x75c51e4117844e))) (q (q (w 0x27c4040882883ab 0x7c410c8911126a 0x2064118743042a 0xb4a08bc1d5022d) (w 0x27c44a382fd039e 0x20a4505836f079e 0x45c41382bb110e 0x208c3a182490102)) (q (w 0xeac24a87a31042 0x190c4fd86c709ba 0x1d043e089fd0bde 0x28bc10a84d900fa) (w 0x10c0ca80d30222 0x1840d040098012 0x10b4445404382ae 0x34e0c782628103)))) (q (q (q (w 0x14b208bc5a9116d 0x16bc38641958ade 0x89e08b847103e3 0x89c234846b1499) (w 0x7c609281f0844f 0x287a01dc1490075 0xab450042598f52 0xf440318a3b033e)) (q (w 0x1f450c85f10d1e 0x290c26e84d90756 0x1ed439a870d04eb 0x10c26e872d0fee) (w 0x89c00485af022e 0xe0c1c3890484ff 0x291c0318a54866f 0x137426c83370756))) (q (q (w 0xf4403f808c86db 0x183c347816f00f2 0x11c06185f10c0e 0x67c07c81f702a2) (w 0x291c51780f70342 0x136419b83ab06da 0x89c00489ef09ba 0x7c60f881f784fe)) (q (w 0x98213fc49f0bb5 0x1944157836d84f2 0x17142e485f103ba 0x101c2cc859107ee) (w 0x92402e80f101de 0x291c0218131024a 0x98413c89e481e3 0x102c49c859901d6))))))))) (q (q (q (q (q (q (q (q (w 0x5bc51884ff080a 0x5440cf87c7148e 0x49412480f10342 0x7c44f78a4f0262) (w 0x26113800903ee 0x26a2078c2a505e5 0x14720f8ca9d0706 0x141411e818f14a2)) (q (w 0x151431d830b0dc6 0x7c41e88a6f0d1a 0x17620f8c3cb00c6 0x15d42f041f78b7a) (w 0x15c41a183c8844f 0xe46263808507be 0x213a1ddc017061d 0x1c4a1efc383070e))) (q (q (w 0x13641d583df1182 0x1d04410846909ba 0x16bc3f944018f82 0x10062d488270802) (w 0x117e34086c50a9d 0x102a26ac6d30ad5 0x27ec1b7838304b6 0x24088840084b7)) (q (w 0x10062b785248013 0x23d227bc5450b19 0xeac12d45078546 0x20a450584d909ba) (w 0x16bc3f980a51446 0x207c3e087411042 0x243a685350a66 0x2600485350222)))) (q (q (q (w 0x1c3a052c5b70b91 0x16a4406411188e2 0x1f2a28ec11104b7 0x13641108217043a) (w 0x3c438745698a6a 0x14742d4880d0ad2 0x1202078c79f0e72 0x87431e44818526)) (q (w 0xb2c1784569842e 0x2407888028b83 0x114403a85c881e3 0x18403181f10b6e) (w 0x14d439683ab05c2 0x18e410c8aa880eb 0x1f430b85f10d2a 0x3e404f80bf1302))) (q (q (w 0x1c3c521807501ee 0x201c3dc87390492 0x1cb426c83ab0ba2 0x14d428e8a8b09ba) (w 0x13642e882490d16 0x1d6401851d0a6a 0x1ee439c82750e1d 0x10c26e872d100e)) (q (w 0x200c03a851d0a6a 0x3c00986d480eb 0x96a0f8c809002e 0x2864157407580ea) (w 0x1f44ff85f1059a 0x1a041b786550086 0x192c39685490d06 0x137446c85c50932))))) (q (q (q (q (w 0x16d40ef811109b2 0x201c3dc87390492 0x3c403a880f05c2 0x96c00488030a6a) (w 0x49438740438012 0x1c6a004c0090086 0x151c2e6404388e2 0xa9451c82a500eb)) (q (w 0x20d426e83ab0e36 0x151c2e240f18f9e 0x1eac02180f08223 0xbc2078c009104a) (w 0xb0c1764219858e 0x10c26c425b8526 0x22a2078c00901e2 0xbc410b821d0222))) (q (q (w 0xb242da849f0932 0x16d402188931526 0x1f3c41a875101e2 0x3c600487ab104a) (w 0x1fa2088c3f50809 0x3c443942758012 0x23b413040f18012 0x147616a85e488a3)) (q (w 0x178a2e1c2db0bcd 0x1412305c23505aa 0xb6c4f3460f89de 0x12544218a23105e) (w 0x288c41785311016 0x1712309c80b1086 0x13745358615870e 0x20d42da80430c2f)))) (q (q (q (w 0x186643980630f9e 0x1f3c41a80890c2d 0x27d43fd40898086 0x36406e8a790be2) (w 0x3dc3e7875101ae 0x185e3e788350d06 0x185c1e780890ded 0x202c02185b509ba)) (q (w 0x8f409b82fc8113 0x125404488728c2f 0x2263098499093e 0x22230dc04310e5) (w 0x184c24f84990c32 0x9d40788009104a 0x27ac1d8851e8113 0x3c60ba84ef0a62))) (q (q (w 0x15bc305856f0731 0x184e2168a7084eb 0x224004861b09b1 0x186619e835a8113) (w 0x2404481250e35 0x2261d584d88013 0x14b230dc2c91095 0x11c426c452d8ae6)) (q (w 0x192e16f85e48ae7 0x193e23882a50b91 0x19ae24f84990d01 0x1a0a10cc2170431) (w 0x1772336c49f0932 0x116426e46718ac2 0x1a3e122825e8d17 0x1a4641f8017144d)))))) (q (q (q (q (q (w 0x2234ac4c90ffd 0x13243eb40098b46 0x1a7e23484d88d3b 0x84c4cb82111269) (w 0xbe2109c1370466 0xf3c26e46a385b6 0x8d411681cc8d57 0x35c19684288dc7)) (q (w 0x1f9c10986e68e6b 0x8f437a42138e66 0xce419f83ba8deb 0x1d3615282ec8777) (w 0x108218fc31f06b9 0x107a3e5c0d7067a 0xd623eac339098e 0x11423f3c8b10656))) (q (q (w 0x83c0c244518592 0xd4a404c52b0a4a 0xd4a41fc35b006a 0x68c21048738656) (w 0x22de2da85d68347 0x178a460c5751241 0x1c02476c57705be 0xa8c17948f388e2)) (q (w 0x24c6061899c920b 0xbc24a3c4fb0809 0x166a4afc2c70c0a 0x8a40e64997889a) (w 0x25ee2c3897b0462 0x25ea4d4ca9709b5 0x19bc36249e58ade 0xa44f3c54f0632)))) (q (q (q (w 0x4424f7c40703ba 0xc4c42749f189f6 0x22426e49f58a8e 0x27ee0c481ac8113) (w 0x27f6163817b04bd 0x26444ffc17d04c5 0x280631e86390bee 0x284e28c817d0665)) (q (w 0x28661d683a90a31 0xbc04c49a99352 0x87c179402f8136 0x289e25f841e943f) (w 0x102a518c1db02bd 0x146a519c315018e 0x17242c785e90ac2 0x14942918526946f))) (q (q (w 0xa7c2e345238ba2 0x28ee21d85b29473 0x13aa51ec12b12a5 0x293e25d8a4b87aa) (w 0x78c01b83a300f5 0xd2201bc0970136 0x12542ed407b8786 0x78e2b7860a812f)) (q (w 0x16321d1c04d1385 0x151428049c38aaa 0x156c2e74a5589de 0x269c16a82fa94af) (w 0x17ac333831894b3 0x149404a852694b7 0x297e1f4858c812b 0x298622e849709b1))))) (q (q (q (q (w 0x298e15181d505e5 0x984502817b13d9 0xfa427549ed84ca 0x101a534c43114cb) (w 0x97a536c445089a 0x2532537c143028a 0x1022538c309060e 0x29ce18283090192)) (q (w 0x1c1e20480c30e0d 0x98a53bc3050612 0xa944c64a7b82ea 0x29f609284dc931b) (w 0x3ca53fc469148d 0x2a0e0928a818182 0x179a544c13101e5 0x14bc28c4a8b8aee))) (q (q (w 0x17842b0856f0f8a 0xc1c2cd85b50fae 0x2a5e3e0830b0612 0x2a661f4843109c5) (w 0x1df254dc3ef09d1 0x149254ec7b514e6 0x141254fc5790676 0xc1c4734aa18a6a)) (q (w 0x9f451f4aa38612 0x2ac611f859a955b 0x179a559c30b0612 0x2ade2ba8ab58972) (w 0x8fc467c0cf119d 0xc140aa8aa09573 0xcf44044aa18616 0x2af625e85e69577)))) (q (q (q (w 0x2afe2ba84cb0bcd 0x1564439c83f10e5 0x2b0652f83e90862 0x1ed2561c23f10d5) (w 0x8fc4364a7794ee 0x2b162d387b490db 0xbaa563ca730f69 0x10bc2114ac98592)) (q (w 0x2b2e064885e885f 0x1ef2566c0c310bd 0xb241764aa39546 0x21ae155886a959f) (w 0xcf44584ad1847e 0x2b4e2b085189163 0x273256ac13909d5 0x14c2114ad781d2))) (q (q (w 0x168c54e4053883e 0x10d42124a9d8b42 0x1442124ad980a2 0x2b6e1f284ec884b) (w 0x16842cf83a30fcd 0x148a56ec00b0682 0x38413045238ade 0x2b8611d858a95bf)) (q (w 0x186a571c0e101ed 0xaac1274ae5893a 0x16d434e87b895cf 0x8fc54b8ab314e2) (w 0x16ac2d3877d0fa6 0x2a743e78a770b5e 0x29de09182ec8d3b 0x8fc5734a97854a))))))) (q (q (q (q (q (q (w 0x2b9e25a8a68953b 0x3e2574c2390b19 0x2bb60618aeb80c6 0xbca577c4b509c5) (w 0x12ec2754127824e 0x2bce25d84e495e3 0x179a57ac4ad08ad 0x25f257bc3bf0782)) (q (w 0xb241304af9847e 0x2b5625e8ad495f7 0x14aa57ec1311595 0x2b6619e880915b2) (w 0x162a57fc4691225 0x5342844b0187ae 0x2c161a3841e9607 0x15b2583c5570a11))) (q (q (w 0x12e41134b0983fe 0x2c3614f82ec9617 0xd4c41f839d0655 0xdc41ed88c0961f) (w 0x2c4643182629183 0x4c00780170d7d 0x27c47a47f98ff2 0x97c4fe82630586)) (q (w 0xf1402783489627 0xdba1a4c35306ba 0x22a258ac38f088a 0x274258bc2cd059e) (w 0x3442fc43d987b2 0x11a449c49d1817a 0x2bd62438af49633 0x2c6e1ea83e10025)))) (q (q (q (w 0x384431c86304c1 0x1d3e3a7824e963b 0x18a40728a2502c1 0x2c7e31e86390bee) (w 0xaa412681db0b99 0x98c02584189643 0xea419a4b2381ca 0x2c9e0708262964b)) (q (w 0x15ca594c49d1099 0x125451b45738256 0x2cae09180f2946f 0x140a596c12f09b5) (w 0x223c20b4b2f8a8a 0x2cc6218835c911f 0x2132599c4b50bc9 0x50c5934b3581c2))) (q (q (w 0xb045064b27828a 0x2ce62b785e2966f 0x1d6450680e10e71 0x5140a182630582) (w 0x12542f34b3b94de 0x12742eb4b3d8ac2 0x3845944b3f8b6a 0x1ce659387389653)) (q (w 0x2cea5a0c46910cd 0x60429646458c8a 0x14b606b84288303 0x11c426c849504c6) (w 0x47c09d873d0dfa 0x50c53782c105ee 0x1c9c2d48755028a 0x24d4398833d0c8a))))) (q (q (q (q (w 0x1d2c09f82390302 0x19143938267067a 0x25042eb413f8e62 0x15843ac80510b6a) (w 0x14ac2928a231012 0x4fc19e85a90eaa 0x3e2028c7390e62 0xfd418b413f8242)) (q (w 0xccc33a86690c76 0x146c28f85470762 0x16d42cd8a290a0a 0x1c00281450286) (w 0x1d2439581470282 0x14bc59385a90eaa 0x1443a285ad0e82 0x1659d85a30ea2))) (q (q (w 0x29644d389991269 0x94406086fc800f 0x51400287230282 0x146075841a800b) (w 0x101a0a0c5751601 0x2cc48a414388d2 0x51e2bb82b6828b 0x6061f4843709d9)) (q (w 0x77c1d4859111cd 0x191609882f2856f 0x1bf62ac83e50b19 0x1a5a339c6730ccd) (w 0xc2c34d46978616 0xc2e18584f08d37 0x272a278c52f139d 0x14bc52447238a5e)))) (q (q (q (w 0x1cae11e8a168e4f 0x2c52398c4351161 0x14bc54847398a72 0x1d0623989f48e7b) (w 0x60a1bdc37b1181 0x14c44f541838016 0x1d2609289528e8b 0x9d20c1c0690305)) (q (w 0x11cc547427586ea 0xcde1c2833686eb 0xf7a396c3850e59 0x14d440f43df88e6) (w 0x14bc378474b8a66 0x55444d47518dde 0x116c233836e8eab 0x22c627789028eb3))) (q (q (w 0x230600280bf1439 0x22c2481c9c10ec9 0xb447a49158a5e 0x9340fa8279013e) (w 0x2404131819b04a2 0x23d60028175047e 0x23d40cd81d30499 0x94247ac175047e)) (q (w 0x1a7411f88f5003a 0x13bc0ba8531033a 0x1b342b648f582aa 0x27ae0ae82509333) (w 0x1b124fac00514b5 0xe742e746c58d26 0x287602b8932942f 0x28a61fd80db0831)))))) (q (q (q (q (q (w 0x139c27483e90881 0x9e413d825e9493 0x24ae495851a94b3 0x3d252dc1f903ea) (w 0x10dc2714a6f81c2 0x36c20b4a8f87d2 0x2c5629a87789603 0x2c9e31d86ad094d)) (q (w 0x101259dc7d7107a 0x17e44fa836f08c2 0x91c1314b43800a 0x22ac2024b4581c6) (w 0xa42834b4788e6 0x1420384050b92 0x2d260e881628a0f 0x2c425a5c62702c5))) (q (q (w 0x12d42144b4d81c2 0x2d4616d89a4969f 0x1722226c44d0d11 0x4b450f46898546) (w 0x2d56073842296a7 0xcf44d04b57896e 0x16ec25085d696b3 0x2d7643085d896b7)) (q (w 0x22a25afc67d0669 0x2d8600284a10946 0x136242ac24110a9 0xfc21c2c4db070a) (w 0x1448d43f1800a 0x1d8e00287629237 0x17ba2f5c0050bd5 0x143e645ef800a)))) (q (q (q (w 0x17e600285f88f9b 0x17da2f8c0050be1 0x1431e45f7800a 0x18fe002863e8c7b) (w 0x17d231cc0050c71 0x1431a45f5800a 0x70600281c08c6b 0x22a254ac0051529)) (q (w 0x142b448a9800a 0x299e0028a668ad3 0x2aba159c0050565 0x145084aaf800a) (w 0x29d60028a749423 0x264251ac0051469 0x145004991800a 0x27b600289ec9403))) (q (q (w 0x2c5a589c0051625 0x143a74b17800a 0x274600289d08e9f 0x5fa002c005163d) (w 0x18f258fc5f70c62 0x5543b44b638bee 0x17ac2fe4b659006 0x17dc3154b6780ca)) (q (w 0x1b625b5c16116d3 0x205c00b800f0026 0x15641f18582902f 0x2dbe2fc836e96db) (w 0xbb417982c30ad1 0x98c2cb851a96e3 0x5ec167890096e7 0x154e2a9858c96eb))))) (q (q (q (q (w 0x94250bc39b142d 0x51c2f14b7782aa 0x6c401981aa828f 0x6c6060870c8067) (w 0x2dee1278b798192 0x11ea47fc14b11fd 0xbf2350c6370d42 0x24020f2c1eb03ca)) (q (w 0x2c5c45489d903fe 0xaa414b847308c2 0x126c24b868296fb 0x2e060fc856a96ff) (w 0xc8c207803106a9 0xd5611f8ade8063 0xd3256fc2390ee5 0xb041aa4b8382aa))) (q (q (w 0x149c02a8524970b 0x8e40c24b878a86 0x2e1c0e585430a4e 0x1a0c33b83348397) (w 0x2e260ba825e970f 0x2e225c5c175033d 0x14cc56f4b89847e 0x67c03186f4971b)) (q (w 0x72c416821502ea 0x2e3437ac2390ee6 0x2b7a3b9c1cb105a 0x72c41686f50a62) (w 0x72c2cf88228397 0x13720e5c773106e 0x32407a46f5825e 0x208e0ba8b4c8ee7)))) (q (q (q (w 0x992416c175120d 0xa5c46b48378baa 0x2b7e1968528920f 0x13525afc5f916bd) (w 0xfec2cd44d58c7e 0x1a5e34b859a971b 0x114624e80e108a1 0xa943c785a91075)) (q (w 0x1ea410a82f311e2 0xeac5b7478f8396 0x118c23a86829077 0x23c609882f088c7) (w 0x25325c7c94504bd 0x2e460708a0f941e 0x9925c9c12d05e1 0x2e5e2788b958826))) (q (q (w 0x2e660ec81dd0a05 0x2e6e147829b0c7d 0x2372416c5311059 0x19f25cec175150a) (w 0x8aa5cfc3330bf2 0x1712115c33101ca 0x2af25d0c5b708c2 0x2a1412f4ba38582)) (q (w 0x2e5c4114a8582ea 0x12545c74b9782ea 0x1ea4091878e974b 0x2e3a0e5c7190396) (w 0x5d41648b9d172a 0x109602a84248e33 0x9323c7c63f0da5 0x16d42e347a9829a)))))))) (q (q (q (q (q (q (q (w 0x127416485dc971f 0x2e9e0aa824c972b 0x263a5d4c3f30809 0x4b446d4bab8192) (w 0x150c2c24bad8442 0x28020e5c1cb0a82 0x18e22a0c0c5016e 0x36407945439322)) (q (w 0x2ec62fc8698975f 0x14062828a310a01 0x932518c0b716dd 0x10ac2724bb38482) (w 0x11840884bb5896e 0x2ee62fa86c0976f 0x55e0ab83150a09 0x5de0bb833109e1))) (q (q (w 0x3ca5ddc4a306dd 0xb140fb4bbd9322 0x2f060ff863e977f 0x17c243fc43110fd) (w 0x17125e1c63902e6 0x17e25e2c5b7088a 0x171a5e3c0db01be 0x173a5e4c5b9052e)) (q (w 0xc4445c4bcb851a 0x2c360988b0c979b 0x9825e7c47112a9 0xfc4b54bd19322) (w 0x11024b5c0e10082 0x110627484e707d6 0x18ba07fc28101fd 0x18f2140c17f0c6a)))) (q (q (q (w 0x258a5e9c2cb058a 0xfcc5a34bd58e4e 0x2f660b6826497af 0x22a25edc58f0a35) (w 0x11b43554bdd892e 0x2f7e07285f08d57 0x146a115c17d0455 0x9325f0c1fb0406)) (q (w 0x8fc1758901031a 0x2f8e0948952831b 0x242e46785991215 0x2f96160816d1201) (w 0x2f9e02e80df01e9 0x10625f4c02b0341 0x2fae5e385f90662 0x154618985510809))) (q (q (w 0x22da224c4490b35 0x128c20a8bed8762 0x2f561988bd497df 0x2fc633f86a508fd) (w 0xd641ab83e9087d 0x11fc1b48334887f 0x2f1c091867d0d52 0x15c07a80f901be)) (q (w 0x11fe208832d087e 0x192592cb250829 0x2925f9c36f0c02 0x15242e34bf588c2) (w 0x2fe6061870097ef 0x1d145a2853b16dd 0x95431d4bfb82ea 0xcd45a28675031e))))) (q (q (q (q (w 0xc544b58bfb16be 0x10245378a6d0712 0x25341d78a71080e 0x2fee070884d07e6) (w 0x17c416382c91331 0x26660bb8b970e8a 0x2e406383af16bd 0x994173819e97fb)) (q (w 0x2ff403e817300ba 0x2fec06380b91332 0xfcc4a683af14e2 0x2fca173c0e1109a) (w 0xe2418a812d12d6 0x102442f8a6f14da 0x25341d78a71080e 0x2666070884d07e6))) (q (q (w 0x26625f9c2c713d9 0xb9e173877117f2 0x126c0798bc70eb1 0x26661f9840709a2) (w 0x6725ffc05d01e9 0x37c02e84190096 0x1c1e18287069803 0x914601c65b05a1)) (q (w 0x98c2f782030baa 0x5d40bb8b970e8a 0x2e406380e1109a 0x2d84601417797f6) (w 0x5440fa85510c6a 0x9942cb8245033e 0x5cc591805d1802 0x25345fd817717fa)))) (q (q (q (w 0x1c5c070884d07e6 0xfcc3838bfb0186 0x3fc056417785ce 0x19450282470242) (w 0xdbc31086010bf2 0x29b41c4831512d6 0x101c204885f14de 0x21341f9894d075e)) (q (w 0x2e645fb40ff81c2 0x3fa173c4a1162e 0x5dc3b0877117f2 0x15462dc85c682ef) (w 0x205437983eb06ad 0x18c26888fb0fca 0xcb41d7805700c2 0x38420c80f501e6))) (q (q (w 0x29b418883050712 0x5dc1f984070812 0xe0c26e46f3966a 0x2d8616485d88e0f) (w 0x30c5cbc5ad0e25 0x6745a4819e97fb 0x5dc5fe86f29693 0x301601089f48de7)) (q (w 0x3d41d7802111f5 0x8407c4c078832 0x101c4cc84d11813 0x301a4ccc3f30812) (w 0x10241c4884d14da 0x384605c3f3080e 0x5dc3b88761181b 0x992607c6f302ef)))))) (q (q (q (q (q (w 0xb245ae8c118a2e 0x17bc5af86ad094e 0x6d41684c13875e 0x17dc32d8655055e) (w 0x2fe460746558bde 0x28e43d346f38de6 0x94a607c5390a7e 0x7043294c15853a)) (q (w 0x38460346538562 0x166a603c3050f1a 0x301429f853d0486 0x27d260bc0f51816) (w 0x305c1828be701b6 0xc145368be7180e 0xfcc20384090712 0x2f9e59a86f317f6))) (q (q (w 0x128c2da8bd706dd 0x24345f34bfb8942 0x1845374be78de6 0x1c0a5f3cbe7018e) (w 0x4c426e4c0788d6 0xa6c0ac8252982f 0x1d7406481769833 0x2fda0bbc6f317ce)) (q (w 0xfa41a946f38546 0x26262b7898897ef 0x14a260dc2031395 0xa4c2a846718ce2) (w 0x2fa60108be88aa3 0x6820c9c01d0325 0x166a0d0c01d004e 0x20e260ec53f0a7a)))) (q (q (q (w 0x217260fc539124e 0x30860aa823f029e 0x308e2de82790bb5 0x309623984610d05) (w 0x27d25d9c2971765 0x309e20384090712 0x30a606881531135 0xa0e12f82830b35)) (q (w 0x2b20dcc1b90f19 0x12845dd40ad81c6 0x30ae1c5854e9777 0x15bc2934c2d8b9a) (w 0x30c60ba8520985f 0x280a619c66f0c55 0x30bc4184a0381c6 0xcd261ac16d02ea))) (q (q (w 0x23942f34c3782ea 0x30c428f85610b2e 0x72c16a48e582ea 0x7360e581cc85ab) (w 0xb4a463c1cb118d 0x72c49a42d38396 0x24860e58920926b 0x22124dbc1cb136d)) (q (w 0x72c11948858396 0x27560e589d48467 0x3a4f1c1cb13c5 0x72c009400f8396) (w 0x5e0e580168027 0x182a3ccc1cb0f31 0x72c28e460b8396 0x27960e589e48a3b))))) (q (q (q (q (w 0x1a371c1cb0dc5 0x72c4bd40078396 0x78e0e581e292f7 0x2c6a1ddc1cb0775) (w 0x72c47f4b1b8396 0x51e0e5814691ff 0x20e20e5c2450505 0x30bc40942838f8e)) (q (w 0x28fe2dc8a3e9863 0x18f261cc00f0e11 0x2e641574c3b858e 0x28b62fa8a2c987b) (w 0x173261fc5930b8d 0x5c3644c4188ee 0xf5458d800f1887 0xf543484b1b87c2))) (q (q (w 0x4c36b4c4587c2 0x2f9a623c00f002e 0x2fac1b74be78316 0x101452380b90626) (w 0x31261f98a33080e 0x140a625c5771269 0x6d42e4815f14ba 0x165c12282d1187a)) (q (w 0x18a433186570b26 0x1a0c1b78b2304ca 0x25341898b870096 0x30c06384051892) (w 0x125c34e80e11332 0x9245f383f30936 0x18f412b8c1a82bf 0x30f42e5854913da)))) (q (q (q (w 0x17ac2fb82450c9a 0x1a7427783310b36 0xb04464425781c2 0x12c07b8265023e) (w 0x1c7412b8b5f12d6 0x38434e824904ce 0x2e4061894d1466 0x30c38283f3080e)) (q (w 0x2c9c22783f3080e 0x10144a68313075e 0x5dc1f9815f0d3a 0x95e196841882bf) (w 0x172e1f9890d080d 0x8fc591415f82be 0x8e44d389d48caf 0x232662582f88cc7))) (q (q (w 0x1c4260dc13b0e21 0x30c38f4c3d8186 0x101c0af8bfc9893 0x30e20afc90d07e6) (w 0x101a5fec0170026 0x2c1a0afc3f302be 0x16a44864b0782ce 0x1aca0afc15f10ce)) (q (w 0x278a359c00f002e 0xb7c0e64c4b91da 0x17c40728a8685bf 0x31361638a0305e2) (w 0x313e5498a630c79 0x15142c987a90a11 0x313462747a98b92 0x313e2a485cc989b))))))) (q (q (q (q (q (q (w 0x2182628c29f0b99 0x21865eb85cd05ca 0x3dc2fc80410831 0xfcc09880b9178e) (w 0x291c24b849b06de 0x291e1f984050052 0xfcc202838b10c1 0x314e2c9824c90c3)) (q (w 0x10145238383182d 0x57c523c86707e6 0x315e34e8b2698ab 0x25ac2838bf316bd) (w 0xfcc20c86891526 0x1fac58d83568a0f 0x38418880f700ae 0x18e262cc94d065a))) (q (q (w 0x1b41ab4bf397e6 0xcb418887eb1636 0x316409686f9129a 0x1be61f984051036) (w 0x13d428a863f0d35 0x280c5a2859b058e 0x1ac462640a38146 0x38425388610d5e)) (q (w 0x10141b1835f0052 0xebc4a6486187e6 0x2d7a626c3f31637 0xb94132804b13da) (w 0x1064051850701ee 0x2f145fa868901c2 0x31546268b27089e 0xfcc20280290d3a)))) (q (q (q (w 0x21840af8a9310ce 0x219c34e8c5502be 0x315c22186f88147 0x25341d78c5502be) (w 0xfcc0518be70eee 0xc4c2d688268a0f 0xfcc20280a30a0e 0x3c0098c428a0f)) (q (w 0x218628a817e8df3 0x27b6147829b0c79 0x28c5e2c0c90f25 0x28e1f98507080e) (w 0x1722283c2a50e01 0x13c2621c4ff18a6 0x2692584c8771612 0x25865af804b12c2))) (q (q (w 0x1b45cc8b530db5 0x17c4122843f17e6 0x25842778bd50b36 0x2c9c22787110e16) (w 0x2534070832d075e 0x5dc2d8841107fe 0x2e40618a330d3a 0x10141898311080e)) (q (w 0x1c7c0af8a4707e6 0x57e1f984070186 0x1c4a0bbcbeb12c1 0x101c06180a30b4a) (w 0x1e22051c15f07e6 0x25ac557415f8192 0x1a7407080c701ee 0x119c2688469088a))))) (q (q (q (q (w 0x266221fc0a30936 0x2c9a21fc43f0d3a 0x1114227c3f31636 0x1c7405184730d3a) (w 0x113e23a844e8db7 0x1a7405184450db6 0x31c05c817688eb 0x129c1c486b50812)) (q (w 0x256407083af17e2 0x28c22283f30e22 0x28c222844f0b7e 0x28e21f84750d3a) (w 0x1c4202cc05901ed 0x8c40e6417788ee 0x113e0d6843f8452 0x166a07fc0ff1819))) (q (q (w 0x312407f447590c2 0x28e05187d717ce 0x178236dc23905f9 0x4c00c4861878a) (w 0x2ce24b0c00f002e 0xbba4ccc19517ca 0x16dc22942ef8c0a 0x291e0158c268c0b)) (q (w 0x1aca051c0a31669 0xa6c5b546b38026 0x264c38f4aaf8056 0x2c9e4eb871e9637) (w 0x2cba5b5c1fb02fd 0xb9c5cb4b2f829a 0x2c8c025859704ca 0x253405c80c70bf2)))) (q (q (q (w 0x2fec1f980e11326 0x16d45eb84a314e2 0x2f9c07f42e78146 0xb9c2048305172f) (w 0x264c38142e787e6 0x2932173c2e717ab 0x1a7407f4a4d8186 0xb9c5268be717cb)) (q (w 0x1df44868b9685cf 0xb3c23a42e785ce 0x11d613082630ba6 0x23aa173c2e71669) (w 0x31c2fc4a4d88c2 0x7441794b978172 0x2fc6101856a97d7 0xbaa5f9c1db0499))) (q (q (w 0x13a25fdc5d91702 0x29141754c0d87b6 0x93c0ec8160989b 0x166c28a833498ab) (w 0x98431885d30cf6 0x128c209847504c6 0x8fc0518be712b2 0x2cd417383f30cae)) (q (w 0x99c09d86628147 0x171423b871685cf 0x28c0dc853f0a72 0x14fc1f98ab08373) (w 0x28e0dc80a30a7a 0x1c6a0dcc23f1839 0x26c43c04475931a 0x198e061871a8ba7)))))) (q (q (q (q (q (w 0x28b24c6c0c30031 0x2f9e1018ab183ba 0x129a4b6c46912d9 0x198c4ce4c57875e) (w 0x2676051871b07e6 0x232611c88c90bcd 0x28c62cc1230e35 0x303625d8c0c98b7)) (q (w 0x28c62d8acd0e35 0x1dfe261877e959b 0x21c6051899d10e1 0x2d7a4cec5f116fd) (w 0xcbc20d4c5b8096 0x21c62d1887098bb 0x26c43c84c5f8f02 0x317e4388c5f0146))) (q (q (w 0x172a630c495110d 0x1e4c62f878708d2 0x28c3c8859d10e2 0x47c42f487190e2) (w 0x9ac56687aa98bf 0x2b36051887104ce 0x2432631c03f163d 0x48c3814c65959a)) (q (w 0x1dec0708c6501e6 0x21c4051879104da 0x15e42f04871959a 0x155418e8508959b) (w 0x132e265877e98cb 0x252a3bfc55b05a5 0x2ff2633c703121a 0x2bea634c487091e)))) (q (q (q (w 0xb2c6264c6b847e 0x31b62b08528989b 0x316a637c02b131d 0x10644268263075e) (w 0x81c0c44c5b87e6 0x31ce0b6826298e3 0x31d623984611151 0x28d227cc4f90811)) (q (w 0x31e61318c7783f6 0x2ee42a74c7b86aa 0x2c9659284d69773 0x31aa63ec3e30b19) (w 0x10f45324c7f81c2 0x32064eb870494cb 0xd52641cb0f14bd 0x38442b884905ca))) (q (q (w 0x321e08f80f2990b 0x32260a4814b0355 0x1c42645c9d70e15 0xcbc5b749d793ae) (w 0xcb46364b6f8662 0x309c015840898db 0x119c47d4c8d84a2 0x10242038003191f)) (q (w 0xa6c0b04c91991a 0x323a649c24f04a2 0x2abc49f40018002 0x30ea557c0c9049e) (w 0x291c1294c3b8586 0x7c1294a47931e 0x32560ec8652991f 0x31fc4384c9784f2))))) (q (q (q (q (w 0x326e067871e9933 0x179264ecab90e3d 0x2cd424a8c9d170a 0x217a64cc8711932) (w 0x327659a886709a2 0x54c6104c9f8192 0x95e12b85249843 0x328627781550a05)) (q (w 0x17ca651c12f15d5 0x55448745f3825e 0x2592653c829194b 0x158404a4ca981c2) (w 0x14a62b885289957 0x1e1a656c55b05a9 0x6e43c645d38ba6 0x32c62b8858a995f))) (q (q (w 0x15bc59c8cad0b09 0x274433e4cad83c6 0x27461f98407164a 0x2c9629a85a50e85) (w 0x32ce3b785a50e95 0x32b458acb151051 0x15ec2934cad8b4a 0x1e2429a875c8af7)) (q (w 0x93c08380ac996b 0xfcc0678407191a 0x9241394107847e 0x32de22c8a48991b) (w 0x21f44268407092a 0xffc38d894b1032 0x198c07083f30822 0x1694412487d8b3a)))) (q (q (q (w 0x32a60ba8ca89973 0x154a65bccb7080d 0x90c6134cbb87d2 0x16944084c2794e6) (w 0x32fe29a8712997b 0x32fa656ccad1965 0x32ce05180c30b4a 0x10441ff813b196d)) (q (w 0x32f4659849507e6 0x28c29a8b35093a 0x2c94299818b195a 0x4c35d4b258146) (w 0x27d2656c017001e 0x22e2604c8b91812 0x13f6051889b09fa 0xfcc5388caf01fd))) (q (q (w 0x1674592890d195f 0x13f243ec5a910fa 0xcec2944b258192 0x1eac592877a8a53) (w 0x1e8a659c87d0b3a 0x21f643e8cb30b4a 0x15ee0e688ff0af5 0x21f247fc3d71961)) (q (w 0x8bc4cd487d8b52 0x266e2988ca0845f 0x2a42650c26f1361 0xb245c44a918a62) (w 0x32ce0aa88f89963 0x297265bcca90fc5 0x48c3884a5d88b6 0x31b60b68c6c997f)))))))))) (q (q (q (q (q (w 0x176c2eb82c51235 0xb7e16e82de9983 0x330e031812d01f1 0x1022662c5f713d9) (w 0x664884070002 0x932648c05d01ed 0x10c45ac4cc7829e 0x22c629888b096b3)) (q (w 0x27d23e6c3090f99 0x14cc5c549f5860a 0x2d7e1838b5e9717 0x2b2602c3071809) (w 0xc1447d40ad848e 0x2e1e1838b8691f7 0x2dba464c2671191 0x32ec5604b6f860e))) (q (q (w 0x296e0bd8a5a9583 0x19521f8c60307e1 0x1f345a1465584f2 0x316e5388c5a9687) (w 0x3012609c3071825 0xfec0564c058082 0xb0424a8b1c815b 0x1c0265dcb39138a)) (q (w 0x4342054cc98246 0x1e5457e881c9997 0x21f462c885e95fb 0xf540074ccd8b3a) (w 0x40c14543e187c2 0xa2e0a982508207 0x14a447f82070309 0x259e4b383568a53)))) (q (q (q (w 0x1bfa667c05706ad 0x198c6664cd18186 0x3356122863899a7 0x333264dcc9b0f29) (w 0x12c5af4ccd921a 0x31c070894d04ca 0x30e266bca0307e6 0x1e662578799002e)) (q (w 0x30e666985a31999 0x1d2c3b6852f0edd 0x3241728922999b 0xec426d85d70bba) (w 0xfcc24e88e70752 0x119c22d8b868753 0xfcc20b804913a2 0xfcc24e88e70752))) (q (q (w 0x164c064800088b7 0xea42868b5b0bae 0x28c1f9849d11ce 0xea61ea8af28003) (w 0xfcc20a832d0a49 0x239e4e284950ade 0x248e61c80a3199a 0x248c58a8c7f10f9)) (q (w 0x32d2491cc390146 0x30e405189230b52 0xe0c4fa49238b4a 0x2bce2518cd693a3) (w 0x2c5659a80e11816 0x130c21f81c70af5 0x15bc4e282dd0a4a 0x52c29341c79672))))) (q (q (q (q (w 0x21f457e856f038e 0x326c27e41c79246 0x262461c88290f2a 0x14bc41941c7838e) (w 0x14bc3c5443f9052 0x225c40944fd8f12 0x225e5928c388af7 0x225c32b81070e25)) (q (w 0x71c27e8a7307e6 0x2eea083cc390146 0x11fc4b18415178e 0x101c1888389062a) (w 0xfcc1ff80c91172 0x32ba0e3ca730b62 0x62c1648b1d15e6 0x142c43e81071246))) (q (q (w 0x20ac22d881288ff 0x11fc27e8a730a5e 0x30e443e81070146 0x2084000881088b7) (w 0x13f422d8a73103e 0x21f408380a308fe 0x71c3f140019872 0x41c2df852f1056)) (q (w 0x28c23f84fd10fa 0x71e00084cd1872 0xb9452484951289 0x30245578a47023e) (w 0xe2422c80df01b6 0x57c45c84071816 0xffc20881c71042 0x248c0c585b107e6)))) (q (q (w 0x28c23f84fd14e6 0x461c887d020e 0x8fc46787108003 0x62d28000820f) (w 0x20afc50d0829 0x14bc3a340018b52 0x14bc3f141c78e86 0x30bc3ad445b8fc2)) (w 0xc3c292447f8296 0x36e06d80f28caf 0x3064129815d0e9d 0x1b9629a86e48e87)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(2,144296340689158281091032394228289358675972),(3,9408708773487171616928),(4,1026920227353051177),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496796),(22,468430992672219143),(23,7674638256168252850309),(24,66498890031625530464845957),(25,828759099802173573),(27,66800826099900788803485832),(29,108312969494662),(33,1116961435118477405),(40,423386198426525717),(41,122060287959175),(44,17593662578695),(51,7674750854956036792455),(58,563005484933161020),(59,27491079413798),(61,1035950524204638342),(62,2751725575),(64,1040449725718405270),(68,53332488609824),(74,136905171460193),(75,122604070322238),(80,85232664866591971570057243),(81,66527433515093),(82,68725651497020),(83,1270064574820999191),(86,47830500802579),(105,225202523840102409),(109,47830903455763),(120,56631627472937),(125,69823350874150),(127,3911101603527679868948),(129,120409275465915),(131,1008859098793910325),(136,50583642480708),(139,12147720276),(147,292766964349378577),(159,15944260919304),(160,140201625723056),(161,563003285440184340),(162,990910679572062229),(163,9408978994413220372642),(171,3837377684775725506565),(175,4095650118955552137298),(176,10773348923201055662084),(177,10773348927599370608644),(181,1026919682631049348),(187,1008875042450939989),(191,10847144907794660253702),(192,1013430876733251744),(193,69823878703367138647023751),(194,95668787273862),(195,126455112851590),(196,126455515504774),(198,292768064666509353),(201,468396903785209861),(202,140203236311206),(208,468400752277233669),(209,8191327264457340993574),(216,116553870123029),(220,7181320245),(224,1806001728584532012),(227,1035953269560516713),(229,53881573171238),(230,102266259734690),(234,68725651152941),(239,572024229395554336),(241,1148544911525945506),(242,1067459227310989472),(248,981902380337037398),(251,69826370846779),(254,3355828239),(265,900826040695693328),(268,35737282355232),(275,17114579151),(277,57181517570055),(279,936844940499099784),(281,869298094524874897),(298,58830852235300),(299,1071983710746329110),(300,981897982156210240),(301,68723839295520),(314,1148544912331382946),(319,572024229395554366),(320,262474118076930293647676858374),(321,16912310364),(325,238718270792957957),(345,307041168527758110209454997532),(347,4685909891720273322016),(361,106115691282594),(362,1148524020670759074),(367,140200551743650),(371,1013416031178530978),(375,257522661737749244834262409248),(385,80273342496835),(389,216060880781411),(390,887298196832829572),(391,896305396087570564),(395,1459212463857246212),(396,1459221259950268420),(399,7969930301278451204229),(403,954875284611965060),(404,1026932878649892996),(405,1026937276964839556),(409,1468220762757849094),(410,1468229558850871302),(411,468429892288651341),(418,963883583378350214),(419,1035941177416278150),(420,72241804197143180798927044),(422,414377898519330836),(426,5838979125),(432,905332389907144840),(438,33539064479766),(439,15053020595190753755202),(441,923326993851793540),(442,563007134804648013),(443,932334193106534532),(445,1148556458747240655),(446,986377388634980484),(447,119860593524899),(450,53332622811168),(456,127008023109777),(460,15973589168),(465,15503270023),(466,130303671771268),(468,8302025743848468717728),(477,65894390187793823386845316),(492,8781650092015966797969),(495,68725181653069),(496,1013429776953188485),(504,38387896237737305700835372),(510,14351972260597132320786),(512,17114652870),(530,118761685573767),(531,999917878962102407),(535,1121518367436087446),(543,9371981942711529709673),(544,614086269754247217548077826193),(548,441403896880578610),(550,14757823148216879308818),(551,6862949995027451101320),(552,69825498636353),(557,1035953272043544681),(559,269902968788186869195566759980),(561,119687567270473414545522717),(570,9150157086440144150593),(575,15503483006),(576,572025876515348512),(613,1148554259388268664),(618,33551602663459632861003820),(632,544992186539229222),(635,13960085613),(636,3726688205987186515988),(638,8486529193585601749044),(640,722988418740655753939327975428),(643,756673461237555240),(654,1148539963723579554),(657,17114800359),(660,1040445326866317446),(662,122060220710935),(672,2150190453584585937947240675246101),(673,32038969451239472898433028),(678,1639378441399468076),(679,1639370194458083372),(680,68726725025851),(681,139103590547632),(687,1135037413527748780),(692,14905446628855839596585),(693,1648378493358686254),(694,1648386740299874350),(697,563003286044024861),(701,8486529217774857560160),(702,1144045712428351662),(736,571992890025566240),(737,140203706269889),(741,98962221228117),(745,1121497474365390900),(757,1751936540138848260),(758,563000534983155732),(759,1769950938648330244),(760,1787965337157812228),(761,53329065590801),(762,1751958533056086060),(763,1823994134176776196),(764,1842008532686258180),(765,130300651741276),(767,3252489),(768,3350793),(769,8523702366),(770,4612109407376003186714),(772,3285261),(773,1148548759816642722),(774,140203236507838),(775,468430992873914404),(776,3350799),(777,1040453574143418569),(778,563017029805285453),(779,106115624304785),(780,8523368657784785150088),(781,69827377741889),(783,3318043),(784,3350811),(785,3318049),(786,3350817),(788,3252517),(790,3350821),(793,3350823),(794,1769972931565568044),(795,14352044320389790793794),(796,1783483730447679532),(797,14499618272979467206722),(798,1819512527466643500),(799,1842030525603495980),(802,53330676514864),(803,3285297),(805,17114579119),(807,563017030140698653),(809,307041168638452088749129302044),(810,20936679731121633869407526882149187588),(811,8781690599669909995652),(812,3187007),(817,136347495604245),(818,80273342496875),(820,3219781),(821,122408425186410819356295234),(822,119688342092277903713206338),(823,3318085),(824,8523287566048020906046),(825,2679109),(827,3252551),(828,3285319),(829,3318087),(831,14794766178158820032578),(832,14942340130748496445506),(833,14610298737421724516418),(834,14942268070955837972498),(835,14647120165776485146642),(836,563017029805154349),(837,121502545084448),(839,4161232934),(840,1144034165945630846),(841,3318097),(842,1004420928631717972),(843,14647264289761727758386),(844,15052948535398095282194),(845,224307217989731),(846,67),(847,563003286044188704),(848,2150173130585465956269840052797468),(849,1148524020469530800),(851,3318109),(853,563003284902903825),(856,3318111),(857,981897982156013608),(859,3252585),(860,1026900988382969956),(861,109960961769604),(863,954843394345042004),(865,864771401797632064),(866,2990417),(868,1134987379439861884),(871,1143994578694602878),(874,963850593599782998),(875,1035908187637710950),(876,1008886589873487968),(877,869299194304995488),(878,657604719426961424),(881,106115355779234),(882,4464598510126361813012),(889,563017030409134125),(890,53332488618001),(892,1135026966690889852),(894,139103322087600),(899,436899746557763616),(900,810728206269186100),(908,4685941425714160476201),(912,3984965149812410720297),(913,544996034964398118),(915,544992186538844167),(917,140200686092433),(918,563007134804615245),(919,3837377668281373466665),(920,9187518998432538239112),(922,122060219670551),(924,15053034108739421585474),(926,544994935452770340),(927,138542827675701),(928,68726255427661),(929,2150185501824687082370019671310342),(930,60480052568105),(932,53332622876701),(933,1035953266741813289),(934,562985691710226461),(935,2150098844208105591415719610859524),(936,8486529173794392449040),(938,55528894308372),(940,123314344747336099095494722),(945,2150098844208105591415721020260358),(953,46732801130504),(959,1139541010806202530),(967,1652879341253935148),(972,77077323039681759478710324),(980,69218234859624297375694901),(985,98964435640381),(987,1013431976714764495),(989,1148541614803321039),(991,17114521793),(993,1747442840008957956),(995,8389484636),(997,8523395679932774948887),(998,32039670540121858879045636),(1000,1116972980930379896),(1002,118761685901513),(1004,53332018757661),(1011,68916741666347340694356100),(1020,981901280825409620),(1028,127006881939590),(1035,1008926177124515936),(1041,56631157776425),(1046,463926290513526825),(1051,572018181947047958),(1053,2150170653798360943369593620054020),(1055,972891882211819653),(1059,463924093772251215),(1060,46732801212438),(1061,69827377741886),(1062,51682885672982),(1063,563009333223923780),(1064,69825297276990),(1065,112163407962244),(1066,46733271195701),(1067,5704745013),(1068,1148536666665377993),(1069,468430990793293846),(1070,172881056695185275556332245608118544809988),(1071,5838733332),(1072,140202632405191),(1073,51682885484566),(1074,4161183766),(1075,50583374045204),(1076,1013428127551529110),(1077,68723033915421),(1078,4362510365),(1079,126456656355462),(1080,761165517469425716),(1081,68916741666351189388239046),(1082,1134995625105686592),(1083,495453140528439366),(1084,977380083239649332),(1085,977386680309416000),(1087,8302025743298780012704),(1088,9408695258289840373902),(1089,12950091770787864870978),(1090,1148544913472061602),(1091,17114579137),(1092,127008023060646),(1093,1040450275608436886),(1094,123709555400854),(1095,572017632124526614),(1096,1148536666665328775),(1097,69827176415297),(1098,136903694655657),(1100,8117540287063462060180),(1101,3557064724),(1102,16711122996),(1103,139104864895060),(1104,16979525716),(1105,10133700628),(1106,139100301197364),(1107,16979230772),(1108,262470492037476332793191841836),(1109,563017029805252677),(1110,7933005284632488460420),(1111,743151119899574340),(1112,463926291520200745),(1113,139102986543292),(1114,869295894495002760),(1115,69827377872990),(1116,47834460618772),(1117,69825498669118),(1118,9335065933273479381197),(1119,46733808001044),(1120,1823994134915096582),(1121,1144045712428294318),(1122,130855844028613),(1123,8302007725051375820960),(1124,77077212224100530763669666),(1125,1071957877995151496),(1126,869295894495019144),(1128,35737684910100),(1129,572025878662783005),(1130,8411985542729007595540),(1131,4026966036),(1132,69827377725500),(1133,69823350833184),(1134,69823350849574),(1135,572025878327337013),(1136,68725651243059),(1137,45633759518740),(1138,9408839333890665005097),(1139,140203235401813),(1140,13540387581146570522690),(1141,274854729019115366590001463342),(1142,2089135),(1143,69825297129510),(1144,53330676531248),(1145,756673463385301032),(1146,477438192128532521),(1147,1067421839351357493),(1148,4026966052),(1149,32040223973969267557703684),(1150,554002134774620196),(1151,127007486189744),(1152,4161183782),(1153,1035937876733272169),(1154,562985690770808864),(1155,68723436593172),(1156,54431530385428),(1157,436895897461628957),(1158,12080291861),(1159,5704687652),(1160,8523227183),(1161,563000536660975669),(1162,4464575992129231691817),(1163,563003286044188737),(1164,7084360425570017443892),(1165,314470321470415540720478142508),(1166,69825498636358),(1167,15973613741),(1168,1135037963283595468),(1170,120411020517526),(1171,69827377856604),(1172,67626139820052),(1173,495453140528119846),(1174,563009333223923732),(1175,68726725247027),(1176,68725181661213),(1177,10804690952),(1178,869298644079460514),(1179,68725651431484),(1180,563000536661000252),(1181,382843355278901268),(1182,13422469141),(1183,46732801359908),(1184,118210788769887),(1185,12885696545),(1186,69825297104947),(1187,4021863141561068068946),(1188,136897519493157),(1189,436895898602283028),(1190,5839142982),(1191,138546787295253),(1192,1134975282328559701),(1193,436900846605959197),(1194,53332622934045),(1195,563003285574426677),(1196,5839167558),(1197,140203706245310),(1198,963849490866184201),(1199,3837386693622905561120),(1200,119860593524764),(1201,47834460635158),(1202,3557081110),(1203,7674750867053079691286),(1204,109413085282471),(1205,5838544903),(1206,4686035998007800537120),(1207,29139205685253),(1208,5839044646),(1209,7084121750183130693685),(1210,130857723101233),(1211,9371909852130196578344),(1212,810716658913746996),(1213,77077802713583267444236450),(1214,562996686222671901),(1215,563017030140862524),(1216,311992929939422362203222278210),(1217,864759852227338293),(1218,130300517253180),(1219,1013431976714698785),(1220,17114652897),(1221,68723839205405),(1222,657599221734219797),(1223,382843355748802580),(1224,218257487486980),(1225,68725315903517),(1226,4058752127208035762198),(1227,549493036985049138),(1228,140203236311093),(1229,486445391383273513),(1230,2150175607069896720337864199553028),(1231,1013428677844263110),(1232,1013430327178879174),(1233,1121447990100656150),(1234,17114603710),(1235,869295895300382880),(1236,3837386691975785865248),(1237,495453140528414761),(1238,896273507364388902),(1239,1013428676904648840),(1240,136904298799288),(1241,8302025743848334500000),(1242,9335065929974206242976),(1243,869298094524874912),(1244,1013428677844271264),(1245,1013428677844263072),(1246,1013431976379195542),(1247,15503056967),(1248,1035937873579024425),(1249,125908041703600),(1250,17114652894),(1251,130856984846512),(1252,17114316911),(1253,495453140528439334),(1254,1148541614534877334),(1255,468430992873930790),(1256,3689713644246086500356),(1257,1013428676904665224),(1258,8301904129064263057570),(1259,8264704347757563494453),(1260,69827377872958),(1261,1035896640617586749),(1262,1135033556780195901),(1263,138551887405117),(1264,17114579007),(1265,1148539962448511138),(1266,77077728904088974469177506),(1267,4021840609817492029444),(1268,17594132267013),(1269,454892702778163205),(1270,14905446628856040955950),(1271,269901155104287026273338302525),(1272,4021863141561068118101),(1273,34088216174613),(1274,3689691126247949647876),(1275,490942942623146004),(1276,563003285440167968),(1277,69519728665474378209755270),(1278,56629211316271),(1279,56628204453895),(1280,2150190453584585924434242635448324),(1281,5838979091),(1282,507923),(1283,10805764116),(1284,572010485097168925),(1285,572010485097603104),(1286,17114521790),(1287,47833453936662),(1288,207993875794555023565875363844),(1289,807170154911494033511581073447),(1290,130857387614409),(1291,139101979844796),(1292,468430992672694351),(1293,468430992672604201),(1294,10805649428),(1295,292766964148076561),(1296,122060287959063),(1297,140203236450505),(1298,27490542338055),(1299,1148538315999994054),(1300,5839044627),(1301,16912310332),(1302,262462633392378466706752110620),(1303,46731995906053),(1304,2150158270771006118239077111218180),(1305,55531511914501),(1306,38085074315869460290191404),(1307,5172484903928873652258498637430822),(1308,563017030878896181),(1309,136903493492920),(1310,436900846606229533),(1311,68726054076475),(1312,68725651243067),(1313,68725651234845),(1314,69827176046639),(1316,74961702850860256048349344),(1317,8302034751047723458720),(1318,20771439044079435217917081348699865134),(1319,1013428677307343008),(1320,129756332163183),(1321,8707800048278948495422),(1322,1067410293204492356),(1323,139102986404013),(1324,4094124070),(1325,57181517258799),(1326,2515288691101253948370709012561964),(1327,129757473218736),(1328,563003285842878496),(1329,563000535318634528),(1330,1121520017173192864),(1331,32038895664264827462058000),(1332,1013431976379097248),(1333,32039854998555396720312336),(1334,52232909922324),(1335,5838635016),(1336,712771),(1337,5704802357),(1338,3099395315889445421062),(1339,35738289143837),(1340,999917329072070806),(1341,56628204609558),(1342,53332488618013),(1343,68725986992195),(1344,29139205857302),(1345,53329870954518),(1346,468430990793490473),(1347,3288719382),(1348,53330676203540),(1349,140202632265903),(1350,1004420927289540672),(1351,1013431976714739913),(1352,486445391383175204),(1353,68725651284027),(1354,262473817100029646078455365636),(1355,68723839320093),(1356,1013431976714756297),(1357,1013431976714305681),(1358,68723033743380),(1359,140203236384969),(1360,544991084745760809),(1361,123153825849411),(1362,140203236393136),(1363,486445941273698372),(1364,184724061036560),(1365,468429892825489444),(1366,53881573187643),(1368,269902967459890680502558244892),(1369,8187830325),(1370,1148548761964372158),(1371,140202833731774),(1372,46733606690845),(1373,1040449724912828550),(1374,140203706294462),(1375,17114456254),(1376,76472860093848946206097584),(1377,4026966045),(1378,16979230787),(1379,14227628085),(1380,69823350931504),(1381,47834460495904),(1382,140203236507855),(1383,69823350931488),(1384,8389042205),(1385,1076417492459208774),(1386,1148541614534819985),(1387,1148541614534877319),(1388,1121523315238314152),(1389,1013430876934611104),(1390,1121523315305422983),(1391,130857387212871),(1392,130855843733649),(1393,5838733320),(1394,572025878663061569),(1395,1148541614467653792),(1396,129756332302505),(1397,22542136016913),(1398,382828510462582801),(1399,9408852908468806017232),(1400,1013428677374501024),(1402,1139534415481462938),(1403,140201759989950),(1404,68725181423645),(1405,69823350849558),(1407,563003285440045109),(1408,51682885648403),(1409,129757741613093),(1410,69521425955105635424600198),(1411,125907236135081),(1412,906210194384796718875747663942),(1413,17114603727),(1414,563003284097843253),(1415,71637267500358471861739718),(1416,51682885287958),(1417,17614360195767043513140630773060124676),(1418,314468810276292576331453448254),(1419,314468809833471633322033012780),(1420,563003285440069692),(1421,1143983582973976661),(1422,6308945982),(1423,252559716987521837668862312452),(1424,563000534513369133),(1425,47834259144711),(1427,9371513511722682564661),(1428,69825498636373),(1429,35736074240020),(1430,53332622835729),(1431,1067443828376248418),(1432,8302003221451882659976),(1433,140202833797310),(1434,6308946005),(1435,17114521663),(1436,17114652862),(1437,76771438557433324471173196),(1438,140200484135007),(1439,572025879535558743),(1440,563003285574426644),(1441,20771337617170997999964174930765987844),(1442,5838782483),(1443,563017029335531597),(1444,722988418703555085364703068164),(1445,14315123789751604518916),(1446,6308945958),(1447,1148541614467629206),(1448,17114603713),(1449,35738154803217),(1450,122060287959187),(1451,123709555400851),(1452,1040455223679312073),(1453,69826371084375),(1454,69826370846742),(1455,3763487110841554223108),(1456,69827176546369),(1457,262463237744553761983627837444),(1458,8412679160296561352741),(1459,19948751844240868136501252),(1460,1319590975911280644),(1461,10847144917140509089798),(1462,139104194502857),(1463,262474421489161483201370275844),(1464,14905446628855973748768),(1465,495453140527923222),(1466,69825901010991),(1467,454892702778335252),(1468,14227513365),(1469,116552259510322),(1470,2576175536713549185944262510354485),(1471,119687567288493311217205314),(1472,1648378493358686257),(1473,3726656680787848798228),(1474,12818505781),(1475,32040297760945562395926534),(1476,56629010014249),(1477,544992182982221832),(1478,549493036447842323),(1479,69827377856572),(1480,5839044670),(1481,35738289045521),(1482,572017632325853249),(1483,1842018981268070406),(1484,468429893160902701),(1485,15089914069593136472110),(1486,4685941425713019625513),(1487,25994783133581884581265412),(1488,68726725238869),(1489,140203706294335),(1490,122604069830694),(1491,454896551270432809),(1492,50583374045252),(1493,46733808074805),(1494,69823350775825),(1495,2147647507),(1496,222855202075917003446466691076),(1497,68723436593188),(1498,8302025743299115614368),(1499,68725584339012),(1500,32947139744644019507281964),(1502,1787965338097451012),(1503,69826370871355),(1504,15089936610131060293671),(1505,2150098843603384418182525842767876),(1506,1135006070466060309),(1507,1842020080779714564),(1508,68726724976693),(1509,139104060407869),(1510,108307734503444),(1511,68725987065885),(1512,1787965340110962692),(1513,14905541226988472623148),(1514,810716658242592820),(1515,563017029469773901),(1516,11207688214),(1517,554003234286264358),(1518,17614238573116594006839822205619388460),(1519,14647106643978392584196),(1520,468430992672546863),(1521,436900846605934609),(1522,477429394961661972),(1523,2251617368972795316747496375877660),(1524,468412297619251205),(1525,292766964148117536),(1526,572025878461669447),(1527,572025877991931983),(1528,1648378493358686271),(1529,490925348289396781),(1530,68725584339004),(1531,1013428676904665284),(1532,92364681314325),(1533,906210496653136089734894305340),(1534,981897982156111924),(1535,22541464928263),(1536,3837314625581896466439),(1537,14462814842529937571886),(1538,3689691127350883926025),(1539,810701265482457140),(1542,123709823770784),(1543,105561505751093),(1544,499956188252192790),(1545,1947346557761475254684861759275012),(1546,292763115253374996),(1547,53332488618049),(1549,106113677393948),(1550,7181320242),(1551,138546988802140),(1552,2576128482901506729126833940480006),(1553,69825297096763),(1554,119688268305299409180672066),(1555,247613700556247612757293187076),(1556,46732801286149),(1557,1639370194458026028),(1558,110016861721360227189096492),(1559,17114652838),(1560,1148541061422694496),(1561,2662693),(1562,1148556451766411303),(1563,12027628455864977121286),(1564,139096274690133),(1565,1819512527936544812),(1566,123151745458197),(1567,68726724984883),(1568,563009332753956893),(1569,37782953708079374922121269),(1570,9371959419221405409406),(1571,1035947774888738918),(1572,139646433140757),(1573,140202632118434),(1574,572024227247915055),(1575,563005484933021741),(1576,563009333223759925),(1577,67623992074276),(1578,722987208043732520057752944644),(1579,12913288357932669026375),(1580,136347495440417),(1581,30830818516475327010717700),(1582,463922444504784918),(1583,10805239828),(1584,17114341471),(1585,252559716987521837668862337028),(1586,125907840344228),(1587,810701264945561652),(1588,9335065932723052249140),(1589,69823350874134),(1590,127001042673703),(1591,3136216737647807332357),(1592,126455716831366),(1593,11207589910),(1594,2535563671855448907461402672087084),(1595,38085074315869460290175015),(1596,311992928795602618697516417046),(1597,2555846079644937008643969332379670),(1598,129756131041456),(1599,69824827367477),(1600,7084112720992636764213),(1601,564568667961435045571306504368),(1602,47834460594229),(1603,10804707348),(1604,101166882300067),(1605,900788650655760437),(1606,136351858360373),(1607,270245116042616837),(1608,22542136033287),(1609,722987208486467894123423760388),(1610,307041168638452088749129244700),(1611,307041168638461097597651427356),(1612,761165517469425729),(1614,53332153114644),(1615,53332153114677),(1616,9187491969137320034472),(1617,53329065574417),(1618,55531041890345),(1619,9371972879434429931561),(1620,56630687735849),(1621,136904700715105),(1622,119860593524936),(1624,572013781887393833),(1625,55529364168745),(1626,8412526037911579992116),(1627,1035937871296897065),(1628,139104864895076),(1629,17114652759),(1630,139103254118496),(1631,123151745294369),(1632,2576168108166656024956687278940204),(1633,35736879530001),(1634,2150098845719558045365482201071620),(1635,270245118056177705),(1636,92363339137057),(1637,3136252770842604445716),(1638,1035953269896061033),(1639,936859236700815369),(1640,10939441173),(1642,1783483729977917484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754804,get4 s2754804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5aa43eccc90ebd 0xce0d5803303d2 0x223a104c2090399 0x123438648978ac2) (w 0x248e0f381cc919f 0x291e14882a10c79 0x12841fc85bb08a5 0xa54153863c955f)) (q (w 0x2bf610d88f095e7 0x2e42592c241049d 0x3845ae856115be 0x229a56fc0e117b2) (w 0xb2456f4bbb8002 0x2c7a604c77b17b3 0x307431a4c0b87f6 0x5fc58f862f07f6))) (q (q (w 0x7c4b581d904f2 0x98c53788d703f6 0x1a7411f889b06aa 0x31b44474c1981c2) (w 0x32be48e8b111937 0x8fc44d80d31831 0x142c5378bbb01c2 0x105c1678c0a81a7)) (q (w 0x38434e8b1d1622 0xa6c5f582529817 0x33264a180f297d7 0x32be24e80e1195d) (w 0x98c669c04b0835 0x4c41764cd781ca 0x324606f8c9099b3 0x3040708c6b0e09)))) (q (q (q (w 0x1c2a604c0d31812 0x233c273870d086e 0x106c08f84950e22 0xfc02580f7123a) (w 0x1a74000818b163e 0xb3c11f80e104c6 0x53c00248cf86aa 0x93438b870102aa)) (q (w 0x1611f869d051a 0x1417d8caf1835 0xd5416082cf059a 0x30428588cf04e6) (w 0x302406980b7018a 0x2c446698c0a800b 0x1445348cf81c2 0x30438f859d0002))) (q (q (w 0x2e1459c400581a6 0x12445fe4005800a 0x160028bba81a7 0x105a069c48901a5) (w 0x2eee250848987f2 0x2402580c3fb1601 0x2892604c2cf02de 0x51412940e581ca)) (q (w 0x27aa0a2c1550e5e 0x90c53a40cb8196 0x30442f4a2584a6 0x334e29788209817) (w 0x220266dc0e11505 0x8fc53d40838106 0x17ce07085f29103 0x337615e82d5028d))))) (q (q (q (q (w 0x208a66fc4af1389 0x2afa670c5e7092a 0xf542714abf85b6 0x2be05780d487ab) (w 0x2b3206ac3db15e1 0x21c1e44acd8972 0x2cf2043c5290676 0x7fc45443c98582)) (q (w 0x338e09287148a53 0x13725b8ca4716e1 0x8645b84ce588de 0x29ac02f85f88433) (w 0x4943814b7186de 0x1d14078856c99cf 0x5d45b94ce98d96 0x3e400d811299d7))) (q (q (w 0x2894397401b817e 0x2f1a089c155174e 0x1844f44a2580c2 0x2f1e030896e93d3) (w 0x20f215bc2b709b5 0x38420b46038c06 0x127415b4ced87f2 0x2fc65f885d6856f)) (q (w 0x2e1a677c59110a2 0x2e1e20a84170092 0x104e196841312cd 0x17e24b3c0e317bd) (w 0x33925efc0c5016e 0x19ec3184ce5879e 0x33ce2d284fc99e3 0x33d6588850f0835)))) (q (q (q (w 0x33de3d2852f0f45 0x17d267cc5a90009 0x58431385eb0f92 0x7d4120824301be) (w 0x93c0798beb04a6 0xa7406082f305da 0x323e64780f88f93 0x1f2614e80c10f92)) (q (w 0x291a67dc13b0ebd 0x4ec0c04cfd9182 0xf5c1f1800e8303 0x37c198841a99ff) (w 0x1f2609187c89a03 0x2e444ca85d50835 0x854564499581c2 0x341606087149a07))) (q (q (w 0x341e11285f50c81 0x12684c0c10e15 0xb342ed40058492 0x10c420f4d0b8b7a) (w 0x55412a4d0d896a 0x5c3324d0f9042 0x107a688c013001e 0x14cc28d4d138856)) (q (w 0x101a68ac53d0a76 0x5bc5e148e391c6 0x12c424284e49787 0x2f0c4c8826289cb) (w 0x345e11f80b7018a 0x149268cc17b1395 0x1b8a4b4c52712d2 0x269c4db89d5056a)))))) (q (q (q (q (q (w 0xfa42d387da856b 0xfa43ee49a78002 0x269c22b811b0846 0x46e24384e709c6) (w 0x1e724d3c053068d 0x169c3f749b78b4e 0x48422086e893ab 0x1e0c3868c0b023e)) (q (w 0x16c424389d50b4e 0x1f6a220c5bf022e 0x46c22084310856 0x275601e80f88883) (w 0x1e1215ec2bd14ad 0x228252bc7830002 0x1afa450c80b1872 0x4439d85a70002))) (q (q (w 0x110261cc015001a 0x30438744418962 0xf5625983d49a37 0x292a5edcbdb0bb1) (w 0x2fda525c4310966 0x5c007830d0776 0x200a68ec4310026 0x347e3b4880b0a6a)) (q (w 0x34860f880010ff1 0x29a2691c4ad0235 0x21a2692c4b70276 0x1492503ca4b140e) (w 0x3ca693c5790686 0x25c2694c0f7003a 0x140a4b8c17d0662 0x874482415b82b6)))) (q (q (q (w 0x298c5498638920b 0x3e401e8a949a57 0x26a696ca3301e6 0x154617409b827a) (w 0xaa466340558802 0x25e04b8422998f 0x1f32697c45d06dd 0x102c203803d0042)) (q (w 0x147a698c0f301f2 0x1c9c07b803f0082 0x2a1e54382f08e4f 0x3dc122803f16c5) (w 0x2a1c13082651a52 0xc3c20f4d33940a 0x34de051879e9a6b 0x22da69cc561167d))) (q (q (w 0x10cc2d94d3b892a 0x164c47b85089a7b 0xa7c129824f029a 0x34fe0608b2a91ef) (w 0x350600085a70fe1 0x14aa6a1c9c51089 0x351639d833d0296 0x351e26284bf17f9)) (q (w 0x32226a4c5a714ad 0x72c31a4c898472 0x72e19987cd0cea 0x54454881d70335) (w 0x98c122863482a3 0x72c2b6802d0d96 0x2a45cf41cb8146 0x2e2c132825f0082))))) (q (q (q (q (w 0x72c0ba8a5b17c2 0xcce3d988d88153 0x1292548c38f0d41 0x12d42f048839106) (w 0x352e1648b5c973f 0x353625f84c506fd 0x22a26a7c5631105 0xfdc2034d51875e)) (q (w 0xd1a6aac0bd1aa7 0x122c4d943bd877a 0x355e49b84069367 0x26c2509ca130a35) (w 0x12d44de4d5984da 0x357609d89b89ab7 0x139a6afc39709cd 0x12141bf4d61890a))) (q (q (w 0xfac43f4d638916 0x2e406385f69acb 0x35a625680529acf 0xa1c0e182d9057d) (w 0xb6661d82f0857f 0xbba6b5c0b70bdd 0x2e9a177c4ef17c2 0x14c44d44ba791c2)) (q (w 0x11a44224d6d89de 0x35c65bf84d89adf 0x293a6b9c5a10ffd 0x3a43674d758276) (w 0x12ac26b4d7781ce 0x31ce11f8c728957 0x2b6a1a1c343133d 0x75c1794adb8916)))) (q (q (q (w 0xe2c53a4d7983ba 0x35ee14b8bc294eb 0x23e466380b7018a 0x35f611f82631136) (w 0x89239cc63f0e71 0x17dc32180df00b2 0xbb40fa863d0c6a 0xeac1e8405985e6)) (q (w 0x9826bfc4dd09b2 0xa940934c7998f2 0x36062568422824f 0x32e25fbc33d17ed) (w 0xa945674cb98b3a 0x11a41ef84dc9b07 0x15762ae8c7c9b0b 0xeee1dd8339001d))) (q (q (w 0x2ff263ec48517f9 0x7321f3c3e707ba 0xe646a342118422 0x11644aa87029b0f) (w 0x3a40738d3492ab 0x119c3e64d358846 0x362e25b84e69b13 0x35726c6c26d0b65)) (q (w 0x363e219878107d2 0x8426c8c9590f05 0xa1c2c6858b03d6 0x26ec56d8c7c83d7) (w 0x15f2108c42b1b16 0x2baa116c583045a 0x47c09e86e1121a 0x2bae21a85b2827b))))))) (q (q (q (q (q (q (w 0x31f638181250d3d 0x1d126c5c2451785 0x361a4e4c2db1392 0x1c942b789c503c6) (w 0x1e4457587809b0f 0x167c4e487889b27 0x1e2c6c9826d0eba 0x268a4e4c7911b0e)) (q (w 0x1e143c880e118c2 0x172c3c149c99392 0x3844d145cb8f0a 0x27243ca8791093a) (w 0xb341678a2c9347 0x361e2b088b698c3 0x2c3a116c22d0b19 0x135c1e5822d135a))) (q (q (w 0x5d429884ef0faa 0x1e042d08ad90f16 0x1e144e4826d0eba 0x1f5627987911346) (w 0x1e443ea859f0f11 0x26b64bc889c8fab 0x125420f833d0f01 0x268c3c289ad0faa)) (q (w 0x14c44e74d938f22 0x167c20f8789065a 0xcb40d14d9582ea 0x364c6ca878a8347) (w 0x1e144d687d5092a 0x1e44136875d1346 0x1f542d987908fab 0x1e1424e8c7c8fab)))) (q (q (q (w 0x268e3c08879086a 0x1f524d6c12f0dc1 0x22744e487951346 0x363c3c347d58f22) (w 0x1e0a3eac7910faa 0x1f543c285a117aa 0x1e4a3eac791113a 0x10524d1c00117aa)) (q (w 0x1e124dfc8b7137e 0x268e3ca89a30992 0x1a7a4e4c90d1a61 0x1e4c3c38469146e) (w 0xa340a3811f027a 0x5d416d82f905fe 0x14cc3ca872504e6 0x1f543c585b10316))) (q (q (w 0x8d44d1851c827b 0x4f63ca8725027a 0x4f42b789a30b85 0xf8c4e1413d8f2a) (w 0x2d6418d8bfc828f 0x13f211ac34317ee 0x1e0421582350b56 0x9ce09780f8846b)) (q (w 0x1b841a1c12f01ed 0x35c30c805700da 0x13045fe45c39116 0x184c2e183e3077e) (w 0x16ac3c084fd196a 0x170e2168780877f 0x8d43c343bf877e 0x269c5134235877e))))) (q (q (q (q (w 0x1c260738708877f 0xca24d1c3e90f01 0x103c1ca834f0b56 0x289e6738786872b) (w 0xd1251bca7d0e05 0x98a1a2c40100aa 0x2f562cc83f71786 0x1b8260bcc170ef5)) (q (w 0x1e1a63ec3ed0dea 0xfb41f486e10dea 0x1bd63c084590796 0x27e2630c2c918c1) (w 0x8c07c4d8f8262 0x2cc2011c05f011e 0xc443c0808f87d2 0x243407c840b00ae))) (q (q (w 0x2cc638181231a92 0x1e02016c02d13fd 0x2cc43bd813b14d2 0x33ca4ffcd49096e) (w 0x1e446a4843117ee 0x1372598c5bf113a 0x351c4e24c07980e 0x254c24f8d2c99e7)) (q (w 0x854560878708d6 0xa343c4878d05e6 0x48c11a8783121a 0x352427e833d0e06) (w 0x351e2df889d0f22 0x35242b78b6d19e5 0x33cc6a3879499e7 0x16fc44e879109fa)))) (q (q (q (w 0x1e0c1e58c069a8f 0x22743c88d49046a 0x2e044784c078b7e 0x10a406b8d4b0592) (w 0x19ac3688d939a92 0x136c2338495093e 0x14bc3c6877d09ba 0x8d43c1833d0f12)) (q (w 0x33cc3ca81311a92 0x16fc44e879109fa 0xb2401f82648da3 0x2e407b86cd0be2) (w 0x10a469680d71b26 0x13645198495093e 0x4c46a4878d0efa 0x14ac0b688ee9b27))) (q (q (w 0x14bc3688d93099e 0x8d43c1833d0f12 0x13f467987951a92 0x133e2df889d0f22) (w 0x10c45988a1710e5 0x351c267878707d2 0x352427e833d046a 0x133e2df889d0f22)) (q (w 0x10a44868ce71145 0x2ba42ac8bfd0982 0x2b043c3878311fe 0x32d4267877b0472) (w 0x13f46a4833d046a 0x1b462df889d0f22 0x1b441f689ad180d 0x1dec11c8ac10f0e)))))) (q (q (q (q (q (w 0xcf465a8235099e 0x22743c884fd1a92 0x131c5fe44cf8b7e 0x4cc17846d18982) (w 0x1e1c2188d2291df 0x169426748ff9a92 0x26b601488fa899f 0x138a1f5c3eb15a9)) (q (w 0x1e1c1f4843118d2 0x4a46724a179a92 0x2ba66a48339142e 0x169c3c1846b1391) (w 0xce450b87030f1a 0x285c0948ae91a92 0x1e2c2b18339092a 0x27263818d49067a))) (q (q (w 0x15844e485e10f29 0x1e242678877092a 0xcf43c5832d0b4a 0x254c45249c99a92) (w 0x352419c8a170252 0x1e1c5f187828253 0x272409484b70b4e 0x4a63708d490e06)) (q (w 0x4a41f6823d0b15 0x16943c488770ac2 0xcf43c584cf065a 0xfb457048a59a92) (w 0x1e545ce875c9393 0x1e2443b85610bc2 0x1e2c267832d0b4a 0x22943bd8d49067a)))) (q (q (q (w 0x161c59781ac914b 0x5b4452823b00da 0x133c43b851f0ac2 0xcf43c584ef065a) (w 0xfb42d287891a92 0x22bc0d648a58252 0x273a457c06d0476 0xc4427788af02da)) (q (w 0x1e24267806d06ba 0xcf43c5832d0b4a 0x229420e812907da 0x133c50d41299a92) (w 0xcf43c584ef065a 0x1d742d287891a92 0x12dc50b41298252 0xd766a4878706e2))) (q (q (w 0x12343c1845913fd 0xd745fe83d50f0e 0x35243c3843111fe 0x1c8c02587cc86bb) (w 0x319c51989a910ee 0x34c3c1868b066e 0xd74267878d08b2 0x22743c885e10ac2)) (q (w 0x27143c584ef0b7e 0xbb45e585a50f12 0x312c3bd855b0256 0x179416087030f7e) (w 0x1e546a4835d0e4a 0x34e6a487950992 0x1c2219bca3d0e05 0x12541eac421084e))))) (q (q (q (q (w 0xd743a48702883b 0x339c1ae468b914e 0x1c0c23588a68e93 0x20fc20e47cd86ba) (w 0x1e0c4868d2c883b 0x13741e5841d085a 0x16943c4878d0f9a 0x34c3458749093e)) (q (w 0x34e6a4812906ba 0x2434092846b1a59 0x1e0c345c78d0e06 0x1e246a4841d085a) (w 0x34c1eb83a70252 0xf5220ec5a506ba 0x1a2c3c1842d0062 0x1b8409784d908b2))) (q (q (w 0xe9c094878907b2 0x352406985a507ae 0x339c1c2403186ba 0x16ec50986750c76) (w 0x15c42eb878b0b1e 0x1e343be80310ac2 0x1e541d384cf0822 0xd746a480d3044e)) (q (w 0x34c6a484c7083a 0x15d426285e08063 0x4a65f885da81a7 0x22da113c0310f01) (w 0x236413c85c517ce 0x139a1aec5b51096 0x2b3a1eac4eb0dea 0x193c38143d78262)))) (q (q (q (w 0x16c43ea877b0b6a 0x16c43ea891887b3 0x131624a8954883b 0x12cc267c48b17f9) (w 0x131622a84c50f0e 0x1e02074c0e90e11 0x1314368840f0636 0x139e0748422898b)) (q (w 0x1a2e26287810646 0x136430d812506b9 0x99412285288e13 0x126458b89d904c2) (w 0x1c2424f85298e12 0x249c06b81dd0a8e 0x108c3c9878911b2 0x103c2d385ab08b2))) (q (q (w 0x1e343be87870d16 0x35743bd468b898a 0x169c3c988d90f66 0x1a2e34584590dea) (w 0xc8c22b80b106f9 0x108c02987810776 0x1c94345840f083e 0xc9407440b1898a)) (q (w 0x2c42628423081e 0x127c15685288647 0x1e1c381895511b2 0x35c19184590916) (w 0xe042d384230f26 0x1e343be84c50162 0x1df406b85288163 0x77c24a84230f1a)))))))) (q (q (q (q (q (q (q (w 0x49446c82ad09b2 0x1e1c3c987030b6a 0xe0422c848b0922 0x1c2424a84228647) (w 0xc963c389790f1a 0xc94207c2270f25 0xf945da4325911a 0x35c0598c870646)) (q (w 0x3ca191c0b1064a 0x35c191878719ce 0xc8e05880b3064a 0x494192ca2101e5) (w 0x1b4405880b30e06 0x12cc5fe44578646 0xdc5da4491895a 0x15c37083e7010a))) (q (q (w 0x3cc07a811f0242 0x21a43c040378166 0x2c45fe803701ae 0xde19184570f0e) (w 0x1214191849109c5 0xfa422b8787006e 0x1c0c3c084570f0e 0x74c17840378b86)) (q (w 0x4c41648d3307ae 0x47c1088a268163 0xc8e2d387928423 0x138a1f3c70308e2) (w 0x1e5421584b51346 0xf9c3c34457806e 0x34ca1f3c45908ae 0x1214267445783a6)))) (q (q (q (w 0x133e2d08790898b 0xe601c839f064d 0x8221cfc0c51ad5 0x226a0f0c28703c2) (w 0x8264b780c5003e 0x1e3a2e1cd1b0f09 0x212c0948c230406 0x1a2e2da84a116b6)) (q (w 0x15362fa86c10a99 0x11f6241836308f9 0x1c32241cac50fa5 0x1eb2368c79d054a) (w 0x25f438747499306 0x1ddc4be87008f9b 0x28c3c2488d8ece 0x202a452c7830f22))) (q (q (w 0x1812453c7fb0002 0x1aca302c3f508c2 0x49a457c4850916 0xe1c45441278442) (w 0xbcc17685cd03ea 0x2ac247fca631526 0x17142e4891984f2 0x2d3420b81fb0b22)) (q (w 0x2daa4aac0e1163a 0x4fa4b7c33519e2 0x32442f8497d8182 0xe3c474498393d2) (w 0x16d446c85c717f6 0xed42da85c9088a 0x1c92474c9d91096 0x624e7c29f0b5e))))) (q (q (q (q (w 0x143c13249ff8246 0xbb250bc0e11722 0x2b4c2f44a2781d6 0x24443c74a3d8b1e) (w 0x3841324ab19702 0xa8c26a81ff158b 0x1df43c688e90526 0x16d444983b50592)) (q (w 0x2b4e6a487930f0a 0xa8c17581d70b8d 0x212c10188b695c3 0x22d613688b495d3) (w 0x2fda597c1391ac9 0x7840f54b318862 0x153629c854c83d7 0x25ba48cc5391231))) (q (q (w 0x14ec26a496f8096 0x2d6e1bf8d1c89ab 0x2a1a0a8c53102a1 0x1f1c6954a87858e) (w 0x1c9e297872696d7 0x23fa184c30917a9 0x14bc41348ff8f8e 0xfa45524bb59062)) (q (w 0x5044e18bfc9797 0x270e3c089a30472 0xe2407a8c0512c5 0x2f5645c83f3080e) (w 0x98c44d81911831 0x38405180c9047e 0x23de5e688f697c7 0xc4420187a918a1)))) (q (q (q (w 0x128c31d4403853e 0x2f365f187948f53 0x2cd45eb84a10f51 0x43c9878d0b6a) (w 0x32ec5e647a98d3a 0x30625e6c5ad0a16 0x16b45e687a90192 0x13cc0c585370d7a)) (q (w 0x26b235ec50b0146 0x1ea620284070f8e 0x26b62668c1b09d1 0x1d743c68a2f11f5) (w 0x1c1448688b911ee 0x26b427984e9023e 0xfcc4df48f787d2 0x116423b88f6937f))) (q (q (w 0x26fc24a84a10f52 0x16d45eb86bd09e6 0x26b247bc3f317de 0x12843d4845908ee) (w 0x98a4dfc3f3092a 0x28c070890f0322 0x23dc3bb8793047e 0x21a0c8c6bd0002)) (q (w 0x21e1f485710976 0x2e1a47bcbd90e09 0x16b40c846038c06 0x2e844f781108323) (w 0xfcc1b1846117ea 0x3c187840093df 0x21c34880170026 0x21e0c8847f0d7a)))))) (q (q (q (q (q (w 0x161c293820712d1 0x21145938794979b 0x15542d68bcd0ade 0xfa41f98001010e) (w 0x2112043c1910d7a 0x2e5a35ec0011636 0x1ad420385931646 0x2cec2538473168e)) (q (w 0x133459a8963075e 0x442287d707e6 0x110c66f84a781c2 0x129a043c191010e) (w 0x16b45e241918886 0x20e4418853301fe 0x1ad604380010146 0xdbc07f8331172d))) (q (q (w 0x2c52593c7a70f4a 0xb245b08a170a76 0x14cc5934b158146 0x128c4df8b150f4a) (w 0x16d459a896317ae 0x28c0c880e10d6a 0x110c04384f307d2 0x164c5a341918d3a)) (q (w 0x143c59382630d6b 0xfcc05187a50a66 0x2cd40708963075e 0x304c0638bd4964f) (w 0x28c2878331168a 0x2cee0708963166a 0x21c27984cd0e2a 0x24325e2c9930886)))) (q (q (q (w 0x3fc38082c11192 0x1c5437f8533142e 0x264c5e28b270e2e 0x1a7422180870146) (w 0x13a237fc191095e 0x253c203845918be 0xfa41f980010dfe 0x22da0c8c191095e)) (q (w 0x30c5f2415f82be 0x1c7437fc0011072 0x28c04388310a66 0x253e58d88c98002) (w 0x1b0c2d680c91385 0x3c0098b3b01fe 0x50462380171a22 0x64404384cd129e))) (q (q (w 0x23244f781470d3a 0x1a74593414789e6 0x2a1c6128b6a8323 0x1bc429b812d0d6e) (w 0x253459d83af1056 0xfcc05180e1166a 0x21c266819113de 0x13cc46489ef0d3a)) (q (w 0x51e0a382390476 0x2e413186b516dd 0x258c07f850f018e 0x3841f980a313de) (w 0x51c29bc76f0ee2 0x1a74464808709e6 0x14de34e8536828f 0x271a35ac2a316a5))))) (q (q (q (q (w 0xfa411c89bf1b0e 0x1adc58a81908d6f 0x27bc34e80870a6e 0x2fbc2da8bd709e6) (w 0x51e0a383f31192 0x23240c8c9930e29 0x21c05181470a66 0x40c88bb4810f)) (q (w 0x13f20a3c0870146 0x2ed40e38af905ce 0x28c0438ccd0002 0x28c0a3852f0e26) (w 0xc446674147810e 0x258c19688b901ea 0x4b403687508323 0xcb4666841306ae))) (q (q (w 0x14de1f489868827 0x2e5c5af8cd306dd 0x11cc29b80f70082 0xc44202845908c2) (w 0x64406380b90826 0x213418383af092a 0x33dc1f483f312c6 0x40438bb5028e)) (q (w 0x27c44f741478146 0x64605184611742 0x249a0a3c0e1028d 0x14de3d48413928e) (w 0x1ade41385350eed 0x2a923a8c8c51241 0x264c37f48b983c6 0xb0456f46ff8316)))) (q (q (q (w 0x34ec38e41e583ca 0x7942af83a1135a 0xfa42c680870002 0x158437f8c1b028e) (w 0x7962668239138e 0x26fc4d684590825 0x2fbc5eb8603092a 0x1adc0c889930b6a)) (q (w 0xfcc00080a303ca 0x51c285808707d2 0x264c47b40878ba2 0x1eb20f2c087028e) (w 0x51c00081e517b2 0x26240a341e5810e 0x21140c884a6828f 0x51e00081e5028e))) (q (q (w 0x247c1ed83e51959 0x27ea0f2c56f19be 0xf94193800b006a 0x155c58381670b1a) (w 0x794481845b0462 0x1ccc16f40358386 0x28c0a383ff006a 0x1c2a01ac4bd0bca)) (q (w 0x16d45eb853708ee 0x43f58bef0322 0xd405187ed07e6 0x76c47c4035828e) (w 0x1d9a0f2c2a9171e 0x1722193c7f50a66 0x1fca209c5b7088a 0x14de40184a78002))))))) (q (q (q (q (q (q (w 0x3e407b80dd172d 0x1ade0e885028c07 0x1eac3ce80350f3d 0x1de03b819a8dff) (w 0x219a13dc27b06d9 0x316a1b6c477127a 0xdb438548678a1e 0x25321b6c0010fd6)) (q (w 0x357c4dc48c58a1e 0x169c3fa48c9896e 0x12cc3db48f78002 0x24f61d78bec9207) (w 0x42e084810b11b1 0x251e1d683ab116d 0x1d9a4a7c5a508b5 0x14824c3c7770b4e))) (q (q (w 0x35824d6c1fb0406 0x4742f244b18962 0x270e08e89cc937f 0x10cc2178d810925) (w 0x269e4d3841e885f 0x1ff444e8ab90e39 0x1fac6ac87ad0b42 0xe6c43949ef8eee)) (q (w 0x252448749f186a6 0x16843fe89ef113a 0x14cc0ba885a9293 0x27ee28b888e90b7) (w 0x285e0708995093a 0x2c564a480351081 0x280c4b1850f12dd 0x38e05180e3168a)))) (q (q (q (w 0x1dda501c56f0129 0x350a58dc7931952 0x2c5440d8495093a 0x2c6e58d8831166a) (w 0x206a593c4c30bc9 0x1c724a8cb1512a2 0x23045d74b159506 0x48c4f482190bee)) (q (w 0x2d7e02f82249677 0x23043208baf81f2 0x244452385f50bee 0xa8406e80d911b6) (w 0x4c41eb80b10522 0x1a741048cc48543 0x37459d82a0978b 0x2e02150c69d0162))) (q (q (w 0x9fc0bf86330da6 0xacc13e8a59177e 0xa4c13f8ab08c67 0x74c16485b513b2) (w 0x3745e281d30c66 0x236c488869d0162 0x4c41eb82c9140a 0x14bc55340b18542)) (q (w 0x10141c189f887af 0x295c4a883f30262 0x35c2319c7830f0a 0x1df43c68c910be2) (w 0x31c05c86330262 0x1e143c183f3080e 0x3cc51280f88c67 0x133e2678782944b))))) (q (q (q (q (w 0x1e24584895f0f1d 0x107c3c5832d0b56 0x136424a83ab0c26 0x8d460b8a631526) (w 0xf9c01b842d099e 0x1e0c09882e10f1a 0x1ecc47f478f8f02 0x136426e83ab092e)) (q (w 0x1e3c3c281310efa 0x2ac62188d5c94af 0x2e062a48b99171d 0x136446c810506b9) (w 0xd7624e845d155e 0x1b4a557c49d15d1 0x77413d8ae99782 0x1714584887709e2))) (q (q (w 0x16ac51e87890b92 0x35c1f3878d05b6 0x10b420f832d14f2 0x184c3c580370f2a) (w 0xeac3c087d5046a 0xf9c26484d909ba 0xc8c10880370f2a 0x8d631b87c28423)) (q (w 0xc8e1ff84690c65 0x18ce23483e70f05 0x9bc2e98323099d 0x1dec44e84110316) (w 0x992267c5b10faa 0xb2407083f3118a 0x1f0e2d08d908c6f 0x2c3c462c1a914bd)))) (q (q (q (w 0x10f42cf83e913a6 0x168426687810ba6 0x1d722e9c7c3065a 0x2482267c5d3099e) (w 0x26fc3ca45d3878a 0x11643d9842f11b2 0x16fc24883d509c6 0x16c43ea877b113a)) (q (w 0xf5626787850866 0xe6c1d088c5135d 0x124625b84e2885f 0x34f41ea8433085e) (w 0x1e121eac4cf0f0a 0xf543c044cf896e 0xf54650878087ab 0xf564d185b10faa))) (q (q (w 0xc7a3d9cd670c79 0x3a404b47c380d6 0x22743ca85b50592 0x25e2d887d50ef6) (w 0x25e04b84c909cd 0xf543c383d91139 0x3c67f87c281d3 0xb7c0b2844e87b3)) (q (w 0x12fc2f282dd10de 0x1e54291885907b2 0x25c005806b01d2 0x1dea04bc7810e4a) (w 0x18cc44e40e98262 0x107416ec3d50f0e 0xf6624a83d50f0e 0x25c1ec8d950eb9)))))) (q (q (q (q (q (w 0xf6420f833d0f16 0x11a42e540978f02 0x1e1c44e85a10f06 0x2ea204bc09707aa) (w 0x280c3ca43d988d2 0x1e1c44e878515ca 0x16c43ea877b07aa 0x113e26489c4883b)) (q (w 0x16c43ea83330ef5 0x2274227879505ba 0x153c5d042dd883a 0x1dea20ec6c706de) (w 0x1e1c44e87d5122e 0x25c2d8887907aa 0x17941608ac489cf 0x1e5428784e7092a))) (q (q (w 0xc8c3ae887112da 0x21e421a87850262 0xf543c380970f02 0x22742d887d50ef6) (w 0x10d43c283f3129a 0x25c2d8878110f2 0x25c16e878a812f 0xb766bc8b8e812f)) (q (w 0x16d449389190b91 0xf565b48b488647 0x4f2273c47114f9 0xe40f7413d8ba2) (w 0x155c583816714be 0x143e22c85fa83df 0xa942e5c8ff09b9 0x7e429045fb88e2)))) (q (q (q (w 0x7e64d682f103e6 0x1856236861509ad 0x19e11e83ed00cd 0x14a2319c1090815) (w 0x12643be86831322 0x117c519878d0e12 0x1c2424f84990efa 0x14a63c184690f1a)) (q (w 0x16642058c6113e5 0x36145a3838b024a 0x7742da84690f1a 0x17242e281dd0a52) (w 0x14a63c184690b6a 0x4f43ca82270f26 0x4f63c3875d0f06 0x2b943c588e70f29))) (q (q (w 0x35244528b1b0a66 0x1d743c887830f0a 0x288c3c04709812e 0x25c3c885330f16) (w 0x7e42fa47c38eba 0x27d418c80490cce 0x27c0748d8514c6 0x1e0c2348a930f1a)) (q (w 0x1a240e540498ef6 0xec42888593168e 0x99442d8263058e 0x10140c9804916e6) (w 0x1e443bd878d080e 0x5d43c18469012e 0x98c39a851e8093 0x2a204fc5990b2a))))) (q (q (q (q (w 0x3c427884ef02a2 0x1240c983130e8a 0x5d404f8407080a 0x1e343c08a230f16) (w 0x132423484110efa 0x25c3c887830eba 0x1dec38487950f86 0x2a616385f48093)) (q (w 0x4f420785290091 0x16ac3c440498f0e 0x9d45938bfc81d3 0x4f616d8abf0e4a) (w 0x1e2c3a2856119c1 0x8443c282db027a 0x1d743c3804901d2 0x6543c540e98f2a))) (q (q (w 0x5b40ba832d027b 0x34a45088b451452 0x1e1459d80e101e6 0x1dec098878f00fa) (w 0x1df43c6879501d2 0x1d743c3804907fe 0x208c49e88ea81d3 0x2cfc557849d123a)) (q (w 0x127430a877d0f1a 0xd742da80370f0a 0x1e3401b878515ca 0x1243c380e90eba) (w 0x12602485a70f26 0x1e1c01b8caf0f09 0x33d450b8b1081d3 0x3a43c580e1032b)))) (q (q (q (w 0x1e1c01b8785093a 0x22a4082860481d3 0x135c1d682cf0646 0x186c68588b71096) (w 0x1df43c684d90c2a 0x25fc234892703ba 0xe2c31941f98b6a 0xb3c1918b171b0a)) (q (w 0x7743be878d0592 0x16d44bf8469124e 0x7e60fc849f0932 0x8e42c383cb18f9) (w 0x84602487870ef6 0x272410a88ef0dc1 0x249c2a282110b0a 0x11a40fc89d90ac2))) (q (q (w 0xc43c980e90f06 0x3a63c087870092 0x4f20fcc5550b0d 0x106c0b6832d065e) (w 0x1e5424d80e1169a 0x1c0a09ec78701d2 0x1df45b38211816a 0x34a407980490316)) (q (w 0xd7607080f712d6 0xf3c1b782110bf1 0x3cc694896b06ba 0x1df43c68a6101ee) (w 0x1e4c3c380e1027a 0x255209ec4111a92 0x4f42698131024a 0x35243c987870f1a))))))))) (q (q (q (q (q (q (q (q (w 0x25e43c38a370822 0x1e1c2088d490f26 0x84609585fa827b 0x1e1407487bf0f29) (w 0xf9c26c435d827a 0x1dec09883370f06 0x4f43c2878706ba 0x169c52b8792866f)) (q (w 0x4f43c2878307ce 0x1c9a1d6c7870ef6 0x28042f8841d0b2e 0x298c5498b6b0c7e) (w 0xf9e69880b9018e 0x25ec2b087231685 0x25c3c8877d0f1a 0x12439289e50f16))) (q (q (w 0xcdc24a80e90f2a 0xf9c0bd8a8701ba 0x2e842a289e50f16 0x34c44c080c70172) (w 0x36146c783cb0756 0x1df43c6872508d2 0x4f407487950092 0xeb40988337092a)) (q (w 0x25c3c887870ef6 0x5b44444049881e 0x1261ae804881d3 0x2b4a09ec1ed0749) (w 0x1e4c4ec826502ea 0xdc3c28d4901c2 0x2e720f6c77b0592 0xb240ba85330346)))) (q (q (q (w 0x68c50a878a8347 0x1e4c4ec84b70ac2 0x1e143c080310862 0xb240f68783006a) (w 0x25c3c8877b0092 0x2c743c241ed8eba 0x27140248495096a 0x12219bc1ed0f2a)) (q (w 0x15bc19b835d9746 0x2d3a19bc1ed0f2a 0x286c1d2c785065a 0x9942cb80d701c2) (w 0x1e44299835d04be 0xeb60248175012e 0x148406b80e10749 0x1241d6856116e6))) (q (q (w 0x25c3c8853302ea 0x7b43ca83370f16 0x1c944f141ed8eba 0x62219bc049096a) (w 0x59c0d581b3009a 0x27c4271404d8462 0xcb41f484311a26 0x1e2427e88770f02)) (q (w 0x9c43c88337009a 0x15dc2b081ed012e 0x1363c58049096a 0xd24547831b0f31) (w 0x13143c083e9086e 0x1343c280350f06 0x12404b87910aea 0x8545c986e0809b))))) (q (q (q (q (w 0x7b43c089c71392 0x1dec026804906ba 0x249c2a88c74809b 0x151457085650ac6) (w 0x1b820b3c5b513b2 0x85411d88db025a 0x161a0f6c77b03da 0xc41f4879302ce)) (q (w 0xdc3c181ed0f02 0x1e2c024877d0f1a 0x1dec02687950592 0x27646088b908063) (w 0x3524070879302cf 0x276420741ed8f0a 0xb240f680310ac2 0x1dec3c5804d0f2a))) (q (q (w 0x2a4c2398a4c8063 0x10c43e5404d8376 0x13540ff878104ca 0x12dc42583b5009a) (w 0xdc3c189d915c2 0x1e4c2da8adf0f0a 0x1df43c682c9044e 0xc4285877b0092)) (q (w 0xdc4c48794806f 0x1e0a018c0490062 0xc402480350302 0x133c01bc0970f22) (w 0x1e12026c7810092 0x1343c080371532 0x35d426240378092 0xc401a8783086e)))) (q (q (q (w 0x25c3c880370092 0x1345588784809b 0xdc37a80490062 0x20dc5a640318f02) (w 0xdfc1dd403781c2 0x1360b780768093 0x15642e781e10b11 0x25e2b7896880ef)) (q (w 0x85411e895d1715 0x7b649a803083c3 0x89e1468d1b11ad 0x16944018d1b16ed) (w 0x173a19bc23f0ed2 0x8e417e873b0efe 0x2a521aec337044e 0xd340ae886501ba))) (q (q (w 0xe961d380c9100e 0xe941d6c5a51005 0x1164243848f1a42 0xbf416087ef06ba) (w 0x169c19b82270472 0xcde59c8804844f 0x22e21aec3af0a31 0x16b401843a587d2)) (q (w 0x138426f807687cf 0x15bc56689c503e2 0x1de39d8b3919be 0x22aa207c2bb0061) (w 0x170c46b44c58712 0xa3439d89350062 0x11dc0618d56899f 0x137e06c8a0089a7)))))) (q (q (q (q (q (w 0xa1211ac0290469 0x13862de8245059a 0x129a27ec46b0ff9 0x91c6c544a78b4e) (w 0x12745f78b868a23 0x20344a887fc8a3f 0x14a62d180308a43 0x10f46ac8add1575)) (q (w 0x15561368aea8aa3 0x248a2bac06314cd 0xd4446688b5041a 0xbfc180828703d6) (w 0x9b411c8c890b66 0xa1e615840a83d7 0x7ac487859f16c9 0x2d94487458592ae))) (q (q (w 0x161429080010b4a 0x5d43fa458583d6 0x12740708b11195e 0x29ec3fa45898fde) (w 0x7ac3b380e11406 0x1d9c2c487ff047e 0x16840f585850fde 0x29642ba45858a52)) (q (w 0x67429c81d71812 0x14c44cd882d1966 0x1c4a2bac17502aa 0x1fcc41385ad95f2) (w 0x1ffa2e1c2e10aea 0x170c3df85fb994e 0x170e2cf85a10b3a 0x1fd4302cca5103d)))) (q (q (q (w 0x2b642cf85a10b86 0x8fc44645c383d6 0x16742d085c30c67 0x161629481eb0b0a) (w 0x1f6c3f58af90e15 0x1c2a2e1c5a10b3a 0x1f82344c23f10d6 0x170c29446e196ee)) (q (w 0x3245bb45858b0a 0x1c0e2d087da8deb 0x16843fa8ad90fdd 0x1ec02789ae8e13) (w 0x203a027c3e9118e 0x13c29187ff166a 0x167c4f88a65092a 0x1de2027c3e909da))) (q (q (w 0x167c02784b50bf6 0x1d54408404f94ca 0x1fc43b580c90b3e 0x206a027c1eb009e) (w 0x20042ce83f313ae 0x13c21e84350fe2 0x10cc1b687dc809f 0x1d546c6876486db)) (q (w 0x3241b6859f0fc2 0x168402787db0fbe 0x1fe2027c5290b0a 0x115424a884d149e) (w 0x299421e83e909da 0x1c321b6c5a101c2 0x122c4a4884d10d6 0x8fc070836d136a))))) (q (q (q (q (w 0xfa42768a65092a 0x21ac387436d887a 0x10f44da89490e4b 0x1cd452781f08e6b) (w 0x13b422a823f06da 0xdb6532843d07d2 0x27c411683a10091 0x292c2cf85510b42)) (q (w 0x2994276845506da 0x1262e8843d07d2 0x167c3f886f51021 0x1243b5823f0b42) (w 0x13c294858503d6 0xfcc64587ea8093 0x10cc3ed87dd0002 0x167c370404f8872))) (q (q (w 0x36343b287030192 0x1f7c294823f009e 0x1faa024c5850092 0x8fc3e6404f8b3a) (w 0x101c23b8c1a83d7 0x1fc21b6c0c907e6 0x1ffa1b6c36d0276 0x1241b689570b12)) (q (w 0x2d9448787ee86db 0xe9450187f08743 0xe9639b87f50ffe 0x5d41d285d106d9) (w 0x8fc0708acb04c6 0x167429083a1023e 0xdb6024859f0b86 0xb842ba8a0d0bf5)))) (q (q (q (w 0xe842d687f28743 0xbd621a85b305ea 0xbd438486f5103d 0xbd611f8ad90822) (w 0xbd43fe8ca5104d 0x1242e1859d06da 0x16842ce86330b3e 0x20044c987f085eb)) (q (w 0x255c60d436d91a6 0xdb61b6870f0e1a 0xd442bf88cb0abd 0x35641b643a187c6) (w 0xdb613685551476 0x2c034816b1169 0x1156000870c874b 0x1241b6859d0a41))) (q (q (w 0xbd413685551476 0x255c40e40498b86 0x14846ac880f0ffe 0x15541368a3b0b3a) (w 0x1546034818886db 0xe9403d839d06ad 0x22d40f4851d0abe 0xcc2c5820f0aa2)) (q (w 0x155464482390742 0x9b4291859f0b66 0x5ac5938cfe8067 0x79c351407b85aa) (w 0x16341a888b500f6 0x16741b6859f0066 0x8e464485b30092 0x9242e182f504da))))))) (q (q (q (q (q (q (w 0x3b40ce40338a52 0x36406e8c211136 0x5d44808881059a 0x5ec52d82048093) (w 0x1ee16781fd0aca 0x8120b5c2091321 0x7f42b2817b1222 0x241c168419d859e)) (q (w 0x1a045b78661018a 0x16441fc832f0c2a 0xd5420b8b010836 0x8fc070826302f6) (w 0x7a614b8a4083cf 0x106a0fec1551af9 0x7ec64a4205927a 0x83e131826104f6))) (q (q (w 0x279a16ac38b13cd 0x24b4205802b09fe 0x122c44c42f59136 0xe0c06e883a865f) (w 0x3e41fb83f50042 0x1f644a980f309ba 0x49423580c31296 0xd5e1d584dc86a3)) (q (w 0x35fa044c0891a59 0x11c4470436d9b0a 0x2e321d0c86b0556 0x18c4be42438486) (w 0xc448681b0874b 0x1c3c57686ea8363 0xd322a8c7ef0ed2 0xd43ff45758192)))) (q (q (q (w 0xc44581457f901e 0x51c39d45858a8a 0xd438641478e6e 0x36041bf45898e1e) (w 0x170e2568a988b5b 0x1fd2197c437065d 0x117a2fdc805006a 0x101c20584c507ea)) (q (w 0x17241a681dd02aa 0x355a319c5b5125a 0x76c12946e18556 0x1c0e1548b8f0deb) (w 0x153a384c3a10e15 0xf461c383d10d8a 0x1c32362c5af0a41 0x201239ac46908e2))) (q (q (w 0x3504400475d91ee 0x1df625388028ef7 0x21523bfc0c51461 0x164c51c4781851e) (w 0x1e164a4881a8f07 0x1e7c3c3c3f31901 0xa8c31f47898f3a 0x1e0e3c1824e8f17)) (q (w 0x5160a28459174d 0x512004c0090061 0x2d043cf478d853e 0x223c7caff0192) (w 0x1af4407479195fe 0x1e4e64f881c8d7b 0x1ebc2ce8aff1089 0x1fb42d180310aaa))))) (q (q (q (q (w 0x2d5c36745558d7a 0x311441f835b00d2 0x10d42aa881d16b2 0x2b6435e87ed067a) (w 0xd6e6b986bd0fda 0x12222aac29f11ad 0x148c1ad4489892e 0x148e2968c6a892f)) (q (w 0x992296c5a304dd 0x144634e82610a22 0x6322bcc5791569 0xaa46bd46bd853e) (w 0x2f605e80d10d3a 0x20fa3cac8fd1471 0x11dc2e243e187c2 0xd041d183588f33))) (q (q (w 0xe8e28387768683 0xa9438745078ebe 0xed444147c38f3e 0x1e74000879e8f97) (w 0x1f5615287108f9b 0x208e3d084330f3d 0x1faa416ca050be1 0x1faa41bc521086a)) (q (w 0x22241bc8370876 0x1e7a41dc12508d6 0x21b4386483f8066 0x41c3d048558f3a) (w 0x21be0918d8290b3 0x1fc44008c850f41 0x1fbc5ca879c90e3 0x1674290835b0f1e)))) (q (q (q (w 0x32ac1adca030a52 0x21c243cc8710f1f 0x2022446c52906b6 0xd0244ccd8d15ba) (w 0x16ca005c00b0656 0x2c404852b034a 0x107a005c59f0b42 0x1f9c007888d0982)) (q (w 0x15841e088990016 0x167c2d0852510e6 0xd0643c85288017 0x1fc407083f304ad) (w 0x1fc212bc0951002 0xd6a1e0c80112b2 0x95e12b856105c2 0x255c12b80330f39))) (q (q (w 0xcf42ce85210782 0x20fa12bc529065a 0x95c1adc7ef15fe 0xcb419e85210782) (w 0x167429485a10016 0x95e1ad88008017 0x52c03580e706e5 0xd04444888b0e62)) (q (w 0x14a412485a10306 0x60e019800b0b3e 0xd0444481a50e61 0x60c019800b0b42) (w 0x2b642d088708017 0x60e019800b0a52 0xcc56c85a10f1d 0x14a2005c00b0306)))))) (q (q (q (q (q (w 0x167400589490f12 0xd0663f85288307 0xa7c1a088570fdd 0x167400589490a52) (w 0x60e2d08183092e 0x2b6429581a51a79 0x2d641f085a10fce 0x2c0c1833d0b3e)) (q (w 0x3294294400b8066 0x696019887a8307 0x8fc2d8824d053e 0x14a40aa859d106e) (w 0x9820c1c00b0306 0x106420b83af12de 0x384294823f0a16 0x10f412b41838306))) (q (q (w 0x2c41b84350876 0x98a12bc5290b3a 0x8fc12b80e10306 0x2b940d241838a52) (w 0x95c1f987f1092e 0x10ec21e85b10306 0x60e2ce800b106e 0x1fc404a8d39092d)) (q (w 0x2c41b843b087a 0x167c40840958b3a 0x20dc21e809512ae 0x60c294859d0016) (w 0xcc3cd400b84ae 0x60e5688528812b 0x60c2ce800b0fd5 0x6964c888648307)))) (q (q (q (w 0x1c2a0d8c1b111ad 0x2b3a005c1830016 0x2dc0794183853e 0xaa45f985c684af) (w 0xd6e68b86388683 0x8fc34e8cc711ae 0xc45c289a48783 0x270c2f2443b8b46)) (q (w 0x1e6c41184b514d2 0x125e01984cd0f3e 0x252424b829f0361 0xc42d0843b0b3a) (w 0x21844d3443b8b46 0x271a24bc4b5083e 0xf0c1e389d30352 0x70c2af8a5e8787))) (q (q (w 0x21cc49088c30416 0x12dc1a441c387d2 0x230c1058a5f073a 0x10ec2ce859f0386) (w 0xd261f4843d0016 0x162c3a881a9135d 0xd2464141a987d2 0x167c0d4857d0416)) (q (w 0x26c421e800b0786 0x168421d859d07d2 0x321425b87dc8353 0x1e6c2d9826b0062) (w 0x6a42d087db0066 0x32640af89488417 0x10cc3ee800107e6 0x1e6c2d087db0416))))) (q (q (q (q (w 0xcc0d487e30fda 0x57e21d800b092a 0xcc3cd86371931 0x10cc3ee800b0fc6) (w 0x10ec3f684390fb6 0xc4642879a8353 0x6a42d9826b04da 0xf6c2e9420b8fb6)) (q (w 0x167420f89a706e2 0x57c005820b0fba 0x1f820d4c4f30352 0x6a62d081a90b3e) (w 0x82e0d4843d135d 0x167c54c842f0385 0x10f400585b30b3a 0x321444a803084d7))) (q (q (w 0x1ffc1358349901e 0x35643d7843d02be 0x1a42135c43b0352 0x2a3c242848d0ba6) (w 0xc8421e83e913a6 0x57c105826b0636 0x108a105c43b0352 0x10f40af83491aee)) (q (w 0x35643d7820b00d6 0x10ec6b9843b0352 0x70c21784e28417 0x10f400585b307d2) (w 0x6a40af843b0b3e 0x2b4438241c38b3a 0x1164018833304d7 0x82c6ac8a8f112a)))) (q (q (q (w 0x57c0d481c3087a 0x1e142468a8e8417 0x57c26681c30416 0xb0c054415f8352) (w 0x70e2d480308153 0x82e0058433092d 0x1aca134c2690061 0x33ec2588adb01aa)) (q (w 0x12545e740d585c2 0x1de42d38777110e 0x1dc43b083508643 0x1c0419087670667) (w 0x171427d87a88643 0x98a1a4c3f317ae 0xa41a4859310ce 0xf6464e80e312c6))) (q (q (w 0x22ba071c4690146 0xd2627584ed0972 0x1eca1b8c8c10c79 0xd221cec17b02fa) (w 0x2b9c3b44349886e 0xfa41a48767006a 0xc843b5876519f6 0xcc3ba82e10ef2)) (q (w 0x1d9c21b80d48643 0x1dd41908769010e 0x34c2043cd250066 0x2fe43ec846b0e0e) (w 0x1daa1a4c7710e02 0xcce38080870666 0x2abc30a8c231151 0x1dc43b0876912ee)))))))) (q (q (q (q (q (q (q (w 0x17142e481dd0ba2 0x212a1e1c3210b6a 0xa6438043c7962e 0x33342778a131236) (w 0xf1c24a86130ede 0x117c31d84f30cea 0xcc3ba87710ec2 0x1d9c20881dd0642)) (q (w 0x16ac3b642998666 0x1d9c1e182990a8e 0x1dac2e285c90666 0xa6619085b5010e) (w 0x18d4346812f1551 0x136426b8c230406 0x1dc424c88bb116e 0x1dac2e285c903ba))) (q (q (w 0xf0e19085b5010e 0xa644a3849f09ad 0xc84043876b0786 0x21e043876b11e6) (w 0x261a14cc5a70eed 0x24fa043c333010e 0x3242cb859509f2 0x1d9c05187688643)) (q (w 0xb7616e8bd28787 0x21da1e3c0c91a61 0xd2e196834b14a2 0x26c2217c5bf0a0d) (w 0x22f221dc0330a5a 0x1324625443d87ca 0x125e23885ec88bf 0xefa27cc29f0bd9)))) (q (q (q (w 0x13621dfc379097e 0x169c3fb44fb88ba 0x6c401845259072 0x26520d8c28d0576) (w 0x1ffc1608b5d1822 0x484374872b0c2e 0x1d7215dc00101c2 0x6c420882bb19f2)) (q (w 0x6c460581c28363 0x145c01b41b188aa 0x26540d887cd1a96 0x43fa80e10822) (w 0xaee2d2877c8363 0x10443fa81b10a5e 0x2faa0d8ccf90002 0x314a22ac1230182))) (q (q (w 0x35e41798a3903a2 0xa9412c452d8536 0x46212cc9610df2 0xae4018411988ee) (w 0x15f642980308573 0xc22d1c5af0061 0x5a4018426784ce 0x9be124826e82d3)) (q (w 0xc2138c24904e1 0x84c0184117822e 0x1e00380308427 0xc22d4c2491219) (w 0xad401842e785ce 0x2be12480ae856b 0x27aa018c6c50061 0x24ea124c315117e))))) (q (q (q (q (w 0x1fd22d7c021003e 0x20122e9c7fb0016 0x3745ff4097812e 0x1bac09085508c2f) (w 0x4ec11381c28aa3 0x200c3a088a88c6f 0x7bc0ff83b514da 0xb4c48085d91096)) (q (w 0x201c11c82fd0582 0x16d43f787b90e76 0xa5c14680c90276 0x18dc29088570552) (w 0xb6c36d41ef8fde 0x215c14681ef0afe 0x1cec17387ef0276 0x17643e5884a83df))) (q (q (w 0x11dc2c4468d8b6a 0x1b163f786370a42 0x166435780c717a1 0x13145a384a50816) (w 0x13d451f46db86c6 0x2e5c328841d055e 0x31c28880dd1322 0xfd453681111262)) (q (w 0xb8426686db0d1a 0x7bc3b487b9100e 0x1b142e4892703ba 0x1fbc2ec884b076a) (w 0x44631b85210b6a 0x44448080bd0c65 0x201c2ec884b076a 0x17240f787690f72)))) (q (q (q (w 0x18dc29085b50d8a 0x323417d40bd8fde 0x4442a88c608223 0x2f416082fd047a) (w 0x7bc09d88070b62 0x172449381dd051a 0x18dc29085b50d8a 0x4464c880f4817b)) (q (w 0x2f605e8b510afd 0x7860f181e11009 0x78e0688c6f04a5 0x355a0f7ca6d1105) (w 0xb5c26742fb88ee 0x8e409d82ff0602 0xbfe392880c85af 0xb5c133823f044e))) (q (q (w 0x3da113c13b0ed2 0x30242a1410b8216 0xa2a16bc23f04c6 0xb3416b428b818a) (w 0x54e0a9814f1202 0x201216bc0d90bed 0x1862267c5d30002 0xa4c3c544f58862)) (q (w 0x36e05a80da8aa3 0x2a3a2e9c4bd151d 0x2b4400c4619896e 0x30415585ec8c67) (w 0x18de11c8a5e8bdb 0x121400b80e710d1 0x267a362c6190916 0x96236dc4310672)))))) (q (q (q (q (q (w 0x1a442da85c91aba 0x3c37c830f1a1a 0xfa436d80131ac6 0x1234242848b0d8a) (w 0x966218861908b2 0xc3e243848f0775 0x1cdc16482e70f39 0x1c343688a7685cf)) (q (w 0xb9e173861985c2 0x353a30cc2c90c31 0x23644ec884b08ca 0x1b1423c88d88d8b) (w 0x145c3fa46c5854a 0x2c44657841b111e 0x1b6e3f7849d01c2 0x1be65888c9b0835))) (q (q (w 0x1b8c1c081030ff1 0x160c2c68b170ae2 0x17242a2828d03ba 0x12842748459124e) (w 0x4ec37c84950946 0x2b7c5ec82c10f3a 0x3843da87370fee 0x6c43fe85b507d2)) (q (w 0x5d401b8b728207 0x62c07087f5064e 0x1fc43f787db0206 0x143c52440378db6) (w 0xb9a081c5b10c6e 0x125444b42e798fe 0x4ec11c8103138e 0x1b6c3f882e70f3a)))) (q (q (q (w 0x1fbc0d887fd01c2 0xde01b87670fb6 0x1472081c1d70d6d 0xb9e3ff87370d2a) (w 0x2542193c4bf0bc1 0x9ac3d644bf8002 0xbd2135c5a30b4e 0x16d4234840b098a)) (q (w 0x24b44fb82f4898b 0x143e25b8a9885eb 0x8a2b8c5890e35 0x8e112807f079e) (w 0x153a03fc29d0e1d 0x172451c854f871e 0x279c5d046b7853e 0x100c58c46db86c6))) (q (q (w 0x100e23484f9053e 0x25e3b48533012d 0x1b8e0ff82031201 0x1be63e185a51019) (w 0x2ecc5e481550a9d 0xa9c2a1454f836e 0x7b435142a7852a 0x29d2351c23904ce)) (q (w 0x140c44d860f016e 0x8fc277852f127e 0x24409080788e0f 0xd7c50c83b30126) (w 0x181c33e82231426 0x17dc2f885f90c92 0x1a437586d5013a 0x6b402b806b00da))))) (q (q (q (q (w 0x1c1c0a6815902ba 0x5ec0be87dd0d46 0x13bc391887702da 0x62c3dc873b0a5e) (w 0x15dc2b0879f0472 0xbfa034c56f100a 0xf9c049c23f0b4a 0x2cb2034c0691006)) (q (w 0x27242c586eb0796 0x7c626181f0813b 0x179c24a809d0fb9 0x1a4113880105b6) (w 0x1a63cf818b0472 0x2bdc3ee83e303e1 0x78204ec2db0bce 0x162a0f0c7690e76))) (q (q (w 0xf5204ec1e1013a 0x1c3c37589e900c6 0x7b417e872b023e 0xb6c3a288030126) (w 0x5d45b980dd01b2 0x15bc2bb8805012e 0x1da40f0809d0ac2 0x1e7c3dc873b00d2)) (q (w 0x24e1d0870e80d3 0x1e7c03480331015 0x25e09d82b480d3 0x125a04ec07f0f3d) (w 0x27ec46741e18556 0x12740708b4d123a 0x261428442b5818a 0xece2b0897485ff)))) (q (q (q (w 0x136a139c2730db9 0x3e415b838516e2 0x127458081251412 0xf5614f8782870b) (w 0x125e4c180b51449 0x136e5128c9117bd 0x262c3b580350d41 0x1dc466081d70c8a)) (q (w 0x17245c7838f0ec2 0x75e45b85630b6a 0x1c02303c4bf130d 0x1a8e30386a1952e) (w 0x6c2e4844b03ad 0x16fc38083a30246 0x2f4c2fb86070b6a 0xf0c2d5876d0de6))) (q (q (w 0x1dc42ea850d1602 0x181c2da84110ec2 0x1ce2198c6a30662 0x48c2e48b8f1af2) (w 0x1d843b887010746 0xb1416585b50b7e 0x181c45b84a3058b 0xfe421781d68747)) (q (w 0xe8c2ea8331082a 0x181c350860705c2 0xb7616e82ec83af 0x2bc2198c2590ec9) (w 0x1d921d1c3dd0272 0xb141f843c3810e 0x75e30385b503ae 0xb040eb8ab70ef1))))))) (q (q (q (q (w 0xf0c3af8a970d6a 0xcc43b48607074e 0x75e1d187010dbe 0x120402c81010035) (w 0xb74179861f043e 0x139409c86df01b6 0x181c3b087710886 0x1da42d385070e02)) (q (w 0x6e06a875f0662 0x2fbc2cc824f0b45 0x172416e84650d02 0xe0419780b30b6a) (w 0x1d843b8801b0d66 0x141c38081d70c0e 0x1d7c19887690b4e 0x21f200dc3e901aa))) (q (q (w 0x6e3b2801b01aa 0x6c3bc85d30ec9 0x1d9200dc1d7115e 0x23aa00dc01b086e) (w 0x154450f40d599da 0x75e24c84fa81b7 0x15ca10fc6e30bb1 0x16dc26e82110756)) (q (w 0x141c108c4710b92 0xf0c3af81310e02 0x16fc00d876b0ec2 0x16843ba401b8532) (w 0xa3c592401b8036 0xb1619987648533 0x1c042838bf905f5 0xbee3bb801b0ece)))) (q (q (q (w 0x2964548c750149 0x1072198c1d111f1 0x35a41a343338756 0x284a1a3c4331342) (w 0x176431a858f0cea 0xecc2ec438183ee 0x11ac1ab43a385e2 0x6c3b387010692)) (q (w 0x12fc4c987008693 0xd1a1abc01b0ece 0x28b21a3c00b06f2 0x37413d826502f2) (w 0xb3c0bc890084f7 0x2404023886482f3 0x1c041a48952808f 0xd2600d87670262))) (w 0xde620583831a61 0xa7c6288c431631 0x38388d2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,139103723774005),(3,9408708773485896532020),(4,1026874047126208553),(5,2040039),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496796),(13,14295564328),(17,3390080791251400998552736499807782449195302917),(22,468430992672440327),(23,7674638256168252850309),(24,138552827412532),(25,2040001),(26,123703179010133),(27,963886877013647444),(28,116561655931021),(29,108312969494662),(33,1116961435118477405),(35,4161183751),(36,38387305950939093246844969),(38,468401852191678500),(39,16711745660),(40,423386198426525717),(41,122060287959175),(42,17114652807),(44,144294180267732053650733324581469654499332),(51,905329638712156295),(52,140202094542912),(58,563005484933161020),(59,77078356093389130263961686),(61,572014334193319983),(62,2751725575),(63,963817603619856437),(64,1040449725718405270),(65,9408695258289840373905),(67,110513871978536),(68,32040260898990309553471508),(71,1013428127148834952),(73,963839046244286517),(74,16711745600),(75,1013416031379800116),(77,68009752068149049088393352),(78,963875879145414709),(79,8191322699828443111462),(80,85232664866591971570057243),(81,66527433515093),(82,20771337580030681127386425495774412844),(83,1270064574820999191),(84,1751958533525987372),(86,47830500802579),(87,83023128199221),(88,4685950432364330491944),(94,8301998720050741059670),(101,454892702778236933),(105,17114521807),(106,2251609940124740697591378493325358),(109,1012672734978306524923184807953),(113,2535600811265737796467859264962582),(114,47832111587335),(116,127008023060519),(120,56631627472937),(125,69823350874150),(127,3911101603527679868948),(129,468429893160804397),(131,1008859098793910325),(133,4686035960620042592264),(136,1787965337292046340),(137,257522056647699677509469937670),(139,8322187316),(140,37782068079683264107937804),(141,1139534415682822360),(147,562985690300915729),(148,13503588686185123004494),(158,15905955972),(159,15944260919304),(160,140201625723056),(161,563003285440184340),(162,534854476883333206077973372969),(163,8301998720051278274681),(168,463926289976598566),(169,38387305779774817938227237),(171,3837377684775725506565),(173,3984965149814423920645),(175,16711950505),(176,10773348923201055662084),(177,10773348927599370608644),(179,4686036001306335232022),(180,125905424130100),(181,1787965339506835479),(187,1008875042450939989),(188,69822545518599),(191,10847144907794660253702),(192,1013430876733251777),(193,572025876515299360),(194,95668787273862),(195,126455112851590),(196,126455515504774),(198,292768064666509353),(200,563016479982411861),(201,468396903785209861),(202,4685936918816468164630),(206,69825900986415),(208,468400752277233669),(209,549710667369640007405794762793),(210,1787965340110987268),(212,136904298791081),(216,1139527262481096791),(220,7181320245),(224,1806001728584532012),(225,2072628),(227,1035953269560516713),(229,772468305686193598763437011873823321774538820354471936004),(230,102266259734690),(234,68725651152941),(235,572025878663094304),(239,572024229395554336),(240,563003283292266516),(241,46733271146501),(242,69827377405997),(243,20937876497287303204485386083500556341),(244,68725651234869),(245,963839045506080821),(246,869298643609600052),(247,2150173131189781296628164591108116),(248,9408843897970345214038),(251,69826370846779),(252,1071982619355881648),(254,37782843027600637939752982),(258,4686035996358533046294),(260,3557031941),(261,1148554809278390472),(263,307041168638452084350478680086),(264,37782510828580774923730973),(265,900826040694636560),(268,14905446628854698606621),(271,572024227046531119),(275,1013427576855248936),(277,57181517570055),(278,9372008965414309183681),(279,936844940499099784),(281,869298094524874897),(282,262470492258846274375257702421),(289,549493036447866899),(292,454910295165534213),(298,58830852235300),(299,29139205799955),(300,123709488275657),(301,68723839295520),(307,106115288604724),(308,136902151184436),(309,14295760960),(311,105565532782645),(312,136352328261685),(313,44131105681782117572444168),(314,1148544912331382946),(317,262462633429285465652918976519),(319,572024229395554366),(320,262474118076930293647676858374),(321,16912310364),(323,110016271425549869557055508),(325,29140413915141),(332,35738087759892),(336,572015433302417437),(339,262463237855265752723526705156),(345,307041168527758110209454997532),(346,4685909891718393954325),(347,572010484829118496),(348,106115557072948),(349,16980295780),(350,139102986444973),(351,1148556456263917743),(354,106114147065896),(361,106115691282594),(362,490947339595644932),(363,1823994134512320516),(364,14905446628855168466976),(366,122106193817080500771586080),(367,140200551743650),(371,7933054820930525577300),(375,31435871794158843229233184),(378,4612100396325907300372),(381,138551351377960),(383,8449491581454282096700),(385,80273342496835),(388,262468981064588178354757353476),(389,216060880781411),(390,887298196832829572),(391,76472860120872193237770402),(395,1459212463857246212),(396,1459221259950268420),(399,7969930301278451204229),(400,55531981676597),(401,314474552304838721562902642716),(402,999917878960717844),(403,140203706245335),(404,1026932878649892996),(405,1026937276964839556),(407,1013427027905683604),(408,32988906004525),(409,67793163348704680956152361997153353772),(410,1468229558850871302),(411,1148535565475168342),(416,563017027187785773),(417,53327790481416),(418,1148544912935469256),(419,1121520016971981000),(420,92365486825512),(421,584368454407826572095412559973),(422,414377898519330836),(424,477434892520013853),(426,5838979125),(427,11275001896),(429,262463237744585288282276175893),(430,4058752127208774164559),(432,905332389907144840),(438,101554380970547025157554192),(439,15053020595190753755202),(440,262463237744553761984366157830),(441,923326993851793540),(442,563007134804648013),(443,932334193106534532),(444,32039928803547739469381652),(445,1148556458747240655),(446,986377388634980484),(447,119860593524899),(448,21103725760616665366321801553984733228),(449,4612140935321771057205),(450,314468810091766577250571550726),(456,127008023109777),(458,66498890031626076663390340),(460,15973589168),(462,262474421304599456974683562005),(463,1769950940997263366),(464,68725986730013),(465,71334297774822011729068064),(466,29139809837073),(468,8302025743848468717728),(470,139102583029846),(477,8043748802220925706402),(478,1035942826683719814),(479,9408875425917187055816),(480,37782842842948655171092521),(483,32039928803546090067894304),(484,140195182403647),(488,4021840612566875078672),(490,563009331411722260),(491,544994935452770372),(492,563003285574426692),(495,68725181653069),(496,8302016736648811298949),(499,1876020),(501,1148541614534762641),(510,14351972260597132320786),(512,17114652870),(513,8449171789044414685237),(519,139101174472756),(521,68725852823612),(526,8275532635339926829490472726577196),(530,118761685573767),(531,999917878962102407),(541,136904298799272),(542,1139534415682797773),(543,9371981942711529709673),(544,1139534415480692820),(548,441403896880578610),(550,14757823148216879308818),(551,17114652887),(552,69825498636353),(554,35737685041181),(555,262463238002880245957528911894),(557,1035953272043544681),(559,140202162356386),(561,119687567270473414545522717),(570,9150157086440144150593),(574,12839492374438441811996),(575,15503483006),(576,572025876515348512),(577,8322187331),(580,53332421566486),(584,1013430876934693072),(587,123627312162239812714364957),(595,139103522553943),(597,866596112242166784197556568142),(600,1013430327178862752),(607,8322211925),(610,38388006895678800341073940),(613,1148554259388268664),(615,9335088446873300566118),(617,68725181480989),(618,4095636594410358423596),(621,15089828501749435277344),(623,2150190453584585924434242635489284),(624,69823015378970),(626,8302021240249244057760),(627,68725986951197),(632,544992186539229222),(634,8523409190181431484552),(635,13960085613),(636,563000535318700052),(637,563003286044237856),(638,9298113844446847803421),(640,722988418740655753939327975428),(647,123709823836361),(648,3910988990995329368068),(654,1148539963723579554),(655,2576175536713881281387383289954380),(656,138552828133500),(657,8191322751507100082229),(658,8322375764),(660,2039860),(662,562985691106353184),(667,1139536064413335652),(672,2150190453584585937947240675246101),(673,32038969451239472898433028),(678,4575283477618826264620),(679,13429792686745225437225),(680,15089999660526313381934),(681,139103590547632),(682,68723839246356),(686,112713432170669),(687,1135037413527748780),(692,14905446628855839596585),(693,1648378493358686254),(694,1648386740299874350),(696,1117016417009041436),(697,563003286044024861),(698,50583239565348),(700,1148544913673674942),(701,8486529217774857560160),(702,112163407560756),(703,9371959417022582866041),(706,125901396811813),(708,1013427578130604060),(721,1744948),(724,5704687637),(726,68010047315149916877381782),(727,382835106726879237),(736,571992890025566240),(737,1013430877136019657),(741,2535541388632694783153534759567392),(745,1148541614803296457),(757,1751936540138848260),(758,68725651185693),(759,1769950938648330244),(760,1787965337157812228),(761,53332152754193),(762,1751958533056086060),(763,1823994134176776196),(764,1842008532686258180),(765,8486515701484524347494),(767,3252489),(768,3350793),(769,1842018981268160520),(770,8486529150702231920681),(772,3285261),(773,1148548759816642722),(774,140203236507838),(775,468430992873914404),(776,3350799),(777,1040453574143418569),(778,563017030140936269),(779,2751627271),(780,954832948380205121),(781,69827377741889),(783,3318043),(784,3350811),(785,3318049),(786,3350817),(788,3252517),(790,3350821),(793,657599221734547509),(794,1769972931565568044),(795,1062973220608024745),(796,1783483730447679532),(797,14499618272979467206722),(798,1819512527466643500),(799,1842030525603495980),(802,53330676514864),(803,3285297),(805,17114579119),(807,563017030140698653),(809,307041168638452088749129302044),(810,20936679731121633869407526882149187588),(811,8781690599669909995652),(812,3187007),(817,136347495604245),(818,80273342496875),(820,3219781),(821,122408425186410819356295234),(822,119688342092277903713206338),(823,3318085),(824,8523287566048020906046),(825,2679109),(827,3252551),(828,3285319),(829,3318087),(831,14794766178158820032578),(832,14942340130748496445506),(833,14610298737421724516418),(834,14942268070955837972498),(835,14647120165776485146642),(836,13422796853),(837,2576175536713881254364135654137900),(838,2576175536713659888931101622157374),(839,4161232934),(840,1144034165945630846),(841,3318097),(842,1004420928631717972),(843,14647264289761727758386),(844,15052948535398095282194),(845,224307217989731),(846,67),(847,563003286044188704),(851,3318109),(853,563003284902903825),(856,3318111),(857,981897982156013608),(858,68723839180817),(859,110016861820443816769265708),(860,1026900988382969956),(861,109960961769604),(862,562985691710398505),(863,954843394345042004),(865,864771401797632064),(866,21104029996760417651668833476658315293),(868,1134987379439861884),(871,1143994578694602878),(872,954868682508107837),(874,963850593599782998),(875,1035908187637710950),(876,1008886589873487968),(877,37782621621646203585658884),(878,657604719426961424),(880,4612100396325907177492),(881,7449518127),(882,4464598510126361813012),(889,563017030409134125),(890,490925348289355796),(892,1031441975297622077),(894,139103322087600),(895,9150598488138068787264),(897,572025875709927444),(899,4464575992128224919558),(900,109959552180277),(908,4685941425714160476201),(912,3984965149812410720297),(915,4464575992131244785671),(917,140200686092433),(918,563007134804615245),(919,3837377668281373466665),(922,116556621946973),(926,544994935452770340),(927,138542827675701),(928,68726255427661),(929,2150185501824687082370019671310342),(930,60480052568105),(932,1135012663509098549),(933,1035953266741813289),(934,562985691710226461),(935,2150098844208105591415719610859524),(938,55528894308372),(940,123314344747336099095494722),(942,139103657705574),(945,2150098844208105591415721020260358),(953,46732801130504),(957,139103255052384),(958,139103523487844),(959,262470492037476332792856092678),(960,46733606740021),(962,138555176222816),(963,7084112722092349718581),(966,534854476883333206078308917289),(968,68913383840948738905874473),(969,9371954865036054929461),(970,37782916828106973918961700),(972,563017030879059997),(987,1013431976714764495),(989,1148541614803321039),(991,17114521793),(993,963875881762865213),(995,8389484636),(996,3689740663647176556573),(998,1139528367697559616),(1000,1116972980930379896),(1002,1008875042450710589),(1004,53332018757661),(1020,981901280825409620),(1035,1008926177124515936),(1046,1787965340110602244),(1053,3911164660520807800852),(1055,136903559659584),(1059,463924093772251215),(1060,46732801212438),(1061,69827377741886),(1062,51682885672982),(1063,563009333223923780),(1064,69825297276990),(1066,116561118134325),(1067,5704745013),(1068,1008911876090404917),(1069,544992184458616854),(1070,172881056695185275556332245608118544809988),(1071,5838733332),(1073,51682885484566),(1074,4161183766),(1076,1013428127551529110),(1077,68723033915421),(1078,4362510365),(1079,69827377504285),(1081,68916741666351189388239046),(1082,1134995625105686592),(1083,495453140528439366),(1087,8302025743298780012704),(1088,56628405936150),(1090,1148544913472061602),(1092,127008023060646),(1096,1148536666665328775),(1097,69827176415297),(1101,3557064724),(1103,139104864895060),(1104,139104865665144),(1105,10133700628),(1107,1139547059529613432),(1108,262470492037476332793191841836),(1110,7933005284632488460420),(1112,463926291520200745),(1113,139102986543292),(1115,69827377872990),(1117,69825498669118),(1118,9335065933273479381197),(1120,1823994134915096582),(1121,1144045712428294318),(1124,1013428677844246688),(1128,35737684910100),(1129,572025878662783005),(1130,8411985542729007595540),(1131,4026966036),(1132,69827377725500),(1133,69823350833184),(1134,69823350849574),(1135,572025878327337013),(1137,414377898989232148),(1138,9408839333890665005097),(1140,314474552821518694062750154812),(1141,274854729019115366590001463342),(1142,2089135),(1144,53330676531248),(1146,477438192128532521),(1148,4026966052),(1149,32040223973969267557703684),(1152,4161183782),(1153,1013430876934693071),(1154,562985690569449504),(1155,68723436593172),(1156,54431530385428),(1157,436895897461628957),(1159,5704687652),(1160,8523227183),(1161,563000536660975669),(1162,4464575992129231691817),(1165,314470321470415540720478142508),(1166,69825498636358),(1167,15973613741),(1170,120411020517526),(1171,69827377856604),(1172,67626139820052),(1173,495453140528119846),(1174,563009333223923732),(1175,68726725247027),(1176,68725181661213),(1177,10804690952),(1179,68725651431484),(1180,563000536661000252),(1182,69827377619015),(1183,46732801359908),(1184,118210788769887),(1185,12885696545),(1186,69825297104947),(1187,69827377635407),(1190,5839142982),(1191,1139537162984693865),(1196,5839167558),(1197,140203706245310),(1199,3837386693622905561120),(1202,3557081110),(1203,1787976885251268612),(1205,5838544903),(1208,6912925703),(1209,7084121750183130693685),(1215,563017030140862524),(1216,311992929939422362203222278210),(1220,17114652897),(1221,68723839205405),(1222,657599221734219797),(1223,382843355748802580),(1224,218257487486980),(1225,68725315903517),(1227,549493036985049138),(1228,140203236311093),(1230,2150175607069896720337864199553028),(1236,3837386691975785865248),(1237,495453140528414761),(1239,1013428676904648840),(1240,136904298799288),(1241,8302007727800557576352),(1242,9335065929974206242976),(1243,139101106503744),(1244,1013428677844271264),(1245,1013428677844263072),(1246,1013431976379195542),(1248,1035937873579024425),(1250,17114652894),(1253,495453140528439334),(1254,1148541614534877334),(1255,959356339216719933),(1256,3689713644246086500356),(1258,17593729712135),(1260,69827377872958),(1261,1035896640617586749),(1262,1135033556780195901),(1263,138551887405117),(1264,17114579007),(1269,454892702778163205),(1270,14905446628856040955950),(1271,1135044010395533352),(1272,68916926151808524284928198),(1274,3689691126247949647876),(1276,563003285440167968),(1278,56629211316271),(1279,657599221734055969),(1280,2150190453584585924434242635448324),(1282,507923),(1283,1013428127551528980),(1284,572010485097168925),(1285,572010485097603104),(1286,17114521790),(1287,47833453936662),(1288,207993875794555023565875363844),(1289,98531513050719486512644174),(1290,130857387614409),(1294,10805649428),(1296,122060287959063),(1297,140203236450505),(1299,292768064666263573),(1300,5839044627),(1301,16912310332),(1302,262462633392378466706752110620),(1303,46731995906053),(1305,55531511914501),(1306,38085074315869460290191404),(1310,77077212210552893074104390),(1311,68726054076475),(1313,68725651234845),(1314,69827176046639),(1315,14905446628856040898589),(1317,1013428127551529120),(1321,8707800048278948495422),(1322,1067410293204492356),(1324,4094124070),(1325,57181517258799),(1326,2515288691101253948370709012561964),(1327,129757473218736),(1328,563003285842878496),(1329,563000535318634528),(1332,1013431976379097248),(1333,32039854998555396720312336),(1334,52232909922324),(1335,5838635016),(1336,712771),(1337,5704802357),(1339,35738289143837),(1340,999917329072070806),(1343,68725986992195),(1344,29139205857302),(1345,53329870954518),(1346,468430990793490473),(1347,35737282281494),(1348,53330676203540),(1349,140202632265903),(1350,1004420927289540672),(1351,1013431976714739913),(1352,2211045119104011747347490360803356),(1353,68725651284027),(1354,262473817100029646078455365636),(1355,68723839320093),(1356,1013431976714756297),(1357,1013431976714305681),(1358,68723033743380),(1359,140203236384969),(1360,544991084745760809),(1361,123153825849411),(1362,140203236393136),(1363,486445941273698372),(1365,468429892825489444),(1366,53881573187643),(1367,572025878663061551),(1369,8187830325),(1371,140202833731774),(1372,46733606690845),(1374,140203706294462),(1375,17114456257),(1376,76472860093848946206097584),(1377,4026966045),(1379,14227628085),(1380,69823350931504),(1384,8389042205),(1386,1148541614534819985),(1387,1148541614534877319),(1389,1013428677710028960),(1392,563017027993190445),(1393,5838733320),(1395,1148541614467653792),(1396,13540410107939457957927),(1399,9408852908468806017232),(1401,14905446626656480772125),(1402,1139534415481462938),(1404,68725181423645),(1405,69823350849558),(1406,436884902143975441),(1407,563003285440045109),(1408,6308945939),(1410,69521425955105635424600198),(1412,906210194384796718875747663942),(1413,17114603727),(1414,563003284097843253),(1415,71637267500358471861739718),(1417,17614360195767043513140630773060124676),(1418,1134975282328281110),(1419,314468809833471633322033012780),(1420,563003285440069692),(1423,252559716987521837668862312452),(1424,563000534513369133),(1425,47834259144711),(1427,17114554558),(1428,69825498636373),(1429,35736074240020),(1431,1013430876867469457),(1432,1040455223410761924),(1433,140202833797310),(1434,6308946005),(1435,17114521663),(1436,17114652862),(1438,140200484135007),(1439,572025879535558743),(1442,5838782483),(1443,563017029335531597),(1444,722988418703555085364703068164),(1445,14315123789751604518916),(1446,6308945958),(1447,1148541614467629206),(1448,17114603713),(1449,35738154803217),(1450,122060287959187),(1452,1040455223679312073),(1453,8302016736099391078601),(1454,69826370846742),(1455,91880170278820815613009925),(1456,69827176546369),(1457,262463237744553761983627837444),(1459,19948751844240868136501252),(1461,14610384306913283522592),(1462,139104194502857),(1463,262474421489161483201370275844),(1466,69825901010991),(1468,14227513365),(1469,116552259510322),(1470,2576175536713549185944262510354485),(1471,119687567288493311217205314),(1472,4686036001857030864941),(1473,3726656680787848798228),(1476,56629010014249),(1477,544992182982221832),(1480,5839044670),(1484,468429893160902701),(1485,15089914069593136472110),(1487,140203706294487),(1488,68726725238869),(1489,140203706294335),(1490,122604069830694),(1491,4612140932571314167849),(1493,46733808074805),(1494,69823350775825),(1495,752682354924100121503320932357),(1496,222855202075917003446466691076),(1498,9298194966416557285481),(1499,68725584339012),(1500,32947139744644019507281964),(1501,69825095983126),(1502,1787965338097451012),(1505,262463237744544753136515039236),(1507,29139809861637),(1508,68726724976693),(1509,1148544913673625776),(1511,68725987065885),(1515,563017029469773901),(1516,127002116546625),(1517,4685968447862754230310),(1518,17614238573116594006839822205619388460),(1519,1842008535035191302),(1520,468430992672546863),(1524,468412297619251205),(1525,292763115857379348),(1527,572025877991931983),(1530,68725584339004),(1532,92364681314325),(1536,3837314625581896466439),(1537,14462814842529937571886),(1540,69822545518633),(1542,123709823770784),(1543,105561505751093),(1544,499956188252192790),(1546,292763115253374996),(1548,459414994304696340),(1549,106113677393948),(1550,7181320242),(1551,138546988802140),(1555,247613700556247612757293187076),(1556,46732801286149),(1558,110016861721360227189096492),(1559,17114652838),(1560,1148541061422694496),(1561,2662693),(1562,1148556451766411303),(1563,12027628455864977121286),(1564,16980295843),(1565,1819512527936544812),(1566,123151745458197),(1567,68726724984883),(1568,563009332753956893),(1572,139646433140757),(1574,572024227247915055),(1575,563005484933021741),(1576,563009333223759925),(1578,722987208043732520057752944644),(1579,12913288357932669026375),(1580,136347495440417),(1582,463922444504784918),(1584,38387305766268417840873500),(1585,252559716987521837668862337028),(1586,125907840344228),(1589,69823350874134),(1590,127001042673703),(1592,126455716831366),(1593,11207614486),(1594,2535563671855448907461402672087084),(1595,38085074315869460290175015),(1596,38085074315868360040349718),(1597,2555846079644937008643969332379670),(1599,69824827367477),(1601,564568667961435045571306504368),(1602,47834460594229),(1606,136351858360373),(1607,270245116848013317),(1608,47831507533831),(1609,722987208486467894123423760388),(1610,307041168638452088749129244700),(1611,307041168638461097597651427356),(1614,53332153114644),(1615,53332153114677),(1617,53329065574417),(1618,55531041890345),(1622,119860593524936),(1623,127002116628567),(1624,572013781887393833),(1625,55529364168745),(1627,1035937871296897065),(1628,16979525732),(1629,17114652759),(1630,139103254118496),(1631,123151745294369),(1633,35736879530001),(1634,2150098845719558045365482201071620),(1635,562979093835259945),(1636,105559626006548),(1637,3136252770842604445716),(1640,10939441173),(1642,1783483729977917484),(1643,51682885386247),(1644,53330676531260),(1645,53332152852509),(1646,1148557006153949346),(1647,140203236532443),(1649,126450683093025),(1650,436891497200328721),(1652,14462814863972964352041),(1653,495453140527947798),(1655,13503588675189469765710),(1659,8486529200182671515712),(1662,262463238002875734110222065670),(1663,119860794826885),(1664,56631157776391),(1665,97315302416444),(1666,126450682732565),(1667,32038674262801896899411984),(1668,13422206997),(1669,8523595835),(1671,1026879545892315177),(1673,1013431976379195590),(1674,544994385696464934),(1675,982956430162043181591093911573),(1676,495453140528439343),(1677,117653515968533),(1679,9150611998933997396054),(1680,9335034403677772824780),(1681,1139534415481471191),(1682,123709488177345),(1683,140203236450511),(1684,2147663877),(1687,1010196854899879905402200621122),(1688,32039928803546090067722260),(1689,32038969482773466383122454),(1690,999917878961782916),(1691,7896071221203576725568),(1695,35737684910102),(1696,139103254085719),(1698,127007083225174),(1701,69826370871318),(1702,1148540514956050595),(1704,2150170653798176453410861072367660),(1705,50583239294995),(1706,50583239565331),(1707,563000536660934676),(1709,1148541614467752086),(1715,1824004582758588422),(1718,3800484196078147936288),(1719,9372080965826292457557),(1727,12396648917279309037584),(1729,572025876515127325),(1730,563003285440143392),(1732,262472608211103522349371146244),(1735,563003285440168001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754804 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9221d9c56d1425 0x126c07140d181a2 0x38e25f80e1109a 0x22f2124c993097d) (w 0xbec69186b3096e 0x48c07980d710d2 0x1c0400d876717f2 0xfa41ab87690862)) (q (w 0x21e3b280870ebe 0x21e04383490ed5 0x1d9c04382c50ebd 0x123c459401b8036) (w 0x292c4da8690810f 0x1ffa162c4311a46 0x203c00082fb8b4e 0x405e43499a4a))) (q (q (w 0x2de446b435787fe 0x2d441a443c3851a 0xd240d880bc8693 0xcc45343499a4a) (w 0x6021a4cd250692 0x30321a4c349091a 0x14221f8c13b091a 0xbc01c81a7027a)) (q (w 0x21411b80990136 0xd243f4402f87ba 0x6a465287648073 0xd2465c80390fb6) (w 0xbc646408587e2 0x1c2a017c13b0466 0x2c5c02340998692 0xbc3f08a950626)))) (q (q (q (w 0x101c373802b07ea 0x1a7408681210816 0xa3439985b1074e 0x226c11f824f03b2) (w 0x3243f287bf0fda 0x2141f887db06ae 0x2a52017c0990692 0x3644c8885d08c6)) (q (w 0x3e4540803d0b5e 0x1fb404c8295005e 0x93c44d81d90f7e 0x1f941d3823f0d3a) (w 0x1f6c064808506ae 0xe2017c3f10692 0xf0c2e740398066 0x1fe2042c48f0ab2))) (q (q (w 0x121c65640998882 0x52c03781ac8137 0x3234169800d0022 0x2a6c2c0830105fa) (w 0x26c15e85cf09d2 0xa340a6813b096e 0xbc1a48857121e 0x2641ab80390b62)) (q (w 0x169c01c802f010a 0x4fa01cc1c3005f 0xb3c10f406f8186 0x266234892c810b) (w 0x26e06c80dd0bd5 0x4f639a84fd0e39 0x4fe3ff8001101d 0x133a0d3c2490e21))))) (q (q (q (q (w 0x14c429a8d1f0016 0x215a0d4c5370316 0x29142e0421f80fe 0x1a041b782dd0aa2) (w 0x16d409986ab03ae 0x8ce034880e83af 0x1aea0d9c1b30035 0x8e400d42379a4a)) (q (w 0x5a60b4801a857b 0x12fa169c0270331 0x16ac3f842dd87b2 0xaac23885cc8603) (w 0x6be0d7801a8557 0xd262b782db0bc5 0x7da1abc1550f29 0xed426a41f784f2))) (q (q (w 0x164c4a28b61074f 0x11540fa874e8787 0x3cc179803d05da 0xf66060829d01f2) (w 0xf7638e8b2b0f59 0x1ba21f8c131197d 0x101e37586f7006a 0x126c5bf849706dd)) (q (w 0x16dc2e684d9070e 0x49400d84dd0b92 0x23d4004442f88e2 0x334449989b48883) (w 0x110e2d383730d7e 0xdfa225cb890385 0x2222ac4ad0966 0x7f42be44639162)))) (q (q (q (w 0x51c2d5831b0d72 0xc3400d83030cca 0x51e36a86bb01c2 0x1aec0a3843b0ea5) (w 0x21a42d64147861a 0xe6c287443b8862 0x228a195c2590656 0x2b9c21d811f19a2)) (q (w 0x160c461841e8737 0x138c22c89270a8a 0x1b2422a839b0d9e 0x1afc19585a5063a) (w 0x351412c843107d2 0x1aec208830d0392 0xc7618d86ba8393 0xca42af8637028d))) (q (q (w 0x71401c86c90b56 0xcae18e81c9061a 0x10dc27283a906fd 0x47c16483a28737) (w 0x16d446c84590736 0x1ca44e7832907d2 0x7142df855f0656 0xdfa0e2c31d061a)) (q (w 0x103454787bb095e 0xcae21b831d061a 0x1b3c0e285a70ead 0xc3418e83290656) (w 0x57c0a341c58b56 0x1afc01a8753097e 0xc340e486d5038a 0xc443ec8018828f)))))) (q (q (q (q (q (w 0x57e35f81470db2 0x71618687570b4e 0x71a0e4cd450d75 0xc3218ec7331a8a) (w 0x104c27d41c98392 0xbcc11286430c76 0xca6098895f139e 0x8e40d6834f0b19)) (q (w 0xcae186814b0076 0xd2c3ad8d4d083d 0xbcc194821503ae 0x1ca409889cf1352) (w 0x1aec18d842d0656 0x76c00d85450a8e 0x13bc3078463154e 0x71418e81c90dae))) (q (q (w 0xc3418883030cca 0x1b5435c81470db2 0x16840af41c582be 0x71618681c50ea6) (w 0x11fc28f8bef0d15 0x1d1c0ee85470b2a 0x245439787210a0a 0x10bc00c41c982aa)) (q (w 0x1b240e4857c8653 0x199401987d10b4e 0x1b6435c830d0622 0x57c18d81c5028e) (w 0x1b244e783288393 0x71418186650b4e 0x51c36c815f0316 0x72618681c90e52)))) (q (q (q (w 0x1aea194c5a10ea5 0xd0c36e41c98392 0x6b402b806d01c2 0x52c01d82390d76) (w 0x7140e4801b061a 0x6b2195c1470db2 0x85407080f700ae 0x1ca409889cf0c8a)) (q (w 0xec2d386c90656 0x1b640af830d0296 0x72400d81c5028e 0xcc22887288077) (w 0x7260e281470db2 0xca623f81c70651 0xc340af803b0392 0x1f4465781c68393))) (q (q (w 0x71401d83290392 0x51c36c830d02be 0xec2d5815e8077 0xdfc2478b2e8077) (w 0x1b742188a071a46 0x29720a3c7291986 0x35b43728beb0716 0x4c400484630112)) (q (w 0x1b5c3e881470db2 0x1b5435d8d450b3a 0x169c35f84bf19a2 0x1ae418186650036) (w 0x51e39486c90b4a 0x2e6413c805f0a85 0x8ec17988f10dba 0x3e402b81ad042a))))) (q (q (q (q (w 0x4c4181866501e6 0x7162d3873682bf 0x257c0af41c799a2 0xdfa0afc4ef0262) (w 0xd4c02b83390886 0x10c41f489af1a46 0xc740e3815f0db2 0x35142ce86d70fa2)) (q (w 0x169435c814b0292 0x1b2435d84110076 0x1b2461c81470e52 0x57e0368272828f) (w 0x220e2c1c50d91 0x57a0e3ccd10eaa 0x8e439981ad00ae 0x12fc66881c70036))) (q (q (w 0x1ae40a58149038a 0x51c01c86d90b4a 0x169c36441478d92 0x52e1a880188293) (w 0xc0c3328b5b0db2 0x1b240a48d210d7e 0xdf41b98377195a 0x12fc2414147828e)) (q (w 0x57e25f85248293 0x19a0e2c59d13dd 0x10dc4d94067826e 0x71e5eb84be826f) (w 0x2ee20d8c5a70361 0x96456041c98a72 0x9ce2b28d188473 0x23aa0c8c191097d)))) (q (q (q (w 0xc1411a430d8a76 0xc162978b08846b 0x16ba18ec5b51899 0x13bc3934329818e) (w 0x8c6118801a8657 0x6a0b2c1650035 0x99c00d426d84da 0x8ee11d801a84cf)) (q (w 0x6a114c2290035 0x1ac00d406d80da 0x6ae0d5801a80d7 0x61a00dc1ad0035) (w 0x62c0c241878316 0x62e0c5826e830b 0x95a0d6c0c31075 0x19940a5425781b2))) (q (q (w 0x115c176414b8606 0x2be400c426f85e2 0xf9a181c1470033 0x1afa00cc1470032) (w 0xd8200cc0190b56 0x5ec28d433980da 0x8340c243438dc6 0x15bc23f8656841b)) (q (w 0x168435f434b8d9e 0x18cc0a343038606 0x44c2cc8c00828f 0x153c5b54113849a) (w 0x2dc2fb85f10ad2 0x32445e386c70ec6 0x14a2126c29f09b6 0x1afa1a7c7d1028e))))))) (q (q (q (q (q (q (w 0x35c07c89bd131a 0x341a1b0c0f7096e 0x23c35d4373948a 0xee1b080570076) (w 0x99412281ff0785 0x27fc361408f84c2 0x168a01dc03b046e 0x172a11bc6bf028e)) (q (w 0x98626e83ab0826 0x8dc01d814b0db1 0x257c2f88b6a8297 0x98426c43618656) (w 0x1b5c594834a86ef 0x1b6400c86b90a5e 0x1b541a780a3006a 0xf2413240198296))) (q (q (w 0x18541d880d48297 0x12745578b3f123a 0x1bcc04740d58b6a 0x23e2da82c916c2) (w 0x94211bc019046d 0x3d606280f5003e 0xc621a5c599184d 0x13d21a7c4090712)) (q (w 0x323c1ec437d87d2 0x48c1bfc0c1053a 0xe6e3e988390713 0xe8e6b38d530bed) (w 0x177a1d4c0c911c5 0xe341e3866d0ace 0x2bcc16785f10fb2 0xd8c1e3438d8bee)))) (q (q (q (w 0xe3408a810106d2 0x24a414a861d0192 0x36406e89910192 0xcc2ce87ac86c7) (w 0xf0e11f80ca871b 0x3cc09283630751 0xd8e09280c30786 0x73217cc26705f1)) (q (w 0x3142114c2310452 0x29a41de43a988d2 0x107c0c1811f09d6 0x71430d849500a6) (w 0x60e219800b0a52 0x1fba0e2c4331205 0x14544b243bd896e 0xf0e2ca80e1129a))) (q (q (w 0x1d721e3c035006d 0x1e321e4c411000a 0x32418043d98a6a 0x104e160860c881b) (w 0x68a212c4250311 0x31c40d741a3974a 0x28f42e441af8366 0x2a7c4ad8816885f)) (q (w 0x204c3ef856f18ca 0x14d4299814d1022 0x226a21dc19f0332 0x300a221c02b0052) (w 0xebc20b44518c6a 0x30ec34744178832 0x30c222ac21d0ad2 0x354222bc16d02ea))))) (q (q (q (q (w 0x176443b88b717c2 0x118e2da84ef1236 0x11962a481590a05 0x15ea23fc49d1a01) (w 0x18c03744838b56 0xaf416d82f880c7 0x34a403e85ee80df 0x15b417e86cb023e)) (q (w 0x80c12382c10c16 0x98c13285610762 0x80e0ba885b19d6 0x32f224bc1c31035) (w 0x1fc40678c1502aa 0x1e8424b87110b4e 0x21b438840cf9036 0x33ac3fa44978f42))) (q (q (w 0x12ce0b2801a895b 0x2ed218fccff063d 0x5d449544cf8b56 0x4c00b803a89b7) (w 0x121e2478487001e 0x1632247c0390f39 0x2c12272c5570462 0xc1227ac4b515ae)) (q (w 0xc16278887715d2 0x344c2f383c509e9 0x1c521e2c4b50856 0x2d3a27dc83115a2) (w 0x2394132832d01ae 0x13a227ec4b502ea 0x8da257c485095e 0x3e00b8013001e)))) (q (q (q (w 0xaf4552839907b6 0x2712009c56f19be 0x440a34017896a 0x3a0a3c015001a) (w 0xf6e46484b11376 0xf6a274c42b0276 0x12ec00743db8856 0x31cc00d44b18962)) (q (w 0x13ac25c800e8977 0x10dc09b83e9095e 0x2b6c25884ea826f 0x12c669b879c895f) (w 0x824424829b09bd 0x27f442b81310f02 0x1f9411f869d0fc6 0x2fac26f44b98386))) (q (q (w 0x140e1a8871c89d7 0x141e34e85059072 0x2e4063836105a9 0x26046988bb71742) (w 0x137426c83ab0fc6 0x1a740518d8514c6 0x141c09884690f8e 0x1faa25cc4b90ba2)) (q (w 0xf9c22d8403129e 0xf44497450788b6 0xbc410d81f304be 0xeac20e863f058e) (w 0x13646c28a6309ba 0x11a43e38a9314fe 0x141c25c41f38262 0xf4622384488437)))))) (q (q (q (q (q (w 0x1ed439a86d106ed 0xdfe1bf870c86ef 0x102a10dc21b0fb5 0x3242ba80990b0a) (w 0xd44382441d88d2 0x1e5c3d3879d0893 0x1c7210dc7df0436 0xe74132439b8736)) (q (w 0x10f4007439d81d6 0x156c24385ce8973 0xa2457a450781a6 0x141c2bb800f039a) (w 0x2ccc5cf80d3010e 0x215c146873f039b 0x215c03f821b028e 0x3a03fc21b006a))) (q (q (w 0xa2655b821b964e 0x1fe03f81c30fd5 0x16fc4ef84d30e15 0xea03fc07f0a0f) (w 0xee00a800d0022 0x1c1203fc07f0fb5 0x1fc3cd450995f2 0x732286c7bf00ff)) (q (w 0x17a2287c03b19ba 0x2b4438645158ac2 0x1f7a28fc48f0ffa 0xb8403480c9193a) (w 0x14963ed850d00fe 0x149405e80350fb5 0x2b8a292c50d00fe 0x1c0d9811f00ae)))) (q (q (q (w 0x28c22d873302d2 0x143417082bd00d2 0x1f6c03f852504ce 0x8fc59082f480ff) (w 0x14ec509882a85eb 0xc841788c3b06d6 0x17dc64982150cfa 0x36431381b30bf2)) (q (w 0x26c0a68057007a 0x243c07c80f317d6 0x104409880c90412 0x16c4138869d047e) (w 0xbc44158c3a8643 0x6cc64982150a5e 0x36402b86270bee 0x3e404d814d01ba))) (q (q (w 0x824487884917d6 0x8fc19081310192 0x6ce2d882710d3a 0x6cc190c7a70891) (w 0x5ac07941b38d3a 0x6cc42c416b8d3a 0xc6461981608367 0x263c23981db09fe)) (q (w 0x244c1ea81e304a6 0x21fa0b0c0c9053e 0x34c243450d87d2 0x34c0b0839a81a7) (w 0x1fc0d984b51532 0x34c3a488e28a4b 0x14940648a9908b2 0x6ce0d984b500fe))))) (q (q (q (q (w 0x1ed43fb813106fd 0x7241ea437f8f3a 0xdfc3f843d5920e 0x17b4386437f8366) (w 0x149606987fd08b2 0x2bba2a1c4e508bd 0xdfc21883e90a4a 0xeca0d9c07f0366)) (q (w 0x27b45cd867b0da6 0xdfe277895f1352 0x200c1bf895f0e85 0x3e4290803d0b4a) (w 0x4c40648aff1092 0x28c4008805100e 0x23ea1bfca730ba2 0xea460788470716))) (q (q (w 0x12fc1f9819105ba 0x12fc1d685208767 0xecc3874525853e 0x78e29281e31216) (w 0x5863bd81611035 0x207a0f1c52f03c5 0x1d7441883830806 0x6cc1bf816103c6)) (q (w 0x78c01a821e83c7 0x107429041e38366 0x12c43e687a119ee 0x6cc2d881e30dfe) (w 0x1c3409583768367 0x2d9a10fc79d03c7 0x6cc42a437796a6 0xdfe15284d28367)))) (q (q (q (w 0xece34e81c30a09 0xde45db80290db5 0x361453183ab1302 0x4c4201cd8f0d3e) (w 0xa0c34e80a30ba2 0x277220ec5bf08d2 0x22413080b906c2 0x1074098869f1466)) (q (w 0xecc2df84690506 0x17c4c840898d3a 0x190407c80f3044a 0x18f431c85f51ace) (w 0xbb417982c30206 0x7c307405f8d3a 0x3e407989910042 0xa4c31e86391ace))) (q (q (w 0x257c195805f0546 0xfc402fc4ef0d3a 0x70c40d83e71022 0x6cc04488151026) (w 0x1e9c22487a08113 0x22634e808904c3 0x70a195c459165d 0x35c4e643b38366)) (q (w 0xf7638e80c307ba 0x17c22f84e50e25 0xc9202fc37f0e2a 0x1f1c02f87050186) (w 0x2b9c22c811f07ba 0x10c41d983e91532 0x22403f84b50076 0x15c43e18c408077)))))))) (q (q (q (q (q (q (q (w 0x70c290405f8b62 0x12c42b8837f064b 0x6cc2d880890076 0x4c423484028077) (w 0x17441f3857b1042 0x4400c40898822 0x206a00cc015001a 0x1c521eec69d0a0a)) (q (w 0x1076415840386a2 0x224279852f0af6 0xec0e1869d07ba 0x24dc0a140898366) (w 0xf9c67b444988d2 0x22601d81b30112 0x2492258c3e90a85 0x15742498289023a))) (q (q (w 0x2a64573845f0462 0x1fc21884b50032 0xbfa044c0890766 0x200a144c9390622) (w 0x64407142ff8a5e 0x38c17f880481c7 0x169417f43b38af6 0x3fa000c0010eba)) (q (w 0x7cc40a8801187a 0xecc34e852109e6 0x7ce044803b0002 0x1c143d3879706a1) (w 0xa220f9c1f30f42 0x14842b886f908ee 0x14bc401800102d2 0x2240f980350bf6)))) (q (q (q (w 0x60d985b10076 0x1ff43ce81e30fe1 0xee00081b30386 0xcb417682c1085d) (w 0x12c43f989f10a5e 0x2b9c3688459023e 0x12d421883e915de 0x1fc0e187fd0076)) (q (w 0x1fd43ce87370366 0x87c3fe403b8002 0x30ec5238b528113 0x2a1c07b826f16ce) (w 0x2cac05a80bf1182 0x3844b8870d0246 0x1fbc3da87f70f3a 0x600087f50076))) (q (q (w 0x3a01dc0350179 0xb6c22f8b270aba 0x415e807f0282 0x6e407f40bf828e) (w 0x32405f806907e6 0x3fe00082e10d3a 0x2fc3f78cdb0e19 0xb8428f80ff0fe2)) (q (w 0x3a05fc0ff0002 0x15dc54583990986 0x103c0a081ed057e 0x6600c873681ff) (w 0x2fc15e80ff00dd 0x600c807f0002 0x2037c16b0c71 0x12fc3ee407f889e))))) (q (q (q (q (w 0x2fe03f87df15fe 0x2db44cc833b03e1 0x15bc25f85210bc2 0x2bfc0b041418002) (w 0x2fe03f80bf0282 0x2fc3d08c9f0f3d 0xf9400740bf80fe 0x5c01a87dc8283)) (q (w 0x247c16f85e2828f 0x2fc2b7814707d2 0xac205fc0190002 0x51e328816d14b2) (w 0x15bc1938d27001d 0x5a6064809882c3 0x2fe05f83490001 0x6ce3d0837f0e21))) (q (q (w 0x180c61d808b05e1 0x1a741e6836f0d02 0xf72045c3cf0262 0x104c47841b98386) (w 0x2e842a28587042a 0xf2c24a83ab1302 0x4c46c784d91b0a 0xa0c2b7869d0ba2)) (q (w 0x70c20881e388d2 0x1a7405f83210372 0x6cc40d41b98002 0x6ce0dc80bf0386) (w 0x6e60d980bf0649 0x42df80e303c5 0x38c3cf41b98372 0x20020dcc1b30372)))) (q (q (q (w 0x40d981b91976 0x15bc1cc81608367 0xd240d94161857a 0xd402f41b38002) (w 0x3c1f285830a8a 0x70c29083e706f6 0x42b78cdf002e 0x6cc00981b3017e)) (q (w 0x32ec3f740138002 0x6000801300fe 0x2e22009c1c30111 0x2884440407f93c2) (w 0x2fe0c7889a8113 0xa5c0d9c5b912fd 0x33ac16085148373 0x35c25a817504ca))) (q (q (w 0x14cc21884b50846 0x91c1fb859a83c7 0x3b43138b4883e3 0x204a0f9c1930136) (w 0x288c3ef421f9672 0xafe29982899026 0x2c64663838b0391 0xa7c11f83830752)) (q (w 0xc860548b4a85ff 0xc962348c2d1631 0x361426c833309b9 0x18fc360832505ca) (w 0xb1c161869d0152 0xc9e2df84690506 0x13c40a881570395 0x5d43a280f109de)))))) (q (q (q (q (q (w 0xc9c15186448397 0x53c26f43338a6a 0xb0c34e823f1102 0x5d40cd801f058e) (w 0xc821a4cb8b0a66 0xb1c161863519d2 0xe66095870e8707 0xd241c181d905e6)) (q (w 0x2e2c0ba819b003e 0x12fc19b88070a66 0x2cdc00082c10ba2 0xd262798008866f) (w 0xb0c16382ff064e 0xe6453143278146 0x11a459b80a3064e 0xcdc1998001066e))) (q (q (w 0x283403443278002 0xcde16084bf0667 0x19841684383864e 0x32417a43998bee) (w 0xb521d9c4690753 0x355c58c85cd0342 0xa1c04c43cd88d2 0x16c6bf428788d2)) (q (w 0x2ec08485eb1b0a 0x1b1c32882af050e 0x18ac31686290d26 0x66c0cf81630c4e) (w 0x11a4141869d18ee 0x16e1e682790b7e 0x2ee5f481a10815 0x2ec1d9834900b5)))) (q (q (q (w 0xe8c330405b88d2 0x76c0cd817305a2 0x11a405d869d0b9a 0x12aa0cfc1b5036e) (w 0x68618c835f07be 0x2640b980b90ca9 0x76415681dd0336 0x11a405d869d033e)) (q (w 0xb5202dc3b300b6 0x112458c85cd0052 0x2341b640b988d2 0xa1c157810f0212) (w 0x18a434986c70ca2 0x65c0b1862b0c5a 0x102a046c53508d2 0x43e234809905aa))) (q (q (w 0x98c20282d5125d 0x66408780ed0612 0x31dc2288201011a 0xecc2df84690506) (w 0x16c29a80b904f2 0x1b040668286811b 0x662066c5f5145a 0xb4a010c02b0042)) (q (w 0x5bc010840b003a 0x2e413c808d019a 0xecc2df84690506 0xb4200ec05b0a6a) (w 0xe2c18c86670cb2 0x11a42e88b190b9a 0x682010c0010a6a 0x196c33086690d62))))) (q (q (q (q (w 0x7745d0884f05a2 0x104423485d10042 0x6d40db80010a6a 0x11240148b188043) (w 0x264014884e811b 0x74010808d03ba 0x42e8841100b6 0x761c18469064e)) (q (w 0x135c24a860d0e29 0x27d46c283df0212 0xb545a2892f01ca 0xb042e880b918ee) (w 0x14cc2df84690506 0xb7401480a30a6a 0x392010c001193a 0x10640e383350b26))) (q (q (w 0x19e44b38319082e 0x196c32f865d0cd2 0x840db81b505a2 0xb7429985350052) (w 0x1a405183f3193a 0x17441938383003a 0x32f200ec0010d3a 0x206c10f81c311ea)) (q (w 0x204a010c8150002 0x17a430685611356 0x11cc0e440298b1e 0xc8202dc5c90b8e) (w 0x115c21d819b003e 0x1b0400082c10d6e 0xa22046c8150152 0x1a74052809981e2)))) (q (q (q (w 0xdd440a82c70586 0x842648029011a 0x29600082c1003a 0x132401480990119) (w 0x400e82c10042 0xfd405084528133 0x2642548c751152 0x1a742e880a5054a)) (q (w 0x1ac430f82c70586 0x2341ba88151876 0x8440084c90052 0xafc00082c1003a) (w 0x23600e80011002 0x2cd44ac819118ad 0x174461d86b1011a 0x66a046c01d102a))) (q (q (w 0xa42e381db08ae 0x405188010992 0x200204cc0210546 0x1004511832d12b2) (w 0x429988130fbe 0x1e8404c808c8143 0x28405188010f7e 0x1faa00ec2c1003a)) (q (w 0x1482046c83103c6 0x2c4c2d283210aaa 0x1042cb8803003e 0x239428d87450336) (w 0x15bc2fd8b8b02ea 0x201c25e8abd0ac2 0x434e82c11666 0x26659980688083))))))) (q (q (q (q (q (q (w 0xd402080a5806a 0x17ea020c2c1003a 0x42998b331672 0x76c02f85208153) (w 0x5d4401819b0b4a 0x22142b085fb0e8a 0x2ccc01d84bd157a 0xd40548041039e)) (q (w 0x400c82c1003a 0x2f0a01dc8f1003b 0x1a7448081b91aaa 0x1062df84690506) (w 0x17e61780550419 0x2e2c0ba80ef04c9 0x2e402f88128173 0x7400082f1141a))) (q (q (w 0x1efc3d240b98076 0x33622780011712 0x242d282db0f59 0x33605180cd0002) (w 0x50a072c2db0f49 0x2e2c0ba80ed013e 0x27c02f80e4813f 0x27e000801d019a)) (q (w 0x144404f82db1519 0x16fc23482830176 0x283400e85d1019a 0x1e8204fc0b90002) (w 0x27e05c809f0f7e 0x27c03488f11001 0x33a04fc0a3003a 0xb8417582a311e2)))) (q (q (q (w 0x2e604f801d0002 0x28c03480cd1419 0x17240ee85c48177 0x6416f8332819b) (w 0x28c05c809f039e 0x2c2c08d84b8813f 0x2b9c3f540b9896a 0xa340e682f1023e)) (q (w 0x27c00c801d05d6 0x3b400b89da81db 0x404f82eb09fa 0x48c2c440ed803a) (w 0x7404f80ed05e2 0x34c54c879a81db 0x262069c4b50a1e 0x28543cd40998146))) (q (q (w 0x13f404c80e50ade 0x3b4034801d0002 0x26416d809f0146 0x72204cc09f01da) (w 0x28204fc92f168e 0x107201dc0990076 0x1a7404c80a10a66 0x5b429340ed8002)) (q (w 0x3b42b7801d1202 0xb6c55f821a81df 0x3bc1f387a304ea 0x14d400c803b01da) (w 0x39201dc0010132 0x2704573811f05e2 0x4299801d0bf6 0x17c01d80990152))))) (q (q (q (q (w 0x404c803b0152 0xc94174836c803b 0x18f42fa86930d82 0x1e4201dc4691526) (w 0x2a2201dc03b09e6 0x1a742fb8d6701b2 0x30d441c84548133 0x4c403e8a2f0132)) (q (w 0x266000801d0b4a 0x430284c900fd 0x404c80090153 0x110440140998146) (w 0x201440385210b4a 0x417080cf0132 0xcdc05d40998146 0xb0422540998132))) (q (q (w 0x26440980211036 0xbfc22840218002 0x30a40dc804103ea 0x11a40ea85bf0506) (w 0x88410b803a8083 0x7542df82830146 0xee000801d08d2 0x164c2cc8245013d)) (q (w 0x114451a81b28133 0x5d452d809904be 0x11a40ea85bf0506 0x2ee34e8402813f) (w 0xec05d8349013d 0x174423482830082 0x16fc0518001003a 0x16c26480288077)))) (q (q (q (w 0x87416082c305c6 0x31d404c40298f42 0x2a1412f83b1048a 0x205434e802909b6) (w 0x1e8410e8a5b02ea 0xa43a081ca8053 0x204c40087bf14b6 0x28c010803b102a)) (q (w 0x86000801d0ba2 0x4299882b0175 0x2ce2010c0210142 0x84014c00100be) (w 0xee08886388043 0x2342d280a90385 0x8400b80010042 0x16341898a548083))) (q (q (w 0x1f745e585fb0396 0x16940d4853707de 0x1044038521080e 0x17442d88221042e) (w 0x8401a801d042a 0x21d417e40418002 0x13f403f82c10572 0x1474266801d042a)) (q (w 0x1a425a80d30f5a 0x8400c80350082 0x5c41885330002 0x4020806901a6) (w 0x297a020c021006a 0x141c020405b8aae 0x2340f18714811b 0x4010804106fe)))))) (q (q (q (q (q (w 0x1622046c021002e 0x84046804106fe 0x13f416080a48083 0xd402080690fc6) (w 0x1e92046c0010042 0x2340f18ae70276 0xd402080690002 0x5c034408d8042)) (q (w 0x26601080350082 0x27043d2805b0a39 0x26404685330e96 0xd40208069096a) (w 0x6400e82150042 0xb0426d401d8002 0x862f085e50ac2 0xb1c161829f0781))) (q (q (w 0x1a5401080008083 0x743fa801d0ba2 0x241410b824c8043 0x1fca02dc1310c8a) (w 0x1fdc00088f50b4a 0x743fa81c3003a 0x5d40c9885e811b 0x27e22a82d88133)) (q (w 0x241404f80990bed 0x5d45a287b50fee 0x4c400e80010456 0x1fc43fa808d0ffa) (w 0x8600e80210fde 0x1c32046c1550225 0x2ce4160818d053a 0x4c0008021003a)))) (q (q (q (w 0x4e00e87f105c2 0x1f6a010c9890fe9 0x4c00e809983c6 0x15845d1409f8002) (w 0x1fbc0708ceb04ca 0x4c00e8175013e 0x4c00e80210002 0x3c1f181f88027)) (q (w 0x17c0c2820712b6 0xcec02a8c2f0ade 0x1f6c29a87f30802 0x400985330fea) (w 0x1a5403f4013803a 0x1cac37440218ba2 0x13cc10181f31946 0xb9c01080090572))) (q (q (w 0x1ed400c85d10822 0x74009879d0a66 0x2cf200cc00102ea 0x3845a68ceb05b6) (w 0x14cc0ba80190fde 0x4009879d0fea 0x66014801d0fe2 0x400e80990fe9)) (q (w 0x2d340a584ac8043 0x5d401087ef01c2 0x6400087f50a66 0xb6c55e4001803a) (w 0x1e7400c80010ade 0x2a22000c01d0026 0x4c411f89fd09d6 0x6615282108027))))) (q (q (q (q (w 0x82446b828f0025 0x169c00040138262 0x64385401d8fd6 0x1f7c00e81310d3a) (w 0x3400882368043 0x21b4385400d802a 0x4ac00c40118f36 0x6601087a0802b)) (q (w 0x843d683a10e09 0x6600085a70032 0x1ac0d7816508bd 0x107c0738271115a) (w 0x642168a7900a6 0x1efc00680010b62 0x184c0b080108033 0x2592008c0190002))) (q (q (w 0x168c00040199322 0x206a008c0110043 0x4741e24029962a 0x9646ad83db002e) (w 0x13ea008c0010022 0x10435e40178112 0x76384801c8083 0x4400085a7002d)) (q (w 0x400e842d0c26 0x1efc1ec87a0802f 0x1f7c21685ab1022 0x42d380171036) (w 0x168a008c0210022 0x169c12c87eb0d12 0x4626480010022 0x1ac1cb80af0729)))) (q (q (q (w 0xcf4040835906a6 0x235a00bc31b085a 0xdca00ec89b192a 0x2d82010c48103ae) (w 0x1772029c53f0a76 0x194a02ac2cf0dc6 0x53c158407f83ee 0x942044c24f04a2)) (q (w 0x227a04cc24f192e 0x167404fc71b08d6 0x10e02188408143 0x168409e40a58142) (w 0xd1a050c0a1014a 0x2a60a080a58b86 0x3c1f283bd09c5 0x10cc20881c5014a))) (q (q (w 0x1e12057c5a10fe2 0x167c46a40bb8b3a 0x2a2067c477053e 0x10cc25a84e30f6e) (w 0x16a406780ba8153 0x11dc0c1871e819f 0x33c05d84590152 0x28422c80af020e)) (q (w 0x3c1f284908153 0x13d2052c1c5014a 0x1c6a057c7bb138a 0x1fa205dc0a91b06) (w 0x2a405088190862 0x348c481800e819f 0x316405d40d3887a 0x2bc42140bb8152))))))))) (q (q (q (q (q (q (q (q (w 0x11dc3fd82590176 0x1c6c06780d31082 0x2a40508819096e 0x12dc06940a188b2) (w 0x3c66f83be8153 0x2bbc3dd83e907ca 0x2842df838c815f 0x168409e87f08177)) (q (w 0x11a43d640cf8176 0x9b42d940e58f42 0x33c01980e481cf 0x1ffa05dc0a10176) (w 0x27c40c40cf9ade 0x2ec40c80430176 0x11dc27487fa8087 0x10c01c88410e36))) (q (q (w 0x29204fc0a10f56 0x1164021809f0866 0x20941e585528087 0x1f3c092836309ba) (w 0x169c3fd8043106a 0x210a04fc71b057a 0x210204fc09f0f7e 0x8fc38d809f10d6)) (q (w 0x1ac259409f9032 0xa5c154863880d7 0x1eaa052c9910143 0x27e04f871b10da) (w 0x3042d381e11081 0x209205dc8190e36 0x10c06485a51706 0x1fec04f8af91082)))) (q (q (q (w 0x7b204fc71b0176 0x3413a40bb801a 0x1e006800681cb 0x34d2076c00d0775) (w 0x3422f40ef801a 0x25e006809681e3 0x22b2083c00d061d 0x3407f4109801a)) (q (w 0x36006822881ff 0x43e4208ad10e35 0x44604f84e90f55 0xe442080430dc1) (w 0x1fec064809f0f56 0x1eaa088c71b0222 0x123405441139a4a 0x2ae43fd40a98856))) (q (q (w 0x1fa4088871b04b2 0x3b411c409f813e 0x4462188d230dfa 0x2802083c10713e1) (w 0x46e11f8a050f02 0x27a08ec48b001d 0x237c3f54095812a 0x13a095c59d0fda)) (q (w 0x1fc2027c7db15fe 0x4ac04f41418306 0x13a095c0950086 0x13e04f80950b42) (w 0x4ac027820b0fbd 0x25cc1c6404f813e 0x25604f80330f5e 0x9643ce85090719))))) (q (q (q (q (w 0xcc04a87a10066 0xc7a04ac09f009e 0x3e418180ed00ae 0x24942138b550842) (w 0x3cc26c80d7092a 0x4c421a87fd0192 0x237c3ff40ed8b3a 0x3b62d080ed15fe)) (q (w 0x168448981410ffd 0x4ae2ce80ed0f0a 0x26c20a0c9130fe1 0x1e142d081410316) (w 0x10c04a812b01da 0x27c02780330b3a 0xc0c118806a8087 0x23b45aa84250316))) (q (q (w 0x2c07884c91122 0x10c21a85b30066 0x31ea005c09f009e 0x1c6a021c0e1047e) (w 0x1eac01c88191506 0x2561218a00809f 0x202c070804f021d 0x92438d404f8016)) (q (w 0xfa421b84ae813f 0x13c0708d3e81db 0x13e38d800b1016 0x1832087c15507a9) (w 0x39616d80e50996 0x4ae45485b90c9d 0x2dba0a0c59d1019 0x38448e80f50912)))) (q (q (q (w 0x50e24e8b01047e 0x52e027800b107d 0x1c3a0a7c7930ffd 0x39c21c880111a6) (w 0x504034879f101e 0x502034c04f0016 0x346c005804f0aaa 0x1a600587ef00d2)) (q (w 0x13c00580930281 0x13c0c585b28127 0xb8404988010872 0x13c3f780690296) (w 0x7ac0a040698016 0x2e02780690016 0x622034c49d0329 0x1e7200dc01b045e))) (q (q (w 0x24e02780330b42 0x12fa073c033009d 0x24c073800b0f0e 0x39e3ae88308127) (w 0x1c32027c5a1009d 0x384049804f1a7e 0x2c0498c850016 0x13e2d588288017)) (q (w 0x2962049c2b51831 0xac431781bb02fe 0x26c06c864d0bde 0x5060ec869d041e) (w 0x1a7431c82810031 0x52e02382808033 0x18720b0ca27049d 0x126443280fd1322)))))) (q (q (q (q (q (w 0x16f468582cd050a 0x30447c80270d3a 0x9e11f824f016e 0x3f60608ccb1755) (w 0x6920b1c5a70e39 0x7a4590863908a2 0xe43d34165847e 0x14ec41e883916c2)) (q (w 0xe43cf416f8a7e 0xee483803a82e7 0x20320c1c48f0ff9 0x32417d417382e6) (w 0x62e61f824e830b 0x63641980111009 0x20320c8c3890e3d 0x58a0c9c8450022))) (q (q (w 0x148460c81638182 0x6661e48411032b 0x1a1c226836919dd 0x151c222868c8337) (w 0x2f240f482cd1a16 0x1b343368128833f 0x9ac60d83da8253 0xe2438641a1899a)) (q (w 0x14ec59f8814834b 0x2f2454881e88353 0x1ebc008879e835f 0x6d6008871e8367) (w 0x6de40080111039 0x281445d8bb11559 0x10ac24680d28373 0x71614b802681a7)))) (q (q (q (w 0x5820e3c23f0a81 0xb2457d8047198a 0x2dc062823f00f6 0x8fc4fe84de8393) (w 0x201c008883c8397 0x6d60da870e839b 0x61600580110309 0x62a0e7cd411035)) (q (w 0x1220c5c2a90dea 0x12600581751a2a 0x61600581850325 0x75646b81d91135) (w 0x75e14d83311591 0x15e20ecc4ef08c9 0x2ab202fc34500be 0x1344185840b0d0a))) (q (q (w 0x110c062862f0c62 0x11c58f817f0412 0x9c24c8a051202 0x235a0bfcd0b059a) (w 0x30454180cb054e 0x11c0a040cb847e 0x226c46b89eb0132 0xa5412741db847e)) (q (w 0x275454041dd8482 0x275407941e18182 0x5ce0b9880083c7 0x19b20f4c1830fe1) (w 0xb3c0bc89eb105a 0x20720f5c23f00aa 0x64c0b980110072 0x3e41048b6683db))))) (q (q (q (q (w 0x10c425b841e83e7 0x52c07d41f5867a 0xa6403741f78592 0xb940a5890080df) (w 0x1be14c88d700de 0x52e41480111005 0x1f8c07382590fe9 0x7ac67281f283f3)) (q (w 0x30406581e104ae 0x16ac40f871519c6 0x7ac20187f483d7 0x82412b885c83d7) (w 0x49406581dd03c2 0x72100c89b047e 0x5fe10081db02fe 0x40423780730229))) (q (q (w 0x5ac0f9861d0cda 0x5743894073824a 0x16ec50280730282 0x21402a82cf02f2) (w 0x235c2d2817f0376 0x2de4039c23f1136 0x35c58a41018b4e 0x1fac40687fd0102)) (q (w 0x2502080c1eb0202 0x83c02a833d01ae 0x243c0bf87eb101a 0x8fc039835110ae) (w 0xac4e840738192 0x7841a684dd1aaa 0x4940d6846b0fb2 0x1cc08041158192)))) (q (q (q (w 0x3494409407383d6 0x1f7a080c7e30f4a 0x1bb20bcc79b005e 0x3f41888b310672) (w 0x1520bfc33d0242 0x3cc31c80d71282 0x169c0f4817f02d6 0x5e419e80c103ba)) (q (w 0x5fe0d0871082f3 0x3443d1802f1021 0x169410780dd0282 0x5fc0f48857121e) (w 0xbe080823f02f2 0x1fac40d8d250f59 0xbe0398173005e 0x169c3ff81150e3d))) (q (q (w 0x64c0d9801103da 0xbe005802f0466 0x1b9c3758a690dd9 0x226c0a681ab0476) (w 0xbc408f812d01d6 0x7dc02a8911092a 0x9c40b0816d051e 0x8fc16480fb18d6)) (q (w 0x2c4170800b0b62 0x2bf45b34055805e 0x1bc0f18257058e 0x169c3ff80c901f2) (w 0x2c00881310412 0xb0404e8cd880df 0xb84037880f1672 0xb12037c00b031a))))))) (q (q (q (q (q (q (w 0x6143f6837d143a 0x2c0c984970022 0x403b813680e7 0x125c03987dd101e) (w 0x1540c6819300de 0xbe005802f05c2 0x25943b980f518c5 0x10a43fb80d703e2)) (q (w 0xcf42eb84950c26 0x1f9440381cd047e 0x6f429d853d1056 0x1a74005802f0a7e) (w 0x130400b800e805f 0x19c200bc613098e 0x3ec291816d092a 0xd4438f40558592))) (q (q (w 0xba039c7ff00df 0x34140ea402f8332 0xbc68481d480ef 0x30400b870c813b) (w 0xbc03b81d50192 0x346c0ea4077813a 0x1dc0738005005e 0xbc0ca880c805f)) (q (w 0x169440f402f80ee 0x1f8203bcd050eaa 0xbc68487550b4a 0x65c2d28d0e813b) (w 0x49406c80f910ba 0xa2c34e81dd1506 0x226c30b8755047e 0x35c4a08d0a8283)))) (q (q (q (w 0x1694410820f0ca6 0x1d5444d824f0282 0x2de411f8c09067a 0xe440841418b4e) (w 0x3243aa85a50f46 0x1dc2d3814103d2 0x1520a0c09d005e 0xbc03b8141067a)) (q (w 0x51c4444055813a 0x243c1a8820f1322 0x7b42d387ff10ae 0xa2c0e6869d0f5e) (w 0x8fc00584110022 0x27402a81cd0322 0x44208802f00ee 0x2de202ac69d0016))) (q (q (w 0x15602a81d50b4e 0x1de3de83890e21 0x20412c80d70051 0x243c07481528053) (w 0x20e43e980290ffa 0x20c400584110326 0xa601780550fd6 0x1d5402ac5ab1005)) (q (w 0xeb2040c0051a36 0x2043f780c90eaa 0xa40738005005e 0x259405f8a6e800b) (w 0x20340b1808181c2 0xa4002802f0a42 0xa643a8136800b 0x37406c820916c5))))) (q (q (q (q (w 0x2a0c09281dd03aa 0x6e2017c69d0182 0x8fc46b801d0132 0x9a04ec02f0d3a) (w 0x57404e81c70496 0x13bc016870702b2 0x8fc0ce869d0a5e 0xbc38980278016)) (q (w 0x27611f83ff033a 0x13bc1a180cb0e3d 0x142c04e843f009e 0x284a04ec69d0016) (w 0x14bc0ae83170ce6 0x14f4410873d07ae 0x14e41b583650a76 0x2c00885ab013a))) (q (q (w 0x2a5204ec00507fe 0x166c38980d11b12 0x11c13f85a50a26 0x26403f85bd14b2) (w 0x2de45bd81d5003a 0x8fc0ce802f0e1a 0x272a00ec09d000a 0x2084424852f04ba)) (q (w 0xa3417e85a5023e 0x176442b82bd0582 0x14fc29d87f70f4e 0x274002800b003a) (w 0x740e68072803b 0x2c04e8ac70022 0x201c0138054803b 0x74002823307fe)))) (q (q (q (w 0x1ee41a8870e805f 0x7401787ef100e 0x40d8813e803b 0x2c00e84110b4e) (w 0x193413c8088803b 0x26c064811510ae 0x1241458d150ffe 0x8fc5c4888102ea)) (q (w 0x2c56380010a66 0x76002801d0b4e 0x75c176828f0395 0x1a7402982c918d6) (w 0x21b4104871f005f 0x7400580110262 0x8240174073800a 0x7600e80050262))) (q (q (w 0x1a7414d828f038d 0x71a017c23f13fa 0xbb447c81d10586 0x4c4009802f05e6) (w 0x4e11f89fd0d3a 0x4fa017c15f100d 0x74044c5a70002 0x1f7a00ec00b00e6)) (q (w 0x2802039c79b0072 0x3f408684431aaa 0x18e442b823f02d6 0x204204cc0c903ba) (w 0x1ab42d285ef01a2 0x3453684a50222 0x3642b182771a16 0x83c03f8c9501ba)))))) (q (q (q (q (q (w 0x243c0ea819d0132 0x1044039823f10ae 0x362d381e90192 0x3241a58c55127d) (w 0xe8c055834e80ff 0x189c31585eb0cde 0x205203fc0c900fe 0x1744006809982de)) (q (w 0xd42d38182801b 0x7a204dc77b02e6 0x26c2d3800d14e6 0x14cc024400d8016) (w 0x2f6a006c00b001a 0x14cc2b28171059e 0x3634e800c813b 0x104400681ed0365))) (q (q (w 0x224a006c00b0136 0xe4c1b785bb132e 0x8fc2b1851307a6 0x163c1ae40ab81f6) (w 0x14c5b083810bba 0x4b410440bf8592 0x11f405f854d0156 0x1a9c22189eb004a)) (q (w 0x27b45cd85f70d26 0x1ec50280470532 0x75c0e4889b11ae 0x1044029823f0592) (w 0x1034408407b801a 0x34436807a8157 0x1aba03dc005003a 0xebc50984a50cee)))) (q (q (q (w 0x17742c785bb0a32 0x32e2b282cb0bb2 0x10241fa84a510a1 0x18f401585630d62) (w 0x75c487811b017e 0x32406580530592 0x104403d802b8f02 0x1ee002801d001a)) (q (w 0xbc00685a70349 0xbc01a802a805f 0x34005807b0ef6 0x32015c005003a) (w 0xbe002801d11a2 0xba03dc4830fe1 0x2a4386402f8182 0x74285807b005e))) (q (q (w 0xbe002800b0056 0x3e4194803d00fd 0x13b201ec0c901e6 0x10c41f48a07090e) (w 0xf408f87110e16 0xbc06480530712 0xac297801d001a 0x14bc15d80050016)) (q (w 0xae002800b0056 0x1ef43dc82590f69 0xbe0a487b114e6 0xbc0158cb10019) (w 0x1ffa015c005003a 0x443f6881d04b2 0x1fe0058089007b 0x7341c480010e3d))))) (q (q (q (q (w 0xac03f83ff097e 0x1400e800d005e 0x9c413400d8016 0x104400288390b56) (w 0x1c7200ec00d0ffa 0xe6c00e40278712 0x3041c2401d801a 0x11fc41c87d30e3a)) (q (w 0x14006801d101a 0x343e988390a06 0x7c0568b66803b 0x29bc11581050242) (w 0x30444d88d710be 0x1fac12c880d0fa6 0x2c28584cf1036 0x133c024402b8e3a))) (q (q (w 0x2c01587d30a16 0x3400e80050ffa 0x148469287ea800b 0x9c40d87ad07fe) (w 0x7400288390fa6 0x336c0c94005801a 0x34002871d0016 0x2c0148000803b)) (q (w 0x1fac00e80271036 0x1442288390fa6 0x5c3874005801a 0x5c403400d8e2a) (w 0xfc4b2401d9056 0x241c00c803b1322 0x1a5a013c8d70142 0x9c00189eb0336)))) (q (q (q (w 0x28431a81c10d96 0x235c11f8703120e 0x74014c5b5010a 0x76002869d07fe) (w 0xae29c81690fed 0x1c0c34e84c50051 0x76002801d0056 0x1438483a10019)) (q (w 0x1400e8708801b 0x25940b6852a803b 0x1fbc00c833d01ba 0x1c24006802b0fea) (w 0x16d40f281c5010a 0x7406280c9000a 0x24f402882b6801b 0x24c006401d893a))) (q (q (w 0x1f7400887ec801b 0x114402380188053 0xbe1d081b48033 0x11e006800b000a) (w 0x3dc26887c702c9 0x7ec58f896b19ae 0x38406280b712ca 0x8fc60c8a7106aa)) (q (w 0x36002800d008e 0x162024c0010ffd 0x29c410482c3016e 0x303c586829f1832) (w 0x34098852d05c2 0xea006c005008e 0x13bc4f5802d00ca 0x8fc0ce869d0a5e)))))))) (q (q (q (q (q (q (w 0x6a023c00b03ca 0xaf4036806707da 0x1c4c2d5879d0dd2 0x47c09784c5008e) (w 0x226c2fe816b029a 0xe840e385f50c72 0x8fc0ce869d0a16 0x1c2438b81c503ca)) (q (w 0xd0c500401b8742 0x13c29784ef13d6 0x31e406c82330022 0x8fc46b81d5120e) (w 0x2c00d81cd0d3a 0x28fc22e8698808f 0xb40e3816517be 0x10fc27784650686))) (q (q (w 0x8cc00885ab009e 0x142c02380c5016e 0x6c0e6869d047e 0xea2016c3ff0016) (w 0xb400087ff019e 0x3400585bf0036 0x303c009401b800a 0x1400d801385c2)) (q (w 0x18540a1401b801a 0x13342da81a9093a 0x6fc1218398805b 0x1dfc42f40478a7e) (w 0x59424d84d108da 0xd54538804703ce 0x8fc07a84890786 0x3844b2817b02fa)))) (q (q (q (w 0x11b46974047805a 0x6c0238004809f 0x140068013001a 0x4e0428026801b) (w 0x3b200dc18b0b6a 0x12440080278276 0x3ba01ec029007a 0x7d4407404787c2)) (q (w 0xf41ff8001103a 0x1460c680290366 0x62c2da82090025 0x3402880050d3a) (w 0x40440240138016 0x2004113879e80db 0xedc1dc88b680ff 0xbd45be89470122))) (q (q (w 0x166c09a82230336 0x1b4c34d86230c82 0x704001801f004a 0x18fc31e86390bea) (w 0x226c042801b13d6 0x16d434e823f11ae 0x2c02889070316 0x34002801315a2)) (q (w 0x1f740d087da8007 0x6e692879c8027 0x204c40080170fe1 0x10c41de8046802f) (w 0x7e12c8b59067a 0x5a009c0130fbd 0x1fc0368013003e 0xc06480c1001a))))) (q (q (q (q (w 0x264402b84ba8007 0xaf440889eb0076 0x18e411f87a10602 0x4e44d814d120e) (w 0x1c2c00bc2590035 0x8fc0ce80128037 0x4e34e818b0036 0x1e6a012c2bd05f9)) (q (w 0xb0438880250a1a 0x11cc0b5868d023e 0x18e4146845908c2 0x8fc0ce885705ea) (w 0x2a7400989070316 0x1f6a009c07f0d3a 0x2072012c79b09d2 0x4401481b31a4a))) (q (q (w 0x4e005807f0026 0x71a01ec03d0365 0x2ac0ec8273033e 0x1fc00d87bd00f6) (w 0x4c06480c1007a 0x1400580030a16 0x3b43854003801a 0xfc07b811f0e22)) (q (w 0xb3c01b89650502 0xd5407081e5059a 0x304064800b0822 0x24409a40139832) (w 0x191c31280790446 0x11ec35286a90c12 0x171c0d7838f0756 0x106c1a080430032)))) (q (q (q (w 0x12c07b84470b22 0xfc02281651646 0x4c4b281fb163e 0x8fc538835501c2) (w 0x32406280c1016e 0xc00680051832 0xb3407a80948027 0x3841e18b7503ca)) (q (w 0x16d411f8a7106aa 0x62c02188d68033 0x11ec1af81ae8037 0x2f7c32d86a905a2) (w 0xf4400d80c9073e 0x25940be817b02ca 0x3841e18ad101ea 0x6411f8a7106aa))) (q (q (w 0x3400280030026 0x1f9469288068007 0x3b43fb40138f4e 0x205409d8013006a) (w 0x2c00187e50f4e 0xaf42c54003801a 0x1e940fa879e8033 0xf619e8c828037)) (q (w 0x2eec20a80df0669 0xfe1b484a107f2 0x1c52022cbcb0fad 0x1fb2028c71f1312) (w 0x1f1202bc7e31312 0x262c1c48215008a 0xb84607805700a2 0xb846078c7f00ee)))))) (q (q (q (q (q (w 0x116002800d0006 0x12f40078485151d 0xcbc2d5871f06f6 0x16fc05980c10e16) (w 0x3e00580350092 0x14638585d30e3d 0xc1c1b3852f0609 0x116402883890f92)) (q (w 0x3c14c84f90316 0xb8460780350092 0x11463f80770016 0xc170800d181e) (w 0x96468d400f800a 0x324060870d008b 0x1c44060870b001e 0x472006c00d0182))) (q (q (w 0x342aa400f890a 0x3a001c0050006 0x362d58a8f06f6 0xf6402a400f897a) (w 0x14621b82590016 0xc02880270f3d 0x102028c259000a 0xffc01240418fca)) (q (w 0xc02880410fba 0xa7c5614041800a 0x94c18e810e80a3 0x32427c84730316) (w 0x146028870d053e 0x1443ce8d250fdd 0xec0c7815280ab 0x21448780130077)))) (q (q (q (w 0x324539818b1852 0x10402885b500aa 0x243a009c0050006 0x62c6148c090076) (w 0x1ec43ed80518192 0xc02080130fca 0x2946594013800a 0x1c4c11f828b03fa)) (q (w 0x302456885b51566 0x343c29a88208083 0x10600585ab0082 0x16d4559803b1135) (w 0x8fc14581e51812 0x205402887f08077 0x345c01d4051958e 0x1440e2802b0c72))) (q (q (w 0x1045638c0903ca 0x4e00280130006 0x2c55085ab0f81 0x794166835a8057) (w 0xac1aa80811812 0x1f1c22c81808057 0x2a015c02b181e 0xae0158411078e)) (q (w 0x4c0158d090101 0x1fc2015c0050006 0x19dc01f403b834e 0x7430a8129061a) (w 0x2abc59f849d005a 0x1043f8401d8b6a 0x6a404080c9003a 0x14009802b1546))))) (q (q (q (w 0x2b5437540138006 0xfa412c8437101e 0x1bec19584f8803b 0x330c00e80010afe) (w 0x114024401d8016 0x2c00980290192 0x6cc69282328057 0xc002802b003a)) (q (w 0x7600580130052 0x740db802f0015 0x7600980050016 0x954015c2a90085) (w 0x55429a83d9028a 0x2c01a8049086e 0x1c4c1d286ee805b 0x16ac21b882907d6))) (q (w 0x2c01a8049005a 0x2e9c1c7808c805b 0x17c65b402f86ae 0xc002802d0fda) (w 0xb6009801d0822 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114497145),(1,434216),(2,1015861),(3,1148524020200898612),(4,1026874047126208553),(5,983093),(6,9408974508407926726857),(7,1148556458545815753),(8,17114521721),(9,1040437),(10,563003284164976669),(11,1013428127147917376),(12,130855843930152),(13,8301940162254361772096),(14,704565),(15,8523409190180960780372),(16,1416267481563032150041148046574120163411820576),(17,3390080791251400998552736499807782449195302917),(18,1013428127080808512),(19,123709353959617),(20,109959619485782),(21,38085775481308639943696437),(22,1843253),(23,2535558722513217219166904405893161),(24,138552827412532),(25,2040001),(26,123703179010133),(27,963886877013647444),(28,16980385985),(29,123159530176599),(30,4685801187111497316490384728727728),(35,68010268689595098570760390),(36,116556689252436),(38,468401852191678500),(39,123315045764145496264917058),(41,8523702337),(44,144294180267732053650733324581469654499332),(45,2535563673064448460008581535014953),(49,46731995881489),(51,110513871790215),(52,572013784035155990),(53,7416383846284553920552),(55,9371513501278127431746),(57,139101643472960),(58,563005484933161020),(62,2751725575),(65,9408695258289840373905),(67,139103322087612),(69,262472608100423056806730104849),(70,257522056758416179545309093929),(71,4686036000757518966806),(75,123708011642932),(76,139646299103328),(77,9335016339795132284992),(78,572023680042131497),(79,136347495620693),(81,66527433515093),(83,1270064574820999191),(84,139103322169557),(87,1148541614803321047),(88,4685950432364330491944),(92,1148557008301654231),(93,106115557081140),(94,8301998720050741059670),(102,68727664771117),(105,1139534415682789589),(106,38388006936220545789386818),(109,1012672734978306524923184807953),(113,544988887064944680),(114,1148554259925049464),(115,126458199507046),(118,123709353959584),(120,17114521772),(127,9408744807232529891380),(129,468429893160804397),(131,5132014198392018537763210515841225),(132,968384434159108228),(133,4686035960620042592264),(137,9150598488687085813824),(139,8322187316),(140,37782068079683264107937804),(147,562985690300915729),(149,170158797699029966205144363589583417737245),(158,138552692973661),(164,8322211907),(165,1026889992394014806),(167,9371954912317672185909),(168,463926289976598566),(171,3837377684775725506565),(173,3984965149814423920645),(175,8322375767),(179,4686036001306335232022),(187,1008875042450939989),(195,126455045472297),(196,126455515504774),(198,1035897191648772182),(201,1134976383652405334),(209,4381532826993512873827626817757222),(212,1008876143908839511),(218,69277353426972),(219,1008875593884500054),(225,2072628),(231,123153624596567),(239,572024229395554336),(241,2147647495),(247,2150173131189781296628164591108116),(250,127008694264009),(252,1035951617675673684),(258,4686035996358533046294),(265,900826040694636560),(268,14905446628854698606621),(277,57181517570055),(278,9372008965414309183681),(280,11879686184),(281,117656200593472),(282,32039855012066195602448405),(292,5839167517),(300,123709488275657),(301,68723839295520),(304,1008911875352051776),(307,106115287646248),(308,136902151184436),(309,14295760960),(311,3911007016940120309782),(317,262462633429285465652918976519),(319,572024229395554366),(336,572015433302417437),(341,563009333559205917),(345,307041168527758110209454997532),(350,12953460776),(363,1823994134512320516),(375,31435871794158843229233184),(380,7121298999746991915048),(390,33551455035463848864268334),(401,314474552304838721562902642716),(410,1468229558850871302),(424,477434892520013853),(432,170161290143531123540902929677075100090372),(439,15053020595190753755202),(440,262463237744553761984366157830),(442,563007134804648013),(443,1338799984181665028756208254763012),(444,32039928803547739469381652),(447,68725181521949),(456,127008023109777),(462,2150190459327278769558703166464021),(464,68725986730013),(467,4095636603756207259692),(494,138553498501205),(499,1876020),(501,1148541614534762641),(504,15032918049),(510,14351972260597132320786),(523,47834259382294),(548,563003285440004116),(550,14757823148216879308818),(557,1035953272043544681),(561,172884213733463819398723349341585698930732),(570,9150157086440144150593),(579,1139534415615680718),(595,139103522553943),(607,8322211925),(618,4095636594410358423596),(624,69823015378970),(627,68725986951197),(635,13960085613),(640,722988418740655753939327975428),(660,2039860),(693,1648378493358686254),(696,1117016417009041436),(697,563003286044024861),(708,1013427578130604060),(721,1744948),(759,1769950938648330244),(760,1787965337157812228),(761,53332152754193),(762,1751958533056086060),(763,1823994134176776196),(764,1842008532686258180),(767,3252489),(768,3350793),(769,1842018981268160520),(774,140203236507838),(776,3350799),(779,2751627271),(780,954832948380205121),(781,69827377741889),(784,3350811),(788,3252517),(796,1783483730447679532),(798,1819512527466643500),(805,17114579119),(817,136347495604245),(821,122408425186410819356295234),(822,119688342092277903713206338),(827,3252551),(831,14794766178158820032578),(833,14610298737421724516418),(838,2576175536713659888931101622157374),(844,15052948535398095282194),(846,67),(853,563003284902903825),(858,68723839180817),(866,21104029996760417651668833476658315293),(894,139103322087600),(908,4685941425714160476201),(917,140200686092433),(918,563007134804615245),(922,116556621946973),(928,68726255427661),(934,562985691710226461),(940,123314344747336099095494722),(958,139103523487844),(962,138555176222816),(972,563017030879059997),(993,963875881762865213),(1002,1008875042450710589),(1061,69827377741886),(1071,5838733332),(1073,51682885484566),(1079,69827377504285),(1081,68916741666351189388239046),(1104,139104865665144),(1108,262470492037476332793191841836),(1117,69825498669118),(1132,69827377725500),(1133,69823350833184),(1134,69823350849574),(1140,314474552821518694062750154812),(1144,53330676531248),(1156,54431530385428),(1160,8523227183),(1171,69827377856604),(1174,563009333223923732),(1176,68725181661213),(1185,12885696545),(1190,5839142982),(1199,3837386693622905561120),(1205,5838544903),(1208,6912925703),(1215,563017030140862524),(1220,17114652897),(1221,68723839205405),(1224,218257487486980),(1225,68725315903517),(1230,2150175607069896720337864199553028),(1236,3837386691975785865248),(1243,139101106503744),(1244,1013428677844271264),(1246,1013431976379195542),(1260,69827377872958),(1263,138551887405117),(1272,68916926151808524284928198),(1276,563003285440167968),(1282,507923),(1283,1013428127551528980),(1284,572010485097168925),(1285,572010485097603104),(1287,47833453936662),(1288,207993875794555023565875363844),(1290,130857387614409),(1300,5839044627),(1301,16912310332),(1303,46731995906053),(1305,55531511914501),(1311,68726054076475),(1313,68725651234845),(1321,8707800048278948495422),(1327,129757473218736),(1328,563003285842878496),(1329,563000535318634528),(1333,32039854998555396720312336),(1335,5838635016),(1339,35738289143837),(1347,35737282281494),(1348,53330676203540),(1355,68723839320093),(1356,1013431976714756297),(1357,1013431976714305681),(1365,468429892825489444),(1366,53881573187643),(1392,563017027993190445),(1405,69823350849558),(1415,71637267500358471861739718),(1419,314468809833471633322033012780),(1423,252559716987521837668862312452),(1429,35736074240020),(1442,5838782483),(1443,563017029335531597),(1450,122060287959187),(1452,1040455223679312073),(1454,69826370846742),(1455,91880170278820815613009925),(1456,69827176546369),(1459,19948751844240868136501252),(1461,14610384306913283522592),(1472,4686036001857030864941),(1480,5839044670),(1491,4612140932571314167849),(1494,69823350775825),(1495,752682354924100121503320932357),(1498,9298194966416557285481),(1501,69825095983126),(1502,1787965338097451012),(1511,68725987065885),(1516,127002116546625),(1518,17614238573116594006839822205619388460),(1530,68725584339004),(1544,499956188252192790),(1549,106113677393948),(1550,7181320242),(1551,138546988802140),(1563,12027628455864977121286),(1566,123151745458197),(1572,139646433140757),(1575,563005484933021741),(1580,136347495440417),(1582,463922444504784918),(1584,38387305766268417840873500),(1590,127001042673703),(1629,17114652759),(1636,105559626006548),(1642,1783483729977917484),(1659,8486529200182671515712),(1662,262463238002875734110222065670),(1665,97315302416444),(1669,8523595835),(1682,123709488177345),(1684,2147663877),(1689,32038969482773466383122454),(1701,69826370871318),(1705,50583239294995),(1715,1824004582758588422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754804 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xa7c0058535005d 0x20443e0805a805f 0x1401785ab053e 0xffc016801d0006) (w 0x2e9c555808c805f 0xac005853502aa 0x740098003000a 0x1c4a001c02f07fe)) (q (w 0x16ac00188110742 0x1c5a001c02d000a 0xc29c88150556 0x53a001c02d000a) (w 0xb4001800b0002 0x11a001c013003a 0x340a002cb59067a 0x2e04386fd051a))) (q (q (w 0x4e16481750345 0x1c7200ec00307cd 0xc0e1402b8542 0xbe0018096805b) (w 0x2b8413f802111e1 0x16d434e82c90262 0xfe00a81b48043 0x38434e806901a9)) (q (w 0x1c2c4ef8a768083 0x18f435a8b668087 0x2a1c05a896b0bee 0x2cac07b8d2904b6) (w 0x105c61b40458246 0x17c41fd8b451452 0x11e070869d0cee 0x146070810b14dd)))) (q (q (q (w 0x10626681a90081 0x6d202ac479124d 0x2d7c301405786a2 0x19ac3ac85f10c92) (w 0x9f468581df0cda 0x74c23484670566 0x1924112405b8006 0x127c1bc808b1ace)) (q (w 0x37402d84d909ba 0x28141a8891103a6 0x236c505826f05da 0x16e09882c900a6) (w 0x9a202fc83d00dd 0xc29440698006 0x1be00185a280db 0x45a03bc0030175))) (q (q (w 0xc15940798006 0x1fe0018a1080f7 0x84a004c0030011 0xc00340818006) (w 0x2160018c60800f 0xc8a043c0030a01 0xc01840898006 0x22e001827a8063)) (q (w 0xbe2046c00304cd 0xc07f40918006 0x1a6034802e8007 0x276414982a3074d) (w 0x176a049c8e91096 0x210204ac5bb088a 0xb40c94097805a 0x29623a87fa8143))))) (q (q (q (q (w 0x7ba055c37f0369 0x9942cc80eb168e 0x9242b840ad91ba 0xbe046802e8167) (w 0x2de4ec853b0d19 0x2ee692802d0f59 0x116423b8c1b09d9 0x1514503822c817f)) (q (w 0x2fc04489270186 0x1faa044c43107d2 0x15c201cc79b0072 0x29c57d40c19326) (w 0x91414984e10c42 0x2102053c8a906de 0x1cc3f540c58f0a 0x12602487fa80e7))) (q (q (w 0x203a064c1b71031 0x2072065c80b0002 0x5da067c001006a 0x3462da88d912fe) (w 0x2402980210055 0x2eba010c5a7003a 0x3744c8864119fa 0xa4469986390bea)) (q (w 0xbb4488805303a6 0x19fa015c2c911b6 0x190430885f90046 0x241fe8699089a) (w 0x2c2011c01d0262 0x77c0118aad09de 0x74c03d85bd1a16 0x281448888bb01ba)))) (q (q (q (w 0x23c4015826f05da 0x1fcc3fb82c90c32 0x4c4004869d0042 0x15842c14021803a) (w 0x15142a38b1713b2 0x139c06689270796 0x77c38284711412 0x1e9c4db87ad0b6a)) (q (w 0x844a1801d0f46 0x169c40d40218d3a 0xb2417687d50fe2 0x8601087a107e2) (w 0x7434e800900b5 0xfc401587108047 0x16e01080230d3a 0x1f42fb82190e21))) (q (q (w 0x1a7402d83f1145e 0x14c01182c9140a 0x22c2f840238042 0x1d0406680850cda) (w 0x28cc1a885b511b2 0x14c0428a0480a7 0xd442da88d9019a 0x1a74011826080a7)) (q (w 0x2c5c52940218042 0x28241e583870a8a 0x139c49380cd03be 0xaf43868735024a) (w 0x16d403787f70f6a 0x1fc2011c02100f2 0x24011805b80de 0x462011c05b003a)))))) (q (q (q (q (q (w 0x212a02dc2ad00e2 0x25fc02980cd010a 0x1c4c34e85b508d2 0x4f41ee8c1f06a2) (w 0x741ff869d05c2 0x14e0108023005a 0xbdc31c811f1779 0xaf405b82c1059e)) (q (w 0xa341568a3307ea 0x34423b89311486 0x206c3a08711187a 0x14c40a87bd1022) (w 0x740108023011a 0x740044021805a 0x13fc026863c80a7 0x1714026c5990bee))) (q (q (w 0x354c20582ad1466 0x11dc4988a430c2e 0x16d43888c3d01a2 0x14d440a87bd1036) (w 0x14e00e80531022 0x1c618a890902ad 0x8c010802d00a5 0x8e2a387988043)) (q (w 0x15942b08a15105d 0x1f3c58b88a913b2 0x29ac02d8a43106a 0x16d441a87cf0046) (w 0x12642388125104a 0x1fec3318bcf093e 0x4944fc801d0e36 0x1bc3f4871b0ff6)))) (q (q (q (w 0x8440588191082 0x1eb2010c06d005a 0xb401840238b4e 0x82029c0210822) (w 0x209a020c0530082 0x23a029c01d0efa 0xb246a58a0f1822 0x1bc01d405b81c2)) (q (w 0x2a62010c0410042 0x34c21883e9020e 0xb4413403b803a 0x48c0154041803a) (w 0x1e669287a28057 0x24440ff80ad05e1 0xed41648021099a 0x1ee2da8b610c36))) (q (q (w 0x1041648a970e25 0x8403c8041803a 0x743f0801d1006 0x1f6299871880f3) (w 0x1fcc09d80ed0fc1 0x1043d18079006a 0x1e8a03cc01d0042 0x2094010804100d2)) (q (w 0x2a6a020c01d00f2 0x1e609c8391090e 0x1c7200cc3e90031 0x1a7401584b70076) (w 0xac385403b8042 0x7e201dc69d0076 0x12dc002401f803e 0x21ca002c4311062))))) (q (q (q (q (w 0x10c412c833d0016 0x2e00e802107d2 0x26e403181390de1 0x7c002800b0e2a) (w 0xec21883e90026 0x2a43f540058042 0x264466a400b8042 0x55c46e826502a2)) (q (w 0xb242778175013a 0x1e2009c5350d3a 0x2eb43f586e7096e 0x2c3ed80130fc6) (w 0x174401d8099000a 0x160208021099a 0x31c51f839d06c1 0x7bc1fa809509de))) (q (q (w 0x1ec3a080a70126 0xed401084cd152e 0x1a744ec853b1096 0x10450285b515c2) (w 0x1b14385400b8592 0x1a744ec853b099a 0x2c30c82590592 0x35c4de40138042)) (q (w 0x2c30c8013011e 0x104010884b092a 0xa4c26a400b8592 0x2b8405b836917ea) (w 0x276429d874100f6 0xb240208021099a 0x10a009c5b50d3a 0x14bc009861904b2)))) (q (q (q (w 0xb2400285bf0016 0x2ec002c0410042 0x5c010400b8042 0xaf427b89268027) (w 0x5e01084cd017e 0x290c1fa87a708c5 0x1c145c084771262 0x10c400b801b09de)) (q (w 0x5e1ba802107d2 0x7e0108d250e09 0x354c20580cd0099 0x290c30b8071125a) (w 0xee06184771262 0x4c00b85b5003e 0x34943d340138d3a 0x14010800b0026))) (q (q (w 0xe4010400b8082 0x1e72009c00b000a 0x2c012401784d6 0x1e6a00fc0050042) (w 0xe60108025805e 0xe401d800b0e15 0x4c2da801f0fca 0x1a7400280410016)) (q (w 0x4e01780168017 0xaf401e40178042 0xfa4016801b176a 0x7426680730862) (w 0xb3c19e8088803f 0x158452f89d9161e 0xfa400d8019057a 0x8426685d10862))))))) (q (q (q (q (q (q (w 0x7c012801d07fe 0x14bc29a801707fe 0x1402080210016 0x1ee40158588800b) (w 0x1440680210b4e 0x28bc0f185f68017 0x15c409180c30432 0x169c3f78a050016)) (q (w 0x1ee42d88021101a 0x2e1648005100e 0xb2438787c314ed 0x143cf800b0f3e) (w 0x2c01380bc8017 0x143ee80050042 0x133401680c4800b 0x292005c021000a))) (q (q (w 0x84089802104b2 0x1b400580050fd2 0x21bc034879e802f 0x14405800b0e1e) (w 0x39a002c0170042 0x9945c8851717b2 0x104407082c916ba 0x10402d80048017)) (q (w 0x2e002800b002f 0x1044266809b0061 0x6e2a380548033 0x8401a800b0025) (w 0x31b44ec400b800a 0x4e4178a0f04ca 0x1416480e102cd 0x210416480e10026)))) (q (q (q (w 0x14009c4111142 0xbc3d5401f8016 0x2e010800b003e 0x1b2c2a5815b0bdd) (w 0x914186856b09aa 0xebc02581ff0b2e 0x218c57d8bbb04ca 0xb245028b911a96)) (q (w 0x14d40a480e100fa 0x2c00b80050082 0x1400c8020802f 0x9c3854019802e) (w 0x1f9200fc0210e0a 0x812013c7a7004e 0x11c01386830946 0x14400d805d00c2))) (q (q (w 0x840708bbb003e 0xdc34e80050082 0x8401a80170032 0x2e00580050822) (w 0x1fa2009c0050026 0x4c3d5813b01da 0x1fea009c0210016 0x2c0028013013e)) (q (w 0x54389400580da 0x343f0400b803a 0x40058811097a 0x740a584a71052) (w 0x20a40088053000a 0x1400e869d104a 0x3600280a08017 0x2d467e837700b1))))) (q (q (q (q (w 0x4c46948a890e3a 0x9bc07b82c301c2 0x57c2d3813112be 0x4e070852f12e2) (w 0x2114009800f039d 0x169c3f580050b4e 0x36005869d001a 0x34000802d1089)) (q (w 0xfa006c097000a 0x4e002800d0d3a 0x16fc12c800f101d 0x2ac0244017800a) (w 0x4c0db800d002e 0x4e0028029000a 0x1c6c15286630891 0x1aa00bc0050092))) (q (q (w 0x192c08482310312 0x27c419f8b5501e2 0x10c425a83e9015e 0x1bc00b80c9003a) (w 0x202c421800d0a16 0x4c3f480050026 0x13c06d88a88027 0x298c5ee401988ba)) (q (w 0x26a4355801909b2 0x14bc277825b12be 0x13c5b540198266 0x6403286010bfe) (w 0x1fc12383fb183a 0x2a244af80f71a52 0x28c27781311352 0x54297897101c2)))) (q (q (q (w 0x14007871e8033 0x96c08183708037 0x262c5958a2b05de 0x16fc27782a50246) (w 0x6c385401f8a5e 0x25c400c801f0e22 0x1242df869d01c2 0x2c006852f0146)) (q (w 0x15ca00cc0050026 0x126c62e401b8936 0xa94627812a803f 0x11c4152807508e2) (w 0x6c530874d058e 0x6c00788188037 0x2c34e871b18b2 0x210c41a800d0b7e))) (q (q (w 0x2e00280130032 0x64005809f0091 0x643f480050026 0x7d402b80c88017) (w 0xa4002880f107a 0x1bc024800b1066 0x33a006c69d000a 0x4e00283ff01c6)) (q (w 0x20f402280050e3d 0x142d3884501c2 0x1a7400680130092 0x140da400d800a) (w 0x4c00a80a08027 0x26240db4013800a 0x634006869d0026 0x1c52009c0050016)))))) (q (q (q (q (q (w 0x4c006800b1976 0x253420b8334801b 0x2c7c33a82630b32 0x34a405a896b0bde) (w 0x48c59580f7150e 0x1a7400580e1001a 0x1254306400d8026 0x11c43a684d90582)) (q (w 0xb442081310e36 0x34421800b105e 0x26244174013800a 0x4c40c88430016) (w 0x2e0368005001a 0x36002806f0091 0x3400287d700bd 0x2c01787ae801b))) (q (q (w 0x14006881d000a 0x8d43148086801b 0x7c42f8d290d06 0x13bc070812f0d56) (w 0x2d4396899c8027 0x33242738bcf1a52 0x33dc11587051286 0x1e8c0708cbb0f4a)) (q (w 0x8c00e800b0f4e 0x124006869d0016 0xb6c0484015800a 0x1f8a001c2bd0006) (w 0x32ec040845b0026 0xc3f087e514c2 0x2340038031023e 0x4411985a7002a)))) (q (q (q (w 0x2c34e8049001a 0x1fa2003c005003a 0x2c00387ab0006 0x3c3cd4007801a) (w 0x1f7a007c00b0f42 0x1c0078003004a 0x124005800d0b4e 0xc3d54007800a)) (q (w 0x2c00383ff0002 0xffc00087e9001a 0xe0368007001a 0x14037806d0091) (w 0x1400480c8800f 0x862004c003003a 0x2cac30b812305ae 0x20f462481b500e2))) (q (q (w 0x20a429a80a30fae 0x7400280070006 0x2e00288430f5e 0x2425f80171031) (w 0x1c00580010f56 0x49c37b400d80de 0x2e438d80c507d6 0xc21884cd0002)) (q (w 0x1fa400687ab00de 0x2e037800b0002 0x1c03780b30195 0x1b4006800b000a) (w 0x362f980028017 0x1bc41480011049 0x22007c005003a 0x28c06580099a4a))))) (q (q (q (w 0xcc00785310023 0x1bc0058005000e 0x2440540138006 0x2600580330026) (w 0x8f40c3808300ed 0x1bdc03382db0e56 0x4c421850b001a 0xc00580330012)) (q (w 0x30440c400d800a 0x2420884bf001a 0x1bc00580330026 0x14d40084009800e) (w 0x14019800f1086 0xc003806f0016 0x4072882e8007 0x1bc01980090006))) (q (w 0x143f680038016 0x400187e8800b 0x2c019806f000a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h116 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2754804 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4124,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1143 21),Z2124,Z3359⟩,⟨(R u79 Z331 79),(R u21 Z1461 21),Z2354,Z3663⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1658 u128 128),(R (R Z2562 u58 58) u178 178),(R Z3943 u78 78)⟩,⟨Z969,Z1905,(R u120 Z2901 120),(R Z4038 u36 36)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4142,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1199,(R Z2218 u105 105),Z3449⟩,⟨(R u1 Z411 1),Z1514,Z2394,Z3742⟩,⟨(R u12 Z788 12),Z1752,(R (R Z2619 u59 59) u179 179),Z3982⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1939 101),(R u122 (R u121 Z2975 121) 122),Z4070⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4165,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1242 57),(R Z2273 u76 76),Z3545⟩,⟨(R u12 Z471 12),Z1553,(R u79 Z2421 79),Z3810⟩,⟨(R u21 (R u1 Z836 1) 21),Z1801,(R u101 (R u85 Z2736 85) 101),Z4001⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),Z3166,Z4087⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2335,Z3611⟩,⟨(R u27 (R u12 Z522 12) 27),Z1606,Z2470,Z3901⟩,⟨Z906,(R u37 Z1874 37),Z2806,Z4020⟩,⟨(R u85 Z1104 85),Z2048,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4106 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4128,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1157 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3376⟩,⟨Z353,(R u85 Z1487 85),Z2361,Z3670⟩,⟨Z683,(R u37 (R u1 Z1677 1) 37),(R (R Z2590 u113 113) u116 116),(R Z3948 u78 78)⟩,⟨(R Z988 u91 91),(R u37 Z1910 37),(R (R u120 Z2909 120) u128 128),Z4042⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4147,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u120 Z1215 120),(R (R Z2222 u105 105) u123 123),Z3491⟩,⟨(R u1 Z420 1),Z1518,(R Z2407 u15 15),Z3749⟩,⟨Z792,Z1761,(R (R Z2643 u113 113) u116 116),Z3988⟩,⟨Z1032,(R u37 Z1959 37),(R u122 (R u121 Z2979 121) 122),Z4074⟩⟩,⟨⟨(R u1 Z103 1),Z1288,(R u37 Z2284 37),Z3550⟩,⟨(R u12 Z475 12),(R u27 Z1560 27),(R u79 Z2427 79),Z3818⟩,⟨(R u85 (R u65 Z862 65) 85),Z1817,Z2771,Z4005⟩,⟨(R u85 Z1065 85),Z2009,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4091⟩⟩,⟨⟨Z177,Z1433,Z2341,Z3633⟩,⟨(R u79 Z556 79),Z1620,(R Z2485 u128 128),Z3907⟩,⟨Z924,(R u37 Z1879 37),(R Z2828 u56 56),Z4024⟩,⟨(R u85 Z1109 85),(R u120 Z2054 120),(R (R Z3263 u123 123) u125 125),(R Z4111 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4133,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1170 85),Z2170,Z3390⟩,⟨(R Z376 u136 136),Z1503,Z2372,Z3692⟩,⟨Z689,Z1712,Z2606,(R Z3952 u78 78)⟩,⟨Z993,(R u37 Z1914 37),(R u57 Z2924 57),Z4047⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4152,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u120 Z1221 120),Z2254,Z3505⟩,⟨(R u65 Z443 65),Z1524,(R u79 Z2412 79),Z3755⟩,⟨(R u12 Z796 12),Z1785,Z2651,(R Z3993 u36 36)⟩,⟨(R Z1040 u116 116),(R u37 Z1970 37),Z3052,(R Z4079 u36 36)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3601⟩,⟨Z479,(R Z1577 u15 15),Z2439,Z3824⟩,⟨Z896,Z1862,(R Z2777 u56 56),Z4011⟩,⟨(R u21 Z1077 21),(R (R Z2034 u36 36) u56 56),Z3211,Z4098⟩⟩,⟨⟨Z261,(R (R Z1443 u76 76) u91 91),Z2345,Z3641⟩,⟨(R u12 Z576 12),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2511,Z3911⟩,⟨Z943,(R u101 Z1889 101),(R u120 Z2838 120),Z4028⟩,⟨Z1129,Z2059,Z3321,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4138,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1188,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3417⟩,⟨Z403,Z1510,Z2385,Z3701⟩,⟨(R Z697 u142 142),(R Z1735 u36 36),(R (R Z2615 u59 59) u179 179),(R Z3956 u78 78)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1934 101),(R u57 Z2928 57),Z4066⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4158,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u120 Z1226 120),Z2261,Z3521⟩,⟨(R u12 Z463 12),Z1537,Z2416,Z3769⟩,⟨(R u79 Z812 79),Z1796,(R u37 (R u21 Z2710 21) 37),Z3997⟩,⟨(R u21 Z1049 21),(R u37 Z1974 37),(R u57 Z3112 57),Z4083⟩⟩,⟨⟨(R u12 Z146 12),(R u27 Z1353 27),Z2329,Z3606⟩,⟨(R u27 (R u12 Z515 12) 27),Z1588,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3868⟩,⟨Z901,(R Z1868 u116 116),(R u120 Z2793 120),Z4015⟩,⟨(R u21 Z1081 21),Z2044,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4102⟩⟩,⟨⟨(R Z272 u5 5),(R u21 Z1449 21),Z2349,Z3647⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1654 u128 128),Z2551,Z3916⟩,⟨(R u27 Z953 27),(R u101 Z1895 101),Z2849,Z4033⟩,⟨(R u21 Z1133 21),(R u57 Z2076 57),Z3327,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4125,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1144 21),Z2135,Z3372⟩,⟨(R u79 Z334 79),(R u21 Z1462 21),Z2355,Z3665⟩,⟨(R u79 Z660 79),Z1659,(R (R Z2563 u58 58) u178 178),(R Z3944 u78 78)⟩,⟨Z972,(R u37 Z1906 37),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4039⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4143,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1204 u56 56),(R (R Z2219 u105 105) u123 123),Z3473⟩,⟨(R u1 Z414 1),Z1515,Z2399,Z3745⟩,⟨(R u12 Z789 12),Z1753,Z2639,Z3983⟩,⟨Z1020,(R u101 Z1940 101),(R u122 (R u121 Z2976 121) 122),Z4071⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4166,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u57 Z1245 57),Z2276,Z3546⟩,⟨(R u12 Z472 12),(R u27 Z1554 27),(R u79 Z2424 79),Z3811⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,(R u101 (R u85 Z2742 85) 101),Z4002⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),Z3178,Z4088⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2336,Z3612⟩,⟨(R u27 Z528 27),Z1608,(R Z2482 u128 128),Z3904⟩,⟨Z908,(R u37 Z1875 37),Z2823,Z4021⟩,⟨(R u85 Z1105 85),(R u120 Z2049 120),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4107 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3382⟩,⟨Z372,(R (R Z1496 u89 89) u125 125),Z2366,Z3689⟩,⟨Z684,(R u37 (R u1 Z1678 1) 37),Z2594,(R (R Z3949 u36 36) u78 78)⟩,⟨Z989,(R u37 Z1911 37),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4043⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4148,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1216,Z2250,Z3495⟩,⟨(R u1 Z421 1),Z1519,(R Z2408 u15 15),Z3750⟩,⟨Z793,Z1763,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3989⟩,⟨(R Z1037 u116 116),(R u37 Z1960 37),(R u122 (R u121 Z2980 121) 122),Z4076⟩⟩,⟨⟨(R u1 Z104 1),Z1305,(R u37 Z2285 37),Z3551⟩,⟨Z476,Z1562,(R u79 Z2428 79),Z3820⟩,⟨(R u85 (R u65 Z868 65) 85),Z1845,Z2772,Z4006⟩,⟨(R u85 Z1068 85),Z2011,(R (R Z3183 u58 58) u190 190),Z4092⟩⟩,⟨⟨Z183,Z1435,Z2342,Z3635⟩,⟨(R u12 Z566 12),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2486 u128 128),Z3908⟩,⟨Z934,(R u37 Z1880 37),(R Z2829 u56 56),Z4025⟩,⟨(R u85 Z1111 85),Z2055,Z3317,(R Z4112 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1180,Z2188,Z3412⟩,⟨(R Z378 u136 136),Z1504,(R Z2380 u78 78),Z3694⟩,⟨(R Z692 u142 142),Z1729,Z2607,(R Z3953 u78 78)⟩,⟨Z995,(R Z1931 u166 166),(R u57 Z2925 57),Z4048⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4153,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1222,Z2255,Z3506⟩,⟨Z459,Z1525,Z2413,Z3756⟩,⟨Z797,(R Z1787 u36 36),Z2656,(R Z3994 u36 36)⟩,⟨(R Z1041 u116 116),(R u37 Z1971 37),(R (R (R Z3103 u116 116) u123 123) u128 128),(R Z4080 u36 36)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3602⟩,⟨Z484,(R u79 Z1582 79),Z2444,Z3825⟩,⟨Z897,(R Z1865 u116 116),(R u120 Z2790 120),Z4012⟩,⟨(R u21 Z1078 21),(R (R Z2036 u36 36) u56 56),Z3227,Z4099⟩⟩,⟨⟨Z262,(R (R Z1444 u76 76) u91 91),Z2346,Z3642⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2541,Z3912⟩,⟨(R u27 Z944 27),(R u101 Z1890 101),(R u120 Z2839 120),Z4029⟩,⟨(R u21 Z1130 21),(R u57 Z2067 57),Z3322,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4139,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1190,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3443⟩,⟨Z404,Z1511,Z2387,Z3703⟩,⟨(R u79 Z751 79),Z1749,(R (R Z2616 u59 59) u179 179),(R Z3958 u78 78)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1936 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4067 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4159,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1227 120),Z2263,Z3522⟩,⟨Z466,Z1539,(R u79 Z2417 79),Z3774⟩,⟨(R u79 Z813 79),Z1797,(R u37 (R u21 Z2716 21) 37),Z3998⟩,⟨(R u21 Z1050 21),(R Z1983 u167 167),(R u57 Z3117 57),Z4084⟩⟩,⟨⟨Z147,(R u27 Z1355 27),Z2330,Z3608⟩,⟨(R u12 Z516 12),(R u79 Z1589 79),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3896 u78 78)⟩,⟨Z902,(R Z1869 u116 116),(R u120 Z2794 120),Z4016⟩,⟨(R u21 Z1083 21),(R u120 Z2045 120),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4103 u36 36)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u21 Z1452 21),Z2351,Z3649⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1655 u128 128),Z2553,Z3917⟩,⟨(R u27 Z954 27),(R u101 Z1896 101),Z2850,Z4035⟩,⟨(R u21 Z1140 21),(R u57 Z2080 57),Z3328,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4126,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1154 u151 151),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3373⟩,⟨(R u79 Z335 79),(R Z1470 u157 157),Z2356,Z3666⟩,⟨Z674,(R u37 (R u1 Z1666 1) 37),(R (R Z2565 u58 58) u178 178),(R Z3946 u78 78)⟩,⟨(R Z983 u91 91),(R u37 Z1907 37),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4040⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4145,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1205 u56 56),(R (R Z2220 u105 105) u123 123),Z3475⟩,⟨(R u1 Z415 1),Z1516,(R Z2404 u15 15),Z3746⟩,⟨(R u12 Z790 12),Z1756,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3984⟩,⟨Z1023,(R u101 Z1941 101),(R u122 (R u121 Z2977 121) 122),Z4072⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4167,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2278 37),Z3547⟩,⟨(R u12 Z473 12),Z1557,Z2425,Z3816⟩,⟨(R u21 (R u1 Z847 1) 21),Z1813,Z2753,Z4003⟩,⟨(R u85 Z1061 85),(R u101 Z1996 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4089⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2339,Z3613⟩,⟨(R u27 Z532 27),Z1609,Z2483,Z3905⟩,⟨Z921,(R u37 Z1876 37),Z2824,(R Z4022 u36 36)⟩,⟨(R u85 Z1106 85),(R u120 Z2051 120),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4108 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4131,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1166 85),(R u122 Z2160 122),Z3384⟩,⟨(R Z374 u136 136),Z1500,Z2367,Z3690⟩,⟨Z687,(R u101 (R u65 Z1692 65) 101),Z2600,(R Z3950 u78 78)⟩,⟨Z990,(R u37 Z1912 37),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4044⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4149,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u120 Z1217 120),Z2251,Z3496⟩,⟨(R Z429 u137 137),Z1520,Z2409,Z3752⟩,⟨(R u12 Z794 12),Z1765,(R (R Z2645 u116 116) u123 123),Z3991⟩,⟨(R Z1038 u116 116),(R u37 Z1961 37),(R u122 (R u121 Z2981 121) 122),Z4077⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3598⟩,⟨Z477,(R u27 Z1566 27),Z2435,Z3821⟩,⟨Z883,Z1849,(R Z2775 u56 56),Z4007⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2020,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4093⟩⟩,⟨⟨Z186,Z1438,Z2343,Z3637⟩,⟨(R u12 Z567 12),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2487 u128 128),Z3909⟩,⟨Z936,(R u37 Z1882 37),(R Z2830 u56 56),Z4026⟩,⟨(R u85 Z1112 85),(R u120 Z2056 120),Z3318,(R Z4113 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4135,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3413⟩,⟨Z397,Z1506,Z2382,Z3696⟩,⟨(R Z693 u142 142),Z1732,Z2610,(R Z3954 u78 78)⟩,⟨Z1001,(R u101 Z1932 101),(R u57 Z2926 57),Z4049⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4156,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1223 120),Z2257,Z3517⟩,⟨(R u12 Z460 12),Z1527,Z2414,Z3757⟩,⟨(R Z801 u15 15),(R Z1788 u36 36),Z2662,Z3995⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),(R u57 Z3106 57),Z4081⟩⟩,⟨⟨(R u65 Z130 65),(R Z1335 u89 89),(R u101 Z2304 101),Z3603⟩,⟨(R (R Z506 u76 76) u78 78),Z1583,Z2450,Z3854⟩,⟨Z898,Z1866,(R u120 Z2791 120),Z4013⟩,⟨(R u21 Z1079 21),Z2042,Z3231,Z4100⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1445 u76 76) u91 91),Z2347,Z3644⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1638,Z2547,Z3913⟩,⟨(R u27 Z945 27),(R u101 Z1892 101),(R u120 Z2840 120),Z4031⟩,⟨(R u21 Z1131 21),(R u57 Z2070 57),Z3323,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4140,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1193,Z2201,Z3445⟩,⟨Z406,Z1512,Z2388,Z3704⟩,⟨(R u79 Z756 79),Z1750,(R Z2617 u179 179),(R Z3959 u78 78)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1937 101),(R u122 (R u121 Z2973 121) 122),Z4068⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4160,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u120 Z1228 120),Z2266,Z3524⟩,⟨Z469,Z1541,(R u79 Z2418 79),Z3794⟩,⟨Z823,Z1799,(R u37 (R u21 Z2719 21) 37),Z3999⟩,⟨(R u21 Z1052 21),(R u101 Z1985 101),(R u57 Z3118 57),Z4085⟩⟩,⟨⟨(R u12 Z149 12),(R u27 Z1358 27),Z2332,Z3609⟩,⟨(R u27 (R u12 Z520 12) 27),(R u79 Z1595 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3899⟩,⟨Z903,(R Z1870 u116 116),(R u120 Z2795 120),Z4017⟩,⟨(R u21 Z1085 21),Z2046,(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4104 u36 36)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R u21 Z1456 21),Z2352,Z3651⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1656 u128 128),Z2557,(R Z3941 u78 78)⟩,⟨(R u27 Z956 27),(R u101 Z1898 101),Z2858,Z4036⟩,⟨(R u21 Z1141 21),Z2086,Z3351,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4127,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1156 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3375⟩,⟨(R u79 Z344 79),(R u85 Z1475 85),Z2358,Z3668⟩,⟨Z681,(R u37 (R u1 Z1672 1) 37),(R (R Z2567 u58 58) u178 178),(R Z3947 u78 78)⟩,⟨(R Z986 u91 91),(R u37 Z1908 37),(R u120 (R Z2908 u116 116) 120),Z4041⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4146,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1206 u56 56),(R Z2221 u123 123),Z3488⟩,⟨(R u1 Z417 1),Z1517,(R Z2406 u15 15),Z3747⟩,⟨Z791,Z1760,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3987⟩,⟨Z1029,Z1958,(R u122 (R u121 Z2978 121) 122),Z4073⟩⟩,⟨⟨(R u1 Z102 1),(R u57 (R u27 Z1251 27) 57),(R u37 Z2281 37),Z3548⟩,⟨(R u12 Z474 12),(R u27 Z1558 27),(R u79 Z2426 79),Z3817⟩,⟨(R u21 (R u1 Z849 1) 21),Z1814,Z2770,Z4004⟩,⟨(R u85 Z1064 85),(R u101 Z1998 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4090⟩⟩,⟨⟨Z174,Z1431,Z2340,Z3632⟩,⟨(R u79 Z551 79),Z1614,(R Z2484 u128 128),(R Z3906 u36 36)⟩,⟨Z922,(R u37 Z1878 37),Z2826,Z4023⟩,⟨(R u85 Z1107 85),Z2052,(R (R Z3261 u125 125) u128 128),(R Z4109 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4132,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1168 85),(R Z2165 u105 105),Z3385⟩,⟨(R Z375 u136 136),Z1501,Z2369,Z3691⟩,⟨Z688,(R u101 (R u65 Z1698 65) 101),Z2604,(R Z3951 u78 78)⟩,⟨Z992,(R u37 Z1913 37),(R u57 Z2923 57),Z4045⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4151,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u120 Z1218 120),Z2252,Z3500⟩,⟨(R u65 Z434 65),Z1521,Z2411,Z3753⟩,⟨(R u12 Z795 12),Z1782,Z2649,Z3992⟩,⟨(R Z1039 u116 116),(R u37 Z1969 37),(R u122 (R u121 Z2982 121) 122),Z4078⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3599⟩,⟨Z478,(R u27 Z1571 27),Z2437,Z3823⟩,⟨Z894,Z1857,(R Z2776 u56 56),Z4008⟩,⟨Z1076,Z2026,(R (R Z3208 u125 125) u128 128),Z4097⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z1441 u76 76) u91 91),Z2344,Z3639⟩,⟨(R u12 Z570 12),(R (R Z1630 u64 64) u160 160),(R u57 Z2490 57),Z3910⟩,⟨(R u27 Z941 27),(R u37 (R Z1888 u5 5) 37),(R u120 Z2837 120),Z4027⟩,⟨Z1128,(R u120 Z2057 120),Z3319,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4136,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1187,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3415⟩,⟨Z401,Z1507,Z2383,Z3697⟩,⟨(R Z695 u142 142),(R Z1734 u36 36),Z2613,(R Z3955 u78 78)⟩,⟨Z1005,(R u101 Z1933 101),(R u57 Z2927 57),Z4065⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4157,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1225,Z2260,Z3519⟩,⟨(R u12 Z462 12),Z1530,(R u79 Z2415 79),Z3767⟩,⟨(R u79 Z811 79),(R Z1789 u36 36),(R (R Z2670 u36 36) u56 56),Z3996⟩,⟨(R u21 Z1046 21),(R u37 Z1973 37),(R u57 Z3111 57),Z4082⟩⟩,⟨⟨Z141,(R u27 Z1352 27),(R (R Z2325 u105 105) u125 125),Z3604⟩,⟨Z512,(R u79 Z1587 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩,⟨Z899,(R Z1867 u116 116),(R u120 Z2792 120),Z4014⟩,⟨(R u21 Z1080 21),(R u120 Z2043 120),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4101⟩⟩,⟨⟨(R Z271 u5 5),Z1447,Z2348,Z3645⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1653,Z2548,Z3915⟩,⟨Z946,(R u101 Z1894 101),(R u120 Z2841 120),Z4032⟩,⟨(R u21 Z1132 21),(R u57 Z2074 57),Z3325,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4141,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1196,(R (R Z2217 u105 105) u123 123),Z3447⟩,⟨(R u1 Z408 1),Z1513,Z2390,Z3706⟩,⟨Z777,Z1751,(R (R Z2618 u59 59) u179 179),(R Z3960 u78 78)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1938 101),(R u122 (R u121 Z2974 121) 122),Z4069⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4161,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2272 u76 76),Z3525⟩,⟨(R u12 Z470 12),(R Z1550 u78 78),Z2420,Z3795⟩,⟨Z830,Z1800,(R u37 (R u21 Z2720 21) 37),Z4000⟩,⟨(R u21 Z1057 21),(R u101 Z1986 101),Z3158,Z4086⟩⟩,⟨⟨(R u12 Z152 12),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2333,Z3610⟩,⟨(R u12 Z521 12),(R u79 Z1599 79),Z2465,Z3900⟩,⟨Z904,(R u37 Z1873 37),Z2804,Z4019⟩,⟨(R u85 Z1103 85),(R u120 Z2047 120),(R (R Z3237 u59 59) u191 191),(R Z4105 u36 36)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u21 Z1458 21),Z2353,Z3661⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1657 u128 128),Z2560,(R Z3942 u78 78)⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),(R u120 Z2888 120),Z4037⟩,⟨(R u21 Z1142 21),Z2117,Z3353,Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
