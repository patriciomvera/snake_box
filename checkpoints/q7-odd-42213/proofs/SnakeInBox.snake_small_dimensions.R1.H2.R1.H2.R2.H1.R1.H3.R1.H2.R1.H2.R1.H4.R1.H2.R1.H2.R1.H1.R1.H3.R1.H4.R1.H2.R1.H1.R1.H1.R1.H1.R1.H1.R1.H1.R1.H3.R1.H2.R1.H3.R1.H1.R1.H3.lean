import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (lf 57349) (lf 16174686353) (lf 132506789388457) (lf 138548666662936)) (node (lf 11611021453) (lf 1613893) (lf 8389615707) (lf 138553901154406)) (node (lf 1261021641035644936) (lf 1712209) (lf 3522857) (lf 1261021641035644936)) (node (lf 26940786647049) (lf 123709890928845) (lf 3309923) (lf 26940786647049))) (node (node (lf 4630585349) (lf 1396149973036711974) (lf 110016382146554406048989228) (lf 1736867)) (node (lf 936845489248256140) (lf 963883583311200390) (lf 17249050865) (lf 936845489248256140)) (node (lf 120958896783508) (lf 132505178579089) (lf 3408183) (lf 120958896783508)) (node (lf 1053944579064430754) (lf 123710025162959) (lf 3244399) (lf 1053944579064430754))) (node (node (lf 9597689991) (lf 68723570810925) (lf 131407143362735) (lf 16644489270)) (node (lf 14295441557) (lf 1053962173398220994) (lf 3449251) (lf 14295441557)) (node (lf 1368227) (lf 122060287959238) (lf 3424585) (lf 1368227)) (node (lf 7449485359) (lf 9445746397716005191888) (lf 3219847) (lf 7449485359))) (node (node (lf 22541666230281) (lf 12819292319) (lf 1007667) (lf 16107864176)) (node (lf 100615985504407) (lf 6375989319) (lf 3293467) (lf 100615985504407)) (node (lf 30239321546759) (lf 1117012018962530456) (lf 3490135) (lf 30239321546759)) (node (lf 62125695639569) (lf 1612349146651181126) (lf 100065222246416) (lf 62125695639569)))) (node (node (node (lf 1106053) (lf 3557187603) (lf 909419) (lf 1597598)) (node (lf 1216014783430647814) (lf 11953940561512599404548) (lf 2072701) (lf 16912449643)) (node (lf 118757524684948) (lf 6510223437) (lf 3260715) (lf 118757524684948)) (node (lf 1333091880732491784) (lf 16980353237) (lf 3457381) (lf 1333091880732491784))) (node (node (lf 10000343173) (lf 12752183462) (lf 9298226494919463764140) (lf 14228455464)) (node (lf 1812127763) (lf 5436383241) (lf 17248952545) (lf 1812127763)) (node (lf 105014032031887) (lf 6107619411) (lf 3522871) (lf 105014032031887)) (node (lf 3288702989) (lf 122609976598687) (lf 3375473) (lf 3288702989))) (node (node (lf 13355835527) (lf 16980091067) (lf 62129722499121) (lf 14362001475)) (node (lf 30238247673875) (lf 7315529805) (lf 3383707) (lf 30238247673875)) (node (lf 29139809902597) (lf 122060220711062) (lf 3162443) (lf 29139809902597)) (node (lf 11879702695) (lf 1153045214564909264) (lf 3441021) (lf 11879702695))) (node (node (lf 84122371432583) (lf 860289795624386718) (lf 1666398938913718322) (lf 14362173526)) (node (lf 118209782161559) (lf 100949364644900102929432590) (lf 3293473) (lf 118209782161559)) (node (lf 56628540137479) (lf 6241869907) (lf 3178845) (lf 56628540137479)) (node (lf 97318524493969) (lf 128108608413863) (lf 125353990062096) (lf 97318524493969)))) (node (node (node (lf 1335431) (lf 33538661720085) (lf 1958123) (lf 15302115428)) (node (lf 96217938927759) (lf 5839118407) (lf 1711436586065559612) (lf 96217938927759)) (node (lf 155037179535378) (lf 6510223377) (lf 3211569) (lf 155037179535378)) (node (lf 1044931881915941000) (lf 6510338139) (lf 3424615) (lf 1044931881915941000))) (node (node (lf 11074117765) (lf 4228358203) (lf 62129856897071) (lf 16644374568)) (node (lf 29138736029715) (lf 180325276237832) (lf 3195139) (lf 29138736029715)) (node (lf 999903581552427150) (lf 1761367) (lf 3277119) (lf 999903581552427150)) (node (lf 7315365933) (lf 53332690051105) (lf 3482023) (lf 7315365933))) (node (node (lf 1122313) (lf 16980091053) (lf 1657386792527724592) (lf 2031811)) (node (lf 47832447000599) (lf 100344827939109294114897932) (lf 3277079) (lf 47832447000599)) (node (lf 88255274378863047984037892) (lf 136904298930391) (lf 3293515) (lf 88255274378863047984037892)) (node (lf 11745419407) (lf 1876069) (lf 3359103) (lf 11745419407))) (node (node (lf 92918464454789) (lf 17181425840) (lf 2039989) (lf 125359358771296)) (node (lf 100615985488007) (lf 14027448463) (lf 3211559) (lf 100615985488007)) (node (lf 127005338443943) (lf 122060556427418) (lf 3318163) (lf 127005338443943)) (node (lf 132503030849681) (lf 1071984270166769830) (lf 138548129792016) (lf 132503030849681)))) (node (node (node (lf 873787397950718084) (lf 1387141674136010772) (lf 62129722662957) (lf 2031774)) (node (lf 927837190414786694) (lf 6912794631) (lf 210014909087806) (lf 927837190414786694)) (node (lf 14698143899) (lf 123709085573265) (lf 3473717) (lf 14698143899)) (node (lf 1433773) (lf 6376087639) (lf 3178861) (lf 1433773))) (node (node (lf 1543577607) (lf 12819325083) (lf 7449927727) (lf 123157516910646)) (node (lf 117108257235091) (lf 12175328519692063703106) (lf 3293443) (lf 117108257235091)) (node (lf 303139) (lf 1540282755446358086) (lf 3178821) (lf 303139)) (node (lf 8707709976289488437388) (lf 1585320401457250336) (lf 3506547) (lf 8707709976289488437388))) (node (node (lf 2751537159) (lf 1432179320012849198) (lf 9445818464106941382832) (lf 15302557796)) (node (lf 87421443301523) (lf 13758931085) (lf 3473689) (lf 87421443301523)) (node (lf 8412526040113556504708) (lf 123709622493337) (lf 3359063) (lf 8412526040113556504708)) (node (lf 8781505959783715618958) (lf 1603340847750348836) (lf 3473791) (lf 8781505959783715618958))) (node (node (lf 756688309946753158) (lf 680003) (lf 17249018073) (lf 15301697636)) (node (lf 1253401) (lf 16040845519) (lf 3408169) (lf 1253401)) (node (lf 127005875364007) (lf 1567305453124927564) (lf 3473761) (lf 127005875364007)) (node (lf 132503030833297) (lf 128108608659625) (lf 125354526933016) (lf 132503030833297))))) (node (node (node (node (lf 548869) (lf 8855234388183685070992) (lf 136905372803241) (lf 1335454)) (node (lf 13758505101) (lf 6778626117) (lf 8389615675) (lf 16107044971)) (node (lf 1261025489527685128) (lf 6510223439) (lf 3162411) (lf 1261025489527685128)) (node (lf 1333091880732508196) (lf 15101305045) (lf 3375461) (lf 1333091880732508196))) (node (node (lf 2483200005) (lf 1396149973036711958) (lf 132507057823949) (lf 16107462768)) (node (lf 936845489248256136) (lf 1035941177349128326) (lf 141303956250849) (lf 936845489248256136)) (node (lf 120958896783500) (lf 132506252353681) (lf 3424567) (lf 120958896783500)) (node (lf 1417261) (lf 123710025162911) (lf 3285391) (lf 1417261))) (node (node (lf 10134560903) (lf 1423205656064114732) (lf 1080995317913600174) (lf 138550679928886)) (node (lf 117108257235077) (lf 1679437) (lf 3482023) (lf 117108257235077)) (node (lf 1351717) (lf 999917878962077846) (lf 3457353) (lf 1351717)) (node (lf 4228243495) (lf 1013431976714764496) (lf 3375485) (lf 4228243495))) (node (node (lf 1677860873) (lf 12819226783) (lf 811091) (lf 2031828)) (node (lf 118208171548823) (lf 7449731143) (lf 3326235) (lf 118208171548823)) (node (lf 56628540153895) (lf 1117015867454570648) (lf 3539287) (lf 56628540153895)) (node (lf 11215841098488869093392) (lf 1612349146651181094) (lf 14228258832) (lf 11215841098488869093392)))) (node (node (node (lf 1335429) (lf 3959873587) (lf 876643) (lf 1736862)) (node (lf 87420906365063) (lf 117111747289221) (lf 68726792364093) (lf 16644964464)) (node (lf 118757524684936) (lf 7583965261) (lf 3309867) (lf 118757524684936)) (node (lf 97318121824393) (lf 9298167940976811344076) (lf 3506533) (lf 97318121824393))) (node (node (lf 11074084997) (lf 12752183446) (lf 1957999) (lf 123156577386536)) (node (lf 82814444134824463330082835) (lf 180325276237892) (lf 1157563659344281824) (lf 82814444134824463330082835)) (node (lf 855771350710796430) (lf 5839151123) (lf 3391803) (lf 855771350710796430)) (node (lf 7315267629) (lf 1008928926708973774) (lf 3408241) (lf 7315267629))) (node (node (lf 13355901063) (lf 1548469) (lf 1657386792662171728) (lf 15301640259)) (node (lf 47830433718291) (lf 6241755205) (lf 3211535) (lf 47830433718291)) (node (lf 55528894308389) (lf 123709622509781) (lf 3195211) (lf 55528894308389)) (node (lf 12819243183) (lf 1153045214430691536) (lf 3473789) (lf 12819243183))) (node (node (lf 92918464454791) (lf 12752224432) (lf 2072825) (lf 131955757547606)) (node (lf 100615985488019) (lf 14027448519) (lf 3178789) (lf 100615985488019)) (node (lf 88859811084653856798556166) (lf 6376087579) (lf 3244381) (lf 88859811084653856798556166)) (node (lf 132503030849705) (lf 131407143297191) (lf 126453501706256) (lf 132503030849705)))) (node (node (node (lf 1597575) (lf 1387141674136125476) (lf 1941613) (lf 15436333158)) (node (lf 113810124972175) (lf 6912860231) (lf 14020088513050138345532) (lf 113810124972175)) (node (lf 155037179789339) (lf 7583965201) (lf 3375413) (lf 155037179789339)) (node (lf 483375) (lf 53332690001999) (lf 3457383) (lf 483375))) (node (node (lf 13221601413) (lf 4094124083) (lf 7584211023) (lf 14228553780)) (node (lf 29138736029701) (lf 180325276221448) (lf 3227907) (lf 29138736029701)) (node (lf 53328528744465) (lf 52232641470535) (lf 3326271) (lf 53328528744465)) (node (lf 15906250925) (lf 53332555735073) (lf 3539313) (lf 15906250925))) (node (node (lf 1140924423) (lf 1564735) (lf 9445818464107210014928) (lf 16912449603)) (node (lf 47832446984211) (lf 14027432133) (lf 3375385) (lf 47832446984211)) (node (lf 125905692598437) (lf 123709622509721) (lf 3342667) (lf 125905692598437)) (node (lf 16040452263) (lf 1603340847750594628) (lf 3383707) (lf 16040452263))) (node (node (lf 92919001325701) (lf 17181409456) (lf 2072789) (lf 126458870415456)) (node (lf 118208171532423) (lf 14966972615) (lf 3227943) (lf 118208171532423)) (node (lf 127005875314855) (lf 1810525) (lf 3375457) (lf 127005875314855)) (node (lf 11879686313) (lf 127558852591782) (lf 10604445720) (lf 11879686313)))) (node (node (node (lf 1089541) (lf 103366241058964) (lf 68727060930637) (lf 16912728188)) (node (lf 1187857) (lf 56630687883271) (lf 210014908956734) (lf 1187857)) (node (lf 14698373275) (lf 132505178595473) (lf 3506485) (lf 14698373275)) (node (lf 1532077) (lf 6376054863) (lf 3309933) (lf 1532077))) (node (node (lf 2617434119) (lf 104466222637210) (lf 110620845065368920025317422) (lf 126456051843126)) (node (lf 14295408787) (lf 1695949) (lf 3326211) (lf 14295408787)) (node (lf 319523) (lf 1540282755446358038) (lf 3227973) (lf 319523)) (node (lf 1433647) (lf 1585320401323032608) (lf 3252619) (lf 1433647))) (node (node (lf 22541666164741) (lf 12819325111) (lf 9445818463007429755056) (lf 15436775526)) (node (lf 100615582834835) (lf 15906480269) (lf 3490073) (lf 100615582834835)) (node (lf 1368103) (lf 136903762026649) (lf 3408215) (lf 1368103)) (node (lf 1450033) (lf 1062977070777794724) (lf 3506559) (lf 1450033))) (node (node (lf 756688309946753156) (lf 811075) (lf 141303956185305) (lf 16644866148)) (node (lf 18143619768341) (lf 14966972559) (lf 3424553) (lf 18143619768341)) (node (lf 6715398561535624495238) (lf 123709890978005) (lf 3490145) (lf 6715398561535624495238)) (node (lf 11879653521) (lf 136905372803303) (lf 126454038577176) (lf 11879653521))))) (node (node (node (node (lf 155655) (lf 3691421747) (lf 1117020816129425576) (lf 11275583528)) (node (lf 13758472325) (lf 5167947781) (lf 1007707) (lf 2031723)) (node (lf 1261025489527668744) (lf 7583965263) (lf 3195179) (lf 1261025489527668744)) (node (lf 1333088032240467976) (lf 15101305037) (lf 3391845) (lf 1333088032240467976))) (node (node (lf 4630683653) (lf 1396146124410372118) (lf 132507057823917) (lf 2031651)) (node (lf 936845489248239752) (lf 5436399685) (lf 17249018097) (lf 936845489248239752)) (node (lf 120958896734348) (lf 1080987069898670284) (lf 3473719) (lf 120958896734348)) (node (lf 3288703013) (lf 123710025097375) (lf 3309935) (lf 3288703013))) (node (node (lf 13355786375) (lf 1548475) (lf 1076488969238724782) (lf 1736771)) (node (lf 14295408773) (lf 5436448837) (lf 3514795) (lf 14295408773)) (node (lf 29140078370853) (lf 122060287959190) (lf 3490121) (lf 29140078370853)) (node (lf 7449468967) (lf 1153045214564942040) (lf 3391869) (lf 7449468967))) (node (node (lf 2751602697) (lf 105015911309471) (lf 811059) (lf 16913170556)) (node (lf 100615582834823) (lf 5302181903) (lf 3211553) (lf 100615582834823)) (node (lf 56627600613383) (lf 1794139) (lf 3359067) (lf 56627600613383)) (node (lf 11216124826914795126800) (lf 1612345298024710182) (lf 117657408552976) (lf 11216124826914795126800)))) (node (node (node (lf 1597573) (lf 3691405331) (lf 1007723) (lf 14362591318)) (node (lf 96216999387271) (lf 1026932878448541828) (lf 1711436586065690716) (lf 16913465468)) (node (lf 118757524668552) (lf 62128917192781) (lf 3326251) (lf 118757524668552)) (node (lf 1044931881915957412) (lf 1826911) (lf 3539301) (lf 1044931881915957412))) (node (node (lf 13221568645) (lf 12282282134) (lf 7584211047) (lf 125355600674856)) (node (lf 84672462880915) (lf 1477224662940811272) (lf 3162371) (lf 84672462880915)) (node (lf 999903581552459926) (lf 121510599237829) (lf 3178813) (lf 999903581552459926)) (node (lf 4094009381) (lf 1843297) (lf 3441009) (lf 4094009381))) (node (node (lf 13356032135) (lf 1548461) (lf 1657386792662171696) (lf 16107724912)) (node (lf 30238247673863) (lf 7315497029) (lf 3490065) (lf 30238247673863)) (node (lf 55528894341157) (lf 136903762043093) (lf 3244363) (lf 55528894341157)) (node (lf 16040468655) (lf 6913040483) (lf 3506557) (lf 16040468655))) (node (node (lf 92919001325703) (lf 17181425852) (lf 2040037) (lf 16644751446)) (node (lf 118208171532435) (lf 14966989007) (lf 3195173) (lf 118208171532435)) (node (lf 88859811120685952352403462) (lf 104576584825608357357961242) (lf 3277149) (lf 88859811120685952352403462)) (node (lf 11879702673) (lf 130857454854342) (lf 131951059927056) (lf 11879702673)))) (node (node (node (lf 1335443) (lf 1387141674136125460) (lf 68727060930661) (lf 1294443)) (node (lf 96217938911367) (lf 6912925767) (lf 1153060608667254972) (lf 96217938911367)) (node (lf 10671579283) (lf 62128917192721) (lf 3391797) (lf 10671579283)) (node (lf 876591) (lf 6510338135) (lf 3506535) (lf 876591))) (node (node (lf 7231862348606289805445) (lf 4228341787) (lf 7584210991) (lf 16644472884)) (node (lf 10268876947) (lf 876621) (lf 3252619) (lf 10268876947)) (node (lf 158331889188880) (lf 47834326425623) (lf 3350935) (lf 158331889188880)) (node (lf 11611185293) (lf 1585320401457348688) (lf 3359091) (lf 11611185293))) (node (node (lf 22541666164743) (lf 4228341815) (lf 9445818464107210014896) (lf 14363033686)) (node (lf 47832446984199) (lf 14832771277) (lf 3408153) (lf 47832446984199)) (node (lf 8412526040113757855906) (lf 136903762043033) (lf 3490125) (lf 8412526040113757855906)) (node (lf 16040583343) (lf 1603340847750594596) (lf 3408255) (lf 16040583343))) (node (node (lf 92919001391241) (lf 565315) (lf 1876181) (lf 15033262176)) (node (lf 118209782210711) (lf 16040714439) (lf 3309863) (lf 118209782210711)) (node (lf 127004935774343) (lf 68725987057755) (lf 3408225) (lf 127004935774343)) (node (lf 11879686289) (lf 130857387475110) (lf 14228324376) (lf 11879686289)))) (node (node (node (lf 1409359877) (lf 1499191) (lf 68727060930605) (lf 12215148598)) (node (lf 82209907429028706310520840) (lf 127008023109831) (lf 210014103650366) (lf 82209907429028706310520840)) (node (lf 12684845197) (lf 132506252353741) (lf 3522869) (lf 12684845197)) (node (lf 1925295) (lf 123710025195735) (lf 3342701) (lf 1925295))) (node (node (lf 4764917767) (lf 1548349) (lf 132507192058063) (lf 12214689846)) (node (lf 10268876933) (lf 1794255) (lf 3350935) (lf 10268876933)) (node (lf 811043) (lf 1540278906820018198) (lf 3375433) (lf 811043)) (node (lf 3288719399) (lf 141302345490649) (lf 3449251) (lf 3288719399))) (node (node (lf 1677795333) (lf 12819325087) (lf 1007715) (lf 1736811)) (node (lf 118207768879251) (lf 1695823) (lf 3522841) (lf 118207768879251)) (node (lf 30239724216359) (lf 136904298930329) (lf 3424599) (lf 30239724216359)) (node (lf 62125695688745) (lf 1892455) (lf 3539327) (lf 62125695688745))) (node (node (lf 1155085) (lf 1614019) (lf 140754200363224) (lf 15435915366)) (node (lf 13745439023113) (lf 16040714383) (lf 3457321) (lf 13745439023113)) (node (lf 8486285992611741450374) (lf 15101305051) (lf 3514795) (lf 8486285992611741450374)) (node (lf 16174686377) (lf 132506789404841) (lf 131951596797976) (lf 16174686377))))) (node (node (node (node (lf 9518817198302440767492) (lf 3959857203) (lf 893035) (lf 12215107638)) (node (lf 13758734477) (lf 6778560517) (lf 1007675) (lf 2031851)) (node (lf 84122707067016) (lf 62128917192783) (lf 3244331) (lf 84122707067016)) (node (lf 1333091880732508168) (lf 14832804045) (lf 3424613) (lf 1333091880732508168))) (node (node (lf 4630814725) (lf 104465886920854) (lf 8855504637150434525356) (lf 2031779)) (node (lf 1543675923) (lf 4765294601) (lf 17249018081) (lf 1543675923)) (node (lf 105014032031895) (lf 1080978823360118928) (lf 3506487) (lf 105014032031895)) (node (lf 4094042157) (lf 122610245099679) (lf 3342703) (lf 4094042157))) (node (node (lf 11208351879) (lf 16980091067) (lf 1974385) (lf 1736899)) (node (lf 1237015) (lf 6241787981) (lf 3547567) (lf 1237015)) (node (lf 55528357437477) (lf 118761685827734) (lf 3539273) (lf 55528357437477)) (node (lf 7449600047) (lf 1153045214564942032) (lf 3416479) (lf 7449600047))) (node (node (lf 2751668233) (lf 105015642808479) (lf 679987) (lf 125358687682646)) (node (lf 118207768879239) (lf 7449731087) (lf 3277089) (lf 118207768879239)) (node (lf 56628540203047) (lf 6376104027) (lf 3490139) (lf 56628540203047)) (node (lf 11879702697) (lf 1612349146650951718) (lf 123154966773776) (lf 11879702697)))) (node (node (node (lf 1204359) (lf 1482805) (lf 1941739) (lf 15033679968)) (node (lf 113809185431687) (lf 1630279) (lf 1711436586065690684) (lf 113809185431687)) (node (lf 155035032051730) (lf 7584096337) (lf 3178801) (lf 155035032051730)) (node (lf 1044931881915957384) (lf 53332690034775) (lf 3359079) (lf 1044931881915957384))) (node (node (lf 10000375941) (lf 104465886920854) (lf 62129856897103) (lf 11275165736)) (node (lf 1220629) (lf 180324605132808) (lf 3187075) (lf 1220629)) (node (lf 999903581552459918) (lf 990910679573102740) (lf 3211583) (lf 999903581552459918)) (node (lf 7315234853) (lf 53332690051153) (lf 3457393) (lf 7315234853))) (node (node (lf 7305658333200028598407) (lf 2072765) (lf 1657386792661942320) (lf 2031683)) (node (lf 47830433718279) (lf 7315628109) (lf 3358995) (lf 47830433718279)) (node (lf 55528894275589) (lf 119311441764505) (lf 3260747) (lf 55528894275589)) (node (lf 12819226791) (lf 106993846205060452603936802) (lf 3539325) (lf 12819226791))) (node (node (lf 84122371432581) (lf 140750240579760) (lf 2040021) (lf 138552827412566)) (node (lf 118209782145171) (lf 16040730831) (lf 3227941) (lf 118209782145171)) (node (lf 100617059377319) (lf 14967070875) (lf 3293533) (lf 100617059377319)) (node (lf 16174686383) (lf 130857454854310) (lf 16644177936) (lf 16174686383)))) (node (node (node (lf 1597587) (lf 1387137825643986964) (lf 62129722662989) (lf 16107421808)) (node (lf 113811198828687) (lf 5839052807) (lf 210014909087838) (lf 113811198828687)) (node (lf 12550660251) (lf 132506252353743) (lf 3424565) (lf 12550660251)) (node (lf 10994736881380318609442) (lf 6510338127) (lf 3539303) (lf 10994736881380318609442))) (node (node (lf 1105927) (lf 94905178124558541550665754) (lf 7449927759) (lf 14228570166)) (node (lf 99516071190675) (lf 876635) (lf 3260675) (lf 99516071190675)) (node (lf 158336117121040) (lf 52232641372183) (lf 3547567) (lf 158336117121040)) (node (lf 15906218125) (lf 1585320401457348640) (lf 3391859) (lf 15906218125))) (node (node (lf 1677795335) (lf 4228309039) (lf 9445818464107209818288) (lf 15034122336)) (node (lf 10256777044238822162438) (lf 15906513101) (lf 3424537) (lf 10256777044238822162438)) (node (lf 8412490009117514285188) (lf 136904298930389) (lf 3359055) (lf 8412490009117514285188)) (node (lf 16040452239) (lf 1603336999258325028) (lf 3441023) (lf 16040452239))) (node (node (lf 756683911430455428) (lf 581699) (lf 1745077) (lf 16644833376)) (node (lf 118209782145159) (lf 13893165199) (lf 3375401) (lf 118209782145159)) (node (lf 100617059360903) (lf 68725987057741) (lf 3440993) (lf 100617059360903)) (node (lf 16174686381) (lf 136904835916005) (lf 117657945423896) (lf 16174686381)))) (node (node (node (lf 2483101701) (lf 34638307581975) (lf 68726792429613) (lf 1736739)) (node (lf 792713258540826760) (lf 127008023044231) (lf 17249050873) (lf 792713258540826760)) (node (lf 120956615032972) (lf 123709085556881) (lf 3359031) (lf 120956615032972)) (node (lf 1532067) (lf 123710025195679) (lf 3211631) (lf 1532067))) (node (node (lf 4765048839) (lf 68723570860085) (lf 132507192058031) (lf 131953610063926)) (node (lf 12147957909) (lf 1925327) (lf 3416479) (lf 12147957909)) (node (lf 1351843) (lf 1540282755446259734) (lf 3408201) (lf 1351843)) (node (lf 4228259887) (lf 141302345441489) (lf 3187075) (lf 4228259887))) (node (node (lf 2751537157) (lf 12819292335) (lf 1007699) (lf 1925332)) (node (lf 87421443301511) (lf 7449747535) (lf 3195163) (lf 87421443301511)) (node (lf 56628003282983) (lf 1008925627905638552) (lf 3473751) (lf 56628003282983)) (node (lf 62125695672361) (lf 61029808365607) (lf 92368640737296) (lf 62125695672361))) (node (node (lf 9731940485) (lf 1630403) (lf 1024123) (lf 16644882534)) (node (lf 1261025489527685140) (lf 8781650092566125265038) (lf 3506473) (lf 1261025489527685140)) (node (lf 1384489) (lf 14832853205) (lf 3539297) (lf 1384489)) (node (lf 132503030800529) (lf 136904835915945) (lf 16644243480) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15da347c2950671 0xedc348c4d70b7a 0x1a5623f849a8d27 0x161234bc45f0935) (w 0x1a662d585858b8e 0x14f434dc5d30ab1 0x89234fc33f0d3b 0x164c29383e508ca)) (q (w 0x157c2b084c3098a 0x1a8614a8163067e 0x134c351c5d30a3d 0x81407f82230d4b) (w 0x1aa62e385c48d4f 0x1ab624686ab8aea 0x65c12b815d0441 0x12d4275850702a2))) (q (q (w 0x1c25684b3095e 0x1abe216849889d7 0x1ac624d84610445 0x130426285d70a4e) (w 0xcea359c55d0ac2 0x81411146b588ce 0x1ae62e985d08d6f 0x1aa42d546bb8b86)) (q (w 0x1afe225848d0d7b 0x1b0612e82630341 0x152a361c3cd07c1 0xae426586c58b82) (w 0x600180010112 0x1744001c5d30ae5 0x11a2265c3b90113 0x145a2dac4c90b6a)))) (q (q (q (w 0x15cc1dc45178b7a 0x164c2d8855e8d8f 0xe00185588d93 0x15f42bd46cb8672) (w 0x1b3623f84968af7 0xd1200ec01d042d 0x117c24b46cf8746 0x1262369c3390da3)) (q (w 0x170426f46d588fe 0x1b5e0f981a089bf 0x16a236cc51f0441 0x11cc33146db8ba6) (w 0x154236fc46b0dbb 0x65c15c850b0ae2 0xb9417386d28dc3 0x65c25e850c85cb))) (q (q (w 0x143623283d685cf 0x1b4e05f80c10c65 0x62371c5c70a29 0x163a328c6270ca2) (w 0x121424d46e58ba6 0x1ba605a80188dcf 0x1742285c50b032d 0x1bae22786db8db6)) (q (w 0x63a376c6db0931 0x1a5c19d46ef82ea 0x180c30480188de3 0x504116861c8c07) (w 0x187612782728c13 0x172228bc5170b91 0x145c24846f38b7a 0x1ba605e86e88deb))))) (q (q (q (q (w 0x196425284150cc1 0x72413546f7891e 0x1ba408441cf839e 0x14542e384f88df3) (w 0x73e11e81ce8df7 0x1bf637b85170425 0xeaa37fc0bd0219 0x4c409582f306de)) (q (w 0x1c061ca833886df 0x10ec15c86c50b3d 0x1c0e2de855c8d8b 0x1c1e19c87058bae) (w 0x15dc384c5bd0a81 0xee4386c2b10e17 0x175c2de85228e1f 0x1c4624d82210a47))) (q (q (w 0x1c28385bb0965 0x1c562de84fa8e27 0x1c660c187178b5a 0x1242356c6ad0769) (w 0x1c6e1dd86ab8d56 0xf5238ec2050425 0x132436c471f88ba 0x1c8608c83708db3)) (q (w 0x882391c4650441 0x9440d04725840a 0x52c1eb42498492 0x12ee25e84ba84a3) (w 0x12f62ed857b0769 0x149c2b0c57d0ac1 0x1ca60a581828e4f 0xf62395c47f0919)))) (q (q (q (w 0x96c136472d8296 0x1cc623785f48e5f 0x9ba365c6cb076d 0xc3c1dd4733847a) (w 0x1cde35583b68e6b 0x10a422c81b308a5 0x1c9c11241b388a6 0x344102833f0e4f)) (q (w 0x151239dc3950e73 0x131c26e473d8afa 0xac239fc10509bb 0x934360474180ce) (w 0x9b23a1c27304e2 0x7cc0d086c1048a 0x5c430587430e8b 0x1ca23a3c65f0282))) (q (q (w 0x31c081474983b6 0x96c09980610456 0x7dc10081a10bc6 0xc3c228474b8cbe) (w 0x13643a58661082a 0x13f426084c30b5a 0x7240bd874909f6 0x1340ad814103b6)) (q (w 0xc541dc44c38c52 0x1d26130860a89f7 0x1d2e0a087430c15 0x19643a384c30cbe) (w 0x11bc238863308da 0x12cc00347478e62 0x1a4c08244b3896a 0x1a4e236862c896b)))))) (q (q (q (q (q (w 0x115422c82d70851 0x10a608b812c85af 0xaba22ac3950c19 0xb34246445980ce) (w 0x14062638500859b 0x1262294c4c70a51 0xc3c158460d84a6 0x48a3a7c0670e9b)) (q (w 0x131c28e4751822e 0x1d4e0fd826a898f 0x1232389c713032d 0x1c2c1dd47558826) (w 0x141e28381968eaf 0xae23acc45d07a5 0x16c42d7454d8a9a 0x13523adc5790b5f))) (q (q (w 0x14fa3aec5150b8e 0x16c42a1475f8b0a 0x177a3b0c4d90a87 0xeea3b1c06700c6) (w 0x1a3b2c1050d22 0x612256c4af095a 0x16c427e44af80ce 0x9aa3b3c4d909fb)) (q (w 0x1c9c19e4769847a 0x1db629782588ed7 0x1b2a26bc5bd09ad 0x9fc15046cb872a) (w 0x1dc63ae82168edf 0xdba3b9c2050449 0xcf21b7c0c704a6 0x92c135477588ce)))) (q (q (q (w 0x1de603381028eef 0x10543bdc46d0cb1 0x9aa3bec46b0cca 0x11b432c84c30e92) (w 0x18dc0b9848f047a 0x56c23586650e76 0x1cc42388633051e 0x31c11544c38efa)) (q (w 0x18dc1308395067e 0x11c4319815b0e76 0x156414787310c16 0x11fc26185c30992) (w 0x412261c46b0cca 0x129433045598166 0x19943a384c30e77 0x52c3bd44c388d6))) (q (q (w 0x151426284ff030a 0x1316033828f0e9a 0x1cea3a4c14b0309 0x18cc398815b098a) (w 0x11ac332874708e2 0x1cee129826a898b 0x11fc37b8221047a 0x19940b98637040a)) (q (w 0x16b422881db02b6 0x12fc260851f0b8a 0x14f429f85410992 0x12943308659082a) (w 0x147c11244c18cca 0x4a409144c98992 0x29404f832505aa 0x8f413586c10102))))) (q (q (q (q (w 0x7ec0c881430dfa 0x18c2f1847f0c16 0x11b426082b100a2 0x8142528661061e) (w 0x131431481730c6e 0x1d1c2618655053a 0xa3c32f86650c66 0x1cc41f48141075a)) (q (w 0xc96237847108d6 0xdbe110836f0449 0xa82260c1150241 0x20405044c385ee) (w 0x147e2308490898b 0x12fc28a85c5042a 0xcfc00183b8897f 0x14563b081028007))) (q (q (w 0x1d220fcc1f90141 0xca436546fd80ce 0x45405646cb86ea 0x15fa3bec0bb0e8f) (w 0x11ac332473f8e7e 0x174c27b477f88de 0x1e0e08c81208f03 0xdba3c2c46f0cc9)) (q (w 0x17142e385210986 0xdbe026827f02b6 0x5ec374818b0219 0x1bdc11e81cf04d6) (w 0x1c44305825306de 0x13413f814102b6 0x81423c846d075a 0x11bc32a839508fe)))) (q (q (q (w 0x1be20c5c77f064a 0x9fc0a0860b01c6 0x73e23c846f009a 0x62a1b7c4790df1) (w 0x18da0c5c325039e 0x62e0c581cf88de 0xdbe070827f06dd 0x182a23cc4150919)) (q (w 0x504237818b06de 0x123a0c5c325009a 0x2621b7c41d0482 0x62c319409983a2) (w 0x6820c5c47108de 0xafc261c245049a 0x8e43a282688b8b 0x1ba4090827304da))) (q (q (w 0xaec15e838b0b8a 0x11f41aa82a1057e 0x9fc0a0817b08de 0xc941d683e9009a) (w 0x5ee0c5877f0912 0x77424b86db0899 0x118c380438b886a 0x16f42c1855d07aa)) (q (w 0x15762e885d70ba6 0x8ac2e2c0e10c15 0x11fc2ae849b04a6 0x18a41ca84150296) (w 0x18cc32a86590cc2 0xafc15d82eb0366 0x11b423883550542 0xa3c0b9846f08fa))))))) (q (q (q (q (q (q (w 0xfac1f4804d04fe 0x62c3bf8489064a 0x724237874a809b 0x62c026817b033a) (w 0x5ee17583c2809b 0x160a0c5c717030d 0x384115419d8ba6 0xa8623283d48367)) (q (w 0x14742c382bf842e 0x173c2e485370b7a 0xfa614e835e864b 0xf8228ec6ed0899) (w 0xac229bc33d08c6 0x10b424b455d8626 0x6760ce85d08dd3 0x175a2e8c6eb092d))) (q (q (w 0x1bcc2c346eb8b7a 0xe841a046ed891e 0x1bde1ce83408de7 0x123237cc0ef0ca1) (w 0xbd4221474588ba 0x1e1e23183e48e97 0x113a3c4c5bd0b59 0x10b41f0478b8b52)) (q (w 0x9cc12f84c28f1b 0x130c397478f84e2 0x1e3c0fb81ef0342 0x1e46216844c8e5f) (w 0x161a3c9c45d07c1 0x1bac2c845878b7a 0x174623f85d08dd7 0x9b413981f70d81)))) (q (q (q (w 0x164e2d885928f2b 0xf121e4c3a30791 0x163a3cbc39d06fa 0x1054247458f8f02) (w 0x1e6615483d88f03 0x4222c4c5b10b11 0x1502014c10b0052 0xacc22885418f12)) (q (w 0x9c22d8c0650626 0x7d436047898392 0x7623cdc26d04e6 0x7dc0d0479d8122) (w 0x9b4139825b04be 0x1e860bc82288f3f 0xd123d1c25b0341 0x45c09047a58696))) (q (q (w 0x1984216865a8f4f 0x15f42a282b08f53 0x123435e84508a8b 0x1eb618982b28f57) (w 0x1eaa25dc4bb000d 0x94c13647ab88fe 0x1e2411447af847a 0x7842f2478984be)) (q (w 0x1ece14a83e68f63 0x10b422785410561 0xf341f145418626 0x89c0e881308f6b) (w 0x72411347b784ce 0x1ee601881248393 0x1eee14a83cd07c9 0x1ef62f181e10cc1))))) (q (q (q (q (w 0x9c22c8c5bd0b21 0x89a0e4c25f0392 0x6d40ab45bd84c2 0x11c04c40318062) (w 0xc609f80308133 0xa8a0abc4110889 0x9f414641b584fe 0x5f60a0817c84fb)) (q (w 0x109a146c4110885 0x4fc0ac42a3881e 0x4fe09f815482b3 0x10820aac4110e95) (w 0x4ec0b6440f880e 0x4ee09d816a82db 0x10ea0b5c2750511 0x102c1e742898812))) (q (q (w 0x54609c8150879f 0x16c2172c39b05c9 0x4e4275441183c2 0x108625c80068273) (w 0x1a213c4b1000d 0x133c0554007896e 0x10ee28181968157 0x65a221c505032d)) (q (w 0x14ac11b41978a12 0x11162a482b8846f 0xae2258c54b0571 0x154415c44b78a9e) (w 0xae62a982b88973 0xba2168c55505a1 0x15941b642e98aae 0xdb62b3836c899f)))) (q (q (q (w 0x11a21e7c581079d 0x16e423444eb8b6e 0x2ae2e980aa88d3 0x133a174c5d305d1) (w 0x171c11b44cf8ba6 0x13ae2e384ea846f 0x136a266c57d0999 0x15f416844db8afa)) (q (w 0xdb62be836c85a3 0x111221dc5bf0875 0x170427644458b7e 0x109e2e0842689db) (w 0x12c2221c5c10885 0x16ec27744b18b82 0x13ce2dd84f289df 0x1a281c5bb0a75))) (q (q (w 0x168c0cb40078b46 0x12de2d184b6832f 0x13a2270c57109c1 0x15c42b744e98ae2) (w 0x10862b884208a0b 0x14ca25cc5710971 0x14d427145098a6a 0x9fe13f801889c7)) (q (w 0x62295c6470031 0x5c16040198c9a 0x3600682c0802f 0xf3a009c0130581) (w 0x1884295413d827a 0x6631180188583 0x1c4a15fc14b057d 0x19421e7c209040e)))))) (q (q (q (q (q (w 0x1a1c0068013002e 0x161c15082128a57 0x123c2e785c9098e 0xfca299c14b082a) (w 0x14a4111453582e6 0xa5c259453b8bba 0x152619d833f0656 0x6242a5c71708a1)) (q (w 0x153e0f08061062a 0x154628c858907a9 0x52c299821308ba 0x7d43d14553882a) (w 0x1556139826d03da 0x154a2abc25f04e1 0x8f4299c53308c2 0x86c01881248aa7))) (q (q (w 0x1aa43a283d48063 0xc3c159421b8b0a 0x159e3ab82b28acb 0x5960af81650e25) (w 0x15be0fa81ed0341 0x1b9a2b8c0c90965 0xc3415c457d8722 0x2a40884307860e)) (q (w 0x4460b187b48153 0x2b608a80ed0159 0x189c343856f0bdd 0x35c00384d0861b) (w 0x35e1068222800f 0x3d4268c2610455 0x168e04581308b03 0x6222d8c16307c9)))) (q (q (q (w 0xe9c29545b780ce 0xf343c643a78752 0x16ee0b082248b73 0x15c22dfc081013d) (w 0x1ae43584571819a 0x17062bf85730a52 0x171e329841507a5 0x192a2e9c1db04e5)) (q (w 0x171e13a827b0b8e 0x101c206848f0d11 0x189e23f87808c47 0xce16c803304f9) (w 0x124216cc40d0919 0x105439546478906 0x3b407986508c97 0x194e07b86f88c9b))) (q (q (w 0x126223bc4770cc5 0x143a358c1bf0382 0xf52373c1e50876 0x6fc11046f98816) (w 0xb6620382d88e57 0x1ed201ec03d07c9 0xf23a2c1c1037a 0x102424b403d8076)) (q (w 0x121c24d474b881a 0x1be620386f88eaf 0x1e3620f81a7091d 0xac23d1c759091d) (w 0x1c7c3c647b58606 0xc2415c471f883e 0x1efe26d80fe8f1b 0x178631f82010bc1))))) (q (q (q (q (w 0x12622d0c5a10511 0xc6c050463f890e 0xa7417f47c18126 0xea4049831b087a) (w 0x12e42cd840e85ff 0x1f0e2d382888b37 0xd12385c70b0565 0x1c341dd46538ca6)) (q (w 0x1f162ee849a8e1b 0x1f1e26c85430565 0x165a3e4c07f0141 0xe4425c47cb8a52) (w 0xe442a647cd872e 0x1b6427b47cf872e 0x1d9e3b381028db3 0x6823e8c41508a1))) (q (q (w 0xd223e9c1f703de 0xee23eac0c7051e 0xed23ebc1050d22 0x11fc356470b8e16) (w 0x11de23884768fb3 0x125a3edc4810919 0x4923eec3b70112 0x24405047df8106)) (q (w 0x22c04f41f183e2 0xbbe177828c8fc3 0xd023f1c0570205 0x5a411247e5851e) (w 0x142c28384210ae2 0x1fa6252847c8fcf 0x1fae09983110771 0x1afa3f6c0c7044d)))) (q (q (q (w 0x147235fc42d08fe 0x155a28ec41508fe 0x1e7c12382490fa6 0x9260748108848f) (w 0x6d22abc2950a81 0x38c367479f808a 0xa54387435386a6 0x15cc34d833a8d9f)) (q (w 0x1fc622f833a8fdf 0x91a3f7c7ef076d 0x24409542478942 0x1fd607483468fe7) (w 0xd1c1a282f30369 0x1a406f810a8fef 0x10bc14983e08ff3 0x424021810c8ff7))) (q (q (w 0x1e1e3c3868e8087 0x1361f6804d07dd 0x1ff605e806f020d 0x1d0a3ffc295067d) (w 0x132122c2450ade 0x33c25d480187ee 0x153415c85490196 0xa4417282e89007)) (q (w 0xb9635c869b0866 0xba623e846f06bd 0xf921afc6c907c1 0x1b6c22546c98d92) (w 0x201621686e90db7 0x1eb2122c2450f35 0x1b9429b480780c6 0x14f415845378d36)))))))) (q (q (q (q (q (q (q (w 0xe3c19487ee9013 0x34419e47ef86ea 0x203610282149017 0xf923dfc7bf0a35) (w 0x1bfa407c5250b26 0xe840bd46ff80e6 0x1256127849482f7 0xd1a408c4c70b19)) (q (w 0x193a179c34505e6 0x11f2409c64508de 0xf8240ac35d094e 0x9dc21686e90dd6) (w 0x11a2375c47f04f6 0x12c1a244698ac2 0x3cc1a448178682 0xaac3af85c69033))) (q (q (w 0x40a13ac27504ee 0x4cc27d45c780c6 0x1d7e360826a89f7 0xdc240dc0830245) (w 0x20c052437186fa 0x101240ec32106fb 0x6d41a0440582fe 0x1fa61fd87e8903f)) (q (w 0x5b23fac0450fe9 0x1ad4112482189e6 0x3400b82c09047 0xb02412c65f0026) (w 0x47a05ec0b5017a 0xa32413c3850106 0x79c36b41cd839a 0x95412b86e08daf)))) (q (q (q (w 0x34435a82229053 0x852415c69b0d46 0x90424843cf879e 0x3542dd8150905b) (w 0x142c283842109de 0x1c36187870c89df 0x412368c6d10675 0x1fd4085482f80c2)) (q (w 0x1c9e393833a8feb 0x125a418c5230931 0x1c3a419c47f072a 0xbd43b748358622) (w 0x6dc15142f587de 0xe541da41b785b6 0xb6e237861e8547 0xca176c2ed0795))) (q (q (w 0xce092832f08ea 0x4f216dc2db0c49 0x3c3fb413d84f6 0x6960d2871e801f) (w 0x1ea172c39b05c9 0xb9203cc0790012 0xf34128407b860a 0x6de0db812484a3)) (q (w 0x8c4053803d0e25 0x60c10b8213037e 0x14042638725044a 0xb6c0b182050a52) (w 0x60c0d38212837f 0x81428084c7037e 0x1b640c141bf82c6 0x4440b18745038e))))) (q (q (q (q (w 0xf4053842085cb 0x85c1eb8225004a 0x13dc37185850d46 0xf34409820509f2) (w 0xf616d81630296 0x814263801d037d 0xa9c1eb401d9026 0x61400ec01d0b1a)) (q (w 0x58c1f2850b007a 0x52c10282e5079a 0xf616d81110812 0x61408884090039) (w 0x761e6816307ca 0x208a088c14f042d 0xcf20dfc6a30d36 0xa9e14a832b0196))) (q (q (w 0x88611882330441 0xf82172c72307c5 0x34408043d7852a 0x187e065833a87c3) (w 0x105439a821b0ae9 0xa0c20b83d28c4b 0x1f2c11246d988c6 0x83411247138f76)) (q (w 0x2dc084420d81a6 0xe5433640b781ba 0xbb617683c48e3f 0x1c8e18e8385078d) (w 0x1b8215fc585057d 0x1d1616d83990736 0x12b20b2c2db02c9 0xb6c21344ad85b6)))) (q (q (q (w 0x12ee16d84ba884f 0x1082259c2db0965 0xb6c285442185b6 0xb9e16d82e68a17) (w 0x10ea283c2db0a0d 0xb6c221443b85b6 0x65e16d81968887 0x1a2a4c2db0a91)) (q (w 0xb6c370400785b6 0x1b9e16d86e68dc3 0x1f9a2b8c2db0ae1 0xb6c40147e785b6) (w 0x200e16d88288fef 0x13ba1e7c2db079d 0xd3c33642db85b6 0xd6c2fb44ef8bfe))) (q (q (w 0xf4a277c4ef069a 0x17d2411c6e10506 0x1982414c65506aa 0x4ea2fec5fd06b6) (w 0x142a41bc42109ea 0xa641f248398842 0x20a6277882887cb 0x113a41dc30f0d15)) (q (w 0x130c139483d861e 0x95c4188724907f 0x85a0b3c1670872 0xac0c648318296) (w 0x15a41bc402b831e 0xa7c1f94841888a 0xe3c2a6484382ea 0x34411148458726)))))) (q (q (q (q (q (w 0x11bc32f4847840a 0x21261c183c48cbf 0x2062425c14b0311 0x1dbc1fa4819853e) (w 0x197e32f8686909b 0x1aba343c1630e49 0x213e35c86af88fe 0x1b82428c42d0a39)) (q (w 0x3740844853883a 0x9540d8803c90ab 0x1b8c10286870426 0xf5427b86e50d46) (w 0xf340a584f90b0a 0x146427e85b6807b 0x216601e818290af 0x84a42dc15b0451))) (q (q (w 0x52c10281890df6 0x2176068833e8df7 0xcea42fc32b09d5 0x124098486181a6) (w 0x6b40d883d490c7 0x1ae434b868e835b 0xbc09048658d36 0x52c42c402f8246)) (q (w 0x205c40f485982c6 0x1e1e14a8786903f 0x1e1a3f6c2530fd9 0x1b823c3c69b0dca) (w 0x108427a48678862 0x16e614a85b890d3 0x1644347846307ad 0xe5441985d70e06)))) (q (q (q (w 0x21b618782a290d7 0x14ea437c0c10211 0x1ba229dc6b30d6a 0x16441eb46b38e0e) (w 0x1ba435985d708c6 0x84a1ebc295085a 0x1cfc39a46b38296 0x1c1e02481b48d6b)) (q (w 0x141a39fc05d0ae1 0xe5442e48718ae2 0x21ce103821290bb 0x21d61cb8437092d) (w 0x21de1d1834b0785 0x166241cc1a51071 0x3ac3be45998876 0x12be0b184ae8efb))) (q (q (w 0xed243cc0670565 0x584259487b861e 0xd9c246487d8a0e 0xdd4183487f8902) (w 0x12ea1dbc3b70772 0x12ca440c0cb019e 0x8fc247488380b6 0x221e37088858906)) (q (w 0x112a444c47f0dd1 0x13c2445c44f0356 0xcba446c13b0886 0x11741f1402d805a) (w 0x224621686e9111f 0x90e21d852d0485 0x12ca296c1630f0d 0x71c1f1489381aa))))) (q (q (q (q (w 0x6c422848958386 0x6240de816c8363 0x1840c44897830a 0x226e22586829133) (w 0x12ea44ec1170255 0xc244fc2b9052e 0x141a018c0bf0496 0x5040d040bf9042)) (q (w 0x8ac116825b04be 0x102c2da48218cbe 0x121415c48a1881a 0x127424d82e3090b) (w 0x2296130826c9147 0x9543ab48a78c22 0x8140a281388eaf 0x22c02741398296))) (q (q (w 0x121c118849a809f 0xa5425c813c9153 0x77428348ab8522 0x8fc43948ad83be) (w 0x22be230848c90e7 0x35a01cc0390561 0x197c0d040d781a6 0x1b0632f86c08343)) (q (w 0xb5a3a1c65f0e85 0x197c26142d78cbe 0x1e3e32f878e8987 0x1e6a3cac65f0f29) (w 0x197c006479b8cbe 0x155632f8554801b 0x4a2b7c65f0add 0x197c00b40138cbe)))) (q (q (q (w 0x1f4e32f87d2802f 0x1cba123c65f048d 0x197c122472f8cbe 0x1b5e32f86d6848b) (w 0x20fa3afc65f0ebd 0xb1c155465f8cbe 0x16d610585b4907f 0x22c606a82970679)) (q (w 0x89a2dac4830b69 0x14c15848b381e2 0x1b5e36b826a80a7 0x180a230c4610425) (w 0xf62301c0150016 0x24404f43d9882a 0x99c13281a0916b 0x1b5e08b86d6916f))) (q (q (w 0x113a45cc25b0341 0x70c09d48bb8862 0x35e10680d70277 0x9b413981f30d81) (w 0x22e612f88b8841b 0x84a45ec4350931 0x12a439741af835e 0x22dc21481a0917f)) (q (w 0x1b5e26186d68853 0x180a460c4350899 0x180e00881410b7a 0x230e01581590319) (w 0x1942462c1e70985 0x8aa075c0f101d6 0xbd41f940f1916e 0x231e0aa83ee85eb))))))) (q (q (q (q (q (q (w 0x5523adc75b089d 0x1af43c048c983aa 0x233603185ee9197 0x233e06c80df0ca1) (w 0x234618c831f0a55 0x14aa364c6c91015 0xa4440448d3874a 0x10b43c948d580f6)) (q (w 0x1d663ac84788f27 0x632427c84f0b85 0x23020f4c17103d2 0x106c42948c18d62) (w 0x7160e2849890a7 0x40a46bc1190a55 0x36400c47c78f8e 0x236e02b810091b3))) (q (q (w 0x48246ec42b07e1 0x16642074127824e 0x1a3c22e835e8b33 0xeea1afc3d7052a) (w 0x8ba18ac133062a 0xc741e5426784ce 0x11f61ff847c91bf 0x1d0a470c119023d)) (q (w 0xb5a462c20d118a 0x9cc12684c303aa 0x21120eac1fd04e2 0xac0ac42d789e6) (w 0x56614788dc8057 0x1cca422c8d70259 0x16a4225473384a6 0x10b41af48d780f6)))) (q (q (q (w 0x2376372801c86bf 0x1daa09cc1490271 0x2372471c161052e 0xf542c685830a02) (w 0x20ba46ec3cd0296 0x13cc456482f8266 0x132472c8970312 0x4e410b48e78856)) (q (w 0x23ae3ae810091d3 0x1862476c0950341 0xdcc01848ef914a 0x13f42c9801c8063) (w 0x2242478c14b0a4a 0x1ae444848f38bba 0x3840e448918dca 0x231e46383f291eb))) (q (q (w 0x14aa47bc14b0cf5 0x4840928119010e 0x43e26f810e810f 0x4c2090c15b02b1) (w 0x67437c4159916e 0x154081419d8e96 0x5b6434816c89bf 0x44a133c17904cd)) (q (w 0x10cc3c5411386d6 0x219a1b5c30500f6 0x514109442f885e 0x16602c81868f17) (w 0x2132433c0d511c5 0x25604b809503ae 0x22aa04bc0c10179 0x101c42940bd84f6))))) (q (q (q (q (w 0x9ee204842e83af 0x35a04ac1d10129 0xc1446a40d7800a 0x760a5801c83a3) (w 0x2f2217c2771145 0x1d2c21740bd8816 0xf8603383e08817 0x7637284fd0039)) (q (w 0x134a217c39f11a5 0x52410b474b8992 0x1b24232876a909b 0xc641e346c981a2) (w 0x21a621783c690a7 0x85a451c5af0a49 0x1efe10480cb0f7e 0xafa455c0cf0675))) (q (q (w 0xc641e142bf8dc6 0x1d6e3ad83b8916f 0x3c224ac3890929 0x31409240f18c06) (w 0x72c0d0460380fe 0xfc63b783f091a7 0x105c141830b05a1 0x444143850c85a3)) (q (w 0x1b642a6450d829e 0x235619d85490652 0x238e34d839500f6 0x85213ec2d304f9) (w 0x10ac1fa48f9840e 0x1ae419f86d1051e 0xcac41b43f58d36 0x48609086d091f7)))) (q (q (q (w 0x130247ec85d037e 0x95c47d44c18176 0x1a6c41581bf0676 0x23f247dc0d11026) (w 0xe54068869b0d72 0x1f1629487c491fb 0x95419d832b11d1 0x8940b08813072a)) (q (w 0xfc19f48ff840a 0xac4141889e9203 0x9e419c489f8566 0xb8c2d0427784ee) (w 0x9e619f86d10a92 0x5aa2d0c20d0c15 0x33c26f49038a72 0xcec0e3869689bf))) (q (q (w 0xb6a13cc2790da2 0x23ea16dc14b028a 0x1a6c06881bf1202 0x1a6c35c82788d2f) (w 0x204c10282da84f3 0x14e189805285b7 0xe6447dc3290675 0x218619588609203)) (q (w 0x241612b815d0e49 0x1f0a2ddc0d50b75 0x22e411547c385ce 0x242610286b2920f) (w 0x203200cc0b90031 0x9a2485c0ff0eba 0x1c02134c1990336 0x23fc415470188ce)))))) (q (q (q (q (q (w 0x134c37186a30d36 0x163c3a4482b89aa 0x1454158458f8f76 0x894231880e8a2b) (w 0x20ac1f0476b8ed6 0x1daa407c0d1072a 0x1cb2364c6c908ce 0x58c3dd476b8502)) (q (w 0xa5406886c88f77 0x1dc41f046c982c6 0x20ae40182228ee3 0xd7e1eb845f06bd) (w 0x41a1ebc1631121 0xa1c2b2406980d2 0x16c44048ff80be 0x243602d85589103))) (q (q (w 0x125e24b81c70511 0x235200cc0c30031 0x34c44948d58522 0x101c204889a9127) (w 0xaac010816a9137 0x2c425d40218562 0xa5422c490f8166 0x33c14d833e88b3)) (q (w 0x187e195861e8537 0x8ea44cc1e11131 0x235419f423b84b6 0x93c0db849484b7) (w 0xd7a0dbc0af0712 0x10ec2874495872a 0x42403788d88877 0x143e3fc8019021a)))) (q (q (q (w 0x1a0e341830f1135 0x19723fcc34b0681 0x12a41e348d588de 0x24462c286f891b3) (w 0xd2233cc46d0cf1 0x160430a491381ea 0x21f2334c63d0cd2 0xe9445b487d82ba)) (q (w 0x21f42b88224916f 0x245610280b10166 0x19c3a481bd0311 0x154441849178296) (w 0x24661d186188aa3 0x246e17580130369 0x12761cb84330939 0xd023c5c2410f15))) (q (q (w 0x1294397427f84fe 0x2476268860a8e5f 0x247213dc27b0895 0x130c13645c58b8a) (w 0x50400882f4923b 0xbd6165883e8283 0x2c00a846f0ca1 0x1f92005c6210022)) (q (w 0xbac0da4011871a 0x14760ed851c802b 0x10b435787ed0a6d 0x1cfc08247e58d72) (w 0xa4419f473f81fe 0x10ee21d81e28fdb 0x18fa41fc46f0581 0xdd43ed463f84aa))))) (q (q (q (q (w 0x161415081108fb7 0x14620a7c14f0dc6 0xf1200ec513003a 0x232c22642a185aa) (w 0xb5620a842d08fe 0x22aa1bdc37b0789 0xde421083290732 0x113628280b30162)) (q (w 0x16f2282c21107b1 0xd441a045bd81ea 0xa9615283d29157 0xa321e9c7fb0dc1) (w 0x74e1f983ed03a6 0x81c45680551105 0x20c439481850412 0x164c47940558296))) (q (q (w 0x130a394c5250a52 0x11742a847fb8122 0x52c1928479115e 0x5342304325882a) (w 0x1b82230c36f0482 0x20fc32845519182 0x220e1ce8816907f 0x16d2457c45f0679)) (q (w 0x2c421348cb8652 0x1aa428f86b291e7 0xb5c430451f8dc6 0x52c3df40d781ae) (w 0x1ac37742d78162 0x6263b381888ddf 0xc243dfc3770775 0x1dce0b1877290c3)))) (q (q (q (w 0x1dc248fc4150435 0xbc404f4771840a 0x7b426142f1814a 0xe4c18180029243) (w 0x5a43a581028007 0xbe41a0416980ae 0xec08143ed87da 0x1d9c3a4474b80ae)) (q (w 0xdfc006476780ce 0xa743794923870e 0xe061c088de8de7 0x5aa492c23f10f9) (w 0x128c1e04927858a 0x743594929862e 0xd6c084401d840a 0xee434887789257))) (q (q (w 0xb543d78850925b 0x94c427848e85ab 0x76c1398271047a 0xb5623f841505aa) (w 0x7c2319c46f0c65 0x3b413f41f18642 0xb9213fc34501e6 0x1f92172c5290b22)) (q (w 0x1e921f3c3e702b6 0xbdc38347a581ea 0x114c0f781568e0f 0x161c15286c282af) (w 0xf342e185c90dca 0x114e35583b4854b 0x116a355c4c304dd 0xb942eb415782ae))))))))) (q (q (q (q (q (q (q (q (w 0x18d2172c4990bba 0x66446146338c66 0x14ee29d86948c6b 0x130a3d7c119025d) (w 0x1f963a1879503de 0x2172427c1df08a1 0x34429d48518522 0x10ac366485d872a)) (q (w 0x1e3c49085549187 0x17402b84b28aab 0x248607a812c8f1f 0x24be13587fb025d) (w 0x126a010c5030041 0xc0c1da4497892e 0xa7c1a3449b872e 0x24ce077822c9263))) (q (q (w 0x1c3a016c0c30059 0xd1c1a2828f071a 0x1c861bf8720926b 0x171a470c37f11c1) (w 0x22c05045c78266 0x15bc2618750926f 0x8e446941ed83da 0x161435487a28473)) (q (w 0x1e8e05988f28ea3 0xd1a469c0e30215 0x2272179c2f30f3e 0x4aa12ec56f04ba) (w 0x45c11780998132 0xd1e3b18100845f 0x892034c0df00d1 0xaaa2b7c2230276)))) (q (q (q (w 0x1ec16f840f050e 0x12ca155c4090972 0x1b8415582df0072 0xcfc19c83290656) (w 0x141c3a2859d0d9a 0x1ae434d850b05ce 0x1a540e386cc8073 0xaae1d187a4838f)) (q (w 0x1fd214ec29d07d9 0x98449040e581ca 0xce620487c285bf 0x1522001c2910005) (w 0x3340b443ed84ee 0x96e13b825a82d3 0x8ea13bc2e11005 0x20fa08dc4c30236))) (q (q (w 0x46408a823b801a 0xae41cc849685c3 0x1242207c4850b4e 0x60a242c48106ce) (w 0x8c411141838e56 0x20409142338466 0x98c36084c30247 0x211c13b833a8a93)) (q (w 0x344351869b1016 0xe8c15083c884ef 0x167648d88aa8543 0xabe1588927055d) (w 0x402158c39f06f5 0xdee03188070ec2 0x1342395c4d10c35 0x31c39544d181c2))))) (q (q (q (q (w 0xdc608c83708e57 0x12ea2f8c1330be1 0x19c25a47618292 0x3fc4408104896b) (w 0xae418387be8ec7 0xc1e1db8393071e 0xf8a1dbc395038d 0x1ed21f1c43102be)) (q (w 0x1dd411144318522 0xcba111c6a30d36 0x2040fc47758516 0xed4164848c83f3) (w 0x93c3ca42c986ee 0x1e7e20e884e8f2b 0x60a3d2c0cd11b5 0x60e0ae85290a02))) (q (q (w 0x1eaa166c2cb0599 0x10fc3ce47b586ee 0x82c12a82368f3b 0x1a6c12d420b890e) (w 0x7b445a42378b0a 0x11bc33d44878986 0x1e0e1bf87828f7f 0x1f0e08e87f30985)) (q (w 0x130a3dfc7bf0cb1 0x24c441f426384c6 0x1ba63c986e88fe7 0x20fa3c9c0610dcd) (w 0x1e4a3fac0c50176 0x101c0d589050442 0xf4478801d030a 0x58c0a588dd10b2)))) (q (q (q (w 0x1e2c28b882c807b 0xdc61cf83708357 0xdcc245876b065d 0x7260e4891c873f) (w 0xbee09682fb0255 0x20fa3b5c20910bd 0x9aa077c0f701de 0x98407080f103ee)) (q (w 0x5dc04681d881ef 0x1f4c26187a6811b 0x110c3b6417783de 0xa3417e84c483df) (w 0x84a146c19905de 0x175c26387030e02 0x17d2177c8330bba 0x23241f747018b8a))) (q (q (w 0x5cc1ff82290a6a 0x180c260883e8a6b 0x5c401581e88edb 0x1bbc3b6824d0986) (w 0x7a61ff800b03f6 0x159229ac535039d 0xa1c059814f0a7e 0x152c44c414f80ba)) (q (w 0x2bc1cf454b83c2 0x52c2c2821b057e 0x239401f874e873f 0x19c27c853f0e92) (w 0xe2c37046ef8296 0x1e9e23886328f27 0x20ca405c0f31261 0x11bc38048598db6)))))) (q (q (q (q (q (w 0x1344308485f839e 0x130c45344d18bf2 0x17e600584a70f12 0x178c2a5c3130a95) (w 0x52c253855508de 0x217c2fc84150016 0x18a22fcc46d039e 0x14d42fc878988de)) (q (w 0x19822fcc77f0f4e 0x17e62fc885f88de 0x1fca12fc25f0f41 0x10c444f40ef81de) (w 0x1e3c001854c8f43 0x145207ec0b101fa 0x24d4063892d0022 0x11bc305401180ce))) (q (q (w 0x16060e785810fe7 0x2fa23bc4770c65 0x1d9c0c481bd007e 0x52c18780670a2a) (w 0x62623687be817f 0x1cf437c87db0f41 0x13e427f85850d52 0x33c21084f5112e)) (q (w 0x132065c0670196 0x15541cf828d08f6 0x1794377890703ea 0x31c06586690caa) (w 0x16040e7800b07ba 0xc3c236848904ea 0x52c20a854f029e 0x32e42f8533047e)))) (q (q (q (w 0x1604067c46f0ca9 0x1e8434e825a837b 0xafc1d887db0162 0x2fc2c286a90436) (w 0x19c187814b0dde 0x8fc1208415029e 0x1a6437c40bf8a66 0x32c0de80bf1136)) (q (w 0x11b41ee848904ea 0x2fe42f830f0296 0x1d3c058803f02d9 0x40448b874911fe) (w 0x162c26e85010e7a 0x13da065c0670b1a 0x1e8c278889711c6 0x19c0a5874f052e))) (q (q (w 0x5b605980cb0d12 0x2cc0b688e30a79 0x152065c0cb0d12 0x136437184fd10b6) (w 0x984065810109aa 0x1b7c13a86890c36 0x32e033830f07ba 0x1d3c103803f11c9)) (q (w 0x13f42a1821700aa 0x40426a84d90dc6 0x127c0db80670296 0x19a432486550cde) (w 0x2fc0e783dd0196 0x11b442f85810312 0x15436f872a80ab 0x1560c480bf039e))))) (q (q (q (q (w 0x10c06d806f107d 0x3041ad892b021a 0x10c3d884508087 0x1054299839f0b56) (w 0x17dc414846b0cde 0x10cc46b40438e02 0x142c1bb83750972 0xc3c23f838b0d5a)) (q (w 0x90411f845500df 0x186c30a84150a66 0x67403740bf9026 0x14cc120823f072a) (w 0x32e0a58813082a 0x98406581b30c01 0x1c040218473017e 0x9844594043861e))) (q (q (w 0x160402a8042817f 0x15426881cf10be 0x14d43c481cf08da 0x11bc32b40438f4e) (w 0x10e2fc804300ab 0x504021872f039d 0x10e2c0804307f6 0x23ea065c4a708f9)) (q (w 0x79c0c640db871e 0x20441ec416d82e2 0x1d620c4c14b1062 0x63620a85850d52) (w 0x1a6c2a180d7113d 0x134c26c82830d46 0xc3f781030f8e 0x16a206bc0d11026)))) (q (q (q (w 0x1fda0cec5ab046e 0x221421d41b38fda 0x156c2c286a9034a 0x114422581c10366) (w 0x67620a814f033a 0x13d407f86a50add 0x81440984b901fa 0x3f602b80d10006)) (q (w 0x3600689230ee9 0x6961ba848108a5 0x21620dbc36f110d 0x6f620a830f11ce) (w 0x129442f846d0cb2 0x195c32a8621118a 0x19942fa83ff102a 0x21520e7c60b08d6))) (q (q (w 0x1bfc42182c1012e 0x17d40e783ff06aa 0xfac31a409788de 0x5560e98155039a) (w 0x14411e85d31095 0x1404263810d0d66 0xf640c4858d015e 0x39c41f41898296)) (q (w 0x15440a873081cf 0x9cc129851c839b 0x73e299823d04da 0x1d1444982530a75) (w 0x90411f850704da 0x73c2998435047a 0xa0c143865d1026 0x18cc10286290312))))))) (q (q (q (q (q (q (w 0x11bc021835d08e2 0xe1440d41d3894e 0x72c41282030472 0x9b4139836504d2) (w 0x8f4120823f0dc2 0x73c29984350866 0x74c32a83530de6 0x18cc10281890506)) (q (w 0x1974314865908e2 0x874409835d08de 0xfec00583f70086 0x15404b8731094e) (w 0x1dfc0e683fb10be 0x6b60d688228313 0x1ba073c0e70689 0x904492406f872a))) (q (q (w 0x73610981cb9026 0x39e07380dd0689 0x18ca0e7c7690a65 0x185c30281cf0eee) (w 0x173c313885e839f 0x18cc1028215098e 0x42411e80af0496 0x10c0e780e304d6)) (q (w 0x73e1aa87e9012e 0x814418886f0c51 0x74e34a85dd098e 0x18cc05b880b107d) (w 0x39c057838d03a6 0x2de07180290212 0xd5404b82530fe6 0x1aa40db41d38086)))) (q (q (q (w 0x1024219837506ee 0x17443d586d30b56 0x80e20a847f08a2 0x80a05cc0b9107d) (w 0x80e08481db061e 0x80c330880b0031 0x42412b80e7071a 0x1fcc07180b70052)) (q (w 0x25c40981d3039e 0x62402183550fd2 0xa405c81088033 0x184405bc0e31016) (w 0xd5423680190cb2 0xd6c32a80198efe 0x5043f2860a8173 0xd6c00c83fb094a))) (q (q (w 0xe543ec40e78bfa 0x25c0188659082a 0x39c187835b0172 0x1ba0e7c1890efe) (w 0x14cc120823f082a 0x624409865d0c52 0x2e4037c77f012e 0x73c31980e706b6)) (q (w 0x2e6236835b0cb2 0x25c018806f0c65 0xc3c1ca86ad08da 0x1dfc0c4841508fe) (w 0xc600c80cf08de 0x11b4018846f0cb1 0xdcc2b982a28063 0x1dc00d802d04f2))))) (q (q (q (q (w 0x31c06f810d0622 0x143c43780c10bda 0x19ac33083950c2e 0x6405c87e90062) (w 0x62404b881307ba 0x16bc473844a8033 0x6439840318a4a 0x5c009823a8033)) (q (w 0x47c03f83268027 0x16da004c00905c2 0x213a00bc1df028e 0x1ab200bc0170e2e) (w 0x1be1c783750902 0xe4c148869f0861 0x15643ae811080ef 0x1d9a02ec0b300ba))) (q (q (w 0x89204bc0cd02c2 0x1b8c351883101f6 0x8143a484f909ee 0xa0c2a640b980ce) (w 0x127447f88790966 0x146435c85430afa 0x3ec10f88310a26 0xc3c10288130192)) (q (w 0x23ac41840df8172 0x16e059805b01cf 0x51e39682c508a1 0x14a426381cd0449) (w 0x10cc4014189840a 0x73e14e8154839b 0x15ba0e9c4a50fc9 0x39a101c4dd0fc6)))) (q (q (q (w 0x37c05880e780ce 0x4405c81610396 0xc3c32e86290a66 0x6402187a7040a) (w 0x37e3f486608023 0x1e9c20a814f0021 0x11bc32c80df0032 0x73c02640118efe)) (q (w 0x83c00883ff0fd2 0x1b5c09740118f4e 0x177424c82530c16 0xd2206fc47f0a52) (w 0x56c06f8225018e 0xbe417e844107e6 0x83c07c815507d2 0x10ac00583ad040a))) (q (q (w 0xae015816c81bf 0x1e9c00c80df0085 0xffc008846f0efe 0x5c40f3802a81bf) (w 0x37c026402b8332 0x7f432f404d87fe 0x2c015804d094a 0x1363d3820f07fe)) (q (w 0x37e305862103a5 0x4be41786910629 0x141c48a857101cd 0x1e6c23d8031120a) (w 0x5c11e823f0bc6 0xc3c299814f0a9e 0x18a433084150296 0x37c005865d0cb2)))))) (q (q (q (q (q (w 0x10c30582051026 0x1dfc02680190f4e 0x46236801108de 0x1bcc41282a10c15) (w 0x129c1a8879708de 0x46067801100aa 0xc624785171019 0x95c21a86db1179)) (q (w 0x134c01f84c8809b 0x33402b81030a2a 0x11440e0850a807f 0x16bc23088850896) (w 0x148429286e30d52 0x3f406b4055882a 0x3443f7820500ba 0x44204885881af))) (q (q (w 0x1cd40c6857481fb 0x35a0a7c3770506 0x1e9c02183dd01fa 0x53c18784150022) (w 0xccc45040d78032 0x145411f84d310fa 0x1d9c3bc892d05ae 0x35c0338533002e)) (q (w 0x10540688813061e 0x10c102801100ba 0x135200bc0190f4e 0x90411f887d1222) (w 0x14cc3b382d70206 0x34440980670296 0x185206bc20500ba 0x3f611e84a7041a)))) (q (q (q (w 0x1374112874b106d 0xc42e780b10a52 0x19d431780fd0c46 0x204c1ee840d032a) (w 0x10c068846b040a 0x3f600c80110f4e 0x148402a82a90ea1 0x1e8c21084f10ade)) (q (w 0x204c08180ff00ae 0x53e102805d082a 0xa0c22f848104ed 0x1aa43a884610f02) (w 0x204c26a84d30dc6 0x2c40a74155882a 0x35c068815501fe 0x8940e1888c829f))) (q (q (w 0x1a9c07f84d30d46 0x1610280050162 0x22bc36c8305036d 0x20dc14b88b1007e) (w 0x89412d81c310fe 0x1aa4351869b108e 0x204c26a84d30b0a 0x81402e841501a2)) (q (w 0x16143cc403f81ae 0x13c42b7852100aa 0x15c10887a30842 0x1401f810301fe) (w 0x3f40a78241047e 0xf7402e801701ae 0x4406882051026 0x1e9c00580430032))))) (q (q (q (q (w 0xe543634017882a 0x6402183ff11fa 0x5c18786930022 0x32e1ab80ca807f) (w 0x11b406bc6710cb2 0xfe00b803f0f12 0xfb419581130155 0x13843b8814905b6)) (q (w 0x204c283850b122a 0x1a8c112815d0d36 0xde2055c20501a2 0x15ac09e83071196) (w 0x2c425984210976 0x242c0a484910836 0x8fc4398483110a 0x1e2c2dd88d50156))) (q (q (w 0x1b8c35486a30afe 0x40c26a84d309ba 0xf7400b803f00ce 0x4406882051026) (w 0x5e3d380430032 0xca42b282911081 0x14e42da816b055e 0x2c421084ad027a)) (q (w 0x20340a484910836 0x8fc4398483110a 0x150c3c585bb0156 0x136437186a90d46) (w 0x81440984d509a6 0x954423403f80ce 0x111448140fd8d46 0x1de03b83750aca)))) (q (q (q (w 0x108419d813d08d1 0xde414b8329090a 0x124429c8569055e 0x1d04224818681ff) (w 0x3fc256829702c2 0x2214248841b00ee 0x3f42e184f70a7a 0x814409823f0906)) (q (w 0x2cc05880d100ce 0xaba03bc03f07c2 0x22b428184b3052e 0x21f427b853d030e) (w 0x2ae03388130156 0x77c0a288570f15 0x2cc05880aa81fb 0x3f401f807707c2))) (q (q (w 0x10c1ee8679040a 0xfe3d380110032 0xdd4370870310a1 0xb2412a85d706de) (w 0x20cc2e18573076a 0x23f41ca885d04ae 0x10ac187881308fe 0x1e9c33c83f71002)) (q (w 0x1de00c80110086 0x217426182530ea5 0x18b42f483ff0056 0x1e9c107813300ee) (w 0x4400b800b0086 0x18b203bc03f0032 0x11b403b803f01ae 0x154141844c807f)))))))) (q (q (q (q (q (q (q (w 0x18c18988070202 0x192c1b981e90bce 0x1aa42a184db0ac2 0x89429085250a4e) (w 0xac463860f02b6 0x81410788130cea 0x111c02180d10f4e 0xfc1e880190022)) (q (w 0x2ae0de801080ef 0x168203bc0770cad 0x83c253802b0986 0xfc1e8800b0f4e) (w 0x2ac03b80cb00ee 0x672015c789007e 0xd5c314407786ee 0xb4c00940ab87fe))) (q (q (w 0xac41e582ed065e 0x32e05786290706 0xdec26982870d2d 0x4c18f85df068e) (w 0xac41e582ed071a 0x18a406883831092 0x129c05586050196 0x64008804307ba)) (q (w 0x2ae01583ff007e 0x11fc1ca80770d59 0x4cc20a830f00de 0xffc31780ab0c56) (w 0x10c06888130056 0x6400880170f4e 0xde416c402b807e 0x16242d585cb0d06)))) (q (q (q (w 0xad415b86f90b0a 0x2c4259887d0ad6 0x16c073823f02c2 0x52c29980b901fa) (w 0x814409803f0056 0x10c00c801101a2 0x5e00b87a7088e 0x124c0e580b90ecd)) (q (w 0x12cc148854d06ce 0x11742318867067a 0x96c39683d50506 0x6242b1858d0b9e) (w 0x39c02d814b0162 0x3441028813082a 0x11ac00b87848033 0x10ac16e83f0802f))) (q (q (w 0x9040d7848e8057 0xcc40a081d2807f 0x5c42f40118022 0xfec42f40118022) (w 0x463f980170022 0x5e30883a30ccd 0x422021c4bd1111 0x8041be405b81c6)) (q (w 0x27c022801480df 0x1163838081098a 0xd0203bc9230c05 0xe84494409f82f6) (w 0x10d4358844e8157 0x131409485488197 0xaca06bc6c103ea 0x4fa073c2cd0616))))) (q (q (q (q (w 0x4432d40fd841e 0x51410c40ff8cc6 0x166c48b86e08227 0x4f603386b48253) (w 0x814112890510e1 0x506059884c827f 0x5143928255027d 0x13f409fc4af0292)) (q (w 0x53e28985190d46 0x16643e80590841 0x1a6c0df8121067d 0xc342df41218d72) (w 0x1e520aac19b0bde 0x33c336416d8942 0xb942c9888e819f 0x100c0ea417b8a4a))) (q (q (w 0x58c0bd8686830f 0x11941f183ce82f7 0x86410a81450292 0x6560ee88ba831b) (w 0x1b420cdc5f10c01 0x243a0cec69b0d72 0x1b420d7c76309be 0x6f635c869b072a)) (q (w 0x142419d80d104b1 0x6fe362840f0652 0x1f7a0e0c73b0d6d 0x1e2431841c3870e) (w 0x1bdc44181b4839f 0x6d600882bd06a2 0x214a0eac89507a5 0x1ffc33641e9874a)))) (q (q (q (w 0x204c02c850a83eb 0x1ae40e2872480b3 0xf920e2c2570d46 0x8240a4818d02ca) (w 0x85410c8465040e 0x26617d809882cb 0x73a0c6c6db0931 0x1ea441e41918322)) (q (w 0x1b441f420d8cc2 0x1f2c2d8420f8052 0x1ea443580fe8427 0x1b603681ce8437) (w 0x38c469800f041d 0x234a007c3550022 0xd5400880e305e6 0x1224005818681c7))) (q (q (w 0x61e33084a50efe 0x14040c186e700b1 0x34c02f8065047e 0x1c4c2c7801d0b2e) (w 0x52c0b182050f76 0x182a00ec8dd083e 0x73a02cc0cf01c6 0x11dc1e88187003a)) (q (w 0x18dc07f865d0efe 0x763bd80590b8a 0x11b432c877f05aa 0x3c305405981fe) (w 0x111c008821b019e 0x7420a88dd039e 0x196423b85c50c6e 0x129c32b80ff08da)))))) (q (q (q (q (q (w 0x3e237877f00b2 0x1aba00ec1f70371 0x1ae4442836f03aa 0x16ac2d486a90dca) (w 0x1afc225837706ea 0xc3c23f8415079a 0xddc35f4059885a 0x1f1435b40cf8836)) (q (w 0x3fe0cf811a81c7 0x1ba006c0c50019 0x101c2cc406f8642 0x60e20486c48237) (w 0x8ba0c3c2630f85 0x52416d419f84ca 0x51e20b81468373 0x73a0eac403039d))) (q (q (w 0x79c0e741f383e6 0x7de0fd81ce83cf 0x73a0fdc1fd039d 0xfe40e741fd8802) (w 0x86e1fe81ce841f 0x73a0ffc1ff039d 0x1d40e741eb83d6 0x1ce03981ce80eb)) (q (w 0x73a038c071039d 0x5bc0e7406b80d6 0x5c60b881ce82df 0x73a0bac175039d) (w 0x54c0e7417382e6 0x63e0c781ce82a7 0x3f20bec17f02f9 0x5fc03c40fd82fe)))) (q (q (q (w 0x16064800480f3 0x20e20bfc17307e5 0x245c42588730076 0xee033814b0dfa) (w 0x130a0e7c173044d 0x1824113826b02de 0x5be10e80f504c2 0xba2117c1fb04e1)) (q (w 0x85a0eac4a503aa 0x7e0598101003e 0xe5c1d780cb0dc1 0x1b0a065c47f06ee) (w 0x3c2fd4237886e 0x247c34642398022 0x8ee1b986630712 0x58405380010965))) (q (q (w 0x884119857d0f9e 0x10cc12182311152 0x20f40a389050832 0x1f404e87d108a2) (w 0x20c4057823b024a 0x1a8c35c84cd0b66 0x140411e86e30b0a 0x1bec27c84f709fe)) (q (w 0x193c34281e11096 0x52c1888065040a 0x176c2ca86e88003 0x2761a880aa80fb) (w 0x22e43b7804b0455 0x7f422d404b82fe 0x1572053c1fb0952 0x1902055c5ef119a))))) (q (q (q (q (w 0x108c0534147844e 0x7b449b40a7863a 0x29402080a082c3 0x88606280ea8083) (w 0x8ae3be8161107d 0x189c118c4750cf5 0xfd4063822c8467 0xd64437422d82e6)) (q (w 0x85401181508477 0x110c11f820710e6 0x2d441f402389da 0x3a4124802901ca) (w 0x2c410482168053 0x3961098686816b 0x45408b88ed107d 0x63a074c12d0262))) (q (q (w 0x23e20a8c1730436 0x1d8415c4209847e 0x84e0eb841b10e6 0x1f82121c50302d5) (w 0x5341ea424980d6 0x90420f86ed083e 0x92e1ca829a829b 0x242212dc1fb0c39)) (q (w 0x1b243214265898e 0x5043fb42698d02 0x9c634784670652 0x9ce15883a50025) (w 0x10fc0bc809503b1 0x256130800b0d56 0x1b60368073107d 0x4a039c1a70361)))) (q (q (q (w 0x1040518083011e 0xc7c18c80128083 0x4a020c041011f 0x122c13d41a78126) (w 0x63a0d8c37506ee 0x63e10d81eb02e2 0x5d403580f3009d 0xa5c029404f853e)) (q (w 0x11e023817c80a7 0x1e2a00ec0810039 0x8fc32340f3840a 0x19c218827082eb) (w 0x7ae038883e82fb 0x45441f427580d6 0x20c0358071023e 0x9de0ff881d070e))) (q (q (w 0x59213dc0b50075 0x824187879f0362 0x6c6250825a82cb 0x28e40e81a70145) (w 0x5b203ac07503fe 0xc6c009416d8016 0x28e0ff881d0146 0x5620d3c3650961)) (q (w 0xc6c04981f90752 0x91a0acc00b01ea 0x1acc08d41ff8016 0x77441e411b8f16) (w 0x9840e44247886a 0x1d42f741c981ea 0x2da03ac3010622 0x2de19885ff09de))))))) (q (q (q (q (q (q (w 0x84a12dc05d0ae1 0x1bf411842138162 0x41405880070e96 0x1c5426b890d0ef2) (w 0xa36033864f0662 0x20fa132c2650b19 0x9d4178804100fe 0x29404180128083)) (q (w 0x10613a88d10082 0xea052c00b0e5d 0x140426385850d52 0x15fc2ba80b30162) (w 0xc443f587d7125a 0x53e0b1814e8077 0x1f206fc46f01bd 0x10b40c6407d8a8a))) (q (q (w 0x51438c8790831b 0x58c0bd880303be 0x2c0e44145885a 0x58c341813e8393) (w 0x75c32e8144827f 0x5ec12b825506ee 0x84c0b24145885a 0x20141498299048e)) (q (w 0x1f426385910b5e 0x175c2ec830f00ce 0x1bac1ba88890bba 0x874334866508fe) (w 0x11c098407d8662 0x98407a82270f6e 0x196a023c38d0c16 0x11e008804700fa)))) (q (q (q (w 0x3cc0a0865d0fcd 0x144c3b980c90cca 0x58c10283d70e52 0x10b40bd825704aa) (w 0xe5c0a2866480fb 0x204c31b807d0722 0x11e008865b008e 0x76c0fb819b0eb5)) (q (w 0x10b4187861b02de 0x182a03ec0110cb6 0x4410681db02de 0x1f444485d90b5e) (w 0x1f633080110cb6 0x5bc3db81f30851 0x1f41c6860b01ea 0x78c106407d8016))) (q (q (w 0xf44011851109f6 0x1774263865d0022 0x176c2bd85d90b5e 0x22242ea86a906de) (w 0x16432c402388fe 0x11fc0b3865d0046 0x4432d86610cca 0x8e2fa86371026)) (q (w 0x203410482410dc1 0x18fc44580ca81e7 0x144c28c86b90b5e 0x10b40b4890f01e6) (w 0x59c1d883af040a 0xe441bb82b908fe 0x199432e80cb872e 0x1f440986370046))))) (q (q (q (q (w 0x198432d85f5008e 0x90408940238022 0x11bc0118656808f 0x5aa011c0df08d6) (w 0x224433f4027804e 0x1b7203ec15b02e6 0x98c09641138046 0x173a096c1150982)) (q (w 0x1340db85710406 0x19ec20a805500ba 0xdd410280cb08ea 0xec41d7868b08fe) (w 0x1f3427a87cf072e 0x198c342864f06ee 0x1540e4864080ab 0x73434a40558c32))) (q (q (w 0x1aa435c836f0d9a 0x32e23f85750ae6 0x230a0a2c4750cc5 0x5c42e181d90d72) (w 0x130c13186270122 0x7dc027876d047a 0x16433f41658016 0x17bc0a2867b02ca)) (q (w 0xdcc30c80cb09f6 0xdd41bb864f0d0a 0x18620b2c68b0cc6 0x1540b286410392) (w 0x3b409640558d1a 0x433d40ed8016 0x1a2c12285ef08ea 0x18642ff84ab00aa)))) (q (q (q (w 0x8c33b81130cc6 0x105433d40018016 0x16b41238475036e 0xe5c000828d0b92) (w 0xddc32786850762 0x1a3423f866306ea 0x44c25580550d16 0x601186770bfe)) (q (w 0x13ec096c2450bdd 0x193c34280cb0c32 0x9720b2c00b0bfe 0x17bc137876d0116) (w 0x52c299854f047a 0x3d40a2867b082a 0x1a2c331837304c2 0x59432086190016))) (q (q (w 0x1a341ba83770002 0x44c25580550d16 0x601186770bfe 0x3cc28d84db0e7d) (w 0x2c3f24055921e 0x1a9c120880281e7 0xfc41541659216 0x134c37186a90d46)) (q (w 0x2c43c7810309aa 0x11fc02e857102ca 0x11d433d8165840a 0x1f3c30c816f0c82) (w 0x193c34283b1072e 0x5ee331837506ee 0x66e18184cb10e9 0x66c15c80550a99)))))) (q (q (q (q (q (w 0x81423f816902ce 0x5960b2854c80ab 0x1e3c081c5710205 0xfc3ab80050a0e) (w 0x131c35486b9038a 0x15fc2ba857309ba 0x1540b283030772 0x156102847f00ba)) (q (w 0x180c03f8071090d 0x61c08f405d8016 0x2c05d81150982 0x1b041d387ae823f) (w 0x1ac0aa806f0146 0x193408f883f0116 0x15409985ef00ba 0x1a1430c84750cf6))) (q (q (w 0x20d202ac00b0c9e 0x48a035c5ef119a 0x5bc30c4123849a 0x19dc33180550c82) (w 0x7ec0bd81fb0d1a 0x1a341ba837706e6 0x6c13d40558cee 0x20fc28084c70b0a)) (q (w 0x145402485470a7e 0x172414781310e82 0xa34489826101ea 0x1a1403381650c82) (w 0x19ec0a586190c9e 0xe5c30c80ed08ea 0xdcc1c683af0762 0x126331837506ee)))) (q (q (q (w 0x582076c8631225 0x55600583210106 0xc0c49687d50e1d 0x1e720b0c06702ca) (w 0x56c30184c304c6 0x58409980b90bde 0x193c342803d0cfe 0x5dc23a867b088e)) (q (w 0x130a0b0c00b018a 0x14ac042812504ce 0x4c408c870705ee 0x98407a891305be) (w 0x2c06281610c82 0x190413080ec82c3 0x20fc40c867f007a 0x19ec22381610c9a))) (q (q (w 0xdd4331804908ea 0x1e201ec37306ee 0x93407e803503e2 0x21414581250986) (w 0xea01ac00b018a 0x17bc01dc0610266 0xe9c01a883f02aa 0x19ec3278685007a)) (q (w 0x402a804908ea 0x17fc089868d0cc6 0x601183730cee 0x198c00080bb0159) (w 0x601186190046 0x5ac01380b3042d 0x14403788cc8047 0x11844428196804f))))) (q (q (q (q (w 0x16cc2d584c70d52 0xde4219856d0896 0x9fa01ac4151082 0x201433f86f3001a) (w 0x2c1a5836506ce 0x31404f8008807b 0x9fc004c34b0786 0x13401e80350586)) (q (w 0x1a141d682ab0c82 0xf0c180847f0c9e 0x1a3420a83730696 0xd6005868b0dbe) (w 0x54019825f0985 0x194c3fc8817018a 0x56005834b0786 0x11d433d80350c31))) (q (q (w 0xd600086631232 0x35c13587fb0141 0x22fa01ec00b03da 0x3cc30c40498016) (w 0x401a80558952 0xf04175881e806b 0x1861a880111156 0x185c30982d50c21)) (q (w 0x1841d1846d0022 0xd4253846b0f0a 0x4a030c3730002 0xdcc04e81b511be) (w 0xd403084a306a2 0x1b7c34640018002 0x42406e806c806b 0x992030c001021a)))) (q (q (q (w 0x1be46e82510916 0x1bc33f80b70c31 0x11d4140867b00c2 0x304014832f0c82) (w 0xcc401a866309de 0x3c00080f906e6 0x1c417840018002 0x24c098864d00fe)) (q (w 0x7cc078402983ee 0x1864030c16f01ea 0x1aec0ba406f8c82 0x200c038c6e10d5e) (w 0x10c20e8391072e 0x441d80cf0d7e 0x1a2c0b3864f0d0a 0x40a03cc67f08fe))) (q (q (w 0x14283878f0ab2 0x8fc12084dd038a 0x1cd438d857f0ae6 0x20fa002c47f061e) (w 0x1fe02e864d023e 0x1632786850009 0xf7400281330259 0x4255861900f2)) (q (w 0x19dc34586dd0d1a 0x16037800b0bfe 0x203203cc61902da 0x96c353409d8dea) (w 0xdfc009409f840a 0xc443b240a1870e 0x1fa056c5ef119a 0x4c3d7837f0116)))))))))) (q (q (q (q (w 0x1fa014c3a70052 0x1fa05bc38702aa 0x10940a983db065a 0x19ec124834303fa) (w 0x27c0228081018e 0xa412986c10d4e 0x405680b7074e 0x11600581fb0c9e)) (q (w 0x4e009837f00fd 0x1b0404087c10492 0x4cc2f780b70052 0x198c00581fb008a) (w 0x19fc0b382410a0e 0x423f809d047e 0x17fc33b80050d0a 0xa2022c0790d1a))) (q (q (w 0x2dc0094029816e 0xbfc02786630027 0x17fc00080ad00ff 0x27e0228677000a) (w 0x27c099807f0bdd 0x1402285ff0cee 0x8fc1208506808b 0x1c6c18487ce80ff)) (q (w 0x5a4259807f0e6e 0x27e23f820502ce 0x7142e3857100fd 0xeec2bf857309ba) (w 0x2b623f83110e36 0x17bc17f804f0025 0x404f867f015a 0x14aa009c64f0d0a)))) (q (q (w 0x1b043c180810f82 0x17bc05b802904c6 0x2c433180130266 0x17fc02280af0166) (w 0x1a3400281fb0cee 0x1bc30c800b00f2 0x39c12188ac800b 0x1aa438486250b6e)) (q (w 0x15dc11f82110a02 0x1c6c059857f0aea 0x1a1409e87350ace 0x1862009c30f00ce) (w 0x11fc0098133025a 0x4239868d0956 0x17fc33b868b000a 0x9c6630016)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14429167669),(1,436896997912608790),(2,9150593985084169560104),(3,25994340335139282386731012),(4,4868335444997579847266427877974149),(5,163),(6,981903480318443653),(7,2039961),(8,2040039),(9,9150666047630238482485),(10,74961702850860256115466423),(11,1026944425064693846),(12,2535581006945598152869503780069401),(14,8892393596405767504017),(15,93097618525725993520513029),(16,14648192030184112226374),(17,802278236434727870831383691289),(19,1117025212496551945),(21,70126220897272134661693519),(22,8117540287059971874949),(23,120958896783493),(24,37783433354932895636430868),(25,990910679573037204),(26,2031740),(28,4605550354733372429246883586282656626857328684),(29,20771337619650505446244546585238380561),(30,990906277902295180),(31,114859316620756203868667949),(32,74961702832821663719104552),(33,37783101291041914310328400),(35,11363757328498583478292),(36,16175079607),(37,574474001590633498075817328680),(38,4501514520122020519983),(41,1477242806023102471),(42,16644972769),(44,309519165886922851918857912373),(45,972895727683575956),(46,8117526746573738909736),(48,118209782210600),(52,716156463324733575),(53,74958713915301082781974553),(54,84122438541352),(56,11419241678048235279801960143895568099223435329580),(57,1657386790648520749),(58,614091105309676970355007823912),(59,959379982945230981),(61,227056735150159),(62,124830741284521570839805992),(63,14610384314609596538926),(67,74961518311344329976963220),(68,3137889),(70,71938096854073946101915783),(71,123709689569425),(74,77380144826428969134194847),(75,30527406325830817098702855),(76,7010514936568910889104),(78,37783433282875301598502932),(80,14832804046),(81,8892312515667676954664),(82,16712081591),(83,1085493419378843688),(84,155037179535383),(85,12102181084233474818073),(86,170158797699034914337749224450761181765636),(90,1387137824704372755),(92,30527406325830817501421593),(94,3689794720588882346055),(95,100616455315591),(101,58654720895016358231792461351343284277),(103,4612194981816639815757),(107,8117504246168929165457),(109,1540284404982276118),(111,2040049),(113,4501428926438655303702),(114,31133455732201210788618281),(116,67102393526068135846920324),(117,1116993323573371012),(119,8523368657783106977924),(121,17181843615),(123,1085470876571525273),(127,120409074098350),(135,216057927393298),(136,11363649242107861958661),(141,419248647505930095806747381927993737068585),(144,124830151204843860328374294),(145,120957890150545),(147,8117427683325795033236),(148,27039029280733547775747421557626470067417999810585),(151,34155733486817281222803473),(156,51509734935509093791522631834990166022),(157,10847144917140509089798),(159,500947157696645568741332693378303065923609),(160,11363433067675876794373),(162,2031845),(163,1116997172333822006),(166,4612235513113841410093),(167,765078984612911344560489439257),(168,8892371075659052679208),(170,8892321548156638732423),(171,77380144848956866030076110),(172,8892299031259624235153),(178,170158797780159604619751045279875334406169),(179,549495783079452719),(182,16980517023),(184,127005338427432),(185,127005875298344),(186,1711436584052023349),(187,8892321532763677384852),(190,31243255239406099305667690236011009838287191089177),(191,1044962120432017448),(193,277332120254960645426268094510),(195,6973598930423086456973),(196,71947000835518941093781409164471451652),(197,1661854653530554376),(198,4501514520123564228670),(199,1085494515534463016),(200,1044931881580167208),(202,13577312601638340780073),(205,4501469478079372582944),(206,1860047125552488470),(207,7600900832114639028368),(208,102266259734690),(210,4612122919274396909628),(211,14500127188533453094978),(213,37783433282871452972195881),(214,484580037223544979833145699940831389499438),(215,1012719580152844824450391343129),(216,16980516904),(217,56826646987983072070371289755791048708),(218,136904298946775),(220,51509734987502575441508606129801043986),(222,1860047125753815062),(223,2341909111457530662967655410710863518770138299412697694233),(224,11437828099190582321174),(225,959379433189441681),(226,1860053720004730927),(227,210015110283311),(229,2535563662182935433296210846433284),(231,1040435979809374248),(232,62128246087688),(233,136905372221599),(234,9187564039377217847336),(235,309519165997544756919495245870),(243,11879702568),(244,9445746396615620681873),(245,657605269384118312),(247,3910993502292410744876),(249,11879686184),(250,12618689956779578343446),(251,11879456808),(252,1085481871016599694),(253,16174686248),(255,16980517047),(260,1387177408666705940),(261,1878034033922203674),(263,128108608659496),(269,132506789404712),(272,9150544427896553005205),(273,15237402456538739040278),(277,4462657538130997923227757630816388),(278,15238051037009635106856),(279,140753663148072),(280,16644743268),(281,14020642505833225003068),(283,1612345298226110534),(284,16710942744),(285,123709353566358),(290,140748361293969),(291,1657386791789256745),(293,12618036870511105089543),(308,76170812957718852141391897),(312,3813846674439143418487930540430831094952435737),(313,77379554494590914934702239),(315,72845639868082152763695144),(316,1022572326136232493918474911748),(318,125358352932996),(324,13503521126143398363182),(326,8539508526384460157583380854341657),(336,9445746394417134674079),(337,1585320401323090000),(338,14056914439506230026321),(339,1540287703248216083),(348,15053020595190753755202),(356,114860939934234693262360653),(360,15827815377532200001548),(371,1842030525603495980),(375,309518258860444672981253660708),(378,180326148710470),(381,932349587141902486),(402,37783101282031963524636692),(412,33854018585804027250196524),(431,62129319952471),(437,62128246087728),(438,129661795582611912733114394),(439,14020088513050473570349),(440,15101288607),(445,4169270419178391765009),(448,9445818456959042101453),(475,1720443783642538031),(484,9445746394417134698655),(499,8377521586689236659721992630100038),(502,14648255077280829849604),(514,1117020816129425449),(517,15054263590886797008958),(520,508966136084504593),(528,1823994134176776196),(531,1769950938648330244),(532,67102135280663800927477910),(535,1117016417612955807),(536,1477234009930588168),(541,32038674262801896899411984),(545,1769972931565568044),(556,12101528030948404568089),(571,52),(572,14020088513050473963612),(586,62129319977047),(587,115465919339359775612452942),(589,193520556802127),(601,1787965337157812228),(602,29319919527894322736472084),(603,14794766178158820032578),(604,14942340130748496445506),(607,15385147558008749203476),(608,990909028627636371),(609,12685000866),(611,3547445),(615,124826092304153396034289690),(621,3514649),(622,3547417),(625,3350811),(628,3318049),(629,1878068121400131634),(633,3252519),(637,12987016787982039588881),(638,3481897),(640,3547433),(641,3252549),(642,881451091072472774498098520085),(643,1783483730447679532),(645,1819512527466643500),(646,13135468944695324999685),(655,126035128835757662777286697),(657,3137847),(660,3547447),(661,136354073264332),(662,15237474527328594223145),(665,4612194980714644938793),(667,15237506057473788264470),(669,4612109404625277739030),(672,4169428069906106163208),(673,3481929),(677,4169450571960519172113),(678,14610298737421724516418),(680,4259943248836475756883808318666123194986348588),(681,6973432271944817221673),(682,140749770604689),(683,4169428079251954999304),(688,3514711),(696,14647012062339038109700),(701,3514721),(706,3416421),(707,3449189),(713,3481959),(718,616563661100781970225081491660),(721,8191210140077483237511),(727,3481969),(732,1612350795918647383),(733,11437373169107428777991),(734,118209782268063),(736,1589822349669490710),(739,1261061223655587857),(752,819752446477123600),(769,990909028627521669),(774,210019539697774),(783,1540282755445891091),(787,1711436585461653564),(805,1711436585461653596),(808,136349240836228),(839,1540287703718486098),(840,2892057),(842,210015110283326),(843,1022569303526504009374862876676),(845,3383639),(848,3800452665381587591190),(849,3383607),(852,3416445),(855,1720443784716410942),(859,1396149973036736534),(860,3383679),(862,3121521),(863,4612194984565821636688),(864,105014904504479),(868,463918594066292761),(869,4612122917624860950560),(870,210015110414430),(871,31133418946813199999303688),(874,210015110414398),(879,253),(880,262470492037476332793191841836),(881,3416373),(882,3383655),(888,14094852755069543628822),(893,30527590802285351592599560),(894,10920927384338228887577),(898,3137879),(900,3449161),(901,3579091739247529984008),(902,4169401060404446363656),(904,4501428926438655279142),(910,1387141674270367780),(911,136353803935839),(912,122060489269407),(913,1153054010859307213),(915,28412966863738020437475350),(918,13134568224770857803817),(921,140749300031549),(922,1585329197751697440),(924,28412966809694825110355993),(928,1477224662940590105),(929,140749300842655),(930,262472003526792244406432153644),(931,87421241950355),(934,1477242806694625288),(936,15385147566807593812028),(938,1711498158918287452),(939,210013029621815),(943,846773498512949407),(947,30527332484809677464608790),(949,15385134050510213914643),(950,8117526762517597134982),(956,1261030437799796758),(958,117110270582931),(960,14020088513050473963580),(961,986405429000265876),(962,16913473660),(963,1860043277261791270),(966,123314344747334449559617602),(969,1360499282686944387093446715847649129130197033),(975,13577366650331427348521),(977,14499438108649850052614),(978,1261038133911388167),(981,4612194984565083340848),(982,1477242804748034056),(983,999919526551478414),(985,1612349146651090982),(986,37783101313559911507533872),(988,990895283188695173),(990,1080980468465541161),(992,8892262985418564313228),(996,936845489248256133),(999,14610298741271156064322),(1001,132503634845858),(1006,4501501003276764282912),(1011,3456759802610970293228846808983953707041439748),(1013,1585320401456799761),(1016,1540298698834763798),(1018,14295408774),(1019,56826646987983072070380302455355416580),(1022,84122707042437),(1025,262470492037476332793527459884),(1027,1477242804748099601),(1028,226504764604424),(1030,1387141674270367764),(1031,262472607989607468980878123028),(1033,67),(1040,12282331286),(1043,1013422626436186257),(1046,14020088513049064284205),(1055,9798992004),(1056,32040076413534073967444034),(1058,74961592098329422049042582),(1059,11437373172956055117849),(1070,4612122915424159850521),(1072,1585335794821341216),(1074,1860043277261791294),(1076,77380403053827703516528799),(1077,563010433473847383),(1078,1585329197751697495),(1082,1720442134777831503),(1083,8302025743299115614367),(1084,1477224662806372377),(1085,1585329197751713884),(1086,2150098843603716459575852614696964),(1090,1711436585125765173),(1092,1720443784716410974),(1094,262474118076930293647676858374),(1105,3023159),(1106,140750106321055),(1115,8302025743848468373649),(1120,14094969864054763257903),(1123,1080991469421314214),(1126,136349105725449),(1127,1116980129031184516),(1128,1117016417277452433),(1132,1085491220154384592),(1136,986405427054018700),(1140,3457034751261902909926668778704163414525231110),(1143,140754132893879),(1146,1153022121666142361),(1147,1117018055470555173),(1152,188022595969046),(1154,1396146124611772457),(1156,11363649245956488470569),(1159,15089733919008555704326),(1175,67102393544082534356435089),(1177,118209782268051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x82424688610251 0x1aa427e857f008e 0x135426c84dd0dc6 0x12d40828391072e) (w 0x1902014c47f00ce 0x32447440458382 0x19040228205019a 0x1162ff864f0d0a)) (q (w 0x16f433d815b0df9 0x8f4022804788ea 0x12fc35184fd0412 0x135426984d90dc6) (w 0x13e10085ff0002 0x131c23a88f70431 0x11fc00084910b9e 0x1b040a1801c80df))) (q (q (w 0x1904102826b042e 0x20fa00ec00b0402 0x1434003803700ee 0x11d433d814b016a) (w 0x7410e877d02b2 0x1614354848d0826 0x193c00083310dc6 0x17fc037823d08fe)) (q (w 0x53c19c860c803b 0x1904022890504d6 0x11c2ff864f0d0a 0x13e42ba85d50936) (w 0x8fc120801d0a42 0x13c080806f047a 0xa409985ef0402 0x111c327868508fe)))) (q (q (q (w 0x4c239868d00ce 0x42ff8677000a 0x71427b401d8c32 0x2cc43e85070dfa) (w 0x79437d40298162 0x14440148193047e 0x19ec04b87a30966 0x81405681ab08ea)) (q (w 0x111c32786850002 0x11fc03380b10166 0x15da014c4730d1a 0x11600083bb051a) (w 0x147c41f823d00ed 0x1bf400384f9006e 0x16f433d815b0ece 0xc442f7815908ea))) (q (q (w 0xa4320877d008a 0x2cc32780010662 0xa6239868d0162 0x62443e85cf02e9) (w 0x11d433d814b0172 0x1a1400082050356 0x11cc346847f0c9e 0x1e0c0e1852a808b)) (q (w 0x1bf427c851f047a 0x11d42de867b02b6 0x17bc022864102b2 0x1a34014813301f6) (w 0x2cc057800108e6 0x7433b86190162 0x198c00980050bfe 0x1afc01b813a800b))))) (q (q (q (q (w 0xc043fa86b7044a 0x21dc01984f30ae2 0x44430c823d00fe 0x1a14102809d038a) (w 0x105423f834b0c9e 0x173c26385290b86 0x17fc23a867b0c96 0x434580050706)) (q (w 0x24cc077867e8027 0xe7403e8889001a 0x1a3400a838d0742 0xe0c1a5868b0dbe) (w 0xb4c00440158d72 0xe8c43b832f04fa 0x19040098619015e 0x19ec32585c3002a))) (q (q (w 0x1b7c346800108ea 0x141c1834b0d16 0xc9433d40098cc6 0x1b7c346800108ea) (w 0x154c33d40138d16 0x2bc1c184750066 0x1a2c36f868d0026 0x2433180050696)) (q (w 0x4e00581a08013 0x1d0a00ac00b0d81 0x2c261401d8016 0xce00587d28053) (w 0x1d7a022c00b0489 0x2c21440478016 0x1be0058554809f 0x5da03bc00b125d)))) (q (q (q (w 0x2c0c340798016 0x25e00580d680fb 0x3a204fc00b03a5 0x2c02540ad8016) (w 0x2e005822a8097 0x22024c0490c81 0x3ca002c00500aa 0x228c12340098952)) (q (w 0xd3c3314055920a 0x5413640b5800a 0x79c0f98029002b 0x22424d40b7803a) (w 0x16c30c40b990ea 0x1405a86630182 0x1a43fe8650800b 0x740f9801480b7))) (q (q (w 0xd34127849f0c16 0x59c0384015800a 0x182c03086371006 0x10c05c841d0722) (w 0xc3c23f80cf0d7e 0x191432e86610cca 0x44000801d8cb6 0x195c00a8005069a)) (q (w 0x560028351069a 0x182c2f1849f0089 0x1a030c12f008b 0x14042d78779027e) (w 0x15e414c852909ba 0x19c39a870d0afe 0x112003c0b30162 0x196c03080070266)))))) (q (q (q (q (q (w 0x1e33080110c8a 0x6540ee815f0315 0x1c240118878808b 0x81c2e785c9098e) (w 0x140c02281d702ea 0x1afc05c83910f9e 0x11fc02c8043019e 0x19c18780070cca)) (q (w 0x196c322865d0cc2 0x1e19880110bea 0xd441a68657069a 0x560028001002a) (w 0x11ac008846f0039 0x1a00ec0050002 0x14000801d08de 0x762358004800f))) (q (q (w 0x105432582a50d7d 0x10e23780048047 0x5c1e482a10b39 0x6d400883310c22) (w 0x196c2168023094e 0x1e1432b801108da 0x1c00e80150002 0x10c3308043000a)) (q (w 0x1406f8005001e 0x39422e87108003 0x6742e18232800b 0x5c404881d90856) (w 0x7dc137823d0052 0x186412984fb0bde 0x193c068853b0196 0x19fc33183950d0a)))) (q (q (q (w 0x1a2c000866d092a 0x17bc2b984fa800f 0x1c320806f045a 0x1a34255837506ee) (w 0x12541ca867f0dbe 0x4336868b075a 0xbd442040078bfe 0x14dc1b3839b0a7a)) (q (w 0x19fc216829506be 0x19b406886850c9e 0xdc429540158002 0x170c0598696802f) (w 0x9bc11e86270062 0x34423f853b04a6 0x14143a8401d882a 0x1eb41bd853f0b0a))) (q (q (w 0x19b406885ef119a 0x2232011c4150002 0x144c29e803f00a6 0x1a5c39382550b86) (w 0x21041cc83690a76 0xc4c1658287009a 0x81423f85ef0046 0x1a14000866d01a2)) (q (w 0x105400a83dd0c9e 0x433688cd03a2 0xf1c18f80168047 0x18640f4801d071a) (w 0x1a2c36f868d0cda 0x1eba00bc1f70002 0x13043b680410116 0xf408e8076803b))))) (q (q (q (q (w 0xef41df8097003a 0x19ec01181f7002e 0xd8400a83dd08ea 0x1b7c346861906e6) (w 0x17fc34580070cee 0x45441340158002 0xdc4020852b0176 0xdcc01181f7116e)) (q (w 0x19dc36f868d0c32 0x514331867b0d16 0x5600385ff002a 0xa5421686e507cd) (w 0x664220804a802f 0x83c0b988c707de 0x23c08c8076803b 0x9841b081f70786))) (q (q (w 0x14f430c84750156 0xa541af8017071a 0xdcc336801d0cfe 0x1b7c34685ff0002) (w 0x1e34580070cee 0x1e0444288c10359 0x170c2c185a90bb2 0x5c1b3839b0b26)) (q (w 0x11fc1af85b9079a 0x9841144017882a 0x19fc00ec1730c32 0x1904003867b002e) (w 0x193c36f868d002a 0x4336868b0d0a 0x1db407585a2800f 0x563018261085e)))) (q (q (q (w 0x1aa4247823d0c32 0xacc208853f0bde 0xb0c16782cb058e 0x5e320847f06e6) (w 0xe541ba83770f25 0x20c005402388fe 0x1864005c603002a 0xd942a585ef11a2)) (q (w 0x8c33b80171082 0x190411e823f0482 0x6420a85330cc6 0x7440a2867b0296) (w 0x1c03386df0d1a 0x1a2c2ff86850c9e 0x1e1b980010cda 0x4c0758117005d))) (q (q (w 0xa413581f3009e 0x148c36a401584c2 0x45c0094017908e 0x203410482588033) (w 0x71c34a87f70166 0x402011c4b70a62 0x14c055890f066e 0x19b4327809b00c6)) (q (w 0x1c242e784dd0002 0x4dc0b2402f8b92 0x14cc017801d0c82 0x1a6c2e784c70046) (w 0x17342bd886d0d72 0x193c25b84e70572 0x12442e1807b0d0a 0x19b42ff847f000e))))))) (q (q (q (q (q (q (w 0x8c401a868b0002 0x1e8c04e40238cfe 0x78c00e85110c82 0x201c15981a900ae) (w 0xb4446087ab0e5a 0x106c18582310506 0x17fc33f864f0046 0x161c38485c30d72)) (q (w 0x17342e585af0b92 0x1c01a847f0922 0x17ba00ec6630d16 0x10d400b400b8016) (w 0x8fc1cd87451006 0x16bc2a840178482 0x170c2e586b900f6 0x193c118841508f2))) (q (q (w 0x1a2c003866d0d0a 0x90411f800108fe 0x10ea011c035003a 0x1eac46088070e5a) (w 0x16bc23a867b0506 0x172c35c87090b0e 0xc2c24685c30b92 0x1c34280230836)) (q (w 0x8fc2ff847f0d16 0x198c01a801d0482 0x964087852e803b 0x1a540e3823501a2) (w 0x1ae426789010c3e 0xe6423f85c30d36 0x8e000866d0652 0x8c32581450cf5)))) (q (q (q (w 0xd434580070bfe 0x94c0a3401d803a 0x1abc06380d102b6 0x1b9435c85370f66) (w 0x10b423f84910b86 0x8e000866d052a 0x5c0eb830b0d7d 0xe6c1cc847f02ce)) (q (w 0xc040054017847e 0x19c02281dd0aae 0x18641c681bb002a 0x125433b838306be) (w 0x75c185818c8017 0x5623f86e103de 0x4336800b0bfd 0x5c32080150cc6))) (q (q (w 0x8c11e823f0482 0x193c1af83990736 0x17fc000866d0d0a 0x1a2c01a8007003a) (w 0x158400f81b2800f 0x148429386e309b6 0x17bc099806a8017 0xf7c3b587e6802b)) (q (w 0x8943ab803f003e 0x1b34354847f040a 0x28c0d3852e802f 0x824028806704b2) (w 0x23400c401d8202 0x1f24075865105f6 0x6618d809303f2 0x14ac075807d11c1))))) (q (q (q (q (w 0x116413b805d04d6 0x64050832f0502 0x19043be801d015e 0x10ac1298201002e) (w 0x1b3434a88750bde 0x176c16487eb076e 0x131c35485430ae6 0x1a6c2b0852909ba)) (q (w 0x7d42b1855b0abe 0x193c1d6839506c6 0x11fc2ff80070d0a 0x19b433f84730d1a) (w 0x1ccc40640178002 0x135426986e30446 0xc5c434401d8202 0x5343f3401f8576))) (q (q (w 0x158c12a83cd0a52 0x29c0fa80e30cf6 0x193c46c8869071a 0x81400384a90d0a) (w 0x19b4364847f02ce 0x17fc05880b30002 0x10bc390852a8047 0x233400e8023063a)) (q (w 0x17fc36481fb052a 0xe0c00f80010cda 0x72017c0070952 0xc8c4348023004e) (w 0x1b240fd8383005e 0x19b433f82950bfe 0x1c254868d0002 0x1c00b86770092)))) (q (q (q (w 0x1a443f5401788e6 0xca4005401d8b8e 0xfc44682250e4e 0x144c2b982c90f4a) (w 0x86c09085c309a6 0x11fc10283dd101e 0x217412a8257072a 0x56c10d802a8017)) (q (w 0x1ce42dd84970d9a 0xdc14b85290bb6 0x12cc2d385630ac2 0xfc28382e707da) (w 0x2c413c85c30a26 0x95c12a800b0166 0x111c23f839510ba 0x193c320820507ba))) (q (q (w 0x1a342ff80070d0a 0x2e000866d0dbe 0x6fa011c21b02fd 0x82416486f1076e) (w 0x1a6c35c81bd0afe 0x134c26e86e30d52 0x8c033810109aa 0xf74223828f0522)) (q (w 0x542011c39508fe 0x1374080805100ce 0x804011833f0ac6 0x1a14327801d0bde) (w 0x1b7c34685ff000e 0x8e000866d072a 0x5cc0a880bf03d5 0x1c1448040278402)))))) (q (q (q (q (q (w 0x243c2cf82b9092e 0xae14882970f46 0xc0c41681750671 0xcbc14082ad0766) (w 0x1b3421580190142 0xcfc2b085db076e 0x9c03387790056 0x134c29e85730592)) (q (w 0x2cc10082790b86 0x7401185ef015e 0x193c23f83950efa 0x17fc00384470d0a) (w 0x19b436f868d07ba 0x98400083ad06c6 0x1a005c0170016 0x8840cf40098012))) (q (q (w 0x8040198079003e 0x12a400080950706 0x2c0048676802f 0xa413540098cc6) (w 0x15fc164817c8017 0x1b8c354869b0a86 0x135426984d909ba 0x14ac0aa8650803b)) (q (w 0x4a006c0a1001a 0x48c095809101fe 0x36050800d0232 0x10ac100877d0032) (w 0x1a341ca886b002a 0x1c33f829508e6 0x3443208261018e 0xd8c33685ff0012)))) (q (q (q (w 0x67a009c001075a 0x804019811705f6 0x10f400c401584c2 0x543be8261001a) (w 0xe5401d8230801b 0x433686850c9e 0x73c00685ef0bfe 0xd8c00986df0d1a)) (q (w 0x9840638007075a 0x17fc00480d10c82 0x2112006c0010cda 0x9c2009c4a90e46) (w 0x131c34d86e5046e 0x104c1ea858d0b06 0x10141e6814b02ae 0xb0c18e84750cf6))) (q (q (w 0x7c009838d085e 0x193c33f82950706 0x17fc000866d0d0a 0x8bc00b80070952) (w 0x1c00686770952 0x3443208261018e 0x433685ff0012 0x233a003c6190cc6)) (q (w 0x26085810d0186 0x122425580b70c31 0x233a006c035075a 0x1fc4248401380ba) (w 0x15d42b986a90d36 0x107c010401590f6 0x1a5443a88030a9a 0x1aa42a185db091e))))) (q (q (q (q (w 0x7d42ad855f0ac2 0xe54342864f052a 0x5e23f80010cda 0x63c0c880290f71) (w 0xc4400b867f0436 0xdd41bb80130bde 0x38432088cf06e6 0x1c0fd80c1020e)) (q (w 0x1a6c0fa82788027 0x6c00984910b86 0xe543278107119e 0x30423f80010cda) (w 0x1d1a009c007088e 0x304009806d01b2 0x3430c8663000e 0x1af43cf4013806a))) (q (q (w 0x604177401786de 0x10cc14881d106d6 0x6941bb80171006 0xe5423f853b002a) (w 0x1a143278641061e 0xa200ac0010cda 0x6630c88a511ea 0x122400384ab002a)) (q (w 0x4c01a868b075a 0x123c164811a802b 0x6e2e185130ae6 0x60c19c83770355) (w 0x6f406d833f05c6 0x95c12a801b0d36 0x7e102847f0a76 0x7a010c0010e3d)))) (q (q (q (w 0x38432080238d42 0x193c33180c1020e 0x111c000866d000e 0x2022013c6190042) (w 0x19fc014c2950f0e 0xc44019800b02f2 0x56c04c85ef022e 0x9843be822700b6)) (q (w 0x304011864101c2 0x111c003864f0cc6 0x19b4010802700a2 0x4c00a86190002) (w 0x1d1c0364013806a 0x1c33180c1020e 0x186400980c7002b 0xa540b180048043))) (q (q (w 0x82c2ea4005840a 0x1b8427186950152 0x1ed2011c2b91006 0x7840e880230836) (w 0xc3c1ca81a500ca 0x109c02f81d0804f 0x4d41bb84e50046 0x35406983b90546)) (q (w 0x1242011c395061e 0x15d406586a906ee 0x69400b80270046 0xc3c1ca847f00aa) (w 0xa542968808802f 0x125a011c31100ca 0x12e427585a50baa 0x9e1488335017a)))))))) (q (q (q (q (q (q (w 0x169428986b9092d 0xa4401384b91212 0x107c01c4027840a 0x150c2e78757091e) (w 0x146426386b9038a 0x51433d89090a26 0x1904342864f004e 0x43368395088e)) (q (w 0x95400d402788fe 0x814296800502ce 0x4e2002c47f072a 0x131c35c871d0eae) (w 0x12442e785c30a52 0x1a1432780168037 0x84009800701f2 0xd4000866d0d16))) (q (q (w 0x1c2558018802f 0x5c3208489075a 0x8740134017806a 0xddc1ba8447000a) (w 0x19b430c816d0d1a 0xe5423f801b0002 0x35406986850c9e 0x19b430c816d0d1a)) (q (w 0x7fc34640058002 0x19fc18880288033 0x16c0ad81790bde 0x1df403c82270016) (w 0x304083805104c2 0xe541b986630c32 0x8400b80050c82 0x19b40038013018e)))) (q (q (q (w 0x8d4221400b8002 0xca41b6859f0346 0x1e1c0c182891042 0x94c184822702b6) (w 0x1b340e382a30936 0x173435c857b0d2a 0x11fc00584910b86 0x1a1432783950032)) (q (w 0x111c000866d018e 0x8400b80050c82 0x87c20540058026 0x1c2c0c2874d050a) (w 0x142c0dc842100be 0x16bc3ab807305ce 0x14a428086b90e12 0x15fc2b985770af2))) (q (q (w 0x154187839510da 0x2b2005c0d501a6 0x21c2958085119e 0x94c40182dd0756) (w 0x4e09286850c9e 0xa4418180250559 0x1b8402f8149042e 0x5740e584c70e12)) (q (w 0x1c4406985dd0bae 0xddc009853b0d2a 0x1a14327837306ea 0x8fc23f8205072a) (w 0x1c06087830482 0xeb430c8663047a 0x125a009c0010cda 0x15dc35c87090862))))) (q (q (q (q (w 0x19418882a30ae6 0x1f7200bc3950d42 0x5c09a80030672 0xb9c28585a709d2) (w 0x1a14350853b04ae 0x125a001c47f072a 0xc4401182a30112 0x148c4824017872a)) (q (w 0x49c00a4019876e 0x1e0c03a82a306e6 0x176c2bd86630182 0x1c13582530d2a) (w 0xe54002823d03f6 0x19b400681b10d1a 0x1702006c6190002 0x21b4005826d04a6))) (q (q (w 0xd424480130956 0x8f4342864f0d16 0xeb40068395000a 0x5a005c0010cda) (w 0x11c2f7808705ba 0x111c260807900b6 0x3040b6868d08fe 0x20402340158cc6)) (q (w 0x5c2f782010f82 0x169c00a80a105ba 0x6400182e7018e 0x11fc11f82410026) (w 0x2c223816d0d1a 0x3e434286190cc6 0x19b4002823d000e 0x23ba001c00d0002)))) (q (q (q (w 0x8f401a84890956 0xc32083ad000a 0x2c07b86188017 0x8f400380030c82) (w 0x8ec0034003800a 0x1633180030cee 0xd641c1802d0011 0x198c0018677000e)) (q (w 0x140038619119e 0x8e4068863a8007 0x3c2fa40058022 0x262378002800f) (w 0x1e32005c0b70c15 0x19c36786cb035e 0x3e00785f2801b 0x4e00480010ca9))) (q (q (w 0x4c32d84950cad 0x5600480030022 0x5400bc0090cc1 0x129c004800a802b) (w 0x6600a800b8006 0x1bc2f187bd0a81 0xa5436480670c6e 0x6425380110cb6)) (q (w 0xc0008655000e 0x1e00b80150012 0x9ca004c3970335 0x75400340158702) (w 0x6000800301f2 0x5e003809f0005 0x561c180150789 0x134a000c00b0001)))))) (q (q (q (q (w 0x203c3bc80b304f2 0x4433e863b000a 0x400384470006 0x2e00983951026) (w 0x2c36484730c6d 0x4001801104d2 0x7400640198026 0x1b2414a80090c7a)) (q (w 0x400c847f0016 0x2600983951026 0x217400f82010e65 0x18ec00285eb094a) (w 0x4cc1ca8813088e 0x1c00486df04d2 0x400180110026 0xecc3aa8456800b))) (q (q (w 0x1aa42a187410602 0x1242005c55b0abe 0x150c2e787410766 0x3610a8519098e) (w 0x12cc43285130281 0x8fc120807f03de 0xcfc23380fb001a 0x2c125868f054e)) (q (w 0x17842158439094a 0x1b2414a886b0c7a 0x1b7c134847f000a 0xc00880090266) (w 0x204c0008007088e 0x52002c013072a 0x196c309800986ae 0x1400386730946)))) (q (q (w 0x181a005c0030022 0x18e425286370012 0x4003800b0d92 0x600280030026) (w 0x400380a50005 0x11dc00b8003001e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h42 h44 h52 h58 h59 h63 h64 h78 h80 h92 h96 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1228 96),Z2686,Z3938⟩,⟨(R u78 Z287 78),Z1712,(R u57 Z3111 57),Z4152⟩,⟨(R (R Z589 u28 28) u44 44),Z2011,Z3515,(R (R Z589 u28 28) u44 44)⟩,⟨Z1001,Z2366,Z3773,Z1001⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1363 u28 28) u59 59),Z2776,(R Z3996 u42 42)⟩,⟨(R Z403 u80 80),(R Z1813 u100 100),(R u96 Z3305 96),(R Z403 u80 80)⟩,⟨(R (R u78 Z720 78) u80 80),Z2053,Z3574,(R (R u78 Z720 78) u80 80)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2413,Z3821,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1518,Z2851,(R Z4062 u60 60)⟩,⟨(R u78 Z498 78),(R u101 (R Z1904 u69 69) 101),Z3333,(R u78 Z498 78)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2217 u105 105) u123 123),Z3654,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1133 21),Z2482,Z3868,(R u21 Z1133 21)⟩⟩,⟨⟨Z158,(R u96 Z1585 96),(R u57 Z2925 57),(R Z4120 u42 42)⟩,⟨Z544,(R u37 Z1969 37),Z3447,Z544⟩,⟨Z944,(R Z2273 u100 100),Z3722,Z944⟩,⟨Z1201,(R (R Z2615 u52 52) u59 59),Z3902,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1245 57),(R u37 (R u21 Z2716 21) 37),(R Z3968 u15 15)⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1737 u42 42),Z3158,Z4158⟩,⟨(R (R Z614 u80 80) u92 92),(R u36 Z2022 36),Z3522,(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u78 Z2374 78),Z3780,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2804,(R Z4023 u42 42)⟩,⟨(R u1 Z417 1),(R u36 Z1831 36),(R u96 Z3310 96),(R u1 Z417 1)⟩,⟨Z764,(R u57 Z2076 57),Z3579,Z764⟩,⟨(R u21 Z1079 21),Z2426,Z3826,(R u21 Z1079 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u78 Z1536 78),Z2875,Z4083⟩,⟨Z515,(R u37 Z1908 37),Z3341,Z515⟩,⟨Z897,(R (R Z2222 u105 105) u123 123),Z3661,Z897⟩,⟨(R u85 Z1156 85),(R Z2486 u80 80),Z3876,(R u85 Z1156 85)⟩⟩,⟨⟨Z172,(R Z1605 u127 127),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4127⟩,⟨Z548,Z1983,Z3473,Z548⟩,⟨Z956,(R u37 Z2281 37),Z3742,Z956⟩,⟨Z1214,Z2630,Z3910,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1305,(R u101 (R u85 Z2742 85) 101),(R Z3973 u15 15)⟩,⟨Z334,(R u36 Z1770 36),(R (R Z3181 u58 58) u64 64),Z334⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z2029 36),Z3546,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R Z1041 u92 92),(R u63 Z2385 63),Z3787,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1449 21),Z2813,(R Z4031 u60 60)⟩,⟨Z462,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3319,Z462⟩,⟨(R Z775 u80 80),Z2170,Z3610,(R Z775 u80 80)⟩,⟨(R u21 Z1085 21),Z2439,Z3830,(R u21 Z1085 21)⟩⟩,⟨⟨Z141,(R u78 Z1546 78),(R (R Z2885 u52 52) u64 64),(R Z4098 u60 60)⟩,⟨Z522,Z1931,Z3427,Z522⟩,⟨Z906,Z2255,Z3668,Z906⟩,⟨(R u85 Z1167 85),Z2541,Z3880,(R u85 Z1167 85)⟩⟩,⟨⟨Z179,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u122 (R u121 Z2976 121) 122),Z4133⟩,⟨Z555,(R u101 Z1988 101),Z3500,Z555⟩,⟨Z969,(R (R Z2325 u105 105) u125 125),Z3756,Z969⟩,⟨Z1218,(R Z2643 u113 113),Z3916,Z1218⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1314 u28 28) u58 58),Z2766,(R (R Z3978 u15 15) u60 60)⟩,⟨(R Z349 u69 69),(R u36 Z1775 36),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z349 u69 69)⟩,⟨(R u78 Z648 78),Z2046,Z3568,(R u78 Z648 78)⟩,⟨(R u85 Z1060 85),(R u63 Z2394 63),Z3810,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1487 85),(R u63 Z2824 63),Z4056⟩,⟨Z489,(R u37 (R Z1888 u5 5) 37),Z3325,Z489⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2191 u44 44) u59 59),Z3632,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1128,(R (R Z2460 u44 44) u64 64),Z3840,Z1128⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1574 u15 15) u32 32),Z2910,(R Z4116 u42 42)⟩,⟨Z539,(R u101 Z1938 101),Z3436,Z539⟩,⟨Z934,Z2262,Z3716,Z934⟩,⟨Z1180,(R (R Z2567 u52 52) u58 58),Z3884,Z1180⟩⟩,⟨⟨(R Z192 u100 100),(R u37 (R u1 Z1677 1) 37),(R u122 Z3090 122),Z4142⟩,⟨Z565,(R u101 Z1998 101),Z3509,Z565⟩,⟨Z980,(R (R Z2351 u14 14) u42 42),Z3761,Z980⟩,⟨Z1224,Z2677,Z3932,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1231,Z2691,(R Z3962 u15 15)⟩,⟨(R u78 Z288 78),(R u36 Z1724 36),(R u57 Z3112 57),Z4154⟩,⟨(R (R Z590 u28 28) u44 44),(R u36 Z2016 36),Z3517,(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u78 Z2368 78),Z3775,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1364 u28 28) u59 59),Z2791,Z4010⟩,⟨(R Z404 u80 80),(R Z1814 u100 100),Z3307,(R Z404 u80 80)⟩,⟨(R (R u78 Z721 78) u80 80),Z2057,Z3575,(R (R u78 Z721 78) u80 80)⟩,⟨Z1076,Z2415,Z3823,Z1076⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1524 u14 14) u32 32),(R Z2856 u127 127),Z4063⟩,⟨Z500,Z1905,Z3335,Z500⟩,⟨Z883,(R Z2218 u105 105),Z3656,Z883⟩,⟨(R u21 Z1140 21),(R Z2483 u80 80),Z3873,(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 Z159 36),(R u96 Z1587 96),(R u57 Z2926 57),(R (R Z4121 u42 42) u60 60)⟩,⟨Z545,(R u37 Z1970 37),Z3449,Z545⟩,⟨Z945,(R Z2274 u100 100),Z3724,Z945⟩,⟨(R Z1203 u32 32),(R (R Z2616 u52 52) u59 59),(R Z3907 u42 42),(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1248 57),(R u37 (R u21 Z2719 21) 37),(R (R Z3970 u15 15) u42 42)⟩,⟨Z331,Z1756,Z3178,(R Z4162 u60 60)⟩,⟨(R (R Z616 u80 80) u92 92),(R u36 Z2023 36),Z3524,(R (R Z616 u80 80) u92 92)⟩,⟨Z1021,Z2376,Z3782,Z1021⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2806,Z4025⟩,⟨Z429,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z3311 u127 127),Z429⟩,⟨(R Z771 u80 80),(R u57 Z2080 57),Z3591,(R Z771 u80 80)⟩,⟨(R u21 Z1080 21),(R Z2429 u127 127),Z3827,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u78 Z1538 78) 96),(R (R Z2880 u52 52) u64 64),Z4087⟩,⟨Z516,(R u37 Z1910 37),Z3384,Z516⟩,⟨Z898,Z2250,Z3663,Z898⟩,⟨(R u85 Z1157 85),(R Z2487 u80 80),Z3877,(R u85 Z1157 85)⟩⟩,⟨⟨Z173,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u122 (R u121 Z2973 121) 122),Z4129⟩,⟨Z550,(R u101 Z1985 101),Z3488,Z550⟩,⟨Z959,(R u37 Z2291 37),Z3745,Z959⟩,⟨Z1215,Z2639,Z3911,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1310 u28 28) u58 58),Z2753,(R Z3974 u15 15)⟩,⟨Z335,(R u36 Z1771 36),(R Z3183 u58 58),Z335⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z2030 36),Z3563,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1050 21),Z2387,Z3789,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1452 21),(R u63 Z2814 63),(R Z4039 u42 42)⟩,⟨Z473,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3321,Z473⟩,⟨Z795,Z2181,Z3612,Z795⟩,⟨(R u85 Z1106 85),Z2450,Z3832,(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z148 36),Z1553,Z2906,Z4099⟩,⟨Z528,(R u101 Z1932 101),Z3432,Z528⟩,⟨Z922,Z2256,Z3670,Z922⟩,⟨(R u85 Z1168 85),(R (R Z2562 u52 52) u58 58),Z3881,(R u85 Z1168 85)⟩⟩,⟨⟨Z181,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u122 (R u121 Z2978 121) 122),Z4134⟩,⟨Z556,(R u101 Z1995 101),Z3501,Z556⟩,⟨Z971,Z2329,Z3758,Z971⟩,⟨(R u96 Z1219 96),(R (R Z2644 u113 113) u123 123),(R Z3919 u15 15),(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1335 u89 89) u92 92),Z2767,(R Z3979 u15 15)⟩,⟨Z353,Z1785,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z353⟩,⟨(R u78 Z654 78),Z2047,Z3569,(R u78 Z654 78)⟩,⟨(R u85 Z1062 85),(R u63 Z2399 63),Z3816,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1496 u89 89) u125 125),Z2829,Z4058⟩,⟨(R u78 Z492 78),(R u101 Z1889 101),Z3327,(R u78 Z492 78)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2193 u44 44) u59 59),Z3635,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1129,(R (R Z2461 u44 44) u64 64),Z3854,Z1129⟩⟩,⟨⟨Z155,(R u96 Z1580 96),Z2911,(R Z4117 u42 42)⟩,⟨Z541,(R u101 Z1941 101),Z3437,Z541⟩,⟨Z936,Z2265,Z3718,Z936⟩,⟨Z1182,(R Z2590 u113 113),Z3885,Z1182⟩⟩,⟨⟨(R Z193 u100 100),(R u37 (R u1 Z1678 1) 37),Z3095,(R Z4145 u60 60)⟩,⟨Z566,(R u101 Z1999 101),Z3510,Z566⟩,⟨Z983,Z2356,Z3762,Z983⟩,⟨(R u96 Z1225 96),Z2678,Z3933,(R u96 Z1225 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1239 57),(R Z2697 u100 100),(R Z3963 u15 15)⟩,⟨(R u78 Z291 78),(R u36 Z1725 36),(R u63 (R u57 Z3117 57) 63),(R Z4156 u60 60)⟩,⟨(R (R Z591 u28 28) u44 44),(R u36 Z2017 36),Z3519,(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u78 Z2370 78),Z3776,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1365 u28 28) u59 59),Z2792,(R Z4011 u60 60)⟩,⟨(R Z405 u80 80),(R u36 Z1819 36),(R u96 Z3308 96),(R Z405 u80 80)⟩,⟨(R (R u78 Z723 78) u80 80),(R Z2058 u100 100),Z3577,(R (R u78 Z723 78) u80 80)⟩,⟨(R u21 Z1077 21),Z2417,Z3824,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u78 Z1529 78) 96),(R Z2858 u127 127),(R Z4081 u42 42)⟩,⟨(R u78 Z503 78),(R u37 Z1906 37),Z3337,(R u78 Z503 78)⟩,⟨Z894,(R (R Z2219 u105 105) u123 123),Z3658,Z894⟩,⟨(R u21 Z1142 21),(R Z2484 u80 80),Z3874,(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1591,(R u57 Z2927 57),(R Z4122 u42 42)⟩,⟨Z546,(R u37 Z1971 37),Z3470,Z546⟩,⟨Z946,Z2276,Z3733,Z946⟩,⟨(R Z1206 u32 32),(R (R Z2618 u52 52) u59 59),Z3908,(R Z1206 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1251 57),(R u37 (R u21 Z2720 21) 37),(R Z3971 u15 15)⟩,⟨Z332,(R Z1761 u100 100),(R (R Z3179 u58 58) u64 64),(R Z4165 u60 60)⟩,⟨(R (R Z617 u80 80) u92 92),Z2025,Z3525,(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1037 u92 92),Z2382,Z3783,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u63 Z2811 63),Z4026⟩,⟨(R (R Z455 u89 89) u105 105),(R (R u36 Z1840 36) u44 44),Z3317,(R (R Z455 u89 89) u105 105)⟩,⟨(R Z773 u80 80),Z2154,Z3598,(R Z773 u80 80)⟩,⟨(R u21 Z1081 21),Z2435,Z3828,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u78 Z1540 78) 96),(R (R Z2881 u52 52) u64 64),Z4096⟩,⟨Z520,(R u37 Z1911 37),Z3397,Z520⟩,⟨Z901,Z2252,Z3665,Z901⟩,⟨(R u85 Z1159 85),(R u57 Z2490 57),Z3878,(R u85 Z1159 85)⟩⟩,⟨⟨Z175,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u122 (R u121 Z2974 121) 122),(R Z4130 u60 60)⟩,⟨Z551,(R u101 Z1986 101),Z3489,Z551⟩,⟨Z962,Z2299,Z3746,Z962⟩,⟨(R u96 Z1216 96),(R (R Z2641 u113 113) u123 123),Z3914,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1311 u28 28) u58 58),Z2764,(R Z3975 u15 15)⟩,⟨Z343,(R u36 Z1773 36),(R Z3208 u125 125),Z343⟩,⟨(R u78 Z645 78),Z2031,Z3564,(R u78 Z645 78)⟩,⟨(R u21 Z1052 21),(R u63 Z2388 63),Z3791,(R u21 Z1052 21)⟩⟩,⟨⟨Z87,(R u21 Z1461 21),(R u63 Z2815 63),(R Z4047 u60 60)⟩,⟨(R u78 Z486 78),(R u37 Z1876 37),Z3322,(R u78 Z486 78)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z2185,Z3613,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1108 85),(R (R Z2456 u44 44) u64 64),Z3833,(R u85 Z1108 85)⟩⟩,⟨⟨Z149,(R u63 Z1566 63),Z2907,(R Z4114 u42 42)⟩,⟨Z532,(R u101 Z1933 101),Z3433,Z532⟩,⟨Z931,Z2259,Z3677,Z931⟩,⟨(R u85 Z1170 85),(R (R Z2563 u52 52) u58 58),Z3882,(R u85 Z1170 85)⟩⟩,⟨⟨Z184,(R u37 (R u1 Z1666 1) 37),(R u122 (R u121 Z2980 121) 122),Z4135⟩,⟨Z557,(R u101 Z1996 101),Z3505,Z557⟩,⟨Z972,Z2332,Z3759,Z972⟩,⟨(R u96 Z1222 96),(R (R Z2646 u113 113) u123 123),(R Z3929 u42 42),(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1341,Z2768,Z3986⟩,⟨Z376,Z1808,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z376⟩,⟨(R u78 Z705 78),Z2051,Z3570,(R u78 Z705 78)⟩,⟨(R u85 Z1068 85),Z2409,Z3817,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1500,Z2838,Z4059⟩,⟨(R u78 Z496 78),(R u101 Z1895 101),Z3328,(R u78 Z496 78)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2194 u44 44) u59 59),Z3652,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1130 21),Z2467,Z3861,(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z156 36),(R u96 Z1582 96),(R u57 Z2923 57),(R Z4118 u42 42)⟩,⟨Z542,Z1958,Z3439,Z542⟩,⟨Z941,Z2268,Z3719,Z941⟩,⟨Z1189,Z2594,Z3886,Z1189⟩⟩,⟨⟨Z247,(R u101 (R u65 Z1692 65) 101),(R (R Z3103 u92 92) u123 123),Z4148⟩,⟨Z567,(R u101 Z2000 101),Z3512,Z567⟩,⟨Z985,(R u78 Z2359 78),Z3763,Z985⟩,⟨(R u96 Z1226 96),Z2680,Z3936,(R u96 Z1226 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1242 57),(R u37 (R u21 Z2710 21) 37),(R Z3965 u15 15)⟩,⟨(R u78 Z293 78),(R u36 Z1728 36),(R u63 (R u57 Z3118 57) 63),(R Z4157 u60 60)⟩,⟨(R (R Z612 u80 80) u92 92),Z2019,Z3521,(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u78 Z2373 78),Z3778,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1388 u89 89) u92 92),Z2802,(R Z4012 u60 60)⟩,⟨(R u1 Z408 1),(R u36 Z1822 36),(R u96 Z3309 96),(R u1 Z408 1)⟩,⟨Z762,(R Z2060 u100 100),Z3578,Z762⟩,⟨(R u21 Z1078 21),Z2421,Z3825,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1530 96),Z2859,(R Z4082 u42 42)⟩,⟨Z512,(R u37 Z1907 37),Z3339,Z512⟩,⟨Z896,(R (R Z2220 u105 105) u123 123),Z3660,Z896⟩,⟨(R u21 Z1144 21),(R Z2485 u80 80),Z3875,(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 Z161 36),Z1596,(R u57 Z2928 57),Z4125⟩,⟨Z547,(R u37 Z1974 37),Z3472,Z547⟩,⟨Z954,(R u37 Z2278 37),Z3739,Z954⟩,⟨(R u96 Z1213 96),(R (R Z2619 u52 52) u59 59),Z3909,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1288,(R u101 (R u85 Z2736 85) 101),(R Z3972 u15 15)⟩,⟨Z333,Z1765,(R (R Z3180 u58 58) u64 64),Z333⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u36 Z2028 36),Z3545,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R Z1040 u92 92),Z2383,Z3784,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1393 u89 89) u123 123),Z2812,Z4028⟩,⟨Z459,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3318,Z459⟩,⟨(R Z774 u80 80),(R Z2165 u105 105),Z3608,(R Z774 u80 80)⟩,⟨(R u21 Z1083 21),Z2437,Z3829,(R u21 Z1083 21)⟩⟩,⟨⟨Z139,(R u96 (R u78 Z1542 78) 96),(R (R Z2884 u52 52) u64 64),(R Z4097 u60 60)⟩,⟨Z521,(R u37 Z1913 37),Z3401,Z521⟩,⟨Z903,Z2253,Z3666,Z903⟩,⟨(R u85 Z1166 85),Z2511,Z3879,(R u85 Z1166 85)⟩⟩,⟨⟨Z178,(R u96 (R Z1656 u80 80) 96),(R u122 (R u121 Z2975 121) 122),Z4131⟩,⟨Z554,(R u101 Z1987 101),Z3491,Z554⟩,⟨Z967,(R u101 Z2317 101),Z3747,Z967⟩,⟨(R u96 Z1217 96),(R (R Z2642 u113 113) u123 123),(R Z3915 u60 60),(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1312 u28 28) u58 58),Z2765,(R Z3977 u15 15)⟩,⟨Z346,(R u36 Z1774 36),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z346⟩,⟨(R u78 Z647 78),Z2045,Z3566,(R u78 Z647 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u63 Z2390 63),Z3792,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z88,Z1470,(R u63 Z2823 63),(R Z4054 u42 42)⟩,⟨Z488,(R u37 Z1885 37),Z3323,Z488⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z2188,Z3620,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1112 85),(R (R Z2458 u44 44) u64 64),Z3835,(R u85 Z1112 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u63 Z1571 63),Z2909,(R Z4115 u42 42)⟩,⟨(R Z538 u15 15),(R u101 Z1934 101),Z3434,(R Z538 u15 15)⟩,⟨Z932,Z2261,Z3680,Z932⟩,⟨(R u85 Z1171 85),(R (R Z2565 u52 52) u58 58),Z3883,(R u85 Z1171 85)⟩⟩,⟨⟨(R Z190 u100 100),(R u37 (R u1 Z1672 1) 37),(R u122 (R u121 Z2982 121) 122),(R Z4138 u60 60)⟩,⟨Z558,(R u101 Z1997 101),Z3508,Z558⟩,⟨Z979,Z2343,Z3760,Z979⟩,⟨(R u96 Z1223 96),Z2675,Z3930,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1358,Z2771,(R Z3995 u42 42)⟩,⟨(R Z400 u80 80),Z1811,(R u96 Z3303 96),(R Z400 u80 80)⟩,⟨(R (R u78 Z719 78) u80 80),Z2052,Z3572,(R (R u78 Z719 78) u80 80)⟩,⟨(R u85 Z1069 85),Z2412,Z3820,(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1507,Z2839,Z4061⟩,⟨(R u78 Z497 78),(R u101 Z1896 101),Z3331,(R u78 Z497 78)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2195 u44 44) u59 59),Z3653,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1131 21),Z2478,Z3866,(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 Z157 36),(R u96 Z1584 96),(R u57 Z2924 57),(R Z4119 u42 42)⟩,⟨Z543,(R u37 Z1961 37),Z3443,Z543⟩,⟨Z943,(R Z2271 u100 100),Z3721,Z943⟩,⟨Z1195,Z2607,Z3900,Z1195⟩⟩,⟨⟨(R u78 Z284 78),(R u101 (R u65 Z1698 65) 101),(R u63 (R u57 Z3106 57) 63),(R Z4151 u60 60)⟩,⟨(R (R Z588 u28 28) u44 44),Z2009,Z3514,(R (R Z588 u28 28) u44 44)⟩,⟨Z989,(R u78 Z2362 78),Z3764,Z989⟩,⟨Z1227,Z2682,(R Z3937 u60 60),Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
