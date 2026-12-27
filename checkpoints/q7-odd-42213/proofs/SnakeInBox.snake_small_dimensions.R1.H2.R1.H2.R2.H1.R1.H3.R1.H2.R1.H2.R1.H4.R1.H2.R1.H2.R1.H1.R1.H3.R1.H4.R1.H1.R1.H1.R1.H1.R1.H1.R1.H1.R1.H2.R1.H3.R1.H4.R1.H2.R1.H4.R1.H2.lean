import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s2755665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449643) (lf 57349) (lf 57349)) (lf 10994736881380318609442) (lf 14832738445) (lf 2072701)) (node (lf 79174032212100) (lf 12953460905) (lf 16644833497) (lf 3309861)) (node (lf 1543675913) (lf 16980091067) (lf 141302345490649) (lf 3244399)) (node (lf 29140078370853) (lf 6778560517) (lf 909419) (lf 125356405981236))) (node (node (lf 873787397950718084) (lf 11879686309) (lf 14966972615) (lf 69827176415294)) (node (lf 13892968591) (lf 32988905898004) (lf 68725987057741) (lf 3326257)) (node (lf 14832607381) (lf 1432213955031851066) (lf 59930162520133) (lf 9664552976)) (node (lf 125905692565637) (lf 118211393151111) (lf 139104127590573) (lf 138551351017536))) (node (node (lf 13221798021) (lf 4058562945784431820814) (lf 123709085556881) (lf 141304358772929)) (node (lf 1543675923) (lf 12953526441) (lf 69825498701903) (lf 3211591)) (node (lf 14966841495) (lf 17114325167) (lf 468430992672604198) (lf 14362632278)) (node (lf 8486285992611741450374) (lf 57179973910536) (lf 17248936113) (lf 16912449603))) (node (node (lf 11208417415) (lf 35737416605713) (lf 52232641470535) (lf 3293443)) (node (lf 3556941829) (lf 104466222637210) (lf 14967070935) (lf 3293533)) (node (lf 1843361) (lf 9445602264933595545760) (lf 8121032805) (lf 11274838056)) (node (lf 101716168319113) (lf 1925339) (lf 2072825) (lf 136354475212896)))) (node (node (node (node (lf 548871) (lf 138555109113976) (lf 548871) (lf 548871)) (lf 1925293) (lf 5436465223) (lf 68727664902236)) (node (lf 95117487743109) (lf 3959857203) (lf 6376087635) (lf 3227943)) (node (lf 1476558856) (lf 12953559213) (lf 141302345474257) (lf 3252619)) (node (lf 55528088969221) (lf 112163408068740) (lf 1958123) (lf 136351522422836))) (node (node (lf 4630585349) (lf 11611185293) (lf 8781650092566125265038) (lf 140754602934462)) (node (lf 44533509398537) (lf 12819308711) (lf 15101305051) (lf 3277107)) (node (lf 990895282853200020) (lf 12953575611) (lf 59930162274341) (lf 139647641436176)) (node (lf 56628003282983) (lf 1035941177349128326) (lf 69826438291503) (lf 15033172035))) (node (node (lf 4764803079) (lf 16040468655) (lf 712787) (lf 141304224555201)) (node (lf 5570224147) (lf 136902151184553) (lf 12913288357932669026382) (lf 3162443)) (node (lf 999903581619568790) (lf 35738356260913) (lf 130857454854342) (lf 15436374118)) (node (lf 26940786647049) (lf 745551) (lf 1153052362330144944) (lf 123159664394326))) (node (node (lf 1122313) (lf 106114751783081) (lf 47834259308566) (lf 3178765)) (node (lf 1237015) (lf 68723570860085) (lf 17114587351) (lf 3293535)) (node (lf 12953329809) (lf 1597507) (lf 15638257893) (lf 125355600674856)) (node (lf 8560118009301034123428) (lf 6241787981) (lf 2072757) (lf 15301697636)))) (node (node (node (lf 1106053) (lf 1417261) (lf 7449731143) (lf 68726725247036)) (node (lf 13758472325) (lf 1482805) (lf 14832853147) (lf 3162411)) (node (lf 1269907) (lf 16980091061) (lf 8302034753247350751392) (lf 92368640737296)) (node (lf 88255274378863047984037892) (lf 6912860231) (lf 13429720636300764741676) (lf 13087801408))) (node (node (lf 10000343173) (lf 1433647) (lf 53331750412305) (lf 17249067261)) (node (lf 2951695233922430500872) (lf 104465954029718) (lf 16980386013) (lf 3277117)) (node (lf 14966595735) (lf 17114341567) (lf 486445941139210276) (lf 12080930868)) (node (lf 11745435815) (lf 4765294601) (lf 17114718439) (lf 15435874371))) (node (node (lf 4764917767) (lf 12819226767) (lf 5839151123) (lf 17248821441)) (node (lf 84672462880915) (lf 4094124083) (lf 15101321435) (lf 3293515)) (node (lf 1318945) (lf 292768064666468384) (lf 130857387475110) (lf 16643981347)) (node (lf 468400752277356552) (lf 12175328519692063703106) (lf 1153051262549885104) (lf 15772336214))) (node (node (lf 2751537157) (lf 11879702673) (lf 122060287959238) (lf 3293463)) (node (lf 1237139) (lf 68723570810925) (lf 53332690051105) (lf 3342691)) (node (lf 1335331) (lf 811075) (lf 15638257833) (lf 136350717116456)) (node (lf 8560118009301034107016) (lf 7315628109) (lf 16712016089) (lf 139653278580836)))) (node (node (node (lf 1335431) (lf 4094009381) (lf 14027448519) (lf 69827243663423)) (node (lf 9731956871) (lf 33538661720085) (lf 68725987057755) (lf 3309867)) (node (lf 14698373275) (lf 69823350956091) (lf 9445746396616225063072) (lf 117657408552976)) (node (lf 99517145063557) (lf 56630687948871) (lf 15906676909) (lf 126456722931776))) (node (node (lf 11074117765) (lf 4228243495) (lf 15101206735) (lf 141304358969569)) (node (lf 7674638256168252850316) (lf 12752044182) (lf 53332690034775) (lf 3277119)) (node (lf 12819062927) (lf 1564859) (lf 61029808365607) (lf 1597475)) (node (lf 127004935774343) (lf 7046995977) (lf 17114718383) (lf 1597547))) (node (node (lf 11208302727) (lf 26941189333009) (lf 6174687252) (lf 3195139)) (node (lf 3556941843) (lf 4501284810151336230938) (lf 140202833862863) (lf 3293521)) (node (lf 53330676293649) (lf 35738154827808) (lf 57731273498665) (lf 17046683683)) (node (lf 128104984289447) (lf 1695939) (lf 811091) (lf 125359358771296))) (node (node (lf 2751602697) (lf 106114751766673) (lf 122060220711062) (lf 3326241)) (node (lf 14429642887) (lf 106115557187765) (lf 436900847076114464) (lf 3309933)) (node (lf 811043) (lf 630853) (lf 16712016041) (lf 12080144436)) (node (lf 385059) (lf 15906513101) (lf 8389615707) (lf 138553901154406))))) (node (node (node (node (node (lf 155653) (lf 16913358972) (lf 155653) (lf 155653)) (lf 1433773) (lf 15906480269) (lf 68727732019293)) (node (lf 92368171745412) (lf 11879653521) (lf 1794139) (lf 3326245)) (node (lf 2214780937) (lf 106115557138605) (lf 141302345490641) (lf 3285391)) (node (lf 55528357437477) (lf 6778626117) (lf 876643) (lf 126455917625396))) (node (node (lf 1089541) (lf 12685025453) (lf 16040714439) (lf 69826371108926)) (node (lf 927837190414786694) (lf 12685090997) (lf 8389369933) (lf 3162419)) (node (lf 14832607373) (lf 1432213955031851054) (lf 59930162520101) (lf 15771762704)) (node (lf 6641602578041397330052) (lf 127007486173319) (lf 9298226494919463764140) (lf 139650862661696))) (node (node (lf 1105927) (lf 11879702695) (lf 14027432081) (lf 17249050873)) (node (lf 3422724115) (lf 16711688377) (lf 69825364451415) (lf 3227975)) (node (lf 14966841487) (lf 2089151) (lf 495453140528185382) (lf 15033720928)) (node (lf 1384489) (lf 647245) (lf 17248919785) (lf 16913031292))) (node (node (lf 13355901063) (lf 35737416572945) (lf 52232641372183) (lf 3318163)) (node (lf 12147925139) (lf 1548349) (lf 17114587355) (lf 3342685)) (node (lf 12953329809) (lf 9445602264933595480224) (lf 66527500738601) (lf 13087604776)) (node (lf 101716705222793) (lf 1053962173398220994) (lf 2040037) (lf 138553498501216)))) (node (node (node (node (lf 286739) (lf 139654620758136) (lf 286739) (lf 286739)) (lf 1925295) (lf 6376005711) (lf 68727664902204)) (node (lf 11611021453) (lf 3557187603) (lf 8255168603) (lf 3260711)) (node (lf 2147663880) (lf 139101174472877) (lf 123709890896033) (lf 3187075)) (node (lf 55528894341157) (lf 125357547602052) (lf 1941613) (lf 138550545711156))) (node (node (lf 2483200005) (lf 15906349229) (lf 1712209) (lf 1153061708313116862)) (node (lf 44533509529617) (lf 12819308695) (lf 16980353243) (lf 3309875)) (node (lf 990895282853200012) (lf 140200686117051) (lf 486445941139456068) (lf 11274616867)) (node (lf 56627600613383) (lf 1035945575395639430) (lf 13503584176538450182222) (lf 15033983072))) (node (node (lf 1543626759) (lf 12819226791) (lf 745555) (lf 17249018081)) (node (lf 10134659219) (lf 1116998273120764072) (lf 12913288357382577635406) (lf 3195211)) (node (lf 999903581619568782) (lf 35738356260897) (lf 130857454854310) (lf 1925155)) (node (lf 468400752277372964) (lf 876623) (lf 1071986469257216176) (lf 125358687682646))) (node (node (lf 2751537159) (lf 11879702697) (lf 51682885550102) (lf 3244303)) (node (lf 5838659603) (lf 35738221977645) (lf 17114587343) (lf 3318163)) (node (lf 15100813457) (lf 565315) (lf 136904835916005) (lf 126455112319016)) (node (lf 8560081976655523119240) (lf 7315529805) (lf 1876149) (lf 15772450916)))) (node (node (node (lf 1335429) (lf 3288703013) (lf 5302181903) (lf 1153060608667254972)) (node (lf 13758734477) (lf 33538661834789) (lf 122060556427418) (lf 3195179)) (node (lf 1532059) (lf 16980091053) (lf 9445746397716005191840) (lf 98965710602256)) (node (lf 88255274414894044026257412) (lf 6912925767) (lf 13429788191944845393964) (lf 117660629778496))) (node (node (lf 11074084997) (lf 3288719399) (lf 6510223437) (lf 141304359002337)) (node (lf 114910844559501) (lf 12752191654) (lf 16980353229) (lf 3326269)) (node (lf 10403111055) (lf 12953575599) (lf 1062977070777794724) (lf 12885426211)) (node (lf 96218610196615) (lf 5436399625) (lf 16040911055) (lf 15436636262))) (node (node (lf 4765048839) (lf 8781505959783715618958) (lf 6241804309) (lf 9482770506747171569856)) (node (lf 1220629) (lf 8254890043) (lf 123710025162959) (lf 3342667)) (node (lf 4362346513) (lf 35738289143856) (lf 1908841) (lf 16644333688)) (node (lf 97318121824421) (lf 1695949) (lf 1007715) (lf 136353804124246))) (node (node (lf 73733) (lf 106114751766697) (lf 999917878962077846) (lf 3326231)) (node (lf 14429642899) (lf 11658630518499585720364) (lf 53332689952801) (lf 3178861)) (node (lf 303139) (lf 1614019) (lf 136904835915945) (lf 138549740404776)) (node (lf 385069) (lf 6241755149) (lf 16711884985) (lf 15435915366)))) (node (node (node (lf 1597575) (lf 3020201997) (lf 14966989007) (lf 69826438225983)) (node (lf 11745239183) (lf 32988906012708) (lf 8389369947) (lf 3326251)) (node (lf 14698373275) (lf 69823350956079) (lf 6913040483) (lf 123154966773776)) (node (lf 125906229469349) (lf 56630687883271) (lf 16980484301) (lf 12885778496))) (node (node (lf 13221601413) (lf 3154436111) (lf 123709085573265) (lf 141304358969537)) (node (lf 7674638256168252850312) (lf 12953526453) (lf 69825498701915) (lf 3309887)) (node (lf 14966546575) (lf 17114325179) (lf 61029808136231) (lf 1335363)) (node (lf 11745419399) (lf 57179973926980) (lf 140203773255855) (lf 1925315))) (node (node (lf 13355786375) (lf 35737416622097) (lf 5503483924) (lf 3227907)) (node (lf 3556941829) (lf 12819341499) (lf 15101321423) (lf 3342673)) (node (lf 1297089473536073744) (lf 141300197728441) (lf 8121032807) (lf 17046986878)) (node (lf 101716168335497) (lf 1794255) (lf 811059) (lf 126458870415456))) (node (node (lf 335881) (lf 12953460909) (lf 136904298930391) (lf 3178789)) (node (lf 1761431) (lf 12953559227) (lf 53332622934048) (lf 3342701)) (node (lf 1351843) (lf 6778626117) (lf 1117020816129425576) (lf 13087703092)) (node (lf 483375) (lf 14832738501) (lf 8389615675) (lf 139653412798566))))) (node (node (node (node (node (lf 155655) (lf 17046683755) (lf 155655) (lf 155655)) (lf 1417379) (lf 8707854109071898083468) (lf 68727731888189)) (node (lf 1207006484530044932) (lf 12953460881) (lf 6376104027) (lf 3162407)) (node (lf 2214764553) (lf 12953559221) (lf 123709890961617) (lf 3309935)) (node (lf 29139809902597) (lf 6778560517) (lf 1007723) (lf 12080472116))) (node (node (lf 1409359877) (lf 15906250925) (lf 13893165199) (lf 140754603065566)) (node (lf 1187857) (lf 101716973625493) (lf 12839492374438441861196) (lf 3195187)) (node (lf 846764701211852940) (lf 1432213954964701230) (lf 55531981545509) (lf 136349106503696)) (node (lf 8412490009117514285188) (lf 127008023044231) (lf 1957999) (lf 14362001475))) (node (node (lf 1543577607) (lf 12819243183) (lf 15101206673) (lf 17249050849)) (node (lf 1812127763) (lf 16711622825) (lf 69825364418639) (lf 3293511)) (node (lf 855771900466610318) (lf 17114325167) (lf 128108608413863) (lf 15301640227)) (node (lf 26940786663461) (lf 630851) (lf 17248886961) (lf 17046683715))) (node (node (lf 13356032135) (lf 11215841098488869093392) (lf 51682885648454) (lf 3326211)) (node (lf 12147925125) (lf 35738222026805) (lf 140202699579599) (lf 3211615)) (node (lf 15100813457) (lf 9445602264933327044768) (lf 7047258153) (lf 117659019165736)) (node (lf 128105521225897) (lf 1679437) (lf 2039989) (lf 139653010145376)))) (node (node (node (node (lf 548883) (lf 139654889193596) (lf 548883) (lf 548883)) (lf 1925307) (lf 7449747535) (lf 68727664771132)) (node (lf 13758505101) (lf 3959840787) (lf 4501428942933745877018) (lf 3309863)) (node (lf 2147647496) (lf 16980123837) (lf 141302345441489) (lf 3219847)) (node (lf 55528894275589) (lf 1630279) (lf 68726792429645) (lf 139650057355316))) (node (node (lf 4630683653) (lf 15906218125) (lf 6510223439) (lf 1153061708313116862)) (node (lf 1771031555610981269512) (lf 12416508055) (lf 139103322218701) (lf 3178813)) (node (lf 990895282853150860) (lf 12953575599) (lf 486445941139456036) (lf 11275624488)) (node (lf 10846892702916925472774) (lf 5436399685) (lf 13503516619794991923246) (lf 15301640259))) (node (node (lf 4764852231) (lf 11745419407) (lf 679955) (lf 17249018049)) (node (lf 10403094675) (lf 1531963) (lf 123710025195735) (lf 3244363)) (node (lf 999903581619536014) (lf 35738356162593) (lf 127558852591782) (lf 1335403)) (node (lf 468396903785332744) (lf 745539) (lf 1153052362329948336) (lf 126458199326806))) (node (node (lf 73735) (lf 106114751783057) (lf 122610110881991) (lf 3162391)) (node (lf 5838659591) (lf 68723839311925) (lf 1843297) (lf 3342687)) (node (lf 15101075617) (lf 581699) (lf 128108608659625) (lf 11275165736)) (node (lf 8560118005452542083208) (lf 6241755205) (lf 2039929) (lf 136354743648356)))) (node (node (node (lf 1597573) (lf 4094042157) (lf 7449862223) (lf 2089087)) (node (lf 918828891648401540) (lf 33538661834773) (lf 1810525) (lf 3244331)) (node (lf 1794203) (lf 9298023808194401697964) (lf 9445746397716005126304) (lf 105562780467216)) (node (lf 99517413531813) (lf 5839052807) (lf 16980484325) (lf 123158187999296))) (node (node (lf 13221568645) (lf 4228259887) (lf 6510223377) (lf 141304359002305)) (node (lf 6493974569610265067656) (lf 12752191638) (lf 1135030266232520908) (lf 3211583)) (node (lf 12819062935) (lf 140200686117039) (lf 1892455) (lf 12886237248)) (node (lf 11342766215) (lf 7047012361) (lf 16040911023) (lf 876611))) (node (node (lf 2582715319200744800263) (lf 1450033) (lf 6241689621) (lf 3162371)) (node (lf 3556941843) (lf 4228341811) (lf 140202833862871) (lf 3178833)) (node (lf 6509830161) (lf 35738289143840) (lf 66527500755045) (lf 16912449571)) (node (lf 101716168335525) (lf 1679555) (lf 1007699) (lf 138552827412566))) (node (node (lf 2751602697) (lf 97318390276241) (lf 122060287959190) (lf 3162395)) (node (lf 14429642899) (lf 11658900736126696767532) (lf 53332555735073) (lf 3195245)) (node (lf 319523) (lf 1630403) (lf 16712016101) (lf 139649252048936)) (node (lf 483373) (lf 14027432133) (lf 1153058409375531192) (lf 15772467302)))) (node (node (node (lf 1335443) (lf 7315234853) (lf 16040730831) (lf 69827176546398)) (node (lf 13892722831) (lf 32988906012692) (lf 6510321741) (lf 3178801)) (node (lf 10403094669) (lf 1432179870104240174) (lf 106993846205060452603936802) (lf 125353990062096)) (node (lf 125905424130181) (lf 98531217821735768159698950) (lf 16980484269) (lf 15772155968))) (node (node (lf 11074183301) (lf 7449468967) (lf 14027448465) (lf 17249067233)) (node (lf 7674638256168252833928) (lf 12416622761) (lf 53332690001999) (lf 3326271)) (node (lf 14966841499) (lf 17114325179) (lf 495453140528414790) (lf 1597603)) (node (lf 15503581351) (lf 57179302821896) (lf 9372022478413690945710) (lf 16643981379))) (node (node (lf 11208351879) (lf 35737416605737) (lf 6174572564) (lf 3252619)) (node (lf 172037) (lf 12685107355) (lf 17114603743) (lf 3178845)) (node (lf 1319057) (lf 7121298999747529801888) (lf 66527500754985) (lf 98967321215016)) (node (lf 128105521160359) (lf 1925327) (lf 679987) (lf 15033262176))) (node (node (lf 92918464454791) (lf 11879686289) (lf 15034163414) (lf 3227941)) (node (lf 14429642887) (lf 139101174472891) (lf 53332622835744) (lf 3162479)) (node (lf 1368227) (lf 827461) (lf 1925227) (lf 117659824472116)) (node (lf 876591) (lf 15906480325) (lf 8523833435) (lf 16643981419))))) (node (node (node (node (node (lf 286727) (lf 17047576702) (lf 286727) (lf 286727)) (lf 1532077) (lf 1695823) (lf 68726792364093)) (node (lf 9731940485) (lf 7084346957107568115856) (lf 8255152219) (lf 3211559)) (node (lf 2147663892) (lf 139101174472885) (lf 141302345474265) (lf 3342703)) (node (lf 55528894308389) (lf 125907840311429) (lf 1941739) (lf 15772057652))) (node (node (lf 2483101701) (lf 12684992677) (lf 14966972559) (lf 140754603065534)) (node (lf 44532435656713) (lf 846777897163456660) (lf 139103322218715) (lf 3227955)) (node (lf 990879889287708812) (lf 12953575611) (lf 57731139018789) (lf 138548129792016)) (node (lf 1368103) (lf 963883583311200390) (lf 69826438291535) (lf 14362894422))) (node (node (lf 2617319431) (lf 11879702671) (lf 1008921229322190992) (lf 17249050817)) (node (lf 3422740499) (lf 106115288703145) (lf 12913153249393756520526) (lf 3342663)) (node (lf 999887088542466190) (lf 1581121) (lf 131407143297191) (lf 15302156388)) (node (lf 22542605918217) (lf 745549) (lf 1153052362330144976) (lf 17047249022))) (node (node (lf 7305658333200028598407) (lf 11215908654132681342992) (lf 51682885648406) (lf 3350935)) (node (lf 98966046916740) (lf 68723839311931) (lf 14967038159) (lf 3277151)) (node (lf 15101075617) (lf 9445602263833815416992) (lf 8121032745) (lf 123156577386536)) (node (lf 6789194545579406164104) (lf 5436448837) (lf 2072805) (lf 126459138850916)))) (node (node (node (lf 9518817198302440767492) (lf 1053944579064430754) (lf 6375989319) (lf 563017030879117372)) (node (lf 11610988677) (lf 11289668610479358230546) (lf 14967087323) (lf 3326247)) (node (lf 155037179535378) (lf 12685058221) (lf 9445746397716005191888) (lf 10939924496)) (node (lf 88253503491431971867082756) (lf 5839118407) (lf 68726792429613) (lf 12885450816))) (node (node (lf 4630814725) (lf 8707709976289488437388) (lf 5436465169) (lf 140203706269886)) (node (lf 2951623176328392572936) (lf 12819161239) (lf 15101305037) (lf 3244349)) (node (lf 12819112087) (lf 1581247) (lf 468429893160960036) (lf 12080021539)) (node (lf 10847144907794593103878) (lf 7047012421) (lf 13503584176538449985582) (lf 15302418532))) (node (node (lf 2617434119) (lf 16040452263) (lf 6107619411) (lf 141303956119745)) (node (lf 10403111059) (lf 4228358203) (lf 140202833862875) (lf 3260747)) (node (lf 999903581216882830) (lf 35738221944865) (lf 1071984270166769830) (lf 1925283)) (node (lf 468400752277372936) (lf 876635) (lf 1153052362061512880) (lf 14362173526))) (node (node (lf 2751537159) (lf 12953460911) (lf 119311441649815) (lf 3277079)) (node (lf 1252047976952643590) (lf 68723839311917) (lf 53332690051153) (lf 3309923)) (node (lf 123708011454609) (lf 680003) (lf 16712016103) (lf 15771959336)) (node (lf 8560118009301034123400) (lf 7315497029) (lf 17249018073) (lf 138553766936676)))) (node (node (node (lf 1204359) (lf 7315267629) (lf 7449731087) (lf 69827243663455)) (node (lf 1216014783430647814) (lf 29140480991253) (lf 6510321755) (lf 3260715)) (node (lf 14698111123) (lf 1564735) (lf 9445746397715736690848) (lf 13087408144)) (node (lf 125905692598437) (lf 6912794631) (lf 15906676941) (lf 125357211287616))) (node (node (lf 10000375941) (lf 7449485359) (lf 12396644407632502292496) (lf 17249067257)) (node (lf 7674566190327676371080) (lf 12349390998) (lf 1826911) (lf 3244351)) (node (lf 14966546583) (lf 17114341567) (lf 61029808365639) (lf 548899)) (node (lf 15503532199) (lf 5436383241) (lf 17114718415) (lf 1925187))) (node (node (lf 10134560903) (lf 35737416622121) (lf 6174687300) (lf 3187075)) (node (lf 172051) (lf 3959840795) (lf 15101321431) (lf 3211601)) (node (lf 6510092321) (lf 35738289045536) (lf 7047274597) (lf 16912769148)) (node (lf 101716705222823) (lf 1925325) (lf 1007667) (lf 139652339056726))) (node (node (lf 139273) (lf 11879686313) (lf 118761685827734) (lf 3211553)) (node (lf 1237127) (lf 11658900734477227950124) (lf 53332622934096) (lf 3244397)) (node (lf 417827) (lf 1613893) (lf 15638241449) (lf 105565196386356)) (node (lf 876589) (lf 14832771277) (lf 8523849851) (lf 136354877866086)))) (node (node (node (lf 1597587) (lf 7315365933) (lf 14027448463) (lf 69827176546366)) (node (lf 13892706439) (lf 29140413874196) (lf 8389402717) (lf 3211569)) (node (lf 12684845197) (lf 11732696719620923932718) (lf 1876069) (lf 126453501706256)) (node (lf 99517413499013) (lf 127008023109831) (lf 15906480301) (lf 136352327729216))) (node (node (lf 13221666949) (lf 7449600047) (lf 15101206733) (lf 17249067201)) (node (lf 1204243) (lf 16711622837) (lf 69825498701911) (lf 3350935)) (node (lf 12819030159) (lf 1564847) (lf 495453140528414758) (lf 14362001443)) (node (lf 15503515783) (lf 57179973926920) (lf 16040960177) (lf 16644595832))) (node (node (lf 13355835527) (lf 26941055115281) (lf 1761367) (lf 3260675)) (node (lf 434197) (lf 12819325083) (lf 140202699612375) (lf 3277149)) (node (lf 1581217) (lf 9445602264933595545776) (lf 7047274537) (lf 105564391079976)) (node (lf 101716705222821) (lf 1794243) (lf 67076786634802) (lf 15772418144))) (node (node (lf 92918464454789) (lf 106114751733905) (lf 16644776150) (lf 3260709)) (node (lf 2214780949) (lf 12685107381) (lf 53332488618016) (lf 3211631)) (node (lf 1351717) (lf 565253) (lf 893035) (lf 123157382692916)) (node (lf 876603) (lf 13758931085) (lf 8523833403) (lf 16644923512))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9a407c39308c9 0x2046072819f061e 0x204e0728199054d 0x119a40ac5f70c41) (w 0x8a409248178892 0x175422b4227844e 0xcd410748198c12 0x1754310432b8656)) (q (w 0x5340318428866b 0x926122824909b6 0xa7240dc3ff0129 0xe4c235481d81be) (w 0x189c12782b8903f 0xc04189820f0682 0x1dc08548218c26 0x136c26883e29047))) (q (q (w 0x209e2248458904b 0x20a608880e30249 0x2022345c7030d15 0x1e82415c5e50bd2) (w 0x83a416c7e302ce 0x14f2417c3290666 0x59c3cf48318a36 0x1c3436548338fc2)) (q (w 0x13743208512906b 0x20e61a182b0906f 0xad241dc5d90a5d 0x135c23a483d8686) (w 0x66c3f5820e907f 0x1f620cdc17b032a 0x9cc10748418aaa 0x21162f0878a9087)))) (q (q (q (w 0x165430948478bca 0x198e33186709093 0xf4434c86eb0da1 0x17843c446718402) (w 0x6d415b484b8bd2 0x213e140835e909b 0xad2428c195054d 0x199c34d4853862e)) (q (w 0x6d4158469b8402 0x176c2974855865e 0x19ce333867290af 0x82110c221041d) (w 0x184a3dfc7530f7e 0x83a42cc4b30b36 0x162c309433b8676 0x2176224845a90b7))) (q (q (w 0x116a42fc5fd0c41 0x1a6410048618bba 0x218e21185bc8d33 0xd9208bc1170925) (w 0x9dc2e848658502 0x5f415b48678b3a 0x21ae326879290d3 0xbb4436c5f70c19)) (q (w 0x21c62eb860c90df 0x1192439c5dd0539 0x20d437f4875897e 0x21e62d6887787a2) (w 0x1a5443dc7090cb5 0x21ec366487d801e 0x182a43dc3d1001e 0x174c296487f8b16))))) (q (q (q (q (w 0x220e1be84569103 0x124a442c44910e9 0x83a443c1150956 0x14ba180c3010626) (w 0x199c3324889830e 0x19a438586c88ccb 0x14aa333c08507a2 0x223622b888b8bb2)) (q (w 0x1832447c1870395 0x1594297489185da 0x13a43124893830e 0x225e0ab84fa912b) (w 0xdf43cb48998eee 0x227606f84589137 0xf8a44fc49f112d 0x173c2e484190b3e))) (q (q (w 0xaa431348a186ea 0x173c11285c69147 0x229e1a18626914b 0x11b431248a98a8e) (w 0x22942d1446d8bea 0x10841d345a38b8e 0x11f42fa48ab8c4a 0x55c1768358915b)) (q (w 0xafc3c9877d115f 0x10642e782550586 0x22ce27084749163 0xd9c1b28309105d) (w 0xd8245bc15f116b 0x22e6107882f05f6 0x73245dc0e90215 0x61c03d88bd8aca)))) (q (q (q (w 0x230621584fe917f 0xd82461c5f70c11 0x196c00748c582be 0x178c3f8465b8cba) (w 0x177422c465d830e 0xa7a464c0df118f 0x1dd406f88c90cba 0x197645481b7093e)) (q (w 0x11f41d388b10be9 0x151403284ed06ea 0x37c24f88270a8e 0x22c61be845c9153) (w 0x90c1af48c98f2e 0x5a422348cb8496 0x173c2e4836707f2 0x111c2e348cd89da))) (q (q (w 0xa1410783d70b0e 0xad419388cd04f6 0xb0c2fa846f1196 0x5f427685e31192) (w 0xbb417185470a8a 0x197424f85f70c1a 0x1976454839f01be 0xad2454c8c7053d)) (q (w 0x17d423788c7865e 0x10ac2e348cb8586 0x233e0ab810c919b 0x234603d85650779) (w 0xef2469c1130291 0x1ec2b288d586fa 0x178c3ae878111af 0x19740db838d0bca)))))) (q (q (q (q (q (w 0x23661be87808cbb 0x1c1a46dc38d11a1 0x3a408348dd8d36 0x23861f7860891bf) (w 0x22442f185e511b1 0xe2a471c49f0bee 0x1ec0e740418082 0x1e0446d875c91cb)) (q (w 0x239e468875c91b7 0x22442f188e311b5 0x17940db85f7093e 0x238e326877691b7) (w 0x187a474c0df08b9 0x21f410048eb862e 0x37c32688c890fb 0x236c2f188e3093e))) (q (q (w 0x10d427f48db8cba 0x23be2eb829c91db 0x224644882ed01be 0x1e8a478c75f0eba) (w 0x18dc3c648f38c6e 0x236c32688f291eb 0x197424f82911122 0x1a5634a820091e7)) (q (w 0x23de22c85d50c11 0xef247cc5d30a55 0x1b341e848fb80f6 0xbe617c820e8d9b) (w 0xbfe18782ff041d 0xbfa46dc5e511b5 0x175430648fd8f3a 0x23d2480c45711ff)))) (q (q (q (w 0x197447988db0bca 0x23ce1be88e891b7 0x23d631b86431019 0x240e27181150925) (w 0xa7a482c0690219 0xcc041490790c2 0x242e06f829e9213 0x243603d80770e21)) (q (w 0x1882487c2bf0569 0x127422b49118bae 0x195c32a800e9227 0x195e06f810c8cab) (w 0x6dc3b9807b108e 0x1514465491582ae 0x232e48a87a10c9a 0x232a48ac32f06b9))) (q (q (w 0x18b2465c8db0bc2 0x21d425b880d11ea 0x18b62a3838d08ca 0x18b246dc2e306b9) (w 0x112443a880d0686 0x18b646587d5071a 0x209a48bc3310c4d 0x246e24f891981be)) (q (w 0x238e2f2834711c5 0x18ba48ec0e908d5 0x248625b891f8686 0x55c442878d09f6) (w 0xe3448d88e30eee 0x238e2f2849f0a8e 0x238c3be889110d5 0x242a435c5e5093e))))) (q (q (q (q (w 0x1972471c17302ee 0x18b6465862d10d6 0x41a32ec11507c5 0x18b2435c0e901a6) (w 0x1124234462d8bc2 0xe9e1ba83a69197 0x8fc2d6831911b9 0x22f246ec61d0c42)) (q (w 0x1ec08548bd830e 0x248e25f84fa9237 0x21fa492c0db0219 0x22c05c487f85da) (w 0x24a6438829c924f 0x2e233ac70b0ce9 0x10d427e492b84fa 0x24be03d810c925b))) (q (q (w 0x24c63b284bf0ee9 0x1d7a499c11101a1 0x3340a34935836e 0x24de24f860c819b) (w 0x1b9249cc26306b1 0x132c41ac3d1106a 0xb7616e83148997 0xbe249dc24d0145)) (q (w 0x151c45142f98606 0x228c23688aa9147 0x151c2a2806506ea 0x178c46b87f088db) (w 0xe3423681b70eea 0x524212865c88db 0x15161ba8825029a 0x11b4316864b0fc9)))) (q (q (q (w 0x14b2236c46d0c6e 0x172232ec29f0bb6 0xd921fcc5cf07f2 0x22c09645cf84de) (w 0x22ae07a84769147 0x18a249ec16d0259 0x200c17c493f89aa 0xc241074941860e)) (q (w 0x137431442fb85f6 0x251644d845a9287 0x251e0318065056d 0x25262d385a90ce1) (w 0x17d24a5c5d90a81 0x192c2fa494d8ade 0x9ec13788b8929f 0x9bc17c48b9916a))) (q (q (w 0x1dec3c3882492a3 0xd9c13d882e904b 0x236422d495386c2 0x134c28b49558892) (w 0x12bc28c49578872 0x256e18b881492b3 0x20ba4aec64b1299 0x257e1b0836704f2)) (q (w 0xb824b0c1bd0565 0xcc415949638226 0xc401982a692cb 0x25a61c9846892cf) (w 0x1892110c2450441 0x1994007496b8b62 0x25b60df82b68ccb 0xd9c1b2832d05f1))))))) (q (q (q (q (q (q (w 0x25c604d814c92df 0xada19dc3410675 0x14fa125c2b50496 0x135423a49738a36) (w 0x25de32287a092eb 0xcfc158824d0299 0x25ee22280bc92f3 0xe4c4bec51b0a81)) (q (w 0x260619882b492ff 0x260e02c805d0169 0x26160b3882f06c9 0x173a4c3c3931195) (w 0xc2c17e820f065a 0xc2c17e820e8b9f 0x262e19782b09313 0x254a4c6c5f70c3d))) (q (q (w 0x1fba4a8c96f12a2 0x8a40d2496f86fa 0xec40d40398072 0x206e02e893a8453) (w 0x16f201cc17b0071 0xdd41d445bd8b12 0xe261b983888753 0x7021c5c3730715)) (q (w 0xdd41d541c182fa 0x6960bd81a48757 0x218a0d1c17b0345 0xdcc02048638b12) (w 0x24ee15d89808083 0x164a110c17b0441 0x15fc2c845938afe 0x6b60ba81ac8b23)))) (q (q (q (w 0xa3a0d7c175035d 0xdb41ce428f82ee 0x63e0b9818e873b 0x16aa2d7c5810b5d) (w 0x16042d645ab8b02 0x14762c1851c8b5b 0x64a0c8c1730321 0x3dc42a419382e6)) (q (w 0x23f639a88fc90ab 0x22824bfc55712fd 0x5842a248a18412 0x25262c089488a8b) (w 0x3a123c2470491 0x196400742498cc2 0x3e32f800e8cb3 0x80232fc6910401))) (q (q (w 0x1a5c10046618d26 0x1a46353828e8403 0xa3a349c6a9051d 0x1aac14746978d4a) (w 0xa3e351828e8d4b 0xf42351c6c907a1 0x1b3c1e846a78d96 0x1aae36883d08d53)) (q (w 0x14721e8c6d307a1 0x1bbc28e46c98de2 0x19b6385866c8a3b 0x1bf2342c70b0d09) (w 0x1c2c32f46cb8e16 0xa3e385828e8cbf 0x1bd2351c70b0d45 0x1c3432c46cf8e1a))))) (q (q (q (q (w 0x198638686608cb3 0x1a9a34bc70d0d2d 0x1c2433e46a78e1a 0x1a2638486888cfb) (w 0x1a42361c7090d85 0x1c0c33f46918e12 0x3e381800e8cff 0x1aa2100c7030401)) (q (w 0x1bac36246a98e06 0x1b4637586d88d8b 0x1ba2369c6eb0dc1 0x1bac12446d98dd6) (w 0x1aae37586aa8493 0x1a0a35ec6bf0d79 0x1afc34746838d7e 0x1ace35f86b28d1f))) (q (q (w 0x1a8233cc6bf0cf1 0x1eec01046a18d7e 0xf661ec80208d7f 0x821b9c3730041) (w 0x1ee401046e18e72 0xda61b480208dd3 0x821bac3750041 0xf7c01043d587aa)) (q (w 0x1bae3b1802087bf 0x82377c7af0041 0x1f0c01046f18f22 0x1bf63e380208deb) (w 0x82381c7a70041 0x1eac01047098f66 0x1c363bd80208e17 0xf8a010c7170041)))) (q (q (q (w 0x1cf41f1401f803e 0x5600a83e28e2f 0x1c5a00dc01b07c5 0x1d3c35f43e38e9e) (w 0x1b860b886e08d7f 0xda2374c74d0dd1 0xb0442a43698e76 0x1b260bc86c88e2f)) (q (w 0x1baa28ec1790a39 0x1d1c37746eb8e5a 0x1bc639a86f08ddf 0x1bf237ac7570de9) (w 0x1d0438146fd8eb6 0x1c263a487088e07 0x1c32385c7430e15 0x1c3c010470d8e62))) (q (q (w 0x19760c3865c8043 0xa6a387c1870a61 0x1cf60c3873990ae 0x1d3e145828910f9) (w 0x1d8e150829d030a 0x5400d801f0f7d 0x6dc2a6477b8ffe 0x165c21f85c68f23)) (q (w 0x85c1f786708f4f 0x1eae296852f0afe 0x196a3d7c3930f05 0x119c2358451072a) (w 0x1ee61be87f08f67 0x1e023ddc5610fe1 0x15843f747c38ac2 0x21562d886268f8f)))))) (q (q (q (q (q (w 0x16c44c0c1b70a95 0xd924c8c577131f 0x260c15b4993865a 0xe4096498381fa) (w 0x112c43d4995854e 0x5fc2974997889a 0x115c06985d9054e 0x218414e499988ba)) (q (w 0x6a40d5887c9337 0x267607d82b490fb 0x83a4cfc1a70395 0x4aa13cc27904da) (w 0x12ec42f49a18966 0x186630c85de90bf 0x72a062c0c5021d 0x221a087c17502e6))) (q (q (w 0x3cc068488789c2 0x19ba4d1c0e30222 0x13c4d2c0ef001e 0x42c0e780dd01ae) (w 0x231a087c10f021a 0x26a615d89a781f6 0x24524d5c5210bbd 0x125c22b491582a2)) (q (w 0x125c25d84fa935b 0x26c62748628935f 0xc8a4d9c49510b5 0x177a190c32103f6) (w 0x80435843238a4a 0xcdc31449b585ee 0x26e631a84e9136f 0x1dea4ddc15d0e29)))) (q (q (q (w 0x1bc24dec4e709c2 0x26fe00a801b003e 0x1ec4e0c37d0781 0x5400d86fc9387) (w 0x18d431449c5900e 0x272619b8362938f 0x2d24e5c2bb06b9 0xad24e6c0990116)) (q (w 0x26a43cb49cf8576 0x245615d891493a3 0x1d124e9c32f1395 0x27560b981790a5a) (w 0x20024ebc49f09fd 0x27662bf85850c16 0x8ba4edc6ad05e5 0x1614304419f833e))) (q (q (w 0x18342fc84ca93bb 0x1a64167861e93bf 0x18324f0c6ab0996 0x3e43df49e38bf6) (w 0x8dc30f49e581e6 0xdac22b49e7846a 0x8dc31149e986de 0x191c1b149eb846a)) (q (w 0x187c2d285cc93db 0x16142c0861e93df 0x27ce0af89d293e3 0x1ac085804f0399) (w 0x27de1a1862893eb 0x57c4e449f98c62 0x1b3c34f49fb8c7e 0xfac4fec2670b26))))) (q (q (q (q (w 0x3ec23b49ff842e 0x26a444d88d1071a 0x28060ab84ed0902 0x280e35186f30b25) (w 0x28162bf821707d6 0x2814503c44b1105 0x13fc27d840b13d2 0x22342f4896e940b)) (q (w 0x280a500ca01140a 0xe341df4a038afe 0x282610b8a02940b 0x1a724e4c63f1391) (w 0x14c2505c2670cbe 0x1a8c36a4a0d805a 0x284610b8592941f 0x432509c6310c49))) (q (q (w 0x19cc1e84a15805a 0x27d429680ef0b06 0x285e2c1852c8ce7 0x1a5250cc6310c51) (w 0x287616a8a1b8d22 0x26da50fc5ad0c3d 0x1a841e84a218c7e 0x8542bf858d04ce)) (q (w 0x12ec260860913ce 0x272a511c5f710da 0x177a4e5c32f060a 0x1ed41b88a0b05a2) (w 0x279c10a836f0e6e 0x288e2fb886d1446 0xe34512c0fb08f1 0x2772513c07b077e)))) (q (q (q (w 0x13cc51349dd8afe 0x2c0774a27896e 0x1ec338810b000e 0x8544f38a2305ce) (w 0x2774354866f10da 0x163425d84ff0816 0x16b2005c5f70c12 0x1444f085230a82)) (q (w 0x3bc00389f5009e 0x1d4086810b01ae 0x21b410a89e70016 0x1aac38286a90cde) (w 0x18242c684bb13d2 0x277427f840b0bee 0x16b428d85de800f 0x5d40b981cc8017))) (q (q (w 0x19be10a861082eb 0x281c26549e18b1e 0x27a427f840b13ba 0x16341c1888c940f) (w 0x5d2503ca071447 0xb9c4f14a2980f6 0x27260b189c893c7 0x16341f388f90c11)) (q (w 0x28b629185de9457 0x28045138007140d 0x282c4d48732800f 0x21b440a89eb059e) (w 0x289e07d8474940f 0x28c62408a2f89d2 0x54427689cb0f46 0x554503825502ae)))))))) (q (q (q (q (q (q (q (w 0x278400384fb02ae 0x1502003ca0113ba 0x8cc4b949cb80a2 0x37408649e1846e) (w 0x146c2964a0180e2 0x21a44a082a6940f 0x105429e4a338576 0x285251bc40f146b)) (q (w 0x13c4e54a1580e2 0x1e8c1a189b09397 0x7e44ff89d49473 0x275628d852a83f3) (w 0x6bc51dc07b0399 0x28360c48a0c947b 0x28cc51fc5e90f41 0x29062f488009467))) (q (q (w 0x43407480d31465 0xd043134a338216 0x12743534a438b72 0x28cc11882670d3e) (w 0x5fc10981c91482 0x291e1f88a02948b 0x1eae3d5852d03ea 0x29261f683f10a61)) (q (w 0x292e36680d70cb5 0x16b40fa831d0c3d 0x1a8438289e704ce 0xf4435585d30d72) (w 0x281c29685830d52 0x13c45228a491412 0x1e3a350c4c1090a 0x199a522c7c10c8e)))) (q (q (q (w 0x269402580af07e6 0x12e06081891482 0x12c5248a090ce5 0x42c08681750182) (w 0x1304350807504be 0x12e27884ef090a 0x104402a80d70ca9 0x177c28d85ad082e)) (q (w 0x156365810908a6 0xad41f9c2bb147d 0xc5c16a805501d2 0x1a742ff86210c3a) (w 0x62452082671416 0x5cc10981c9038a 0x85c4fe405593d6 0x199e07d82b8882f))) (q (q (w 0xc5c33381a71475 0x105c29685d30c42 0x27ac0aa80551492 0x2874206800a80ab) (w 0x1b2c22986210c3a 0x43434e85ff0182 0x29041338a0b0216 0x27ac14882130392)) (q (w 0x1c1c3478a3c8017 0x174c30e840d0b5a 0x2c4fa8a070a5a 0x13f44f589ff03f2) (w 0x28cc1f9824a8017 0x7e603a810b01d2 0x217c31085d30f55 0x7340d382b9062e))))) (q (q (q (q (w 0x5d407481f902fe 0x2c03a84310216 0x12c4f5805509fa 0x12e522800b800e) (w 0x156379866d01dd 0x1e3c295830710b5 0x2c1b583710f82 0x2e00384950096)) (q (w 0x287a025c3f11411 0x19c435383190dfe 0x14b450385d30b06 0x1a6c37d41759492) (w 0x18720fcc57f1422 0x1872133c5850b02 0xc6442f43f38ba6 0x237220bc1f90096))) (q (q (w 0x105c2968a070ba6 0x7e4296441784ce 0x188c30e83190ba6 0x105e1f48417081a) (w 0x10c65258051077d 0x43421883ed0781 0x5d40e481890216 0x13bc24284c10096)) (q (w 0x200412e825702ae 0x17fc310404b8eaa 0x10341f941758632 0x5d40fc86710a56) (w 0x72408689af08aa 0x12c27e83e9082e 0x1c2f488010eaa 0x2c12e825702ae)))) (q (q (q (w 0x284402a810a8097 0xf14297852b0392 0x24006836b06e2 0x2600581570096) (w 0x2e31886470f45 0x2c3d0863f1019 0x12e18282a68017 0x26a451c40558576)) (q (w 0xfc429543c58016 0x105e2d8862a87e7 0x272a004c0090789 0x115446843c58a36) (w 0x62406089a500a2 0x55c0e4810b021a 0x6ba218c009000e 0x1bec3438a11140e))) (q (q (w 0x43406086650cb2 0x29244fa807b039a 0x19b60ab82571236 0x146c3798685035d) (w 0x734298852f1422 0x29243368071142a 0x55c003843113ea 0x1d52004c00904ae)) (q (w 0x17a43e044318bd2 0x2621880090cdb 0x1872218c07b077d 0x19ce26084fd081a) (w 0x182a342c57f142d 0xd52350c58f042a 0x180c51646cb8632 0x23e647c860a8f57)))))) (q (q (q (q (q (w 0xf024fec6070a61 0x220435049ff886a 0x127c00446a18b1e 0x17a43f74007800e) (w 0x220622985de8013 0x2826003849f0011 0x285606b80c908b1 0x92433e819313e9)) (q (w 0x224fac6990d2a 0xa4450a89f513c6 0x28043d687450fd2 0x97412b891b02ae) (w 0x1bba4fac9d102ae 0x285600a801f0036 0x1e0038a0913e9 0x18ba337c2170cdd))) (q (q (w 0x1ec08749f58b62 0x43e003849f0cda 0x2502504c1a7039d 0x18824a0c3070eae) (w 0x13d44e14a17862e 0x1e744df410f821e 0xf9c1f5888c937f 0x25e04b80ac943f)) (q (w 0x115c2bf804f132d 0x223408581cf13d2 0x3741e08a1f085a 0xdf40e88173021a) (w 0x2b6087800700f6 0x21ea516c32f0ccd 0x113450f842d00a6 0x115c4e183bd0896)))) (q (q (q (w 0x6241be807b039e 0x1ccc3cd807b03a2 0x1ca2399c1570f1e 0x26a43994a33850a) (w 0x2b60878007015a 0x43e2bf85830a55 0x1892399c5ff0c3d 0x10f405c4a3b8b6e)) (q (w 0xe7c2144a3d813a 0x139c04e843d0b66 0x29160d382b89483 0xc5c08581cf01d2) (w 0x1c0ab835700f6 0x2062003c0ad0f2e 0x1642526c3e707d6 0x87c527c6ab0df2))) (q (q (w 0x294e38385ac94a3 0x2956045859d045d 0xd1c4e84a57905e 0x1e2b380ad000e) (w 0x2692056c5f90c19 0x28041be83bd00a2 0x1ec085810d0182 0x1f2c3d2873f0ac6)) (q (w 0xb9c36549d1800e 0x95c12e86988d97 0xbbc18d867094b3 0xd5a52dc35906ae) (w 0x6f42a54a5d8636 0x1f522dac5b514bf 0xcec3144a618bd2 0x5400d870294c7))))) (q (q (q (q (w 0x2452532c7d1003e 0x55438c8285060a 0x1c4e881570f26 0x245635c8324800f) (w 0x21c2cf827d033d 0x44c3df877b041e 0x52404c809b013a 0xd0c0ae8483029a)) (q (w 0x1d4c26589a301f6 0x1f4c3de87ff0ffa 0x13fc20584b71016 0x13fc21984350e4a) (w 0x10cc4ef419f800e 0x102c17187bd0ffa 0x13ec003819f09fe 0x274621984fe833f))) (q (q (w 0x1d4412b825d0ce2 0x13044f187bd0ffa 0xb8c43649df8976 0x13fc2198a5a94cf) (w 0x1d4426084bb13be 0x277e4f187bd0ffa 0x13ea52dc0e50249 0x1e7c24f819f13be)) (q (w 0x1ec1e0419f800e 0x29a6240847493bf 0x67e003819f1055 0x115a535c1750ce1) (w 0xcac3134a6d8896 0xef2537c63f04f6 0x146c2974a718702 0x67c4d487d294e7)))) (q (q (q (w 0xfac304419f800e 0xa140b1836294eb 0x29e604380b894ef 0x4cc25a83f70171) (w 0x21c092812d0922 0x180453489e501ca 0x1dea53dc30509da 0x2024323888710b2)) (q (w 0xa141828a4114f6 0x191c52b83629483 0x29cc0bf8a7b1012 0x1ffc3a98a410fee) (w 0xdf42b28285060a 0x296c0414a418fda 0x2e405e80990276 0x29044de808d0886))) (q (q (w 0x1c9414283050386 0x5440ab81550f3e 0x1e00387d3033e 0x270a0cfc3770779) (w 0xd1431449c38aca 0x130425d86aa868b 0x130425d86cc9483 0x296e21684fc94af)) (q (w 0x27424d6c44b1359 0x7c4e249d1893a 0x71429749c5900e 0x29f624f84fa94f7) (w 0x83a53fc0fb1079 0x11e2540c27b04de 0x2a160748a83871a 0x26664cc82e31201))))))) (q (q (q (q (q (q (w 0x1a543c2850e45 0x9c405c40078bca 0x2a2e2fb861c9513 0x2a36138809b0171) (w 0x29924b0c33f12c1 0x1dc4ff4a8f880e 0x2a46341818e93ff 0xd62549c06d0215)) (q (w 0x16342954a9585de 0xe7254cc37b152f 0xeea54dc3bb00da 0x2a6c1e04a9d8722) (w 0x2a7e51b84fc9537 0x20662c683831031 0x2a8620684090a79 0x16bc4b94a9f953e))) (q (q (w 0x98613083589547 0xad2552c1b10565 0x137c238486b90d6 0x2aa610e818e954f) (w 0x11724c7c571131d 0x14fa555c38501ba 0x18342e9862f0b4a 0x1524236854a8c5f)) (q (w 0xbb4305446d8c2a 0x24b60aa892c955b 0x5240a382510145 0x254a128c3db09a2) (w 0x16c453745cf8b9e 0x2abe2ce861294df 0x19412785470381 0x173e32385ce849f)))) (q (q (q (w 0x11dc23a84210751 0x2ace2ad876a9563 0x69c4a5c94b101d 0x207c18b80e90562) (w 0x207e1c9855b102a 0x152a0d2c1a5054d 0x1baa316c5490c5a 0x1baa55ac0f101ee)) (q (w 0x69c4bf4ab781c6 0x2aee03081c09573 0x18b255ec1a70561 0x8745014abf8ad6) (w 0x3ac07686649583 0x2b0e36683d10f66 0x63c562c67d0d99 0x2b261be852e958f))) (q (q (w 0x702565c63b0c51 0x1740a64acd8486 0x3f423b4acf8562 0x2b4e445845a95a3) (w 0x49a55bc0e5156d 0x13ea098c131026e 0x2b5624c81378972 0x19be177866f06b1)) (q (w 0x1226242848908b1 0xdb442e810108d1 0x254256bc36b06de 0x127c3d4865102da) (w 0x115c15d87b70e76 0x2b663e0836b06de 0xdbc56dc0df08b5 0x2b643bc4add86d6))))) (q (q (q (q (w 0x2b743bc85e915ba 0xd8416f822095b3 0x17dc2ef422186ce 0x2b86327851295bf) (w 0x143a571c49f13d1 0x111428a450f8c96 0x532573c64515cb 0xdb443a40a18142)) (q (w 0xdb42344ae986de 0x13643154aeb86de 0x107c0a644d98b6e 0x159c1de441f8a2e) (w 0x2bbe1b5836d15db 0xa9a578c30d0c25 0x1ec57742218442 0x28626d80a095e7))) (q (q (w 0x18aa57ac4dd0c55 0x1de257bc5b709d6 0x1dc0864af995ba 0x11d4210847695f7) (w 0x20fe23d883e95fb 0xd5a574cae90f51 0x5b428a4aff84c6 0x11c403184749603)) (q (w 0x2c1621f85189607 0x11b2583c1610a25 0x17a457c446d8b62 0x2c2603a810c95f3) (w 0xef2585c4cd0925 0x18aa586c36b06da 0x124a20ec41b083a 0x127c4484b0f8952)))) (q (q (q (w 0x2c4e04680bc9623 0xc444244b158886 0x290e3188a429093 0x11c258bc17f0a65) (w 0x15542954b198752 0x14ca58dc37106d6 0x8f42d74b1d8b32 0x285e50b82b0963f)) (q (w 0x1892590c1b7056d 0x5840a64b2389aa 0x1b443464b2580be 0x9542b881ea964f) (w 0xb4450d4b29836e 0x1ed439b8a1d06aa 0xd0c15c400d801a 0x2b742f587788e6f))) (q (q (w 0x3408283bc9437 0x8f457c87c10f56 0x2c6c297853d043a 0x286c3d6855512fa) (w 0x27a456e837106da 0x361b7836b08b6 0x1a40828b2906b1 0x181c5798b0d0ec2)) (q (w 0x14ac0bf8af90f82 0x116c4f483710a5e 0x343d8836f06d6 0x17ac3d6400d8ac2) (w 0x3656e8779001a 0x360068ad90f1d 0x258a50dc2ed06a9 0x234093433d867a)))))) (q (q (q (q (q (w 0x9a44214a1d895e 0xfc424283d09087 0x150411e81ac95f3 0x40c27e4b298a7a) (w 0x191c3094b2b877e 0x3843324b2d861a 0x127c4804b2f81b2 0x33606580cc9663)) (q (w 0x189a585c4a71615 0x1d3c14e4b338676 0x2cd6178860c8e9f 0x28c1cf842708f1) (w 0x2ce62b68790966f 0xbc414d821d0c21 0x2cf625f88169677 0x1b8259fc0f70dc1))) (q (q (w 0x3ec39f4b4181ca 0x2d1624a886c9687 0x154c51485770e55 0x2d1c5648744968f) (w 0x5ce2a9817902e6 0x1caa3a2c0fd1099 0x3ec15b4a299452 0x6d40718b40968f)) (q (w 0x7b25a4c2bd056e 0xabc59f81990062 0x2cfe06582bd02e6 0x2cfc15980611681) (w 0x2cfe15e8b490196 0x17a43aa844915bd 0xa9a0bbc17902ee 0x1d560cc817985fe)))) (q (q (q (w 0x3c407b81b10dc2 0x1d6441e83430566 0xaf43a5817102ee 0x6640f44177967e) (w 0xacc07a82450dc2 0x1d140b981b10496 0x5dc5a14173857a 0x1d2c0b887548eb3)) (q (w 0x1cfc15e8173167e 0x6540bc475582ee 0x1b8406882df041e 0x5cc3ac82b50eaa) (w 0x5c40bb873f0e8a 0x34659f82bd0e96 0x1d4406885670e55 0x34451441718bca))) (q (q (w 0xfbc1dd40d182e2 0x17dc25f861c82e3 0x5de24f882682e7 0x26620bcc5910c15) (w 0xe9a16fc37d0ac2 0x1e44370c54b0846 0x6760ce85328e57 0x34606888e30e5d)) (q (w 0x216a397c49f08b1 0x106c28c473f85c6 0x1d462fe85de8e97 0x11b23aac4bf112d) (w 0x55c1ac446d8ade 0x225e24f89288eb3 0x2162471c2e31365 0xdc428e49b3861a))))) (q (q (q (q (w 0x1b261b886c88a3b 0x26ca514c63110a9 0x15544be49b38c8e 0x2b7e2aa897292fb) (w 0x27221e2c5550789 0x5ac50e49c9850a 0x2be62bf8af8943b 0x206259fc555140d)) (q (w 0xaec4a848198946 0x2d060a98afe92a3 0x288a350c2130d41 0xfa450f4a238946) (w 0x28ae1f48a2a943f 0xf42526c4a31499 0x22225a1c497093a 0xbc450548898a36))) (q (q (w 0x21225a4c0d105d2 0x159c55948498962 0x220c471870e9567 0xa7a387c5610e7a) (w 0x112444148e3831a 0x6ac03581cc9697 0x2d3e3198624969b 0x422572c63d15c9)) (q (w 0x3ac2344b5180f6 0x144a228c39308a2 0xe4c29e4b5388fe 0x28563f58a1496ab) (w 0x21ea5abc0470359 0x205c23280eb0732 0x1b94264487b81a2 0x1f144028b598d4e)))) (q (q (q (w 0x128c470845696b7 0x2d7e109819296bb 0x14bc295821d0b25 0x7c01045938bb2) (w 0x2d86391801b002a 0x11e23a5c74b0a25 0x12bc28a4b6389aa 0xcdc4a14b65887e)) (q (w 0xb040db896496cf 0x2dae177860c96d3 0x11d2130c15304c1 0x130c30e4b6d81e6) (w 0x13143384b6f8bfa 0xeea5b8c0d10986 0xa2440e4b738ac2 0x110421d8014903b))) (q (q (w 0x2dde31989f696eb 0x2de627e83e909f5 0x252246ec0d111b9 0x3443b1494981a2) (w 0x21f6068887c8ec7 0x3a32ac0d10ca9 0x34432c400f81a2 0x265e06889968cb3)) (q (w 0x196a332c0d10cc9 0x344124465b81a2 0x1a6606886988493 0x1a5234dc0d10d35) (w 0x34432f469581a2 0x198606886608cbf 0x1eca100c0d10401 0x3444d247b381a2))))))))) (q (q (q (q (q (q (q (q (w 0x29ae0688a6a934b 0x2962338c0d10ce1 0x3445054a5981a2 0x26d606889b49417) (w 0x7e2525c0d11495 0x34456141f981a2 0x1d3e068874e9587 0x119a068c0d1165d)) (q (w 0x92434c4b2f81d2 0x6dc2b6854a96f7 0x2df62de85ca8adb 0x2dfe34a86890359) (w 0x7c00a801b0e15 0x19941e84b818fbe 0x2e160c3829e9707 0x2e1e0f7803303d1))) (q (q (w 0x8b6116822b0259 0x896115822506c5 0x11920d0c1a10a65 0x24525c4c4c5071e) (w 0x12e436649158402 0x8dc2d64b8b897a 0x2e3e16282b4971b 0x224a5c8c3791705)) (q (w 0x1dba449c29f0bb6 0x61c4544b938502 0x2e5e2b38b92972b 0x152a5ccc5330fd5) (w 0x61c0e84b9b8ad2 0x152c0328548973b 0x15745c94b9f8b12 0x12545ca8a149727)))) (q (q (q (w 0xf741eb86130bce 0x2a1a5cac58707c2 0x37c0844a8780ea 0xae45d1c0e91743) (w 0x1e1c03c81cf034e 0x178c3ff8b930bd6 0xf5c12a828516c2 0x1dbc19783e107ba)) (q (w 0x162448b40798fd6 0x2a1c3b749178c7e 0x1e1c06f8b94950f 0xaec3c34b618bd2) (w 0x2a1c0e88b93830e 0x1e43b7855904aa 0xacc55d82b4972b 0x273c55d82b2974b))) (q (q (w 0x14d4197820b1577 0x95454381d0974f 0x1dbc03c81870ab2 0xa045ca8ba70f0e) (w 0x2a1e16185f480f3 0x2e560e781a70565 0x2e9e03c856f0fe9 0x1f7c327847b150d)) (q (w 0x15245cf862d074e 0x1fd41ee8589174e 0x9fc3914a8780f2 0x10c41df876f00ee) (w 0x2e7e54387ff172e 0x162403c85490fe9 0x161c4668b9e974f 0x1dba466c38d0b12))))) (q (q (q (q (w 0x69c0db8b9f91ca 0x23345d34ba98a96 0x2e9e2c48ba8919b 0x294a5d4c1d9173d) (w 0xe3448e4bab8d36 0x2e4c5ca4bad8572 0x15a450a807b03a2 0x1fd419782550ede)) (q (w 0xf5c1ee83e100f2 0x171414088cd0aa6 0x73c0d3854a919b 0x2e5c140876f00f6) (w 0x2a1c3ff858904aa 0x1e646680790fea 0x171a466c5e91005 0x2a1e3ef864b088a))) (q (q (w 0x2e4e2c385890c5a 0x1dbc12a8567174d 0x1e41438b930ffe 0x2e625c9c20b0412) (w 0x2e562c3837706fa 0x235a490c5891241 0x15a43f5876f071a 0x69c4724b979726)) (q (w 0x16245cb85511733 0x2e4c2a9876f04aa 0x2e5e14187229727 0xd5a5d3c5891301) (w 0x11ec1d34baf82ae 0x2ece2b88ba69763 0x54c3914b939726 0xd6403c879d0506)))) (q (q (q (w 0x77e0ef82b2976b 0x34c09682830451 0xc54480899b092a 0x14cc2f383771006) (w 0xd6418b815103be 0x161c106820906a6 0xa4403c879d04aa 0xbb42f3880283bf)) (q (w 0x77e03c879d03be 0x2a7a114c7b71405 0x1fd403c879d02ae 0x112c1144bb79726) (w 0x2edc32287de8453 0x12541f886130452 0x14ac14c845b08ba 0x146c2aa85870a5e))) (q (q (w 0xbac1718b930fea 0x1e43ce82ed1006 0x12c432286128453 0x1fac1be8228976f) (w 0xc5c33341df83be 0x37c46f82b89773 0x9545da83170696 0x200a46fc0790f3a)) (q (w 0x2ed617182ed176e 0x9542c388df06a6 0x1d6246fc0790f3a 0x95446f87df03be) (w 0x1afa0efc0790f3a 0x3a44b448df8332 0xaf415b8449176f 0x1e1c3e88b930fea)))))) (q (q (q (q (q (w 0x237c0f64bbb83be 0xadc07a82bd0e8a 0x2eec0ef8787057a 0x77c0f18b4683bf) (w 0x162459141df9776 0x4f609e812883c7 0x4a20f6c91d0561 0x1afc24a812b006e)) (q (w 0x3dc09781351122 0x200c18a878701e2 0x17842f282b3056e 0x1e741068209058a) (w 0x83632587de825f 0x1ffa18ac5e11005 0x4be03c81df025e 0x77e144828b10f9))) (q (q (w 0x190c3ef88af1005 0x1e43ce82550c96 0x2c443ef46bf8f0e 0x171c2f084451006) (w 0x162415f87870d7e 0x824143879d0b0e 0x1e1a35fc20b00f2 0x200c3ef88af9622)) (q (w 0x17d42f0864b0bca 0x4bc03c879d0d7e 0x237e32d8a568d7f 0x178c48ec9c30fd5) (w 0x178c00388ae9647 0xe4c4ad81ec915f 0x190c40188af097e 0x1624591842b0b8e)))) (q (q (q (w 0x17cc5c987f50b0e 0x1e7409786bf0ede 0x161c2c48a8700f2 0x1e4104812f050e) (w 0x126c5b541ed8416 0x1b5c18c86610d4e 0x14ec5268437131a 0x2e541de83c10722)) (q (w 0x73c0e881a902fe 0x9543db857d00f6 0x2e4c3fa855d0bee 0x11ca2f9c0790f3a) (w 0x2c0c58c46bf81f6 0x19142f98802915f 0x16242c384450b8e 0x2940f687ff0fbe))) (q (q (w 0x82c1048079050e 0x26922f9c12f0ede 0x4340d580c10056 0x1ec0e781d10216) (w 0x22224adc55d02ae 0x117c4ad4a8786fa 0x1dbc2f987b704aa 0x1e740f687ff025e)) (q (w 0x256e5c987f500f2 0x4340e8802b1585 0x169c0ab807b16f2 0x203c2ea844f0c3a) (w 0x17cc4ad87d1097e 0x15f40f687ff0aba 0x1e43ce82550f6e 0x4bc3b78b930fea))))) (q (q (q (q (w 0x17ce07482b883db 0xd5c085895b862e 0x1dbc12a815700f6 0x2c6603c879d025e) (w 0x1624222863d0b8d 0xe4c4a54b238b0e 0x2c8c58c87de9297 0x4bc14381ed100e)) (q (w 0x4be03c820b0412 0x229a0f6c49f0629 0xa1e09785c50b12 0xc562fc849b0c11) (w 0x2bd2453c3431285 0x2e7257ac589062e 0x15d43f5855304aa 0x2c66097876f00f6))) (q (q (w 0x15e458c85e50f0d 0x1ec0e84b19825e 0x2e762f587869647 0x15ec2f3880305da) (w 0x9541a9812f1726 0x2ee403c879d1632 0x2eec0f28b469777 0x2d744a44bbb825e)) (q (w 0xbbc173898d0986 0x17a440185f7102a 0x2edc15c831706a6 0x1fd412a87b70892) (w 0x1e745dd87d11726 0xa1e143880700f2 0x1dba0f2c1e50595 0xbb45cb880316c2)))) (q (q (q (w 0xd5c1a9815305c6 0x9540f282b3062e 0x1e7458c82870f0e 0x4be09785c500f2) (w 0xea20f2c6071369 0x156c3fa406580ca 0x2ed41ac42879726 0x1e43ce82550b0e)) (q (w 0x1e1c43582a68b8b 0xd5c2e282e3062e 0x74c0eb825506b2 0x4bc141872302a6) (w 0x2e7a2e2c0790f3a 0x171412a812f034e 0x2ea2143c7df050e 0x156c09781a704aa))) (q (q (w 0xa6a2e2cb930fea 0x175c5ca886b82fe 0x127c176860d1662 0x17ac2f387871006) (w 0x1e43ce82870b8a 0x171411487ea8b8b 0xa1c12a837d0eb2 0x17143f580790f3a)) (q (w 0x1e740ab82868453 0x127c46649b580f2 0x1fac15380d31162 0x8a43c382870b8a) (w 0x74e09781d303ae 0x74c17189b506b1 0x74e03c879d04aa 0x8a603c81570f39))))))) (q (q (q (q (q (q (w 0x2d0c2d7861b09f5 0x8fc167869b0e0e 0x60c114835906ae 0x15f40e9876f0396) (w 0x25cc20882550f6e 0x1e74143855512fa 0x1fd42e287eb00f2 0x74e09781a71726)) (q (w 0x8a60e985e50ffd 0x69c5c9897f0fe9 0x1ffc2f187eb025e 0x2244401428783a6) (w 0x11ec3ef85e103da 0x1ffc2fa82870fa2 0x4bc0eb81d903a6 0x8a43c380790f3a))) (q (q (w 0x7b6588820c83b3 0x1e1c0ec85e11006 0x1ffc03c879d0452 0x157c472407983a6) (w 0x4bc3fa81a704aa 0x1e603c876f1726 0x1722097c5f70c15 0x74e03c85870b12)) (q (w 0x190c0e941d98c9a 0x2ca4124868c841b 0x17940f687868453 0x200c0ec879d03a6) (w 0x61c14d41d3841a 0x7b62b781d283b3 0x1dba106c42b0861 0x154c2bc837d1112)))) (q (q (q (w 0x1e1c0f687f503a6 0x15d43f541ed8bca 0x115a0e9c1d303da 0x37c4cd41ed8892) (w 0x171602f83a8850f 0x37c444c37d08b5 0xefc1c987d0919b 0x1c8c223807703c6)) (q (w 0x78e21583dd07ae 0x15c43f589c30edd 0x173421585c90ad2 0x25fe03c85870b12) (w 0xd92239c4730fa1 0x111c1608169065e 0x161c2c485cd07ba 0x21b24dac3d700f2))) (q (q (w 0x2d861718b19893e 0x200c0b4832f06c6 0x111c4da857b0bce 0x201c1ee83d70fbe) (w 0x17243ce81d3122e 0x1e42c385890b9a 0xe4c4d487d0936b 0x10ac2e48553077e)) (q (w 0x1734222872300ee 0x2e4e03c85870b12 0xa2c1b182e30539 0x4340a889a5065e) (w 0xe4c06f837f0212 0x1e1c1df83c1072e 0x111439180771726 0x10ac4bf87f5136a))))) (q (q (q (q (w 0x16242e485cd0aa6 0x1e7403c87b70b0e 0x1b3424c84f692ff 0x26d63db857d14ae) (w 0x15242b3807b1409 0x1ffc2c48ba70ede 0x127c16f4a0583a6 0x207e25f881e85bf)) (q (w 0x14a432d80d50541 0x2d841ae4b938702 0x1e41608b6182d2 0x2d245c94b95865e) (w 0x2cfc0e881a9136a 0x15f40c388bd06f6 0xe5c03d83c10f6e 0x245c40384310722))) (q (q (w 0x74c3ff855b0f3a 0xf41ad812c9727 0x68c5d284b5010e 0x5a45c987eb0a66) (w 0xf8410582090f0e 0xf041bb832f014a 0x111c5ca876f00f6 0x1fd42ad83d707ba)) (q (w 0x1e42e5842b140a 0x74c3ff85870b12 0x191c4018917100e 0xf63ce86510fbe) (w 0xf4052c2bb1575 0x111c502832f172a 0x82c2c485cb0856 0x1e42c383dd07ae)))) (q (q (q (w 0x19443ef8917100e 0xf63ce86471006 0xa2c08480c90bbd 0xf041c0865b01aa) (w 0x5a446d829c8347 0x196c39180d50516 0x26d40d1807300ee 0x1e43db83970722)) (q (w 0x1fd428d8a990bee 0x1a244da4209900e 0x14f403685a71652 0x146c54c8209077e) (w 0x826403832f0fea 0x82421a8b610e45 0x70c03c832f0582 0x14aa104c553100e))) (q (q (w 0xb7a1adc52f1552 0x1fac1048787058e 0x191c40185710aee 0x1ffc32887df122e) (w 0x265c22c420983a6 0x127c06f837906fe 0x10c41e083970722 0x1dbc03d87b70afa)) (q (w 0x252430e43d78f0e 0xf762fb84ef0932 0x197c52085a90c39 0x18242c886f30df2) (w 0x15f417482f107ba 0x10cc58c85f70f6e 0x191c401878707ae 0x19443ef8917100e)))))) (q (q (q (q (q (w 0x154c29a857b0a3e 0xa6a1ebc20903a6 0x2d2450583dd8512 0x144361839c87c3) (w 0x42c1bd84bf14ae 0x27fc49684310ce6 0x1a841f0843502aa 0x1fac0c381d113ce)) (q (w 0x1e1c1eb87f50ad2 0x154c2fb87b70afa 0x245c40386471006 0x1dbc03d86510fbe) (w 0xf5e3ce803d0412 0x14d4105832f0149 0x112459740a58f3a 0xc5c15d82b50417))) (q (q (w 0x15a400384bf102a 0x1dbc1eb80a50fea 0x191c401803d0412 0x19443ef8917100e) (w 0x275a01ec97f0f3a 0x248453e40a582ae 0xd1c27681570ca6 0x8260e9803d0c02)) (q (w 0xefc1c6839308e5 0xf5e0e987ff0ab6 0x3a41eb8ba70fe9 0x1c8c03b81530216) (w 0x10ac281850d088a 0x1e42c385890b96 0x42c1e281a287af 0x198434f826500ee)))) (q (q (q (w 0x1b2c1ac89e70d2a 0x163c28d87b70afa 0x74c3ff82ed0c16 0xdf44cd41a38bee) (w 0x10d617683e181be 0x14bc1c8858f158d 0x266424d83bb0a56 0x270403982bd06fa)) (q (w 0x2a640e187b70afa 0x63a223c7870a36 0x9242c784738d02 0xdf406e852b0a5e) (w 0x42c08680c1078a 0x146c0e987ff0f6e 0x2c9c59444ef8fd6 0x1dc03683b3086e))) (q (q (w 0x13bc28d8aa11532 0x126c53644ef8fd6 0x1a9c286c37d0a07 0x13bc0a984370dae) (w 0x2a6421a84471542 0x15dc3fa87eb0a36 0x70c1eb85530ae2 0xf5e3ef87b70afa)) (q (w 0xc6c01580c116f5 0x42c08682ef00a6 0x23941ab81d10d96 0x1c8c131815306b2) (w 0x15f421584450862 0x74c3ff85670f6e 0x197c37944ef80f6 0x1e7614589a48d43))))) (q (q (q (q (w 0x37c1bf8109053a 0x10c41e083970726 0x74c3ff85670f6e 0x21f42a048db80f6) (w 0xdfc0c085db0516 0x2074150829d075a 0x1edc2be80df050e 0x236c0e987ff0ace)) (q (w 0x15ec5ce876f05da 0x13bc2e581d30a6a 0xf43ef88070ede 0x236e2c3858900f2) (w 0x239248bc24914b1 0x154436281a714b2 0x15f42c4845f073a 0x1fd40e987ff0ace))) (q (q (w 0x9740e846c5871a 0x118c3e849218306 0x14420486c511ba 0x42c4e188d70afa) (w 0x1fac49085f70d96 0x13bc2e587f50ad2 0x1ec2c3858900f2 0x1b160e987ff0ace)) (q (w 0x172c3fa85691239 0x13bc2c3858900f2 0x283c21b47d18fbe 0x1434468840911af) (w 0x28ac3db857d06fa 0x1fac36281530fa2 0x172c46d87f50ad2 0xf5c3b7856709de)))) (q (q (q (w 0x8243ef863d100e 0xf403c85870b12 0x2ca2104c1d30ffe 0xf5e28d83c508c6) (w 0x1b1607580d70211 0x6260c483850a5d 0x6ac3e8c39b12f9 0x24b626283d091b7)) (q (w 0x54c3ef84450e45 0x2bd41ab497f82ae 0x13bc391880704c6 0x16242e6897f088a) (w 0x1b32277c0790b0e 0x13f424c84a1081e 0x196c27787df09fe 0x43402880c1005a))) (q (q (w 0x10c403d83c10216 0x17242a987b70afa 0x16242e6897f0856 0x111a277c0790b0e) (w 0x11140f188070346 0x1fd42a9897f0856 0x1dbc2bb87eb0ae2 0x1e42e485cd09de)) (q (w 0x1f7a0d1c5870b12 0x10ac4bf81a313ae 0x161c2c482090b9a 0x13fa0d1c03d00f2) (w 0x78e21983c107da 0x74c29a85e70af5 0x22f2104c1a31006 0x28343c3865b009e)))))))) (q (q (q (q (q (q (q (w 0x12fc52b8a03000e 0x1edc2be84bb0982 0x1fac060856700f6 0x2972223c1d30ffe) (w 0x17f43558a6b14b2 0x5d427e842d11ba 0x15a43f58921088e 0x1edc2be82090fea)) (q (w 0x4340858631100e 0x1dbc03d856703c6 0xf40ab81d30ffe 0x68c40186450fbe) (w 0x14401688de8413 0x10ac21883c109fa 0x3040f182090b96 0x1ec2b3810b021a))) (q (q (w 0x191440387df02ae 0x161c2be85890c62 0x1ffc01e80790f6e 0x1dbc0d1880303a6) (w 0x10ac2f3891c83c7 0x16243b781e30b9a 0x68c40180790b0e 0xe04015852e83c7)) (q (w 0x4341e280c10cb6 0x74c3ff87b70216 0x35c22d42098a36 0x1edc2be899706fa) (w 0x824039806d0cb6 0x111e3db857d14ae 0x10cc1bd83f309fd 0x1b41d98b2889df)))) (q (q (q (w 0x1aac366868d0412 0x13bc22384fd135e 0x1edc2be851b153e 0x179c3f5420982ae) (w 0x8245d987f48767 0x18c440381c30766 0x111e40186450fbe 0x1ffc22385610765)) (q (w 0x27020e9c80303a6 0x10ac222872300ee 0x201c25b86248767 0xecc3ef820909fa) (w 0x10ac4bf87f50fd6 0x17342a985710aee 0x78c0e181d30b92 0x161c2c4803d0346))) (q (q (w 0xc64399403d80f2 0x68e251860880f3 0x18220e9c239039d 0x209a0f1c5f9090a) (w 0x1992104c81701fe 0x184a1d9c0eb01da 0xaf415a444785c6 0x96012865a89df)) (q (w 0xea22bec063074d 0xddc42e45879642 0x17360ab8a1a8b13 0x196a391c2c106c9) (w 0xc6434c476f872a 0xcbc39147878636 0x1ede40d814c8e47 0x2bc23efc44916b9))))) (q (q (q (q (w 0x14fa3f5c6490962 0x8fc29f47f58ba6 0xd41c447ff8472 0x61c1be88929007) (w 0x220c1be883a900f 0x176414c852e9077 0x422449c8831162 0x73a45ec06b01da)) (q (w 0x2dda46fc04900a6 0xbc0e8491d89ba 0x26d6207846892ff 0x86434c49c1902e) (w 0x7441248239059e 0x3b41ab8359039e 0x11a24ffc0ff0202 0x28161d986650736))) (q (q (w 0xe6c0e780451195 0x9340e04a0d8356 0x1cdc1a1814d00ba 0xb441a9424d82c2) (w 0x14aa507c6a505aa 0x1b341c1845715f2 0x205c234840f0916 0x35c06e844913fe)) (q (w 0x196c50785df0b0a 0x3742248a050492 0x283628d8a0d01ae 0xd5c1ac82cf03c9) (w 0x25f407f89210352 0x27a45758ad71636 0x796506836d0f6a 0x115a16bc2d70919)))) (q (q (q (w 0x1f8a1f9c38307e6 0x1a4c2ef448d8bd2 0x16ba349c58503fe 0x7144b9897d0822) (w 0x1bec3838a11167e 0xc4430949e193c2 0x2c6c3e084950b16 0x130c0ba4a0d93d2)) (q (w 0x16042d3869907a2 0x284459f81c512e6 0x281412486fb13c2 0x278646d825704ba) (w 0x1ea43e086451419 0xfcc06b80dd13c2 0x25ca4f0c4490a36 0x1b3443d81c5082a))) (q (q (w 0x278c22a849b0a5e 0x95c12e84490d32 0x37432d82490a36 0x1124007869301ae) (w 0x71628d80d701ba 0xdb41b58a7b12f9 0x236c1f989e1038a 0x278614884490a36)) (q (w 0x1b341aa80ff1381 0xb9c2ef849b05aa 0x196c34c85fb13c6 0x35c06e84490492) (w 0x1a140e389729383 0xe6451a41c78b02 0x1374126439990f6 0x21ee2088a8a849b)))))) (q (q (q (q (q (w 0x1b324b9c4c508ca 0x3c32d86930732 0x1b7c25243998892 0x1b8c25246df8d52) (w 0x11a423283b30912 0x116422d83ed06d6 0xf242524a0d8892 0x28462248888941f)) (q (w 0x284250dc4dd15c9 0x28444f0829103ca 0x199446f846883cb 0xbdc1a848df8766) (w 0x73c0d781fb0472 0x205c07f81011242 0x1abc343849b090a 0xe3c32d865907a2))) (q (q (w 0x287c08788d1072a 0x237c4e1837d1106 0x3741488449001a 0x17a43fc49e181ae) (w 0xd0c31e862a9457 0x28a251ac5b109ba 0x2e343994a7b8686 0x2aa63c384c51533)) (q (w 0x1a52349c5830d25 0x182a54cc7011532 0x7342e9852305ce 0x1a4c0d789c10d2a) (w 0x196c32c800f0d0e 0x374224810101da 0x270612b825d01ae 0x10da55dc49b0159)))) (q (q (q (w 0xe541c786650db6 0x270c1be8a1f11a2 0x278413180d701ba 0x121452546db801a) (w 0x220c1ca8a1f021e 0x37422489c306fa 0x1a4c4ff49e1881e 0x112407689c1001e)) (q (w 0x270651180d701ba 0x79650881e50db5 0x13ec20484970d99 0x112427e846516f2) (w 0x2d0c50f84fe8db7 0x1a4c36d84bd1716 0x3b41d9865b001e 0x55c48d81570892))) (q (q (w 0x246c571866c9237 0x35c06e829103ca 0x14341e841e59422 0x1124232838f0cdb) (w 0x19b248dc76d0ec2 0xefa563c76d0ec2 0x246c2318ac70816 0xecc2f487731446)) (q (w 0x284406e87610202 0x1994336491b83ca 0x2b1e2c7860a8cdb 0x1dcc51183950cd9) (w 0x205c234840f0bd2 0x35c06e84491236 0x794508876d0ec2 0xac412a8a0883cb))))) (q (q (q (q (w 0xaec18289d3065e 0x5442f4891b8f42 0x18843d14a09821a 0xc1414289d295af) (w 0x17a441687a10e4e 0x125c24d8a0900ea 0x205c07481e508b2 0xb5c3524a098892)) (q (w 0x57c48d42d78bae 0xb5c2ef491b8f42 0x17a448d849b0bf2 0x9241cc8a090202) (w 0x112428d818907e6 0x3ac07481e50522 0x74a16bc81701da 0x24743d141d393d6))) (q (q (w 0xb54352491b8f2a 0x282619789ce93d7 0x8cc0d74af18f42 0x26fa57ac1cd03a2) (w 0x240e0968903011a 0x1e5425484af137d 0xbfc481849509f2 0x1e8c4dd8737037a)) (q (w 0xf439a87990e2a 0x104c0578a8b1412 0x21420384090822 0x17a45788a230cda) (w 0x19a43498af50306 0x196432a800f0d0e 0x34c06e80ff0202 0x3ac07682d71422)))) (q (q (q (w 0x112440b846501d2 0x56a057c1e50522 0x13c40e383d10cf2 0x11a40838075081e) (w 0x12241cc80eb0d8a 0x2bc0f2829108b2 0x146c1f9818911b6 0x2aec3d041c78892)) (q (w 0x104e15d82b285af 0xcbc20981a71545 0xb440fd85e905ae 0x130c37f85df0d4a) (w 0x196412483c90916 0xfcc0e380d70732 0x112428d88db0312 0x62605781e50522))) (q (q (w 0x283436e840f0d45 0x116c1f68489094a 0x2d0a0e3c44908b2 0x13c425e81070766) (w 0x42216bc44908b2 0xe661d9866500d6 0x273a27cc4c51235 0x732336c32f01d2)) (q (w 0x3b4035846900a6 0x1a1c0808af491b7 0x236c4f0865908d2 0x240e06b80dd0892) (w 0x177c168828f13b5 0x115c29485250c1e 0x1322147c4850916 0x183e22a85291186))))))) (q (q (q (q (q (q (w 0x27ac16787ab0c15 0x279c34c85ad0e66 0x13243d5c1830bee 0x1b9c37f860f08ae) (w 0x1aa435386ab11be 0x288c3cd80dd07a2 0x35c4818183051e 0xa3e22482911422)) (q (w 0x183e207840b0861 0xd0c4fa428f851e 0x1e8414784bf0f46 0x79425b87990bd2) (w 0x1292147c0af0312 0x237c36e86ff0f56 0xf4435186a70d56 0x115408784c3098a))) (q (q (w 0x240c06b80dd0892 0x115c29488c28f57 0x288c48184490f56 0x18242fd82f28f57) (w 0x154147491b8c22 0x2844069890302fe 0x12a02ac0af0312 0x116c29780d302fe)) (q (w 0xdac1b8878f0576 0x79422480550097 0x1d7c336881680ab 0x2b3a057c05503ca) (w 0x39455b832f156a 0x147c182816d132a 0x12dc0f2875f0576 0xb5c3b38459092a)))) (q (q (q (w 0x1db4224845b070a 0x62602a8761015e 0x5b409286510441 0x147c18282a70072) (w 0x28844984039807a 0x62406980390ece 0x117c15d80af096e 0xe602a81e50ebe)) (q (w 0x5b432484b116a5 0x2be36e84a480ab 0x177c0c981f50d49 0x1a1c340848715ea) (w 0x1b2403d838f1586 0x3ac1d986590492 0xfb4232836d01da 0x1f9432288488313))) (q (q (w 0x1a520f2c7370fe2 0x744119868904ba 0xa401781cd15ea 0x3b413381750312) (w 0x3c34981888443 0x11941b680ed01d6 0xa3e1c9837f0313 0x19c437985fb02f1)) (q (w 0x20320bcc49b0d46 0x17ec30543718e6e 0x1164147845a8cdb 0x205c22484650522) (w 0x1e5412687a2851f 0x240e224880e9093 0x64c0e781f3035d 0x240c498caf516be))))) (q (q (q (q (w 0x196434382490d02 0xa44224846506da 0x5d452c89fe9377 0x27ae07580ed0492) (w 0x7cc10c832506a1 0x7ce5af819303ea 0xa3c06e81011375 0x205c07680eb0072)) (q (w 0x11941c9818883eb 0x69c15d898a8313 0xaec153428f839a 0x9544f9435182fe) (w 0xd46182835103a2 0x1a4c218840b07a1 0x3ac1b583b3001e 0x13e4351498b88c6))) (q (q (w 0x27c435144f98f36 0x13e41a681e5098a 0x13c430084a50dba 0x1ccc29c85de89f3) (w 0x2dc4167853985a2 0x19e40ad825f02f2 0x1e8c26285f707a2 0x1e6c3ca87a1049a)) (q (w 0x14d411984f10892 0x2ba12fc1a709f2 0xb62057c6a302f2 0x1bcc33a865f018a) (w 0x176c2e9860b0b22 0x1054262853d06e2 0x9741a689d9015e 0x3a427c825f069e)))) (q (q (q (w 0x8cc0d384f108c6 0xbc0e881cd06d6 0xfb44c58a010052 0xe422d8489117a) (w 0x7d422484590522 0x31639b87a2815f 0x198433681e506e1 0x3141a7825d0b22)) (q (w 0x1b3c34986a7098a 0x2bc57a86870d16 0x13c407580e906d6 0x73411981a71402) (w 0x262c014802f03a2 0x122445e845907da 0x116c148803903ea 0xa4017828f0892))) (q (q (w 0x122414880e91316 0x116c1f688bd03ea 0x2be5a8844908b2 0x118c08084550779) (w 0x17fc29c835482f3 0x2d7c52c81cd0632 0x7d20f2ca3f13fe 0x10da0bcc0af02f2)) (q (w 0x21240f981d104c6 0x2e2c1e484c30862 0x196c23180e91316 0x3c34986d70d6a) (w 0x92434089310a6a 0xa4407686590d0e 0x132446181e483e7 0x3c34986e501fe)))))) (q (q (q (q (w 0x1a1c12486811262 0xa4407681010cb2 0xf1c1f383ef09fe 0x5e422b81f30786) (w 0x3740fa80390892 0x2bc08080ff01ae 0x115c1f384fe801f 0xd4400741799686)) (q (w 0x2bbc057810101a6 0x236a007c0af0202 0x1a0c46f866516be 0x1a1c340893083cb) (w 0xe4c1ca86590492 0x7ce575846900f6 0x2bc06e80d7001e 0x3e01c84490522))) (q (q (w 0x112406e80d703e5 0x7ce28887dc815f 0x7d60e68b5f039d 0x97e23483b10211) (w 0x13c4147c0290219 0x112422d845905ae 0xb66089814485af 0x97e224825f08b5)) (q (w 0xd465b5859103c5 0x1da20bcc17907a1 0x3e01c800f0bd6 0xa8201cc83d0f19) (w 0x179c3d043718c0e 0xd4a29cc79709f3 0x14e452c88e50472 0x177c14482930d32)))) (q (q (q (w 0x1b8c25283cf090e 0x604124851d0732 0x1964343839315ea 0xdb407680eb0762) (w 0x11640c483ed08ca 0xa4e224881708b6 0x15fc2c28aad0f35 0xa4c24d8ac30733)) (q (w 0x205c5088189071e 0x116c1f6846506da 0x1e32149c44908b2 0x14e63c5877f123a) (w 0x19d617a82010d61 0x242c1508289042a 0x188a33cc79b0eee 0xa8429c82210a76))) (q (q (w 0x19e4232834d069e 0x112422d8459102e 0xc5c56b42218466 0x242c15888390bae) (w 0x286c38946798eee 0x2054150878d0efe 0x19e40a9834d069e 0x7440a881a70442)) (w 0xa40178a01039a 0x116c24a8293070a 0x205c074844908b2 0x443))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026920227353051177),(4,125356473286756),(5,141295700901952),(6,991299),(7,815243899651817559),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(18,14647012043646870560774),(28,828761297550032948),(30,235),(32,15302434981),(37,6678189784574944895040),(42,9335169517714579046593),(50,126457663250599),(60,69826370871355),(75,5476443726140886613743508215889926),(80,8301967182757513920662),(82,68725986951233),(86,68725651497020),(87,31435761050636858087882773),(98,864782397987602496),(102,999887088206897294),(104,1842008535035191302),(135,58830852235332),(139,122060556427411),(151,69827377856572),(152,1004423673317326988),(155,436899747497435168),(158,8228238753808459759764),(184,490949539357368390),(185,572025879535558743),(186,69825297129531),(187,68725987008532),(188,1010191112170163811342143209504),(196,141574081895834498136901388285279197126660),(199,10773132750418941878276),(200,10773348923201055662084),(201,10773348927599370608644),(205,6863004042621361627236),(206,8707908163811694420101),(207,108308875231240),(208,8707908163811694452869),(209,68727664902221),(210,564557484216872358152156381316),(214,1324083581899038726),(215,1324114368627269638),(224,1035923583082487942),(226,11419141320611121080500901476092926902165389352966),(227,307041169819196847798131785732),(233,38387232118904810627211272),(236,454896551270432809),(239,2150190453584401461496005454520324),(241,68726725271643),(242,67958890902716908795147193889167917060),(246,6174728260),(249,67103500528896230858514528),(250,722988418703555085364703068164),(252,37480722140567033904218156),(256,1806001728584532012),(260,51683221233697),(261,10134208599),(262,114905944997929),(272,3894678260241076979161926686023700),(274,9445800424966601416864),(275,779213455983067284),(276,2109625644049131934415444317880324),(278,1067474069577007252),(291,68009752131199995640807559),(292,1823994134176776196),(293,12349464726),(294,1148544363917541526),(295,131404995559591),(296,68010157747887788702957702),(303,5838651412),(304,35738154803217),(307,8523702366),(316,8633945523490613641361),(323,4563894325),(327,37935298805765),(363,3911146645022921211924),(364,855786744276238478),(366,9298023808193998979227),(367,6789217039385266790497),(380,8633945525140149616802),(381,1053948428361777314),(383,1053946228801650850),(384,1139539361270186146),(394,8389492827),(400,174830805057599),(401,4501460462632102674469),(405,9408893426020367302818),(410,69825297276990),(413,1148546560659128482),(414,17114300603),(418,140754602934447),(424,7383106617614956654339004230631489),(429,722988418740655753939327975428),(436,80273342496835),(440,4612176961917619044372),(441,887298196832829572),(442,896305396087570564),(452,13691822212),(453,15302434948),(460,105561505751093),(462,12027736550504854511622),(467,117661570228358),(468,126457663250566),(469,126458200121478),(473,1842020080779714564),(482,544992186538844167),(488,15053020595190753755202),(490,923326993851793540),(491,5963328036398969960842355181682711),(492,932334193106534532),(494,32989308690468),(495,986377388634980484),(496,6778486837),(497,119860593524899),(505,468429893161074765),(508,1153052362061488304),(521,106115624247462),(523,1153061707843354814),(526,1153061706366836926),(527,633893310382795283698187239574),(536,57179973926953),(538,68726255263797),(547,1153060608667254845),(552,6912925715),(566,17114800359),(569,14905203422929881440260),(580,6376087572),(582,123157450031200),(613,311992929939422362203222278210),(620,1153061707440578750),(631,104465752727702),(636,125906967298112),(641,8389353540),(646,8389435483),(647,9187491980684071469264),(654,222108194734179),(668,810717210481524788),(674,8634089648575770771606),(694,130857387729065),(702,117661570228375),(707,7600954875860594376838),(708,13221158932),(712,1639370194458083372),(713,110016824845891427021455428),(721,633901471222454571343560704204),(725,1648386740300070990),(726,1648378493358686254),(727,1648386740299874350),(730,15571148975),(734,1144045712428351662),(738,126457663250575),(742,563003284097843253),(743,9335106449725059252384),(761,12752044055),(775,57180980633641),(780,4685972948162437439538),(790,1121527164670107745),(791,5172564151737207253092909745405990),(810,1751936540138848260),(811,3557031944),(812,1769950938648330244),(813,1787965337157812228),(814,3984965149811403989012),(815,1751958533056086060),(816,1769972931565568044),(817,3318039),(818,1842008532686258180),(819,14429962406),(822,68726724984891),(823,563000535318634528),(824,262470492037476332793191841836),(825,572024229395554336),(826,37480611406061045989883948),(830,3252517),(831,3285285),(833,3350821),(834,58830852235300),(836,3252519),(837,3285287),(839,3350823),(840,1787960941393371154),(841,1801498680323637266),(842,1783483730447679532),(843,1769946542883889170),(844,1819512527466643500),(845,1842030525603495980),(848,1643872141999194156),(849,14352044320389790793794),(850,1819486138784964626),(851,14499618272979467206722),(852,14794766178158820032578),(853,14942340130748496445506),(857,3350845),(862,3350847),(863,122060287959238),(865,3252551),(866,5838626824),(868,224307217989731),(869,572025876515348512),(870,14610298737421724516418),(871,3219821),(872,3318097),(873,3318109),(876,3318111),(877,119687567288492761461309472),(879,307041169819187842248950251586),(880,8560329699376254730374),(884,80273342496875),(885,756685010740740136),(887,1026900988382969956),(888,864771401797632064),(890,1134987379439861884),(894,1143994578694602878),(897,963850593599782998),(900,1035908187637710950),(901,1008886589873487968),(902,810728206269186100),(903,633901769136772300528268255273),(907,12953395335),(913,1153027619291472032),(917,8560329699374241464454),(919,68725986967572),(921,69826370846779),(923,17114120342),(924,3837377668281373466660),(926,3837377668281373466665),(927,1153060607592603709),(930,118209849401479),(933,9445746396616225054880),(935,2150098844208105591415719610859524),(936,572011034853392434),(938,572010485164728385),(940,53330676514864),(945,2150098844208105591415721020260358),(951,14647106646730057334788),(957,1117012568181407864),(963,14905541226988472623148),(968,127558852591785),(974,25994340330651076257693700),(979,9445804950009323200717),(981,1416267478572188039795634276340411332596932629),(983,1035926876180766772),(985,14647138180723541983236),(987,67102983902946036691419280),(988,139653278580805),(989,1144039658134380649),(991,1116972980930379896),(993,1026919679208005684),(995,1135032458745421929),(1000,4464575992130506637319),(1007,68727664730189),(1013,139104060448961),(1018,554003234286264358),(1023,468430992672546863),(1025,13691822217),(1027,55528894308372),(1031,56631157776466),(1032,101167217877125),(1033,846777897163497605),(1034,69827377741886),(1035,6308945942),(1036,8389435469),(1037,113260906021007),(1038,4027015221),(1039,55615273738284145050394711),(1040,633902378470230612824957403286),(1041,2147663889),(1042,1013432525396541492),(1043,6174728212),(1044,846776246486589580),(1045,12147720312),(1046,1134995625105686592),(1047,1053948428495978658),(1048,495453140528439366),(1049,1116981226327769152),(1050,12950091770787864870978),(1051,9408852908468805836960),(1053,57181383393316),(1054,17114267798),(1055,136904298913942),(1056,8412724170455587283040),(1057,8633945523490613698722),(1058,136901278269492),(1059,16711122996),(1061,16979525684),(1062,101166412382343),(1063,9445602264933595545769),(1064,6936804533563641110676),(1065,12349259839),(1066,140754603008190),(1067,468429891147554852),(1068,140754468577468),(1069,1153060607593250925),(1070,5839028244),(1071,69825498669118),(1072,4563820564),(1073,1144045712428294318),(1074,9445602264933326987424),(1075,9445872504002324045993),(1076,12349366422),(1077,90713736257586),(1078,69827377725500),(1079,572025878327337013),(1080,68725651243059),(1081,45633759518740),(1082,572010484829143110),(1083,13540387581146570522690),(1084,274854729019115366590001463342),(1085,572025878461669447),(1086,2150190453584585897409895756611588),(1087,1067421839351357493),(1088,549493036850495509),(1089,6778749010),(1090,69825498636358),(1091,16980336855),(1092,6778667028),(1093,486445941139333188),(1094,486445941139406916),(1095,3837377660034230853670),(1096,68725651284021),(1097,3837377681476049936437),(1098,140754603065559),(1099,563003283762225172),(1100,7084360425570017443892),(1101,125357211033664),(1102,6174687285),(1103,68725987065921),(1104,77380034150470326601253037),(1105,8117414164280642797713),(1106,1153052362061512877),(1107,17181958369),(1108,50581091942420),(1109,118761685827731),(1110,9445854489604888641720),(1111,1035949974583173326),(1112,6778748948),(1113,120411020517526),(1114,77379886400858658216100000),(1115,9445786914167316676770),(1116,9445786914167316562080),(1117,10133700616),(1118,47831507435527),(1119,55528894308390),(1120,114905475416096),(1121,69827377856604),(1122,1153027620231151800),(1123,12953518230),(1124,1026926274331279380),(1125,5839044630),(1126,6778667061),(1127,53330676187144),(1128,55530035380265),(1129,999903583431557270),(1130,57181383213064),(1131,262472305868950137102397882384),(1132,125356405727284),(1133,3837314625581896466439),(1134,314473646127153998484904353836),(1135,8295763045718866702401844147273732),(1136,563017029805252677),(1137,454892702778163205),(1138,57177826205734),(1139,6641584526802872205364),(1140,6174572597),(1141,105011884277870),(1142,53332488224785),(1143,67623992074260),(1144,7084360464604760604712),(1145,6778748981),(1146,141303955308668),(1147,68726725246996),(1148,4612172464368527114300),(1149,57179302821929),(1150,864795044452089920),(1151,68725651431484),(1152,68725651308604),(1153,6912983127),(1154,9194176532),(1155,37386952409108),(1156,92370050818182),(1157,3557179428),(1158,11275468809),(1159,136901949825174),(1160,69825297104947),(1161,53331817504836),(1162,4649056922773817245740),(1163,2150098845719447346883892655210500),(1164,6174728245),(1165,95509751922013473775976492),(1166,17114833121),(1167,17114710238),(1168,3837377666631099293704),(1169,572010485164728352),(1170,29139205685253),(1171,7674638263316085088398),(1172,563000534983155732),(1173,7674624745369370738828),(1174,1010197459362780703868869771330),(1175,2751725588),(1176,48855051566222284086320996748709904388),(1177,10067542163),(1178,1040437078246555688),(1179,68727664812092),(1180,292766963879641105),(1181,140200686035094),(1182,8302025731202809495692),(1183,1153061707440644286),(1184,869298644079460476),(1185,140754602959038),(1186,1026926273660190740),(1187,13356171399),(1188,314470321470415540720478142508),(1189,468430992404308006),(1190,1153058409308422328),(1191,1121523865665339576),(1192,9445786914167115235488),(1193,77379886400860857776226464),(1194,1026919676925870100),(1195,9445746394417134690464),(1196,9445746394416664912032),(1197,11140587543),(1198,1121523315909525688),(1199,633896029395852146902847193233),(1200,15503655087),(1201,12752224443),(1202,140200686059686),(1203,846777897163235461),(1204,56630687973398),(1205,140754603008222),(1206,127005942268039),(1207,138553766936645),(1208,8191210148874247389329),(1209,572025877991931983),(1210,1148541614534877334),(1211,1157548812178260032),(1212,999900284091367574),(1213,8301827554674377588872),(1214,544992186539229222),(1215,3837233542096905895941),(1216,130857454854313),(1217,64986551998826948334813319),(1218,633896030576466285619334971554),(1219,6912925718),(1220,9335106449725394895010),(1222,69827377872958),(1223,17114652841),(1224,140203236565161),(1225,9445602261634255282336),(1226,564567155771016743521914978452),(1227,32039596730626465721270276),(1228,55617265986634759698874436),(1229,37387422310420),(1230,14429962424),(1231,752158315597078564),(1232,9334975842585475760268),(1233,14429888659),(1234,3173137230899041058820),(1235,14429987000),(1236,14429986997),(1237,4501496501875354673202),(1238,6510305348),(1239,69825498669088),(1240,140754602877118),(1241,16980222145),(1242,427889798859579414),(1243,140754602934465),(1244,140204712845505),(1246,1117015317564457080),(1247,981897982156210240),(1248,170158465493470305395012922864297048203285),(1249,6778650665),(1250,1144034165945630846),(1251,1148557008100139198),(1252,140200686092433),(1253,468430992672219143),(1254,6494033124651959386247),(1255,106115624247446),(1256,6510190624),(1257,869298094323663008),(1258,486445941273698372),(1259,68725986951200),(1260,16912310332),(1261,14314961665113761153068),(1262,8389484636),(1263,57179973910569),(1264,257522057053577592775167516693),(1265,68725651284027),(1266,1117010915222388856),(1267,69827176046639),(1268,753731),(1269,172881056776384247378441491193513656885252),(1270,9334921800491338170528),(1271,77379960255384546129690686),(1274,140203236507838),(1275,17181958366),(1276,17114833118),(1277,140200686092464),(1278,37782769240639187515318308),(1279,144297005303156175664515220951581633691652),(1280,2751725573),(1281,37480722203628425615786028),(1282,123616465476733269268643844),(1283,486445941273698340),(1285,32038895664264827462058000),(1287,12839492374438441771084),(1288,6778707988),(1289,140204713033950),(1290,1026940575633997924),(1291,6789149499135154405470),(1292,140204712902846),(1294,1013422626436186257),(1295,57181383303245),(1296,17114579137),(1297,68726456885325),(1298,14899929286),(1299,14899937495),(1300,140204712976574),(1301,126455984914534),(1302,14429986982),(1303,17114530007),(1304,140204377374935),(1305,1144020420103487504),(1306,17114652897),(1307,468430992672809039),(1308,1153039714992767040),(1309,140754602934479),(1310,932341890627543180),(1311,105565263986752),(1312,122408425186410819356295234),(1313,17114833071),(1314,12751912999),(1315,37480722217145821701881900),(1316,468429892825489444),(1317,262470492037476332790708486148),(1318,8389271629),(1319,269902968788186869195566759980),(1320,269902968788186869195566759997),(1321,1837529677708247086),(1322,9334899274795613192337),(1323,119688342092277903713206338),(1324,14905446628855839596585),(1325,53332622827552),(1326,571992890025566240),(1327,130857454854319),(1328,117659891892310),(1329,9445881512302029930658),(1330,981902380337037398),(1331,103912372674652),(1332,1117015867790123158),(1333,21103644601263457654040081686669410348),(1334,6174761028),(1335,9408893446911222489250),(1336,468429891281420293),(1337,468430992873914404),(1338,563017029805285453),(1339,1153027620231151761),(1340,7674638256168252850309),(1341,17114833127),(1342,68725987065888),(1343,17114521784),(1344,1053948428160475298),(1345,122060220317767),(1346,122060219670551),(1347,468430992873791529),(1348,7674633752568625479820),(1349,69827377872990),(1350,936844940499099788),(1351,981902380201853007),(1352,15089670863666976956420),(1353,2147663879),(1354,562985690770808864),(1355,4612154448320548937796),(1356,8032148671856337681366504849129516),(1357,98531291680774055686422596),(1358,468430991464718404),(1359,3837386691975785865248),(1360,468430992672694351),(1362,104465954103465),(1363,1148538315999994054),(1364,549957119701172210641203032638279221911596),(1365,6778748933),(1366,563017030878896181),(1367,1153060607593250989),(1368,1035946675980648582),(1369,126455112474729),(1370,92369111253032),(1372,91816133959767),(1374,104465953898535),(1375,1121527164602982497),(1376,37480722203628425615786021),(1377,262471701406067351385574752260),(1378,10810269458237556883522),(1379,563017030409093165),(1380,57181383442468),(1381,1148554809076883646),(1382,1035925232349929606),(1384,118761685827719),(1385,486445941139210260),(1386,563003285842878496),(1388,1581123),(1389,5503483957),(1390,548917),(1391,544996034964398118),(1392,75263934305763913476087968),(1393,8389402691),(1394,9408852909568585629841),(1395,9335065933273747423377),(1396,123153825849411),(1398,544974042382540808),(1401,8120721449),(1402,88859885123832280323784710),(1403,140754602811582),(1405,2147647505),(1406,118761685901462),(1407,292768063391268881),(1408,9445746397716005126337),(1409,122060287959175),(1410,9445746396616225038496),(1411,1153045214564942040),(1412,22542136016913),(1413,1139534415481462938),(1414,6979870728),(1415,123709958086810),(1416,68725986828341),(1417,7674768869354546274440),(1418,923334691372802184),(1419,1062977070777794597),(1422,1044961020786090148),(1423,1648386740299874343),(1424,127005942423702),(1425,57177826205732),(1426,8302034741700733354119),(1428,88859885128367218314510342),(1429,3837359668177857462295),(1430,139104060408001),(1432,68725986852924),(1433,9445881514501858492578),(1434,563017029805056045),(1435,69823398966405338145874054),(1436,127008962560169),(1437,563000534513369133),(1438,69825498636310),(1440,35738288988177),(1441,15053020599040051101762),(1442,121504558719036),(1443,14429913254),(1445,6778749015),(1446,468430988847120391),(1447,1148557009174143198),(1449,77380403053828803833544864),(1450,495453140528414807),(1451,1324083581899038729),(1452,311992929976338370547801489474),(1453,76771438557433324471173196),(1457,1148541614467629206),(1458,1153045214564819104),(1459,140754602959041),(1460,140203236270249),(1461,563017029805154349),(1462,122060287959187),(1463,69826371084375),(1464,2576128491667288936085707345477676),(1465,544991085618315332),(1466,8634089656273022886021),(1468,53332622811168),(1469,262463237744553761983627837444),(1470,628944875140655635248625090734),(1471,32038674249289998237229062),(1472,1008926177124515936),(1473,262470492037476332790507159556),(1474,454892702778335252),(1475,8560118009301034123397),(1476,69824827506767),(1477,119687567288493311217205314),(1478,1648378493358686257),(1479,136901949726870),(1480,262470492037444807593115566084),(1484,91816200634409),(1485,130857387729062),(1488,3556950024),(1489,10133872648),(1493,33551602663459632861003820),(1494,896320790592208983),(1495,53330676531248),(1496,9187491977934352736390),(1500,14429765695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e143bb89eb0071 0xb2c11080df01ba 0x11941b6881701d2 0x8862f6800f0892) (w 0x2c2149c01f0e19 0x1a6412c81cf0476 0xf3c24385df0512 0x604252808502b6)) (q (w 0xe4c1d6851d15ea 0x28440c483b1021a 0xecc3718249068e 0x19a432c86870cee) (w 0x11941b680eb0caa 0x116c1f6881701da 0x2012042c44908b2 0x16043ee8a8b106e))) (q (q (w 0xe3c561815108fe 0x21424d83b1021a 0x116422d849507da 0x11941b6845f0bda) (w 0x4c04a40858892 0x44c20182851502 0x8941b18129025a 0x192425887eb061a)) (q (w 0xcbc0af877f0f16 0xe3c1e840b1807a 0x1e141b6849b02b7 0xb3c11f831c844b) (w 0x8ee4368a8b102a 0x288c11288d908ad 0x2d9a12cc4490a3e 0x2a2c1d6c78d0c82)))) (q (q (q (w 0x9640fa89310a76 0x37c080877f0162 0x1a1c340808501a6 0x3ac1d986590492) (w 0x11941b6881701da 0xcbc15c40858892 0x116c01781cd034e 0x88404280dd00e2)) (q (w 0x3c224881701d2 0x5440f983d0810b 0x11fc086842b0816 0x118c1d9807b0862) (w 0x97c1b584b708be 0x116c1f684950912 0x14e2058c44908b2 0x7ce3c283b3125a))) (q (q (w 0x2c604285ed0161 0xfcc12b851b1531 0x13143c381f313fe 0x196c29c89210986) (w 0x112407681010492 0x37c3c2877901ae 0x7cc4f0846883e7 0x7ce06f87790892)) (q (w 0x3b44e081c513fd 0x71651180d701be 0x236c0fac2490d49 0x278c29085290bbe) (w 0x121424581e308ae 0x2aa426442218892 0x1b9c37f825d14b2 0x1a9c3558a0511be))))) (q (q (q (q (w 0x103c11083d10d52 0x7cc51181c508d2 0x1e143bc80d70892 0x102c4e141c581be) (w 0x1de41d9850d07a2 0x1eac26441f38f0a 0xf443548a050dce 0x7cc234840f0a1a)) (q (w 0x1ddc02a878b1446 0x112422f85ed038a 0x1e143bc80d7096e 0x1c4a0e2c0df0efe) (w 0x5844ff826315ce 0x1e2c25887850ef2 0x71405741f38efe 0x37c06b84b703e6))) (q (q (w 0x7ce0b08b52815f 0xf42110c77f096e 0x130c26285f70fbe 0x1214245835084b3) (w 0x37c0f286fb078e 0x13221a8c44901ae 0x96437683510c1e 0x7140f28777015e)) (q (w 0x1de43c2844901ae 0x2c406f800f010a 0x5400d8292815f 0x145c11083f7083a) (w 0x130c3c6864108fe 0x5b425b845f0906 0xf42110c03d0efe 0xa4e3c287790c1e)))) (q (q (q (w 0x88414983c30991 0x9643c683370dda 0x79405780550f16 0x1de43c2877f038a) (w 0x117c05880df01ae 0x12dc2f6800f0892 0xdfc22d4085810a 0x216042844901ba)) (q (w 0x116c40b837d0311 0x27b2057c44908b2 0x1ddc12a832f061a 0xbc0a8815703a2) (w 0x1e2c05780711402 0x112422c845b093e 0x1e1407f86da815f 0x3b405780dd0cb6))) (q (q (w 0x1124232836d01d6 0xe0c48940af902e 0xc344e488048163 0x1e6c40082670e42) (w 0xdb41d9815a8313 0x854119867482b7 0xa840e681d10512 0x6240ad802f1216)) (q (w 0xec4086815702aa 0x116c24b849d093e 0x119405780df08b2 0x1e2a057c449102e) (w 0x14a419789c71236 0x13c40ab84570eee 0x1ac46d82130216 0x196c35683b311be)))))) (q (q (q (q (q (w 0x11245c586a307a2 0x1e3425c84bd096e 0xb5c06b80dd097e 0x2c43bc80af0f0a) (w 0x55c27f40b18892 0x71631a89f68313 0xb8c0aa89c90e25 0x7143c5861109fe)) (q (w 0xf9c1f781890eee 0x7941e88b4308ae 0xb5c06e80d70162 0x11243bc87850f1a) (w 0x12e425f84bd096e 0x2c6042800f015e 0x71407482cb1079 0x13c44008805020e))) (q (q (w 0x37c22c82d7093e 0x12dc25f80b115ba 0x3c2248085015e 0x62c15040858bda) (w 0x214c31040af85d6 0xfb43b6815b090e 0xd2c48840b181d2 0x2c4017890b0542)) (q (w 0x20f43ba83b1021a 0x116422d875f0596 0x1124232875d01be 0x17b4007881701d2) (w 0x23343ae40b1810a 0x62e042800f0892 0x126c3b985950fd5 0x1d9c1f6876d02b6)))) (q (q (q (w 0x2c40c5837f0ed2 0x116422d881708ca 0x3c224875d01be 0x3a441e40b1810a) (w 0x79606f8a1082b7 0xbc15082ed0949 0xf4435183b30dba 0x3a441e8775098a)) (q (w 0x1d843af82cb04be 0x116422d83ed0eda 0x37c05884890892 0x17b400780850eba) (w 0x1bac02e82b88443 0x1d841d980230222 0x19045a9405d81d2 0x1741e884c50eea))) (q (q (w 0x59c1978149029a 0x1224110825f01d2 0x117c3b380b1096e 0xfb424a876d0ec2) (w 0x1d7406f845908b6 0x17b40078449010a 0xf4435e831c80bb 0x179c3b440b1847e)) (q (w 0x127c3b9818b0443 0x1d7406f845900ba 0x3e224800f010a 0x2d4a02ec2ef158d) (w 0x64c0e5418b8c7a 0xdfc1c78b828527 0xb4e16985de86a3 0x15321f9c02912fd))))) (q (q (q (q (w 0x5f4107441d837e 0xad415b8327065a 0x235c1e04487807a 0x16142c185de8a73) (w 0x19a63438af48c1f 0x104433bc5fd07a1 0x74233cc6230c42 0x104436f46a5842e)) (q (w 0x1ab631086230bfa 0x19a36dc37d0e1d 0xb3c31040678132 0x16c42a445ff8bfe) (w 0x6c051470f8ad2 0x53421c8445087e 0x1a8a051c03d0a2a 0xfb425286dd071e))) (q (q (w 0x1b76355851c894b 0x1b32390c38f0726 0x1f623d5c4a30936 0xba41ee48378962) (w 0x20e61e18a0e87bb 0xd461bc839506a1 0x212632286470f29 0x1f9246dc5951659)) (q (w 0x19243f248df93ee 0x246e0be82b29223 0x24b631a86330f29 0x244649689110f45) (w 0x1844496c3ef0b21 0x25fe2d88b9a9263 0x262e3f185e90efd 0x1e024ddc6450efd)))) (q (q (q (w 0xf419549c18bce 0x83e01e820e8657 0x20ba410c03d1041 0xf445b482f807a) (w 0xc0601e8300916f 0xbe217fc03d05fd 0xf417d42f9807a 0x151601e854485f7)) (q (w 0x22d22d1c03d0b45 0xf44a948b5807a 0x254601e895092a7 0x261219dc03d0675) (w 0xf44c44985807a 0x5601e80149313 0x9e24afc03d12bd 0xf400d4279807a))) (q (q (w 0x7e01e801e8037 0x29ba4e3c03d1501 0xf42e749c9807a 0x22e601e88b88b9f) (w 0x2cca4f0c03d14c5 0xf442149eb807a 0xf601e8b749087 0x1d224f6c9dd1001)) (q (w 0x5f43a3875b12fe 0x25fe10f85908e93 0x254a4a8c65112a1 0x1f924f8c651060a) (w 0x5438649f39442 0x282607b82b093ff 0x177a4f9c9f30f29 0x8e44c64a0d83ea))))))) (q (q (q (q (q (q (w 0x180c4d54a0f847a 0x276e32f89da9357 0x2b9a50dc30506c1 0x7c37a4a6382ca) (w 0x7c00d870894df 0x70c0424a81802a 0xe0c50283d0810b 0x116422b89e901ae)) (q (w 0x1e6254cc4491556 0x2da444d4aa39442 0x112422b8a991546 0x12e425e851f096e) (w 0x2a643fd4aa9801e 0x1e8c1978413036e 0x12e425e800f1552 0x103c20a88308827))) (q (q (w 0x115c4f4838316b2 0xcdc50d4a998892 0x286e0b082c70c82 0x2a8c50d89350189) (w 0x31604280e913e6 0xaca20bc32f082d 0x3142344a1b8686 0x115c1c18b59081e)) (q (w 0x12dc2248a990096 0x1a340fd81ac8097 0x14fc1cd824903ea 0x7d2062c51b1062) (w 0x16bc0fd823d0fa2 0x30c5028707018a 0x11242ef8aab08b2 0x1c8a061c51b010a)))) (q (q (q (w 0xa4406140c58502 0x105e320841683f7 0x105c49a82bd1435 0x122c0fd89f31546) (w 0x21402583c9079a 0x59c4a8404b896e 0x12c3f287a30eb6 0x2192025c413001e)) (q (w 0xe3423441fb8c7e 0x57c16081fa879b 0x5dc3e082d683f7 0x3c19781fa8827) (w 0x1ddc06f841283f7 0x250a0fdc04b03f6 0x116406f877f0c82 0x7ec0258449065e))) (q (q (w 0x104e44e877683f7 0x7ec20bc89d0f19 0x12e224804b0826 0x7ee207840b0775) (w 0xd941b383030655 0xbe419583608607 0xbe6181826904e6 0xd941b383090655)) (q (w 0xc0e3a1863f0502 0x17ac3a3815f05f1 0xbe600782c70c7e 0xbe4195c5eb0fe1) (w 0x16e417d42f98096 0x18fc140862b13f6 0x12dc06f8731066e 0xbe42248417001e))))) (q (q (q (q (w 0x190600d89fe85f3 0xbe422c468d803e 0x17ac3a342f98892 0x15dc0cb8b1c8e47) (w 0x11242f584128fa3 0x12e02582f90f2e 0xbe61e183c70991 0x132625b81c50095)) (q (w 0xd7202ac0550efd 0x27ce41788659086 0x112426485e9082d 0x7c37544c98096) (w 0xc9c42149fb802a 0x264a4ffc36706c2 0x27fc17e89891086 0x11242f484129087))) (q (q (w 0x2812025c04b0992 0x104e224878301ae 0x162c2eb886b0a65 0x272c59444c98c1a) (w 0x264e294819090d7 0x11a254cc2ed0c21 0xecc08586650092 0x2a8e224815701ae)) (q (w 0x27a425c84bd07a2 0x2aa62248457005a 0x62214dc5d70535 0x112422b8aa907ce) (w 0x2ade0258aa9904e 0x29ba55dc2bd001d 0x1a62537c0150036 0x1e2a563c2e505d6)))) (q (q (q (w 0x4041df4acf81be 0x2d64207840b08d2 0x209c22489e9156e 0x65431e89e095af) (w 0x1f6430882e3054e 0xe0c1f787230fe2 0x12dc00785eb15ae 0x115c41380d3156e)) (q (w 0x902573cabb0892 0x134085834b069e 0x11a42d580530092 0x1a4407687010d2a) (w 0x30c29085df03ea 0x115c01689e313d2 0x2dac30682910892 0x1bba026c82701ae))) (q (q (w 0x1fc441e80f701e2 0xa9c0078199009a 0x2aec30682e30bd6 0x122c0f1882701a6) (w 0x1360258ae70792 0xae2061c0df0efd 0x3a43c18343036e 0x103c20a84691062)) (q (w 0x2adc1c180df16b2 0x3c413845713d2 0x906224804d082e 0x104c17cc6ed05f1) (w 0xbe21e4c38d1672 0x1e041e484690766 0x90456b83ef1532 0x115c01689e9156e)))))) (q (q (q (q (q (w 0x13402588270892 0x147c46c4241801e 0x209c06f844908ae 0x25a43c142f9809a) (w 0xe342318b390793 0x16421f7c7810892 0x11a41d984138df6 0x2dac06f82f907de)) (q (w 0x9041e3848b03c6 0x115c01689e9001e 0x13402588270892 0x90614d860c809b) (w 0xbfc409429b8a52 0x3dc07881b10dea 0xd0c41e891b0566 0x2034042877305f3))) (q (q (w 0x1e2a1f7cabb009a 0x112402683ef113a 0x7ca1f7c5e9009b 0x18cc25b85ed08be) (w 0x1e02290c0c30962 0x2aa429045ab81be 0x12c1f78459082e 0x2e02025c04d0892)) (q (w 0x167442c86130956 0x1d0c19d85b70602 0x2a8a026c3410c62 0x17a417c43ef81ba) (w 0x12c17cc49f001e 0x5840c544179576 0x6dc2a187da8317 0x103c20a82b3034e)))) (q (q (q (w 0x128c3d48b590686 0x1d9c55d804b090a 0x105c2468417010a 0x17b422f818a882f) (w 0x12dc02584950317 0x65413b81e6891b 0x148602b82b30676 0x214220bc48d082d)) (q (w 0x12361a0833b05fe 0x121424f84a316b1 0x1a462428b588c67 0x1e2a4f4c3ef05ad) (w 0x12c25b849f13f2 0x1a4402549f9882e 0x125425b818a8d23 0x12c4fc877f0317))) (q (q (w 0x2ce43d74417882e 0x96c3a749f9871a 0x1c6c176835904c2 0xa40af815d0f2a) (w 0x544083810d01da 0xb04181425b8f52 0x14f40db87da8607 0xbb414e85db0e6e)) (q (w 0x11a407483030f2a 0x96c319840f082a 0xa4422480c308b6 0x2143b387a9082e) (w 0xb5a12dc04b093e 0xc0e20b8add01be 0x1f8c25b863111bd 0x83a12dc25b0606))))) (q (q (q (q (w 0x4b4094808b0226 0x1c5c37a43038602 0x96a20bc7730f42 0x6420c5c04b0316) (w 0x1954294821d0cf6 0xa842eb802f0c16 0x3b40758287053a 0x1e6212dc08501be)) (q (w 0x65424348df9672 0xce41074aa3854e 0x20c41954aa9867e 0x11a40748b210ff6) (w 0x2ca2195c40f082a 0xcac5ad4ab78a36 0x1214224878d1576 0x127c25180850eea))) (q (q (w 0x1fea195c18b0096 0xac40d381b70a86 0x1054234832f01d2 0x12c2248633081e) (w 0x62c3ba82c10f8a 0x2ce43fd4633810a 0x1a4412d89b495af 0x128c24f87c50892)) (q (w 0x18cc3d182ed0096 0x1e3212dc32b0316 0x210a195c80d0bd2 0x1a46160863382da) (w 0xb5c3f289110c65 0x1e8c160832b01be 0x1d6c3e280850eea 0xb5e0c5825b101a)))) (q (q (q (w 0xcae25e89e91685 0x62c12d85e91019 0xe142f387f09223 0xcac12d880d038e) (w 0x116c0c5804b0f8a 0x24443c6844901be 0x2192025c18b05ae 0xc34427418b8226)) (q (w 0x82610484fa838f 0x1e2c1988635038d 0x127c00782f90eee 0xb043bb41c78412) (w 0x3c0e3825b9576 0xecc147845a838f 0x2d0a147c44907de 0x55c14784fd0812))) (q (q (w 0x71c40b846506da 0x71e02584490412 0x2b7422d835108c9 0x125c40b80df01d6) (w 0x71c02584491232 0x18c42ce8820838f 0x1dfc2f587d88413 0x12c0ad8816851f)) (q (w 0x117c26e81f282b7 0x7ce24a85ed0c7a 0xb5e26e863d0c51 0x2aec3bf82f98686) (w 0x1f620adc1c702b6 0xdf4195c7db1672 0x116c232838d0726 0xa4402584490186)))))))) (q (q (q (q (q (q (q (w 0x71c042876702b6 0x11240f98458838f 0x56e0ad81c701be 0x27ea0e3c7ab08ad) (w 0xe4c3fd41f38036 0x3a43c68abb1642 0x112423280850eea 0xfbe0ad804b102e)) (q (w 0xe341c98ad70f71 0x11941f780df08b6 0x2143ba804b0892 0x10241e8404b82b6) (w 0x13f44d78b790766 0xdb425f80ff01ba 0x21d425f881702b7 0x2b0a1f7c4490096))) (q (q (w 0xdb425f8b8906fe 0x125c22d83ed10ea 0x12c22483ef08b2 0xdb43b786cc87df) (w 0x35c3ef84c50986 0x18d602585f701ba 0x2b643b7c3b304b1 0x112406e863508d2)) (q (w 0x204c37846358096 0x2c844b080f111fa 0x281433287990086 0x1e3c12c80d701ba) (w 0x12c00784490c6a 0x62e0c581288c6b 0x3c182828113a5 0x44c4f9482182be)))) (q (q (q (w 0x1bc407b824a909f 0x6540898111041e 0x1cd415388130252 0x1e641468a0490cb) (w 0x25844d5858f16e2 0xb8c47e860b0462 0x17ac3cb838510ca 0x12541b585f70892)) (q (w 0x6d407b82b6851b 0xa3407180e50de2 0x964410879502c2 0x18d422d845906d6) (w 0x1f7c1f7800f0892 0x4a2146c04b0bee 0xe542344635909e 0x35c06e876f0cca))) (q (q (w 0x12c3bc82590892 0x19444c24821851a 0x1cc417d830904d2 0xdc065870c8613) (w 0x9cc427812b0292 0xcbc184835d0316 0x208422c84950e2e 0x1cc43bf877702ce)) (q (w 0xfbc0078449051a 0x62e007825b096e 0xd74200827f0129 0x213c4178635024a) (w 0x121c0788416812b 0xa9c0ca81990bd2 0x25041968aa4851b 0x17a43ab428d851a))))) (q (q (q (q (w 0x57c4c589510613 0x10061f7818b065b 0x28fa20bc1b51411 0x1e2a200c18b0802) (w 0x117c200877700aa 0x62c25b83ef0bda 0x1adc3d5823a80ab 0xdb406080dd0cb6)) (q (w 0x1874208881700a2 0x112402584650bee 0x214163828c8317 0x3c02a818b01a6) (w 0x177c29b851c8317 0x17fc33682d51356 0x2c2146c5f70c3a 0x119430e841106d6))) (q (q (w 0x1044355828d0892 0x116c232861d06d6 0x205441384a30936 0x2c602584490bee) (w 0x62c05883ef0659 0x3a4277418b80aa 0x28fc40a8817062e 0x154007804b0316)) (q (w 0x1adc112823a8317 0xecc3ef865b08ca 0x11242fb881701da 0x192434842258ef2) (w 0x374112878b0477 0x8963bb873101ae 0x2c43c586490c65 0x1dfc3bb825b044a)))) (q (q (q (w 0xfbc02a818b0e62 0x177a02ac00f0096 0xdfc5c840b18e42 0xbfc5548aa48317) (w 0x1c2a112c8131022 0x1f6a12dc0f101ee 0x89412d8b210726 0x12fc0078abb0e86)) (q (w 0x2c843ed42d58096 0x1a3c23483d701d2 0x17a43f1825905aa 0x2142248abb051e) (w 0x12c25f87a9001e 0x35c06e866485ab 0xd441d886c4865b 0x130c1ca832d08b6))) (q (q (w 0x1124234836d04b2 0x2c8451543ef8096 0x147610983588803 0xf040c781050432) (w 0xf4433d83e91492 0x24196865508ae 0x35c06e839506a2 0x131426180850892)) (q (w 0x15402585eb06da 0x112423483ef04be 0x18ce1f686de87df 0x40406e8b0d0edd) (w 0x66a31ac3ef0096 0xbfc09482a70226 0xe14391816112f2 0x116c24a836b0ede)))))) (q (q (q (q (q (w 0x12dc2248635104e 0xfbc07482d50096 0x1a5a0cdc00f1576 0x185c2ef835505a2) (w 0x20c428d86870c36 0x3fc0048a2b07ae 0x3ac23180850892 0x116c1b586328013)) (q (w 0x2c840cd8009104e 0xfbc0748abb0bd6 0x12fc00780550892 0x2602584c50986) (w 0xf4412f837f0765 0x1314261882707da 0x1124069845b06d6 0xef2004c0090096))) (q (q (w 0x3fe1ca8469008a 0x2c20cdc23f0b59 0xdb422485f70936 0xf4406e83b28163) (w 0xdb42fb87df0936 0x112422d845708ca 0x1002168c04b102e 0xe4c16880e91576)) (q (w 0x11245c48465102e 0x1b243a842d58096 0xdf41a883b303ea 0xe4c16a80eb06fe) (w 0x1441b68175001e 0x2440b844908ca 0xb42004c04b00aa 0x11242328a8b0822)))) (q (q (q (w 0x26ec3c540558096 0x11fc196851304b2 0x17b422f80ff02c2 0x12fc3bf84b70ef2) (w 0x115c24a845b0012 0x2aa207fc4490096 0xecc23442598fa2 0xde446c83d113f2)) (q (w 0x3fc3bc844906fe 0x2143ae84c3098a 0x154207fc0090096 0x6dc5618b6f0b4a) (w 0x1de41e087af07d2 0x1b8c41c8465071a 0x56c06e8101065a 0x1de422d845700aa))) (q (q (w 0x14400480850eba 0x3fc40b844908ca 0x27e446c40558096 0x112407f846500aa) (w 0x2604280090eba 0x156004844915b5 0x3fe30f8b8d06a5 0xb4632284390a29)) (q (w 0x83a16ac6511171 0x25da1ebcaa911a6 0x279c1a943ef8ca2 0xd4414580b08803) (w 0x22da058c37d06d6 0x1dbc23444638502 0x1f7c261837f0162 0x2c61b584490bee))))) (q (q (q (q (w 0xa8410e802f1325 0x1522d6c2ed0c16 0x2c602580090162 0x227216ac16105a9) (w 0x2c622480090162 0x18ca12cc2590571 0x12c26284c3097e 0x2274058805506d6)) (q (w 0x1eaa058c4490012 0x115c06c80e10cb6 0x16b418e461788b6 0x1aac33e86b5051a) (w 0x115424d87ab0d4e 0x185c11f85f70fbe 0x11940288a8b0822 0x2dea146c44915ba))) (q (q (w 0x2cd42ff80d901c2 0x8fc146886d08b2 0x205c2328a8b00a2 0x11242fb881515ba) (w 0x2c4004804b010a 0x1e6411d87f8851b 0x285a2d6c1b702fa 0xdac25285ad0bfa)) (q (w 0x294c5b745ad89da 0x1ab4252831b0766 0xe4c1bf83ed06d6 0x1124232804b1712) (w 0x129627680b1102e 0x16b230bc8df1289 0x11541c986170582 0x1124232838d01d2)))) (q (q (q (w 0x20b41f780c48b5b 0x12942d6461789da 0xa34058804b102e 0x2524311428d80aa) (w 0xcac24b8ac2894b 0x11945c4838d0726 0xdac1bf837d0892 0x2c4146805507da)) (q (w 0x3c00489190096 0x3e10c81908013 0xd8a025c3e90775 0x2c843f94055938e) (w 0x6b4374853f01e2 0x1a4c0fa868b0046 0x160c2c081fd03fe 0x1ba2011c76d0f6a))) (q (q (w 0x2c63a680bf044a 0xe6c3f48b390fe5 0x63c2348685071a 0x8c33f800101da) (w 0x2c43b681f70d26 0x177c30f8317082e 0x160c2c085850892 0x1e1455d80850eda)) (q (w 0x14fc3f940238012 0x160c2c081a7036e 0x7d61be852a8163 0x2d543f98b390fd2) (w 0x1db42c185810afe 0x286a0fbc0850012 0x2014042876d0162 0x243c28abb0046))))))) (q (q (q (q (q (q (w 0x3a405882b68047 0x214004876d102e 0x1e6c16a87dc851b 0x182c30482ed093e) (w 0xcae2c2874d0afe 0x201430f83170565 0x2c42c08585123a 0x286c40243e98eda)) (q (w 0xfa43ee4417897e 0x2c41958801082e 0x2401180850eda 0x17cc234428d851a) (w 0x112405881f7071a 0xc5c00480850eda 0x1f7448e88050c3e 0x1e6c55688010b02))) (q (q (w 0x2143b6828d0582 0x242bf85850046 0x41c074873683ef 0x7dc25f84f1100a) (w 0x37c3b6889d0162 0x240118449010a 0x3a439b88048047 0x2c401188170c3a)) (q (w 0x243b685810b0a 0x9a417d4009810a 0x1d4a011c9ff116a 0x1efa042c7310bca) (w 0xad20fbc0f701e2 0xa9c0ca828d9552 0x17940fb897905fe 0x1254533432b844a)))) (q (q (q (w 0x4d40478127024a 0x3c438682b31552 0x6dc1e4413581ee 0x1124074813507d3) (w 0x4d60048161010a 0x3b4080818b0779 0x130c22483930792 0x1e0c06b8779098a)) (q (w 0x58419581351642 0x240698085096e 0x15cc370854c8203 0x1f842f2877e826b) (w 0x12fc00481010793 0xcac42287888203 0x262c004808502c2 0x12dc06984bf0202))) (q (q (w 0x1e3431c89f68203 0x2140b0832b0f12 0x83c06782e0882f 0xa9c40981950f7e) (w 0xacc0d881b505fe 0xb86405848d09de 0xb8220bc009082d 0x3a41f4448d8bca)) (q (w 0xd0c22480390566 0x24042848d0f1a 0xcaa080c0d30202 0xbfc09e432b82c2) (w 0x1dec257824b056a 0xcac0fb84db09a2 0x4f60428161044a 0x202409e889f0fc1))))) (q (q (q (q (w 0x2408080d30bd2 0xc5c5c742258bca 0x1e24080820b102a 0x1e244228009044a) (w 0x1192105c009044a 0x56e224881702b6 0x89606980090919 0x1e3406984dd082d)) (q (w 0x55c53e88468497 0x8943c4824b0efe 0x2404281010416 0x6540fb84868203) (w 0x1e7c18282a71026 0x8a105c5e501a6 0x1dfc112c15f0c9e 0x87c4ed424b897e))) (q (q (w 0x1dfa1f4c23f0657 0x1ddc125822502b6 0x82e042820b0f12 0x8962f280d305c1) (w 0x1ddc3c6863b08c5 0x40410582250f12 0x248a080c009010a 0x4f43f08157093e)) (q (w 0x4f600485e91012 0x1efc0da81f7056d 0x2409e80e301ca 0x6d429082b6827b) (w 0xb8407180e50f7e 0x2409e880b0ea6 0x204c0fb413d8bca 0x1efa105c009060a)))) (q (q (q (w 0x82c55180e3109a 0x243cf83051026 0x255209ec13d0bca 0x40400487890bc6) (w 0xaf43c44101827a 0x4060048101058a 0x25209ec4951695 0x256182881310a2)) (q (w 0x83a105c4a90ef5 0x5644764225867a 0xb8607189328497 0xcf632284450a31) (w 0x273220bc4db0ef5 0x15e44a7446380fa 0x148624f8998891b 0x118a2b9c4b7101d))) (q (q (w 0x12bc00f446384ea 0xcdc56545ad8952 0x18d608a877a8be7 0x82a31dc1531045) (w 0x16b4320420b895e 0x1dc1df46418952 0x129c256868c8c9f 0x100618d84008cff)) (q (w 0x4d2342c1110f7d 0x2aa45c74135836e 0x1a4e017899a8d23 0x19c234bc94706e9) (w 0x116a356c4a30936 0x1a842c845258a4a 0x1ade19f82b88d43 0x4d2362c1430171)))))) (q (q (q (q (q (w 0xbb4143413581ee 0x1b8e4b7845a8dc3 0x16f238bc4dd160d 0xd1c30b47218872) (w 0x1c8e323879e8c2f 0xa7414f82eb0321 0x18d631a81488e9b 0x18ce22d863308b1)) (q (w 0xae23a8c5e70fd9 0x86433a476f9552 0x208e1628b209043 0x2c22416c5e90eed) (w 0xbf413c484d82aa 0xcbc0b1895f06ca 0x62e1b5818a82c7 0x197217ec8890fe1))) (q (q (w 0x2e8239fc2a10e7e 0x258c107484f80f6 0xd8c4b189c690a3 0x22762b287ec90cb) (w 0x1f6245cc98906c5 0x1d1a469c7670ac6 0x1d4c41748df8bce 0x23f629987ec91db)) (q (w 0x1d42488c55f150d 0x37c3a8c4491112 0x107a48cc5e10f12 0x179c3e1441f89b6) (w 0x2c842f387e69247 0x210c0a8810701d2 0x88446f855b0582 0x37c00485610ace)))) (q (q (q (w 0x191c48c80091246 0x179c3cb42218bd2 0x17843cf80090ac2 0x166c2e842218442) (w 0x24662ad879891bf 0x4b408a80930ef5 0x46424949238252 0x13ac1f188508233)) (q (w 0x21644fb83431486 0x13ae2ac8a068927 0xc0418985b913d5 0x24ce145829e90a3) (w 0x25060e58aa91579 0x188430e83191291 0x125442d852a929f 0x257e554814c90b7))) (q (q (w 0x4324b0c3771335 0x24ba03ac07502a6 0xa24338497782ae 0x26160de86b692f3) (w 0x2c824c9c06f039d 0xdbc4cb4999857a 0x7e610b81f8932f 0x8a112c2ff0449)) (q (w 0xb0442140238582 0x214631888509087 0x2521a8c36d06a1 0x8141044095858e) (w 0x19e61b686788413 0x118a46ec26711b9 0x57c04a446382ba 0x19e61338678812b))))) (q (q (q (q (w 0x2bea17ec44905f9 0x134420b49ab82a6 0x1d462f08750882f 0x2ce459084230af9) (w 0x25c41eb49b58ada 0x4540a449719552 0x27360c2829e9377 0x105a4edc1610a29)) (q (w 0x37c3a849e9887e 0x1d442f487888ea3 0x15743ed47518bc2 0x99c0ad49eb8ece) (w 0x15843b449f3897e 0x1d4400489f98ace 0x23be1a588ee93f7 0x27ea4ffc5670ee9))) (q (q (w 0x29ec3dd49fb8bce 0x1fea502c7510012 0x111a503c7f10aaa 0x149c54082a10b36) (w 0x1d1c42844478aaa 0x125422382090926 0x2406f885d08b2 0x3a4271834315ee)) (q (w 0x18c44fb84b708ce 0x1e0a104c7510892 0x281a223c7810aaa 0x2450284470412) (w 0x21043ed42098ea2 0x119e2ad87e6888f 0x1532249c5610011 0x21d643a8841871a)))) (q (q (q (w 0x11240db84930fb2 0x8244fd80090aa6 0x124c3a842098ea2 0x12540b2833c93f7) (w 0x11fc4d584590e3a 0x17b4224845f01be 0x8844fd87810412 0x119c00442098ea2)) (q (w 0x179c3a8820913f6 0x8862ad87828413 0x119a104c5e90411 0x16c42a5433d8ac2) (w 0x1e02233c17d0eb6 0x1cfa3a8c75d0aca 0x6343a7473f830e 0x6ba4fdc0af0542))) (q (q (w 0x95c52e41af808e 0x19762b1865c940b 0x2da146c8690519 0xf608a8133007a) (w 0x4ce26d809d0299 0x208a122c245041d 0x6dc3954a17826a 0x7e60fc852c8e57)) (q (w 0xc5c2d28bad0a9d 0x21d42ea83350c3a 0x58401e4335897e 0xe0442b403d810e) (w 0xcd20c6c18d11c6 0xa72296c1b70ae2 0x147415048578512 0xdbc232451d85d6))))))))) (q (q (q (q (q (q (q (q (w 0x1964334436d86da 0x41608283c086df 0x2312334c0ed1525 0xc6452c48758c92) (w 0x7a462c35906aa 0x214442c4a1b822e 0xec01a80b690a3 0xc0e0ae83029457)) (q (w 0x119251fc099016d 0x15940e84a438bb2 0xb1c1af4a49830e 0x1dc3924a538502) (w 0x297655c82b294b3 0x2bda533c4cf12d5 0x17c0a64a7b866e 0x23ee1c988fa950f))) (q (q (w 0x1ae2138c271041d 0x1c449242018402 0x2a4e133880480e3 0x11aa0cdc19b0c39) (w 0x203c1c985d910d6 0x201451487f29547 0x2a605483589453 0x11862ec84610a79)) (q (w 0x1e6a492c9250491 0x2c7c2a041c5838a 0x15843cb446188c2 0x2ae62ad87fa954b) (w 0x145255dc1670ebd 0x176c3ff4abd82ca 0x2b5e07b82b89597 0x11aa538c07314e1)))) (q (q (q (w 0x8a21cdc0ed0736 0x2b5a114c39308a2 0xaf41594ad7837e 0x15843a34adb836e) (w 0x1c8e321872295cf 0x1a76132865f0d39 0x42a575c433077d 0x124425a4aef82ae)) (q (w 0x2286450820e95e3 0x2156198863f10a9 0x27b6400849f13d9 0x159c3b64a299452) (w 0xdf408749919322 0x43c2f587e8821f 0x2d3c4008aad0f0a 0x1fcc2c2857f0b62))) (q (q (w 0x28a2087c80509aa 0x1e6c08787dd0686 0x1fcc42a87cf100a 0x11b4402410f900a) (w 0x1fa44c8810e9453 0x20143f98a290ffa 0x28a42b087fc9323 0x43e08789910fe6)) (q (w 0x1f3a4c8c5e30fd1 0x25da514c80514fe 0x1e143cd8af581be 0xb1415f82c30eda) (w 0x2c2606489a495f3 0xec432c844d08b5 0x1a1c06f810d00e6 0x1e1416581c3035a))))) (q (q (q (q (w 0xd1c3da81fd0bd2 0x156c29e83970a7e 0x6b63fe85830b02 0x1db429fc0df125d) (w 0xaec16086598f0a 0x2be44f681ad0f36 0x7120d6c10f1452 0x27b40d6815709d2)) (q (w 0x2d8a0d6c7cf100a 0x1ff42ad853d071a 0x1f742c1858108f6 0x6b407d87dd12ea) (w 0x43e08788050f9e 0x15220acc1591271 0x194458041ad8b66 0x1236162848c838b))) (q (q (w 0x1e122c1c16d15c1 0x1e6c4ec85e505da 0x11ec4ee84950b06 0xd240e745839002) (w 0x1e6c0d3807b0ace 0x13bc4e782b90eda 0x1af437647b5862e 0x7fc1e584c7063a)) (q (w 0x2ab40fec3cf03fa 0x1ed20ffc5850afe 0x2a2c0ff878501f6 0x16142bf898d0c16) (w 0x200408787cf0b02 0x13b43e785830ffa 0xf2e1d4847883ff 0x17b40e182cb0569)))) (q (q (q (w 0x156c3f943cf868e 0x2c615c81b70162 0xc5c0fe83cf0eda 0x17a407d861f1526) (w 0x13b430a85810b0a 0x7f60ff87cf021e 0x7fc0fe85e10ff9 0x26720fec7cf09ae)) (q (w 0x161430f81ff862e 0x27621e7c2bf0b02 0xf3c3fe898d0f6a 0x16042f4880101f6) (w 0xc5c05843cf8f9e 0x3ec2c085850c3e 0x10c4279853e8163 0x2a0c2b386151526))) (q (q (w 0x12dc07d80b10eda 0x1e143ee86151526 0x43c3e781fd079e 0x160e16188c68163) (w 0x3ec32c81570f36 0x23ac15a46598ffa 0xb142c085850d7b 0x16163fe865901f6)) (q (w 0x160a32cc87308b1 0x2c42c2458381f6 0x43c0fe87dd079e 0x102c52140b18f9e) (w 0x9f4107410f9542 0x31632880c483fb 0x16cc2378947074d 0xf3e2a5854d056e)))))) (q (q (q (q (q (w 0x16161be855713a9 0xea2376c4a7160d 0x2a141df47b59606 0x221c5a948738216) (w 0x231e25385ed02c2 0xa7402280730f39 0x1e023cec107021a 0x2aba475c8d915a6)) (q (w 0x9e445c430b8616 0x206c15c48b98136 0xcbc07d814d1172 0x192458583db0236) (w 0x231c3a9411b899a 0x1334376847b0236 0x1df208dc1670c92 0x8243e948b98412))) (q (q (w 0x25d626789b69273 0x231a4cec2090e81 0x19743b248c789a2 0x1d043e5884301be) (w 0x17a445c858b0412 0x5b42f385e11272 0x46e324811b0fd6 0xb42421c5e10ea5)) (q (w 0xdf44ea493989a6 0x79c0348108936f 0x3a4140817d02f6 0xc24398886901be) (w 0x79e16086010476 0x82406f85e90ef9 0x19742ca87ca8477 0x17a43be81e70eca)))) (q (q (q (w 0x8243f5823b0b16 0xc3419788748477 0x82411d87d30586 0x37c258873e8477) (w 0x19242f3884b0fda 0x279c0e743098bc2 0x79c18487708b2b 0x179c44e43098bc2)) (q (w 0x17840f387710612 0x116c2c5888a8613 0x197614382e30c26 0x27e43ae876906fa) (w 0x24e442c8a149097 0x12c4186816d0236 0x23aa43ac6490476 0x192442588750e7e))) (q (q (w 0x12c42f4830913f2 0x79e3f5858b03ce 0x100c49c80df0d19 0x5b40f380d3025a) (w 0x12c42f4830d0fd6 0x46e2f3823b0236 0x1a320f3c20914c9 0x1334376423b887e)) (q (w 0xeae23783aa8613 0xad2201c25d1529 0x2aa407d82b903ae 0x1bb624c83d08c93) (w 0x19cc25f875516f2 0x198435a83250bee 0x265a192c1570d36 0x117422c80450052))))) (q (q (q (q (w 0x150239fc107021a 0xf1408580470092 0x1fae1ba84708eab 0x5ca425c0090f25) (w 0x229a43ac62d0b4a 0xbec1b046398c72 0x12dc545488b82da 0x31244ec5150b4a)) (q (w 0x21fc29940c582ce 0xa8414e817f0bae 0xfd45be48eb85da 0x1d444ef43f587a6) (w 0x72a49cc8d90eba 0x13ae0c184eb042e 0x131a025c3ed0095 0x2a8454e4835906a))) (q (q (w 0x27b62078670939f 0x364514c44d08b1 0x2a0e20c83a89487 0x199a542c5e90e61) (w 0x201a54ac31702fa 0x37c5424a9d81be 0x175c302829c950b 0x2a8618b85cc8c0b)) (q (w 0x25c2557c0fb0e6d 0x3741244ad381f6 0x26c17d4ae181ae 0x24ec030896495f3) (w 0x21c40ec493b8576 0x1cc036822890e3 0x10cc25084fe8453 0x6b61cf81ac9603)))) (q (q (q (w 0x11aa47dc55f11f5 0xe845684b03897a 0x1b4027810a95a3 0x2c2e07d8b20960f) (w 0x2c3610f821706b1 0x33e06580cf0249 0xb7609382dd0259 0x2c6621586510a31)) (q (w 0x1fc2287c4390a1d 0xddc15088eb0a4e 0x202c004885d0aa6 0xa82293c2ed01be) (w 0x1a3210ac2150426 0x2c6e247841b07ee 0x26aa58fc4ab0d19 0x28f42de4b27865a))) (q (q (w 0x237e22188de9653 0x11d407c80f30fd5 0x19fc582868c81e7 0x8ea184c30912ae) (w 0x1904289423b8872 0x584320c95716ca 0x145233fc47b09ae 0xe5c1de47eb968a)) (q (w 0x2cb617d8362960b 0x1e22510c4e91441 0x19344a64b2f8586 0x254c13782fa929b) (w 0x1cc445b815f04df 0x254e59787890c9a 0x254c597c5670011 0x1df4510878c9667))))))) (q (q (q (q (q (q (w 0xc9c15c4b339666 0x1ed63da8aa6864f 0x2a9e039806d0cb5 0x106458d84810d7d) (w 0x142c18444198bda 0x1062184c5090a0a 0x1dfa20cc8b909da 0x2c7c45c84190612)) (q (w 0x57c0a4430987ee 0x1254460441981f6 0x52a460c77f0d7f 0xcbc160835d15f2) (w 0x55c3bb873104fe 0x23040a881550e26 0x2c6c1fb84b50922 0x1d72460c77f0612))) (q (q (w 0x8ea460c8c10ace 0x193a460c8c10952 0x243be8471071a 0x10ac28284450e26) (w 0x1dda327c8c11636 0x18fc4b541898312 0x1d742b4819c92d7 0x3cc2c5837711b2)) (q (w 0x1e3446183bb0862 0x11c41c6818912d6 0x23043bf84810e62 0x10ac24a8b1b0f16) (w 0x3ce32783090bda 0x3cc0c4c0090ef9 0x2640a340f39182 0x12445128a8300c6)))) (q (q (q (w 0x554389843d0d1a 0x13fc0a883f71636 0x3ce24a842b01e6 0x1424282850b0c81) (w 0x62458d80f30efe 0x12a43bf40f39182 0x1afc0cec77f0476 0x6744a9877702ae)) (q (w 0x139c34640f381e6 0x9dc324419d89c2 0x11c604884048613 0x12462db84e51425) (w 0x244a252c1750949 0x15a40d644e586f2 0x66e0cd8620835b 0x10b430e84110775))) (q (q (w 0x13d408544118982 0x574569450580a2 0x142e21684f68a13 0xfa454546418982) (w 0x205443682cf0c12 0x3cc28943e98bee 0x265c22b40f38a2e 0x55c1f4464981ba)) (q (w 0x193e07a82b687d3 0x1afe2f689531131 0x14c244cc5770b95 0xfa427d48c18432) (w 0x19c4177831c87d3 0x1884545823f0bfe 0x1aee35586bb0bee 0x7f2489c08b1479))))) (q (q (q (q (w 0x7f60438a79151a 0xae2509c0990171 0x75619d82b503aa 0xee01d83ff0711) (w 0x912087c409021d 0xb62111c2db0446 0x9160ae82790652 0x44c15c881b0289)) (q (w 0xb66486810884f3 0x11ac23285d910d5 0xffe03d8aec8653 0x1d9220ec3a50839) (w 0x6243c4481b8412 0x22361be888c8313 0x1a8c4c684150c41 0x21e2569c5910de6))) (q (q (w 0x187c11b8415090a 0x18044ec83530c42 0x21b42fb8aad07e2 0xfac3384aed85da) (w 0xd641aa8611046a 0xcaa308c66f13c6 0xfc443b432b859e 0x17dc436860b01fe)) (q (w 0x10542fb860d090a 0x197207fc98d102a 0x2b9c1be845d092a 0x17a42f387310e8e) (w 0x1d2243bc631150a 0x2af23a4c5610ab6 0x17ac3984abd888a 0x5ac5724af981be)))) (q (q (q (w 0x222258dc4d515cb 0x1a0432a8ae1089a 0x195603680730cf6 0x1d1407a85871155) (w 0x1926324845c8b0f 0xbbc1a982170c15 0x230c1f58170963f 0x8fc545404b8096)) (q (w 0x52a11fc81502e3 0x18fc53d4b358226 0xeae03183aa94f7 0x298a099c1650265) (w 0x46c30b4a638962 0x23562b088d48c2f 0xcaa20cc32f0831 0x16045d5432b8afe))) (q (q (w 0x25c60ae8970967f 0x13aa1fac3fd07e9 0xe3c58143fd8ab2 0xdb61b687b289d7) (w 0x8a22acc0d51265 0x15543aa422980f6 0x197606f865c8eab 0x1842133c2670d75)) (q (w 0x156c3fc461193ba 0x1fe42aa87ee8d77 0x154c2c488ea8f67 0x132454c45898012) (w 0x1326176837708aa 0x24ce4c6895b1195 0x232c1bb80e904b1 0x2ce41c681b710ba)))))) (q (q (q (q (q (w 0x276a12cc2090eae 0x1c3a4adc4a909a2 0x7c00d801506ea 0x18f453349c5938a) (w 0x149e29387a293b7 0x7124eec55d0ff1 0x17ac5674a678952 0x98617782609607)) (q (w 0x10fc4e285611429 0x16c44ed88a50872 0x81431e86150aa6 0x7c41548628840b) (w 0x5401a84cf03d6 0x174421c843f0712 0x9dc2cc87d1032e 0x154c1028ab3067a))) (q (q (w 0x10e421442058c7a 0x18543a4833a938b 0x13743148009040a 0x1b742ef42058c7a) (w 0x1694499433b8c1e 0x183e59c856d071a 0x149a12ccb0304b1 0x117c40689b50582)) (q (w 0x24cc12c45278412 0x2ce42b6838d0b4a 0x6e42f685270412 0x183c3c54259840a) (w 0x6e42f582590f1a 0x1d7a12cc2050412 0x159c3b945278ace 0x159c2f5875c8c1f)))) (q (q (q (w 0x149c1978ad68dbb 0x1b74104860f0b12 0x27641e845898012 0x66c2ef84c3052a) (w 0x2b7406887070d92 0x1f7c4b986dd0b12 0x10c29a84490bee 0x82412c860f0a3e)) (q (w 0x2412c89ff0012 0x2bb43e14043840a 0x2b5c3cb8999062e 0x27e429a80c501ee) (w 0x8243e385610f5a 0x10c00482050f76 0x9661c687908087 0x232c19d80c70315))) (q (q (w 0x217422c83af0936 0x242b087df0892 0xf44261819a852b 0xcb414a433b8e0e) (w 0x15843f487ad0676 0x17dc3ef844912e6 0x243dd82090f8e 0x232a2c4c2050a6a)) (q (w 0x1624364c39501da 0x1c1e395876c8b13 0x17dc42e836b0529 0x1b7214ac44912e6) (w 0x1c1c14a80df0e56 0x159c29a855308be 0x1b242c480430012 0xdac395877486d7))))) (q (q (q (q (w 0x242a9845f0ace 0xcea1b5c043040a 0x1cac307433b8cee 0x10c004855308be) (w 0xa52021c20906d6 0x88406f825f01da 0xcf42ad87f30bd6 0x10c55c82090d76)) (q (w 0x1832021c2050012 0x2852102c5f9090a 0x1f2a14ac43f0872 0x167c202436b8412) (w 0x3d41e545898126 0x22c0954017802e 0xf2e199882f05f6 0x298a2cfc4451511))) (q (q (w 0x8243e6467789ae 0x143e269850e8d93 0x12c421f82d11501 0x12c428a86c9110e) (w 0x1b240b084d70c8a 0x1cae207887a8e0f 0x1036206840b1515 0x52a3a4c5e70679)) (q (w 0x33408881250446 0x144c1fb8516819b 0x265c5538b048f77 0x112c22689cf0d9a) (w 0x17b44158ace8fbf 0x123623d848c8fe7 0x1fbc2468a110fa9 0x12363b987f30bc6)))) (q (q (q (w 0x62a3f9ca9d0fdd 0x1b8a415c4c3098a 0x112442380df0bc6 0x123454e88468dc7) (w 0x2c3a246c5e30fde 0x123c25a4847822a 0xf3a25ac12b028e 0x10c40443cf836e)) (q (w 0x20040ad487b891a 0x56e43d87e3097e 0x2442e83b90219 0x125c52549339012) (w 0x205c27d80510812 0x20042328b7909fa 0x21ec3f184490f82 0xed4465481781ba))) (q (q (w 0x5e400483b30216 0x37440b84bd0972 0x11243e088011266 0x5e6404887b0fc6) (w 0xd141fc84e314dd 0xa1453d82fb0b72 0x154c19b875714ee 0x55c3d081550e4e)) (q (w 0x2443d87e302f2 0x55c30a800b1012 0x5e643d87e302f2 0x2442e83af1109) (w 0x56c43d87e31012 0x18a20adc179101a 0x6ac4c9417989c6 0x56e371815a868b)))))))) (q (q (q (q (q (q (q (w 0x1164225844d0315 0x15544ea43af88ba 0x22241f88996876b 0x14aa271c37d08ba) (w 0x17943be46e39406 0x235a400c47f153a 0x20ea40bc49b0946 0xa9c4ca817f092a)) (q (w 0x5b415d83050a3e 0x147c0e180070f92 0x37c3be80d30aca 0x144196487b8f26) (w 0x235c0a980750216 0x14344e1840907a2 0xdf42b283ff1446 0x17943e9807580f6))) (q (q (w 0x1df400387cf0f4a 0x1df4530851f153a 0x2c644e14885953a 0xdf422e849502da) (w 0x1df428f80070f92 0x22143c98801153a 0x2004442887a9003 0x21ee25f823e9003)) (q (w 0x150a230c5d908c1 0x3a42ad85a5148a 0x1e341c9834312d2 0x1e3425b891f097e) (w 0x2a9c5754885897e 0x118437f87010d4e 0x12fc25e84b9110a 0xe4c2ad87790f0a)))) (q (q (q (w 0x13d41f4446188a2 0xb419485af125e 0x2b0c1de86890e0a 0x8a411e86cd0d56) (w 0x2cac29e810f0866 0x11ac4a585d9089e 0x1de43c28461101e 0x22e43c583930ab6)) (q (w 0x18e43c4402d88be 0x8a646c88fa821f 0x19fc3be423d8a3e 0xca63c4864b047a) (w 0x2552230c64b0cfd 0xcec28f8779065a 0xcee1ca87790f0a 0x23420d1c58d0345))) (q (q (w 0x68c28f88d90676 0xe3c468433b8bee 0x2364230877d0676 0x1e24087878d0652) (w 0x14ec1fe410f8a3e 0x131c545819b1292 0x1aa42fb87050dce 0x1ddc2048b330d56)) (q (w 0x235440c850d1386 0x1de43c280750012 0x43c276807b0aca 0x285c2ab878280eb) (w 0x1e1408085e30f02 0xc645a0410188be 0x9c613e8270821f 0x9c42e8858b0cd9))))) (q (q (q (q (w 0xb9c0878713088a 0x1d743258731059a 0x17b44a987770202 0x178c3c0410f908a) (w 0x11b43c6810f00ea 0x4043ae88450ade 0x157c3d7820c80eb 0x86c04b410f8f06)) (q (w 0x7440e781930352 0x2b8432d86810cd6 0x1ec3bc80dd01ae 0x434203855f068a) (w 0x145434684951696 0x209403d816112b6 0x25c2b98b64812f 0x11243c1864b02c2))) (q (q (w 0x1ddc0a98263021e 0x4043ae85ed12a6 0x83613e8912812f 0x256c4b88b650d1a) (w 0x1e0210dc1650e62 0x2a3411e85bd0f4e 0x137441284db011a 0x1c4c0b2810f0c96)) (q (w 0x4043ae8783012e 0x16fc4848532847b 0x29e451589c5016e 0x1c3404e8781010e) (w 0x3dc078868d1696 0x86c5b284950756 0x256c11e80f30a2a 0x43c04b871302ca)))) (q (q (q (w 0x1d4080875d0c96 0x404114875c812f 0x25c2ba80750f06 0x25e0b0895880eb) (w 0x1d603a84610ef9 0x1d43bf849f1089 0x2c2c07d8ab0816f 0x161a079c011058a)) (q (w 0x1c344558b6d0842 0x3ce07982c50e8a 0x1d43bf80b70d7d 0x11d2087c4b70203) (w 0x1ddc0ab807b1176 0x3cc3ae85ed12a6 0x3ce03a877f021e 0x7b2087c5e311b1))) (q (q (w 0x1dfc4228165893e 0x43c079877d00ea 0x1e342b7887481e7 0x1dfc422877d08da) (w 0x2e1c386410f80ea 0x6dc348864f04ee 0x15bc39880fb058a 0x29043c3861e83db)) (q (w 0x1ec20183c10866 0x10740f6875d0ea2 0xdf42b7862d0b4a 0x55c3bc87850a3e) (w 0x17dc2f689530eee 0x1d43bf8101108a 0x14240ac87128437 0x187c3c3821105de)))))) (q (q (q (q (q (w 0x1de43c287311482 0x1dfc25b88450bee 0x254c3bb875d00ea 0x27443bf41598bda) (w 0x1ddc0ab815900ea 0x169408085ed12a6 0x1e0403a877f157e 0x15ac20e81ed0436)) (q (w 0x43c3c6821b0f02 0x2a0c452410188da 0x17c42f7894710c6 0xad4554833f144a) (w 0x13ec25b861501f6 0x3cc398849f08fa 0x1ddc03a877f02ae 0x40442285ed12a6))) (q (q (w 0xcb41cb88d081e7 0x12ec1e8807b021a 0x55c40c84fb0982 0x43c162875c821f) (w 0x1e1407980b711b2 0x1d43bf88450ef2 0x1e042f689530eee 0x13fa079c1010f06)) (q (w 0x1434422410f885a 0xe5c196845c82b3 0x7b416288e683db 0x2064087815907a2) (w 0x1de43c280b711b2 0x1ddc03a877f02ae 0x1e0442285ed12a6 0xd6a05bc1010f06)))) (q (q (q (w 0x155c28d88fb14e2 0x43c54b83d10d06 0x155c28d87790f0a 0x1ddc4228157026e) (w 0x1d43bf85ed12a6 0x56625e84fa821f 0x11440f6caa70215 0x5641e886cd0766)) (q (w 0x4dc087837b0702 0x1dfc0ab87790f0a 0x17b44a9877700ea 0x11443348664821f) (w 0x17b44a9877702ae 0x1de43c284a107a2 0x1d43bf810f0932 0x43e2ab8a71108a))) (q (q (w 0xe209bc4bd14b5 0x13ac087403981d2 0x1d43bf87af0072 0x1df201cc1010f06) (w 0x1e3405b803914fe 0xe62f1878101e6 0x1bec1e885910629 0x99c586812e80eb)) (q (w 0x13ec5bc83250932 0x1b2c43d8673102a 0x2de25f85f702ae 0x17dc461832b0c19) (w 0x12fc43d8815093e 0x1e2c3c28779016e 0x10c205bc78d0412 0x22c49540f38ace))))) (q (q (q (q (w 0x1e24021877e8203 0x2de05b8039021f 0x2c820acc5711301 0x193c5c3870d01fa) (w 0x15c40db82c10502 0x1e2442088d48437 0x2b843c342298072 0x174c2ec861f1112)) (q (w 0x1f0c46c835a847b 0x1cc0368655047a 0x3ec3b782110452 0x1cc428f81590b4a) (w 0x6dc0e187790f0a 0x1e2410d87770ae2 0x2ee44c641598072 0x16942f3821b8f16))) (q (q (w 0x6dc0ac87810ada 0x5663c680b70efa 0x289210dc9c10435 0x27043c58a8b096e) (w 0x1df42d2821b0a8e 0x1d210dc78d016e 0x64c3c58683081a 0x84c1bc837f0bce)) (q (w 0x7340e780f3077a 0x152c2a481a7071a 0x86c36e807b0ad2 0x1e343bc87850f02) (w 0xe40ac875d0f12 0x13cc0558436839b 0x144029810b039e 0x1b0c36a819b073a)))) (q (q (q (w 0x1aac36686a30e0a 0x270c28688d10812 0x20642fb837d00f6 0x14d43bc87850ac6) (w 0x220a055c0390f12 0x1b0c2c9839d0a0a 0x26b435586cd0df2 0x2372109ca1f0812)) (q (w 0x86e36f85fd090a 0x86c4468a6d1405 0x1dfc08d87771242 0x23442048a1f0426) (w 0x1e2c46c893900f6 0x73428f85630156 0x1e1405b81590eba 0x1e243c685350ef2))) (q (q (w 0xd40d040ab8072 0x19542ec835a816f 0x566086888900e6 0x220d0c98f0155) (w 0xe43c481cd8ac6 0x84e0d0875d0efa 0x6843c486dd0311 0x68610987810072)) (q (w 0x2ac27489f50155 0x2ae05583430342 0x8820d0c03b045d 0x84e01c87890156) (w 0x15dc29987d103a9 0x146c3aa8a0c83ab 0x1e2405587830ef2 0x64c5a6421b8072))))))) (q (q (q (w 0x754341832d0eba 0xddc10d878100ea 0x112c18a89ad0b16 0x132c06e80d70bf2) (w 0x19bc20589e30e7e 0x29f4052849f1602 0x1de43c2873102ae 0x1e2400480ab0f06)) (q (w 0xd0c50c878b01f6 0x84c0c4878d09d2 0xb5c3bf41d58072 0x7563c6834303aa) (w 0xea210dc3d30a89 0x2ac23c821b164a 0x84c0c484d701f6 0x1f443ae421b8072))) (q (w 0xef4131837711b2 0x8860a9807706ae 0xd6a114c5991131 0x29c446a823d8caa) (w 0x8a43c088d90a36 0xe43c487790386 0x453 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1026920227353051177),(4,8121024599),(5,141295700901952),(6,991299),(7,10773348932546904498180),(10,119860593524869),(11,1035949974515990675),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(17,1153027618821652640),(18,14647012043646870560774),(22,6641372858721709514804),(28,16711581748),(29,1613965),(30,8301732974134400450693),(32,15302434981),(33,15100485719),(37,572025879132741702),(38,9408979019704269529184),(42,77378373754336014845100192),(46,563017030409134125),(50,126457663250599),(51,7305658333200229924999),(56,29139809861637),(58,1010196854899893407954611224620),(60,69826370871355),(66,10939727924),(74,869294245227544724),(75,1153045214162190541),(80,8301967182757513920662),(81,5192853998656006587547736383684758),(82,68725986951233),(84,2988665306904222900233),(85,15503622196),(86,68725651497020),(87,454899300049461268),(88,876630),(91,8707908163810150654085),(97,123157382692885),(98,15101075625),(102,67101913865685122807873676),(103,846764701010518156),(104,1842008535035191302),(121,66525822763049),(127,314474552821518694062750154812),(128,936843840987472014),(130,468418346275315733),(135,1116991670077546548),(139,122060556427411),(140,122060556427451),(141,16980385985),(151,69827377856572),(152,1004423673317326988),(153,1013423728363749521),(154,1121523315170943127),(155,53332153065504),(158,14831886423),(172,257522056057358826755571580948),(173,16912449623),(177,9445872482560236601489),(178,68725987008580),(184,572025878461538351),(185,572025879535558743),(186,69825297129531),(187,68725987008532),(188,140754602909886),(196,1117010367412502580),(197,3911115110478472429574),(198,468429890140667909),(199,10773132750418941878276),(200,10773348923201055662084),(201,10773348927599370608644),(205,13503588686185123004494),(206,1004420928095289396),(207,108308875231240),(208,8707750515283405938852),(209,68727664844877),(210,564557484216872358152156381316),(214,127008962699471),(215,1324114368627269641),(224,1035923583082487942),(226,1013431976714698945),(227,119688268305293361396875330),(230,66527232188457),(233,38387232118904810627211272),(234,98964502749236),(236,454896551270432809),(239,2150190453584401461496005454520324),(241,68726725271643),(242,6778708021),(243,1139530566855147724),(246,1787965338097467410),(249,981897982156013608),(250,59380608049250),(251,136349576364152),(252,2515276312909971341079932716826660),(253,57180980633668),(254,62871005538427247334113413),(255,14429913151),(256,1436706559140151340),(258,68725852823612),(260,2072663),(261,1117016417478754424),(262,113811064619153),(263,102266259734690),(265,12080455732),(266,29140346839060),(269,123707810283572),(272,445710704021673286719282511889),(273,105016045478050),(274,1148517422460141730),(275,779213455983067284),(276,39548752061510420028470998741027438644),(278,1067474069577007252),(285,1013429776953016372),(286,2109620692288901005924648429363204),(287,69827377741871),(288,563000534983155748),(290,7121240438656440869006),(291,68009752131199995640807559),(292,1823994134176776196),(293,53332488495121),(294,1148544363917541526),(295,131404995559591),(296,68010157747887788702957702),(300,127558852354119),(301,123155436830816),(303,5838651412),(304,68723839180817),(311,9445602261634322284704),(312,102266460979345),(316,7600914345112611504272),(323,4563894325),(326,12349440150),(327,123152013983796),(329,5922721126019523290836145675747332),(330,1026944424730042468),(333,37782953708079374922121269),(360,9335065933273747808416),(361,441397847553171506),(362,123708011643042),(364,92368640589844),(366,623988277804270929959900577932),(367,6789217039385266790497),(368,12147933331),(380,2089185),(381,106115557081250),(382,1144039658134102036),(383,103915996954786),(384,139100905914530),(385,9335043388883439091857),(388,118209379639458),(389,1153060607593291949),(394,8389492827),(400,174830805057599),(401,4501460462632102674469),(403,106115422797974),(406,224854557237254),(410,8560329672983143260247),(414,126459139006569),(424,3911115115426409390098),(429,722988418740655753939327975428),(436,80273342496835),(437,139103523487844),(438,1787980734951243780),(439,2109623158496576760461501847879684),(440,4612176961917619044372),(441,887298196832829572),(442,896305396087570564),(452,13691822212),(453,15302434948),(460,105561505751093),(461,56631157776391),(462,12027736550504854511622),(467,117661570228358),(468,126457663250566),(470,1013416031111069748),(471,477432143270805510),(473,1842020080779714564),(474,544994935452770372),(482,544992186538844167),(484,123153356161076),(485,66498041382293656504058001),(486,109407246106646),(487,1044962121707094185),(488,15053020595190753755202),(490,923326993851793540),(491,8191138089631076319382),(492,932334193106534532),(494,68723436593188),(495,986377388634980484),(496,6778486837),(497,119860593524899),(500,38388006936217796809031732),(503,141302344679488),(505,468412297619251205),(506,76775349870719781284741294),(508,1153052362061488304),(511,66525151658025),(512,572024227247915055),(513,562985690569449504),(518,69827377635407),(520,4686022491057880162372),(521,1837528578062385196),(523,1117016417612955768),(524,122060220670106),(526,127558852731015),(527,77379554463060768196919446),(536,57179973926953),(538,68726255263797),(547,8486529217774857560160),(561,95119098388615),(563,127558852305022),(566,17114800359),(568,8707854109071898083461),(569,14905203422929881440260),(579,106115221520534),(580,6376087572),(582,138555177050236),(584,140204712845519),(585,8121000023),(594,2576121063724932449364843384258604),(602,5111721878919974293976277675262092),(612,70126146709422142042578965),(613,311992929939422362203222278210),(620,1153061707440578750),(625,32947139749148716095815684),(626,6510231629),(631,104465752727702),(636,125906967298112),(641,8389353540),(644,999917326320287889),(645,53332622934095),(646,8389435483),(647,9187491979584291397839),(654,292763115857379348),(656,55617265986634759698915396),(658,454917993693224980),(659,864783495552901184),(662,1040424431178752087),(668,17614380552460606341468262458105921544),(671,3557105696),(674,1013422079700615318),(684,3557064723),(702,117661570228375),(705,16711868609),(706,7248601189),(708,990906280989720749),(712,1639370194458083372),(714,38387896246718663949074440),(719,8301823051074750234764),(721,77380550686333686760734924),(725,125356405981205),(726,123709890871443),(730,15571148975),(734,1144045712428351662),(738,126457663250575),(742,563003284097843253),(743,1139516820946174112),(761,140204444467393),(767,69825297096763),(770,563017579627978772),(775,1134999473396588649),(776,2535529008627506978150144409042976),(779,123708011520124),(780,4685972948162437439538),(790,1121527164670107745),(791,5172564151737207253092909745405990),(793,307041169819174327052021547028),(794,614085362469514625425823940728),(796,17114800353),(797,4362256401),(800,69825498677327),(804,3911124117678197342214),(807,118209849376915),(810,161085232005129),(811,3557031944),(812,50581561843732),(813,1787965337157812228),(814,77380587498686663619018805),(815,1751958533056086060),(816,1769972931565568044),(817,3318039),(819,14429962406),(820,5838733319),(824,262470492037476332793191841836),(825,572024229395554336),(826,37480611406061045989883948),(827,139103322169489),(828,15053115172981817532478),(830,3252517),(833,3350821),(834,1116977928732704888),(836,3252519),(837,3285287),(839,3350823),(841,270245117183557637),(842,1783483730447679532),(843,896317491789316228),(844,1819512527466643500),(845,1842030525603495980),(846,32038674262801896899411984),(848,32947139744644019507281964),(849,14352044320389790793794),(850,4021858607171692167176),(851,14499618272979467206722),(852,14794766178158820032578),(854,309517049787010571166598676524),(857,3350845),(859,11745411222),(861,1135033558257049705),(862,828744803332079726),(865,3252551),(866,67405289149334536252956812),(868,139103657705574),(869,572025876515348512),(870,14610298737421724516418),(871,3219821),(872,3318097),(873,3318109),(876,3318111),(877,77380587052828649966706729),(880,68724040671285),(881,20605143555358485742725729717542469676),(884,80273342496875),(885,756685010740740136),(886,1010196854899879905402200621122),(887,1026900988382969956),(888,864771401797632064),(890,1134987379439861884),(894,1143994578694602878),(897,963850593599782998),(899,139103657795686),(900,1035908187637710950),(901,1008886589873487968),(903,140203236565190),(907,1153061707440685272),(912,9372022476214332170414),(913,141304223694912),(917,69827377619015),(919,68725986967572),(921,69826370846779),(923,17114120342),(924,3837377668281373466660),(926,3837377668281373466665),(927,3911124117678197047316),(932,139103656943721),(933,9445746396616225054880),(934,722987208486467894123423760388),(935,2150098844208105591415719610859524),(938,4464575992131244785671),(940,53330676514864),(945,2150098844208105591415721020260358),(951,94569141387414),(957,1117012568181407864),(963,14905541226988472623148),(968,127558852591785),(974,3173137251242355195924),(979,9445804950009323200717),(981,14610384314611744227394),(985,9298194966416557285481),(986,77077507502626044578029774),(987,67102983902946036691419280),(988,139653278580805),(989,9445746397715736666272),(991,1116972980930379896),(995,1135032458745421929),(1007,2150192940648704214791291052507140),(1013,633893310382759229058416877628),(1017,1135032458744864809),(1018,554003234286264358),(1023,468430992672546863),(1024,117654522871849),(1025,13691822217),(1027,55528894308372),(1031,56631157776466),(1032,101167217877125),(1033,846777897163497605),(1034,69827377741886),(1035,309517049897758597850946093072),(1036,8389435469),(1037,139102583586856),(1038,4027015221),(1039,55615273738284145050394711),(1040,37480611406061045989883941),(1041,136904701190294),(1043,6174728212),(1044,846776246486589580),(1045,38387305910397900708528134),(1046,139101106339892),(1047,106115691282594),(1048,495453140528439366),(1049,1116981226327769152),(1050,262472306053458114634320543810),(1051,1139536064882180192),(1052,1567320846489067599),(1053,57181383393316),(1054,17114267798),(1055,136904298913942),(1057,16979878008),(1059,15101313243),(1060,141304223498304),(1061,963875881494577216),(1062,53329065574417),(1063,3557105686),(1064,1153061709319610530),(1065,12349259839),(1066,17114652865),(1067,32989308690452),(1068,140754468577468),(1069,633901771608649527651604340804),(1070,5839028244),(1071,69825498669118),(1072,4563820564),(1073,1144045712428294318),(1074,9445602264933595365536),(1075,9445872504002324045993),(1076,12349366422),(1077,88859885128367218314510359),(1078,69827377725500),(1079,572025878327337013),(1080,4612140932571314167849),(1081,8191322699826899189768),(1083,140204712419449),(1084,274854729019115366590001463342),(1085,572025878663061551),(1086,2150190453584585897409895756611588),(1087,1067421839351357493),(1088,549493036850495509),(1091,16980336855),(1092,6778667028),(1093,77379554359468630516023458),(1094,59380608049244),(1095,3837377660034230853670),(1096,68725651284021),(1097,3837377681476049936437),(1098,140754603065559),(1099,563003283762225172),(1101,125357211033664),(1102,633897541733862414288807780477),(1103,68725987065921),(1104,5192886188119268683924570050511010),(1105,8117414164280642797713),(1106,1153052362061512877),(1107,17181958369),(1108,50581091942420),(1109,118761685827731),(1110,9445854489604888641720),(1111,1035949974583173326),(1112,6778748948),(1113,120411020517526),(1114,9445602261634255175840),(1115,1153027619828400290),(1118,47831507435527),(1119,55528894308390),(1120,3984965149812410785837),(1121,69827377856604),(1122,122106193731489567527477280),(1123,1153060607929049209),(1124,1026926274331279380),(1125,5839044630),(1126,6778667061),(1127,53330676187144),(1128,55530035380265),(1129,8412724196295184293984),(1130,66527232049160),(1131,262472305868950137102397882384),(1132,125356405727284),(1133,139103590645953),(1135,9445872504002122743953),(1136,563017029805252677),(1137,454892702778163205),(1138,57177826205734),(1140,6174572597),(1141,70126147029208501911461908),(1142,1116998823279165560),(1143,4538191810746502094868),(1144,7084360464604760604712),(1145,6778748981),(1146,141303955308668),(1147,68726725246996),(1148,4612172464368527114300),(1149,56630687858729),(1150,74962108724252676436459620),(1151,68725651431484),(1152,68725651308604),(1153,6912983127),(1154,9194176532),(1155,37386952409108),(1157,3557179428),(1158,11275468809),(1159,136901949825174),(1160,56631627259945),(1162,4649056922773817245740),(1163,2150098845719447346883892655210500),(1164,1035933475532513344),(1165,12752191651),(1166,17114833121),(1167,17114710238),(1169,614084758006532751171349807224),(1170,122406174444907307244519430),(1171,7674638263316085088398),(1172,563000534983155732),(1174,1639370194458026028),(1175,2751725588),(1176,110016861721360227189096492),(1178,1040437078246555688),(1179,68727664812092),(1181,140200686035079),(1182,8302025731202809495692),(1183,1153061707440644286),(1184,455613924244684047221216583716),(1185,140754602959038),(1186,1026926273660190740),(1188,314470321470415540720478142508),(1190,1121523315305357496),(1191,2576168108166656024956687278940204),(1192,1013416031178473632),(1195,9445746394417134690464),(1197,140752589643984),(1198,1121523315909525688),(1199,8191129076934129139854),(1200,108305922301972),(1201,12752224443),(1202,140200686059686),(1203,846777897163235461),(1204,56630687973398),(1205,140203236507841),(1206,127005942268039),(1207,138553766936645),(1208,999893686149103761),(1210,1153061707440677057),(1211,53330676359188),(1212,2150158270771006118239079124811820),(1213,8301827554674377588872),(1214,544992186539229222),(1215,1639370194458083389),(1217,64986551998826948334813319),(1218,15503581334),(1219,6912925718),(1220,1139516821281816738),(1221,123153624596532),(1222,69827377872958),(1224,16710983780),(1225,468400752277372935),(1227,3911083585281550499844),(1228,127005741097110),(1229,37387422310420),(1230,16980295843),(1231,752158315597078564),(1232,9334975842585475760268),(1233,14429888659),(1234,3173137230899041058820),(1235,14429987000),(1236,14429986997),(1237,4362240017),(1238,6510305348),(1239,69825498669088),(1240,140754602877118),(1241,16980222145),(1243,59380608065637),(1244,140204712845505),(1245,999919526551486614),(1246,1117015317564457080),(1247,981897982156210240),(1249,6778650665),(1250,8781663611061588770958),(1251,106115355779234),(1252,1148544911525945506),(1253,468430992672219143),(1254,238718270792957957),(1255,468430992672677956),(1256,6510190624),(1257,869298094323663008),(1259,68725986951200),(1262,9298194909241751183401),(1263,57179973910569),(1264,1153061707238965410),(1265,68725651284027),(1266,1117010915222388856),(1267,69827176046639),(1268,1117016417612996728),(1269,8486511172590022500448),(1270,2150170653798176453410861072367660),(1271,77379960255384546129690686),(1272,8301904129064598519968),(1273,69825498636309),(1274,140203236507838),(1275,17181958366),(1276,125355600846953),(1277,2150185501824687082370019671310342),(1278,37782769240639187515318308),(1280,2751725573),(1281,37480722203628425615786028),(1282,571992889958408224),(1283,9371981942711529709673),(1284,104465954029703),(1285,32038895664264827462058000),(1287,69827377356839),(1288,6778707988),(1289,7674638256168252833927),(1290,1026940575633997924),(1291,136904701558953),(1293,999920077381402771),(1294,1013422626436186257),(1295,57181383303245),(1296,17114521793),(1297,68726456885325),(1298,14899929286),(1299,14899937495),(1300,6174179347),(1302,14429986982),(1303,17114530007),(1304,140204377374935),(1305,1144020420103487504),(1306,17114652897),(1307,468430992672809039),(1308,1153039714992767040),(1309,140754602934479),(1310,932341890627543180),(1311,7674566190327542120583),(1312,122408425186410819356295234),(1313,6174449683),(1315,37480722217145821701881900),(1316,454892702644117512),(1318,8389271629),(1319,269902968788186869195566759980),(1320,269902968788186869195566759997),(1321,9445602264933595521193),(1322,9334899274795613192337),(1323,119688342092277903713206338),(1324,136349106503689),(1326,855785091183190103),(1327,130857454854319),(1329,139103322226833),(1330,981902380337037398),(1331,1013431976647590081),(1332,1117015867790123158),(1333,21103644601263457654040081686669410348),(1337,468430992873914404),(1338,563017029805285453),(1339,1153027620231151761),(1340,7674638256168252850309),(1342,68725987065888),(1343,17114521784),(1345,126457864577158),(1346,16979877909),(1347,8191250689517230932103),(1349,69827377872990),(1350,936844940499099788),(1351,981902380201853007),(1352,15089670863666976956420),(1353,17046528094),(1354,14429741119),(1356,563009333223759925),(1357,98531291680774055686422596),(1358,6778429481),(1359,3837386691975785865248),(1360,860256254814593077),(1361,10847153946333620658216),(1362,1026926276277772352),(1363,218257487446025),(1364,12819202210),(1365,6778748933),(1366,563017030878896181),(1367,17114521766),(1368,1035946675980648582),(1369,126455112474729),(1370,92369111253032),(1371,88859885128368867581952006),(1373,1013402285940146216),(1374,1153045214564941969),(1376,37480722203628425615786021),(1378,10810269458237556883522),(1379,14905446628856040955950),(1380,57181383442468),(1381,468430990323638319),(1382,1035925232349929606),(1384,118761685901447),(1385,172884214057994753364200401150315172708396),(1386,563003285842878496),(1387,15503704199),(1388,1581123),(1389,127006345175209),(1390,548917),(1391,544996034964398118),(1392,222655533981702),(1393,8389402691),(1394,1148541614937571473),(1395,125355265302633),(1396,123153825849411),(1398,38388006918186353922916405),(1399,53330676203528),(1400,1135030266232406171),(1401,8120721449),(1402,53330676457513),(1403,140754602811582),(1404,15369265173),(1405,2147647505),(1406,118761685901462),(1407,292768063391268881),(1408,68725986926624),(1411,2617507847),(1412,3173213815732541898756),(1413,127008022921385),(1416,68725986828341),(1417,7674768869354546274440),(1418,923334691372802184),(1419,1062977070777794597),(1421,1148541614803312785),(1422,1044961020786090148),(1423,563017027993190445),(1425,57177826205732),(1427,1842008535840464902),(1428,628945781760990156851004973196),(1430,77378373754329416970027168),(1431,8120885289),(1432,68725986852924),(1434,999903583431557262),(1435,69823398966405338145874054),(1437,563000534513369133),(1438,69825498636310),(1439,4095636594410358423596),(1440,35738288988177),(1443,14429913254),(1449,77380403053828803833544864),(1451,1324083581899038729),(1457,1148541614467629206),(1458,1153045214564819104),(1461,563017029805154349),(1465,544991085618315332),(1471,32038674249289998237229062),(1472,1008926177124515936),(1474,454892702778335252),(1475,8560118009301034123397),(1477,119687567288493311217205314),(1484,91816200634409),(1489,10133872648),(1495,53330676531248),(1496,9187491977934352736390),(1500,14429765695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205c03a89e30d35 0x1e2c4c6840d0b52 0x23541f388d90bce 0x1d7403d843107fe) (w 0x1c4c222827d0452 0x11e41c688630442 0x1e243c187790f0a 0x1dfc30a80390312)) (q (w 0xcfc5548211062e 0x1cc43bf84d70436 0x84c0c480fb0156 0x129210dc1d50072) (w 0x12044e88475096e 0x55c4d784ed0ef2 0xc5c55482110072 0x84c0c480fb0e62))) (q (q (w 0xe405587830436 0x19415c41d583aa 0x3ec055847715fa 0xe410981890902) (w 0x6260ea821b09da 0x1df20eac61109fd 0x29d427b402d805a 0x191c02a42138942)) (q (w 0x2ac016878280ab 0x8864d9878a8437 0x29a2114c19d093e 0x99e07d84ed0072) (w 0x1e343c283e90441 0x99c25b84e9033a 0x1e2410d81890eee 0x8a4133419d8072)))) (q (q (q (w 0x67401681890eee 0x2ac3c180390f12 0x6240628776805b 0x2ac3c1855d0eba) (w 0x43a055c0390f12 0x277a01cc039005a 0x69c193410f86f2 0x67612a89c7039e)) (q (w 0xb8c3f588470475 0x1d7403d819d06c6 0xcbc06284d701f6 0x1e2c05586510e62) (w 0x6243bb877f0236 0x5b401680390efa 0xb43bf81890eee 0x6241d687768073))) (q (q (w 0xb6016877f0072 0x116a01cc5970b95 0x10942e240ab932e 0x626183802c818b) (w 0xbea0cec3ed11c1 0x47c546421b8e82 0x47e04d815d0296 0x88626884db1429)) (q (w 0x8a627384e11429 0x8ee21d82470175 0x16ec12980b30851 0x2540d240b38fe2) (w 0x34c2d582bb060a 0x1cbc3f740958e8e 0x8843ec84490412 0x25404682290f96))))) (q (q (q (q (w 0x1e5a04ac08b010e 0x1fbc25b8095113e 0x1f6411487cb0412 0x258a04ac08d0442) (w 0x83c37781170246 0x27404d8099142a 0x21c046808b0e8e 0x2cf40594117812a)) (q (w 0x1843e5823b0fb2 0x1bbc07c805700c6 0x44410780e9142a 0x52c59a814d022a) (w 0x22c0ae8747022e 0x2aa404a8087011a 0x1e5a030c7470116 0x1f6404acb11065e))) (q (q (w 0xb425585ad0fde 0x2b4c55640b381c6 0x224425187ad0fd2 0x28540598a1a822f) (w 0x1012059c143013a 0xb6c107822b0716 0x48e2d684410256 0x268204ac0950059)) (q (w 0x1f6404a87ef0602 0x1d1c07180b30246 0x274088806102ba 0x2c443ec40b38136) (w 0x1fba0a1c5ad0247 0x16b401687970246 0x49c17f82fb0602 0x27404d80b3024a)))) (q (q (q (w 0x444030815d0e8e 0xfdc20d8a148167 0x49c111848f0172 0x12d2091c747024a) (w 0x184110822906d6 0x1fba0d2c15d028e 0x12bc25987d9012a 0x51c0918121034a)) (q (w 0x88204ac15d00c2 0x1a446787d90882 0x88c3cb80b50172 0x38c04a812b0796) (w 0x2cc0a3812301a6 0x444030815d0e8e 0x2ce21d85ac812b 0x1e5a090c33305f5))) (q (q (w 0x2cc3ec812115de 0x49c05a80b900d2 0x50406580cf019a 0x1d1c04a80e9027e) (w 0x256088806102ba 0xbfc016809d0285 0x51404d83010fde 0x2ce3a3815d0222)) (q (w 0x1124232835108b5 0x135c3e588910936 0x49c0698b110fb2 0xc0401687ef0166) (w 0x51425b809b05fe 0x1d1c3f480f10292 0x44405f806102ba 0xfdc50a40b3812a)))))) (q (q (q (q (q (w 0x32c20d8127091e 0x9b40a581450172 0x2cc3cb82fb0136 0x444030815d0e8e) (w 0x209c3e540b3812a 0x293c20684f6817f 0x1fc422c844b11ee 0x24a417880bf09d2)) (q (w 0xf9425b87ad0fd2 0x12cc3f787d9142a 0x34c04e8a150b5a 0x51424a848f005a) (w 0x4ac41481250292 0x44404a80b3019e 0x116204ac06102ba 0x2ce148849f0b56))) (q (q (w 0x2fe073828505b9 0x12bc05c838b0b12 0x2cc3ec8221088a 0x1bbc04c806102ba) (w 0x2ce3008291012a 0x32e221859b0809 0x8a425980cd8716 0x2cc3f782090f96)) (q (w 0x12cc06540b380c2 0x1f2c114838b00c2 0x2e2065c0b30892 0x1842218589017e) (w 0x8a41c582910132 0x57405984490f96 0x2fe06580950dde 0x2e41228b110f2d)))) (q (q (q (w 0x32c3f780bf07ee 0x8a407c84d70fb2 0x1d1c05984490f96 0x1bbc04c806102ba) (w 0x343de4095812a 0x2ce0ad87d4801b 0x225a05fc64d1169 0x9bc05f40cb81be)) (q (w 0x5dc0ad40bf8c9a 0x1172067c0df0412 0x13a42f94121925a 0x4fe39085c88247) (w 0x5120a0c4d1108d 0xb20a1c149084e 0x37c45441a58576 0x8a602187d68447))) (q (q (w 0x8ee2c58377162d 0xac2122c04314c9 0x293a02bc05900ae 0x116422e819d0896) (w 0x1834454821f030e 0xb2123c5f711ee 0xc3453b42539352 0x9b635a831c84cf)) (q (w 0xbc4097821d0541 0xaee4f9817684df 0xd7c52989c91599 0xb5e0c38222859b) (w 0x15216dc2090f91 0xc34197815f12c6 0x824333874080ab 0x156197805502fa))))) (q (q (q (q (w 0x2054136c66104d9 0x281456388c48603 0x36c06a8249060f 0xc962eb8aac863b) (w 0x2ec2193c48d0fc5 0xbbc34d43298846 0xc96192829c8657 0x206c199ca9d0f95)) (q (w 0xd1654e87968677 0x1f621a8c0070059 0xe062f1837b953a 0x1f642f08435064d) (w 0xf3c4a6438f8bc6 0x1d9c162838f0f2a 0xb21c7c56f0702 0xe3e1c783958bca))) (q (q (w 0x2ec41e984390b45 0x15bc2f185490757 0x4c21d6c95d0c96 0x545b284af0122) (w 0x1012098c14102c2 0x10fc25783cb90fe 0xd1400a8037007e 0x16cc16a81410262)) (q (w 0x4400985e3075a 0x179401685f70c02 0xca41d540378c96 0xf342a641318c96) (w 0xab407483330892 0x15bc2f2802d006e 0x5201bc0fb0bc6 0x1232194c4af0952)))) (q (q (q (w 0xe9a01bc0370bc2 0x15342d980fb0022 0xcce2b782ad0a96 0x7963b481e50ec9) (w 0xccc4ae847b142e 0xcce2f185e5005a 0x2a743f84037806e 0xb4199846d0757)) (q (w 0xde2f180370bca 0x4c2199c3ab0ee9 0x2a74375413180c6 0x16cc2be80f50dde) (w 0x178c2a6854b00c6 0x15bc2f2802d006e 0xcea07ac2ad058a 0x1d7a19dc02d0412))) (q (q (w 0x22fc37743cd868a 0x69c0df80f1156a 0x4c423d81350a9a 0xb407a85e112ba) (w 0x15bc2f180370bca 0x17dc35e4037871e 0x25b41d685a5091a 0x11b441183330bc2)) (q (w 0xe3c2f2802d006e 0x11b419940f58bc6 0x4c62f2802d0bc6 0xc5c5548211022d) (w 0x45e448849b0bee 0x4d60b0889d1149 0x10fc14a82211375 0xfc1e5429582c2))))))) (q (q (q (q (q (q (w 0x9e40308095143a 0x1dbc0de820f0226 0x145409a84db0442 0x17dc0b08117052a) (w 0xf340988891092a 0xcec246802d0586 0x179401b80f5058a 0xe3c2f1856f0c96)) (q (w 0xb42f181e5153a 0x20fc07a82c50bca 0x1d1a01bc38f006e 0xb1401b872d153a) (w 0x178c2f2802d01ea 0xd5418d89fa806f 0x1e1c2e6403f85da 0xfc06d80d50492))) (q (q (w 0xfe02e81570cd2 0x15bc16283cf0be9 0x37c0bb879280c3 0x13b445640959622) (w 0x245a07ac56f006e 0xb0c04a411787ba 0x179401680b301ea 0xf3204ac0370bc2)) (q (w 0x127c199858310de 0x179401680370bc6 0x25604a846d00c2 0x3d607d8aa10571) (w 0x2543f78a9d0ee5 0x179401685e30bc2 0x2c1c1b7406180c2 0xf743398b3e812b)))) (q (q (q (w 0x28140c3817300ba 0x4c601685f702ae 0x25dc0608925060d 0x19a43d687e90216) (w 0x1ec01681570262 0x16cc1cf854e8183 0x178c1e683948263 0x4d60e180610c9a)) (q (w 0x10742e08b8706e9 0xdc2b7862d0f22 0x285c162864f00c2 0x1cd409a875f126a) (w 0xd4209ac0610c9a 0x179447841779622 0x1794588802c83cb 0xa5609a8221806e))) (q (q (w 0x1fbc0038a9d0059 0xdc03086430bc6 0x1dcc1628b0a800f 0x190c14a87d5000e) (w 0xdc296800780c2 0x190c0ad8006852b 0xfc3b4430780c2 0xa543b085f70eda)) (q (w 0x4d42f185350182 0xdc0038291060e 0x88447a4007872a 0x193431b80070f46) (w 0x2bc4092400780c2 0xfe47987f0806f 0x1f2a030c1871075 0x105441a40c19002))))) (q (q (q (q (w 0x8861048792826b 0xb214ac1151701 0x13845c042ff85fe 0x2fe0af80be860f) (w 0x23aa199c4d70f95 0x3a4126433b86ee 0xe4c2248469000e 0xb21c7c0070ed6)) (q (w 0x111438843ad8bd2 0xc16182802c8797 0x1cb41e6c2c3017d 0xf4e4ab81f2879f) (w 0x2c4a1eec90d0781 0x2aca0b4c169050a 0x1dc43b2800910aa 0xfa63ba8a21079e))) (q (q (w 0xbca1f6c88703e5 0x1aa429486b10446 0x23a410f819d149e 0x1764292890a85e7) (w 0x20a1fbc0df0bb6 0x2a0a1fec0bb14f2 0x22c49380b500b6 0x243b240b5818a)) (q (w 0x24dc52888c28837 0x12ec2fb849f0096 0x179c3b944218982 0x1dac0038770884b) (w 0x2aac562835a884f 0x13a44f044298a1a 0x127c1e781e4886b 0xbb449441e58ee6)))) (q (q (q (w 0x1106487802c8877 0x11461ed84df0f69 0x8d428e89790539 0x13ea230c35506b2) (w 0xd0c0bc44698932 0xc2e323830a82f3 0xb2187c30f0059 0x20440164195832a)) (q (w 0xafe15f802c88d7 0xb2153c2a70059 0xa44073446d9026 0x396072802c81cf) (w 0xb2071c0e30059 0x17ac01642a5854a 0xa8e151802c891b 0xb2163c2c70059))) (q (q (w 0xaf401641998332 0xb2e14882ca857b 0x23c2188c3110059 0x259c016448f8522) (w 0x12ae4d1802c894b 0xb225ac9d30059 0x13bc01642df85be 0x30e14880c28973)) (q (w 0xb225ec9990059 0xb840164225844a 0x13ae4a8802c85c3 0xb2277cadb0059) (w 0xa4416e450593e2 0xb7649d802c8523 0xb2166c2cd0059 0x2184471402d8a42)))))) (q (q (q (q (q (w 0x9c4834385870a 0x4d440a40298052 0xefa09ac5f70c3e 0xa82290c40d0e56) (w 0x2992292c0e10d26 0x14643a5843f09a2 0x91a296c65116a6 0x125425784a9151e)) (q (w 0x8c23f87650a5a 0x1d043e785ed0ca2 0x46c05981670f4a 0x122441a402381be) (w 0x14f60c082a0848f 0x151e07b80f10e05 0x25d426c84af14c9 0x8c114852d0662))) (q (q (w 0x59c32884eb08fe 0x2732011c7410bda 0x228c11244d981b6 0xb9c195422585fe) (w 0x133c2548ae48657 0x13ae0b08b64899f 0x183a296c4df0c49 0x8240ad454f8c2e)) (q (w 0x157e16089a682b7 0x153c2af88e50ee5 0x153e05987e30f42 0x3ec1eb455f80aa) (w 0x15ae39a822109ae 0x24d40ee813f10cd 0x16740e182b9056a 0x1cd430a83090ad6)))) (q (q (q (w 0x1e541f7822101f6 0x4fe3ca81610a9e 0x4fc3af852711c9 0xc6c11a82390abe) (w 0xd4209fc3170462 0x140423c4221891a 0x11141fe423588ee 0xff60c086a48613)) (q (w 0x14061be89fd1075 0x183455683f10b21 0x19cc338452785da 0xbb42648b308a9f) (w 0x1f2a2afc49f0876 0x265c466456b8bce 0x57c10d83628adb 0x258a19bc63f066e))) (q (q (w 0x1d0419b89c70436 0x16e4313421b8662 0x1e4c198863f0436 0x59e0b385048437) (w 0x1c42192c2ed0649 0x1cb4108826112e2 0x14160218766866f 0x1d844a782170eb2)) (q (w 0x17dc306812f07e2 0x56c0b985048adf 0x2dfc55985408ae7 0x1764227856f05de) (w 0x186c1c9839b08ca 0x1db418d83190ae6 0x14121cdc15b0a6a 0x56c1cd8815097e))))) (q (q (q (q (w 0x113e26688ae8737 0x126410b86cb0a9d 0x55c20083590942 0x17dc176886d155a) (w 0xd6625d8468842f 0x197c520817110bd 0x190437986f9149e 0x10620b8c6070b22)) (q (w 0xb9442b4401822a 0x9841e585c68833 0x123c55686ad0b16 0x169c3b3864b072a) (w 0xc642ba81e50b4a 0x20543b885f71516 0x206c1cd815b047e 0xd1c3b0876d0eca))) (q (q (w 0x1d4028804a847f 0x26ac3c3869b15c2 0x2af438882610c76 0xc6c3b0876d1566) (w 0x8d21cdc4d70632 0x1a6c03a83e50a8a 0xcdc3b987610eda 0xc5c3b984d70736)) (q (w 0x8d607d83190636 0x169c11a889f0ecd 0x178c40a8a8b0ee2 0x8fc29a851f0ee6) (w 0x10e40e242358bce 0xf3c3b8841b09a6 0xcb406382d8847f 0x265c1e8818b0bbe)))) (q (q (q (w 0xdfc1bc83970a6e 0x243424183c1077e 0x10ac21f844503e6 0x7120c5c7610eda) (w 0x169c11f818b09ae 0x179c3b985f71516 0x1dc429a8ab30836 0x62e11a875f079e)) (q (w 0x84c167821f02e1 0x205449b849f1186 0x236c3b941718bee 0x1d7c0c5876702e2) (w 0x147c3b0876d046a 0x179c44f87728317 0x8d60c583e90ebe 0x14540a9842b10e5))) (q (q (w 0x2b940b08711121a 0x13543af85351566 0x2b216cc5e30ee2 0xb62056c6710d5a) (w 0x1dd416cc3e90c7a 0x62e11a87670316 0xa1a11ac0df1355 0xcb617680df0676)) (q (w 0x62e0c589030ec9 0xcde04380e50259 0x227c3af817107d1 0xe6e28f87610eda) (w 0xf2e02184d70ec9 0x15242a5846f0f6d 0x205454583170b4a 0x19442898515088a)))))))) (q (q (q (q (q (q (q (w 0x1d940d683cb07d2 0x1dcc1cd87670086 0x1c3b885690bce 0x12321e5c18b0ed6) (w 0x5b41e54469865a 0xe6c3b384690ebe 0x1dac2b485e70ee6 0x157c246418b8316)) (q (w 0xf2e20580748737 0x1dca234c5b10ee9 0xbca237c75f0736 0x1d843b6848d05d2) (w 0x24dc24f88c3068e 0x12ec26083e90bee 0x62c3b9846f07d2 0xdc411142f38bce))) (q (q (w 0x4644e3437181be 0x1e9c15481f306c6 0x19440b682fb05aa 0x1cb452f832d0ebe) (w 0xbcc3b3818b096e 0x1dcc2a4839f0a96 0x199a08cc48d0bce 0x263418b8a25049e)) (q (w 0x4642d2818b096e 0x46423485e70ee6 0x11ec22741198ad2 0xaa62408a26849f) (w 0x28a179c98d0849 0x2aec32880fb1376 0xbcc18b831b0ebe 0x16a4118818b096e)))) (q (q (q (w 0xaa2051c1190ed6 0x178c051818b096e 0xaa611a87108147 0xe5c1df804b0795) (w 0x1b2c34a869b0cb6 0x54c13080d701ba 0x2af4388890d1356 0x12dc3b0876d0ebe)) (q (w 0x20d2130c7730ab6 0xefc1e0840f06f2 0x11140f9890d0906 0x8fc0e2842b087e) (w 0x147c3b0876d04c2 0x28c22f818b096e 0x1dac2f187710ab6 0x98627685e70232))) (q (q (w 0xde4219810513a1 0xe5c10f83af149e 0x127c49b84211186 0x17dc2ad84bb0982) (w 0xf041cb8024820b 0x115c526804b089a 0x230c496859108ba 0x2d5c1df40258ab6)) (q (w 0x2524207840b0a86 0x9425184850d5a 0x198434a86fb0d0e 0x156c17382ef0656) (w 0x150c0d38666804b 0x17dc58f83170c36 0x1a8420a80788097 0x103c0254079949e))))) (q (q (q (q (w 0x21b42518079106a 0x1d7c012812f040a 0x4143b382610ca2 0x156c05185e70ee6) (w 0x1d843b685e30ee2 0x1dac22f818b0a3e 0x8cc3fa40258232 0x1394527404b93ce)) (q (w 0x23fc1208205043a 0x1d843b682ed1532 0x1e63b9849f0a3e 0x57435082310449) (w 0x122418a8b6b01a6 0x1cb43b684cb0916 0x127c4f187750ec2 0x28e3b983e90ebe))) (q (q (w 0x1e405184330149 0x1dcc24f824b0e22 0x1d7c22f818b0a3e 0x1e62f3802507d2) (w 0x10b42f380a50ee5 0x941f4875f00f2 0x1e416c876680f3 0x4643b580250eea)) (q (w 0xfa41cd875e804b 0x10c2a98767097e 0x1d940ad818b0836 0xaa41ca4079804a) (w 0x1d7c25b864b157a 0x1dc40f28767079e 0x62c012881b00f2 0x1c1ed824e804b)))) (q (q (q (w 0x28e2d4898c80f3 0xd1c082c48f0919 0x9424a84b10ee6 0x112c1bc8ac48233) (w 0x116422e802f0322 0x1234017c0df0446 0x147c3b0876d0317 0x230c2fb860d043e)) (q (w 0x1d7c1f48025092a 0x1dcc0f984070232 0x9425884af0952 0x64434184128233) (w 0x175412084e51532 0x384176851f126e 0x175c59d42258876 0x8961768937044a))) (q (q (w 0xde01d83fb006d 0x230c10f86410315 0x147c3b0876d10da 0x4643b38025092a) (w 0x4641f481048233 0x962128025092a 0xbb454c829b1661 0x37c1d64105893e)) (q (w 0x62e07083848233 0x10d2119c5e103c9 0x92e318872d0626 0x1244125885907d9) (w 0x7ec285424b8c62 0xac0c7867b0d46 0x206422e883b05de 0x1dcc24f81051662)))))) (q (q (q (q (q (w 0x1dc44fc89ad0496 0x18541f4875f0466 0x1da41be87610eda 0xa645484233804a) (w 0x26b422e83d10056 0x27e42c6858f1076 0x1dc4461886d0c82 0x1db43b981e5093e)) (q (w 0x943b4837d0ec2 0x93e10f88c08497 0x14bc50185d30821 0x104437142618a62) (w 0xa6422d85d50bb2 0xeb4449849d04c2 0x9864d68601049e 0x27e413082870759))) (q (q (w 0x943b4837d0ec2 0x98611987750496 0x9843b885e10495 0xa1a119c2330eea) (w 0x1da41be83f11126 0x344444424b804a 0x12454d85d90d8e 0xeec1e089b70a56)) (q (w 0x117c3b0824b143e 0xf0c012876906fa 0x20641d6877281a3 0x34606880250ed2) (w 0x1da44fc8557084d 0x346068824b804a 0x135c0b084eb07a5 0x1d9c23d80790c96)))) (q (q (q (w 0x2b8423942618466 0x26ac1e2829b81ba 0x112c29c42a98c76 0xa6c0ac845b0206) (w 0x146c4e78a73078a 0x42401387de8207 0x19f40e3415988b6 0x4640c787df0ee6)) (q (w 0xaa4081815901ba 0x34411987610eda 0x29cc10e851b139e 0x1dc41be83b50496) (w 0x40e012876904c2 0x37c0c587df08b5 0xdf43b0876d0206 0x943b4851b01a2))) (q (q (w 0xe7446a41038496 0x1b041ad8001004e 0x112c1e886a70d06 0x235208cc5d91592) (w 0x63a0acc3c10812 0x564013818b8caa 0x2b24295821d0232 0x117c3b0876d0bb2)) (q (w 0x344012876906fa 0x40c3b580070ee2 0x1d8411e40278496 0x1da4444802b06fa) (w 0x62a08cc24b004a 0x1d8408c85d300ba 0x22241d687730056 0x4660128769004e))))) (q (q (q (q (w 0xd6c0c785d300b9 0x4640ac83d10d06 0xac1d687730a06 0x3441be87610eda) (w 0x943b480271112 0x40c3b580070ee2 0x14431d402b8496 0x1eac40b86c3073a)) (q (w 0x191418886128233 0x29e05380a88317 0x10dc053811911a9 0x1a9c36186d71536) (w 0x2d8a053c5030f56 0x16c43158551055e 0x1cac3ba84d50c7a 0x2c6c3ba40a9871a))) (q (q (w 0x2dcc217840d0e22 0x1dcc28080a70152 0xac298858b0316 0x1db40138457092a) (w 0x1da41be845f0ec2 0x3441198767004a 0x40c3b580070ee2 0xa5c44040278496)) (q (w 0x266c48085230c06 0xdf417688f90e72 0x9c12580250ed2 0x1914258865c8057) (w 0xdf4013802b0ee6 0x8cc3b380250ed2 0x181c22e40278496 0x194426b8b648057)))) (q (q (q (w 0x1d9c013875f02da 0x10ac1ee40a78466 0x7cc2668a67157a 0x943b4837d047e) (w 0x9c3af824b0ca2 0x9e05382330ece 0x148c06f84070851 0x11743b981f30b1a)) (q (w 0x12c4254888d1076 0x1db40538027092a 0x943b4837d0ec2 0x9e12582330ece) (w 0x68c1e8868f10d5 0x1dd42fb84c3098a 0xe4c2328969071e 0x56c3b0876d0496))) (q (q (w 0x1c3b5851b0892 0x9c3b280430ee2 0x106a053c0250ed2 0x1d9c0f2877113f2) (w 0x94013881b014e 0x9e2b38992804b 0x2352053c37d0cb9 0x1efa023c04700a6)) (q (w 0x14e012807f00fa 0x2a607e81bb0d6d 0x4b2068c49f11ed 0x1444d24037806e) (w 0x46610d87d68207 0x920c5c1f10049 0x132c27d418f8502 0x5940ad41a393a2))))))) (q (q (q (q (q (q (w 0x6ee0e686ee82cb 0x25aa0e3c5790049 0xb3c39941cd89d2 0x114c449873c83cb) (w 0x7c636d837d100e 0x1a120f9c4e7060d 0x5260a681490132 0x2cfa119c27b045d)) (q (w 0x15842b5423d882a 0x55c45387c8847f 0xacc0d882fe8497 0x4d2130c2bd1236) (w 0x2640e0427b8946 0x13a4284814d0406 0xaf441e41c18686 0x27ac004424d849a))) (q (q (w 0x7043f087c90503 0xd0c39b84410972 0x54412687430e36 0x1f620e0c15702a6) (w 0x1f6c156848d14ba 0x93607d87c90686 0xacc15f82810fc1 0x3ec3e48343049a)) (q (w 0xaf4130846c849b 0xbe412d8343049a 0x28d40e0c1570382 0x1f244698008849b) (w 0x123400381570fc2 0x9341a184ef01f6 0x13a4400425b8382 0x1f64469800913ea)))) (q (q (q (w 0x9341a181570fc2 0x12f4012848d000e 0x1c920e0c1c104b6 0x151a126c7190086) (w 0x10c381425b8086 0x129401e812484c3 0x2a3417f403d810e 0x21c55482b5007a)) (q (w 0xa063a080e508d6 0x1c0c14bc059147d 0xadc554808b05c2 0x1d041408547056a) (w 0x54412684450086 0x2892140c1530bda 0xad4554846b0d2e 0x3ec26b84ab10d2))) (q (q (w 0x55c38d42818502 0x1c2c13e89828537 0x2aa4235808b02ae 0x3ec2558869056a) (w 0xa040a9829b02a2 0x118c4b689ea8553 0x11ac170870b0012 0xab63a182b51552)) (q (w 0x154c223825911a5 0x3a424680091196 0xaa40ab87c9055a 0x96614081530536) (w 0xa0612c81570791 0x3dc0d882430611 0x90e19f82b30136 0x7da01ec0e50079))))) (q (q (q (q (w 0x21417f803d072a 0x54412c82810486 0x1c644c3871e807b 0x54c39280fb000e) (w 0xf612c80e9007a 0x9640a983950e49 0x105c0468a3e810b 0x404554897100ae)) (q (w 0x15e22287530132 0x2aa423582e10f7d 0xe543a98057056a 0x964140803d010a) (w 0x6741da403d82a2 0xc5413d40858b1a 0xfac08742439186 0x143457c8746821f))) (q (q (w 0x159c08781350912 0x17dc310873b0486 0x1d6c3a98757152a 0xdd4512410f88be) (w 0xb8c1024243802a 0x244006812d026a 0xf9425783d501ca 0x22c0934091902a)) (q (w 0xf7c12880e50a12 0x12ac07d84a9022a 0x2aa4050420589ae 0xf5a128c30f05fe) (w 0x171a050caa90142 0xe7c283858b0af6 0x125451284751186 0x284047812d091a)))) (q (q (q (w 0xf6421c80e504a2 0x135c04882050486 0x3ec255845f0162 0x2712048c98d0b4a) (w 0x28626b809f0742 0x4d2102c4d71449 0x162400683770a06 0x6c1f284af087e)) (q (w 0x81402f8147022a 0x24405483d70142 0x135c07d898d0b4a 0xcda02fc45f0162) (w 0x28f404c80830652 0x9f41878101017a 0x135c284808b088a 0x2865cc86668123))) (q (q (w 0x1c9c02f8317069a 0x2c408780910ace 0xafc0ab83ad08be 0x940a881530382) (w 0x1ca4392803d057a 0x117c058810f0122 0x9415f81c102a2 0x55c0a9803d057a)) (q (w 0xc3c19b405f875a 0x1efa048c14912e2 0x2a3417f8337052e 0x82c0488417011a) (w 0x24622282b90266 0x28f409c820b0255 0xbfc045827d0202 0x2a6222833f1552)))))) (q (q (q (q (q (w 0x2a419b81f70121 0x167c04684168123 0x111417f811f0136 0x7dc59a81fc8137) (w 0x82c20b8133013a 0x4a2087c445095e 0x24408fc11101c6 0x1c94054809b021e)) (q (w 0x96c04c81448123 0x26e08f833704c2 0x2a6130811d1425 0x43e07b81330035) (w 0x2a4096808d04c2 0x26c08a811304e2 0x26e08f8337088a 0x9f409680a90255))) (q (q (w 0x47c04d8aa90116 0x51a04dc445066e 0xdd2054c14b0556 0x444089810f03fa) (w 0x271408080a91552 0x169425b8245013a 0x18341a5898d102a 0x12bc05982290bee)) (q (w 0xa8c04d84950952 0x54c04883ad088a 0x17c0a8803d057e 0xf415f824d0382) (w 0x1d02048c05f02a6 0x17c04887530086 0x33202fc03d057e 0xc44259808d066e)))) (q (q (q (w 0x2e0410685088123 0x1d0c443809103e6 0x205418b80a08123 0x243e480910fc6) (w 0xa6c15e802502a2 0x7043f2851f02a6 0xf415f805f0fc2 0x55c02f828f02ae)) (q (w 0xd3440a898a8123 0x17c0e087e50122 0x12cc181409182ae 0x8bc51e82a51702) (w 0x80c2ce808b04fa 0xc4416d88870a12 0x110c14a409b8e86 0x8bc4f782a5044e))) (q (q (w 0x21b4461834b0b16 0x22c51e830f0bee 0x402050c15104fa 0x45404c801b0886) (w 0x125419b812b0e16 0x22c13e8a3d0142 0x1d0c2558509061e 0x26c3f183470ca6)) (q (w 0x54c14d8091096e 0x17c0e087e502a2 0x2460ab803d057e 0x1f8404880090f91) (w 0x55c01e82bf00be 0x24424688d28123 0xaf40ab805f0fc2 0x131a01ec03d057e))))) (q (q (q (q (w 0x134c1f1405f8912 0x24f43784091899a 0x266c19683fb05c6 0xec1c480df01ce) (w 0x179c37a8377091a 0x205c59383d08137 0x235a050c6490a06 0x2a144d5845b0896)) (q (w 0x1bc2054c0a10eae 0x10241cb80a9145a 0xe241f289df077a 0x15a4012870900f6) (w 0x1ba404d85530aee 0xdcc0be837706d2 0x1d4a04dc38b09da 0x26c38180430bc6))) (q (q (w 0x29aa04dc38b06e6 0x1232054c67306b2 0xddc24f845d01be 0x179c37a809b0e16) (w 0x19dc010409b8716 0x1c2c39a8a951682 0x179c3778a9d06a2 0x1bd4012815b0e06)) (q (w 0xa0c2c589ee819b 0x1764010852b088a 0xdf444489ab0baa 0x2b9c3228a95150a) (w 0x179c37788770dfa 0x4762718584821f 0x15c4384851b153e 0x1a4039828303d6)))) (q (q (q (w 0x41c0868021008a 0x2b9c0be817b1356 0x1ba4087870b02ae 0x179c3778735019a) (w 0x210c37a8a850dea 0x15437a899d0dea 0xedc27e40558dea 0xf7c07d81e6819b)) (q (w 0x1541ec83d50dea 0xf7c0f3837508ee 0x1541ec83d50dea 0x43e2f684ed0902) (w 0x47e2b085e70ddd 0x12c42f380a70ddd 0x47c087870b0c8a 0x17843bd410f8dea))) (q (q (w 0xf5437a83df021e 0x152087c05507b2 0x135c0f94055803a 0x4a62218168823f) (w 0x1a820a2c31314a9 0x160443c41478afe 0x52e2bf8a4e8293 0x9e2025c2370095)) (q (w 0x57c43241698672 0x5662b081588383 0xb320f3c2bb02b5 0x37401441f382fa) (w 0x37628d87548053 0x920fec2730049 0x9dc012420584ea 0x6560ca8024841b))))))))) (q (q (q (q (q (q (q (q (w 0x92113c2690049 0x15dc012422984fe 0x90e2b88024846f 0x92128c2c50049) (w 0xb0401242598592 0x986163802484b7 0x92134c2830049 0x75c012426b84d6)) (q (w 0x1fe03f802483af 0x9203ec07d0049 0xaf401241998332 0x7760ee802484e3) (w 0x920d8c1b10049 0x6e401241b38366 0x6de0db80248373 0x920cbc1970049))) (q (q (w 0x78401241db83b6 0x6d60da802483c3 0x920f4c1e90049 0x7ac01241ef83de) (w 0x20e0e18082804b 0xeb20e1c1c30595 0x47a087c6f5021e 0x13a437e84b702e2)) (q (w 0xdd41b486e9144a 0x47e087851f07aa 0x4be17883fd025d 0x22c20e0c82f0381) (w 0x127c41d8b310532 0x1bbc2b081eb86fa 0x28b2139c10f023e 0x21a213ac6f102fa)))) (q (q (q (w 0x9d41a381c301f6 0x2a74377811f0bc6 0x24455e808084eb 0x63c38580250ca2) (w 0x23dc3788495093e 0x165c0be80df11d6 0x47c0bd85330b16 0x43c13a82370136)) (q (w 0x2462b086ee8103 0x16c423383750a91 0xac1f0409b8dfa 0x47e06f837d0b0a) (w 0xdc4294802b050d 0xfdc0fa802b81be 0x204377810f0122 0x1c2408f810e82f7))) (q (q (w 0x1efc04086ef000e 0x90c04d408182f6 0xd740d882fa8137 0x3ec19788690562) (w 0x246c05f417b84b6 0x1bba0bec32f0586 0x1c0c06f85e31422 0x33c38541f58102)) (q (w 0x20604087030086 0x20604081f50f7d 0x7d604083950f7d 0x1bba13ac4d708f1) (w 0xe341ba88d515f2 0x43408580e904ea 0x279c34e427583ea 0x9dc0ff835684ef))))) (q (q (q (q (w 0x1ba42fb86cb00ba 0x9c424686ef021e 0x29fc37e41ff8102 0x20403b827103fe) (w 0x7fe378827500f6 0x9840b7830506cd 0x9a404081ff0ca2 0x9d403d80770042)) (q (w 0x5be04082528043 0x2040b7803d0de1 0xdf401640218042 0x20424686ef0122) (w 0x7d4010870b021e 0xb41108270805b 0x84385845f0102 0x246040848c805b))) (q (q (w 0x155438481e70135 0x1c2c04886ef0376 0x1c0c0fa80090086 0x5ac4bd4091805a) (w 0x21e04382690137 0x43e0db82430049 0x27720b7c54d0d75 0x920ddc1b5037e)) (q (w 0x1dbc012c20d032e 0x159c031805b037f 0x1d5c0dd87c702de 0x3ec3ab81be80b7) (w 0x784327802c80c7 0xb8c117402d8066 0x14cc1bb803b050e 0xb43b7820d0b32)))) (q (q (q (w 0x108c1d3806301f6 0x5bc2b3848d0a96 0x18e3ab87c70d76 0x5ea08ec3910239) (w 0x1fc05e416f8452 0x18a044c089040a 0x18e0db805b80b6 0x6ee5708a290491)) (q (w 0x786106826b041d 0x7d20f3c63110a1 0x1e400f801b002a 0x192c2f687bb12ae) (w 0x11ec28741f588f6 0xc6018808283ff 0xa2c0ef804f06dd 0x61c5c2818d0212))) (q (q (w 0x4220c6c8bf00f6 0x2502024c04900a2 0x77e108818104ba 0x7be0db824303dd) (w 0x28a114c2e910ad 0x1ffc4f640a38636 0x252430f88311516 0x1f6a130c5f70a36)) (q (w 0x7363f28795039a 0x137c296804d0c51 0x79c5c0404d85b6 0xb6c2488743009a) (w 0x6402a404d8fc6 0x273c56040558026 0x9ae28d858514e6 0x16410781950315)))))) (q (q (q (q (q (w 0x288405940598366 0x6c00f80208367 0x8625684a7002a 0x112c4e7824f148d) (w 0x146c1f0858508ba 0x179c3cb889b128a 0x156c3c7860101be 0x11c1cb897c849f)) (q (w 0x146c51189cf0c92 0x156c3cd889b0f2e 0x9d60b68b64808f 0x7a213bc16d1659) (w 0x54048405980b2 0x20200ac01f0036 0x6e00e80130032 0x8ba00fc25b05a9))) (q (q (w 0x2060cb808b040a 0x9c40da80fd056d 0x7a62ed874c81fb 0x127c08282250f95) (w 0x19f437b41058012 0x2bdc00a41918322 0x18c40f3834302f2 0x2ca02ac60100aa)) (q (w 0x17b42408a2f020a 0x9c453f410580aa 0xb8c069803682f3 0xddc01d8b3108ba) (w 0x14343e54037893e 0x127c20581a3091a 0x1e940ab8a7d014a 0x4140bc80b30f9e)))) (q (q (q (w 0x15630a800900aa 0x154c2af87490d75 0x123419e40a5867a 0x15602a80a5020b) (w 0xf944df848108a1 0x226c3cb89ad04d6 0x17b430084910bce 0x1e642ad884b0f1e)) (q (w 0x8ec22e40a580aa 0x127c06f822301a2 0x11c11b848d0347 0x1e6405287a1093e) (w 0x18c4026404780aa 0x8dc196404d8fc6 0x1e54026811f0fb2 0x240bc87c880ab))) (q (q (w 0x11c3ed80550ab6 0x15638387f8808f 0x149a052c201063d 0x27400a41798322) (w 0x79e51d80148323 0x135431e84eb0282 0x12a421c82448283 0x58427587170a2e)) (q (w 0x80623f84dd0c7a 0x17b41008141008d 0x8065108047808e 0x63c31f825b116d) (w 0x2200dc01b008e 0x8041a3821b020a 0x28e200dc0470036 0xc92023c6150016))))) (q (q (q (q (w 0x202082c229028e 0x2b2c48a40818b42 0x242100c229053a 0x4e00e80130032) (w 0x5b41b282271115 0x1e5c0f587a08033 0x7ae0db8aae803b 0x8962d881b70a95)) (q (w 0x6e00d822f8486 0x2f2068c0df01a1 0x2f60ae808b040a 0x19a102c3ad0165) (w 0xe940dc807d01f2 0x9e0d5802680cf 0x3e617485fb126d 0x23540ac80510141))) (q (q (w 0x1ec1be89c30216 0x3841f9890680a3 0x159c00d40a1830a 0x6c57a804c81c3) (w 0x19f435782f682b3 0x69c0e582190326 0xb3c2f380b3155e 0x55c3ac851f1402)) (q (w 0x38400d815b06a2 0x86a0acc1591316 0x6ca023c15b008e 0x86c0058a391372) (w 0x56630a815b02b2 0x77c10041ab9622 0x27d43ed81c30186 0xc5c00986150bda)))) (q (q (q (w 0x6c3ee82ed068e 0x6ac07d84e902b2 0x1f620d9c01b0ace 0x154c2b1885d0676) (w 0x6cc3e4800901be 0x6ae00d81590356 0x1d411c86830525 0xbbc580840b122a)) (q (w 0x28044eb8a7d0a3e 0x2c40bb875902ae 0x2424f89e315c6 0x5642b3801b0c2a) (w 0xa3a0d9c1ab0036 0x2e6455741b98ac6 0x6cc0dc80090f92 0x2920d5c01b0356))) (q (q (w 0x9042e981810ffe 0xa6439741b38c1a 0x21f43ff81cb0bb2 0x3e40d982f1014a) (w 0x29624f8a430142 0x223c0e88239035d 0xbc409041af830e 0x6bc06580d101be)) (q (w 0x2c424f8add014a 0x1a2c35a86cf08be 0x18540d583210d72 0x6c2b381590036) (w 0x486110801a814b 0x296052815988be 0x6c0528b2f0435 0x28843e440a58356))))))) (q (q (q (q (q (q (w 0x21543ed855d0012 0x6c0d580a50f2a 0x127c4988b30814b 0x182c25181468357) (w 0x18f449f41af8c1a 0x18f418b89428367 0x1042c440a5814a 0x6e65d7804c8083)) (q (w 0xd4c0dc82ed0079 0x26c20e8c0a506ae 0x1502005c6150016 0x116422e85d90762) (w 0x72c0e7862f0532 0x290c05080f910fa 0x2c400d8159093e 0x1e62050c78f0012))) (q (q (w 0x2c3ca80a113ea 0x2862748a2103a2 0x11a0acca210f29 0xd0c0504047865e) (w 0x86c5d787c88143 0x28600480a50142 0x2941a982ef0371 0x11c00541b98142)) (q (w 0x902005c0090436 0x604005849f05e2 0x56410d40478036 0x11c09041598012) (w 0x2840dc800902b2 0x183410f8608808f 0x4860a080468143 0x294090824b06ad)))) (q (q (q (w 0x296023863d0012 0x29400481b30435 0x11e0708343008e 0x412052c53f0035) (w 0x10b403a40e18946 0x6ac1a78b0109fe 0x278c32f869b0de6 0x28c203acae3093e)) (q (w 0xe0c0fc41058bda 0x76439e85db0512 0x240bb4121830e 0x6ae22a82a082b3) (w 0x179c1b589110759 0x5da0d9c01b0166 0x9740d980750a3e 0x86c3e687c904ae))) (q (q (w 0x6c00480b1020a 0x41600d8567008e 0x5de24681570149 0x6ce2d886311129) (w 0x1fbc090834f0149 0x95c0bb81050366 0x6c1a880470036 0x7c2052c1770012)) (q (w 0x2cc10287cb0c62 0x2400d8177014a 0x562005c00b009a 0x95c12e80750a3e) (w 0xe203ac0090162 0x137c27b80150856 0x15a40d689f5096e 0x95408285b1093e))))) (q (q (q (q (w 0x1d410d8343008e 0x2400d80470016 0xb5c51087968073 0x2c03a821b093e) (w 0xe4004801b008e 0x2400d803906a2 0x72403781168073 0x1be06c84c9077a)) (q (w 0x149403780e11251 0x1c3c246838d05da 0x1f743d4851f0ad2 0x18540e6825d04ae) (w 0x6ac39e406f8a6a 0x1d6176818710e2 0x20643ee87a900a1 0x1bc3ec8075007a))) (q (q (w 0x73400d800b008e 0x1f2408285350c2a 0x6c2b380090072 0x79a01cc1410017) (w 0x133c0b5863d16ca 0x98c2f68039049a 0x137400580470036 0x50410d401b8016)) (q (w 0x2e005801b0086 0x19200dc38d07fd 0x2d451240398b6e 0x2a9c0078558808f) (w 0x130452b856d0cfa 0x2aa007c06d0052 0x14627e842d076e 0x2032032c1910175)))) (q (q (q (w 0x10b400a89d7110e 0x132c066406f880e 0x1cfc4cb849708b6 0x9a40ae8b1500de) (w 0x2c22f88050e52 0x1a44e880df15ba 0x1be036807700e6 0x117c3ce80b1001d)) (q (w 0x37c08689d115ba 0x3c5498050801f 0x434039806d00de 0x3e00580df13a2) (w 0x192028c18f02f5 0x99a032c15d162a 0x10f400a406f8c8e 0x1d61348b1500ca))) (q (q (w 0xefc139838d1155 0x1d4034807d00fe 0x1e8c0b7872880ef 0x2ae2ff881c814b) (w 0x1c540a884f500ed 0x55c07d88b302aa 0x86401740778026 0x190411186591162)) (q (w 0x2c456e80df00ee 0x55c0aa80a508be 0x142017c00b02a2 0x3c017800f02a2) (w 0x3e27685ed0902 0x2622017c1970315 0x23bc31140778362 0xec29940a58c3a)))))) (q (q (q (q (q (w 0xee2cc81970466 0x269422683b908b5 0x41c08680450052 0x117c007815715ba) (w 0x6dc0df402981be 0x4c2a98aa51232 0x121c0c7802e808b 0x96c15b81b7067a)) (q (w 0x4340748069008a 0xbe06f8553020e 0x154c55281a309f1 0xa4017815100a2) (w 0x79433a400f801e 0x404273895e8053 0x57407d843d013a 0x15a4558402f8026))) (q (q (w 0xdc4509817f0a66 0x234221803701a2 0x1bc00a880d0b2e 0x1ca4519802f1166) (w 0xcbc0af80fb0fe2 0x120406f8a9d109a 0x2c2f68af50f46 0xbd201bc00f09da)) (q (w 0x11614e829f0302 0x1acc41081d30cf1 0xa2c2ac8045053a 0x2ac024837f134a) (w 0x13d4278843113be 0x37c03d884f125e 0x2c424f849d15ea 0x12625b8a26808b)))) (q (q (q (w 0x13c2ea85951041 0x2ac22c8659075e 0x37c03d884f0446 0x18457a804902e2) (w 0xdc24080450c82 0x3c57984ed0bda 0x1d201bc45f0162 0x1c94034804582ba)) (q (w 0x37c44389ab021a 0x169c31140498bc2 0x55c024404f8982 0x247c01c8aae8093) (w 0x202c2748a2509d2 0xfe201cc80b03d6 0x6c40ee81d70b7a 0x173418b82b9056a))) (q (q (w 0x3ec30a89bd09ce 0x77443188a080a3 0x78415c82b50362 0x53c08981150026) (w 0x14423c80c51542 0x3d2028c61501f6 0x18543298051036e 0x202427683470072)) (q (w 0x94453f40398092 0x3ec42985cc80a3 0x2032030c03904a2 0x684299406f80a2) (w 0x2ae1068599032e 0x1fba05ac25110a5 0x280c14680ab0b0a 0xd5402782e305d6))))) (q (q (q (q (w 0x71c12880fb016a 0x55c00387f90f82 0x1840378497093a 0x27da01cc0490072) (w 0xe2024c4e90c6e 0x10fc04b403995ea 0x7fc3258079002a 0x1c6a030c47b009f)) (q (w 0xc4c040406f846a 0x9f4073829080f3 0x2a3420283f5070e 0x542cb8443011a) (w 0x171a040c02f02ba 0x2342cb8a8d0b7a 0xad204bc15d0886 0x5c221808d0d8a))) (q (q (w 0x3ec0038081002a 0x1422040c02f02ba 0x4c0ae84e1008e 0xe2c2c4828c808f) (w 0x1d4040844300fe 0x5740178047002a 0x9440e3800704d2 0xdfc0bc407f81f6)) (q (w 0xd1c03f806e8103 0x1be1c084950c2a 0xe0403780510fc9 0x13a028c0390bc2) (w 0x13e028847b092a 0x58427582d10029 0x1c92028c64509ae 0x1f84037c2350cee)))) (q (q (q (w 0x289203fc04f0072 0x3ec02b802f0752 0x20a05ac16109ae 0x26c2b480b7816e) (w 0x22c05a85990132 0x1114284810104fa 0x2a7411a87ed0e4a 0xe43f084d702c2)) (q (w 0x4c02783470386 0x22403e80908133 0xbc2848017017a 0x58426b84450026) (w 0x1f611a8724802f 0x26401c87e1002e 0xdf447e4017809e 0x4ac11586e106ee))) (q (q (w 0x22c01680910222 0x14240db80bd0112 0x19c121844509ae 0x1f840b0807d002e) (w 0x1fc40484950072 0x5e0098099009e 0x1e8201cc15515f5 0x17d2027c795093e)) (q (w 0x1f632681c704b2 0x1fe0098259017d 0x178400983cd009d 0x3ec1464089802e) (w 0xbc429e409984a2 0xc2c18681c0816b 0x1e7c24a87230026 0x5ea05dc0170112)))))))) (q (q (q (q (q (q (w 0x289205fc18f02be 0x127c40440cd950e 0x22604487e10176 0x1dea00fc013003d) (w 0x9d40e284390802 0x5c3cf8651092a 0x5e04484d70112 0x4c45a81fd105d)) (q (w 0x22403080168177 0x1dc1af4017892a 0x96c07d832f0562 0x6d415b40618026) (w 0x22652c810c80ef 0x22cc0ae890500e9 0x120406f808901f6 0x2fc3f0879f02ae))) (q (q (w 0xc341978a7680eb 0x52a044c79f0e46 0x1174304844b06f2 0x8cc10740d188b2) (w 0x20c09280330226 0x165c5098a8d0062 0xa140948443011a 0x22cc00a40338026)) (q (w 0x3a401980d9805e 0x202406582e3109e 0x5440aa87250112 0x120454e87ed0a7e) (w 0x2bd43cf87e100ea 0x2892019c0750fc2 0x33459b4075818a 0x4c4174089829a)))) (q (q (q (w 0x32e00988b6818b 0xbea066c01305fd 0x4c4e340e18026 0x40600985ce81cf) (w 0x58a082c0131551 0x4c1eb41118026 0x486009876e822f 0x1422092c01312e1)) (q (w 0x4c0b341298026 0x6600980188257 0x1620a0c01304ed 0xec47640138026) (w 0xb8c47987ed046e 0xb8c1b180df1252 0x5c0b680df1252 0xcc328811b1012))) (q (q (w 0x1d201dc79f031e 0x13ac0a6877b035a 0x135c19780fb0802 0xec54e87ed0ca2) (w 0xee019879f02da 0x202202cc4d70251 0x1bc019414f9122 0xec00b814f0076)) (q (w 0xee03a814c8067 0x57c0fe80c506c1 0x3ec01d406f8196 0x6a402581ce8077) (w 0x30e06188b080eb 0x660b680bb0031 0x62c29983f51005 0x80c1068599032e))))) (q (q (q (q (w 0x1c0e382510132 0x2ee12c89a68133 0x53605d85e10f41 0x2ee00380bb0f31) (w 0x1fc3cb85570039 0x2640a686010176 0x30c3ec401d8066 0x1e5a03fc07d08f6)) (q (w 0x1c03f8799023e 0x742f083270132 0x232200ec033002e 0x7409180df0bc6) (w 0x1f9a00ec033002e 0x5f4019407f953a 0x2ee2f183448133 0x7600e80330132))) (q (q (w 0x1384023827d0249 0x37c45887ee808f 0x2662f185e11622 0x1784193886f007d) (w 0x5c01985e30132 0x5e0198049003a 0x7627881ed1715 0x5c3e980df04bd)) (q (w 0x5c06787d28067 0x57c070835c807f 0x44c0a181688093 0x57c197828501ce) (w 0x194413a86348133 0x30c4f485188187 0x20cc328841f0416 0xcbc074803f0fc2)))) (q (q (q (w 0x5c23f879f0066 0xfe04c81408067 0x2c4404cc15b0fa5 0x30e00b80330fc2) (w 0x144204cc0170131 0x14c04e85ad08fe 0x44e09280bd124e 0xd408a84710ef5)) (q (w 0xc4041822d024e 0x22c04e809b0416 0x21a01ac27d124e 0x14e07881f700a6) (w 0x202041c1610225 0x266c1f082a1043a 0x34c040c2ed064a 0x23405c813b024e))) (q (q (w 0x20c26d84170416 0x1c94222826900a6 0x5c2fb865702a6 0x30c0b080330132) (w 0x20c17c880a8107 0xc7408640838186 0x58401a40878cd2 0x15c1468035888a)) (q (w 0x54c3928ba302c2 0x1f4c3fe87bd010e 0x20c0e180c3002e 0x30a019c033068e) (w 0xce019880b05f2 0x2f402984d10249 0x111403d8069008a 0xce061803314b2)))))) (q (q (q (q (q (w 0x382029c1b70241 0x15e065806f044e 0x242041c5e10fa9 0x20f407b883d01e2) (w 0x37c2fb8080810f 0x178c08f87ca811b 0x5c04180070f9a 0x25c00a40838066)) (q (w 0x71c12888ac812f 0x6204cc0170066 0x5c03e847d04b2 0x13c22c40178066) (w 0x5c2f189448033 0x20c06f84490066 0x192c3268018802f 0x82422480df002e))) (q (q (w 0x56a00bc0830066 0x6600b8083011a 0x26431c80df05f9 0xcc2f180830032) (w 0x23d458887e4809f 0x13c31b864b0032 0x203a00bc033002e 0x23ec45e80eb1056)) (q (w 0x6622480df130e 0x16640458b290b91 0x1fa027c20304fa 0x5c01980070bc6) (w 0x201c4c8801880fb 0x5c019807d01be 0x5f405d40198106 0x25a03fc0170066)))) (q (q (q (w 0x13c4ad81050266 0x192c0b08729088a 0xeac3f282350aea 0x2c4400c8033000e) (w 0x261c074807f02b6 0xdea003c0170106 0x5c01985e305f2 0x1fc041815b1622)) (q (w 0xdc003c07d000e 0x6636487f8802f 0x43403680730e9d 0x13e0d882b28067) (w 0xae1fb802b0a55 0x9b440a823d1319 0x1f6c00787cc80fb 0x3c38c407f800e))) (q (q (w 0x216a041c0070e36 0x226c3cb845d07ee 0x2664438050812f 0x2c3fd409d8962) (w 0x1f9401b87d68173 0x1ca205dc0070016 0x83402940c38cee 0x26942ac817f021e)) (q (w 0x1a4036807301d2 0xef2070c10d020e 0x102078c10b0206 0x1e40a284b30886) (w 0x9a407d805301b2 0x1f8c3ca89ab0106 0x1fc00780bf01be 0x10600385ed0902))))) (q (q (q (w 0x55c3c9825b0201 0x1f5406f80e102a2 0x1043e487a50032 0xa1c17180968033) (w 0x1c72020c89b01be 0x1914053833314c6 0x1914463805080f3 0x6dc09880070042)) (q (w 0xddc58e40218486 0xe3446a83bd0fde 0x2f423c8069005a 0x135c07d812900ce) (w 0x1c9c22281b70486 0x2fc01087a1046a 0x8600c8055000e 0x19143e584b1014d))) (w 0x6401087d50bce 0x43 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,983093),(4,8121024599),(5,2089081),(6,2031683),(7,968340446848131112),(9,574460400068223070638363279400),(10,14631420108),(11,118204480102453),(12,8264699847456537878568),(13,109409527693353),(14,2150175607070118130811845394743314),(15,15101075496),(16,4575260960722080145448),(17,1013427576855535702),(18,8560320669634796781608),(19,544992182982221831),(20,314474250737655756293862178860),(21,563007134804508725),(23,14430101649),(24,81922811281449),(25,262463237818372264577114308628),(26,74961702630142637251690537),(27,968340447318253621),(28,6509723665),(29,1035949974515859616),(30,4362502177),(31,9445746381771072979094),(32,77380587534763839350898741),(33,15100485719),(34,119856499327016),(35,1035948325248090257),(36,869299194036617390),(37,572014334193311791),(38,140202765942880),(39,104465954103336),(41,127005136961576),(43,140750441873448),(44,123709487939729),(45,9298203939530951565417),(46,563017030409134125),(47,12913153249393488019476),(48,9445872494655468601384),(49,76170886965371531002978344),(50,981899079788404872),(55,1153027620096901160),(56,29139809861637),(58,4685941425711475925000),(59,101165137190952),(60,626466576952146135229611286544),(62,314474552821518692962768633900),(63,8486511136303789547560),(64,4612235493319612104724),(66,4612235524109293625421),(67,17114267780),(68,571995401465790030215149437072),(70,572025876515299368),(72,9798992004),(74,17282032914403956932462165568325222404),(76,139103322210519),(77,1013406682913538184),(78,16980386007),(80,68727664771117),(81,572025879065534511),(82,38387453479834795056046100),(84,1416267481563032150045984118791972550156320800),(85,1044961020249219112),(86,2535563667321644988466722431680556),(87,454899300049461268),(88,876630),(89,16913186940),(90,562979093499682836),(91,71335183677932754158272553),(92,126452293902438),(93,1008875592743567413),(95,14429986856),(96,125358687567913),(97,9372085523859664519184),(98,12953575596),(101,140750441873584),(102,12685000756),(103,6510272565),(104,309521885748606503707621031956),(110,544992186538917895),(113,10000425012),(114,10000310324),(115,12953534641),(120,257517522585535260899573563396),(121,66525822763049),(122,7932847617959237525557),(124,68725986779189),(126,118206560108584),(127,314474552821518694062750154812),(129,3173159772537013551108),(130,1564844),(136,1153060605781278865),(139,999894786331902102),(140,117656200593472),(141,16980385985),(142,32040334703969453666779140),(143,68726389776437),(148,122060220498065),(149,123708011642932),(151,38388006927186405009727496),(152,1044962121573064870),(154,2576175536713659888931101622157374),(155,53332153065504),(158,14831886423),(159,4686031507602916499503),(163,4021840609816753848364),(164,33551455035463848864268334),(165,32946918338680239438708780),(173,1015895),(178,6510272580),(185,572025879535558743),(186,69825297129531),(196,139101174472756),(198,262474724126350168241903837204),(199,12953460776),(201,10773348927599370608644),(202,95118829191208),(203,125905692565544),(204,90718635196456),(205,13503588686185123004494),(206,68727664648261),(207,108308875231240),(210,12953526324),(214,127008962699471),(215,37783433318904098818736172),(218,11208286248),(219,15503515688),(221,1824008431049162756),(225,1116998273119723561),(234,2535541388632694783153534759567392),(237,101716033871912),(241,68726725271643),(244,722987209740900535980469157892),(247,1040432680804614184),(249,5192928266292544578402458415448116),(250,1121520017173307552),(251,136349576364152),(253,57180980633668),(261,1117016417478754424),(265,563017030140936269),(266,29140346839060),(267,38388006936217794929762357),(274,140203303690280),(276,68723436593172),(279,17114652712),(281,8707732500884695056524),(282,4362510353),(283,15638241320),(286,4095636603756207259692),(287,1139528361589940310),(289,15638257704),(291,262472306053440095837630251028),(292,1823994134176776196),(295,9334917258952854470709),(297,14429986868),(301,12953526312),(304,172884213733463819398723349341585698930732),(308,11879456808),(310,3910998008641085620268),(311,572025875709927444),(312,12415565864),(314,1153045214564819137),(326,12349440150),(339,846777896022474804),(361,441397847553171506),(366,140200685658164),(367,6788964835605768577076),(380,2089185),(384,314474552821482664165749669932),(386,12953559092),(391,12684992564),(401,4501460462632102674469),(403,138555176222816),(406,1044961016020475957),(410,8560329672983143260247),(414,126459139006569),(424,1026874047126208553),(437,139103523487844),(438,1787980734951243780),(445,1026943866785669161),(458,2039860),(460,105561505751093),(469,1144039658133823529),(470,2072628),(473,1842020080779714564),(482,544992186538844167),(488,15053020595190753755202),(503,141302344679488),(505,468412297619251205),(511,66525151658025),(512,122060489285825),(513,562985690569449504),(518,69827377635407),(524,35738087759892),(526,127558852731015),(536,57179973926953),(560,17614096554156082120668584334258864148),(565,101166680678452),(582,1876020),(585,8121000023),(597,14429610036),(602,869298093987987508),(620,29140413915141),(646,8389435483),(654,292763115857379348),(656,572025879132758024),(684,3557064723),(693,139102583029846),(730,15571148975),(767,69825297096763),(770,563017579627978772),(780,4685972948162437439538),(793,307041169819174327052021547028),(800,69825498677327),(813,1787965337157812228),(816,1769972931565568044),(817,3318039),(819,14429962406),(826,37480611406061045989883948),(830,3252517),(836,3252519),(839,3350823),(842,1783483730447679532),(844,1819512527466643500),(845,1842030525603495980),(851,14499618272979467206722),(861,1135033558257049705),(869,572025876515348512),(870,14610298737421724516418),(872,3318097),(873,3318109),(876,3318111),(886,1010196854899879905402200621122),(899,139103657795686),(917,69827377619015),(934,722987208486467894123423760388),(945,2150098844208105591415721020260358),(963,14905541226988472623148),(985,9298194966416557285481),(988,139653278580805),(1017,1135032458744864809),(1023,468430992672546863),(1024,117654522871849),(1034,69827377741886),(1036,8389435469),(1038,4027015221),(1039,55615273738284145050394711),(1046,139101106339892),(1050,262472306053458114634320543810),(1051,1139536064882180192),(1052,1567320846489067599),(1060,141304223498304),(1061,963875881494577216),(1063,3557105686),(1065,12349259839),(1066,17114652865),(1078,69827377725500),(1085,572025878663061551),(1091,16980336855),(1101,125357211033664),(1103,68725987065921),(1112,6778748948),(1113,120411020517526),(1119,55528894308390),(1121,69827377856604),(1128,55530035380265),(1130,66527232049160),(1135,9445872504002122743953),(1138,57177826205734),(1166,17114833121),(1169,614084758006532751171349807224),(1171,7674638263316085088398),(1172,563000534983155732),(1175,2751725588),(1178,1040437078246555688),(1191,2576168108166656024956687278940204),(1200,108305922301972),(1201,12752224443),(1202,140200686059686),(1207,138553766936645),(1215,1639370194458083389),(1218,15503581334),(1222,69827377872958),(1229,37387422310420),(1231,752158315597078564),(1234,3173137230899041058820),(1237,4362240017),(1250,8781663611061588770958),(1253,468430992672219143),(1263,57179973910569),(1266,1117010915222388856),(1267,69827176046639),(1280,2751725573),(1282,571992889958408224),(1283,9371981942711529709673),(1284,104465954029703),(1285,32038895664264827462058000),(1287,69827377356839),(1289,7674638256168252833927),(1294,1013422626436186257),(1297,68726456885325),(1298,14899929286),(1306,17114652897),(1307,468430992672809039),(1313,6174449683),(1316,454892702644117512),(1329,139103322226833),(1349,69827377872990),(1358,6778429481),(1361,10847153946333620658216),(1362,1026926276277772352),(1363,218257487446025),(1366,563017030878896181),(1371,88859885128368867581952006),(1379,14905446628856040955950),(1384,118761685901447),(1386,563003285842878496),(1387,15503704199),(1388,1581123),(1390,548917),(1391,544996034964398118),(1392,222655533981702),(1396,123153825849411),(1398,38388006918186353922916405),(1401,8120721449),(1407,292768063391268881),(1408,68725986926624),(1412,3173213815732541898756),(1416,68725986828341),(1425,57177826205732),(1431,8120885289),(1440,35738288988177),(1443,14429913254),(1465,544991085618315332),(1471,32038674249289998237229062),(1495,53330676531248),(1500,14429765695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1c35d870700fd 0x1462b587d4805b 0x298c46f84cd0029 0x2a9411a871d04d2) (w 0x179c0db80bf0262 0x15842a9823f0c8a 0xb400c8063000e 0x660108553000e)) (q (w 0x62010c00b1019 0x1c404a401982b6 0x22fc03d8af30ace 0xb600381870ab2) (w 0xdec0038567006d 0x30201bc0190bce 0xde00c80370bce 0x159c41b823500f1))) (q (q (w 0x10454e84ed000e 0x1c2b385e70236 0xde00c80370c8a 0xdc3ea80170fc5) (w 0x10600380190ace 0xfbc3d0832f007d 0x26a01fc84f01d2 0x9f42cc808b016e)) (q (w 0x8d40e18727051a 0x213c074803f068e 0x17b42b485b5083a 0x1043f980070faa) (w 0x56c00c80370ff2 0x190445880d08033 0x17dc06f849f04de 0x2fc07a878e806f)))) (q (q (q (w 0xdc3d887a5036e 0x1e545dc8aec806f 0x1f6c3e481b7017e 0xde00c80370f52) (w 0x17dc4f38a0f039d 0x85c07c807c807f 0x1ec01f812f15e6 0x2072020c0070ace)) (q (w 0xfc097807d05d2 0x156003856700f6 0xd1c57681c310a5 0x2bcc2f680fb00aa) (w 0x1043e48019000e 0xde00c80370162 0x8e00380230f25 0x1664034819f0a65))) (q (q (w 0xaa012c025032e 0x9601287971136 0x166417189610a65 0x9455280ab032e) (w 0x3ec0298479071a 0x37c1218935000e 0x8c00f879909ae 0x6404680370032)) (q (w 0x6405880548047 0xd3401640258046 0xfc418c81471492 0xbb45568aed10da) (w 0x1ec097803f004a 0x17dc011856715e6 0x122011c0070032 0x63c12d832f009e))))) (q (q (q (q (w 0x24d41218334804b 0x1f72015c7990f2a 0xaa016c58102e6 0x1c0218023004a) (w 0x8c0038b2f0046 0xdc597808c806f 0x8e00c80070046 0x1f5a01bc00b0f45)) (q (w 0x1c01b8855017e 0x5e00b8118807f 0x106003803f0ace 0x6b413a84010029) (w 0x2c01184d70756 0x1043f28651000e 0xdc08c800b007e 0xfe00380230172))) (q (q (w 0x2c44020c00b0fc9 0x1ee44cd4049800e 0x12451a80df065a 0x1c05c824305da) (w 0xeac2b4832c8093 0x1c02480b90016 0x14e00587d68093 0x8c00c8049007d)) (q (w 0x33c00f87e4807f 0x96c06540498f46 0x1e6402ac18f0c7e 0xfc0118049045e) (w 0xecc00e836c8093 0x75436680db01aa 0x4dc580846107a2 0x1ec43ed815715aa)))) (q (q (q (w 0x761a3839905da 0x90c11280cf0fc9 0xfc0118019003a 0x1c01f80430092) (w 0x66003803f165e 0x191c12d81110e31 0x3c06f87d50072 0x3c3c9401d800e)) (q (w 0x76003801d001f 0x21243ca818f00c1 0x7c00e87e30f92 0x1e841278006803b) (w 0x1a00ec019003a 0x169c02f400f801e 0x1a644c688150db2 0x176c14e402384da))) (q (q (w 0x263405587ff05c6 0x8c11885a9022e 0x47c0b08797046e 0x1e4c2ad80fb09ae) (w 0x1c13782290f36 0x9406f800f0f2a 0xda007c01d0032 0x3c0038119017e)) (q (w 0x2b7c30c8bae801f 0x1a7c3a682650a36 0x1a543308b7f0cfa 0xc6c5d7401d800e) (w 0x32400e40238096 0xcc4d282e50516 0x147408389ab0162 0x55c086807300da)))))) (q (q (q (q (q (w 0x34003855b0046 0x272a006c0070bda 0x3bc00083c503d2 0x1c2ad8aa70212) (w 0x47455b40018cfa 0xc002828b0e9a 0x198c33e86890002 0x642ad86990d2a)) (q (w 0x18ca000c007001e 0x174c2ea85fd146e 0x16a409f86230c3e 0x64058800d0ab6) (w 0x2c40008007001e 0x112000c00f0832 0x199c44382b503b6 0xe3f1871b01f6))) (q (q (w 0x1c9a002c5e700f1 0x116424a800500b2 0x177400789ab0006 0x1c00c855b053a) (w 0x8541a9831700a2 0x410882eb015e 0x2b7400c800f001a 0x6007808d01be)) (q (w 0x1c2ad84ed0175 0x1602687e48007 0x1448e80c30fad 0x1c01089ab0006) (w 0x6000800f0032 0xe3eb82f90f91 0xbb449486050101 0x606f800f0002)))) (q (q (q (w 0x4003855b0011 0x85433a40018032 0x2c8c15082890096 0x55c2ad818509b2) (w 0xb4a002c007125e 0x3601486750a6e 0x1564064829d0302 0x42400289a50516)) (q (w 0x1ec03a8af30162 0x1c49781570ab6 0x14ec4c64005872e 0x2d4505826d039e) (w 0x1d405880050452 0x55c01c855b00f6 0xa72002c007125e 0x272c50585db0bfe))) (q (q (w 0x3e003855b004e 0x3c3b185ff0ce9 0x60410a8b22801f 0x3c1148300803b) (w 0x55c00280f309e6 0x74084892f0072 0x1ec03a8af30162 0x131a002c0070ab6)) (q (w 0x2c24006400f8bfa 0x42433a828909b2 0x1d400e83970ec6 0x156c57980b100f6) (w 0x3c30f400d800e 0x1b64472853b014a 0x34563834b069e 0x24bc1cb83910ec6))))) (q (q (q (q (w 0x1d457980b1003a 0x14003855b00f6 0xa742ed89ca801b 0x91c2ff400f8ec6) (w 0x1401486750b4e 0x740588075001e 0x156c579807b0212 0x341ff80f307ce)) (q (w 0x20e45214023800e 0x9c1f9865b086e 0xd3c34a86d10da6 0x8c4d58419158e) (w 0x3407983ff07ce 0x1d40078005125e 0x1ec084801d0162 0x36003855b15e6))) (q (q (w 0x131c1e3814703c5 0x188430f86d90b4e 0xba42fb869904da 0x14007800d05da) (w 0x2bcc0588075031a 0x156c00e807b0212 0x156c00b4005800e 0xea006c007000a)) (q (w 0x343f2832f09ae 0x14d408c80370016 0x1c002892f02a2 0x4e40188a1c801b) (w 0x19400a803b1426 0x135c13e808b124e 0x111402c802f008e 0xc00587290fca)))) (q (q (q (w 0x1400689ab02ae 0x24bc084815101d2 0x1ec00380190a6a 0x156c00480df0002) (w 0x199a000c0070032 0x12843764003820a 0x1e2b087ca800b 0x36395840d16e5)) (q (w 0x277a007c0010759 0x2840a583eb033a 0x5e2b385f71186 0x1a3c0a4855b1545) (w 0x21ec01680050932 0x5cc10984fb026e 0x162fb84ed097e 0x6600081a50255))) (q (q (w 0x183200ec0010919 0xc3a011c60912fe 0x423540258002 0xa600081a4804f) (w 0xe52018c001054d 0x40c940338002 0xe60008188806f 0x94a01fc0010199)) (q (w 0x425540458002 0x12600084b4808f 0xd42025c0010609 0x4416404d8002) (w 0x16600082de80a3 0x7ca02fc00105b9 0x407140618002 0x19600080e480c7))))))) (q (q (q (q (q (q (w 0xf2033c0010331 0x4138403d8002 0x1c6000819480db 0x3f2009c0010025) (w 0x9540e740018002 0x5b4025836300f6 0xbbc11e40738ca2 0x3fc40a898d05ce)) (q (w 0x27c1d189c480eb 0x24203cc4db0b66 0x128c00b406580ca 0x126c0114017878e) (w 0x2022011c6fb07a2 0x1043f0407d864e 0x14e02987d28083 0x4d203fc34900e9))) (q (q (w 0x412040c50d1032 0x11c15a8091004e 0x6000806d01f6 0x22e00e8083809a) (w 0x9740c1899f0005 0x3c3f140038422 0x31c191845a811b 0x2b8432d8107089a)) (q (w 0x2560e781cb00d6 0x2b4395840d0861 0x2560d380950692 0x205440c83170572) (w 0x1a6434a808d0bee 0x1f640ba80fb0006 0x281450085670f52 0x6a001c01d007a)))) (q (q (q (w 0x743ec8a2506fa 0x40588003096e 0x20c3ca40038116 0x1f82001c01d0006) (w 0xe00e80030106 0x3c00dc0590165 0x1f2c3e4804d00da 0xe00e80030fa6)) (q (w 0x12c0af80c506b9 0x96c323806e8107 0x11400140398072 0x18e031806480df) (w 0x13412d801b0f95 0x7403780030f92 0x1bc3e4804d0072 0x8ca00dc01d0006))) (q (q (w 0x22cc2e180150126 0x24400989e515a2 0x12041038071004e 0x12c0418057008e) (w 0x1f84026818f04b6 0x74001801b0fa6 0x6d450440038066 0x56c001401380da)) (q (w 0x55c5748004802b 0x1b440f40058006 0x5400280030056 0x1444f879e800b) (w 0xcc00184bf002a 0x21ec20180a8800b 0xb425f85f70426 0x6e0ab800315d2))))) (q (q (q (q (w 0x1e5c3cf85631095 0x117c00a801b003a 0x1601980050006 0x39a00ac0510f41) (w 0x12c0af804912c6 0x1fba002c005065e 0x1f6200dc01d06d6 0x7400280030926)) (q (w 0xc01987e08007 0x20dc04c4003800a 0x1f2c001801d09da 0x1600e87ef003a) (w 0x16002845f0035 0x6e00e80010f95 0x1a6c29080170045 0xcf400d840300f6))) (q (q (w 0x1eb401e86cb0146 0x14d400285f70fd2 0x1143cb4017803a 0x743e580170047) (w 0x159c03f8b22802f 0x6bc34a867d006e 0x6c5008403140a 0x1fa43d6803d0d96)) (q (w 0x7400280170bee 0x1600e87cb0046 0x1400bc0330fd9 0x10c0014005803a) (w 0x7400b80050037 0x5e00f8002800b 0x1ec49780d701e1 0x1f0401e896f1402)))) (q (q (q (w 0xc000809d003a 0x16c0db87b28047 0x158c007801d0aa6 0x6ea011c0050046) (w 0x206406e82610936 0xc5c04a86668057 0x1a6434a802b00ea 0xf43658a051402)) (q (w 0x174000881915e6 0x8c2fb80b1000a 0x1b40db8b468047 0x140118563067a) (w 0x6400a4023803a 0xea00ac0230006 0x66c26b83170a6a 0x1bfc26381610102))) (q (q (w 0x143400686a70dca 0xc276878f1136 0x288c2fb80b10046 0x8e00e8005002a) (w 0x14ec0394017802e 0x20d418b8a8b0336 0x234435386ff0102 0x5c1be850d001a)) (q (w 0x17dc511802315b2 0x1400184ed002a 0x3600285610162 0x3e006800f0fa9) (w 0xd5c034825503dd 0xadc074803d0216 0x1b40db82b3062e 0x2142868260802b)))))) (q (q (q (q (q (w 0x1f3c3d280150f9a 0x1e4c02e803d0d96 0x3c00388010bee 0x6400e800d000a) (w 0x27403e40078006 0x36001800709da 0x1f400685e10fa5 0x36003800309da)) (q (w 0x253a007c16103e9 0x24200bc49b0bee 0x248c0968079011e 0x1fdc4c2803f022e) (w 0x1ef4497801701a6 0x17dc02e800302c2 0x5e2518495007a 0x13b400b81fb1069))) (q (q (w 0x126c1be87bd0006 0x11c07d84d70946 0x248a00bc0030002 0x1c9401781290416) (w 0x135c43682e315fe 0x584022879f007a 0x222011c0030002 0x2b5c0de8117006a)) (q (w 0x8c18b86670076 0x1ec00b810d01a6 0x135c05881610002 0x1e7c01e800301f6) (w 0xc26b800f008a 0x36002800d000e 0x3400285650001 0x1c01987d2801b)))) (q (q (q (w 0x3600d8007801a 0xc415a806703ed 0xfa007c01300c6 0x18a007c00f009e) (w 0x9c01881f700ee 0x3c0828071004a 0x56a007c00d00da 0x28041244013902a)) (q (w 0x2b8200bc0ed01d6 0x5c085810700d6 0x56c2fb805d0f0e 0x144200bc005000e) (w 0x12dc23f8445027a 0x5c5a080130e4a 0x643cf803d02c2 0x3c00687fd0f7a))) (q (q (w 0x1c22f80050006 0xd0402740038066 0x43eb400580da 0x14d40058a070012) (w 0xc2000c01d0006 0x21a003c063007e 0xc000880b00da 0x440338006801b)) (q (w 0x44058005001a 0x2e2000c00300da 0x1600080150006 0x14405822f0fed) (w 0x601980030002 0x96c02c80390041 0xc00087a30fe2 0x16001880b003a))))) (q (q (q (w 0xc000801f0f45 0x1600180050fca 0x400580550f3d 0x102000c033000a) (w 0x400e8003009a 0x42c06b8102800b 0x280403d892f11aa 0x202c2b18009007a)) (q (w 0x43e287f10f46 0x12003c01d0006 0x1f843f6837d02ca 0xbe400e80070016) (w 0x1fb2002c033000e 0xc00e87f10016 0x240228052800f 0x4003880b0ac6))) (q (w 0x182000c0050006 0x2594198805f0c7e 0x12c00280010052 0x33000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h12 h15 h28 h36 h42 h44 h58 h59 h64 h76 h78 h79 h91 h100 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4158,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1940 101),Z3158⟩,⟨(R (R Z189 u76 76) u100 100),(R u120 Z1226 120),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3495⟩,⟨(R u12 Z567 12),(R u78 Z1536 78),Z2467,Z3821⟩,⟨Z894,(R u36 Z1728 36),(R u37 (R u21 Z2716 21) 37),Z4042⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1103 85),(R u101 Z1995 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z346 79),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2343,Z3551⟩,⟨(R u78 Z716 78),(R (R Z1576 u15 15) u27 27),Z2547,Z3912⟩,⟨Z928,Z1809,Z2797,Z4077⟩⟩,⟨⟨(R u65 Z71 65),(R Z1154 u151 151),Z2052,Z3300⟩,⟨(R u1 Z408 1),(R u91 Z1425 91),Z2390,Z3644⟩,⟨(R u79 Z769 79),(R u91 Z1597 91),(R (R Z2618 u59 59) u179 179),Z3998⟩,⟨Z985,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2894 120),Z4099⟩⟩,⟨⟨(R u65 Z128 65),Z1196,Z2181,Z3325⟩,⟨(R u42 Z479 42),(R (R Z1496 u89 89) u125 125),(R u79 Z2421 79),Z3747⟩,⟨(R u79 (R u78 Z807 78) 79),Z1655,(R u36 Z2661 36),Z4020⟩,⟨Z1029,(R u101 Z1901 101),(R u122 (R u121 Z2973 121) 122),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4165,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1064 85),(R u37 Z1959 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z285,(R u57 Z1242 57),(R u37 Z2287 37),Z3501⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u78 Z1540 78),Z2475,Z3854⟩,⟨Z899,(R (R Z1760 u100 100) u106 106),(R u101 (R u85 Z2742 85) 101),Z4047⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1108 85),Z2009,(R (R Z3260 u123 123) u125 125)⟩,⟨Z372,(R u91 Z1372 91),(R u78 Z2359 78),Z3559⟩,⟨(R u78 Z720 78),(R u79 Z1582 79),Z2560,Z3917⟩,⟨Z943,(R Z1814 u100 100),Z2824,Z4085⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1159 85),(R u57 (R u42 Z2067 42) 57),Z3306⟩,⟨(R u1 Z421 1),Z1438,(R Z2406 u15 15),Z3661⟩,⟨(R u79 Z773 79),Z1608,(R (R Z2641 u113 113) u123 123),Z4004⟩,⟨Z1001,(R u37 Z1879 37),(R u120 Z2907 120),Z4124⟩⟩,⟨⟨Z141,Z1213,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3372⟩,⟨Z512,Z1507,(R u79 Z2427 79),Z3755⟩,⟨(R u78 Z817 78),Z1659,(R u120 Z2674 120),Z4026⟩,⟨Z1037,(R u37 Z1907 37),(R u122 (R u121 Z2979 121) 122),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1076,(R u37 Z1970 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z291 78),Z1288,(R u101 Z2311 101),Z3517⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1545 78),Z2483,Z3900⟩,⟨Z906,(R u36 Z1771 36),(R Z2776 u56 56),Z4066⟩⟩,⟨⟨(R u65 Z63 65),Z1129,Z2020,(R u120 Z3292 120)⟩,⟨(R Z376 u136 136),(R u91 (R Z1388 u89 89) 91),(R u78 Z2371 78),Z3602⟩,⟨(R u79 Z757 79),(R u91 Z1586 91),(R (R Z2567 u58 58) u178 178),Z3984⟩,⟨(R u91 Z967 91),(R u36 Z1822 36),(R u120 Z2837 120),Z4089⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1169 85),(R u57 Z2080 57),(R u120 Z3310 120)⟩,⟨(R (R Z455 u89 89) u105 105),(R u21 Z1452 21),(R u79 Z2412 79),Z3668⟩,⟨Z777,(R (R Z1627 u28 28) u160 160),(R (R Z2646 u113 113) u123 123),Z4011⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),(R u120 Z2911 120),Z4128⟩⟩,⟨⟨(R u12 Z155 12),(R u120 Z1218 120),(R (R Z2217 u105 105) u123 123),Z3428⟩,⟨(R u91 (R u79 Z550 79) 91),Z1518,Z2439,Z3774⟩,⟨Z830,(R u37 (R u1 Z1678 1) 37),(R u120 Z2680 120),Z4031⟩,⟨Z1041,(R u37 Z1913 37),(R u122 Z3092 122),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1081 21),(R u101 Z1985 101),Z3226⟩,⟨(R u79 Z331 79),Z1305,Z2332,Z3524⟩,⟨(R u78 Z654 78),Z1557,Z2487,Z3908⟩,⟨Z923,Z1782,(R u120 Z2792 120),Z4072⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1140 21),(R u120 Z2045 120),Z3296⟩,⟨Z403,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2383,Z3610⟩,⟨(R u79 Z764 79),(R u91 (R u79 Z1591 79) 91),Z2607,Z3990⟩,⟨Z972,(R u36 Z1834 36),(R u120 Z2841 120),Z4093⟩⟩,⟨⟨(R u65 Z117 65),Z1188,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3319⟩,⟨(R u42 Z469 42),(R Z1470 u157 157),Z2416,Z3694⟩,⟨Z797,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2651,Z4015⟩,⟨Z1022,(R u101 Z1894 101),(R u57 Z2926 57),Z4133⟩⟩,⟨⟨(R u36 Z160 36),Z1222,(R (R Z2222 u105 105) u123 123),Z3475⟩,⟨(R u79 Z556 79),Z1527,(R (R Z2457 u44 44) u176 176),Z3816⟩,⟨(R u21 (R u1 Z849 1) 21),(R u42 (R u36 Z1723 36) 42),(R u120 Z2691 120),Z4036⟩,⟨(R u21 Z1049 21),(R u101 Z1934 101),(R u57 Z3111 57),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4159,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1060 85),(R u101 Z1941 101),Z3166⟩,⟨(R (R Z191 u76 76) u100 100),(R u120 Z1227 120),Z2276,Z3496⟩,⟨(R u12 Z570 12),Z1537,Z2469,Z3823⟩,⟨Z896,(R u42 Z1729 42),(R u37 (R u21 Z2719 21) 37),Z4043⟩⟩,⟨⟨Z35,(R u85 Z1104 85),(R u101 Z1996 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z349 u69 69),(R u122 Z1327 122),(R u42 Z2346 42),Z3553⟩,⟨(R u78 Z717 78),(R (R Z1578 u15 15) u27 27),Z2548,Z3913⟩,⟨Z930,Z1810,Z2804,Z4078⟩⟩,⟨⟨Z88,(R u85 Z1156 85),(R u120 Z2053 120),(R u120 Z3301 120)⟩,⟨(R u1 Z414 1),(R u91 Z1427 91),Z2394,Z3645⟩,⟨(R u79 Z770 79),(R u91 (R u79 Z1598 79) 91),(R (R Z2619 u59 59) u179 179),Z4000⟩,⟨Z989,(R u37 Z1873 37),(R u120 Z2896 120),Z4100⟩⟩,⟨⟨(R u65 Z129 65),Z1199,Z2188,Z3326⟩,⟨(R u78 Z491 78),Z1500,(R u79 Z2424 79),Z3749⟩,⟨(R u79 Z811 79),Z1656,Z2662,Z4021⟩,⟨Z1032,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2974 121) 122),Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4166,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1068 85),(R u37 Z1960 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z287 78),(R u57 Z1245 57),(R u37 Z2290 37),Z3503⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1541,Z2476,Z3866⟩,⟨Z901,(R (R Z1762 u100 100) u106 106),Z2753,Z4048⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1111 85),Z2011,(R Z3261 u125 125)⟩,⟨Z373,(R u91 Z1373 91),(R u78 Z2365 78),Z3560⟩,⟨(R u78 Z721 78),Z1583,(R (R Z2562 u58 58) u178 178),Z3981⟩,⟨Z946,(R Z1815 u100 100),(R Z2827 u56 56),Z4086⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1166 85),(R u57 (R u42 Z2070 42) 57),(R u120 Z3307 120)⟩,⟨(R u65 Z434 65),(R Z1446 u76 76),(R Z2408 u15 15),Z3663⟩,⟨(R u79 Z774 79),Z1609,(R (R Z2642 u113 113) u123 123),Z4006⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1880 37),(R u120 Z2908 120),Z4125⟩⟩,⟨⟨(R u12 Z149 12),(R u120 Z1215 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3385⟩,⟨(R u12 Z516 12),Z1511,(R u79 Z2428 79),Z3756⟩,⟨(R u78 Z818 78),(R u37 (R u1 Z1666 1) 37),Z2675,Z4027⟩,⟨Z1038,(R u37 Z1908 37),(R u122 (R u121 Z2981 121) 122),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1077 21),(R u37 Z1971 37),(R Z3208 u125 125)⟩,⟨(R u78 Z293 78),Z1293,(R (R Z2325 u105 105) u125 125),Z3519⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1546 78),Z2484,Z3901⟩,⟨Z908,(R u36 Z1773 36),(R Z2777 u56 56),Z4069⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1130 21),(R u36 Z2022 36),Z3293⟩,⟨Z395,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u78 Z2375 78),Z3604⟩,⟨(R u79 Z761 79),(R u79 Z1587 79),(R Z2590 u113 113),Z3987⟩,⟨Z968,(R u36 Z1825 36),(R u120 Z2838 120),Z4090⟩⟩,⟨⟨(R u1 Z104 1),Z1180,(R u42 Z2124 42),Z3313⟩,⟨Z459,(R u21 Z1456 21),Z2413,Z3670⟩,⟨(R u12 Z794 12),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2647,Z4012⟩,⟨Z1016,(R u101 Z1889 101),(R u57 Z2923 57),Z4130⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1219,(R Z2218 u105 105),Z3430⟩,⟨(R u79 Z551 79),(R Z1521 u14 14),Z2444,Z3810⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),Z2682,Z4032⟩,⟨(R u21 Z1044 21),(R u37 Z1914 37),(R u122 Z3094 122),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1082 21),(R u101 Z1986 101),Z3231⟩,⟨(R u79 Z334 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u42 Z2335 42),Z3525⟩,⟨(R u79 Z660 79),Z1562,(R u57 Z2490 57),Z3909⟩,⟨Z924,Z1785,(R u120 Z2793 120),Z4073⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1141 21),Z2046,Z3297⟩,⟨Z404,(R u91 Z1421 91),Z2385,Z3611⟩,⟨(R u79 Z765 79),(R u91 Z1592 91),Z2613,Z3991⟩,⟨(R u91 Z979 91),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2852,Z4094⟩⟩,⟨⟨(R u65 Z118 65),Z1190,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3321⟩,⟨(R u12 Z473 12),(R u85 Z1475 85),(R u79 Z2417 79),Z3696⟩,⟨(R (R Z801 u14 14) u15 15),Z1645,(R u36 Z2655 36),Z4016⟩,⟨Z1023,(R u101 Z1895 101),(R u57 Z2927 57),Z4134⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u120 Z1223 120),Z2255,Z3488⟩,⟨(R u91 (R u79 Z557 79) 91),(R u78 Z1529 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3817⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1724 36),(R Z2697 u100 100),Z4037⟩,⟨(R u21 Z1050 21),(R u101 Z1936 101),(R u57 Z3112 57),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4160,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1061 85),Z1957,Z3168⟩,⟨(R (R Z272 u5 5) u14 14),(R u120 Z1228 120),(R u37 Z2278 37),Z3498⟩,⟨(R u12 Z576 12),(R u78 Z1538 78),Z2472,Z3824⟩,⟨Z897,(R u42 Z1732 42),(R u37 (R u21 Z2720 21) 37),Z4044⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1106 85),(R u101 Z1997 101),(R (R Z3258 u123 123) u125 125)⟩,⟨Z353,Z1328,(R Z2353 u14 14),Z3555⟩,⟨(R u78 Z718 78),(R (R Z1579 u15 15) u27 27),Z2551,Z3915⟩,⟨Z932,Z1811,Z2806,Z4083⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1157 85),(R u120 Z2057 120),(R u120 Z3304 120)⟩,⟨(R u1 Z417 1),(R u91 Z1429 91),Z2399,Z3649⟩,⟨(R u79 Z771 79),(R u79 Z1599 79),Z2630,Z4001⟩,⟨Z990,(R u37 Z1874 37),(R u120 Z2903 120),Z4101⟩⟩,⟨⟨(R u65 Z130 65),(R Z1205 u56 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u78 Z502 78),Z1501,Z2425,Z3752⟩,⟨(R u79 Z812 79),Z1657,(R u36 Z2663 36),Z4024⟩,⟨Z1033,Z1905,(R u122 (R u121 Z2976 121) 122),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4167,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1073 85),(R u37 Z1961 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z288 78),(R u57 Z1254 57),(R Z2299 u173 173),Z3505⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u78 Z1542 78),Z2478,Z3868⟩,⟨Z903,Z1765,Z2770,Z4049⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1112 85),(R u36 Z2016 36),(R Z3262 u123 123)⟩,⟨(R Z374 u136 136),(R u91 Z1375 91),Z2369,Z3598⟩,⟨(R u78 Z723 78),(R u91 Z1584 91),(R (R Z2563 u58 58) u178 178),Z3982⟩,⟨(R Z957 u27 27),(R u36 Z1819 36),(R Z2829 u56 56),Z4087⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1167 85),(R u57 (R u42 Z2074 42) 57),(R u120 Z3308 120)⟩,⟨(R u65 Z437 65),Z1447,Z2409,Z3665⟩,⟨(R u79 Z775 79),Z1614,(R (R Z2644 u113 113) u123 123),Z4007⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1882 37),(R u120 Z2909 120),Z4126⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1216,Z2201,Z3422⟩,⟨(R u12 Z521 12),Z1513,Z2435,Z3757⟩,⟨(R u78 Z819 78),(R u37 (R u1 Z1672 1) 37),Z2677,Z4028⟩,⟨Z1039,(R u37 Z1910 37),Z3052,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1078 21),(R u37 Z1972 37),Z3211⟩,⟨(R Z296 u69 69),Z1294,Z2329,Z3521⟩,⟨(R u79 (R u78 Z648 78) 79),Z1548,Z2485,Z3903⟩,⟨Z920,(R u36 Z1774 36),(R u120 Z2790 120),Z4070⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1131 21),(R u36 Z2029 36),Z3294⟩,⟨Z400,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z2376 u106 106),Z3608⟩,⟨(R u79 Z762 79),Z1588,Z2594,Z3988⟩,⟨(R u91 Z970 91),(R u36 Z1828 36),(R u120 Z2839 120),Z4091⟩⟩,⟨⟨(R Z113 u131 131),Z1182,(R u42 Z2135 42),Z3317⟩,⟨(R u12 Z462 12),(R u21 Z1458 21),Z2414,Z3689⟩,⟨(R u12 Z795 12),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2649,Z4013⟩,⟨Z1017,(R u101 Z1890 101),(R u57 Z2924 57),Z4131⟩⟩,⟨⟨(R u12 Z158 12),Z1220,(R (R Z2219 u105 105) u123 123),Z3441⟩,⟨(R u91 Z554 91),(R Z1524 u14 14),Z2450,Z3811⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),(R u120 Z2684 120),Z4033⟩,⟨(R u21 Z1046 21),(R u101 Z1932 101),(R Z3103 u123 123),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1083 21),(R u101 Z1987 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z335 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u42 Z2340 42),Z3545⟩,⟨(R u78 Z702 78),(R (R Z1574 u15 15) u27 27),Z2511,Z3910⟩,⟨Z925,Z1791,(R u120 Z2794 120),Z4074⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1142 21),(R u120 Z2047 120),(R u120 Z3298 120)⟩,⟨Z405,(R u91 Z1422 91),Z2387,Z3612⟩,⟨(R u79 Z766 79),(R u79 Z1595 79),(R (R Z2615 u59 59) u179 179),Z3992⟩,⟨(R u91 Z980 91),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2858,Z4097⟩⟩,⟨⟨(R u65 Z126 65),Z1193,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3322⟩,⟨(R u42 (R u12 Z474 12) 42),(R u85 Z1481 85),(R u79 Z2418 79),Z3742⟩,⟨(R u79 (R u78 Z805 78) 79),Z1653,Z2656,Z4017⟩,⟨Z1024,(R u101 Z1896 101),(R u57 Z2928 57),Z4135⟩⟩,⟨⟨Z173,(R u120 Z1224 120),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3491⟩,⟨(R u91 Z558 91),Z1530,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3818⟩,⟨(R u85 (R u65 Z868 65) 85),(R u42 (R u36 Z1726 36) 42),Z2700,Z4040⟩,⟨(R u21 Z1052 21),(R u101 Z1937 101),(R u57 Z3117 57),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4161,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1062 85),Z1958,Z3178⟩,⟨(R u78 Z284 78),Z1229,(R u37 Z2284 37),Z3500⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1539,Z2473,Z3825⟩,⟨Z898,Z1757,(R u101 (R u85 Z2736 85) 101),Z4045⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1107 85),(R u101 Z1999 101),(R (R Z3259 u123 123) u125 125)⟩,⟨Z371,(R Z1335 u89 89),Z2358,Z3557⟩,⟨(R u78 Z719 78),(R u91 Z1580 91),Z2557,Z3916⟩,⟨Z936,(R Z1813 u100 100),Z2823,Z4084⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1158 85),(R Z2059 u100 100),(R u120 Z3305 120)⟩,⟨(R u1 Z420 1),Z1431,(R Z2404 u15 15),Z3651⟩,⟨(R u79 Z772 79),Z1606,Z2639,Z4002⟩,⟨Z992,(R u37 Z1875 37),(R u120 Z2906 120),Z4102⟩⟩,⟨⟨Z139,(R Z1206 u56 56),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨(R (R Z509 u76 76) u106 106),Z1504,(R u79 Z2426 79),Z3754⟩,⟨(R u79 Z813 79),Z1658,(R u36 Z2667 36),Z4025⟩,⟨Z1036,(R u37 Z1906 37),(R u122 (R u121 Z2977 121) 122),Z4141⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u78 Z290 78),(R Z1256 u27 27),(R u101 Z2304 101),Z3506⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1543 78),Z2482,Z3899⟩,⟨Z904,(R u36 Z1770 36),Z2771,Z4065⟩⟩,⟨⟨(R u1 Z45 1),Z1128,(R u36 Z2018 36),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z375 u136 136),(R u91 Z1384 91),(R u78 Z2370 78),Z3601⟩,⟨(R u79 Z756 79),(R u91 (R u79 Z1585 79) 91),(R (R Z2565 u58 58) u178 178),Z3983⟩,⟨(R Z962 u27 27),(R u36 Z1821 36),(R Z2830 u56 56),Z4088⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),(R u57 Z2076 57),Z3309⟩,⟨(R u65 Z443 65),(R u21 Z1449 21),Z2411,Z3666⟩,⟨(R u79 Z776 79),Z1620,(R Z2645 u123 123),Z4008⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1885 37),(R u120 Z2910 120),Z4127⟩⟩,⟨⟨(R u36 Z151 36),(R u120 Z1217 120),Z2205,Z3427⟩,⟨(R (R Z538 u15 15) u27 27),Z1515,Z2437,Z3773⟩,⟨Z823,(R u37 (R u1 Z1677 1) 37),(R u120 Z2678 120),Z4029⟩,⟨Z1040,(R u37 Z1911 37),(R u122 Z3090 122),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1080 21),(R u37 Z1974 37),Z3225⟩,⟨(R (R Z326 u5 5) u15 15),Z1296,(R u42 Z2330 42),Z3522⟩,⟨(R u78 Z651 78),Z1553,Z2486,Z3905⟩,⟨Z922,(R u36 Z1775 36),(R u120 Z2791 120),Z4071⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1133 21),(R Z2035 u56 56),(R u120 Z3295 120)⟩,⟨Z401,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2382,Z3609⟩,⟨(R u79 Z763 79),(R u79 Z1589 79),Z2606,Z3989⟩,⟨(R u91 Z971 91),(R u36 Z1831 36),(R u120 Z2840 120),Z4092⟩⟩,⟨⟨(R u65 Z116 65),Z1187,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3318⟩,⟨(R u42 (R u12 Z463 12) 42),(R u21 Z1464 21),(R u79 Z2415 79),Z3690⟩,⟨(R u12 Z796 12),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u36 Z2650 36),Z4014⟩,⟨Z1020,(R u101 Z1892 101),(R u57 Z2925 57),Z4132⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u120 Z1221 120),(R (R Z2220 u105 105) u123 123),Z3470⟩,⟨(R u91 (R u79 Z555 79) 91),(R Z1525 u14 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3813⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,(R u120 Z2686 120),Z4035⟩,⟨(R u21 Z1048 21),(R u101 Z1933 101),(R u57 Z3106 57),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1085 21),(R u101 Z1988 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z344 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u42 Z2341 42),Z3546⟩,⟨(R u78 Z705 78),(R Z1575 u27 27),Z2541,Z3911⟩,⟨Z926,Z1808,(R u120 Z2795 120),Z4076⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1144 21),(R u120 Z2051 120),(R u120 Z3299 120)⟩,⟨Z406,(R u91 Z1424 91),Z2388,Z3613⟩,⟨(R u79 Z767 79),(R u91 (R u79 Z1596 79) 91),(R (R Z2616 u59 59) u179 179),Z3997⟩,⟨(R u91 Z982 91),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2889 120),Z4098⟩⟩,⟨⟨(R u65 Z127 65),Z1194,Z2170,Z3323⟩,⟨(R u42 (R u12 Z475 12) 42),(R u85 Z1487 85),Z2420,Z3746⟩,⟨(R u79 (R u78 Z806 78) 79),Z1654,(R u36 Z2657 36),Z4019⟩,⟨Z1026,(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4136⟩⟩,⟨⟨Z179,Z1225,(R (R (R Z2273 u76 76) u100 100) u106 106),Z3493⟩,⟨(R u12 Z566 12),(R u78 Z1532 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3820⟩,⟨Z883,(R u42 (R u36 Z1727 36) 42),(R u37 (R u21 Z2710 21) 37),Z4041⟩,⟨(R u21 Z1057 21),(R u101 Z1938 101),(R u57 Z3118 57),Z4157⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
