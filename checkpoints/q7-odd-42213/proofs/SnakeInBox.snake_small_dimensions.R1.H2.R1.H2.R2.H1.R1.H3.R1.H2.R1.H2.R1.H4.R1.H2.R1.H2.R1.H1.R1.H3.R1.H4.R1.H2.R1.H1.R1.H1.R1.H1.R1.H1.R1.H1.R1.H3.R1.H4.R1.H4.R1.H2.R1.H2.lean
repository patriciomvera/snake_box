import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s2676027 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201423896) (lf 57349) (lf 57349)) (lf 15503581351) (lf 127008023109831) (lf 60480052314150)) (node (node (lf 84122371432581) (lf 14362894422) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 7449862223) (lf 15906513073)) (node (lf 14295408787) (lf 828761849185206420) (lf 52232641372183) (lf 3318163)) (node (lf 53328528744465) (lf 4362592303) (lf 1826911) (lf 3342663))) (node (node (node (lf 1597587) (lf 14362632278) (lf 1597587) (lf 1597587)) (lf 128104984289447) (lf 15638143185) (lf 15638257833)) (node (node (lf 13758734477) (lf 126458065109076) (lf 13758734477) (lf 13758734477)) (lf 35737416622121) (lf 1513262256791076940) (lf 2023635)) (node (lf 1253401) (lf 16711622837) (lf 15101272279) (lf 3293467)) (node (lf 15100813465) (lf 292768064666468384) (lf 1008928926708973774) (lf 3211615))) (node (node (node (lf 13221666949) (lf 116559507521576) (lf 13221666949) (lf 13221666949)) (lf 876603) (lf 1695949) (lf 909419)) (node (node (lf 6493974569610265067656) (lf 15301697636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686313) (lf 15101206673) (lf 141303956299961)) (node (lf 7969822190145161560200) (lf 4228358203) (lf 9150593986187843240088) (lf 3244331)) (node (lf 29140078370853) (lf 811075) (lf 9445746397716005126304) (lf 3342703))) (node (node (node (lf 891803995215036551) (lf 12080472116) (lf 891803995215036551) (lf 891803995215036551)) (lf 7315234853) (lf 7315628109) (lf 7449927727)) (node (lf 945853788618653843) (lf 1466515) (lf 51132995625029) (lf 901214)) (node (lf 990895282853200012) (lf 4094124085) (lf 53332555817045) (lf 3211583)) (node (lf 125906229502117) (lf 15369543813) (lf 59380406452260) (lf 126453501706256)))) (node (node (node (node (lf 155655) (lf 11275624488) (lf 155655) (lf 155655)) (lf 26940786663461) (lf 8486466157489704943750) (lf 131407143297191)) (node (node (lf 11342520453) (lf 15302418532) (lf 11342520453) (lf 11342520453)) (lf 7449600047) (lf 14966989007) (lf 1153052362330144976)) (node (lf 14295441557) (lf 12819308711) (lf 51682885550102) (lf 3326217)) (node (lf 1319065) (lf 12953575599) (lf 6510338135) (lf 3260747))) (node (node (node (lf 2483101701) (lf 15302156388) (lf 2483101701) (lf 2483101701)) (lf 6789194545579406164104) (lf 972891882010476680) (lf 16712016101)) (node (node (lf 11745239183) (lf 123159664394326) (lf 11745239183) (lf 11745239183)) (lf 26941055115281) (lf 14027448465) (lf 2056371)) (node (lf 18143619751945) (lf 12416524441) (lf 14564384921) (lf 3227941)) (node (lf 123705863905425) (lf 141300197728441) (lf 53332622934096) (lf 3228003))) (node (node (node (lf 1543577607) (lf 126455112319016) (lf 1543577607) (lf 1543577607)) (lf 1532077) (lf 1695939) (lf 1925347)) (node (node (lf 7674638256168252850312) (lf 15772467302) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879653521) (lf 5704933395) (lf 1153058410315055288)) (node (lf 1532059) (lf 279256166205636634) (lf 6376087635) (lf 3178801)) (node (lf 55528088969221) (lf 1859779) (lf 6913040483) (lf 83572547584016))) (node (node (node (lf 22541666164743) (lf 13087801408) (lf 22541666164743) (lf 22541666164743)) (lf 11879686285) (lf 14832738501) (lf 16040911023)) (node (lf 46732801122323) (lf 33538661834773) (lf 50583239802900) (lf 17249018081)) (node (lf 14966841505) (lf 4094074925) (lf 6510321749) (lf 3326271)) (node (lf 8412490009117514285188) (lf 8412670172895966150788) (lf 1062977070778040484) (lf 10200834072)))) (node (node (node (node (lf 548883) (lf 12886237248) (lf 548883) (lf 548883)) (lf 26391030841380) (lf 14564335815) (lf 9076870068535266164902)) (node (node (lf 11342651529) (lf 1925187) (lf 11342651529) (lf 11342651529)) (lf 12819226791) (lf 16040714439) (lf 1153052362061512880)) (node (lf 12147925125) (lf 1107989974287270054) (lf 1108007568621101266) (lf 3227925)) (node (lf 10805780625) (lf 1564847) (lf 12913153249393756520526) (lf 3211601))) (node (node (node (lf 4630683653) (lf 1925155) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 1044953874766004360) (lf 136904835899561)) (node (node (lf 13892968591) (lf 15772336214) (lf 13892968591) (lf 13892968591)) (lf 11215908654132681342992) (lf 1712333) (lf 1126035161941164210)) (node (lf 17593863929864) (lf 106115288703129) (lf 123709622493337) (lf 3162407)) (node (lf 319523) (lf 9445602264933595545760) (lf 123710025212121) (lf 3195245))) (node (node (node (lf 2617434119) (lf 105565196386356) (lf 2617434119) (lf 2617434119)) (lf 1925295) (lf 1925339) (lf 7315693613)) (node (lf 1812111379) (lf 3959857203) (lf 14430150867) (lf 138004414546106)) (node (lf 14698111123) (lf 12819325083) (lf 16846135515) (lf 3162419)) (node (lf 88255274378863047984037892) (lf 55531042021381) (lf 1876069) (lf 98965710602256))) (node (node (node (lf 9739988966106397196292) (lf 125357211287616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15906218149) (lf 15906480269) (lf 16040960209)) (node (lf 46732801122309) (lf 32988906012692) (lf 119311307530389) (lf 141303889002688)) (node (lf 14966841487) (lf 12685107381) (lf 123709890978005) (lf 3227973)) (node (lf 56628003282983) (lf 12027664488512300269574) (lf 1892455) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 1597603) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 14564253833) (lf 15638257893)) (node (node (lf 11611021453) (lf 16644595832) (lf 11611021453) (lf 11611021453)) (lf 16040583343) (lf 8781650092566125265038) (lf 679987)) (node (lf 47830433718291) (lf 135252682358950) (lf 123709622509781) (lf 3227927)) (node (lf 15100813457) (lf 35738356162593) (lf 15101321431) (lf 3277139))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 876589) (lf 745551) (lf 1908905)) (node (node (lf 2951623176328392572936) (lf 15033262176) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12953460911) (lf 14027432081) (lf 16577781975)) (node (lf 972865490711117960) (lf 136902151184537) (lf 16711950553) (lf 3309863)) (node (lf 1368227) (lf 1597507) (lf 123709890961569) (lf 3211631))) (node (node (node (lf 13355786375) (lf 117659824472116) (lf 13355786375) (lf 13355786375)) (lf 3288703013) (lf 6241787981) (lf 15906480301)) (node (lf 5570224147) (lf 1482931) (lf 14430134419) (lf 753724)) (node (lf 14832607373) (lf 9224227824150620029082) (lf 14698569883) (lf 3326259)) (node (lf 99517145063557) (lf 15369609413) (lf 59930162274341) (lf 116557896908816))) (node (node (node (lf 9731907719) (lf 136352327729216) (lf 9731907719) (lf 9731907719)) (lf 8707709976289488437388) (lf 6376005711) (lf 17248919785)) (node (lf 10268876947) (lf 101716973625493) (lf 990909030104334484) (lf 3227907)) (node (lf 999903581619568782) (lf 12685058221) (lf 15101305045) (lf 3162439)) (node (lf 11745435815) (lf 13893165191) (lf 61029808136231) (lf 117657945423896))))) (node (node (node (node (node (lf 155653) (lf 15771828248) (lf 155653) (lf 155653)) (lf 15503515783) (lf 118211393151111) (lf 495452590436827174)) (node (node (lf 9731907717) (lf 15033172035) (lf 9731907717) (lf 9731907717)) (lf 4228243495) (lf 7449731087) (lf 17248886961)) (node (lf 117110136283283) (lf 846776247694688404) (lf 51682885648454) (lf 3326211)) (node (lf 53330676293657) (lf 1432179870104240174) (lf 53332690034775) (lf 3162443))) (node (node (node (lf 873787397950718084) (lf 15033172003) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121808009) (lf 14564335753) (lf 16712016103)) (node (node (lf 918828891648401540) (lf 14227955796) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941189333009) (lf 1513254010252525584) (lf 2023603)) (node (lf 18143619768341) (lf 12953526441) (lf 136904298930391) (lf 3326235)) (node (lf 12953329809) (lf 35738289045536) (lf 1843297) (lf 3293535))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 1679555) (lf 876643)) (node (node (lf 7674566190327676371080) (lf 15772450916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953460909) (lf 1728595) (lf 141303956054201)) (node (lf 155035032051730) (lf 4094124083) (lf 1794139) (lf 3260715)) (node (lf 55528357437477) (lf 1614019) (lf 9445746397715736690848) (lf 3252619))) (node (node (node (lf 1122313) (lf 15772057652) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 14027432133) (lf 7449731119)) (node (lf 1220629) (lf 12550824083) (lf 51132995624981) (lf 901182)) (node (lf 990895282450497676) (lf 35738221977645) (lf 6510321755) (lf 3244351)) (node (lf 125905692565637) (lf 125908377247941) (lf 128108474179749) (lf 9664552976)))) (node (node (node (node (lf 286727) (lf 12080021539) (lf 286727) (lf 286727)) (lf 22542605918217) (lf 14564253893) (lf 9076870068535266394310)) (node (node (lf 92919001391241) (lf 15435874371) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 16040730831) (lf 1153052362330144944)) (node (lf 99516071190661) (lf 16577454265) (lf 119311441748167) (lf 3260685)) (node (lf 1319057) (lf 1581247) (lf 6510338127) (lf 3293515))) (node (node (node (lf 4630585349) (lf 15435874339) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123428) (lf 1044949476048404616) (lf 1908965)) (node (node (lf 13892722831) (lf 125358687682646) (lf 13892722831) (lf 13892722831)) (lf 35737416605713) (lf 15101206735) (lf 1859795)) (node (lf 17593863946260) (lf 16711622825) (lf 136903762043033) (lf 3260709)) (node (lf 123708011454617) (lf 141300197728433) (lf 53332622934048) (lf 3309923))) (node (node (node (lf 2617319431) (lf 11275165736) (lf 2617319431) (lf 2617319431)) (lf 1925293) (lf 1794255) (lf 2056427)) (node (node (lf 7674638256168252833928) (lf 136354877866086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 6107619411) (lf 1121531562716496056)) (node (lf 1794203) (lf 12819341499) (lf 423388948615282714) (lf 3211569)) (node (lf 55528894341157) (lf 1613893) (lf 106993846205060452603936802) (lf 9663963152))) (node (node (node (lf 13745036271621) (lf 116561118134336) (lf 13745036271621) (lf 13745036271621)) (lf 15906250925) (lf 15906480325) (lf 16040714415)) (node (lf 29138736029701) (lf 29140480991253) (lf 46734747664404) (lf 17249018049)) (node (lf 12819062927) (lf 11658630518499585720364) (lf 6510321741) (lf 3350935)) (node (lf 8412526037914533249156) (lf 1630279) (lf 1044961022799544484) (lf 10939990040)))) (node (node (node (node (lf 9518817198302440767492) (lf 548899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542538801160) (lf 15638077639) (lf 9076870067985174806694)) (node (node (lf 6198790635083801870468) (lf 1597547) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745419407) (lf 13893165199) (lf 1153051262549885104)) (node (lf 14295408773) (lf 135252682408114) (lf 1108004270019068102) (lf 3277077)) (node (lf 12953329817) (lf 1581121) (lf 123710025195735) (lf 3244369))) (node (node (node (lf 4630814725) (lf 1335403) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 647245) (lf 15638241449)) (node (node (lf 927837190414786694) (lf 136353804124246) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783081) (lf 14027432081) (lf 16712130791)) (node (lf 101715094446217) (lf 101716973658265) (lf 16711885013) (lf 3211559)) (node (lf 417827) (lf 9445602264933595480224) (lf 141302345490649) (lf 3309933))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 4764917767) (lf 4764917767)) (lf 1925307) (lf 1053962173398220994) (lf 13429720636300764741676)) (node (lf 3422724115) (lf 3557187603) (lf 14698586323) (lf 7315628093)) (node (lf 10403094669) (lf 16845889723) (lf 14832853147) (lf 3227955)) (node (lf 88255274414894044026257412) (lf 11953868503918561476612) (lf 59930162520133) (lf 105562780467216))) (node (node (node (lf 9740061023700435124228) (lf 126456722931776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12684992653) (lf 8707854109071898083468) (lf 17248936169)) (node (lf 10182836929063844724740) (lf 29140413874196) (lf 990910679573217476) (lf 3162371)) (node (lf 104464343318670) (lf 106115557138605) (lf 15101305051) (lf 3260741)) (node (lf 56627600613383) (lf 12027736546106338197510) (lf 61029808365639) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 14227767331) (lf 1335431) (lf 1335431)) (lf 101716168335525) (lf 14564335813) (lf 128108608659625)) (node (node (lf 13758505101) (lf 117661971955796) (lf 13758505101) (lf 13758505101)) (lf 16040452239) (lf 1712209) (lf 6577340466)) (node (lf 47830433718279) (lf 12953526453) (lf 14564384981) (lf 3277079)) (node (lf 15101075617) (lf 35738221944865) (lf 15101321423) (lf 3178845))) (node (node (node (lf 13221568645) (lf 105564391079976) (lf 13221568645) (lf 13221568645)) (lf 385059) (lf 876623) (lf 16712016041)) (node (node (lf 97316511015053) (lf 15772418144) (lf 97316511015053) (lf 97316511015053)) (lf 11879702673) (lf 1843409) (lf 2023655)) (node (lf 972878685320454292) (lf 136901614182553) (lf 15101272217) (lf 3326247)) (node (lf 1466531) (lf 565315) (lf 9445746397716005191888) (lf 3244399))) (node (node (node (lf 11208351879) (lf 123157382692916) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 7315529805) (lf 1067481769849749676)) (node (lf 10403094675) (lf 12550840499) (lf 14698569875) (lf 7248511036)) (node (lf 846764701211852940) (lf 1548349) (lf 16846119067) (lf 3178813)) (node (lf 125906229469349) (lf 13758931077) (lf 59380406698052) (lf 117657408552976))) (node (node (node (lf 92919001325703) (lf 14227767363) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 7449747535) (lf 15906709713)) (node (lf 99516071190675) (lf 103915996881045) (lf 990910679573102740) (lf 3252619)) (node (lf 122058542678158) (lf 864795044787683500) (lf 15101305037) (lf 3211591)) (node (lf 11342766215) (lf 15503909063) (lf 60480052543558) (lf 123155503644696))))) (node (node (node (node (node (lf 286725) (lf 136349643374616) (lf 286725) (lf 286725)) (lf 8486285992611741450374) (lf 127007486173319) (lf 128108608413863)) (node (node (lf 92919001325701) (lf 15033983072) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 4058707078566841466894) (lf 15638077617)) (node (lf 10268876933) (lf 846777897163456660) (lf 51682885648406) (lf 3350935)) (node (lf 53330676293649) (lf 12953575611) (lf 6510338139) (lf 3195211))) (node (node (node (lf 1089541) (lf 15033720928) (lf 1089541) (lf 1089541)) (lf 101716168319113) (lf 15638143113) (lf 136904835915945)) (node (node (lf 1216014783430647814) (lf 15772319828) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 35737416622097) (lf 15101206735) (lf 2056419)) (node (lf 13745439023113) (lf 12953526425) (lf 123709622509721) (lf 3326241)) (node (lf 15100813457) (lf 35738154827808) (lf 53332690051153) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 123156577386536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 1794253) (lf 1941739)) (node (node (lf 7674638247921714299016) (lf 136354743648356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686289) (lf 5839167571) (lf 1153058410315186392)) (node (lf 155037179535378) (lf 4094124059) (lf 6376104027) (lf 3309867)) (node (lf 29139809902597) (lf 1630403) (lf 9445746396616225063072) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 136351522422836) (lf 13745036271623) (lf 13745036271623)) (lf 11879686309) (lf 14832771277) (lf 13503516619794991923246)) (node (lf 29138736029715) (lf 1482805) (lf 51132995510293) (lf 770110)) (node (lf 990895282853150860) (lf 4362575925) (lf 6241869909) (lf 3277119)) (node (lf 125906229436549) (lf 125907840311429) (lf 130307497435301) (lf 15771762704)))) (node (node (node (node (lf 548871) (lf 12080930868) (lf 548871) (lf 548871)) (lf 26940786647049) (lf 15637995717) (lf 9076870068535266394278)) (node (node (lf 10268844169) (lf 15436636262) (lf 10268844169) (lf 10268844169)) (lf 12819243183) (lf 14027448463) (lf 1071986469257216176)) (node (lf 117108257235077) (lf 16577454247) (lf 9076798002144061571270) (lf 3293455)) (node (lf 1581217) (lf 12953575599) (lf 6376087639) (lf 3342667))) (node (node (node (lf 1409392645) (lf 15436374118) (lf 1409392645) (lf 1409392645)) (lf 8560118005452542083208) (lf 1044953874094915720) (lf 15638241449)) (node (node (lf 11745222791) (lf 126458199326806) (lf 11745222791) (lf 11745222791)) (lf 35737416572945) (lf 14027448465) (lf 1859763)) (node (lf 13745371906056) (lf 16711622809) (lf 15101272277) (lf 3309861)) (node (lf 1335331) (lf 141300197695665) (lf 53332622835744) (lf 3342691))) (node (node (node (lf 4764803079) (lf 15771959336) (lf 4764803079) (lf 4764803079)) (lf 1433763) (lf 1925327) (lf 1941613)) (node (node (lf 1204243) (lf 16643981419) (lf 1204243) (lf 1204243)) (lf 7084346957107568115856) (lf 5839151123) (lf 1153058409375531192)) (node (lf 14698111123) (lf 12685107355) (lf 14967087323) (lf 3260721)) (node (lf 55528894275589) (lf 55531042086981) (lf 15504023779) (lf 10939924496))) (node (node (node (lf 22541666164741) (lf 117660629778496) (lf 22541666164741) (lf 22541666164741)) (lf 12684992677) (lf 13758931085) (lf 1076488969238724782)) (node (lf 46730922074117) (lf 33538661720085) (lf 50583239688212) (lf 141303956119745)) (node (lf 14966546575) (lf 106115557187765) (lf 6241820749) (lf 3178821)) (node (lf 1368103) (lf 56630687948871) (lf 1062975421309026468) (lf 92369177608216)))) (node (node (node (node (lf 1106053) (lf 1597475) (lf 1106053) (lf 1106053)) (lf 26391030841352) (lf 14027382921) (lf 15638257893)) (node (node (lf 1207006484530044932) (lf 1925315) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 16040452263) (lf 14966972559) (lf 811091)) (node (lf 14295670933) (lf 135252279705766) (lf 1108007568621101254) (lf 3293461)) (node (lf 15100813465) (lf 35738356260913) (lf 15101321435) (lf 3293521))) (node (node (node (lf 9463472261) (lf 1925283) (lf 9463472261) (lf 9463472261)) (lf 368675) (lf 630851) (lf 2040041)) (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 15101206733) (lf 16712130775)) (node (lf 119309428007049) (lf 136901614280873) (lf 14564368537) (lf 3227943)) (node (lf 811043) (lf 9445602264933327044768) (lf 141302345490593) (lf 3342701))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 1053944579064430754) (lf 1679437) (lf 15906676941)) (node (lf 5570207763) (lf 3959840787) (lf 14295916691) (lf 884828)) (node (lf 12684845197) (lf 12550824091) (lf 16846151899) (lf 3277107)) (node (lf 99517413531813) (lf 11953940561512599404548) (lf 59930162520101) (lf 9664225296))) (node (node (node (lf 84122371432583) (lf 12885778496) (lf 84122371432583) (lf 84122371432583)) (lf 15906349229) (lf 1695823) (lf 17248936145)) (node (lf 10182981044251920580612) (lf 32988905898004) (lf 990910679573217428) (lf 3187075)) (node (lf 122056529363086) (lf 12953559221) (lf 14832853205) (lf 3293509)) (node (lf 10846892702916925472774) (lf 14430101703) (lf 61029808365607) (lf 13087473688)))) (node (node (node (node (lf 1597575) (lf 14228414548) (lf 1597575) (lf 1597575)) (lf 101716705222823) (lf 14027366537) (lf 16712016103)) (node (node (lf 11610988677) (lf 123159530176596) (lf 11610988677) (lf 11610988677)) (lf 8781505959783715618958) (lf 53331750412305) (lf 2056439)) (node (lf 1252013892092182534) (lf 12416622761) (lf 136903762043093) (lf 3293463)) (node (lf 10805780625) (lf 35738289143856) (lf 14967070935) (lf 3293533))) (node (node (node (lf 11074117765) (lf 11274838056) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 745539) (lf 1925227)) (node (node (lf 97316511015049) (lf 136354475212896) (lf 97316511015049) (lf 97316511015049)) (lf 106114751766697) (lf 15101206673) (lf 2023639)) (node (lf 972878684850651272) (lf 9150449853405299277976) (lf 136904298930329) (lf 3162411)) (node (lf 1859747) (lf 581699) (lf 8302034753247350751392) (lf 3285391))) (node (node (node (lf 13355835527) (lf 125356405981236) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 6241755205) (lf 1957999)) (node (lf 14161191059) (lf 12148170899) (lf 8043744303020015894674) (lf 7248511036)) (node (lf 990879889287708812) (lf 35738222026805) (lf 9224371956933029675162) (lf 3244349)) (node (lf 125905424130181) (lf 15369674949) (lf 59380406698020) (lf 123154966773776))) (node (node (node (lf 10268778631) (lf 14228676692) (lf 10268778631) (lf 10268778631)) (lf 3288719399) (lf 6375989319) (lf 15906709681)) (node (lf 117108257235091) (lf 846777897163571364) (lf 1761367) (lf 3260675)) (node (lf 1318945) (lf 1564735) (lf 14832804045) (lf 3227975)) (node (lf 15503532199) (lf 14430036103) (lf 60480052543526) (lf 125354526933016))))) (node (node (node (node (node (lf 548869) (lf 11274616867) (lf 548869) (lf 548869)) (lf 1384489) (lf 127008023044231) (lf 127008828350631)) (node (node (lf 10268778629) (lf 15301640259) (lf 10268778629) (lf 10268778629)) (lf 4228243471) (lf 14027448519) (lf 17248690353)) (node (lf 12147957909) (lf 12416606375) (lf 47834259308566) (lf 3178761)) (node (lf 1297089473536073744) (lf 12953575611) (lf 53332690001999) (lf 3244363))) (node (node (node (lf 1409359877) (lf 15301640227) (lf 1409359877) (lf 1409359877)) (lf 128105521225897) (lf 1044953874766020804) (lf 15638257833)) (node (node (lf 9731956871) (lf 136353669906516) (lf 9731956871) (lf 9731956871)) (lf 35737416605737) (lf 1712335) (lf 2056403)) (node (lf 18143619768329) (lf 16711688377) (lf 16711885015) (lf 3178789)) (node (lf 15101075617) (lf 106115557171377) (lf 53332690051105) (lf 3162467))) (node (node (node (lf 1105927) (lf 125355600674856) (lf 1105927) (lf 1105927)) (lf 1417379) (lf 1925325) (lf 1958123)) (node (node (lf 7674638256168252850316) (lf 15435915366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460905) (lf 6107603027) (lf 1153058410315186360)) (node (lf 1269907) (lf 4228341811) (lf 6241869907) (lf 3326251)) (node (lf 55528894308389) (lf 1728707) (lf 1859683) (lf 3219847))) (node (node (node (lf 22541129293831) (lf 12885450816) (lf 22541129293831) (lf 22541129293831)) (lf 12685025453) (lf 15906513101) (lf 16040911055)) (node (lf 46730922074131) (lf 33538661834789) (lf 50583239802948) (lf 7382745150)) (node (lf 14966595739) (lf 4362575917) (lf 53332555767885) (lf 3309887)) (node (lf 6641602578041397330052) (lf 125908377182341) (lf 1062977070778040516) (lf 136349106503696)))) (node (node (node (node (lf 286739) (lf 12885426211) (lf 286739) (lf 286739)) (lf 216195324652584968) (lf 13356277897) (lf 9076843046387410583718)) (node (node (lf 11342585993) (lf 876611) (lf 11342585993) (lf 11342585993)) (lf 16040468655) (lf 14966972615) (lf 1153052362329948336)) (node (lf 117110136316053) (lf 104465954128038) (lf 999917878962176198) (lf 3178773)) (node (lf 1843361) (lf 1564859) (lf 6376054863) (lf 3178833))) (node (node (node (lf 2483200005) (lf 876579) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 1044953874766020744) (lf 16712016101)) (node (node (lf 13892706439) (lf 14362173526) (lf 13892706439) (lf 13892706439)) (lf 11215841098488869093392) (lf 15101206733) (lf 1728691)) (node (lf 17593863946248) (lf 106115288703145) (lf 136904298930389) (lf 3326245)) (node (lf 303139) (lf 7121298999747529801888) (lf 53332488618016) (lf 3178861))) (node (node (node (lf 1543626759) (lf 136350717116456) (lf 1543626759) (lf 1543626759)) (lf 1532079) (lf 1794243) (lf 7315693645)) (node (node (lf 1543675923) (lf 16644923512) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 102157552558725185994768402) (lf 16846119099)) (node (lf 12550627475) (lf 16845873339) (lf 14832853203) (lf 3326257)) (node (lf 88253503491431971867082756) (lf 46734412128261) (lf 8634112179769926238370) (lf 92368640737296))) (node (node (node (lf 22541666230281) (lf 123158187999296) (lf 22541666230281) (lf 22541666230281)) (lf 11611185293) (lf 15906611405) (lf 17248936173)) (node (lf 46732801155093) (lf 32988906012708) (lf 121510599237843) (lf 17248821441)) (node (lf 14966841499) (lf 12953559227) (lf 12839366271999406669900) (lf 3195205)) (node (lf 25841275035655) (lf 56630687883271) (lf 1062977070777794724) (lf 98966247473176)))) (node (node (node (node (lf 1335429) (lf 1335363) (lf 1335429) (lf 1335429)) (lf 26391030824968) (lf 15638143175) (lf 136904835916005)) (node (node (lf 9731940485) (lf 16643981379) (lf 9731940485) (lf 9731940485)) (lf 12819226767) (lf 16040714383) (lf 811059)) (node (lf 117110136283269) (lf 135252682408102) (lf 1108007568553951430) (lf 3211543)) (node (lf 12953329809) (lf 35738356260897) (lf 123710025162959) (lf 3162451))) (node (node (node (lf 10000343173) (lf 16644333688) (lf 10000343173) (lf 10000343173)) (lf 483373) (lf 745549) (lf 16712016041)) (node (node (lf 44533509398537) (lf 126458870415456) (lf 44533509398537) (lf 44533509398537)) (lf 11879702697) (lf 123709085556881) (lf 2040055)) (node (lf 828750302635262088) (lf 106115288604825) (lf 136903762026649) (lf 3260711)) (node (lf 1351843) (lf 9445602263833815416992) (lf 141302345474265) (lf 3162479))) (node (node (node (lf 11208302727) (lf 116560312827956) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 5436448837) (lf 15906676909)) (node (lf 3422740499) (lf 11289668610479358230546) (lf 14698602707) (lf 884796)) (node (lf 14832607387) (lf 16845856923) (lf 14967070875) (lf 3309875)) (node (lf 125905692598437) (lf 14295867589) (lf 55531981545509) (lf 13087408144))) (node (node (node (lf 92918464454791) (lf 15772155968) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 5436465223) (lf 17248936113)) (node (lf 10182981059645083369476) (lf 103916265447589) (lf 972894631594852500) (lf 3195139)) (node (lf 122058542678170) (lf 12953559213) (lf 123709890928845) (lf 3342661)) (node (lf 10847144907794593103878) (lf 15503843527) (lf 56631493189671) (lf 116558433779736)))) (node (node (node (node (lf 1335443) (lf 14362001443) (lf 1335443) (lf 1335443)) (lf 97318121824393) (lf 14564237449) (lf 1908967)) (node (node (lf 13758472325) (lf 125358553464916) (lf 13758472325) (lf 13758472325)) (lf 1450033) (lf 53331750395921) (lf 2023651)) (node (lf 1252047976952643590) (lf 12416622745) (lf 119311441764505) (lf 3326231)) (node (lf 12953329817) (lf 35738289143840) (lf 14967038159) (lf 3342685))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 876591) (lf 12175328519692063703106) (lf 893035)) (node (node (lf 97317584773257) (lf 126459138850916) (lf 97317584773257) (lf 97317584773257)) (lf 97318390276241) (lf 1712273) (lf 2039929)) (node (lf 972878685320454280) (lf 1531963) (lf 16711884953) (lf 3195179)) (node (lf 1351717) (lf 680003) (lf 9445746397716005191840) (lf 3309935))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 4094009381) (lf 7315497029) (lf 7449927759)) (node (lf 14161240211) (lf 1532083) (lf 1744981) (lf 7449862207)) (node (lf 990895282853200020) (lf 4362575931) (lf 1810525) (lf 3277117)) (node (lf 99517413499013) (lf 14295801989) (lf 55531914428452) (lf 125353990062096))) (node (node (node (lf 11342520455) (lf 14362001475) (lf 11342520455) (lf 11342520455)) (lf 4228259887) (lf 7449731143) (lf 17248919761)) (node (lf 12147925139) (lf 846777897163571348) (lf 52232641470535) (lf 3293443)) (node (lf 35736342700049) (lf 4362592315) (lf 1008927827197329612) (lf 3293511)) (node (lf 11745419399) (lf 15503777927) (lf 56631426072614) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23461f685870a05 0xc3e18786a3062d 0x4440ef83790609 0x234e16c8312862f) (w 0x235608881d90609 0x56a46bc4c50a09 0xbc246cc26d04de 0xcc417f48db81de)) (q (w 0x15ac2d548dd86ea 0xa6e14d80b291bf 0x238635186ad0c19 0x238e2cd859508a5) (w 0x8a472c6990a09 0x13cc27a80410202 0x23a635384f491cf 0x56a475c4c509d1))) (q (q (w 0x1452476c14701fe 0xfd4287c50f0d42 0xf7c27b45158b2e 0x1cde3de873691df) (w 0x20ea478c195027d 0x952479c3330662 0x4fa1c3c387071a 0x17242fd438d8326)) (q (w 0x2194299885691eb 0x23e6299886a91ef 0x14d445348fb90f2 0x14cc3fb48fd8a7e) (w 0x22f247fc8fd100a 0x1fea480c53f0a76 0x240648088050a72 0x240e45e819b10f1)))) (q (q (q (w 0xe32482c7c70f09 0x14d444e4907866e 0x14a445449098a76 0x241c437490b8a76) (w 0x241e09f8195108a 0x21aa486c3fd00c1 0xca441d490f8a6a 0xc8c3f84911864a)) (q (w 0x183a489c9110fda 0xfec289491587f6 0x24662cc8510922f 0x13aa48dc3d709e5) (w 0x14ec437491d898a 0x76c4618254923f 0x143a490c1b703aa 0x1c5c08e492387fa))) (q (q (w 0x249e0c48172924b 0xbfa494c6350d99 0x41c09b492b8d46 0x24be0c48136925b) (w 0x13ea498c2bd04a9 0x67c09b493387ae 0x24de0c48174926b 0x24e631d86b70d95)) (q (w 0x20e2380c7010e39 0x1c764798851066e 0x10fc3a287a50f15 0x7ec18a48f38486) (w 0x24f616e82fe9277 0x1b2a241c4830dc1 0xff4011493f8c76 0x250e1be83129283))))) (q (q (q (q (w 0x1fe44a2c5890b59 0x90c3828746928f 0x252608481388e8f 0xc3a4a5c4d109e9) (w 0x253e1c5894d83f6 0x177a4a8c2e10625 0x62409c49538d2e 0x215c4abc10912ab)) (q (w 0x1c663e1871892b3 0x256e083810910ad 0x25762ba857d08a5 0x20e24afc2d905fd) (w 0x10ba4b0c31f0652 0x1c7a4b1c42d08c6 0x95238fc11d0e0a 0x2264011496584ca))) (q (q (w 0x14fc4594899906e 0xff428949678a52 0x15f408084fa92d3 0x1aec308496b87ae) (w 0xc3a4b6c1fd0c23 0x6ac428496f83f2 0xf144a0497190b6 0x6dc0dc822c9283)) (q (w 0x25d60d0813892e7 0xc524bbc5990a1d 0x13aa4bcc6a10d5e 0x1d14121497b8d32) (w 0x25f6248866c8e8b 0x15724bfc46b0d11 0x5024c0c4db029a 0xc524c1c19f020e)))) (q (q (q (w 0x6e40dd89858d7a 0x18e4163822e930f 0x239e4ae88e69313 0x1ac24aec1c705e9) (w 0x44c27d45518aa2 0x8c2be83d71317 0x239c26984d508a6 0x26362be893291cf)) (q (w 0x10c24c7c08d0271 0x1b5a4c8c49b00c6 0xc843f749938c9a 0x71c1774995865a) (w 0x26660828140932f 0x123c4cdc5570b41 0x17aa4cec17b02e6 0x1b3c358499f87ba))) (q (q (w 0x268e2c485029343 0xf141fb853311cd 0x200c473c05f0372 0x10fc48287b8934b) (w 0x8424d4c665134f 0x62c0bd49ab837e 0x26be3e186f8935b 0x8424d8c0130e82)) (q (w 0x26bc3c349b3838e 0x1e1a4d7c43f0026 0xb6418049b58f86 0x26e60c285ae936f) (w 0x177a4ddc14b0ab9 0x1c1438149bd838e 0x1c1616e80e08e07 0x26fe27386950bb5)))))) (q (q (q (q (q (w 0xbfc1c7826d04a9 0x270616c88d30602 0x1ac24e1c0ff0045 0x13144d149c585be) (w 0x27260418430938f 0x1fdc1fd89c70ff1 0x24f24d2c3eb134a 0xb7c12a493d81fe)) (q (w 0x34606881429397 0x268a0a1c11102c9 0xbca4e6c4c507d6 0x71c2f049cf837e) (w 0x1a44135868893a3 0x274e28e86c484d7 0x9ae344826b0cb5 0xe924eac4110d21))) (q (q (w 0x23e436249d786ca 0x275414f83a491f3 0x181435f88f706ca 0xc8447c81830c12) (w 0x181435986c5064e 0xddc1c348f9934a 0x6344eac3b7076a 0xe1c1b783b093b3)) (q (w 0xfec44d49db84aa 0x181435986c693bb 0x193436a48f991f2 0x4a4f0c5e913bf) (w 0x13a237cc6fb0df2 0x278e2b486fb8d32 0x22aa4f2c56909d1 0xbcc0df81c713c2)))) (q (q (q (w 0x181c30283fb13c6 0xbca4f0c56911d6 0x3bc4f046fb8df6 0x210a4f0c8f9134a) (w 0x3bc47589e107f6 0x269447c81fd0ad2 0x1a44233865a93c3 0x5240bb44678d16)) (q (w 0xfec4e3885893c7 0x2784363832107d6 0x23e630286b311f2 0x1b624f0c4d71341) (w 0x1d1c3e049e786ca 0x27ae326868c93d3 0x270a4f6c45f0da9 0x272c18949c3807e))) (q (q (w 0x13b24e5c1b90402 0xb6417e49ef81c6 0x26c64d8824293e3 0x26da4f9c1e113e1) (w 0x3bc37d49f58642 0x20ec4f3883893ef 0x1d063a0824293f3 0x9523c3c787087d)) (q (w 0xdc412a436d86da 0x27f643b89fb86f2 0xbca4ffc26d05fd 0x26413c4a0181de) (w 0x281619089f09407 0x4a503c32111a5 0xeba379c6f50de6 0x270c17f46f58716))))) (q (q (q (q (w 0xb6419089fb140a 0x3bc47549c38402 0x6cc5004a098ad2 0x1bac4364a0b835e) (w 0x23e44e6856913ce 0xf144e14a0d87f6 0x22c44e1c05f0372 0xfec4e68a0d10b2)) (q (w 0x28361e584e6939b 0x1f1c507c7610705 0x114a508c43f0f0a 0x16242d54a138296) (w 0x21b250bc55f142b 0xdfc4f44a19864e 0x1b8437282890cca 0x286e29986c493d3))) (q (q (w 0x1b2a50ec7c50e4d 0x1acc1908a1f8a66 0xf9c2f54a218c0a 0x28961ba82fe9447) (w 0x22944e14a2781c6 0x5924e1c9cd1442 0x3ac0984a21831a 0x27a423d85ac9453)) (q (w 0x17c437089d7054e 0x21ac0c188a31036 0x7f442085890dd6 0x23e44e18857134a) (w 0x23e64e689dd139a 0x23e24e1c14702bd 0x26406348e791ce 0x277614f89ea939b)))) (q (q (q (w 0x18143598327143d 0xb1406349eb91f2 0x27ac43b88e69457 0x28b61f384fa93d7) (w 0x1ac2517c5891085 0x382518c4d505c2 0xb840808a33828e 0x7f441d4a3589aa)) (q (w 0x28542af898a946f 0x22c4518802307be 0x27ac0c188e70c96 0x269430383c50372) (w 0x1acc29983fb00be 0x4844ca460791f2 0x23e629f86ca91cf 0x9524c5c0810185))) (q (q (w 0x14dc36549a5813a 0x28c60a5815e93d7 0x23e251cc0db02e9 0x181c30286b3065a) (w 0x181e26885108c0b 0x1b2a4f5c32d13d5 0xd543584a3b865a 0x24143d0435586ae)) (q (w 0x25c4c54357887e 0xd361a6837a920b 0x5024c5c2930165 0x14fc19d81418122) (w 0x28fe15683a4947b 0x9521b6c37306d9 0x1b1a1b7c36f06ee 0x124c5094a418642))))))) (q (q (q (q (q (q (w 0xf14471817b02ee 0x290e2cc85bc9427 0x13da522c3cb09f5 0x1a5c2ee4a4789a2) (w 0x14743654a4985e6 0x293605480c89497 0x293e29084bb0851 0x1acc30b85cd0c1d)) (q (w 0x74c50e873c94a3 0x164c2864a1d8486 0x13642894a5389ae 0x17f252bc6bd14ab) (w 0x1f1c3b74a598b92 0x296e02f83148edf 0x297632f866111e5 0x1b2a52fc5cd0c19))) (q (q (w 0xa441024a618c46 0x1abc4bc831314c7 0x299e02b813e94cb 0xc541898a5b14c5) (w 0xae44ed4a638a26 0x17124edc9d50586 0x218c4714a69895e 0xb0c1c348e390aa)) (q (w 0x170a535c3b1076e 0x261c5314a6d8b32 0x12ac2cb85c294c7 0x29c62bd85c494df) (w 0x29ce2c985730b7d 0x1b924ccc0871331 0x41c1824a7586fa 0xa76054829c94ef)))) (q (q (q (w 0xd6253cc2010621 0x14643034a7b8292 0x29fe0a4815e94fb 0x183a4b2c28d12c9) (w 0x43c27b4a8180b2 0x2a1635683009507 0x4a309c6b90c25 0xae41b647038e06)) (q (w 0x2a2602b8314950f 0xdb2545c2030629 0x2a361db83b50712 0x322547c0a902f5) (w 0x7941804a91814e 0x2a5614a83109527 0xb6446982910629 0x2a6635d8a78952f))) (q (q (w 0x10ba54dc6bb11a5 0x27fc1804a9d87fe 0x2a7e1be830e93ff 0xe44187829302f5) (w 0x2a8e01e81649543 0x2702552c5c90bfd 0x1bbc53549c1952e 0x2aa60558498954f)) (q (w 0x2aae25d861f085d 0x2ab602b805b0181 0x2abe0cd83870769 0x2ac632a83d90bcd) (w 0xc3a559c5cd0c15 0x14e44944ab58716 0x2aae1ff8aaa956f 0xf5421f89b50ee1))))) (q (q (q (q (w 0x2a345438a6a936b 0xdcc16183b6950f 0x2a3635285ec86e7 0x2ae601e826f03d1) (w 0x262a14dc4970535 0x6dc55c449780b6 0x1b4632586d09317 0x1022336c6470cd9)) (q (w 0xf242e74409878a 0x13761e384dc8b9f 0x14521f4c3c307d1 0x6e410245158a42) (w 0x196e322865a840b 0x79a0f4c1b703d1 0x6dc0f541e7836e 0x25f6323897c83d7))) (q (q (w 0x274a503c6b7140d 0x1adc52049d38d6a 0x292e35a8a4a9483 0x2ada4b2c1b712c9) (w 0x41c46e4ab78dd2 0x194e31f865291bb 0x7da0fac1b103e9 0x6cc16b41f78362)) (q (w 0x133e1df84ce85af 0xfc21eac3bb07a9 0xef41f943f1877a 0x73e0d781ce87e7) (w 0x19921e9c3bb07a5 0x190c2e546658c82 0x7460d781d08b97 0x260a0e9c1af03a5)))) (q (q (q (w 0x20444fe49838662 0x24160ce890493fb 0x272a49cc32b1271 0x63c50949cb8d76) (w 0x29963508a649427 0x2972241c58f0905 0x1bfc0094a5d8c82 0x1bde37b80128dff)) (q (w 0x90a009c6fd0025 0x1cfc12146fd8e7a 0x90e3a182428e7b 0xb5a39fc75305ad) (w 0x1d5c16b47438eaa 0x1d463a882d68ea7 0x10fa16bc75905ad 0x1e1421f47558f06))) (q (q (w 0x1d663c4843e8eaf 0x10fa3c1c78b087d 0x1e64267443f8f1a 0x133e3cb84ce8f0b) (w 0x172a3c4c7a90b95 0x1eac2e5478b8f5a 0x172e3d385ca8f1b 0x1de2398c7c50e61)) (q (w 0x1f143db47798f8a 0x1bf63e286fc8f2f 0x1d523a8c7c50ea1 0x1f1426747558f8a) (w 0x172e3e285ca899f 0x1bda3ccc7c70f61 0x1f1c39e46f78f8e 0x1d5e3e387568e7b)))))) (q (q (q (q (q (w 0x1ca2388c7c30e21 0x1f0c39a47298f86 0x1dc63e187708e6b 0x1cfa3bec7c30ef9) (w 0x1f0c3c4473f8f86 0x1cae3de872a8f13 0x1c2a3b9c7bd0ee5 0x1ef43a6470b8f7a)) (q (w 0x4e3de80128e9b 0x1d62121c7bd0485 0x1e9438647598f7a 0x1c563d287148e1b) (w 0x1dd2390c7a50e41 0x1e943bf47758f4a 0x1e563d287948eff 0x1e8a3cec7a50f39))) (q (q (w 0x1e9437f47a38f4a 0x1e0e3d287828dff 0x1cba3b4c76b0ed1 0x1dac391472f8ed6) (w 0x1cee3b5873a8e47 0x1c92384c76b0e11 0x1dac3a747258ed6 0xb5e3b582d68e9f)) (q (w 0x8a3b5c8950045 0xf1c01144498892 0xf0e1e18022878f 0x8a3d2c8150045) (w 0xee401147a79126 0xf161e280228773 0x8a1e4c3c90045 0x113c01144438886)))) (q (q (q (w 0x1ea641f8022889f 0x8a3d5c8890045 0x21a401147ad90fa 0x1ede44080228f63) (w 0x8a3dec88d0045 0x221401147c38fea 0x1f1e42a80228f8b 0x114a011c7d70045)) (q (w 0x206422940218042 0x6600c84528faf 0x1f5a00ec01d08a5 0x20d43b54453906a) (w 0x173e0de85ce8ed7 0x1e9a3d2c1ad0f49 0x205c1dc47a79066 0xf260de83c88773))) (q (q (w 0x1e2a3ebc323129d 0x6d43c6478b836a 0x172e0da85ca8f1b 0x1ea23c4c1b50f11) (w 0x20a43d547a99012 0x1eb640e87ac8f57 0x1eda3d8c8110f61 0x20b43de47b79042)) (q (w 0x1f0e3f587c28f7b 0x1f1a3e2c8250f89 0x1f3401147c7901a 0x1f364e5830e8047) (w 0x29223fac6bd14c5 0x19342f64815838e 0x13dc2af86ab0dba 0x254c177481989f6))))) (q (q (q (q (w 0x1f4555483f838e 0xb4c16889b090ab 0xbd417881c510d3 0x27fc01c81e890fb) (w 0x8444c48818602 0x22164678019003a 0x18ac25d83e10861 0x223635d860e9113)) (q (w 0x4343d4489383fa 0x18e4217489581fa 0x117c47948cf8976 0x17742ef863f04ba) (w 0x254e0ec8300929f 0x16aa4e5c1fd0c19 0xf2c27c4a498abe 0x1af4556831494c7))) (q (q (w 0x2aee32e86e29573 0xbf255ec51b09ed 0x1db41e94abf807e 0x2b0e4c581649583) (w 0x131c4d74ac5860a 0x25ec1784ac78992 0x7c40f989b092f7 0x2b2e0f682109593)) (q (w 0x262c10b80630195 0xeba566c207037e 0x16143724acf86fa 0x2b4e07f87ac95a3) (w 0x2b560d881af0421 0xb7456bc4d901c1 0x2b6e07f814715b3 0x2b7608f80130e35)))) (q (q (q (w 0xc4a56fc31b075d 0x1af416c831b0716 0x2b8e2e9869a95c3 0x139a572c17d0de9) (w 0x16142d54ae78ac2 0x175c34d4ae98ac2 0x2bb618d89f095d7 0xb6407181bf0605)) (q (w 0x2bc6009871295df 0x454579c51b09e9 0x2bde351851095eb 0x2b3457cc26503d1) (w 0x16ac2c08af70606 0x13d427b855f07be 0x2bde28d84d1040e 0x221257dc11709e9))) (q (q (w 0x1ec257ec59f0b3a 0x2bfe00c801d0042 0x2c0604b80830195 0x2432548c0791521) (w 0x302486c079014e 0xc4a581c0a70132 0xe2c56f4b058636 0x2c265708870960f)) (q (w 0x1a6a572c31b15c9 0x177441344e189c2 0x27c2585c1af036a 0x221c2ef831b037e) (w 0x1442586c3bb0782 0x16ba587c4d10a36 0x18fc36b4b118ad2 0x1d6e3ad836a9627)))))))) (q (q (q (q (q (q (q (w 0x2bd258ac0e309e9 0xd043714af589a2 0x143a58bc7830e8a 0x2a4444c4b198b3e) (w 0xa043714b1b9602 0xeec2734b1d84fe 0xa043734b1f877e 0x2641c34b2184fe)) (q (w 0x2c9632086e29647 0xc0a593c0e30261 0x1441094b2985b2 0x1b82595c069025e) (w 0x1bf43a44b2d8cca 0x1d543c74b2f8562 0xfec286478f8946 0x1c0c3bb4b318d72))) (q (q (w 0x2cce1dd803107a6 0x2cd616c831b05fd 0xe4414e4b3781c6 0x2ce635e8b0e853b) (w 0x177259dc0310261 0x1cfc3a04b3d8c86 0x1b8a5a0c347167f 0x160459c4b438cca)) (q (w 0x1d3e3a7843e968b 0x96c31f864f0562 0x16142c586d5163a 0xd0c34d4b478db2) (w 0x223c1e08b2f1693 0x2c7412d83bf1026 0x1b525a3c6d9168e 0x6045a34b4b8c7e)))) (q (q (q (w 0x2d2c3c74b4d8306 0x193c2c285af08f2 0x17fc3324b4f8daa 0x1440298b170baa) (w 0x39c08f800b1656 0x2d3c0378131025e 0x1c6c36c825b163a 0x2c7c3c187bf0eb2)) (q (w 0x11e436a864f0b0a 0x1a6a58bcb4b0b5e 0x441e087410e7e 0x2d3c1af83bf1026) (w 0x96c58e8b4b168e 0x407b4b478db2 0x1d64387871b023e 0x219a5a7c0cf0eaa))) (q (q (w 0x4c40978b4f161a 0xb945a3806f055a 0x16142d784791696 0x1b5432786d906b6) (w 0x6bc1094b0d962e 0x96c36e4b178362 0x26fa5a3c6510dbb 0x128a5a7c64f079a)) (q (w 0xd7c36c4b518f2a 0x2d5632786d496a7 0x2c32578caf101ed 0x2b844074b4d969a) (w 0x1b945908341165e 0x16ac0c181810db2 0x2c865a58b47169a 0x29625a3c0530bfd))))) (q (q (q (q (w 0x4c25a6c28104fa 0x17725abc06d01da 0xf345634b598b92 0x2d6e58f84e909da) (w 0x11f45aec4810bf5 0x2cee0368b3a96bf 0x177a5a3c051168d 0x176a5b0c1c90062)) (q (w 0x1d2c1584b638b92 0x10e421b84a296cb 0x117423085e096cf 0x151c06a84ce96d3) (w 0x1af418c40d589c6 0x2bca5b5c2d909c7 0x1ee45a14af389a2 0x190c479875706fe))) (q (q (w 0x2d0e5b485dd16b2 0x1b925b6c6410dc1 0x2bd44354b6f86fe 0x2dce1ba830496e3) (w 0x11842ed4b758636 0x2de625f868c96ef 0x2d1a5bdc3fb0c15 0x12fc2154b7d8b92)) (q (w 0x35406c812c96ff 0x1b5c2ea869b099e 0x1d2459783470682 0x169c15886e516da) (w 0x2c742b185690302 0x127459640d584b2 0x25415880b90b4a 0x1c4c3cb870b0e9a)))) (q (q (q (w 0x3dc0278b7d0e1e 0x4bc09880cf15e2 0x96410681c901aa 0x13e58e856b0ad2) (w 0xdf45b8837515bd 0xa7c0be85a70dca 0x47a04ac5690abe 0x17240fb87390e02)) (q (w 0x33c5788b3b0bbe 0x2c74109812f0262 0x11ec37040d59656 0x2cf208fc58b0b5a) (w 0x96c36b45a58c7e 0x1bc06a470b8ca2 0x47c3aa87490562 0xb9402785a5012a))) (q (q (w 0x2c742b1856b0ad2 0x1d4434d404f8e16 0x133c3aa82410c86 0x4c406780f70e1e) (w 0x25610681c9025e 0x1b4c06ac37f073d 0x2542d28b4311e6 0xb940278183023e)) (q (w 0x2c742b1856b0ad2 0x2bd443d404f8e16 0x134408a8a62812b 0x6d440d85df01ef) (w 0x175434d44cf835e 0x1d3616c8b048bab 0xf0a3cbc0cf15e1 0x172434d4a638086)))))) (q (q (q (q (q (w 0x254267804e95bf 0x13e590855f0ad2 0x13c2b48af5113d 0x2ce444f44cf8abe) (w 0x2c860178212960b 0x2cb607380d909d1 0x1bfc39481d31655 0x2cae5a987450e82)) (q (w 0x209c46082e5165a 0x2cb60c18b57110e 0x2cb409580e71655 0x221c41388c105ca) (w 0x60c5ab82a70542 0x60c2d58581160a 0x1b7612e86dc960b 0x13c2678b051611))) (q (q (w 0x2b5408f88f2809f 0xe041d283a30682 0x133e1d283670746 0x190c45180f70bb5) (w 0x15ac2b186d3099e 0x85a07bc3a50abe 0x3da267c1c900da 0x245a07bc55f012a)) (q (w 0xe8a582c4d10a36 0x15a407b4b098702 0x1443cb40f7809e 0x2b5410a812f0262) (w 0x38c0df8b728f2f 0x157c5708b709657 0x2cee35e874c965b 0x1eb207bc0f71659)))) (q (q (q (w 0x85a596cadb014e 0x32a577c13115de 0x3da591c3af1646 0x60c5b840f78ad2) (w 0x2c0459680c8967b 0x2bd43ec84bf0596 0x45427c4b4380c6 0x2cf25c0c4d116e7)) (q (w 0x3dc2af8b3d95c2 0x2b0e5618b2881ef 0x1f6207bc56901ed 0x6dc5314b8395ea) (w 0x1bc0c58b8294c7 0xb9426780950f2e 0x444596817a970b 0xdf45618b83022a))) (q (q (w 0x1e5c0378b850b02 0x133c04a85ab06b6 0xb945b883a50746 0x25607b804f040e) (w 0x1cf2561c87715fd 0x68c5a14aff8702 0x133c3cb806f0fb2 0x13c57a887b05ca)) (q (w 0x1be43c94095812a 0x1bc5ad84a301ce 0x1b623cbcb1f00d2 0x2d0e5778b2d86b6) (w 0x2d5c5a78b4b0f2e 0x116c4df4b7188f2 0x2dc42d549bf88ae 0x3dc0278ad50b5e))))) (q (q (q (q (w 0x1b5204ac09516e3 0x2b1c5c1c4e70bb2 0x4bc10b821500a2 0x2c7c5ab8b4b0f2e) (w 0x38c5ba479788f2 0xdd459a4b75837e 0x2cf659e8094970b 0x444486c90d0f61)) (q (w 0xb143474b8795b6 0x19b412a86f11713 0x7dc5b585f10722 0xdac0f6833f047a) (w 0x17643ae87330422 0x1be437b864d04c6 0x11d426486d50db2 0x4a45ad84e909da))) (q (q (w 0x203c43382e500d2 0x133c43b881110ea 0x59404b890c847b 0x7b45c38b2d15b6) (w 0x168c25f823d042a 0x6040c187d302fa 0x13c04a8b3d15c2 0xd9c57f409581ee)) (q (w 0x2b541d283a316a6 0xd6c57b433f9696 0x1f4c36c818b022a 0x126c027833f10d6) (w 0x11e45aa84a30f22 0x1bc07b85af0b56 0xcfe07b804f1686 0x1d7631f86430bb5)))) (q (q (q (w 0xcfe5b88ae1067d 0x2ca41c789651599 0x2ac256835b02f6 0x15f456186d90b3e) (w 0x243643b81150aea 0x1b8c12a865d1711 0x2dac1be838f0722 0x1b5410a864d03da)) (q (w 0x21dc408823d0de2 0x168c486886b097e 0x6040c187d302fa 0xcfc04a80f7009e) (w 0x2ac25680c6812b 0x256570809481ef 0xf1211ec1ed0631 0x97c50e433f8042))) (q (q (w 0xc6403681ed0422 0xe0435e82d915de 0xd6c1d1837d0682 0xb944388183074a) (w 0x25441388c1009e 0x243622d86d4809f 0x28763c187b30ca5 0x1b6436a890d04c6)) (q (w 0x2b3657485690b5e 0x1614131845b1439 0x16bc2d586d90daa 0x2b3444f8af50abe) (w 0x2b3644388c1023e 0x1e1a577c7c10cc9 0x2a443d54af78efa 0x2b6c16584bf1602))))))) (q (q (q (q (q (q (w 0x2b340be81810fbe 0x26c2027c095009e 0xd7c06a409586ce 0xa84153874481ab) (w 0xd9c1c088f29363 0x26c41d28acd8746 0x158c08f878301aa 0x22bc43f881f0ad6)) (q (w 0x2c345664aff90da 0x207c36c8b5316aa 0x16bc23c88af10fe 0x13c45585ab0b0a) (w 0x19a4100860c959b 0x21b457f8acc967b 0x1e5c44d4acd809e 0x6400e87b68f2f))) (q (q (w 0x2cd257fc8b10042 0x2dae1ba8b43822a 0x2d0a5b8c5691136 0x2c345aa879706b6) (w 0x2dc42d585af0db2 0x13c4558acd103e 0xb2c1ba8ae48f2f 0x60c43681810fb6)) (q (w 0x2c6a027c04f0f2e 0x1af44b447978316 0x2b965b788f2959b 0x2cc2586c4c709cd) (w 0x10ba58dc51b09a2 0x2212598c61f07f6 0x31a5a1c4a70962 0x16143c14b55812e)))) (q (q (q (w 0x16143c34b718b16 0x131c5734b878b16 0x2e2610485de95cf 0x2e2e268851d09e9) (w 0x16aa5c6c1ed0429 0x127c2d74b8f8ad2 0xb0c15c8254893f 0x6ec0db82fc9723)) (q (w 0x145c355860e9727 0x2e5e1ba8b92972b 0xcfe1fa83fd067d 0x10c25ccc2bb018d) (w 0x2e762598b9b87b6 0x14325cfc3fb0a1d 0x10ba5d0c3f50b3e 0xfa42164ba380f2))) (q (q (w 0x20c217496392c6 0x20c5ce4ba5897e 0x1e425f842e973b 0x173e32485ce974f) (w 0xee217803b084d 0x13a5d4c3e9084d 0x40c27b4bab8642 0x2ebe4c38a64975b)) (q (w 0x2eac5d8c6350d95 0x2eae02785270d6a 0xf1a55fcabf05fd 0xfa42144bb389b2) (w 0x2ede04d8164976b 0x2ee615d80a9018d 0xbfa53cc39114f1 0xbfa5ddc11513f6))))) (q (q (q (q (w 0x226c2b482d9165a 0x2ef619086b7143e 0x38c2d5858b16b5 0x287c44d8569177a) (w 0x1adc0c188af103e 0x13c455886d0642 0x18d45d5806900da 0x2c9c4e04bbd809e)) (q (w 0x2ef40c188211162 0x2eac19086b710da 0x29040274bbd809e 0x13c5de86eb0c6a) (w 0x1d3e3a782ae809f 0xe8a5dec1150605 0x2c7c43d4bbf969a 0x2d7e5af85ac9783))) (q (q (w 0x1eca5e1c05507e1 0x2f1632983d50eea 0x2d7c23d84770bf5 0x2f1e15583a496bf) (w 0x73a5e4c1f90621 0x168c3784bcb84c2 0xf4407684ec979b 0x2f461b286d6979f)) (q (w 0x194a5e9c3530da1 0x2f5e37e8bd58f5e 0xbfa5ecc3dd03d1 0x12942e14bdb820e) (w 0x123c2044bdd8b36 0x2f861fd8a5697bf 0x2a2a5f1c1470f51 0x149448c4a8b8d76)))) (q (q (q (w 0x2a0602b8a809233 0x21125f2c6550d25 0x7fc1874be7945e 0xa54304820497d3) (w 0x4140b24beb80be 0x144a04ec09d17db 0x1f41e34bef92f2 0x2fce16e87a897e3)) (q (w 0x17aa5ecc3df17b1 0x1db41ea4a85950a 0x27fc0f44bf58de6 0x13e25fcc30117ef) (w 0x7842f44bfb89a6 0x18743634bfd8cae 0x4143d44bff8d66 0x18143064c0181f2))) (q (q (w 0x17342f44c038c16 0x301e31486c6980b 0x30260828081026d 0x302e30b85cd0bcd) (w 0x144a54ac2991529 0x3fc3d44c0d89a2 0x30465ec84fa981f 0xc3a528c20314a1)) (q (w 0x3bc2744c1383da 0x120e2418484982b 0x121629383fb084d 0x1b2a60bc4d109e5) (w 0x149c5304c198a4e 0x14b41ee84f294c3 0x30462968c109837 0xc0260ec5191295)))))) (q (q (q (q (q (w 0xa2c1024c119822 0x308625d8692983f 0x308e187805b02f5 0x2a4a4f9c37913e5) (w 0x4446074c258222 0x158c2c185aa981f 0xd9c36e83a4984f 0x30a625d85c28dbb)) (q (w 0xf3c2764c2b8a42 0xf3e3ab86f70ada 0x30b62a2854909d1 0xefc617c0ef09d5) (w 0xd444b24c318776 0x1ac2619c3b70762 0x10427a4c358b9a 0x15a458f4c3789e6))) (q (q (w 0x30ee275887a9873 0x13aa61ec9a310fd 0x1a6a61fc3bb077e 0x16ea620c3c1077e) (w 0x13ea621c4bb0a42 0x176a622c11307be 0x1f52623c3c10776 0xfdc3054c49811a)) (q (w 0x2c6058817a9897 0x31361df83bd1345 0x32c05584b90031 0x1f5404080970182) (w 0x62414f8891055a 0x313e35c8b7a8183 0x31461df83bd0a0d 0x314e01080190771)))) (q (q (q (w 0x4e2246c48d02f5 0xeec4de4c55810e 0xf7427b4c578782 0x316e13881e698b3) (w 0x222a40cc3dd1031 0x30f44414c5d8bf6 0x317e048813c987b 0xc1248bc6b9122d)) (q (w 0x166c0584c339866 0x3186552888a8163 0x16f25d4c03b1751 0xcec49f4c638976) (w 0x59401a813898cb 0x14742884035820a 0x31a60c8898e98cf 0x13da635c6b30d89))) (q (q (w 0xe8a636c4f508d2 0x315c41e4c6f855a 0x1acc30e86c498e3 0x31ae30b8c6a98e7) (w 0x13ea63ac1a70b81 0x1f409f4c778aee 0x1ad42688c6698f3 0x148c37486c498cf)) (q (w 0xf742f34c7b8d6a 0x31fe164869098fb 0xeba632c53f18c9 0x129c2184c81870e) (w 0x3216626887e9907 0x248a643c49b0b51 0x21ea644c5990a42 0x322e07184eb0212))))) (q (q (q (q (w 0x2f02646c4af0b79 0x17025e0c55f0af2 0x3ec56c4c8f8976 0x324626a84f495b3) (w 0x314e448801d18a5 0x3162649c61f0d11 0x166c2de4c9589aa 0x32660318138992f)) (q (w 0x16042cc850310fd 0x16f264dc3bf077a 0x327e2bd8c9d831e 0xee22aec5730ab9) (w 0xd941774ca181fa 0x32860868ca09947 0x32a652c0911101 0x16ba653c4b90136))) (q (q (w 0x16b24c8c1311322 0x6fc2f74ca98b02 0x32b603e84489957 0x2c6c5988581190d) (w 0x32be4d18882990f 0x252a658c3ff0c15 0x305a4a5c10f0a3e 0x32b42164c1787ba)) (q (w 0x205c19f8c5314ae 0x3e40704cad9122 0x2b342ab83b905c2 0x1af465684d70a22) (w 0x5a60b4813e8aaf 0x10c2656c37d0631 0x155e2ab8cb38962 0xe8c1be8b8d0631)))) (q (q (q (w 0x220a5c6c2ad030a 0xc944338b8d1232 0xb8426c89170fea 0x1f441e87d50772) (w 0x155c0318091011a 0x135c28845578d7a 0x135c2ce8510971b 0x314a65bc6bd196b)) (q (w 0x10b42438cb70962 0x155e2ab80870862 0x13da61dc10f1875 0xa3c3364cb78212) (w 0x17ac62d85e69973 0x28cc65dc6ab18b7 0x21c03e83b905c2 0x32f618f83290266))) (q (q (w 0x255265fc4bb0861 0xeec1df84eb01c6 0x330465b887a9983 0x15e46574cc3997a) (w 0x330c65d810d09f6 0xca465e8cc110f6 0x21fc1df83bd063e 0x155c6424cbd8aae)) (q (w 0x322c09d45579106 0xefc2ab83bb032a 0x38c61d4557997a 0x325261dc3bb077e) (w 0x68409d4c8b81fa 0x155e3158556992b 0x21fa65ec1a11105 0x155c6268cc18a52))))))))) (q (q (q (q (q (q (q (q (w 0x330c29d88829987 0xb3c27145578aae 0x1b7c281869b10fe 0xf041df83bd06fa) (w 0x331664288829987 0x31860f681fd18c1 0xc7c1948c7110a5 0x15342be8c52998f)) (q (w 0x1444289848f09f6 0x21fc28f86bd09a2 0x5a41874c53989a 0x314c650805f00b2) (w 0x147c26885110a26 0x313443f8cc70d7a 0x31c20b4c557110e 0x30e443d4c538122))) (q (q (w 0x314c443416982d2 0x5a465e4c538aae 0x31c4629813e98e3 0x221c62b883d0652) (w 0x5a4441853b0aae 0x314e0fe831482d3 0xc02638c10f0601 0xeec61d85df037e)) (q (w 0xb642ab88870782 0x5a60b48853063e 0x2fba2abc10f1929 0x30ee35e805700b2) (w 0x31824f5c6b713d5 0xa7c1ce4c61877a 0x3184187822b06fa 0xf041dd85df037e)))) (q (q (q (w 0x331c62b883d0c72 0x220c298855698c3 0x270435e887f189a 0x219c6308853021e) (w 0x155e6638891102e 0x4ec09f807b1941 0x317a630c5310356 0x313443f851f0212)) (q (w 0x31866638c611106 0x155a303c6bd0c0d 0x1f46504557833e 0x331c2ab813b027e) (w 0x14c428f8cc48aaf 0x4f22abc5571943 0x315c4294cbd881e 0x318441e8cbd021e))) (q (q (w 0x134435e851302d2 0x257a630ccc71942 0x137c1b2885312b6 0x6ac553495f86b6) (w 0x21fa553c891102e 0x2a9c4418c4d18c2 0x155c1ad895f10ce 0xf744434557998e)) (q (w 0x28ea2abc1690aae 0x257e29f86b70c5e 0x2a9e09d841f026d 0x13ac071818902d2) (w 0x155c43d83bb077e 0x14ec048813e82d3 0x3286652813c98c3 0x5a2652c1a1026d))))) (q (q (q (q (w 0x1cd40fb4cbd998e 0x330c35d8c5c998b 0xb3c1e083bd0632 0xee262ec37d1882) (w 0x7b402d82110182 0x5ec0a5814718ba 0x219c1be8c9b02ee 0x684194883d064a)) (q (w 0x220c2758c4105d6 0x5a418f88530776 0x3061df855710f6 0xe7415082a717ad) (w 0x310416886d70182 0x20f421a888f1026 0x214c1b28cbd0652 0x5a41928867063e))) (q (q (w 0x61462481388183 0x38c192886702fa 0x5a41df83bb09d6 0x10d62ab887b0182) (w 0xbb410b81891931 0xc944338435074a 0x13ac0718329107a 0x214c2ab887b0776)) (q (w 0x10d61df8169063e 0x10d2137c26f03cd 0xef44d1887f0a52 0x330221ac0c1077e) (w 0xefc06083bd1346 0xab43ea819d131e 0xefc27580e3086a 0x20f419288670776)))) (q (q (q (w 0x155c43d81690652 0x136c0a680e08183 0x32142968882829b 0x3043f98c3110f6) (w 0xe7c1a18b3e82d3 0x4444788131682 0xa9c66183a2886b 0x8dc3a1873703ea)) (q (w 0x7b4008800d086a 0x14b443d4011850a 0x60c091888309d6 0x17ec2ff869b0022) (w 0xf041dd83bf077a 0xef428380c10fe6 0x460b4887f077e 0xab40b280990fa9))) (q (q (w 0x48c1d18bc106f2 0x21ec48e818f01c6 0x313412a88830a5a 0xdf41c8838f107a) (w 0x205c18a8319063a 0x3043f983bb1122 0x5a442982d910fe 0x10d6008888b0d76)) (q (w 0x51c0a489a50771 0x2f044fd815f02ca 0x150448e818f01c6 0xeec448881710f6) (w 0x155e43f86bf0182 0x80c2ab852d195d 0xefc1de84350402 0x222c0b4885310fe)))))) (q (q (q (q (q (w 0xefc1de85070022 0xc7417f401190fe 0x10d628d801082d3 0x155e18e81db136d) (w 0x442908c391105 0x30f2008c43510f6 0xefc1de851b0a5a 0xc6c16c8a26886b)) (q (w 0x30c44298c3f134b 0x3043f9843510f6 0xe7a008c01110ce 0x20c214443586ca) (w 0x6401087ac944f 0x2eca59fc8a5003a 0x1ae42878511080e 0x15ec04d815c9767))) (q (q (w 0x24c61598930987b 0x23e261fc6bb0621 0x13142834c418d66 0x124402c84089893) (w 0x10fa62ec4270862 0x2c12642c4610a8a 0x1aec4e24b058d72 0x326602181e6938b)) (q (w 0x17ec2ff828503e9 0x32be2e688929937 0xc02554c4a91551 0x3c43814cbd822a) (w 0x15a436c4cc181d2 0x7401087c29987 0x1c12663c8030032 0x72664c4d50206)))) (q (q (q (w 0x952665c4a5095e 0x1c0c6424ccd8696 0x1b6417886d7005e 0xc941874ccf85de) (w 0x21a41784cd1892e 0x334e1b486d890d3 0x32ba66ac08d026d 0x15dc48d4caf8c36)) (q (w 0x17541308bd699af 0x2f5e36c86d708c2 0x33660d781b31945 0x2eac293893f100d) (w 0x60c5c7493f903e 0x281c1c5880f1757 0x287a66dc5891036 0x1adc49f8cdb0c6a))) (q (q (w 0x27cc12a493f8642 0x6b45038a97071e 0x24fc19086b71062 0x336e08887a4927f) (w 0x208a66ec321156d 0x203a49fccdd127e 0xe245e44cdd86ea 0x20c40d689fa99bf)) (q (w 0x338e1c5880e99c3 0xc8435b863511f1 0x23e249fc93f0fd2 0xb6446e48f98d6e) (w 0x1fd4262881e99cb 0x2a0c31c861f1036 0x18ac41385df0796 0x130c18f82d9035e))))) (q (q (q (q (w 0x1fd60d981b50d36 0x18543168a5b0409 0xdf437285810a2e 0x1af44698a97062a) (w 0x130c16c84c5103e 0xc7c0d981b50d36 0x339e2af86d89507 0x178c674c35b09f2)) (q (w 0x206c0878c7105fe 0x130c18f82d91506 0x2a0e0d981b50d36 0x33a60878ce905fd) (w 0x206c2628529103d 0x209c2ef83cb19d2 0x1fd434d84c31506 0x6d40d781b3063e))) (q (q (w 0xf2c52747f585b2 0x84c1f5882300c6 0x201c41585ff009e 0x209c2ef86390c3e) (w 0x1a6c262881f0c56 0x6d40d781b30362 0x1d5426583f0949f 0x20ac2fe85ff0cbe)) (q (w 0xf4c3b6861f0ef2 0x209c58585df0c9e 0x6cc0d8862b0d36 0x6d40d7800b000a) (w 0x293c541c82f1026 0x254a3fac7f50fd2 0x42c3d24a4f822e 0x3fc66d4ce981f6)))) (q (q (q (w 0xc7416c831503f6 0x33ae0c085ac99b7 0xc7416c8ce105f9 0xc3c146822a99db) (w 0xc743fa8ced03f2 0x33be1c8830e99db 0x36c3d24cf183f2 0xe3c187835903f6)) (q (w 0xbec0ea8cf104aa 0x336c34e8ced007e 0xc7416c8831035a 0xbee262869a81b7) (w 0x33c46704cdb9036 0x36c18e82d905fe 0x289616c8a2481b7 0xab432e829d0f95))) (q (q (w 0x203c56a85fd053e 0x201c0da81b1144a 0xa7635d882b01b6 0x1a3421585e51315) (w 0xfac3e584bf018a 0x84c2ff82ad00c6 0x6d40d781b115aa 0x36c3fa8cdd100e)) (q (w 0xbfc14a82930516 0x1aec41582d90602 0x297a062ca97053a 0x1aec53c42958402) (w 0x1f2a2f2c2d9053b 0x1bc1e583eb16fe 0x84c27585ff00c6 0x6d40d781b1098a))))))) (q (q (q (q (q (q (w 0x45c08187a4944b 0x33a43f48a251036 0x1af440f8cef03fe 0x38c2f2882b152e) (w 0x36c40387f5018a 0x209c32685dc818b 0x19a425f82950d1a 0x2b5414f82ad0f96)) (q (w 0x7fe35d81b5035e 0x1fd40ff45e59056 0xc6c40780db100e 0x148437841ff818a) (w 0x12fc348842f144b 0x18c1f5865d0f96 0x17fc2fe829f055a 0x6bc0d88ad50426))) (q (q (w 0x7fc415880f036a 0x201c062831b103e 0x7fe49f87f501b6 0x2d6441383dd19b5) (w 0x12fc346842b0c9a 0x18c1f5865d0f96 0x17fc2fe829f055a 0x6cc0d88ad50426)) (q (w 0x1fd452fc1b5035e 0x203c0ff80db100e 0x203c2f280c50636 0x201c3fa80c50636) (w 0x157c4ef40c581b6 0xf7460d85e703ff 0x13142c4881b1046 0x197434d86e10986)))) (q (q (q (w 0x17962e681b50366 0x29e626081a90191 0x6743e582ad19c5 0x2b544698107026e) (w 0x6bc0d8821300c6 0x336e18f80db100e 0x1a44217853b0de1 0x203c15687cb097e)) (q (w 0x17f41f5865d19ca 0x336c35d882b0bfe 0x2b5414f87f5036a 0x6c449f821300c6) (w 0x336e06d8807035e 0x6c42fe865d16f1 0x177c4134b79836a 0x14b421883cb07ba))) (q (q (w 0x6d40d784c51036 0x12fc378869299bb 0x6c4109806f0f96 0x1fa456a829f035e) (w 0x1fd406d880719b6 0x337434d4ce1927e 0x6cc25f8ce119c7 0x1f2c03187f5036a)) (q (w 0x84c66d87e900de 0x36c40381af0362 0x6cc25e8ce299c3 0x68c1d74ce3836a) (w 0x2b5414f86e506fa 0x336c3f4806f0f96 0x201c0d781b10426 0x20c41b6831b01b6))))) (q (q (q (q (w 0x208c2c481ad018a 0x1fd46708ce399c6 0x1fa403787cb00c6 0x6bc0d8821319b6) (w 0x338a670c0db100e 0x1bc3e580630fea 0x6c41098cdb0fd2 0x338e06d8807035e)) (q (w 0x1a4434d8cdd0de1 0x20ac25f8b0b0bca 0x1934671880f14be 0x1fd40da81b319c2) (w 0x1f2c0318ad5053e 0x84c66d87e900de 0x201c0d781b1127e 0xe143a645e581b6))) (q (q (w 0x164c19f4a5f84aa 0x694444842f0b7a 0x206c2b488230a42 0x195436a855f15ea) (w 0x6b432684bf1616 0x1f2c03187f51062 0x84c66d87e900de 0x36c40381af0362)) (q (w 0x2cc266ec5e5103e 0x17f44154a25944a 0x1a4c346865d144a 0xa7c0da81b1097e) (w 0x2bb40f08a5e944b 0x20c40d68a2506da 0x1af406287f5127e 0x12f42908430818b)))) (q (q (q (w 0x13c2ef88230796 0x207c66e80c5104e 0x1fa403787cb0bca 0x2b54109806319b6) (w 0x1fd40da81af0362 0x4c2062c0db100e 0x30ec09f40db80de 0x1796357830086db)) (q (w 0x6400e80210f49 0xfec2ff882a8f4b 0x1aac4cf47f587d6 0x28962e68b7a927f) (w 0xbea3c2c7590f09 0x1b8217dc1b50366 0x194c36b4a5f8b12 0x336e2b488ea96f7))) (q (q (w 0xf4a640c1931901 0x142ef85dd0c9e 0x1dcc66ec1b5035e 0x6cc17980f50e26) (w 0x202c0d7800f000a 0x31644138121018a 0x1640d81090a6a 0x201a007c07b026d)) (q (w 0x130c00247738426 0x160d981b50d36 0x33660628cd91015 0x1f2c0d184bf1645) (w 0x84c14f806300de 0x20c40d681b115aa 0x13fc2ff41a3835e 0x116c2e685a91056)))))) (q (q (q (q (q (w 0x1b5432686530bce 0x13e4296855f1046 0x337441383dd18b2 0x8d40d8876f0f32) (w 0x6d434d84c31036 0x6bc0d982f301c6 0x16aa0d6c0c51016 0x13fc3e5876f8302)) (q (w 0x173441585ff16f2 0x208c36a864d0bce 0x316427c852d0abe 0x130c0da81b107ba) (w 0x15f42ba87a489ff 0x48c28447a59062 0x16a42d584770f97 0x13ec29688230b0e))) (q (q (w 0x1db43aa84750f4a 0x193c66e86d30796 0x13fc4138b0b0bbe 0x204c0d18807058e) (w 0x6d434d84cb105e 0xd6c0718cd9101e 0x6bc0d982f305de 0x206c54180c51016)) (q (w 0x13e20d1c0050fd2 0x6b45b244ff87ba 0x1bc56a823b046a 0x201c0d781b10426) (w 0x336440781a30646 0x1654180050fd2 0x120d1c6b7143d 0xcac365400585f6)))) (q (q (q (w 0x14e436241ad8d6e 0x314505880a846b 0x50629d81408477 0xbca17dc091026d) (w 0x31440581af0366 0x204e2c485a8901f 0x1adc195863b0d8d 0x20c635b8c64905f)) (q (w 0x28ea522c0e31489 0xad45264a3b8d6e 0x2a0e0c185aa856b 0xe440bd4ad58b12) (w 0x12ec29685c49647 0xa5635d829496cb 0x1dca5bcc1830749 0x4e409d80630652))) (q (q (w 0x6bc40780e30362 0x1440f85290312 0x282e505881a8ee7 0x170a66cc529122d) (w 0x1fa2670c1a90982 0x207c294851b1416 0x282e062880b000a 0x11fc1f887790ed9)) (q (w 0x6c452c8aa519ba 0x317a005c0050016 0x13d23bcca0b0652 0x1444289848f0f4a) (w 0x206c2688a0b0d7a 0x1fa4002881f0476 0x1de640780e30ef2 0x6d40d887f50a25))))) (q (q (q (q (w 0x1af45058005103e 0x25d20d8c005103e 0x2c5c179806301c6 0x134440d823b0fd2) (w 0x207c0d781b30362 0x1de44038a0b000a 0x20aa0d8c0c51016 0x2c2c00586d3190e)) (q (w 0x206c2688c59104e 0x38c3b987e90476 0x2c5c17782f300c6 0x1440f81af0366) (w 0x202c3bc88071416 0x160d88823018a 0x1e32005c0c10fe5 0xf043c440c18782))) (q (q (w 0x6be1e0878a818b 0x2a0d8c3c10b95 0x146c60b41b39862 0x8ee29a8c8a836b) (w 0x21522e5c52917c1 0x1acc60147738a76 0x1e263598a608ef3 0x30323c5c6b31869)) (q (w 0x1af449d478d8d7a 0x1fa60d28c3c8f4b 0x32123f9c6231881 0xca400747f58c7e) (w 0x201e2b68b4e801f 0x2a1a405c6bd17dd 0x5fc637480f8636 0x207e4ff8c109037)))) (q (q (q (w 0x26fa411c51b190d 0x15b4486445988b2 0x10b40208962904f 0x213c04787e69057) (w 0x303c03c87ce90ab 0x15842b3843e92c7 0x26f62e489bc937f 0x282e0f980690425)) (q (w 0x1b1a530c00517e9 0x1ac2543c6b70656 0x12f42e24b0b8b9e 0x133408c8506962f) (w 0x2f861998bda969f 0x4c409780cf1665 0x4642824bef800a 0x300e0d385c497eb))) (q (q (w 0x1bbc25d852d0af2 0x1ec0fd822c9823 0x4641f689ae982f 0x26be00288d70a06) (w 0x298421f856509cd 0x139a618c0050e06 0x25261ac56d13da 0x13a427386d90062)) (q (w 0x1c3c0794095800a 0xbea61ec0050de6 0x9640e94c418666 0x43c5fb8c70990b) (w 0x64010802297ef 0x1702643c7e5003a 0x2052645c4b50af6 0xb640b44cdd81de)))))))) (q (q (q (q (q (q (q (w 0x338e1b386d882d3 0x33325e3c17f178d 0x5740af829704e6 0x294a139c177126e) (w 0x289a14bc6b907f6 0x1e45da493787be 0x16343704a27802a 0x2ed60cc817494a7)) (q (w 0x2972666c78107e5 0x16f42c086e116de 0x1b5c2af85650ca2 0x23ca672c0050db2) (w 0x33a6002858d0b1e 0x13e246dc2d111b5 0x144f44ced8d56 0x29760028a5c93d3))) (q (q (w 0x2b2243ec00510f9 0x144a74ac9800a 0x1bce00286f2929f 0x1bda009c0050025) (w 0x1456346f7800a 0x1c0e0028702958f 0x1bfa37cc0050df1 0x143a246ff800a)) (q (w 0x1d1e00287468e8b 0x1bf23a0c0050e81 0x1439e46fd800a 0x90e00282428e7b) (w 0x2b725adc00516b5 0x145724add800a 0x23ce00288f295cb 0x26c25a0c0051681)))) (q (q (q (w 0x1459749b1800a 0x2bc60028af0965f 0xf3a599c0051665 0x1443443cf800a) (w 0x333e0028cce90d3 0x33025ebc00517ad 0x18c40d64005800a 0x3e408288989983)) (q (w 0x289630c8a2499e7 0x23ca67ac6ff0e89 0x1fca155c78f0556 0x186c3064cf7865a) (w 0x210a30dc5cd03fa 0x1a3267cc8ab038e 0x9943464cfb8cda 0x1bcc3834cfd84e2))) (q (q (w 0x1d0439a81f48e0f 0x6400e87c499ff 0x10fa680c8bb0042 0x2f5c1774d038e06) (w 0x1a5434b836506fe 0x341e35e85109a0b 0x59c0b24d0989b2 0x71c179416382c6)) (q (w 0x342e18f8a9682cf 0x1abc35083250625 0x1d543cd856e9a1b 0x343e0f185ee8f37) (w 0x27c2492c6f71249 0x14a44c74d11863a 0x34560678c3c9a27 0x345e2c385830f0d))))) (q (q (q (q (w 0x2a4a68cc2810cc9 0x314a68dc10b063e 0x14d427d4c538d76 0x347e1ef810d1a3b) (w 0x13e2527c31d149d 0x14e445d4d21822e 0x3bc09d88029a47 0x12ec3444d2581c6)) (q (w 0x186a693c6450c8e 0x1624372461b8d76 0x34ae16587e49a53 0x32c632486471961) (w 0xbfc35880dd0ed5 0x34b6324864b157e 0xfca697c1071005 0x2afa698c7870efa))) (q (q (w 0x3e409d4d338d46 0x34de0e386fa9a6b 0x31f2695c06f1a55 0x16ba63ec6490c8a) (w 0x260c66385690302 0x106c20e8d01114a 0x326424d8d2718fa 0x92c2f385e90d12)) (q (w 0x321c32486450c8e 0x111c228844d0596 0x2cdc276441d8c56 0x32641ee88a50ad2) (w 0x34042f385e90796 0x107437786830756 0x113432486450496 0x179a1d5c44708a2)))) (q (q (q (w 0xeac461441d8c56 0x260e29685c28757 0x218a59bcd2b042d 0xa7c59b4d2b8636) (w 0xdd417e4b37909a 0x34ee69981e89a73 0x34e269ec3751a65 0xb643a68d3d03d2)) (q (w 0xeac2e8838b0496 0x34f660982109a73 0xeac0e3838b053e 0x34e669c8863109a) (w 0x71c1928b37198d 0x2134228844d088e 0x34e469583ab1a72 0x134435e86b08757))) (q (q (w 0x2cde16c86490c96 0x182a1d5c2c70755 0x1c0c6664d2b8d76 0x34fe35d83189a73) (w 0x1aec32386491395 0x17a464c85e69397 0x1924322824b1933 0x350e266869a9a83)) (q (w 0x1daa6a2c105026d 0x42c3b5495192a2 0xc9409d4d4781f6 0x1ba426086889a93) (w 0x191c3bc8d4b9176 0x1ac26a6c6490c8a 0x22c42818d4f8986 0x157c2de85810b32)))))) (q (q (q (q (q (w 0x192c1d286d902fa 0xeac43b829f0c92 0x19243258d4e9aa3 0x32fc50688a49a9f) (w 0x16f405e855f0af2 0x353c281858102f6 0xb3426083eb034a 0x2836128824b0756)) (q (w 0x28346a9c3fb1161 0x192430683070612 0xd6c69643078c8e 0x28361f582d91aa2) (w 0x13141788b151149 0x160428186990986 0xd9436c855f0b7a 0x22c40cc8a0d10c6))) (q (q (w 0x21dc658830707f6 0x92c1d582cd0982 0xc1e35d83eb04a2 0x283632386491a55) (w 0x1b42758033041d 0x163421f870301da 0x140c08c811b0b1e 0x22942628c49186a)) (q (w 0x18f429d852d1006 0x7b46a983eb1122 0x283418386bb0c1a 0x213414f86490c8e) (w 0x12fc3788688860f 0xc1c3228647141b 0x94412582cd1a9a 0x3e41e243078756)))) (q (q (q (w 0x2c560ce8139020a 0x2fde16c831f17ed 0xc1a658c9250a0d 0x24842f443078c3e) (w 0x191412982511186 0xd944314d2b8c92 0x25e64bc85109a5b 0xc1e183861f1395)) (q (w 0x23c6048853b11e1 0x30ba4e5c5810dc9 0xb243f24c2f898a 0x34b26a8c1851a9b) (w 0x1a8c0bf880317c2 0x21dc14f83a306b6 0xa7c6a6839d0756 0xc3a5f0c3ab10ee))) (q (q (w 0x5fc6a64d538652 0x21dc6a988031aab 0xa7c1d2837d0756 0xc3a6abc3ab10ee) (w 0x355c1b28863063a 0xeac43b8be106fa 0x355e294813c97c3 0x1a243f2849b1371)) (q (w 0x21dc32286470592 0x148428849b98756 0xd946aa83a49ab3 0x21dc14f8d531006) (w 0xe726a9c37d0756 0x21dc14f8d5306ca 0xb6418a4d538756 0x73a6adc31d1aab))))) (q (q (q (q (w 0x2f846ad4d5d805e 0x17725f0cd5310c6 0x34426a9c25f04c6 0x21dc14f83a506b6) (w 0x5bc0af4d5b8756 0x355635b8d5482df 0x275a6afc08d085d 0xa7c37488bb0306)) (q (w 0x358643183ab10ee 0x1b126b1c56913cd 0xcb419088031ac2 0x358635b86cb0d6e) (w 0x191c36184bf0d11 0xeac12582cd0c8a 0x279c4314d6584a2 0x14cc4528d550ad2))) (q (q (w 0x35846b283ab10ee 0x19143238d4b17c2 0xeac1258be1059a 0x7141774d4b84a2) (w 0x2d1c492886306ca 0x1a54266830f063e 0x1424281837d0d32 0xc1c46488910dca)) (q (w 0x355640183ab10ee 0x3586083831f0275 0x157c36c836510c6 0x13046aa85810b7a) (w 0x200c43b884d0322 0x94412583ab059a 0x295c5d383c29aab 0x34225d2c427174a)))) (q (q (q (w 0xd6c5944d658b32 0x193c431819919ca 0x22942e485db137a 0x222402083df1186) (w 0x13041e5840f14c6 0x1484128824b059a 0x21dc18388c9109a 0xff43b588910756)) (q (w 0xff46b2876b1392 0x130441a8521174a 0x22ec128824b059a 0x2d02207c3ab17c2) (w 0x39c369839d0702 0x2474130869b09ce 0x17242ed85df098a 0x230c45289bd1006))) (q (q (w 0xf2c1f083df0a76 0x20c204842b085e 0x232431e844d002a 0xa7c1d58877060e) (w 0x2ec0ae4ba59162 0x24740718147176a 0x16dc2d9852d114a 0x17a41f44bb58332)) (q (w 0x33963248645088e 0x26f443181471991 0x6fc6728c7d1186 0x2ed42178063042e) (w 0xc1c464829f0796 0x16cc0a38174976b 0x2ed42158427017a 0x66422684090ed6))))))) (q (q (q (q (q (q (w 0x2ed65d283071162 0x33261af836711e5 0xe742c7858d0cc2 0x131461a86e50dc6) (w 0x14b40bd88a506fa 0xa7c448863d0b66 0xeac43b83071192 0x3b42c78c309acb)) (q (w 0x17446aa85030232 0x131461a8c49123a 0x18f422388a507d2 0x5ca6aac3cb1122) (w 0xdf45948d6782aa 0x160443186e5022a 0x15e446185bd137a 0xf2c6aa8c7d17b2))) (q (q (w 0x30c1f58d65197e 0x11c03c80a700c2 0x22c40cc8ba5176a 0x22ec2608689081e) (w 0x92c16686450c8e 0x23245f0884d04a2 0x1d02030c3ab060e 0x2834166440f8cc2)) (q (w 0x191c32282510496 0x1846a58be10b46 0xdf44d640618756 0x28362948d5e935b) (w 0xe8a383c70700e1 0x3e43b54ba58306 0x2f663948740976b 0x1825f0c5650da9)))) (q (q (q (w 0x1a8c17e4c7d8c6a 0x22ec0c1880285fb 0xe8c6a5c5210a52 0x35561d58877053e) (w 0x1af44bc831f1a59 0x22ec0c188031396 0x1a143418d5514da 0xe741d1817d00c2)) (q (w 0x25e61d58877053e 0xd9417880e31a25 0xb3c16c8863067a 0xdf454f818b0632) (w 0x94412582cd12f2 0x1af41d5887718fa 0x21dc16c8d2c92f3 0x2a7c1ce83150756))) (q (q (w 0x18414f8979044e 0x25e635e83ab10ee 0xe745edc35b17b5 0x34b61d58877053e) (w 0x27c455f862b03d1 0xe740bf835b1a9a 0xdf469688030746 0x18414f824b061e)) (q (w 0x22924f8c3ab10ee 0x163452e8983186a 0xd9c1af86e30b02 0x5f40c188bb0dca) (w 0xc641be83a3073a 0x232414f88911a9e 0x200c3428683060e 0x25e445889f1063e))))) (q (q (q (q (w 0x260e1d5887700c2 0x6fc6718ac90421 0x39c0ab8b2916a6 0x13a446183d101c6) (w 0x17042af862b09ce 0xa7c448863d02ee 0x1a0c42683071192 0x200c0cc80610d0a)) (q (w 0x92c1d582cd10ee 0xe920abc8a504a2 0x70c6a98217024e 0x172426786f90e82) (w 0x464029862b1186 0x14145b785030702 0x18f40ab85811396 0xc1c464829f1122))) (q (q (w 0x25e44588803109a 0x55e1d5887700c2 0x55c4e5c57916c9 0xb340cc80610d06) (w 0x55e128824b0756 0x55c26289cb1149 0x25e445882cd0332 0x9441d5824b0d06)) (q (w 0x50c3b5415780c2 0x51c05380bb06b6 0x5dc0bd83a50abe 0x22ec2d0818315aa) (w 0x260c18581570316 0x89c18f82cd1006 0x1134128824b13e2 0x21dc030829f08a2)))) (q (q (q (w 0x2ee4bc88b10756 0x1f94164833d061d 0xe741d2837d02fe 0x31f4431829f06ca) (w 0x2ec40183ab10ee 0x42429a81388287 0x11342d0817b017a 0x55e0be897908a2)) (q (w 0x55c2988ce70b89 0xe940be839d06fa 0x55e1d58877053e 0xc44c1c0e91249) (w 0x140c27384e900a6 0x17142c0855f11ae 0x14ec262812119c2 0xb3434286831122))) (q (q (w 0x92c1d58061044e 0x25e64bc88b104a2 0x22944bc8cc31175 0xc3c11382cd02ae) (w 0xe741d2837d02fa 0x1a0c342814306ca 0x218c14f82510496 0xeac43b80610176)) (q (w 0x71c31588c28177 0xb64431836505de 0xeac43b8061109a 0x18431c80bb059e) (w 0x15c10f820480c3 0x81402f878c8177 0x88410c85e88287 0x55e03086490c8a)))))) (q (q (q (q (q (w 0xe9210fc51b0285 0x60c56a82278da6 0x1a161d58877053e 0x1a1445d81991395) (w 0x176c4318bf71006 0x1a0c46185c9137a 0x10a421783cb07ba 0x92c16684bf0176)) (q (w 0x22c4102805f002a 0xeac0308251043e 0x1a0e18388c9109a 0x200c0c189ad0745) (w 0x14b429a88bb0b42 0xa7c228844d0d06 0xeac43b824b059a 0x18410f820500b6))) (q (q (w 0x1f0210fc30704a2 0x344443144518e8e 0x60c1d2835b06ca 0x86414f85351006) (w 0x18410f83ab10ee 0x29741af83a08b43 0x9842a284610dbe 0x177c2ed85af0b5a)) (q (w 0x10b421783cb0936 0xa7c44885a1030a 0xfac2e482510176 0x296416487e5154a) (w 0x7b411083ab10ee 0x23240ab88c300c2 0x233a1d0c21f060e 0xfac1d088bb0a5a)))) (q (q (q (w 0x87c0ab88c3154a 0x94403080bb03da 0x81210fc3071192 0xfac46782cd144e) (w 0x111c12585d1154a 0x2ec0f688c90756 0x87c128830700c2 0x16d469243a18976)) (q (w 0x34ac68484eb10c6 0x10243b58695043a 0xfac02f85ff040a 0x349c65f842f0796) (w 0xe84461862b1112 0x2ec0f6844d0976 0xc1c464825100c2 0x275a1d0c21f114a))) (q (q (w 0x16861d58877053e 0xdf443182fd11a5 0xe941d185a106b6 0x5fc10c821d053e) (w 0x1f941d0853b1006 0xeac43b80610592 0x1bfc08c88d68b43 0x224431e874519d2)) (q (w 0xd7c1bf839c8b6b 0x70c33088070b6a 0x87c45288c914b2 0x22c41088029008e) (w 0x7b442682150a42 0xeac43b83a1053e 0x18412885a1040a 0x33942f745b5860e))))) (q (q (q (q (w 0x19142da88c30c56 0x9441028015043e 0x213410881bf060e 0x168414f806103da) (w 0x168429d88028b43 0x17a21d0c8bb0742 0x1914695884d1356 0x1840f6829f0c92)) (q (w 0x55c6a045a18ba2 0x26e20abc62b0b42 0x87c45286870ad2 0x35441d245a18742) (w 0xeac43b83a1053e 0x21341d5887706ca 0x1840f6829f1366 0x31022dac1571186))) (q (q (w 0x60c4018683820e 0xeac43b83a102fa 0xf2c2d0842a8d0b 0x2a941f582510176) (w 0xc1c46481571186 0x1686030822103da 0x24744588d4b1ab5 0x94405d882b0b42)) (q (w 0x2a941f5821f114a 0x55c46183ab10ee 0x8840f683071192 0x16d4431830501c6) (w 0x866030821d0432 0x8641ad86850749 0x218c1d58877053e 0xc7c49642198b6a)))) (q (q (w 0x21dc0be81831006 0xc1c03080bb0756 0x1b7c2d540bb84a2 0xa241a08747137e) (w 0x70c05d83a50746 0x218c10c884d0422 0xa7c448863d0b6a 0x296423f821f114a)) (w 0xeac43b83a1154a 0xc1c46481571186 0x34ba030c06103da 0xbb8306))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(5,548888),(7,761196308224704647),(8,14563614787),(9,1805979735667294212),(12,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(26,8117540273316546420869),(29,1044953874766020741),(39,8412530502476195242009),(48,1925297),(74,17614137136308263362734176921129730054),(78,8117414164280642838661),(88,1013423728363954336),(93,8670784948096169680929),(96,222108194734179),(98,218259904036963),(104,155035032051733),(106,4362559520),(109,184665178586120209),(123,932341890627543180),(143,6510207008),(160,8301863588420205617300),(161,69521204589672049623236775),(166,120408469831827),(177,1004423675800354956),(179,454892702778335252),(180,103366241099924),(183,8228238753808459759764),(209,136904768659640),(214,136904768684201),(215,224307217989731),(216,213861857525859),(217,5704802357),(218,125908847091925),(231,10773132750418941878276),(232,10773348923201055662084),(233,10773348927599370608644),(243,810742502202318980),(244,1026915284316102788),(245,1026919682362613892),(250,1324083581899038726),(251,1324114368627269638),(255,1941725),(258,1035923583082487942),(275,490943491036545056),(282,1153058410315186401),(285,125908376821907),(286,135252682358823),(289,1806001728584532012),(309,77380034159485224383807692),(311,810740302977540228),(313,579423041885843644115089301652),(330,1071984270167023791),(331,1040455223679320279),(333,131401304367238),(334,127005942497455),(341,17614096561584327188230061121174118446),(346,7674633757517434462344),(363,1842004136921817106),(381,828755250907390100),(382,1112492474403037348),(391,12752191654),(395,101167217877125),(415,70730204196258027511496836),(422,864795044384964763),(426,1108009767241474203),(427,12950091770787864870978),(438,7969961814928219381895),(439,1053948428361777314),(441,9445602261634590810272),(451,1053948428495978658),(454,972883634733392008),(476,80273342496835),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(487,7971249444727402216368291585343494),(489,1459212463857246212),(490,1459221259950268420),(500,1026937276964839556),(504,1468220762757849094),(505,1468229558850871302),(516,1035945575865442438),(519,14610321264217631965228),(526,129757741859012),(538,35738289086496),(543,15053020595190753755202),(545,923326993851793540),(548,932334193106534532),(551,986377388634980484),(552,1652879341253935148),(553,119860593524899),(556,55531042119757),(563,77380034159485224383545516),(577,4058707082415199346758),(578,9187523510828929777860),(582,999914030134444192),(587,113260906021007),(591,436899746557460497),(615,454889953395154949),(622,981902380739747986),(624,441403896477818930),(625,118210252128422),(639,1031445275242807444),(647,122060287959238),(650,15101255887),(680,9076816019291618558130),(683,125906229469332),(686,9224385468831423414426),(722,7181475876),(741,127008022667411),(743,15436906723),(746,490947890223923237),(754,950360688592978068),(770,1121523314164293729),(771,122060287959253),(776,1071984270166769830),(777,8781690634858913120422),(781,130857387729065),(809,1639370194458083372),(813,130307430383788),(818,1648378493358686254),(822,131407076245678),(833,99517145022617),(872,16846110906),(878,50581897322528),(889,1751936540138848260),(890,869298094524989600),(891,1769950938648330244),(892,1787965337157812228),(893,414377898519330836),(894,1751958533056086060),(895,1823994134176776196),(896,3318039),(897,1842008532686258180),(898,945855437886095507),(899,19948161548430509430849540),(900,3350793),(901,6778396717),(902,3318031),(904,3252501),(906,3318037),(908,3252503),(910,833250047998459944),(911,1841985443277717510),(912,3318043),(913,3350811),(914,3350817),(916,3252517),(917,3285285),(919,3350821),(920,3186983),(922,3252519),(923,3285287),(925,3350823),(926,1769972931565568044),(927,1787960941393371154),(928,1783483730447679532),(929,1801471740275482642),(930,1819512527466643500),(931,1842030525603495980),(934,135252883783861),(935,17614096554156082120596519043035627536),(936,1751932144374407186),(937,1819486138784964626),(938,14352044320389790793794),(939,14499618272979467206722),(940,14794766178158820032578),(941,14314961665113761153068),(942,7181475908),(948,3350847),(949,129202415255684),(951,436900847075663889),(952,3252549),(953,127008693756039),(954,3318085),(956,9187550532977523703905),(958,3252551),(959,3318087),(961,14942340130748496445506),(962,2150158273189152981948456065581074),(963,14610298737421724516418),(964,136904701567160),(965,9224493560170953719986),(967,32039854998555396720312336),(970,3318097),(971,9150521906049252991096),(972,3219821),(973,262472305979671137239970709570),(974,3318109),(977,3318111),(978,968375086901174407),(979,80273342496875),(980,756685010740740136),(981,1026900988382969956),(982,954843394345042004),(984,864771401797632064),(987,963850593599782998),(990,1035908187637710950),(993,684627416702812184),(994,1008886589873487968),(995,810728206269186100),(997,3468379737510098706453),(998,1053969319149895852),(1003,12953395335),(1012,1013422626436186257),(1017,136904701313177),(1018,15053034108739421585474),(1027,6778691661),(1029,972895730301075622),(1031,9445786914167115235488),(1033,53332488675408),(1034,486444288650321940),(1036,8449581680387482091580),(1037,292768063391211537),(1039,557139516457641665558668968084),(1041,8523364153080813461596),(1043,5704917069),(1047,17181909161),(1048,16711491737),(1055,454900949786730537),(1066,1116968032187777040),(1076,2150098844208105591415719610859524),(1086,2150098844208105591415721020260358),(1088,68915560935102388437680265),(1090,1117012568181407864),(1092,1031448024222597253),(1094,1044962122311188646),(1097,1044962122311188649),(1098,7859069664260307075112),(1100,1116972980930379896),(1128,463924093772251215),(1129,135252682408117),(1130,846777897163497605),(1131,51682885672982),(1132,779213455983067284),(1133,382838957635182617),(1134,106115020243097),(1135,53332622811168),(1136,1071984270166614182),(1137,1013432525396541492),(1138,51682885394454),(1139,136901614051380),(1140,1130524467246309524),(1141,50583374045204),(1142,846776246486589580),(1143,972894631594459269),(1144,123707407540377),(1145,262470492037476332793191841836),(1146,60480052568134),(1147,977380083239649332),(1148,136904768422041),(1149,977386680309416000),(1150,119307280253012),(1151,119305065365528),(1152,119305065463832),(1153,1116981226327769152),(1154,936832844864536709),(1155,65288783350134616770478120),(1156,119307280056404),(1157,119307280056406),(1158,6174679117),(1159,977386682524008512),(1160,101715093749800),(1161,101709120864280),(1162,9076843046387410722982),(1163,127008090284242),(1164,1108009217821393049),(1165,990910679573217485),(1167,977386682524106816),(1168,6863004042621361627236),(1169,122060287959175),(1170,2435078316766309433348),(1171,104463940657294),(1172,140754200232120),(1173,1112492474403037332),(1175,101165338624136),(1176,8633945523490613698722),(1177,990910679573176468),(1178,869295893421129864),(1179,7969952820925654245509),(1180,16711876777),(1181,1107986675349659783),(1182,103366442524819),(1183,1044961021927252132),(1184,968383332164452484),(1185,135252279705663),(1186,53332153073696),(1187,7895891064022731325464),(1188,972894628239057032),(1189,990910129817165977),(1190,104465954054279),(1191,2048766033420227578026672261546020),(1192,9076856534643485229188),(1193,6789217068525546537093),(1194,118757524668552),(1195,118761551241352),(1196,7969804171897220005940),(1197,84122639433780),(1198,454896551270359060),(1199,16711983257),(1200,101715093651496),(1201,6678478041343066439696),(1202,1053947328648847525),(1203,119307280253014),(1204,1108004270019068039),(1205,118761551667347),(1206,1071984270166769833),(1207,104465954103465),(1208,6641553030194527731764),(1209,1044936279962443912),(1210,1013428673683030152),(1211,123709555400902),(1213,382843355748802580),(1214,131407076188334),(1215,9445804950007913750725),(1216,1126021967399051411),(1217,210469755910001258964296187908),(1218,118209849475238),(1219,14429913251),(1220,869295894495019144),(1221,125355601207437),(1222,118761551667348),(1223,972865490711117969),(1224,574469467454236214166309511188),(1225,1941564),(1226,136901613223960),(1227,454896551270432809),(1228,972878685320454277),(1229,1008928926440472731),(1230,8265105224756295368846),(1231,1044961022799683748),(1232,9076816018191502762162),(1233,53332153090118),(1234,12953493525),(1235,13540387581146570522690),(1236,274854729019115366590001463342),(1237,90712930852902),(1239,1182079707477549035912689670677829907248103428),(1240,14905446628855839596585),(1241,454892702644117542),(1242,262473514794756239832709087236),(1243,101167217803412),(1245,1126021967399051474),(1246,463926291520200745),(1247,123314344747336099095494722),(1248,9076852027745121878164),(1249,990895282853150867),(1250,1126026915603955899),(1251,53332153114694),(1252,8560262142083107790981),(1253,140752589594784),(1254,7674638263316085088398),(1255,90713266470932),(1256,486444289657053225),(1257,1153058409375523029),(1258,77379886400858658216100000),(1259,35737685065760),(1260,9445786914167316676770),(1261,9445786914167316562080),(1262,1071984268622536753),(1263,1941596),(1264,9076816018191838306482),(1265,122058542899360),(1266,53332018872340),(1267,6174548021),(1268,3911169162470698262572),(1269,136904768659609),(1270,6174646341),(1271,81919790981188),(1273,125906430894253),(1274,136901345706132),(1275,414377898519330841),(1276,864790095776677928),(1277,1053946228801650850),(1278,864795044452089920),(1279,828761849185280148),(1280,382835108740366361),(1281,8707709976289488437393),(1282,136901815607460),(1283,16711663797),(1284,436896998315434009),(1285,463893304023654407),(1286,8560257638483614703761),(1287,1765446242529656878),(1288,2150158270771006118245127244169262),(1289,1053966021554659518),(1290,53332488675360),(1291,121502545141792),(1292,1121513967375269952),(1293,1153058410315186389),(1294,269902968788186869195566759980),(1295,1121531562716471480),(1296,990898033511268492),(1297,8560320698775009263749),(1298,1108016365720871127),(1300,238708374114467845),(1301,7674624745369370738828),(1302,8449599696438547349637),(1303,963862685744357416),(1304,990912327162527892),(1305,115460667506835),(1306,1745043),(1307,1040437078246555688),(1308,999887088206897294),(1309,136904768684185),(1310,1121489226686472340),(1311,292766963879641105),(1312,140754200363189),(1313,8302025743849005645984),(1314,990910679572062229),(1315,972895731307806868),(1316,121502545199136),(1317,1121523864994226360),(1318,7674638264415596716168),(1319,959366238378991749),(1320,1121523316177813639),(1321,7382720599),(1322,1108004270018969747),(1323,118761685827731),(1324,60480052568102),(1325,1107994922089595015),(1326,33551491928950896100589612),(1327,7382769751),(1328,30225949706249592599789572),(1329,108312969494662),(1330,8486452634594114289798),(1331,7969822193993922060423),(1332,9445746396616225038496),(1333,77379886400860857776226464),(1334,9445746394417134698656),(1335,9445746394417134690464),(1336,9445746394416664912032),(1337,9445746396066469306528),(1338,1564766),(1339,846777897163456665),(1340,8301827550826086908040),(1341,1126004373065261234),(1342,1108009218291196117),(1343,990895284665188500),(1344,9076843046387410083975),(1345,436900847075991577),(1346,70126147029240945290018964),(1347,140754200363177),(1348,1107986675349397639),(1349,127005942497415),(1350,1130533264211607716),(1351,999903582626250897),(1352,936845490254913671),(1353,8449437547608159715461),(1354,1108016912322150575),(1355,135252279730351),(1356,1040435979876712623),(1357,127006345199797),(1358,8560329700476370092167),(1359,12349390911),(1360,122058140147872),(1361,8117414159882596286597),(1362,56631627399206),(1363,887310292400414868),(1364,1071978770998018193),(1365,1040455223477338247),(1366,6494006103054195196039),(1367,633896030576466285619334971554),(1368,127558718603469),(1369,9076870068535266418886),(1370,12953518246),(1371,16711950520),(1372,532369834048249402894339637383),(1373,1957950),(1374,968391031967482004),(1375,846777897163571333),(1376,1747442840008957956),(1377,981897982156210240),(1378,564567155771016743521914978452),(1379,262468981064678267941168398340),(1380,2150190453584585897409895756611588),(1381,91812442480676),(1382,118761685926023),(1383,7121289990348714803263),(1384,6510305342),(1385,7822234720708013883476),(1386,436899747228819481),(1387,968371786755506323),(1388,968373436022988947),(1389,14429888659),(1390,3173137230899041058820),(1391,56631627497522),(1392,14429986997),(1393,490947890224078898),(1394,2150168177918171692144604718940204),(1395,53332421550148),(1396,53332421550112),(1397,454908646972080165),(1398,106115490029732),(1399,1837529677708247086),(1400,25389877416323669033009156),(1401,120960709206164),(1402,120960709206197),(1403,12064648055249806393410),(1404,1026918033095172228),(1405,8117540287063797440645),(1406,1117015317564457080),(1407,981902380337037398),(1408,936845490254913669),(1409,6494033124651959386247),(1410,15503909077),(1411,869298094323663008),(1412,35737349513248),(1413,9224480048822248685746),(1414,50583642480708),(1415,135254830145749),(1416,53332018855968),(1417,876604),(1418,65289336792998573841121414),(1419,9445746396616224669841),(1420,118761685901510),(1421,127008492937429),(1422,401455),(1423,6174711875),(1424,184668476852469765),(1425,122057536045198),(1426,876606),(1427,81915763957768),(1428,103366241058964),(1429,869295895299268629),(1430,1548380),(1431,32038895664264827462058000),(1432,1040450275608494216),(1433,3099395315889445421062),(1434,106115490029716),(1435,129207046414517),(1436,14899929301),(1437,118210453553333),(1438,1108013067185963183),(1439,981901280825409620),(1440,32038858743756181790359570),(1441,136354073288824),(1442,14430150751),(1443,56631425687559),(1444,53881573187643),(1445,876636),(1446,56631627227183),(1447,47833453633555),(1448,1824002384541089808),(1449,6174548027),(1450,7674638256168252850309),(1451,382828510462550021),(1452,59380540940324),(1453,262473817100029646078455365636),(1454,463924644064911430),(1455,463924644199129120),(1456,454917441185816581),(1457,59380540940356),(1458,1153045214430666912),(1459,184724061036560),(1460,55531578957860),(1461,14295769269),(1462,876638),(1463,6308765755),(1464,14942340134597927993410),(1465,990909030104334517),(1466,106115019087893),(1467,454917444675936324),(1468,436884902009765913),(1469,1639365245045014572),(1470,56631627014151),(1471,1044943978355630216),(1472,990910129817288885),(1473,454914145604223013),(1474,12953493652),(1475,14610298741271156064322),(1476,3726683693039495749671),(1477,1121517267924459668),(1478,1108007568822436055),(1479,53332622876704),(1480,1053948428160475298),(1481,103366442524835),(1482,74357498236003469619675302),(1483,106115221594275),(1484,7674633752568625479820),(1485,8560262142083711697029),(1486,1044953874564259973),(1487,127008492945623),(1488,1108004270019068111),(1489,8560262142083242008711),(1490,436884902143983641),(1491,1044953874094497927),(1492,70126110225840185393381574),(1493,436900846606229529),(1494,7969952822025031950483),(1495,8486470663837104537734),(1496,136905708208312),(1497,8523395679932774629508),(1498,1058430035071910020),(1499,8117490733720645304465),(1500,936844940499099788),(1501,70730019589193056174588066),(1502,959370086871089316),(1503,3800484178484821090336),(1504,15101304899),(1505,1468220762757849127),(1506,4021840609817492029444),(1507,292766964148019217),(1508,9076653869361316356265),(1509,10773389459995748507652),(1510,141303888740449),(1511,454914145603756037),(1512,7248289845),(1513,16846110911),(1514,1747456585514975276),(1515,32039559756063628331434021),(1516,1319612968828518444),(1517,828761849185116221),(1518,1153045214162182304),(1519,1035950524204638342),(1520,7248502869),(1521,756689958543065128),(1522,9445777926760882086064),(1523,1008923975550230568),(1524,104465954103431),(1525,131404995559591),(1526,8117414157133347389573),(1527,25390246427772384673071110),(1528,7785255666367503343748),(1529,6678527591384127406120),(1530,423386199231766547),(1531,8412674663849263308932),(1532,68915560935102388437680260),(1533,990912328840544404),(1534,1044961022799421613),(1535,140754200355000),(1536,756688860038086696),(1537,9445746396616225063105),(1538,1062977070912282788),(1539,1153058410315161784),(1540,828750302635237509),(1541,1121526065091354820),(1542,1108004270019092678),(1543,815243901531111464),(1544,15101239489),(1545,12752191527),(1546,414377900465627161),(1547,8560118005452407775367),(1548,1121531562716487864),(1549,1031448024491663570),(1550,1013430876867567764),(1551,1035925232349929606),(1552,1153051262550024368),(1553,999903583230230663),(1554,1031425481885761669),(1555,53332421566496),(1556,1153045214564909216),(1557,1153045214564901024),(1558,52232909922324),(1559,391859901389250585),(1560,17614299395585093018868970260237697028),(1561,5192876272810820787438569567510676),(1562,5704925261),(1563,990910679573217413),(1564,6510256195),(1565,972895729361166471),(1566,19949194593122984313012228),(1567,1040435979876712614),(1568,815244452025278612),(1569,1153045214564942039),(1570,120960776315013),(1571,7248584771),(1572,47834460635158),(1573,9076870068535266394319),(1574,6510272579),(1575,1071984270166999255),(1576,5839020054),(1577,127005942497449),(1578,972865490711117957),(1579,55529833930793),(1580,1031443076219551892),(1581,70126147164355531113824388),(1582,72241878047170970334658756),(1583,972878685924434068),(1584,1013411082570825881),(1585,1013431976714764448),(1586,136905707823257),(1587,136904097587413),(1588,118757524668561),(1589,1153058409308528856),(1590,972894631594926228),(1591,292768063391268881),(1592,7859141737249454194841),(1593,140754200355032),(1594,9445746397716005126337),(1595,8302007727800557535380),(1596,972878685320454279),(1597,136904768757975),(1599,9445804950007913455761),(1600,579414275993158905325264584857),(1601,1044953874698895496),(1602,10773348927599706152964),(1603,981897982155816976),(1604,15101255815),(1605,1153045214564819104),(1606,8302034753247350726816),(1607,1153045214564941984),(1608,990910679572709523),(1609,1153052362330136784),(1610,1013428675763445908),(1611,8302025743848535875744),(1612,71335183677961894102401192),(1613,10847149439983603220486),(1614,1013431976714764496),(1615,1013431976446263501),(1616,68916741540235554669666452),(1617,35737685082148),(1618,1013411081496985736),(1619,923334691372802184),(1620,122602056712224),(1621,1062977070777794597),(1622,135251876954175),(1623,127008962560169),(1624,215426352397799688820620312580),(1625,1044953874564677768),(1626,135254628827351),(1627,972894631594852505),(1628,131407076245681),(1629,70126147096801536703266948),(1630,959367887847833764),(1631,1044958823105200264),(1632,136904567357609),(1633,6510256188),(1634,1787985130246430726),(1635,981897982155882520),(1636,262470492037476332793661726766),(1637,1053966022494265479),(1638,1837524728295251974),(1639,2150170650171030010138756093460486),(1640,7600927857560291246223),(1641,6174449709),(1642,828750302635262097),(1643,1013428677710069965),(1644,127008023134361),(1645,53332153114644),(1646,3984951630216428855321),(1647,9076667380160198467753),(1649,6174548013),(1651,1810492),(1652,262472003526792244406432153644),(1653,436900846270357521),(1654,1022438075987951764),(1655,12349464742),(1656,12349464745),(1657,1116976830227726456),(1658,262463237744553761983627837444),(1659,16711999641),(1660,8412679160296561352741),(1661,71335183682455599869984942),(1662,1071984268623061157),(1663,32038674249289998237229062),(1664,1008926177124515936),(1665,262470492037476332790507159556),(1666,3911155635727890817070),(1667,122060287959250),(1668,122060287959187),(1669,135252078354585),(1670,116011430297753),(1671,8707908163811694452869),(1672,103366241099940),(1673,968361891083747473),(1674,19949194593124084025966596),(1675,119687567288493311217205314),(1676,1648378493358686257),(1677,1031423832416788613),(1678,990909029164458132),(1679,120960574496901),(1680,8117526774614708363397),(1681,136904970018912),(1684,6510272574),(1688,262474119257666047147430658054),(1689,1112492474403037317),(1690,972878685320454291),(1691,3726656680787848798228),(1692,30830486412040401280090116),(1693,611611295115500423226699612325),(1694,855785087491711012),(1695,127006345150630),(1696,1058473471150293160),(1697,53881908641811),(1698,828750302635163781),(1699,1058445428503257222),(1700,972883633122779284),(1705,55531914371117),(1707,968375085223280776),(1708,1108009218291196114),(1710,10773132750418941878293),(1712,118759403815065),(1713,53332018733109),(1715,855787843787800717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676027,get4 s2676027 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676027 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25720abc51d0285 0x14cc452821981de 0xc9c43b86c506ca 0xcb44018a4110c6) (w 0x87635b832b109a 0xcac10e8d411185 0x1adc363421d9482 0x87e375821d843a)) (q (w 0x16ba110c32d11f1 0x60c2b4868d0936 0x21dc03086450c8e 0x22941108803043e) (w 0x1adc3658d23143e 0x25121d0c321060f 0x126c11088030306 0x191432380610d1a))) (q (q (w 0x29721d5c21f10ee 0x265c42645a18ac6 0x134435882cf0656 0x358c45283ab1162) (w 0x192c1d0886306ca 0x192443b83070d82 0x350210fc21f043a 0x87c46183a10656)) (q (w 0x1ba445d421f860e 0x87631a821d043e 0x24a210fc1090275 0x143c45843078a7e) (w 0x6042d685810b12 0x104c21084bf0fca 0x191c347849b0d16 0xe8645d80610c8a)))) (q (q (q (w 0xe821d5c1bf0bd9 0x1914323868f0976 0x108640183a180c2 0x2e1c3c385630b51) (w 0x22c22dac8910c7a 0x16042c488a51672 0x6042d785ad0ad2 0x1a3424d84bf0fca)) (q (w 0x22ec322864700c2 0x176a325c8770dde 0x1daa342c5df1796 0xbba343c0cd014e) (w 0x197c37046c185a2 0x3ac1e946c58b16 0x2cba3c6ca0105e6 0x28a42678181163a))) (q (q (w 0xb4416986f900da 0x224431e87710f1a 0x158c3b7482b838e 0x16d45c387870946) (w 0x193c328882b0f26 0x71c4de8b591416 0x16d636288910c7a 0xc6c3a68d3b05f9)) (q (w 0x13c2c486e506fa 0x23242da886306ea 0x18e430f88c3109a 0x1bbc45d864b0c56) (w 0x200c12588770842 0x16d61c98bcc8843 0x15e42cc85190b79 0x192e39681ce8a33))))) (q (q (q (q (w 0x1eba3b7c5651619 0x17e4109482b8dfa 0x23e637f89b0919f 0x24760e182a7042d) (w 0x17245be85011935 0x1a3425d86f09253 0x18432286470c72 0x1c0a496c21d0726)) (q (w 0x1b403480c90d0e 0x1a1e030889100c6 0x8522dac21d0b69 0x18f437f8ac91362) (w 0x2df40678b611122 0x17240978131123a 0xd9454f839e928b 0x50c59b8863067a))) (q (q (w 0x50e10e839304a2 0x8624bcc0ef05e9 0x81418c421986ca 0x1af4128837d1912) (w 0x694580876a935b 0x1b942c08d091246 0x86443182d9135a 0x1842908143114a)) (q (w 0x3544a2806f0fca 0x50e40188c9109a 0x14b449b8a350ed5 0x26e62b284e8935b) (w 0x18f447289af024a 0x4aa4f8c4c51122 0x1e0c3a9811901ce 0x1a6c4f8858d0b1e)))) (q (q (q (w 0x229440384c50432 0x3240538409135a 0x1f940a188b10332 0x18c036806900de) (w 0x18f422680d5128a 0x172442680611122 0x218a0a1c8031192 0x22943b5821915b6)) (q (w 0x18458085191912 0x14660bf87e502fa 0x140c09385f90429 0x193c3cd85470a0a) (w 0xe5c32f86d90dae 0x160437286e10732 0x229429685790b7a 0x22c40be88910c7a))) (q (q (w 0x2d022a3c8bb0a32 0x1b9446b83810232 0x39c09649458c7a 0xf442ef49ad8232) (w 0xfbc5524a278392 0x163c3c34b3983e6 0x26b44a286f90b1a 0x201c448863d123a)) (q (w 0x163c21f42198432 0x1a1c4f88c2d123b 0x289c59c82190252 0x151c40384c50d36) (w 0x1f9458085191162 0x18f40a1817d02fe 0x22ec42680611122 0x230c40188c90b92)))))) (q (q (q (q (q (w 0x12ec346862b0c3e 0x191c49685b51176 0xe8421080610c8a 0xbc2ef41439006) (w 0xe86077897a8433 0x2892210c5211485 0x1c940c345198d72 0xdd45834547887e)) (q (w 0x1a1e39e8a0e8b6b 0x200e29684bd0b79 0x1c0a496c5450da9 0x1b5a4a2c1190236) (w 0xc7446949f186c2 0x10d60c18434941f 0x16f2512c3230769 0x1af453e4a438a5a))) (q (q (w 0xe041bf874494fb 0x28961c58a2496c3 0x14ec63c8d470275 0x50c0ca8143063e) (w 0x31f65be8c48979b 0xeba670c4c51869 0x14ec09d4ce586ea 0x349629d81429a47)) (q (w 0x2b22693c0f90285 0x85c10a81c50382 0x22ea695c8910c7a 0x28c0b24d2d9a4a) (w 0x7b469f88c89a5f 0xdf41bf82151a56 0x31a43f248c9873a 0x4e403188c9055a)))) (q (q (q (w 0x1dac06682e11a4e 0x2f34431819506ca 0x21f2464c84d0286 0x224431e82f50382) (w 0x4e403a8d2e9a57 0xe741c08d2b01c6 0x157c0a184470496 0x1d409c4447808e)) (q (w 0xab443e87e501c6 0x11c22382a7163a 0x1b64448863d1192 0x2f34431819506ca) (w 0x50c194884d1a4a 0x1b642af8d25006a 0x2f34431819506ca 0x2c7469540358286))) (q (q (w 0x23240718047088e 0x213469689990276 0x50c01a81950db2 0x94c1bd886306ca) (w 0x22ec43b8bcd0496 0x2246693876a888f 0x4fc4cc813b00f6 0x65401a84471a5a)) (q (w 0x94c1bd88770286 0xd645d8bcd0496 0x266409d8a671121 0x28b2125c143061e) (w 0x349412542538226 0x50c19281ab0716 0x224603a8954888f 0xd645d84470069))))) (q (q (q (q (w 0x12fc2d681850fc9 0x1bc434780350936 0x168c03086450c8e 0xe4c10e80350b12) (w 0x111e0c48142843b 0x81435d8c0912a1 0x5ec1878cd100b6 0x113412883250716)) (q (w 0x92a323c1430326 0x1b642b488a50a6a 0xd403083af06b6 0x64c1c58143064a) (w 0x87610e88770286 0x127a125c0851a89 0xa242fe449f8ad6 0x2b6c3b548bb8506))) (q (q (w 0x4dc3f280570102 0x50c0be81850176 0xdf41cf80bb806a 0xb6418f88d3062a) (w 0x87445886bd0286 0x844167823c9193 0x2146ab423d85de 0x7ec178876b01c6)) (q (w 0xc4c18782cf05c2 0x43409e4a2d8652 0x230c3158d4094cf 0x21344648863038e) (w 0x237c5a84bcd90ee 0xab44d8811f0b5a 0x2dbc5e6823d0732 0x87445886bd0c7a)))) (q (q (q (w 0x2324431803506fa 0x50c516884d10ee 0x218c10e88b10d7a 0x1b9443b837d1192) (w 0x14a42068512847b 0x71c46185ed0bd2 0x192432282ef037e 0xb3c10e88b10286)) (q (w 0xc9459d831310c6 0x22c40a186bd1a1a 0x18f6426823d043a 0xcc4030817d19c9) (w 0x15a445246458286 0x19142d5855f1296 0x18f2322c0350286 0xdf4322463d86fa))) (q (q (w 0x191611e821d1162 0x21417880e31269 0xc4c0fd82cf12a2 0x22c41be86bd061e) (w 0x50c31e8337043a 0x8f63228863047a 0x1b9231ec52918bd 0x2ec5c7423d847a)) (q (w 0xb6418f88a5062a 0xd40a186bd166e 0x61468987e48177 0xd601a814302fa) (w 0x87445880bb10c5 0x2ec1b2823c8177 0xb3c4e740bb90ee 0xca40fd87a50452))))))) (q (q (q (q (q (q (w 0x8a60a1807b00c2 0xc94322c18d0de9 0x8f41ad814300c2 0x67c10f40618176) (w 0x2cc0828c688177 0x94429489230ed6 0x8744588143089a 0x5ec0a380610b02)) (q (w 0x16041be844702ee 0x31bc3f240b380c2 0x21c0828b15006a 0x3424491850f0ed6) (w 0x22c40a188350a52 0xd60308581043a 0x87e0a181051769 0x136411ec2e11465))) (q (q (w 0x111e0c28c6e84a3 0x21dc42680b30069 0xd42c08646806b 0x41c31e403580c2) (w 0x87445881430666 0x8a410f4061806a 0x50c194863d01c6 0x218c01a821d1162)) (q (w 0x11fc618403580c2 0x1a408d812c80c3 0x50e02a82148167 0x141c10ec3f3009a) (w 0x1d5c21f877b128a 0x44407f87aa843f 0xcce0298d148453 0x2c26288d70a06)))) (q (q (q (w 0x1b3c1c78358889b 0x27ec12a8021028e 0x29c05480ab0f52 0x18f601a880905b2) (w 0x1b82323cd310a0d 0x97c3a2464988fe 0x85c37f82830682 0x46c1d183a5042a)) (q (w 0xe9237ac123024a 0x84409481d304be 0xfbc283476b842a 0x2c323d2c9450e06) (w 0x1ddc21f83d50a8a 0x8540248c488fcb 0xe720f9c1f307de 0x20d63a983470686))) (q (q (w 0x1314426c6ff0d36 0x7cc07380ed10c7 0x48c11348778b92 0x21dc58f8c51188e) (w 0xf345bb84e6844f 0x1d0e3a1869a90ef 0x120452c48a58482 0x177c3c389af0412)) (q (w 0x1d145a984e50aca 0x172415082a7098a 0x39c07686f90dfe 0x3b42628013114a) (w 0x2a92458c5c901ce 0x22c41de83bb1712 0x13142e48b3910ee 0x82c52c48c385ca))))) (q (q (q (q (w 0x2d72464c6410b4a 0x2d6249ac9af07da 0x7c410588f30ca2 0x8440e18a5c92a3) (w 0x16944a849cf94b2 0x1a6c16a89cf0416 0x235c283847d0b92 0x15944318119135a)) (q (w 0x82e59c85c9098a 0x13a422e83bb05ca 0x254626284eb07a2 0x273e2c786490a05) (w 0x231c2628565043e 0x2c361f78c7c945b 0x1c24039c17f00e5 0x4644d6843f0256))) (q (q (w 0x2c344d788630b1e 0x11741dd82e50aca 0x131427583d109d2 0x1e1a431c5c91096) (w 0x4c37c88a5126a 0xb5434d4935898a 0x141c106847d129e 0x24d408c89ad11ae)) (q (w 0xeec2e48b390aca 0x13ac1e884e908ba 0x28b24d7c2a1098a 0x13a4275845d0776) (w 0x13ac1e88951098a 0x2dbc47c4951898a 0x160446b81190236 0x3fc07048f9918e)))) (q (q (q (w 0x1ef401084db02a2 0x32c05380970136 0x109420b8aa90192 0x10220a8c0350ce6) (w 0x10ac0648493014e 0x10fc2c786e4882f 0x4b409889450732 0x15940a8841700c6)) (q (w 0xb6447c8c8f0b7a 0x231c45b84bb0332 0xa7c15689af0fc2 0x157c17284fd12a2) (w 0x13a422e83bb0796 0x54626284eb07a2 0x10b421584bb0a81 0x46c2eb884c882f))) (q (q (w 0x13144d6812d042e 0x842212c3d10776 0x190c2eb87450506 0x20d41a083670d36) (w 0x49c37f83a3074a 0x105c1f585070232 0x187c212806300d2 0x48427e84df0d7e)) (q (w 0x13ac1e883bb0796 0x11f43244425898a 0x19ce2c785028a83 0x1b5a426c2e50849) (w 0x1ccc0fb82130bb2 0x4c408d839b0dee 0xf441dd89ad025a 0xd1c34d48f98542)))))) (q (q (q (q (q (w 0xd7c36b839f0ba6 0x46409386ff0e8a 0x105c2d283eb0a0e 0x23e40318069041a) (w 0x13f426f86bf0c3e 0xf441dd83cb0242 0xa9c2f884c509d6 0x5460a8884d0542)) (q (w 0x82c10f8425118d 0xf44274845d0776 0x11f461684c509d6 0xfcc2d28af68417) (w 0xeec10589af041a 0x131427584e908ba 0x4b4034847d185a 0x336c0a8420b8a0e))) (q (q (w 0x10fa106c86302a3 0x212c0968945139e 0x10964a2891c843f 0x105c1f585070a06) (w 0x187c2b2821f00c6 0x48427e84df0d7e 0x13ac22e83bb0796 0x212442584c509d2)) (q (w 0x13ac1e8820d043f 0x1d3a106c151098a 0x141c09583ed02fe 0x1c2c58689350232) (w 0x87c2e48b4d0aca 0x13a422e83bb05ca 0x212c26284eb07a2 0x89c0a8c20d02a2)))) (q (q (q (w 0x8360a888c305ca 0x1c0c28380690285 0x11f410e4143928a 0x87e26288d70a0e) (w 0x1ccc0fb823f0de9 0x49408d82150dee 0x13140a18781043e 0x16f210fc0e701da)) (q (w 0x16040c784178022 0x220c281855f0976 0x87c26283bd163e 0x10ec5b78740843f) (w 0x10ee262850307e6 0x163c3a7cd190dc5 0x190c452484d96c2 0x1f0421d884d10c7))) (q (q (w 0x1be437f80130f02 0x3b417284c50e06 0x10ee15082a701ce 0x1d3a461c7bb0e9d) (w 0x21dc3ab474f8f82 0x19941a487b90d2e 0x1c8c3a381450dc6 0xe6c2c68b250e9e)) (q (w 0x141c097847d0732 0x10ec08d806911ae 0xa8415380e7098a 0x160420b4145843e) (w 0x140c2af84bb034a 0xef458f88830faa 0x131410f82ad028a 0x1bd45b789b0828b))))) (q (q (q (q (w 0x5441068144834b 0x89c43b88b0828b 0x131462685c91672 0x11dc2b08786841b) (w 0x16b428188df0b56 0x11642d7421f898a 0x87c2c38d17137e 0x251437c801310c6)) (q (w 0x89e0c184c50236 0x4bc2c380691a71 0x131411388d70a0e 0x5141068c390306) (w 0x54407380ed05ca 0x2dbc3a9869a828b 0x1bdc37f87331252 0x13142e4883d0236))) (q (q (w 0xd262c6843e841b 0x83446b850707da 0x13142e487a510ee 0x3332106c84b107a) (w 0x105e26285030c92 0x163c425883d0691 0x46c4a28807082e 0x3b4073820d107a)) (q (w 0xd260a282e502a2 0x2d8420bc6510dad 0x182c32e86e3072e 0x1e0c41a869b0b8e) (w 0x212c41e861f0b1a 0x136c010443b8d76 0x1fa40ba80e10156 0xa7c58087a9028e)))) (q (q (q (w 0x5fc3e784bd0876 0x11c026812f02fa 0xfac23e88071a72 0xd2446b85070b02) (w 0x1314422820d1092 0x39c07680e305ca 0x51416c8151107a 0xf34273420d806a)) (q (w 0x160c38189bf087e 0x235c283804d0b0e 0x8340c18227025e 0x39c0a2883d1096) (w 0xb94262815101da 0x3b423e8d38828b 0xd1c372415181ce 0x464172869b0ea6))) (q (q (w 0x1bfc26285c911ae 0x46c08c85c9144e 0xd1c3a9420d91ae 0xd263248d38844f) (w 0x131428184eb07a2 0x83446b811b0232 0x85c13e81f68877 0x15ec56145618426)) (q (w 0x3b41a445838ae6 0x46408d820d0876 0x83626288d70a06 0xd2625e86ef0b81) (w 0x11f42d388c90a8d 0x26b4283812b00de 0x13a461689350232 0x2ce4106814505ca)))))))) (q (q (q (q (q (q (q (w 0x13142e48877144e 0x39c2c689348877 0x2ce451388770876 0x83417284c50b92) (w 0x4ac4a289be8877 0x131427485a70b0e 0x1c0c034812c8a8f 0x241f94587928a)) (q (w 0x25142c3877b0a0e 0x1bd62c7843f0eae 0x13ac22e8c2d10ea 0x1b8a391c4c509d2) (w 0x80c61f874f86fa 0xc1408880ff0f4e 0x6fc16c831b06ea 0x1bd432085a5118e))) (q (q (w 0x30b422e83d10e46 0x1bd626284e909d6 0x141c391c0550425 0x15823eac11b00d2) (w 0x1bdc2838733024a 0x3b426287d502a2 0x1d443ad415181ce 0x175c36d869b0686)) (q (w 0x1d462a284e70bb2 0x89c1a085d50dad 0x2c743a286650dc6 0x1e0c0a187b90386) (w 0x3b43f4c43f0eae 0x70c3a8880710ea 0xb9437a80e702a2 0x10ec0a2858f098a)))) (q (q (q (w 0x163c3f44751841a 0x1314272875d0b1a 0x2e0c0a880e701da 0x1d764038151098a) (w 0x1d4437a8b7502a1 0x5460a2820d0876 0xc6c2758b2b0bbd 0x5441dd83c110ce)) (q (w 0x24d20a8c145098a 0x13a427583d10aca 0x46441e82e5098a 0x1aec42485c90236) (w 0x21dc4d2838b0e9a 0x1d3435d88490b92 0x20ec26288d70716 0x308a106c151028a))) (q (q (w 0x69c5628c0f0716 0x20ec18d85d106ea 0x13a42af8581028a 0x13ac1e88547108a) (w 0x20f4106884b098a 0x1bbc61943c182a2 0xc144c581a702b6 0x2f9c01a85d106ea)) (q (w 0xc6c10683c101c6 0x5440a2883b09fa 0x54608c8a60828b 0x140c106c3bd0236) (w 0x7b430743c188ba 0xac01982130c32 0x21cc35d85cd0782 0x21c4262850307d6))))) (q (q (q (q (w 0x1bd62fc86e08877 0x298401580330426 0x235c08d81190876 0x13ac22e8503077a) (w 0x1b9a21dc4c509d2 0x84c10b85f90732 0x2984015803316ae 0x1ebc5bd4751877a)) (q (w 0x21de2b287e98eaa 0x2dea3a8c45d0ea1 0xe6c39982a70f32 0xcc5ab8561042e) (w 0x10ec3a883c10056 0x140c27484eb08ba 0x235c08d8119098a 0xfb461a8c308877))) (q (q (w 0x131428183bd0ea3 0x85411981f69163 0x8ce2b08c8503a6 0x8cc00988631161) (w 0x1bdc39986ff0e5a 0xb942628503077a 0x46c37f81a49163 0x49445841a58232)) (q (w 0x4640a2843b01da 0x2ad221dc8d70236 0x22c610981ed0636 0x13ac1e0802b0066) (w 0x232626288d709d2 0x1cb443187510465 0x1bdc37f80130e66 0x10ec46480ed024a)))) (q (q (q (w 0x140c08c811b077a 0x51417284c511ae 0x4641dd8a608877 0x1b8c2fa869a8ea3) (w 0x33a42fac3410686 0x1c940c382a910ee 0x131443a858f087e 0x21da464c27d0b4e)) (q (w 0xa9c58988f98b1e 0x84c1dd88c90736 0x2d5c0158033042e 0x30b4059845d0ea2) (w 0x1314274814509d6 0x163c3ab48c98876 0x1584399873710c6 0xcc08c83bb1192))) (q (q (w 0x13a422e87510056 0x51421d8c2d0166 0x232626284eb05ca 0xaa447985f510ed) (w 0x1cec3928561030e 0x9f42d384c5087e 0x23220c3c2170426 0x1d4401580331162)) (q (w 0x13ac22e80b3028a 0x10aa2fac4c509d2 0x22e43f184bd0c56 0x1bc2d389b51182) (w 0xfac23e806300da 0x17d4283812d0256 0x30b41e583bb08ba 0x51426284e909d6)))))) (q (q (q (q (q (w 0xd7c5bd45f58876 0x1f962c787e48e4b 0x131400988630e06 0xb9408d80ed01ce) (w 0x5142fa843b0ada 0x27b408d87509163 0x51426288b109ce 0x318a458c5f501da)) (q (w 0x220c464c18f0022 0x2c7c2af85890b02 0x1f52458c43b1162 0x1cbc0a18703190a) (w 0x21d42b6843e8287 0x4c0e987d49253 0x24d611c88630e56 0xe6410985f90dc5))) (q (q (w 0x1a6a4a8c72d190a 0x8544d6c8350bee 0x11f437f8d3912a2 0xe6439488c292a3) (w 0xfbc3ea821d190a 0x141c23e812f12a2 0x2d2210ec1430f02 0x2d84371839f0be6)) (q (w 0x1daa3eac2a71362 0x34e439687d5135a 0x87403481290dfe 0x50c49a8929043b) (w 0x51407680e718a2 0x22c4283847d05ca 0x17d421d8545098a 0x16344f6843e8ed7)))) (q (q (q (w 0x10ec283847d10ea 0x39c4588c510286 0x139c17285f501da 0x1dae0a284c50ed6) (w 0x24d4283847d0439 0x131407680e718a2 0x17d4458843b0ed6 0x85210ec2e5028a)) (q (w 0x87221dc213190a 0x298210ec5f5134a 0x54c06145f588ba 0x303c4b180a702ea) (w 0x18f4591476b8f9e 0x7840a4809b04aa 0x18f6181815f02ca 0xb5c34d85f30cc9))) (q (q (w 0xa241e7843f0f72 0x159437086e508fe 0x212c41e82e516de 0x140c27484eb08ba) (w 0x235c08d8119098a 0xac53043cf843a 0x212c41e84248fab 0x131427484eb08ba)) (q (w 0x22c610e83cf185a 0xd416c88090c79 0x27ec1c88a8e8c7b 0x1f3c25e876b0c7a) (w 0x94015813102fe 0x51442388091162 0x1314274855f09d6 0x8740c783cf0b02))))) (q (q (q (q (w 0xac4da463d806a 0x1dae283812d08fa 0x151c2d3802b0261 0x151e26284eb09d2) (w 0x1dac2a3863d1089 0x20f40a283cf185a 0x13a4275845d1096 0x5ca1e7c21d098a)) (q (w 0xa2c02d82550292 0x2c1c18789f3181e 0x202418d8b350716 0x1daa2a3c03506ea) (w 0x13ac22e88d7185a 0x151a31ec4c509d2 0x211c1e7883b031a 0xf521e7c21d028a))) (q (q (w 0x151e3bb84e513da 0x20f426280610dc1 0x15b426285031096 0x186262854709ce) (w 0x20f427289ed14c1 0x212c41e87e48a8f 0x1842a384e70ada 0x20f408d8945098a)) (q (w 0xf3c07380ed028a 0x16344da4061843a 0x27b423e884b107a 0x1394262850711ae) (w 0x1841e780ed028a 0x8dc4264547843a 0x31434d873f106a 0x10fc3c387b90f4a)))) (q (q (q (w 0x212c41e87570f06 0x151441d850708fa 0xb942a384e70ada 0xf3c07380ed028a) (w 0x874262806111ae 0x1844d283ce80c3 0x51636982f480c3 0x10fa10eccdd038e)) (q (w 0x87443083cf8c92 0x13a4275845d0aca 0x131428183bd0b0e 0x21d22a3c8d70232) (w 0x192631f858797a2 0x13ac46b85470781 0x1b9a1e0c4c509d2 0x29d418745478bf2))) (q (q (w 0x1f961cc86e48dcf 0xcc10981ed0dcd 0x131427583c10056 0x21840d28850906b) (w 0xcf441a80ef01da 0x131428183bd11ae 0x69635f812100c2 0x21841de8565079d)) (q (w 0xd041448382906b 0x213636c86e10dca 0xe4c40388b1906a 0x10ec37a82329187) (w 0xf0407781251186 0x1bfc39987610e5a 0x46c08c89450dee 0x131428183bd11ae))))))) (q (q (q (q (q (q (w 0x1b842fc8560824b 0x131428188350e76 0x11fc47942338426 0xf061de86e116da) (w 0x280417a82d106d2 0x85c13e85650466 0x13ac22e80330426 0x494076806d09d2)) (q (w 0x235c281811b034a 0x1daa092c061098a 0xeec05988610ea2 0x190c169869a834b) (w 0x8ce096863d0faa 0x82c212c8610849 0xeec616821d10a2 0x131427484eb08ba))) (q (q (w 0x542105c061024a 0x69411983bb0166 0x11741dd8c2d0166 0x54626284e909d6) (w 0x4b403783490fa1 0x87442d81a7084a 0xeec22e81510416 0x13a42758c2d0abe)) (q (w 0x4942c08061098a 0x69637f875282a3 0x214c4a2858d1239 0x1e943ae420b90c2) (w 0x141c23e858d087e 0x39c26288070416 0x82e077886110a6 0x16342c78ce1087d)))) (q (q (q (w 0x82c0a18861043b 0x1840778853024a 0x50e262815101ce 0x2144153839b11f1) (w 0x163c0c3415190c2 0x1c43081510726 0x4945ab8c2d0002 0x85c1e884e908ba)) (q (w 0x131407684eb0066 0x5460a1806d00c2 0x15820c3c87519d1 0x1cf424087330bf6) (w 0x84c10b827d11e6 0xe2c69f88c68417 0x61c10586410bf6 0x1a5c168839b04b6))) (q (q (w 0x54450082f5059e 0x84c10b81ed04fa 0x4b422e80330a02 0x2d5c27484eb185a) (w 0x1c00080ed00da 0x1e26281250286 0x1be44308123043d 0x46408d8cdb01da)) (q (w 0x235c2628503077a 0x49407789e4824b 0x1c092c589098a 0x72c17a400780c2) (w 0x2d84372414386c6 0x61e22e820c82a3 0x26e2106c3970dc9 0x1314003883901de))))) (q (q (q (q (w 0x117442583cf00c2 0xf444a2850309d2 0x131441c80ef09d6 0x1c41e806111ae) (w 0x1b9414483c0843f 0x15941b482338dc2 0x28041a4c2f505a2 0x140c10f81870066)) (q (w 0x13a4275845d11ae 0x184262883901de 0x1340394187800e 0x2514283812d0256) (w 0xf4448e80738e12 0x13ac22e884b107a 0x61c61684c509d2 0x18441c80ef1076))) (q (q (w 0xd9417a421f800e 0x163c21f89450066 0x20f441d821f0c7a 0x13a4275845d1096) (w 0x3bc0c38c2d098a 0x87e03080071072 0x1c0c1f982d315bd 0x1df4283812d009a)) (q (w 0x163c21f8787128a 0xf4461684e908ba 0xf0626280ef09d6 0x18441c884b107a) (w 0xc621e7c187000e 0x51c35d87a900b6 0xb3c34b8c9b1092 0x251401280331402)))) (q (q (q (w 0x247408d883d0e76 0x66c1c5817702f6 0x87c1e7863d0a02 0x21140c38581185a) (w 0x13ac22e884b107a 0x1c41c80ef09d2 0x3bc66d8061098a 0x18600380611072)) (q (w 0x28420c3c7690705 0x80c69f421f8512 0x10961b38416879f 0x1df406b8adf07e5) (w 0x11fc21f87870e06 0x2c2b280530dc2 0x140c274845d00c2 0x131427583d111ae))) (q (q (w 0x1bd625d84268bf3 0x6846b047518c3e 0x4c452475d923e 0x17e4321869b01ae) (w 0x13ac030800b07a2 0x235c262850300a6 0xcc4678d308bf3 0x1b8423f89b50056)) (q (w 0x14c22e800b0aca 0x13ac46b84c50a06 0x21ca3b4c4c509d2 0xc541be86bb0a8e) (w 0x7b418f82d9061e 0x151e262850310a2 0x1594479835f10ed 0x1e64392873c8fab)))))) (q (q (q (q (q (w 0xfb42b087330e4b 0x84c13e82a70faa 0x11740158033042e 0x1842fc8768906b) (w 0xe36192838c8bf3 0x23ca2fccb6d0bf1 0x1d023b4c3ed03e2 0x80c3074877998a)) (q (w 0x1a7453a8312914b 0xe240dc82549187 0xd41898315070a 0xbc2a38212919f) (w 0x14c0058d15004e 0x1fc446b84c50a06 0x2c822a3c0610bf2 0xbc10b48f9804e))) (q (q (w 0x1c0408e491d804e 0x14c067891d1362 0x151c5b68b6f1a2a 0x14c2fc80610016) (w 0x151e46b84c50a06 0x17e248fc6430d35 0xb942a382e5134a 0xa8e15187409253)) (q (w 0x139c28180310665 0xcce00584c511ae 0x24d60e0836305e9 0x2c4a8c0f11305) (w 0x260e12e821692c7 0x140c029800b1249 0x348a4d6c8d7098a 0x6ac07189af864a)))) (q (q (q (w 0x17e43f7885b0a8e 0x8ca2a3c92900c2 0xb4c178856506c2 0x140c0e281c1135a) (w 0x131427484eb08ba 0x8cc1a482f28467 0x13a4275845d0a06 0x14c0058951098a)) (q (w 0x151c46b84c50a06 0x11fc3c1423380c2 0x2db437286e1044e 0x1cdc46885608693) (w 0x151e38b871b0eae 0x1d043b487350ac1 0x151c08e48d18426 0xbc2738ae70ace))) (q (q (w 0x2c22680270062 0x1314281805316da 0x1842fc88d7019e 0xd04372444d8466) (w 0x2c4a88cda8a8f 0x235c262850300a6 0x8ce1198061089a 0x26d43b683ed0361)) (q (w 0x6c622e869b07aa 0x11362b685650f0d 0x84a151c2a90545 0x1d04151827d0e0e) (w 0x1b02151c00b0df2 0xa8c10842a986c2 0x13aa151c00b1592 0x2922b3c4e90bea))))) (q (q (q (q (w 0xcc418240a5850e 0xcc629d8c28850f 0x84a2fac04d0e45 0x17d428380510092) (w 0x9be01e826e8beb 0x17e60dd81b90621 0xf443fa82d30e05 0x13a4275881505e6)) (q (w 0x11f465846c1838e 0x1b041e882d30e0f 0x2c26284eb05e6 0xb4415146c1838e) (w 0x24d43798bd48e47 0xbc416982f5038a 0x1ebc15086fc8feb 0x1240288653042a))) (q (q (w 0x1fd44da847d0a0e 0x2c4c0e282d10dae 0xd9449a82f505e2 0x2c1698a608feb) (w 0x7c452e86009253 0x3163c388f3018a 0x3124a8c1f10c01 0xd840d8869b0b1e)) (q (w 0x247c17982f10382 0x30b4274856d1252 0x316262800b09d6 0x2c4c494c58f1369) (w 0x26b62fa800b05ce 0x18041ea87750181 0x1a6c283848100a2 0x26b448f81b1136a)))) (q (q (q (w 0x30b4274856d018a 0x316262800b09d6 0x6ac3718325159d 0x190440088b910ea) (w 0x6c4468820a8363 0xd6c1b4829f04fa 0x84c10b869705a2 0x71401582f305ea)) (q (w 0x15b43fa80c50002 0x13a42758c2d0ad2 0x2982062c4c50016 0xba427286db08be) (w 0x3c426282eb0bea 0x11320d8c00b01d2 0x13142fa86f90e0e 0x82e00580e901e2))) (q (q (w 0xba40d884e71626 0x6c606284c505d6 0x247c00580050439 0xbae06284c50362) (w 0xbac2fa82ed0db1 0x8cc06284c509ca 0x47428342eb80c2 0x10fc38d860188fa)) (q (w 0x2c26280050026 0x1fa2002c0e901e2 0x1514262891f0016 0x704176858f0ada) (w 0x247c17584e70416 0x8cc03080c50362 0x19443914013898a 0x34e42e48b590d36))))))))) (q (q (q (q (q (q (q (q (w 0x1449284390a0e 0x17d436080f101d2 0x4c0e388070b4a 0x8cc030800b098a) (w 0x3162c482328027 0x10ec1ea87750e59 0x11f4283804900a2 0x6c600089b50002)) (q (w 0x82e018800b1369 0x6944db81bf0be9 0x200448f831f01a6 0x696071800b0482) (w 0x26ba120c1951a45 0x216c3f7885112e2 0x1b0630a85e685d7 0x1b0236dc2610421))) (q (q (w 0xd412a46c18b9a 0xe1e01a838684ab 0x2702383c0350f99 0xd44ec471b806a) (w 0x119e01a84668e47 0xdba3e6c03513f5 0xd4509436f806a 0x9ae01a826a8fd3)) (q (w 0x29aa3fac03513a9 0xd440748d1806a 0x259601a8964901f 0x624d6c035155d) (w 0xd400e4019806a 0x8601a8020803b 0x2e424d7c0351775 0xd44ed49b9806a)))) (q (q (q (w 0xcfe01a833e937f 0x332a498c0351261 0xd413949c1806a 0xd601a8c8084e7) (w 0x2492062c2070189 0x2182492c00b019e 0x12421d41a5834a 0x1cac23e850700a2)) (q (w 0x69438787130eaa 0x2c004800101e6 0x141c23e8d3080a3 0x1802492c00b124a) (w 0x1ccc39c87570e02 0xc013802f0ac2 0x1806028800b124a 0x17d40f9872b1909))) (q (q (w 0x13140798c3d0e26 0x81c003800b0026 0x64c0cd87fa83e7 0x1fc43ae886e8e03) (w 0x4c00382eb170a 0x31606280e3040e 0xe44175cc130425 0x4dc0df89fd00c6)) (q (w 0x65408389b705fe 0xb6418f858910de 0x214400387f10466 0x1f1a389c2070026) (w 0x6fc69e47398032 0xe2c5838aed053e 0x1d76380831b06ea 0x1f1c1d7826917d9))))) (q (q (q (q (w 0x51c02d836f04aa 0x5ec0dc82930292 0xc941c5830f02ee 0x157c380875d0fde) (w 0x1604009800711d6 0x8cc2c48713018a 0x1c9438b40c5840e 0x2f5c1084269823a)) (q (w 0xdfc5b082ad06ce 0x10ec37180710702 0x141c34d85f70be6 0x1440f98d1501a6) (w 0x3384300858f0f06 0x1cbc26280130b1a 0x1c005821d0e12 0x14610380c50466))) (q (q (w 0x247415082a70fa9 0x131410584e700a2 0x163c2c680070016 0x81c0628ce10466) (w 0x1b8c1ca891c80a3 0x14432081a51626 0x81c0098007098a 0xa9c1344051818a)) (q (w 0x20d410b85070542 0x6c400180330056 0x30b4274856d09d6 0x8cc00980c500a2) (w 0x131410380070016 0x13ac003800b1252 0x13a42b68233185a 0xe10384c500a2)))) (q (q (q (w 0x2c4c167831f17b5 0xc4008861123e 0x81c0098007098a 0x85402485068007) (w 0x1b5416b8ae280a3 0x1da45a6821080e3 0x1a6c0698c3c834b 0x24b42ec85d30bea)) (q (w 0x34c34d41b18016 0xa1414186e283e7 0x9a658e82110417 0xbc51385c90ac1) (w 0x9e0798001004e 0x1a6c16a81a50e89 0x6962e485dd0ca2 0x14216bc6fd0eb5))) (q (q (w 0x1bf44d8847d03de 0x30f438787150eaa 0x1b52028c00b01e6 0x6c402880d315c6) (w 0x2d4c36c83d106ce 0x1c26288eb09ce 0xc40380130466 0x17542ed4051840e)) (q (w 0x9a079c5c9034a 0x34c2013c7110e6a 0x6960048783034a 0x35c5718cc90dad) (w 0x69613481a50a0e 0xb5406b8a5d0c8d 0x175c5b0869b0dc6 0x1e0c26281a50386)))))) (q (q (q (q (q (w 0x151400188070b1e 0x81c003800b0466 0x3cc69841a58012 0x13ac06780d30a0e) (w 0x1e0c2628009034a 0x151400188070b1e 0x8cc003800b00a2 0x1cfa004c207018a)) (q (w 0x176434d86d706be 0xf4437c85f50bae 0x1e1c004802709d6 0x131402885450b1e) (w 0x1c00580130466 0x81c0628003100e 0x6fc1ad8a768013 0x21842d28b13063e))) (q (q (w 0x4c00380091002 0x1ef2001c003040e 0x1e00c8021003a 0x2600180610fd9) (w 0x39c1e687a5087d 0x2f3c27484e7163e 0xb1c5124013898a 0xb1c1b989ac804f)) (q (w 0x18b454240518dde 0x7439c40c583b6 0xc020d2c02101e7 0x17ba0d8c1bb036e) (w 0x7be31681d70cae 0x8ce1c38931075d 0x9a600c80210f51 0xedc1d883851261)))) (q (q (q (w 0x217c07387a486e7 0x7421c2c4c50fde 0xc7400443cd8bb2 0x279c3f7443b863e) (w 0xd741b187448bef 0x191e0d081408c03 0x1bf63fd80ef10b5 0x177a384c2cf0d35)) (q (w 0x3bc3fe470f8b92 0x62417d471190ba 0x1c5e62088448e27 0x2704392c0870f51) (w 0x1ce629d85bd0272 0x1d6e1648639045d 0x1f12032c065025d 0x9523aec0f9020a))) (q (q (w 0x952160c2b70582 0x76c68847698292 0x24ac0ea88ce8f0f 0xe3c12a47d5860a) (w 0x172464d48358722 0x10ec1918850923b 0x14c4b188ea923f 0x249646b84c50a06)) (q (w 0x24a6262833309d1 0x24a2341c1890d05 0x7546884925924a 0x216c2ab88b49253) (w 0x24c60a38272925b 0x275607f81110f85 0xcc36b85d90acd 0xbc417a84eb05a6))))) (q (q (q (q (w 0xb8462949d9898a 0x9a600e826893b7 0x314a4fdc0a90185 0x1ab44494a1185b2) (w 0xcca509c62718a6 0x1f45f943338ad2 0x67c09b88dd010e 0x20e40018009020e)) (q (w 0x2441d871d0006 0x11dc21f4a258006 0x16b457488df128a 0xef42c4812301da) (w 0x11dc2c4833288ef 0x13144d1858911ae 0x1c04028433399b6 0x224a028c7fb0fd6))) (q (q (w 0x872380c7bd0c4e 0x28444394a27928a 0x87407380ed0f4a 0x13144d288670fe2) (w 0xb1c58349a5944a 0x28b60c68a2506ea 0x952119c1490465 0x57c0ea8149152e)) (q (w 0x298640883051256 0x33a443982d50f49 0x9ec14e8ae30ca2 0x29841ad89fd0dae) (w 0x13142ab887107a2 0xa7616c855f0776 0x95416ac1d505f9 0xc3c1c8838f13fa)))) (q (q (q (w 0x4443d881fb062a 0x63c16c829d01fe 0x28b443788110fe2 0x13ac27483bb043a) (w 0xccc51284c5134a 0x8cc0af429d99c2 0x26b24d2c3af057a 0xdbc1bb82b30dde)) (q (w 0x8cc0bb49ad901a 0x26b4119c3af057a 0x216c428819b0716 0xccc512829d101a) (w 0xa76512891f0b02 0x24ac0ea82d9119d 0x113442648cf860a 0x14407686f90ec6))) (q (q (w 0x14c1de80cf065e 0x140c370847f11ae 0x289414e8333098a 0x1a6c2f980c080a3) (w 0x151c36b834715c6 0xeec10f43338dc2 0x131428186e108fe 0xeec23f87830666)) (q (w 0x159427585030dc2 0x131437288eb0ada 0x14614e8051043f 0x283c0fc89fd1255) (w 0x38c372837d061e 0x213641a896e868f 0x87a4d6c2c1045d 0x2894028891f068e))))))) (q (q (q (q (q (q (w 0x1d8c4584051853a 0x251467086f90a06 0x214c26288d70236 0x87c3f780e701da) (w 0x1c5a028c29d00a2 0x16240c980030282 0x14438e8a25020e 0x191c437429d8006)) (q (w 0x289414e81070b12 0xa7602880030e3a 0x216c001871d0281 0x16240288971144a) (w 0x14ec4834141853a 0x41407c87c700f6 0x162414e885b0282 0x144001871d144a))) (q (q (w 0x1443418a248283 0xd1e0cf8850853b 0xd1c001871d05f5 0x14614e8a2500a2) (w 0x50402880e3043d 0x2114120800880a3 0x31e20a0c0030b12 0x41c0a0421f8a76)) (q (w 0x2400189610012 0x1842b489248283 0x41c4b0824080c3 0x240a08061108a) (w 0xb644a940618006 0x13941e880728283 0x73a120c003098a 0x176c2ef80ed0ca2)))) (q (q (q (w 0x4c2e4824109d6 0x8743978a11116e 0x16340288003098a 0x24b421d88830b1e) (w 0x16243fd858900c2 0x39c07687028027 0x23ac120876a853b 0x141c1de821d0b1a)) (q (w 0x1c21a3cce1098a 0x3b427289b516a6 0x163c2c6834701ce 0x131428383bd043a) (w 0x1d4a038c05119c2 0x1b542e9869b01a6 0xc427289b516a6 0x5043e140318f06))) (q (q (w 0x5041e487008d07 0x1a0c07380ed0f4a 0x1c061f583bd098a 0x177c2ed802f1795) (w 0x1c5e3fe87ff0b92 0x63c0af8aa10f99 0xfbc380882d028e 0x157c38b829d008e)) (q (w 0xc262803109ce 0x4c2c7858d0b02 0xef410e872f19c2 0x10ec508855700a2) (w 0x24ac49d429d80c2 0x2a8406687cd0d06 0xf440c783ef0e06 0xef43f587fd0ffe))))) (q (q (q (q (w 0x1c4508855705b2 0x1604030829d09d6 0x141c1de821d0026 0x1c5a038c43b098a) (w 0x2c10e80310e5e 0x163c2c68003098a 0x232214ec05119c2 0xa740768a271782)) (q (w 0x28442ab80130b02 0xa76030843b00e2 0x1ff43ff8b7d1239 0xc140a489208d07) (w 0x63c55087cd02be 0x1a0c51383d10362 0x157c1dd821d0e76 0x131414e88eb09d6))) (q (q (w 0x140400985810006 0x10ec0388a110aae 0x1f3416a401380c2 0x63c5508835062a) (w 0xb6421d894d03f6 0x1c63f587fb13aa 0xa76262834709d5 0x8a404781fb0eb5)) (q (w 0x17ba114c3d10fbe 0xd6c36b864d0c66 0x5fc11481db0f0e 0x251421d802b0262) (w 0x16242c08071053a 0x23ac22e843f0796 0x13ac1dd858f0b1a 0x14400984c501c6)))) (q (q (q (w 0x1314018401380c2 0x624620403199c2 0x8a600f893080e3 0x41c009807100c1) (w 0x113404a40138026 0x1b9408e83810e32 0x140c02983bd16de 0x2512030c8d7098a)) (q (w 0x1842b2843f01da 0x139c28183bd19c2 0x235c26284eb019e 0x131428186e108fe) (w 0x1c6028801300c3 0x25606784e50129 0x17cc34d80d70691 0x25447585651a62))) (q (q (w 0x1b84670838108fe 0x14c1de8b6f0dca 0x14446b84c50a06 0x4e0098071012b) (w 0x1b8a038c9610c8d 0x171c32e869b044e 0x189c1f588930c22 0x1e0c1c2850703fa)) (q (w 0x1314670821d144e 0x39c2c7858d10a6 0x38c03887ef01da 0xc41c84c509d6) (w 0x1c6009858910b6 0xc41c896111e1 0x33e009858910b6 0x20d4065809b0fd1)))))) (q (q (q (q (q (w 0x12f421581ef0592 0x18cc0bf87d1011e 0xac0c7885d0262 0xc447580730482) (w 0x203442984c5043a 0x1fbc1e5858910b6 0x16342c78071019e 0x4c02880031072)) (q (w 0x25402880610027 0x38c49740138026 0xca4262809109d6 0x106416f89ac8063) (w 0x18e40fe8a1318a6 0x18613082ee80a3 0x2c345a386530d2e 0x19445b086e280e3))) (q (q (w 0x32bc30887110cba 0xfac1f787ff03fa 0x1b8c68c839c80e7 0xc646828708812b) (w 0x7f404a837d0702 0x1c41b287ff0d76 0x1b5c31c80730a0e 0x1d5c3dc84c506ca)) (q (w 0x16342c787830f66 0x4c17280ef0366 0x26944b7836e80e3 0x1c448987f10716) (w 0x3bc00287eb031e 0x13142b684eb01c6 0xc42c680130006 0x1bf427540058abe)))) (q (q (q (w 0x14273407185ca 0x4c262803100e2 0x52c39c40058b12 0x38c2af893104e6) (w 0x21140ca84eb09ce 0x131400288090012 0x162c485810006 0x20b4018c6ef137d)) (q (w 0x1a6c1678c5310e6 0x278c12a40718182 0xdbc1194073906a 0x3182067c38b0183) (w 0xe7208ec1950652 0xd944ec4227963a 0x1d7402387d710de 0x4c0c482fb01c6))) (q (q (w 0x47419480050776 0x2a84060411d8b12 0x98401983cc8183 0x8ce1b286d705ea) (w 0x2a843f580cf0fe1 0x1a5c64d8070819f 0x401985010f1a 0x33c1e083d50c7a)) (q (w 0x1cec3c184c50b02 0x163c67087550eda 0x1cbc27282330b1a 0x1408e83bb043a) (w 0x1c60c780030026 0x20941c5818d0181 0x1394119807110de 0x4c2c485810006))))) (q (q (q (q (w 0x141dd821d0e5e 0xc60c7803080e3 0x17dc3f587fb0fe2 0x16241728071182a) (w 0x1c62628013023a 0x7f418c81ef1069 0x1a5c64d88730d76 0x46c019878d059e)) (q (w 0x18f44388501144e 0x8cc48988110782 0x1cbc1e580130006 0x1d543b6821d0e76) (w 0xeec2c6858f19c2 0x3060388323000a 0x3bc27285f70fe1 0xb9403883230182))) (q (q (w 0x1c608e80050026 0x51c3d4809d04a9 0x5ec0bb805b0292 0x2a841c5836f061e) (w 0x139411989111076 0x26d204ec8090abe 0xba4078869b0ba6 0x27436c86d509d2)) (q (w 0x1314670821d0e5e 0x163c2c685810026 0x240ca80050776 0xc0388589108a) (w 0x3c437c844c800b 0x2627584e701d2 0x1d8419982330705 0x11343ab87830e52)))) (q (q (q (w 0xa2467084e50aca 0x14c370847f0012 0x2626281b30a06 0x151c07480f119e9) (w 0x2436c84e919a6 0x140c37080530512 0x131437281b311ae 0x1600280130006)) (q (w 0x26178825f03a1 0x7d42fe8a11118d 0x190411f88630e6e 0x4e430884b0c86) (w 0x3343d381110281 0x230465788c680e3 0x141c2d283eb07de 0x1cac000811b039e))) (q (q (w 0x212c11c88630026 0x2534478880100e2 0x1b8c2c4837d1172 0x212c32084c50dc2) (w 0x14430843b0006 0x7f42fe88c68027 0x1c6321864103da 0x1c43208a9f0dc5)) (q (w 0x27600280031096 0x212c04e83230b0d 0x1431f80130006 0x1fd4159836e8007) (w 0x27d441b400586e6 0x2f22009c1b7101a 0xbfc4ff87cd106a 0x234a04ec2d90d6e)))))))) (q (q (q (q (q (q (w 0xc140ea892b106a 0x1b2a060caa10f9a 0x1adc066c63b0a72 0x63c06080cf90ca) (w 0xc07185810026 0x22f404e885a823b 0xc0718013023a 0x14f409d411d8b12)) (q (w 0x63c06041418342 0x234c3e6816e8183 0x21343e6416f952e 0x15ec0b7892b13fe) (w 0x3042cd8595110a 0x30616c8013031e 0x5f40c182fb1009 0x38c06088bd171e))) (q (q (w 0x1c6a0b7c003023a 0x4c0b781cf8d6e 0x33c0b7c00301c6 0x20c443240cf8006) (w 0x11dc28141f58006 0x1fbc10ec4c511ae 0x474067885b03ea 0xdd43ea40cf82de)) (q (w 0x73c071887905b2 0x1208ec0e30026 0x216c002c18d0dda 0x67c51e416f8b12) (w 0x7d613182d6839f 0x87442d42338512 0x5bc0e787ef000a 0x474432885101c6)))) (q (q (q (w 0xc06780e30026 0x4762b48a14819f 0x73e45e816f8306 0xc38988050182) (w 0x20d43e689288183 0x7ec187821d8722 0x30407f81111132 0x272060c003106e)) (q (w 0x6e410e40138026 0x1adc16c8a07062a 0x1ba4417409d8182 0x8760ea83868183) (w 0x7ec18a830f05fa 0x235446780ff1132 0xc41b887906ea 0x2e5c408423985b2))) (q (q (w 0x281410e87b08483 0x2a5c18a87cd03f6 0x3fc0888241140e 0xc11c86b70026) (w 0x1b2a009c09d05b2 0x14635b862500a2 0x1fbc0b780cd10b5 0xc43286b718ca)) (q (w 0x279442d409d8026 0x214440684c5000a 0x33c0098865013a 0xc7443240058006) (w 0x1600180050656 0x2212009c6690c19 0x166c442409d8ae6 0x1de03b8b02819b))))) (q (q (q (q (w 0x33e08387cd0609 0x1f1203bc2bf00ed 0x15ec010421d81fe 0xfb433942398ae6) (w 0x2762bd809c8483 0xa7632a83d90bdd 0x3ce2b9823901e5 0x1022113c381044d)) (q (w 0xb562168431090e 0x2212174c1471131 0xcc4bd42fb895e 0xd1e34f85ea8667) (w 0xf121a4c1850945 0x14042ff438594b6 0x4ec07c87b08783 0x15b42b288f2879b))) (q (q (w 0x11de2eb84ea8877 0x2f4223fc82b0ca5 0x14e461444878c9a 0x155e3188a868a03) (w 0x297a2d2c14b02b9 0x17ce3bc85d78cba 0x7f44498419045d 0xfbc1f68d028bef)) (q (w 0x7465ec81d08c63 0x95231ec1830255 0xc6435682df0026 0x142323c6bb106a) (w 0x1a8c07040518656 0xdce0c683728ce7 0xf3663c89990799 0x8d206dc18101b5)))) (q (q (q (w 0x19743bc46838c46 0x8d631782348ddb 0xad2380c6670c21 0x14fc3f642b5811e) (w 0x2b605682548e13 0x4da388c0871a89 0x1f444c471380fa 0xf840f285ea8e2f)) (q (w 0x1c7604889728e33 0x159a395c03f03d5 0x17e22b3c1b305a6 0xfdc380472f8716) (w 0x1ce615d8a4c8e03 0x5940a580a11109 0x21c38b473b82be 0x1d4e3338c4a8e2f))) (q (q (w 0x1a4a3adc2d305e5 0x32642f4841b04ca 0x297220dc6290bce 0x1d8e37286e106fe) (w 0x30123b5c83502f5 0xcb4364478d8c2a 0x1acc34146c98d6e 0x1c1e41a87068d07)) (q (w 0x4c23d2c6a91185 0xbc23dcc06f02fe 0x1adc11a47d585a6 0x20ae5ab86fe8fbf) (w 0xbba417c069025d 0xe5c2d548318382 0x37c2ac84dc909b 0x37e16f89c506b2)))))) (q (q (w 0x293a14bc521052d 0x147c303435985b2 0x156616c8d1a89bb 0xa72303c31d1421) (w 0x187c380429d8c56 0x218e1948c168e03 0x2cf2280c6e90a01 0x187c3a948b18d76)) (w 0xefe1df8ac68ea7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,761166616981053492),(3,1035947774888738918),(4,722987208043732520057752944644),(5,548888),(7,761196308224704647),(8,14563614787),(9,9076843046387410395302),(12,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,140750441750688),(24,123708011643042),(26,58337607600936672474448025),(29,1044953874766020741),(39,8412530502476195242009),(40,136904701190306),(48,490925348289396781),(50,144128933447737351),(56,11342766187),(57,999894786331918496),(59,779215655006249095),(74,13503476072002699640892),(78,1117016417478754424),(82,1216014784571498502),(86,837764099563708551),(88,1013423728363954336),(89,391835709247488007),(93,972894630453903513),(96,16711950505),(98,8449491592453157101716),(102,9150598493086273863800),(103,6789217066326187851929),(104,155035032051733),(106,4362559520),(109,436871705521192977),(111,619039843447665090482360778939),(121,8302030241950336450612),(123,932341890627543180),(142,53332153114656),(143,6510207008),(146,810701265079803929),(160,1121520014622662804),(161,454899300049461268),(162,490943490231140372),(166,120408469831827),(168,1819512529882718252),(171,75264118741675602070536359),(177,1004423675800354956),(179,454892702778335252),(180,103366241099924),(183,436896998315532313),(195,1842007436194955310),(209,136904768659640),(210,981897982156111924),(214,136904768684201),(215,224307217989731),(216,101167217795220),(217,5704802357),(218,125908847091925),(231,74961665497931820455960601),(232,262473513614020486333089488900),(233,10773348927599370608644),(243,810742502202318980),(244,1026915284316102788),(245,1026919682362613892),(247,125907236135081),(249,53881572859923),(250,32947139582506186584784942),(251,1324114368627269638),(255,1941725),(258,1035923583082487942),(261,385063),(262,51681409081377),(268,454917442997755909),(270,8264956578477043122272),(271,1013411081966788743),(272,16712007833),(275,4362567727),(276,8191345248616261517459),(281,274855635860936928313903366196),(282,1153058410315161825),(284,123709890871443),(285,125908376821907),(286,14094074003),(288,56630687973455),(289,1806001728584532012),(293,828755250907390085),(296,14429618323),(297,1031445275444158597),(298,102266259734690),(308,981897982156013608),(309,9445804950009255952588),(311,98967322140813),(313,67103500285675462299164820),(323,7121289988698641997972),(330,1071984270167023791),(331,127008694296791),(333,131401304367238),(334,15369609380),(337,17614360175953655691944139750933315588),(340,3959857188),(341,17614096561584327188230061121174118446),(346,936844941103202449),(352,102266461036706),(362,70126184012817578937352326),(363,32038895677780574549164076),(372,1116977928732704888),(373,855785087021907976),(381,9150598490336890830968),(382,1112492474403037348),(387,140754199969945),(391,12752191654),(395,101167217877125),(408,1153045214564450457),(409,3136216737647807332357),(415,8043748802220791185540),(419,1112516666678870180),(420,101553347880813606199631905),(422,864795044384964763),(426,1108009767241474203),(427,12950091770787864870978),(428,117110136447109),(438,7969961814928219381895),(439,106115557081250),(441,9445602263833815359650),(450,74356280539201229489848452),(451,106115691282594),(454,118760209064072),(464,382843355748802585),(469,1062975421309026341),(476,80273342496835),(479,32039670540121858879045636),(480,3800470684180291043351),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(486,7969858232136789860416),(487,127006345150599),(489,1459212463857246212),(490,1459221259950268420),(500,1026937276964839556),(504,1468220762757849094),(505,1468229558850871302),(516,1035945575865442438),(519,14610321264217631965228),(523,6778486829),(525,633900564454280362779431305384),(526,129757741859012),(528,1013430876867526816),(530,6778527789),(538,436884902144024601),(541,262471398990104467996261335084),(543,15053020595190753755202),(545,923326993851793540),(547,436884902143926289),(548,932334193106534532),(550,14610298739071461736514),(551,986377388634980484),(552,1652879341253935148),(553,119860593524899),(556,55531042119757),(563,9445804950009255690412),(571,3726688205987186515988),(575,32947139744644019507281964),(577,4058707082415199346758),(578,9187523510828929777860),(579,15905333301),(582,999914030134444192),(587,113260906021007),(591,53331481591825),(615,454889953395154949),(622,122060220833945),(624,441403896477818930),(625,118210252128422),(639,1031445275242807444),(640,136904298971296),(647,122060287959238),(650,15101255887),(652,130857387729111),(672,647239),(675,6308732987),(680,9076816019291618558130),(683,140754200338601),(684,125906229338245),(686,9224385468831423414426),(688,10847144905045612494854),(691,247613700556247612757293187076),(705,1013431426019229760),(707,105560364900405),(720,274853822140296724579724247084),(722,990912325283381388),(730,106115020226720),(741,127008022667411),(743,15436906723),(746,490947890223923237),(747,16039813207),(754,950360688592978068),(761,9187523510829667065943),(762,391858250309730311),(763,70126220951343371092623529),(764,135252682408099),(768,14905446628856040955950),(770,1121523314164293729),(771,15503630505),(776,1071984270166769830),(777,8781690634858913120422),(781,130857387729065),(792,2150190460839210870385628521054212),(798,436884899660742676),(802,106115490054320),(803,1044962118687047842),(804,12885778485),(805,14905203422929881440260),(809,1639370194458083372),(813,130307430383788),(818,1648378493358686254),(822,131407076245678),(825,1112504567017406611),(833,140754200355041),(834,88255311515560969450618884),(835,3910998008641085620268),(864,129757876101316),(866,6913007695),(868,140754200232089),(872,16846110906),(877,490918750682685478),(878,50581897322528),(883,12349390942),(886,9187523510829667180641),(889,1751936540138848260),(890,1044958823105216708),(891,1769950938648330244),(892,1787965337157812228),(893,414377898519330836),(894,8264952076524132671509),(895,1823994134176776196),(896,15503843494),(897,1842008532686258180),(898,945855437886095507),(899,127005942448290),(900,1121515615501484056),(901,6778396717),(902,3318031),(903,56631627382820),(904,101165808427141),(905,828750302635262087),(906,3318037),(907,1116976830026424440),(908,1044961022799421573),(909,1107986675550929044),(910,1044936279962443929),(911,1841985443277717510),(912,3318043),(913,1153027619828400290),(914,6198795139782940868648),(916,3252517),(917,1026919682362613909),(919,135252883734691),(920,3186983),(922,3252519),(923,3285287),(924,936844940499099784),(925,614084758006532751171349807224),(926,1769972931565568044),(927,1787960941393371154),(928,1783483730447679532),(929,14757836656814993080338),(930,1819512527466643500),(931,1842030525603495980),(934,135252883783861),(935,1564782),(936,1040455223477846212),(937,135255434215631),(938,14352044320389790793794),(939,14499618272979467206722),(940,14794766178158820032578),(941,29139474219027),(942,1008890439170834528),(945,31133308248328310979305516),(948,95669055668379),(949,999893686149185678),(951,6107603012),(952,3252549),(953,127008693756039),(954,3318085),(956,9187550532977523703905),(958,3252551),(959,3318087),(961,14942340130748496445506),(962,2150158273189152981948456065581074),(963,125906699329705),(964,136904701567160),(965,9224493560170953719986),(966,129757876101284),(967,32039854998555396720312336),(970,3318097),(971,9150521906049252991096),(972,3219821),(973,262472305979671137239970709570),(974,3318109),(977,3318111),(978,16845832286),(979,80273342496875),(980,756685010740740136),(981,1026900988382969956),(982,954843394345042004),(984,864771401797632064),(987,963850593599782998),(988,292756517445337105),(990,1035908187637710950),(993,684627416702812184),(994,1008886589873487968),(995,810728206269186100),(997,3468379737510098706453),(998,103915996954786),(1002,32988905766931),(1003,12953395335),(1007,140754200338657),(1010,51681408983073),(1012,123708749963454),(1017,136904701313177),(1018,9445602261634255175840),(1025,8302034753247149031569),(1027,6778691661),(1029,972895730301075622),(1031,1153027619626959008),(1033,53332488675408),(1034,486444288650321940),(1036,8449581680387482091580),(1037,292768063391211537),(1039,557139516457641665558668968084),(1041,8523364153080813461596),(1043,5704917069),(1045,1002757123929979716446500044806),(1047,184665178586136583),(1048,270245118056177705),(1050,12819202210),(1055,454900949786730537),(1062,3579091739246523310141),(1066,1116968032187777040),(1073,1044928033289609351),(1076,2150098844208105591415719610859524),(1083,32040297616812779986280454),(1086,2150098844208105591415721020260358),(1088,68915560935102388437680265),(1090,1117012568181407864),(1092,1031448024222597253),(1094,1044962122311188646),(1096,972861642084851847),(1097,1044962122311188649),(1098,7859069664260307075112),(1100,1116972980930379896),(1106,9076843046387410583687),(1112,127558852821167),(1117,56631426015279),(1128,9445602263833815302304),(1129,135252682408117),(1131,51682885672982),(1132,779213455983067284),(1133,382838957635182617),(1134,106115020243097),(1135,53332622811168),(1136,1071984270166614182),(1137,1013432525396541492),(1138,51682885394454),(1139,136901614051380),(1140,1130524467246309524),(1142,846776246486589580),(1143,972894631594459269),(1145,262470492037476332793191841836),(1146,60480052568134),(1147,977380083239649332),(1148,22542538678277),(1149,977386680309416000),(1150,119307280253012),(1151,119305065365528),(1152,119305065463832),(1153,1116981226327769152),(1154,936832844864536709),(1156,119307280056404),(1157,119307280056406),(1158,6174679117),(1159,977386682524008512),(1161,101709120864280),(1162,9076843046387410722982),(1163,127008090284242),(1164,1108009217821393049),(1165,990910679573217485),(1169,122060287959175),(1171,104463940657294),(1173,1112492474403037332),(1175,101165338624136),(1177,990910679573176468),(1178,292763115857453076),(1179,7969952820925654245509),(1180,16711876777),(1182,103366442524819),(1183,1044961021927252132),(1184,968383332164452484),(1185,135252279705663),(1186,15089828501747556081668),(1187,7895891064022731325464),(1188,972894628239057032),(1189,990910129817165977),(1190,104465954054279),(1191,2048766033420227578026672261546020),(1192,495452588557590569),(1193,6789217068525546537093),(1194,118757524668552),(1195,118761551241352),(1196,7969804171897220005940),(1197,84122639433780),(1198,454896551270359060),(1199,16711983257),(1200,101715093651496),(1201,3136185196506557620230),(1202,105015844151461),(1203,119307280253014),(1204,1108004270019068039),(1205,118761551667347),(1206,1071984270166769833),(1207,104465954103465),(1210,1013428673683030152),(1211,123709555400902),(1212,382838957232390169),(1213,382843355748802580),(1214,131407076188334),(1215,9445804950007913750725),(1216,1126021967399051411),(1217,490917101146767368),(1218,118209849475238),(1219,14429913251),(1220,869295894495019144),(1221,125355601207437),(1222,118761551667348),(1223,972865490711117969),(1224,574469467454236214166309511188),(1225,1941564),(1226,136901613223960),(1227,454896551270432809),(1228,972878685320454277),(1229,1008928926440472731),(1230,8265105224756295368846),(1231,1044961022799683748),(1232,9076816018191502762162),(1233,53332153090118),(1235,13540387581146570522690),(1236,274854729019115366590001463342),(1237,90712930852902),(1239,7859141737249454276770),(1240,14905446628855839596585),(1241,454892702644117542),(1242,262473514794756239832709087236),(1243,101167217803412),(1244,106115355779234),(1245,1126021967399051474),(1246,463926291520200745),(1248,123709689569415),(1249,990895282853150867),(1251,53332153114694),(1252,8560262142083107790981),(1253,140752589594784),(1254,7674638263316085088398),(1255,5839142991),(1256,486444289657053225),(1257,1153058409375523029),(1258,815235105438089240),(1259,35737685065760),(1261,127005942423699),(1262,1071984268622536753),(1263,1941596),(1264,9076816018191838306482),(1266,53332018872340),(1267,6174548021),(1268,3911169162470698262572),(1269,136904768659609),(1270,6174646341),(1271,81919790981188),(1272,7248240693),(1273,125906430894253),(1274,136901345706132),(1275,414377898519330841),(1276,864790095776677928),(1277,7674633752568625463432),(1278,864795044452089920),(1279,828761849185280148),(1280,382835108740366361),(1281,8707709976289488437393),(1282,136901815607460),(1283,16711663797),(1284,436896998315434009),(1285,463893304023654407),(1286,8560257638483614703761),(1290,53332488675360),(1291,121502545141792),(1292,1121513967375269952),(1293,1153058410315186389),(1294,269902968788186869195566759980),(1295,1121531562716471480),(1296,990898033511268492),(1297,8560320698775009263749),(1300,238708374114467845),(1301,7674624745369370738828),(1303,963862685744357416),(1304,990912327162527892),(1305,115460667506835),(1306,1745043),(1307,1040437078246555688),(1308,999887088206897294),(1309,136904768684185),(1311,292766963879641105),(1312,140754200363189),(1313,8302034753247149424800),(1314,990910679572062229),(1315,972895731307806868),(1316,121502545199136),(1317,1121523864994226360),(1320,1121523316177813639),(1321,7382720599),(1322,1108004270018969747),(1323,118761685827731),(1324,60480052568102),(1325,1107994922089595015),(1326,33551491928950896100589612),(1327,7382769751),(1329,108312969494662),(1330,8486452634594114289798),(1331,7969952807728494739589),(1332,9445746396616225038496),(1334,9445746394417134698656),(1335,9445746394417134690464),(1336,9445746394416664912032),(1337,9445746396066469306528),(1338,1564766),(1340,8301827550826086908040),(1341,1126004373065261234),(1342,123709958054101),(1343,990895284665188500),(1344,9076843046387410083975),(1345,436900847075991577),(1347,140754200363177),(1348,1107986675349397639),(1349,127005942497415),(1350,1130533264211607716),(1351,999903582626250897),(1352,936845490254913671),(1353,8449437547608159715461),(1354,1108016912322150575),(1355,135252279730351),(1356,1040435979876712623),(1357,127006345199797),(1358,8560329700476370092167),(1360,122058140147872),(1361,8117414159882596286597),(1362,56631627399206),(1363,887310292400414868),(1364,1071978770998018193),(1365,1040455223477338247),(1366,6494006103054195196039),(1368,127558718603469),(1369,9076870068535266418886),(1370,12953518246),(1371,16711950520),(1372,532369834048249402894339637383),(1373,1957950),(1374,968391031967482004),(1375,846777897163571333),(1376,1747442840008957956),(1377,981897982156210240),(1380,2150190453584585897409895756611588),(1381,91812442480676),(1382,118761685926023),(1384,6510305342),(1385,7822234720708013883476),(1386,436899747228819481),(1387,968371786755506323),(1388,968373436022988947),(1389,14429888659),(1390,3173137230899041058820),(1392,14429986997),(1394,2150168177918171692144604718940204),(1396,53332421550112),(1397,454908646972080165),(1399,1837529677708247086),(1400,25389877416323669033009156),(1401,120960709206164),(1402,120960709206197),(1404,1026918033095172228),(1405,8117540287063797440645),(1406,1117015317564457080),(1407,981902380337037398),(1408,936845490254913669),(1410,15503909077),(1412,35737349513248),(1413,9224480048822248685746),(1415,135254830145749),(1416,53332018855968),(1417,876604),(1418,65289336792998573841121414),(1419,9445746396616224669841),(1420,118761685901510),(1421,127008492937429),(1422,401455),(1427,81915763957768),(1428,103366241058964),(1430,1548380),(1431,32038895664264827462058000),(1432,1040450275608494216),(1433,3099395315889445421062),(1436,463926292795170823),(1439,981901280825409620),(1440,32038858743756181790359570),(1441,136354073288824),(1442,14430150751),(1445,876636),(1447,47833453633555),(1449,6174548027),(1450,7674638256168252850309),(1451,382828510462550021),(1452,59380540940324),(1453,262473817100029646078455365636),(1455,463924644199129120),(1456,1819512527936544812),(1457,59380540940356),(1458,1153045214430666912),(1459,184724061036560),(1460,55531578957860),(1461,14295769269),(1462,876638),(1463,6308765755),(1464,14942340134597927993410),(1465,990909030104334517),(1468,436884902009765913),(1469,1639365245045014572),(1470,56631627014151),(1471,1044943978355630216),(1472,990910129817288885),(1475,14610298741271156064322),(1477,1121517267924459668),(1478,1108007568822436055),(1479,53332622876704),(1481,103366442524835),(1482,74357498236003469619675302),(1483,106115221594275),(1484,7674633752568625479820),(1485,8560262142083711697029),(1486,1044953874564259973),(1487,127008492945623),(1488,1108004270019068111),(1489,8560262142083242008711),(1490,436884902143983641),(1491,1044953874094497927),(1492,70126110225840185393381574),(1493,436900846606229529),(1494,7969952822025031950483),(1495,8486470663837104537734),(1496,136905708208312),(1497,8523395679932774629508),(1499,8117490733720645304465),(1500,936844940499099788),(1502,959370086871089316),(1503,3800484178484821090336),(1505,1468220762757849127),(1506,4021840609817492029444),(1507,292766964148019217),(1511,454914145603756037),(1512,7248289845),(1513,16846110911),(1518,1153045214162182304),(1519,1035950524204638342),(1520,7248502869),(1521,756689958543065128),(1522,9445777926760882086064),(1524,104465954103431),(1525,131404995559591),(1527,25390246427772384673071110),(1528,7785255666367503343748),(1530,423386199231766547),(1531,8412674663849263308932),(1532,68915560935102388437680260),(1533,990912328840544404),(1534,1044961022799421613),(1535,140754200355000),(1536,756688860038086696),(1537,9445746396616225063105),(1539,1153058410315161784),(1541,1121526065091354820),(1542,1108004270019092678),(1543,815243901531111464),(1544,15101239489),(1548,1121531562716487864),(1549,1031448024491663570),(1550,1013430876867567764),(1551,1035925232349929606),(1552,1153051262550024368),(1554,1031425481885761669),(1555,53332421566496),(1557,1153045214564901024),(1558,52232909922324),(1559,391859901389250585),(1562,5704925261),(1563,990910679573217413),(1564,6510256195),(1565,972895729361166471),(1569,1153045214564942039),(1570,120960776315013),(1574,6510272579),(1575,1071984270166999255),(1577,127005942497449),(1578,972865490711117957),(1579,55529833930793),(1580,1031443076219551892),(1581,70126147164355531113824388),(1582,72241878047170970334658756),(1587,136904097587413),(1588,118757524668561),(1589,1153058409308528856),(1590,972894631594926228),(1592,7859141737249454194841),(1593,140754200355032),(1594,9445746397716005126337),(1595,8302007727800557535380),(1596,972878685320454279),(1597,136904768757975),(1599,9445804950007913455761),(1601,1044953874698895496),(1603,981897982155816976),(1604,15101255815),(1605,1153045214564819104),(1606,8302034753247350726816),(1607,1153045214564941984),(1608,990910679572709523),(1609,1153052362330136784),(1610,1013428675763445908),(1611,8302025743848535875744),(1612,71335183677961894102401192),(1613,10847149439983603220486),(1614,1013431976714764496),(1615,1013431976446263501),(1616,68916741540235554669666452),(1617,35737685082148),(1618,1013411081496985736),(1619,923334691372802184),(1620,122602056712224),(1621,1062977070777794597),(1622,135251876954175),(1623,127008962560169),(1625,1044953874564677768),(1626,135254628827351),(1627,972894631594852505),(1628,131407076245681),(1629,70126147096801536703266948),(1630,959367887847833764),(1631,1044958823105200264),(1632,136904567357609),(1633,6510256188),(1635,981897982155882520),(1639,2150170650171030010138756093460486),(1641,6174449709),(1642,828750302635262097),(1643,1013428677710069965),(1644,127008023134361),(1645,53332153114644),(1647,9076667380160198467753),(1649,6174548013),(1651,1810492),(1652,262472003526792244406432153644),(1653,436900846270357521),(1654,1022438075987951764),(1655,12349464742),(1656,12349464745),(1657,1116976830227726456),(1659,16711999641),(1660,8412679160296561352741),(1661,71335183682455599869984942),(1662,1071984268623061157),(1663,32038674249289998237229062),(1664,1008926177124515936),(1667,122060287959250),(1668,122060287959187),(1669,135252078354585),(1670,116011430297753),(1671,8707908163811694452869),(1673,968361891083747473),(1675,119687567288493311217205314),(1676,1648378493358686257),(1678,990909029164458132),(1679,120960574496901),(1680,8117526774614708363397),(1684,6510272574),(1688,262474119257666047147430658054),(1689,1112492474403037317),(1690,972878685320454291),(1691,3726656680787848798228),(1695,127006345150630),(1697,53881908641811),(1700,972883633122779284),(1705,55531914371117),(1708,1108009218291196114),(1710,10773132750418941878293),(1713,53332018733109),(1715,855787843787800717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676027 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x258a461c6b91729 0x6c438d48c981de 0x23561dd89b4919f 0x17da475c3bd1a61) (w 0xef431845f78c4e 0x9ce0c48272877b 0x1da318cb6d13d1 0x3e411440778316)) (q (w 0x129c33586908453 0x241e1fc842a91e3 0x62463c875d0275 0x3362ca80cc9223) (w 0x1ca48ec0a302c1 0xbca48fc835151e 0x15c2154921838a 0x2060408138924b))) (q (q (w 0xad2494c18f0b81 0x129464b42b5897e 0x1a7c3568312925b 0x8400c83c89263) (w 0x464095493b803a 0xbd40e6886892c7 0x25c61c081438286 0xe7a4b9c11b0a09)) (q (w 0x2d841d149a596c2 0x26d602581f6935b 0x26b24dfc03f09f5 0x6e418a49ad9362) (w 0x63c40149c58376 0x1aec4e287069007 0x25c08981648e0f 0x166c055817a93b3)))) (q (q (q (w 0x173430c899e93c7 0x5ec24480c893d3 0x18945434a0f8156 0xa3614682548c4b) (w 0x1974508c8e10631 0x162437286e106fa 0xf144494a138d76 0x132c2a548938792)) (q (w 0x189c5094a258b1a 0xb441784a2783fa 0x28f608087c6945b 0xe924e1c1011385) (w 0x9661b182f504b2 0x1ff21b1c623143d 0x841e14a4d93d2 0xf9c1f18453003a))) (q (q (w 0x20be08d882e949f 0xe941cf837f1361 0x26064c080209363 0x29862c684cb0a09) (w 0x2932535c18f1259 0x276a526c1bf038e 0x4343e249db8652 0x29c061410d81fa)) (q (w 0x118c245801c8187 0x11b623684f888c7 0x13ea245c1c70bb9 0x291417a4a7781c6) (w 0x2bba522c1c7107e 0x8141874a858e8e 0xbd41698b32950f 0x5cc4cd817a951f))))) (q (q (q (q (w 0x268a4cdc0a9141e 0x18d450d4a0f8d32 0x9f613e8b2e9437 0xf1a54fc3cb13a1) (w 0x1740bd4aaf88a6 0x2b1e15083a2958b 0x13d409c84d517e1 0x2b3e08485351a3e)) (q (w 0xf7c6904adf8312 0x2b1e1c08ac695c7 0x842573c2bb04a9 0xbd24dac217136a) (w 0x14d42794aed81c6 0x19342f34aef87ba 0x2c0e5c9880c95ef 0x13e2583c53518b1))) (q (q (w 0xc7c38d4b0d821e 0x202456f471b821e 0x2c0454887a895bf 0x2a3c41f4b1f8316) (w 0x2512547c1c7132e 0x1b45144b2180da 0x16ac1a485a89453 0x1b8414486648693)) (q (w 0x141402988ea8ccb 0x42427d48eb8a06 0x12a41344b238a6a 0xaec4cd44a98966) (w 0x2cae1ee8d1c964b 0x1f1a59ac31f119d 0x3943814b37804a 0xf742154b3b81d6)))) (q (q (q (w 0x18cc4cf4b3d8c66 0x2d2600c83c6968f 0x1a7c498821b0631 0x19843714b4d8d5a) (w 0x66c41d4b518702 0x10c402c842696bb 0x2dd6072896280b3 0x2dde25384b10031)) (q (w 0x2e0e08d83ef0a11 0x228a5c2c4cd17e9 0x2d2c2af8569036a 0x122e24588c09713) (w 0x299a5c8c52b1475 0x161c4304a67810e 0x18fc18f83250b0f 0x252c05d85869727))) (q (q (w 0x157c2b488a30a3e 0x161e5c9863f1696 0x4fc07c8c3b0f4d 0x21d40d08d491332) (w 0x252e292863f17a2 0x252c430874f11a5 0x22e45c986bd0c82 0x61451f45878b0e)) (q (w 0x252e3338ab28e9f 0x231a559c6ef18e9 0xc640f6860307f6 0x143c28883eb0d5e) (w 0x190c32086e306fa 0x166445785210d7a 0x250c3714b93915e 0x13a4a1c6bd0c82)))))) (q (q (q (q (q (w 0x250c18e884b1712 0x22e440082d9115e 0x20545c488c0972b 0x228c077863f1096) (w 0x2db42c086bd161e 0x2b72460c80110c2 0xbcc34d80290992 0x12403884e3059e)) (q (w 0x21d40c1812b0262 0xdf444786430646 0x228c07786410dc6 0x2db42c086bd161e) (w 0x2e54460880110c2 0x22bc2c38b931172 0x231c1f5860280e3 0x1abc0f681fd0a2e))) (q (q (w 0x23040388943061e 0x1b8c1be86bd0c86 0x2e545b685810c82 0x22bc5c988b90b0e) (w 0x12c43368cfc80e3 0x16f22c3c2450882 0x16f2301c5950ae2 0x952246c59b091a)) (q (w 0x5d453c8351058a 0x12ac39c89e30156 0x1bbc013488f8352 0x1a743518a7a804f) (w 0x17e02f83189183 0x165c29083f50a19 0x342401d83c69287 0x12941fa89431246)))) (q (q (q (w 0x250e2cb86bd0a42 0x1d4253cc52114dd 0x6400383c3067e 0x1e290801d0042) (w 0x143256ec6bd0a25 0xd7c6744b898d56 0xb140654b9386ce 0xc940184b95897e)) (q (w 0x20c61b48830976b 0x237c5ddc563087d 0x1d1c08f858915aa 0xac1df4bc18306) (w 0x4c427684e90092 0x1342ff4bc98256 0x12e5be812f0096 0x3072026c2a50f1d))) (q (q (w 0xb8407042a5822a 0x15a45c087ac96fb 0x28fc0114b818abe 0x2f36001886c9797) (w 0xb941ad895b05fd 0x2f5e30b85ea97ab 0x1b2629e86e90d91 0x2f660c48c790409)) (q (w 0x1afc47f86351475 0x5fc51f4bdb8242 0x2f9e2c086e0947f 0x17ba013c19b004d) (w 0xd9417a81bf090e 0x218c042889297db 0x276c19481fd045a 0x1aac1d582f490c7))))) (q (q (q (q (w 0x19345958aef01c6 0xf7436c86d70abe 0x6e40de860e8757 0x208435c83fb1127) (w 0x2bbe3748c7293b7 0x114a595c62918b5 0x6e43094bf38ae6 0xcb44e24613837a)) (q (w 0x2fd63f588370d6e 0x261a602c31f130d 0x15ec5f94c098652 0x304e001881c97e7) (w 0xd94406895b0605 0x30560db81bb06b6 0x1e6a60bc37d1a7d 0xd5c2c84c1d88c2))) (q (q (w 0x6e40dd8c1686af 0x308e41686e3182f 0x308a4edc61f13b5 0xfec3094c238cba) (w 0x346432789a68c27 0x27a43d5839d0dae 0x1eb460a858f0b1a 0x205c0db80030dca)) (q (w 0x20b460b86e31066 0x208400b801f0036 0x1ec4611882d0c26 0x184e00d8017003e) (w 0x1eac0e386391011 0x43c3e382f50756 0x6c00b801f01c6 0x205e5fb880c8757)))) (q (q (q (w 0xf2c31c87a9137a 0x157c40c84fb0f56 0x305429a86d90756 0x6c0db80030f5a) (w 0x205a1d5c017003e 0x1eac3d48b39151e 0x305436b86d908c2 0x5c00f801b09be)) (q (w 0x205c194871c902f 0xeac0de81b7133e 0x6c30987b11826 0x2fd43f58017003e) (w 0x71c60488088757 0x3014406471d85ea 0x5c1d587b70fd6 0x283240bc01b003e))) (q (q (w 0x82431585ff07d6 0x1c7417a86971052 0x344c25f80e305e2 0xe740be82ad0046) (w 0xc641be8365073e 0x1ea40dd81b90d7a 0x7c00d80171812 0x1c761fa8b188413)) (q (w 0x1edc30982090f61 0x82600d801f002e 0x23ca309c57b1919 0x82440b481988fa) (w 0x8263f58bf50756 0x3a41d5c4c909d1 0x6dc315899e81d3 0x15dc53441bd837a))))))) (q (q (q (q (q (q (w 0xce43758306902f 0x6e41928ab4860f 0x2c0a19cc2090fd6 0x2dc45b04829965a) (w 0x6dc0dd8cbc905b 0x283619289869067 0x2262534cbbd1019 0x15f45914b038006)) (q (w 0x17f45e185fa977b 0x2fd62b486d49787 0x1b2a5fbc37d0869 0x15e427d4c058642) (w 0x29b60cd8a6c9813 0x6ec1ad836514d1 0x15c42df4a69836e 0x24b430984529827))) (q (q (w 0x15e41524c15831e 0x132c2c68972854b 0x3bc072856f0dfe 0x114a4b9c79d01d6) (w 0xc6260bc5770ae2 0x30a635e8c238716 0x25da618c1b90376 0x3b437f4c338a4a)) (q (w 0x157c5b94c3d81ce 0x30fe29984f296e7 0x32da620c0030f59 0x14c46044c478a6e) (w 0x312608782fe9813 0x1eda625c1071949 0x1bda628c07b010a 0x22ec5df4c5b81ca)))) (q (q (q (w 0x1e40614bbf8b92 0x31865df88f298bf 0x252a1b1c6b306c5 0x178c0f544018802) (w 0x32ec60d4c638086 0xf740f54c6587ba 0x13ea637c4f3186e 0x18be631862f0e56)) (q (w 0x32ea395c043137d 0x7ac637862f07ba 0x1bac60341eb8e56 0x179a317c6b7064e) (w 0x624dfc6290caa 0xe92631c57d0aea 0x2eb2637c26304ba 0x1941574bad89aa))) (q (q (w 0x1cf437f874b0236 0xe941cf827f0e8a 0x16ac23c84a280cb 0x62411444a38b5e) (w 0x5741a681648453 0xdb6192836c869b 0x16ea63ac5931719 0x2f5a2ddc4ab0dd2)) (q (w 0x16745274bd78b9a 0xcbc163822a98fb 0x32161fd87509903 0x3022646c57509e9) (w 0x14dc09d4c098212 0x15e45214537865a 0x135408184f49487 0x15a441385ae8207))))) (q (q (q (q (w 0x2b1c5b88744992f 0x32c603e87c6994b 0xcfe19f83f50031 0x315263bc3e318ed) (w 0x14f451d4c55820a 0x239c0d08998996f 0x1442b48e78a7a 0x33162bd81a4997b)) (q (w 0x50407c8c790f8d 0x4844ca853d0342 0x12d40d2453d91ce 0x3cc2df48e78956) (w 0x239a079ca6f1916 0x16fe2df85c50b26 0x3cc2df85931989 0x1f1a079c1a714de))) (q (q (w 0x339c2e045bf8076 0x265632e86e08b83 0x2162079c52101e5 0x2184291852f197a) (w 0x322e1b783b294df 0xdbc1bb866908cd 0x234415c836e997b 0x3316391818d11a3)) (q (w 0xc9c43286eb101a 0x1441c4cc990ca 0x1ac42ad86d0800b 0x12c45f2455b86aa) (w 0x2dc424e85a897cb 0x194c3d787b30eaa 0x100635c8400893b 0x4c2665c6550d81)))) (q (q (q (w 0x15f42794ccd8302 0x337635e851699a3 0x14c442c800310ad 0x7745a34ce18a4a) (w 0x33960c68176968f 0x69267ac5291a0d 0x4c2681c4a5052e 0xb603580b9005a)) (q (w 0x204a05cc6570d81 0x167c0d24d058936 0x130c66e4d118b3a 0x2fc60438bf09a27) (w 0x27e1ed809f08e5 0x9541c782df0631 0x1af440682bb058a 0x12fc31c8c7e9a2b))) (q (q (w 0xaec1028d1498ff 0x346626c8cdc9a2b 0x1b92200c6150801 0x1d406146658cca) (w 0x247e0c5891e80eb 0xd0436a82330dc1 0x60c119c6e50db2 0x1af417083149a37)) (q (w 0x1fc1fc8b3c9a3b 0x8dc2a38b7a9a43 0x34441eb8cd096f7 0x134428d83fd0a1e) (w 0x15342be833e99a3 0x3f457984dd14ae 0x203466880870f8e 0x4244ba44dd8a3e)))))) (q (q (q (q (q (w 0x25564ad895492eb 0x137628f84dd12ad 0x33444abc1131479 0x28f62be8d1092b7) (w 0x2b5a579c5770349 0x24cc688414f829e 0x154c3394a3d947a 0x1f1c287833f0a22)) (q (w 0x13444068cd107be 0x13dc26884f5147a 0x22ec371455389a2 0x134463685528ce7) (w 0x28f668d85aa8aa7 0x151c47983670705 0x1d9c37286e10512 0x1bbc40b47678f06))) (q (q (w 0x154e4ad855299a3 0x16924adc5751375 0x29c06345a58aea 0x154e28d85529377) (w 0x2bca630c70b18c1 0x3ac62d4af38ae2 0xd2c133828c98b7 0xa362598c5e84cf)) (q (w 0x52418c849702e5 0xa2422844b385be 0x294c37286650a8e 0xac1e944518b1a) (w 0x1aec1ff88a49a37 0x154626d85509a47 0x2682692c6570bd1 0xa6418c49a189b6)))) (q (q (q (w 0xa5635d8201052a 0x22342488ab10041 0xbfa14cc4db0b9a 0xc2616c834b0612) (w 0x17a423587530041 0x2a6c17b834b8bd6 0x1a9c2e686bb01be 0x37e26d84d909aa)) (q (w 0x37c18482990c19 0x3762e686bb01ba 0x1c1454d82f90695 0x1ac41aa86cf06a6) (w 0xb642e686bb01ba 0x9d407f830281bb 0x80412a81e10bd2 0x37400f82d90b9a))) (q (q (w 0x95417c8d2481bf 0x7c16c8295062a 0x1aec2e680df01ba 0x17a413a830281bf) (w 0xa5412a429983c2 0x7c06e80df0532 0x348a06ec2d90b9a 0x297c3e240df8b9a)) (q (w 0xc26001889c852b 0x6e410187190789 0x173435d860d0c16 0x348c1e1434b81ba) (w 0x78414c85eb0082 0x10606e82d90b9a 0x179c3378a411605 0x37c3d687b70786))))) (q (q (q (q (w 0x1c641a580dd0b9a 0x32b437140df8b9a 0x197406f81b90533 0x37e16c86bb0696) (w 0x7942f58a230785 0x18343058203078a 0x37c0de80dd0b9a 0x14b414a434b8d76)) (q (w 0x1edc2f38671084e 0x348c38c83dd078a 0x37c0de834b0cba 0x229206fc0dd0b9a) (w 0x6214ac6bb080e 0xd2e1e183e50cce 0x1c3e28b810da9 0x79432684430892))) (q (q (w 0x27841a585eb0bce 0x224c100804104aa 0x1aec2f8860f0c16 0x37c14a80dd05b2) (w 0x10606f83fb0b9a 0x10206ec1110089 0x293c2f340418c32 0xd2e670886481bf)) (q (w 0x215c432800310b1 0xd56137847286a7 0xf96269857509e5 0x101e26385650a95) (w 0xc6418782d90679 0x12042a289a889b7 0xe7437286e30502 0x1b645e884611626)))) (q (q (q (w 0x28d4392428186ca 0x225429a81890272 0x1dcc50988448a97 0x152c58288430c3e) (w 0x2592353c7ed1082 0xc3c11786cf85be 0x218c194809118a6 0x34a43fd46278c4e)) (q (w 0x1aac27b47058dd2 0x19d404980370ef2 0x187c213842d097e 0x14d453347258a66) (w 0xc643568d2290c7 0x1aec1cf837d0c3e 0x5f44a4488d8406 0x223603e8535111a))) (q (q (w 0x2234449c36512b1 0x2e2446c53500fa 0x21c01140b987ba 0x42451a813918d2) (w 0x21c3e348958a6a 0x14d41b28893146a 0x1f141e187509127 0x4e40c28087078a)) (q (w 0x14d40848a35112a 0x339c68f48a582fa 0x25661eb8cb29293 0x229451a89491795) (w 0x137c38d888d1126 0xe4c09082090d76 0x2d40c888949127 0x137c38d888d1126)))))))) (q (q (q (q (q (q (q (w 0xe4c09082090d76 0x189e0fe8626816b 0x189c35382030a95 0x48410484df016a) (w 0xd040fa40b58726 0x25423089a683eb 0x1b642a286d90dae 0x25637186e50902)) (q (w 0x1b5a2a5c32319bd 0xd9c1ce862784ba 0x1b9414486e08d4f 0x15c42bb8884911b) (w 0x22560a481789127 0x255a452c59914f9 0xb8c0a74949822a 0xb8e0cc89e2829f))) (q (q (w 0x252a4abc52d19ad 0x18ac5f2494b8c2a 0x278e2908c84934f 0x256a4bac53112e9) (w 0x14f41a5495b89a6 0x7ae29981ea8697 0x340a511c38b19c9 0x18fc0fa4a4f895e)) (q (w 0x299e3208a8483eb 0x1d6a003c453000d 0x166c447475b81ca 0xaac11f804c911f) (w 0x8fe5b68766809b 0x8aa155c1011265 0xa723b3c2c70646 0xcc21aac65506aa)))) (q (q (q (w 0x332a198c6ef0356 0x6242de4a7d87b2 0xb840a64a858a76 0x15cc2ca8928829b) (w 0x2ac61b38bc69253 0x12624bfc97f04d5 0x163433244ab8956 0x1a581c7c1087e)) (q (w 0x278c200829707b2 0xf1c56e40078be2 0x151436c4297878a 0x2c4e3748b1695bb) (w 0x1966050865908e5 0x6b631d85330359 0x21e431dcbcd10d5 0x173430c8914962f))) (q (q (w 0x26c14649158d72 0x2f1e0808c90851b 0x2e625e5c62918f5 0x11e43704b998982) (w 0x1654609447988f6 0x2f3631a8c7a88f7 0x2f9621384691751 0x233a52dca5b175d)) (q (w 0x15e46224baf8642 0x314e1e589bc9827 0x254e16c831d12a5 0x157263dc613067d) (w 0x15c460d455d8296 0x14a46344c8589a6 0x324604c8b9498d3 0x812656c1dd0461))))) (q (q (q (q (w 0x33725f5cbeb124a 0x13fa665c4d70b3a 0xb644c24cd78aea 0x20bc61e89ac930b) (w 0x60c42988610dba 0x215c5a984c509d2 0x2c8409849ad90b2 0x2d4c4284b218256)) (q (w 0xd9c1d24cdf9992 0x154c42b4ce1854e 0xfac552885c99cb 0x2a9621884290c56) (w 0x9de13b84710cb5 0xd4a079c6ef01e5 0x332435f80f31822 0x19446a986d681e7))) (q (q (w 0x16242b1823288e3 0x340e2c4888c8467 0x34962e48a5d0ce5 0x14b42bc8c4518c9) (w 0x2b063aa8ac098cb 0x12125d1c3ff1745 0x15a44d644858c46 0x60c588462389be)) (q (w 0x2c843bb8d1a935b 0x2c864178b3317de 0x216a599c55f0da9 0x149c29c88f70c46) (w 0x349e35f8cc910a2 0x24e2672c56919c9 0xb145734a6f94de 0x34ae0c78a7095cf)))) (q (q (q (w 0x24a46958bdd0349 0x20e469384bb031e 0x14f43f786e914de 0x29be0448b9a8a7b) (w 0x339629e8ce510b5 0xc4c148861d17b1 0x2e4440585130d5e 0xa4649c86b5065a)) (q (w 0xa445c8cbab0fdd 0x3324428853d10b6 0x154c42b85810d7e 0x14f45c8885a8523) (w 0x160435f8cc910a2 0x216a5c8c55310ae 0x14f42c08ce50b56 0xff40468b1497b3))) (q (q (w 0x2f640c287d1162b 0x1afc6648851101a 0x2e44148853d10b6 0x1f1c2588b9a8523) (w 0x13645f883fd067e 0x2034288850f171a 0xa4435a86351723 0x115465285aa9737)) (q (w 0x33842878b8d067e 0x214c430880d19be 0xa4441c8ce50d6a 0x2e6c3f781831272) (w 0x3324428853d10b6 0x112c2bf42918d7e 0x7ac49f457f8882 0xe44cf41eb987e)))))) (q (q (q (q (q (w 0x139a49fc6ab1976 0x5425c6c569098a 0x2b542b1811f0f06 0x162446f885310c2) (w 0x14f442d8183084a 0x216435f8cc910a2 0x29240f541518522 0x21642c4818307ba)) (q (w 0x215c0a8885d0c52 0x214449c88390c46 0x216c14886bf1992 0x28ec3f741518a7a) (w 0x2f820a8c63502a2 0x7ae3da843f0ca6 0x14fc3f786230009 0x14f442d8cc910a2))) (q (q (w 0x149c42c86bf11ee 0x1b5a002c86102a2 0x158c11f815198de 0x47c2d588df1782) (w 0x16240c180d51a06 0x1efc2c486648523 0x214c430811f0f06 0x16ac2b585630be2)) (q (w 0x7d436c453d8b12 0x83c41c46238daa 0x1f5c39b812703ee 0x97c3b28509008e) (w 0xe0c2a087c704b6 0xd0411f89d905ae 0x2144429886106b6 0x96e51a86e502fa)))) (q (q (q (w 0x98412e81f7041d 0x1d843b2873d0e6e 0x85441c41f78706 0x194c0e48560841f) (w 0x1d243cc86f70e62 0x187c509425f8e96 0x97c158820f03da 0x46c09381f7046e)) (q (w 0x1b5c5c285410a12 0x15ac2b4885704b6 0x1b94311855f0ac6 0x16240c087d11a06) (w 0x214c148853d0be2 0x26a4513883910c2 0x1b9431185630ad6 0x16241488a5f1a06))) (q (q (w 0x49e2f8885310c2 0x7de377819b16c9 0xc4c37f82e1166d 0x136c19e8b610406) (w 0x217423881f710a2 0x1aec42988611836 0x83e1be80050242 0x83c31081fd1421)) (q (w 0x142426186950236 0x15044e7837d0cba 0x1aec5c286e50dc2 0x215c23a8af30b1e) (w 0x83e00288650006 0x1e0c22a895b0349 0x1604013885116c2 0x1b8452986e304ae))))) (q (q (q (q (w 0x4c32e866704aa 0x1aa435682df11c2 0x1aec4298861101a 0x215c0fe8621041e) (w 0x4e00288650006 0x1aec306865d0531 0x290a12dc1fd0c42 0x1aac0c7855d11ce)) (q (w 0x1604009825b0d4a 0x83c42e84250c62 0x14432800310ae 0x96a12fc5f110a2) (w 0x9c009825f0b9a 0xc0fb88568027 0x96e002886510b6 0x18c212fc0991455))) (q (q (w 0x16f442e8581084a 0x12ec296818f18ca 0x4c12d88510c3e 0x219400188570be2) (w 0x15e442d820f000a 0x219442d800310ae 0x25b2009c127000a 0x230a093c62107f6)) (q (w 0x49c32e83fb17ce 0x4c42c862103fa 0x83e48a885c824f 0x1f1c64c81e30f19) (w 0x33740d284d90caa 0x185414a84011996 0x182437085810b9a 0x216432e885d041e)))) (q (q (q (w 0x1cfa093c1270026 0x49c28c41a58686 0x49e009885910ba 0x13a434d80e70349) (w 0x2e1c2e98cdd0986 0x330c51e86d50b02 0xf2c4f1885b0ad2 0x215c403885310c2)) (q (w 0x344c27340e78aa6 0x6962a988570ad2 0x293c52b89230b7d 0x6960d2885b0a42) (w 0x14845278a570b7d 0x216c2b48a3c841f 0x19743088203041e 0x39c0d285810dc2))) (q (q (w 0x215c1fd88610c3e 0x4c09388590aa6 0x3f410187c68027 0xe2c64a8999061e) (w 0x2142073c3250a62 0x65407380b5816a 0x39e42d80130fde 0x39c1a98599173d)) (q (w 0x1fbc002885b0696 0xa543e340e78026 0x187c2e58c550d56 0x4c3f7818919b2) (w 0xd4a093c00506a6 0x4c3f781270a52 0x218c3e34127800a 0xc4c18782e10406))))))) (q (q (q (q (q (q (w 0x162435d86e506fa 0x49c26e80e710b2 0x2d400987ef064a 0x4e00987ef024e) (w 0x13a42e481f31591 0x20e45528ce316a6 0x10342b4802510ba 0x1f1c209862b0c72)) (q (w 0x20344918b9117e2 0x4c42f885310c2 0x130c684850f0d7a 0x1426f83531a0e) (w 0x137c1a9885b0a52 0x203463d40b5800a 0x14940ca8c3318ea 0x137c1a986bd016a))) (q (q (w 0x41404040b5800a 0x1f1c58a8a548103 0x2060c4880d0102 0x3452073c185171d) (w 0x2a1a093c0130592 0x32c0b881350116 0x1d40408127018e 0x1f4425c809b1772)) (q (w 0x344442d818901ce 0x1af405a85810b32 0x1426f801306a6 0x1b7450e86d480eb) (w 0x15a457486c5192e 0x35641a940818306 0x22e42d800509be 0x1abc35e833d14b5)))) (q (q (q (w 0x18e453787c6816b 0x142c05a8c89067e 0x239c26c8013101a 0x1426f835309ae) (w 0x31e290850e816b 0x216c2cc808b016a 0xd4c35e80750726 0x3182045c00509be)) (q (w 0x20440380d50d8a 0x2e94040c18315d2 0x217c045885310c2 0x2d603a87ef0026) (w 0x217c42988610101 0x1d43f7808b0026 0x2e3c1b3882c8103 0x214c4308081074a))) (q (q (w 0x1d43f7808b0306 0x22c0c18c97016a 0x290a03ac0750fde 0x1b942c08081831e) (w 0x290c4ab88e28117 0x1d442b84bb031e 0x255462a8cb0816b 0x28d40c488570a6a)) (q (w 0x214c14887ef01cf 0x215c2a9885910c2 0x2d442d412780ea 0x14b460940b5824e) (w 0x39e0738856826b 0x13544068bf112e9 0x69603a8857016a 0xc64045c37d0115))))) (q (q (q (q (w 0xcf40458312841f 0x69435786a10726 0x13543e389c1000a 0x1d442b80b509a6) (w 0x140fd820e800b 0x1abc35087c71382 0x215c05a84d309aa 0x215c2968c1300ea)) (q (w 0x49c42d400580ea 0x24342d44005800a 0x23c59e40758ad6 0x634428408b897e) (w 0x12fc54840b5800a 0x32ec27f41278596 0x1c3c42e862b07ba 0x36c59080e3005e))) (q (q (w 0x20e409387d10302 0x214c01287c70fae 0x14428801310be 0x215c51a856b0abe) (w 0xbe2b480e70fde 0xbc38186c5087d 0x214c4308b83170a 0x15ac05a801310be)) (q (w 0x15a407387ef0ac6 0x8cc11f402f8b12 0x218423c80750db2 0x16242d4800510a6) (w 0x19840fa402f805e 0x1b8437286d50db2 0x215c2b4801310be 0x1401788590aa6)))) (q (q (q (w 0x6966868cf481cf 0x12fc0538b010f8d 0x6043e881470596 0x1a6c02583be83eb) (w 0x2f3c5e18a5d0686 0x2e1c24e877d0b92 0x1b5436c82630f1e 0x209c2b485850b16)) (q (w 0x6943f781f51622 0x39c2c0817702f6 0xbc42c855310ae 0x4c42f885310c2) (w 0x2d400288510716 0xbe0448cac8027 0x216c00280f310a1 0x2e2462740058026))) (q (q (w 0x2d62908c7a8027 0x2bc2073c45d13d9 0x5545dc40f391f2 0x556054818b02f2) (w 0x1ae41fd85210025 0x5e63508b348027 0xa320d2c5751461 0x4444b41f58316)) (q (w 0xb6418f8c708023 0x16244e788ea841f 0xa461ba800484b7 0xa662b48bcf16b5) (w 0x1fd2158c11311dd 0xb5e37588d10dd6 0xc9c16b86b70e5d 0xd0e1d38cbc85af)))))) (q (q (q (q (q (w 0x157216bc18d05ad 0x1a8c56b434b8b2a 0xd4e0808147161e 0x13ea1dfc45f1789) (w 0x10362af86d3153e 0x109a209c5771265 0x12540b9449d87f2 0xc6c002449582ee)) (q (w 0x142e1698d4289bb 0x1fe229ec9950d1d 0x7da2a9c7f70006 0x33e44fb455d8aee) (w 0xb0c03945619136 0x1b641ad83b30572 0x2cfc2cd8ab30abe 0x1bbc494819b0716))) (q (q (w 0x19341e58caa8b7f 0x1b5427686fb0c56 0x166c559855f0ac2 0x16fc00180ef15fe) (w 0x66c013880f000a 0x9e25d86ef1252 0x158640e80031041 0x2ed42a94027804e)) (q (w 0x2cfa013c561004e 0xc3a2dfcaff0006 0x304401345d380ae 0x841e18426804f) (w 0x250c63a833f003a 0x114a304c6bd0a42 0x1484536460d98ea 0x1aa62c98c428c2b)))) (q (q (q (w 0x12ec3778615004d 0x14840d38a70804f 0x104a37bc4bb0dde 0xc8c4c444138a5a) (w 0x19342c0853c8e5f 0xecc1ad86d70b82 0x12ca29ec4bb0dde 0xb2c4dc836f1182)) (q (w 0xe2c0cd853d0572 0x1bdc2ae84410ac2 0xd6c4c94027804e 0x39c2638a1c8a7b) (w 0x98c0e384e909da 0x157636a86d90df6 0x1b822b0cb6b0009 0xbd22e0c58b0cc6))) (q (q (w 0x198e1b486d704c2 0x1bde4dc88c10e99 0xdd437b818d0b69 0x1418d8b970716) (w 0x40c39583c68637 0x2374002410389ea 0x16d62af84fe86eb 0x346a37bcabb0d1d)) (q (w 0x1bee5ac870f08be 0x1b922d0c56b0b41 0x1cc62c48d030d0e 0x180656386011361) (w 0xcac2ab86770bed 0xb3c65145578b9a 0x17de0df8041000a 0x17a42fb8bf70625))))) (q (q (q (q (w 0x1de4359866f0d86 0x10400286170b9a 0x1042ab841a8bef 0x19de30b85cd0ef2) (w 0xf0a39bc9a10041 0x195412a873707c2 0x22c435986770cae 0x185c2e687790cce)) (q (w 0x17dc30b85cd1a46 0x19dc2438c0a8cef 0x106a33bc041000a 0x19dc16f82550cae) (w 0x1de42ab88b10bee 0x106e02086170b9a 0x358c20d81bd1039 0x1fda20dc041000a))) (q (q (w 0x185c2f945f797b6 0x149c3fc45f38b9a 0x106e4af841b0be6 0x17ce2698aed09e9) (w 0x1b4233bc3dd1135 0x1e2c28885558aaa 0xa5453182e109b2 0x9246b18a5f0cee)) (q (w 0x19bc2f385e91932 0x1acc20d8cc118d6 0x1de432e8041000a 0x1e2a20dc6170b9a) (w 0xa5453182e109b2 0x3302337c6170b9a 0x135c28945578aae 0x19de359852707f6)))) (q (q (q (w 0x2b0c33b8a5f10d9 0x1974317866714fa 0x106c30b85cd0ef2 0x145e8886e8837) (w 0x64249894a8cef 0x16e42d88573112a 0x124c0c7834c8927 0xfc12a8677106a)) (q (w 0x193432b81b704de 0x302c5eb8b2b137e 0x22c431780410d66 0x2402137c5cd0c2e) (w 0x227435f88a9185e 0x9bc1e585330a72 0x9be2938041000a 0x10c33785551765))) (q (q (w 0x92432b85e70bd2 0x3402124c5cd0c2e 0x95432a82df13c2 0x1acc20082491932) (w 0x173430b88b10082 0x9261378aef104a 0x21bc2e684871931 0x721a6c041000a)) (q (w 0x1f1452884050be6 0x30bc44e83e3178e 0x17a41e581bf0086 0x22a41a686570bce) (w 0xd942e687fb0492 0x18bc30b8a3b10de 0x9bc5778041000a 0x9261b28ce68087))))))))) (q (q (q (q (q (q (q (q (w 0x9bc577886f0086 0x106c02080050c5e 0x10c2ab861a8087 0x2054071840c8087) (w 0xc9c3f8426f8daa 0x11c0a1434d865a 0x10061b3874687c7 0x2a62202cce71489)) (q (w 0x13c00243898712 0x1fec1968910809f 0x28fc4808365147e 0x1afc25f87dd06ca) (w 0x25e467b87fa881b 0x22d40e3889d06ca 0xf7c4e4441b8086 0x1f72243cba30f8a))) (q (q (w 0xd9451a8487147e 0x106c4f585330ff6 0x21ba206c61d081a 0x142206c40d05ae) (w 0x10362068845104a 0x233c54581110439 0x1416c83210d66 0x15cc00c421d881a)) (q (w 0x1ba4341440d8af6 0x336c436421d843a 0x1fe220dcd6301de 0x144a243c32d14be) (w 0x124e10e86b30c0a 0x226a2aac0ef0261 0x1acc50c8d631436 0x29040028bff043a)))) (q (q (q (w 0x155e63985270c3a 0xd341b28cc311fd 0x2904002821d0d7e 0x16c65ff8c730c3a) (w 0x299a2dcc4fd0835 0x297c21282a9023e 0x140c18ac7038e 0x17a450d889e8bd3)) (q (w 0x1acc2f886bf11f6 0x155c2d885b90086 0x146398bff064e 0x17a630e821d1482) (w 0x18943598a1b1081 0xc9c2ab85b10b72 0x874520800517fe 0x1212193c5e90c3a))) (q (q (w 0x19d43d883db87b6 0x1de414a87531586 0x187435986ab09ae 0x295c19386eb043a) (w 0x1842242c52707f6 0x1ec401d86750926 0xfec52b8485159a 0xc9c375861d0a4e)) (q (w 0x124e1018a12890b 0xc8409244d78c3a 0x87430e86b30d96 0x1bac435848510da) (w 0x29d44694125864e 0x1b0c2c48a09000a 0x874359886b024a 0xc9c375848510da))))) (q (q (q (q (w 0x1aac3a98c62824b 0x1ec22abc2b1188a 0x18742ab8a350926 0x14cc10e848510da) (w 0x1acc19386eb024a 0xd343f987f0824b 0x49619386eb024a 0x226c3fc8d63009d)) (q (w 0x2b4a242c589145e 0x60c5c784938222 0x233c545848513aa 0x49410e89c500a2) (w 0x1e243f986b305b2 0x146021832106c6 0x39437f882f00c9 0x1240a1406581d6))) (q (q (w 0x2d8403281310256 0x109421a838106fe 0x228c43d889f0306 0x1961b2889b0bee) (w 0x28ea1b1c0531191 0x121635f87f912ce 0x1961b28cc300c9 0x140928d630439)) (q (w 0xf6c1e345b180a2 0x1de414a8b3f0cea 0x32d428786ab0b3e 0x276c52b85b1122e) (w 0x19427e852707f6 0x87430e80430d66 0x1440028125064e 0x2e9c51f87da80cb)))) (q (q (q (w 0x28d42ab87b707fe 0x494242884306ca 0xcac2998051000a 0x2c14359861d143e) (w 0x87426b83db80ca 0x135e51a87a8890b 0x8741ed861d1425 0x135450b84f48aaf)) (q (w 0xf0c1ed81250306 0x1214195872507be 0x6e43598a1f13d6 0x8742ab8605064e) (w 0x40403285330c3a 0x181439283df0786 0xc9c24285570372 0x19450f832b13d6))) (q (q (w 0x121610e86b30c3a 0x13dc35586ed090d 0x38c5828533043a 0x2934092836505ea) (w 0x287c19584850fda 0x187403289eb0d66 0x1f0a10ec051000a 0xf3c10e83df146a)) (q (w 0x1c141be8997059e 0x12143fe87ed06ca 0x287c4f5832b07b6 0x1acc028800500ca) (w 0x494193861d0086 0x134428e84f28087 0x1962698c8c80a3 0x2102092ca811539)))))) (q (q (q (q (q (w 0x41c002421d8212 0x103411c83c4864f 0x12944e08b488473 0x2a0421643db895e) (w 0x6455743ff87fe 0x45c39585e4890b 0x12041ab411795f6 0x12960a58d00890f)) (q (w 0x121227bc7cd0009 0x149c4214557803a 0x17a62c585a88b63 0x1b5a2f9cd631135) (w 0x12030c36900c2 0x16644554335866a 0x91432d8c208c0b 0x2ea4135897d051e))) (q (q (w 0x136428846118976 0xb9e17384e08c2f 0x19b2270c4d507b5 0x6043e98c7f056a) (w 0x2b9c5aa42b582fa 0x187626087ce8c37 0x21042c08c67145d 0x1b42312ccc30b56)) (q (w 0x2f74134434f869e 0xe4c5ae847b19a2 0x12be2578d2a8c5f 0x196e35a84d112d1) (w 0x19b62be851b0555 0x1252337cb730009 0x1f413487a9028e 0x14d409c898d18aa)))) (q (q (q (w 0x2afc00246758212 0x1a0e00188408cef 0x18ba359c65719f5 0x210c00188410a5a) (w 0x1b0e16b884f0dde 0x185637784bb0c29 0x325c42246c38d86 0x3bc18d46ed8d86)) (q (w 0x1bb642586ed1792 0x19ac51c814f04a9 0x2ac5548b1f139a 0x20240c087cf0596) (w 0xfd425386c3108a 0xfd42948b18829f 0x213c00188430e0b 0xdf433a472585ae))) (q (q (w 0x64c38e8a2f0dca 0x211439288410a6a 0xaa20c9c44b0d86 0x1c0c18d8b7b039a) (w 0x1d843d78b830706 0x1d5c3aa843f1352 0x2e141c9884b107a 0x297c2c480750dca)) (q (w 0xd1439846759a06 0x158c5128cd30db2 0xe4c42586750466 0x2c6c37688408467) (w 0x28744798d251092 0x16bc2d5845b0b0a 0x20f41b0818d029e 0x8cc421859f1096))))) (q (q (q (q (w 0x1b6436a826308ea 0x1b0c42281930fda 0xd1628d850e829f 0x1ea20a7c14f0635) (w 0x146c1a98c451246 0xd4c2b4884086a7 0x1fb411988430b3e 0x1b0c42284750326)) (q (w 0x1b520a7c14f0abe 0xc421419395ee 0x279233ac84f06a7 0x1c84263840701a2) (w 0x151c131874511e6 0x15a436a8cc300ea 0x1b0c422884b107a 0xc6a068c6610cbe))) (q (q (w 0x161441e8a5d06c2 0x15a436a8cc304c6 0x9a40a58a22880f 0x53c2c0840708aa) (w 0x346361884501a2 0x27dc203c5d909d9 0xc6c66c87ed01de 0x1b0c42285690daa)) (q (w 0x182c3558519108e 0x1ae41fd861f0cba 0xdaa068c0d11092 0x1d642ec875f13ee) (w 0xdae13180e7143a 0xdae1b580ef09d9 0x31544918be302ed 0xc6c1b587ed0a52)))) (q (q (q (w 0x162c2c2834106fa 0x1b8466186e30b02 0x3440c685690daa 0x21141c9884b107a) (w 0xb5c42783530d86 0x1d42a388f281a3 0x20f44218a2f1a06 0x1b5436c82631096)) (q (w 0x69463682688683 0x29741b08949031a 0x248c42485c91786 0x1dec11f85811636) (w 0x212c41e8a1d0eae 0x13f4131835b029e 0x344420851b09a2 0x211c2ba81b486d7))) (q (q (w 0xdac22a864f04d2 0x344420814f0682 0x1b0c42286d50db2 0x6045de87ec836b) (w 0xf5c39e879116ce 0x16ac2d485470512 0x161456882690dc2 0x21040a7884b0a86)) (q (w 0x1b5436c826301a2 0x17a21a0c6c3108a 0x21141a081b508f2 0xb2c58f41b58d86) (w 0x2c8c3f681810f9e 0x1b0c42284b107ae 0x1f3a1a0c0d11082 0x1fb43d48181024e))))))) (q (q (q (q (q (q (w 0x9a40d281090226 0x1b0c42289c30682 0x6340688841029e 0x1fb429a80ba86d7) (w 0xea425f87cf0302 0xae4326868b0d1a 0xdac1ad836f0dae 0x1b84424865d0c3e)) (q (w 0x20242c586c5023e 0x6d42af80d11082 0x2b3a15cc6c3108a 0xddc051436b9012) (w 0x11140c681a50b4a 0x251456688428147 0x38c098812b00d6 0x49c3e781810146))) (q (q (w 0x10fc2698bc70f52 0x15ac41e85630572 0x6341b587ed1096 0x6d42af86c3108a) (w 0x2672051c0d11082 0x18c214805d07fa 0x1ea407183870262 0xaac4c686590682)) (q (w 0x28c13484b107ae 0x6341b587ed1012 0x21040da855f0d86 0x210a02ec14f01a2) (w 0x311402e40a38466 0xdac3f680a30a36 0x6d42af818d0572 0x34442086c3108a)))) (q (q (q (w 0x306c27085bc80bb 0x2802051cc850a5a 0x3bc34b869508ee 0x6d61a98840829f) (w 0x213a0a8c15116c1 0x8ce29c852d0d06 0x14d441d81830fd9 0x2bd400242ab80ba)) (q (w 0x45608a80048573 0x121a0c1090fd9 0xd9408a42a5854a 0x165c2dd43779076) (w 0xa743688b0a88ef 0xb3c2718157049e 0xdf417a82f1037e 0x1ad42228043073e))) (q (q (w 0x38c16b883b06ca 0x55e28e84d118da 0x31b40ab81830681 0xb5c41d851d09a2) (w 0x55c661884082af 0x55e16b883b06ca 0x1435a86351809 0x55e27e81570b62)) (q (w 0x4541a0c5331319 0x147635b8bae89c3 0x1ac3e784a9163d 0x30a2a3c83d0df2) (w 0x2dc3e7809b0316 0x151c68b85ad0936 0x1154425883d053e 0x18c08c8047088a))))) (q (q (q (q (w 0x20ec1b28183074a 0x1ea4095813105ae 0xd0407181130202 0x2de16b883b0306) (w 0x2dc3f681090681 0x2de0ab84e11086 0x15a416b851d13f1 0x111605b83419082)) (q (w 0x12270ccdb1085 0x1382083c10713ce 0x2dc420844501c6 0x15a408340b782ae) (w 0x41e10e82d71076 0x167c2878403181d 0x358c0028cb504d2 0x1ad416b883b016e))) (q (q (w 0x2e842ce826882af 0x210426886b518ce 0x120abc0b702ae 0x168452f421d940e) (w 0x10d450a837f04b2 0x210c2708841022a 0x38c0218849107a 0x100e16b883b0306)) (q (w 0x100c27e85b102ad 0x2c62083c1070fda 0x202465a8269067e 0x55e05b85270d6a) (w 0xea201c59f04d1 0x1fb2222c5330c6a 0xb5c41d807d1506 0x18d421744e18b02)))) (q (q (q (w 0x1224247853309c2 0xb7616e800489c3 0x157c22284e109ad 0x15341348489091e) (w 0x178c5fc4445816e 0x13ec08b85e50d96 0xc8427a86af0d42 0x96208bc533000a)) (q (w 0x23cc21f894501d6 0xdfc1c085630ad6 0x212c41e8625086a 0x20ec0c1847506ca) (w 0x31143d4425985ae 0x15ac21f8703008e 0x4ac2d580e501d6 0x20f40c18259184e))) (q (q (w 0xb5c41d85811096 0x158c2d5425988ea 0x96456f87ec8913 0x9a442184f509aa) (w 0x45c29984f509a6 0x55c08380b7088a 0x126208bc1070682 0x2bc1fc84a70bae)) (q (w 0x1945e387a904d2 0x45c05b8533188a 0x157c08381571086 0x14da057c5691082) (w 0x5f40c187ed020e 0x224212cc2d71076 0x60c3f687a90e12 0xb5c41d81850f9e)))))) (q (q (q (q (q (w 0xd0425489048683 0x2ac12c857f0452 0x41c08b85a30896 0x60c3f681850f9e) (w 0x56a114c2d71076 0x52c3e78097165a 0x153c5be87a882b7 0x56c0ba8273014e)) (q (w 0x6143e7817d1012 0x9a40a581830fda 0x2dc11482d71076 0x2de0578117020e) (w 0x2bc05b8a2f0b55 0xde400240af82ae 0x41e0ef8004816f 0x1208bc1d50009))) (q (q (w 0xc5c00241578602 0x756469800482b7 0x120efc2ff0009 0x43c00242298642) (w 0x9661818004821f 0x12139c3050009 0x44400242ff91da 0x3fe07f80048223)) (q (w 0x1207dc0fb0009 0xbe4002410b8216 0xc06197800485f3 0x120ecc1d90009) (w 0xc7c0024303863a 0xb6616c8004860b 0x1216dc2db0009 0x76c002431786e2)))) (q (q (q (w 0x7860f0800483b7 0xcf20f2c1e50009 0xb940f3431d85ca 0xc7e172837a83cf) (w 0x1217bc2f70009 0xb944fc4321940a 0xcf64678004865f 0x121a0c9fd0009)) (q (w 0x2904002437193ea 0xdee4ff800486f3 0x12222ca970009 0x2b84002448f9526) (w 0x12a656d80048933 0x1226bc8810009 0x26bc00244e19652 0x14de4f980048a3b))) (q (q (w 0x122a3c81f0009 0x3094002454d95b2 0x15fe65080048a9f 0x122d2c2e51975) (w 0x5a400245a9936e 0xd661ac800482d3 0x1217ec2fd0009 0x342c00245b19a66)) (q (w 0x15662ac80048b77 0x122ebc2e50df9 0x275400245e39536 0x17a630380048bcb) (w 0x12062c0c50009 0x1e1c0024607927a 0x1a0e49580048c4b 0x120d8c1b10009))))) (q (q (q (q (w 0x1c6400240cf819e 0x1b0e5ea80048d17 0x12365cb810009 0xa1c00246ed9066) (w 0x1bf66258004850f 0x12384cc490009 0x32040024719961a 0x1c865d680048e3b)) (q (w 0x121aac2e506a9 0x374002471b8e36 0x1c965fe800481bb 0x12020c0410009) (w 0xb9449f472b930a 0x1cc64a9800485cb 0x12107c20f0009 0x5e40024737980a))) (q (q (w 0x1d26571800482f3 0x12249c4930009 0x1a6450040058206 0x40e015802909d6) (w 0x1d3645380431141 0x87c3db80f91a91 0x1eda0d5c1ab1332 0x4ec09f80f900fa)) (q (w 0x121c372421f9332 0xccc17a44878dc6 0xf64239433381e2 0x242c0d544738136) (w 0x3ac49041ab864a 0x6ae0d588a88eb3 0xb6e16d831704b1 0x27453982fb0b89)))) (q (q (q (w 0x100217dca790a42 0xc140ea431786be 0x1d7e10482968803 0xa741a38c750031) (w 0x148444483e10072 0x1b5c56e8c1c87c3 0x1a9c67447658db2 0x158c50e47798dca)) (q (w 0x1b6436b86c50ad6 0xda431382108ef7 0x15c456146278382 0x1a8c0ab45718aee) (w 0x144c2d985168aef 0x1e1e0e089828b67 0x10761ec86550839 0x1e2603e85290271))) (q (q (w 0x1e2e08280f90885 0x79a322c35b0c89 0xd94202478d84e2 0x194e23086528f23) (w 0x17ba3ccc11f11e5 0x22a2319c63303b6 0x10c23d7c569004e 0x87a3dac62b16ee)) (q (w 0x22cc196818912ce 0xc9c16c81de843f 0xc9c2d447bf86b6 0x18c10a47c783b6) (w 0xdf418781ed0dfa 0xab43a7839d1152 0x1f460ce8cd48f9b 0x210c3e687db064e)))))))) (q (q (q (q (q (q (q (w 0x1eda3dfc7bf0f8e 0xb7414381e50e26 0x21b419383750522 0x1efc436819f0f7e) (w 0x27c40e38652850f 0x33aa16ec2370552 0x31fc34887db0936 0x42458343758c72)) (q (w 0x14d431584308ca7 0xf7411d81bd17e2 0x119425385568f7f 0x2c8c3df823b09a6) (w 0x1f41e2423b87ba 0x194a232c431084e 0x2fc348423b8476 0xb9462c45c38b86))) (q (q (w 0xde1ee8089006e 0x107403f8c830039 0x1aac26985a5078e 0x6f42798253178e) (w 0x3482129c62b07ba 0x155c2d283c7094e 0x18ac1ee81bd09aa 0x74253849c85cb)) (q (w 0x8c0c08990893b 0x1f0c3e28427097e 0x31640718101078a 0x157c11d81bd05ca) (w 0x15f42ba849d0af2 0x13ce1ee862b04a6 0x15d427980370f69 0xde31583dd04a6)))) (q (q (q (w 0x155c24e868b0891 0x263462c80650d56 0x1c8431581bd022a 0x16201bc3dd006e) (w 0x1f6a032c49d0962 0x1fe2129c1811026 0x335a129c2531026 0x331c269849d822a)) (q (w 0x94c2d744f38476 0x2fea129c51b0476 0x6046438653822a 0x21f2279c3dd09e6) (w 0x1b146818663047e 0x134c2b584ff01c6 0x1f846438b830a86 0x169c0c087e30fb6))) (q (q (w 0x157c27985330022 0x8fc3bd46918a36 0x13fc07186c50cc6 0x1ffc2b5856309a6) (w 0x13cc3488801198e 0x174415585a70022 0x94c2af85330476 0x126c25f84b1094e)) (q (w 0x16243ed42ab806e 0x38c2d68a2f01b6 0x251c2af84d309fe 0x126c25f82530556) (w 0xaae11d80370a36 0x24ec4cf878d0bcd 0x18ac1ee82ab16ee 0x19ba155c4a70962))))) (q (q (q (q (w 0x2ddc00e8021078e 0xaac32984a70962 0xf740de82530abe 0x94e25f849b006e) (w 0x13fc01f81e70229 0x79a155c5af0abe 0x157c27f84f3007e 0x182c35082ab0daa)) (q (w 0x1b0405c864d0ce2 0xf7412985cd13d2 0x12c425f849b0c56 0x94e01b8411094e) (w 0x94c01b8411195d 0x16241b9886c8557 0xedc15a87f086e7 0x126c1b985ad02fa))) (q (q (w 0x2f4433f8681094e 0xdce32686d706b6 0x8fe1ba89cf047d 0x8fc2c4832310d9) (w 0xdcc48982f30d32 0x15ac2b184ff01c6 0x1b5436b8bd10abe 0xaac103823b037a)) (q (w 0xdc29980110a36 0x193412981db037e 0x8fe33f86710d02 0x38c3f086630b41) (w 0x157c2d68ced0302 0xdce409858914be 0x1f6c0c08ca912b5 0xdce35282a906e6)))) (q (q (q (w 0x33b41bac0e30cc5 0x204c52f85750b42 0xaa41b987f90ffe 0x8ec11f85e71276) (w 0x12fc24d851b0c56 0xaac1ee84a70962 0x6fc01b85330022 0x16d211fc25303b6)) (q (w 0x2fb41b9c6d901c6 0xbd21dbc3dd06ca 0x45427f437386e6 0x16044ad44119666) (w 0xc8c15a891289e7 0x38c2798bed0b5a 0x8c4208857509fe 0x24ec32686810cfe))) (q (q (w 0x8fc4cf85ef0d4a 0x129c258849b0c56 0xf7412982070846 0x155a11fc0370556) (w 0x1f12129c4d509a6 0xb1c4c4802f03f6 0xbe3158bed10de 0x21ba155c0e319ad)) (q (w 0xaac5f6802f0646 0x3404211862b07ba 0x12c42538253047e 0x8c215ac0370a5a) (w 0x76c31986810606 0x108c31583dd056a 0x127468042b5806e 0x12c42538253047e)))))) (q (q (q (q (q (w 0x1a1a279c0370a5a 0x198c446887d06c2 0x52c0bb85810dca 0x2fb40be886f0716) (w 0x13cc15581310166 0x18ac1ee884500de 0x8ec3fd88b91106 0x22a425f87dd1a02)) (q (w 0x129c129823f0a36 0x13ce01b852d0962 0x16d62ba810109fd 0x8fc68084f3056a) (w 0x14b425884a704a6 0xc8c017423f806e 0x13fc08987c500fe 0x2fb443785750b6a))) (q (q (w 0x14b41ee862b0556 0x23c2017c49d006e 0xc0416082550de2 0x6f408a80c505b6) (w 0x7bc01b852d0a66 0x31631581db07ba 0x340215ac07f120d 0x14b40ed829d018a)) (q (w 0x1122062c02f006e 0xad40de81130202 0xb061ee862b047e 0xb0416dcb3309fd) (w 0xa742f78d010c9a 0x14b4017862b07ba 0xdf453d42c1806e 0x19ac180c6e304aa)))) (q (q (q (w 0x1a3435286ad0cba 0x157c36a864d0bce 0x21bc163810109fe 0x7bc1b983b706b6) (w 0x6fc01b852d018a 0x18ac11f82b50892 0xb040ee81bd07ba 0xad61b2837283df)) (q (w 0x21bc163854b19f5 0x195434f86ad056a 0x7bc680841d14fa 0xbc06282c1037e) (w 0xdc296823f0c56 0x2d1c17281da805f 0x1aac269899f083a 0xc72017c62b005e))) (q (q (w 0x1b5c532835b1442 0x5401e864d0ea6 0x267c2f3841d0aae 0x134c27884ef0b4a) (w 0x6f435086ab09aa 0xbc299862b07ba 0xb6a01ec23b006e 0x195c062c1e7007e)) (q (w 0x7be01e802f0c9a 0x7b4160c3ad0621 0x12442ff868d0d12 0xe41c3842b07d6) (w 0x1ab434f81bd1a1e 0x18ac1ee85e70b8e 0x7c434386e285b7 0x95c67e865d0bfa))))) (q (q (q (q (w 0x22dc15482db03ce 0x7bc2f386c10b8e 0x22e411f862b07ba 0x6fc15a886f108a) (w 0xdc296803d005e 0xf742be835483df 0x1aca16dc02f047e 0x44c0f382450586)) (q (w 0x8fc315857509fe 0xf401782b510de 0x14b40df82db1a02 0x3120f7c1ef006e) (w 0x7bc36080b90c9a 0x31601e802f07ba 0x6340a581271239 0x16d427f81130f8a))) (q (q (w 0xbd4437835b0aea 0x17bc32b829d056a 0xaac062862b07ba 0x7be01b852d007a) (w 0x2b2437c840f0bf9 0x7040e289f10a16 0x220c15580b303de 0x267c2e3803d1172)) (q (w 0x18ac1ee85ef0c9a 0x3144f488b71152 0x8ec3fd802f108a 0x70601b852d0a36) (w 0x7be21580570631 0x44c08087c507f2 0x157c43784ff070e 0x8fc0de86d517a2)))) (q (q (q (w 0x267c3568347007a 0xf742f786570c9a 0x14b40e08d010c56 0xf6062829d006e) (w 0x31632b81e10bdd 0x1a842f3864d0821 0xf431583dd0d3e 0xfe449284da8383)) (q (w 0x13fc0f28253078e 0xd6c08a8a3509c2 0x195436a86d70abe 0xbc11f85330c9a) (w 0x8ec18d88350382 0xf406281bd006e 0x136a155c3dd0c56 0x1a24349828f17d6))) (q (q (w 0xc6c37888350556 0x8fc29981bd0082 0xf4062802f0476 0xdc29683dd0c56) (w 0x134c172402f8382 0x1b641918644807b 0x10aa0e0c55f058e 0x1a2411182b712fa)) (q (w 0x1b042f786f10d26 0xf7411f852d0c56 0x7fc01b85330382 0x88e4ef85ee8383) (w 0xaae2af862b07ba 0x307c37883870581 0x1a34344869f0d5a 0xfdc24889df0bce))))))) (q (q (q (q (w 0xe42158015037a 0x8fc31583dd03ce 0xaac2af85330382 0x79c63180370a5a) (w 0x1bc200ac1c10556 0x1a4c34f86ad1846 0x99467e8beb0bce 0x5412280b90cae)) (q (w 0x8fc296862b07ba 0x70415580370a66 0xa3c32e8300802b 0x179c34986890d4a) (w 0x1b5436c864d06b6 0xb6437880c50abe 0x14b429981bd0636 0x18ac00a8037047e))) (q (q (w 0x17c0f7401587ba 0x1f0c666802280bf 0x70650782f28173 0x10ac04580630171) (w 0x8ec0de8101078a 0x79c01780e3047e 0xfc1ee85e70cae 0x21b2045c62b133e)) (q (w 0xfac0e083b70e5e 0x22c0fd807f0856 0x6fc01f865703ce 0x18ac1ee899f0bce) (w 0x13c4071802f047e 0x17a045c0370a36 0xad43db886d0716 0x13c411f862b0202)))) (q (q (w 0x146c01f86ad0d3e 0x22c1ee81bf006e 0x33f45a681e68173 0x1b84372865d06fa) (w 0x8fc31580b90b12 0xfe017803f0116 0xf2405cc83500bd 0x44c356869f0202)) (w 0x22c01f85ef0cae 0x8fc31583dd037a 0x7f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,544758907138882669340208971828),(3,127008962781399),(4,722987208043732520057752944644),(5,548888),(7,761196308224704647),(8,16644776003),(9,8781695141207990845655),(10,15369740501),(12,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,15101075577),(22,2951623180726640427013),(23,15369674848),(24,123708011643042),(26,58337607600936672474448025),(27,15369699541),(29,1044953874766020741),(30,8449568168491772575797),(31,125908376789045),(32,15504023604),(33,2040039),(37,3800484196624749502471),(38,2150158271677774314969489882955825),(39,8412152194057900466201),(40,1121517267924459716),(44,1044953874766004359),(46,12953387048),(47,74357498132406382861107335),(48,3557179437),(50,1044954974814503047),(56,876630),(57,999894786331918496),(58,6510329933),(59,95119098388615),(64,123709958037712),(74,3911169147076663033916),(78,1117016417478754424),(79,1062970472298815621),(81,69219305207690767400976544),(82,1216014784571498502),(86,837764099563708551),(87,136900472741928),(88,1013423728363954336),(89,391835709247488007),(90,68010268689594547740885152),(91,12684992564),(92,609136624700673081800719089799),(93,972894630453903513),(96,16711950505),(97,7674566190327542120583),(98,1044961020786090036),(99,123709958054086),(102,1117016417612955768),(103,6789185535631103828020),(104,106114147065896),(106,4362559520),(109,436871705521192977),(110,7231862344207974834228),(111,71335183677961896652873934),(115,630853),(116,50583239565331),(121,207993875794613579707081441286),(123,932341890627543180),(125,84122639949876),(127,10000425012),(129,3136185197056112009221),(131,95118829854772),(133,84122639835188),(134,8265100695865148883040),(135,117108257234996),(136,10000310324),(138,14295408692),(139,95119098552372),(142,53332153114656),(143,6510207008),(146,74357498236005668710121607),(147,106113610686599),(154,15101239429),(160,1121520014622662804),(161,2150185501824687082370019671310342),(162,490943490231140372),(166,14698053779),(167,454917993894682649),(168,14905446628856175231008),(170,8191291221915823628433),(171,828760198978109492),(173,101166680678452),(177,1004423675800354956),(179,454892702778335252),(180,103365435621428),(183,436896998315532313),(188,116008745599028),(195,1842007436194955310),(201,1044961022799544412),(209,136904768659640),(210,986405429000274068),(213,963876433397809238),(214,16711852201),(215,224307217989731),(216,101166009712692),(217,5704802357),(218,963886879765110824),(222,15369674915),(231,74961665497931820455960601),(232,262473513614020486333089488900),(233,10773348927599370608644),(234,135252682407988),(236,92919806599220),(237,125905424130100),(239,846777896961998900),(240,125905692565556),(242,125905155432500),(243,774711505958502453),(244,1026915284316102788),(245,1010191112280821755587106193452),(249,53881572859923),(250,13758505095),(251,123709823819969),(255,1941725),(258,1035923583082487942),(260,12886237208),(261,385063),(262,51681409081377),(263,117108995465268),(268,454917442997755909),(270,16711663668),(271,117658012811350),(272,16712007833),(273,1044961020786016348),(275,4362567727),(276,16711622708),(281,1013429224444977192),(282,1153058410315161825),(284,8302030241950000758918),(285,15369674905),(286,14094074003),(287,15369674961),(288,56630687973455),(289,1806001728584532012),(292,14831591477),(293,828755250907390085),(296,14429618323),(297,117112150016204),(298,102266259734690),(300,846774597487591476),(301,32040297792477357595574348),(303,936843840987472014),(307,105016045478050),(308,981897982156013608),(309,9445804950009255952588),(311,65289853058609664890413097),(313,846777896022474804),(315,15906668685),(318,32038895664264827327799312),(320,459403450238091317),(323,8449572657244570042420),(326,112710680453255),(328,12953559092),(330,1044962122311327879),(331,7969961802832651796612),(332,262473817284497086815886540806),(333,131401304367238),(334,15369609380),(337,17614360175953655691944139750933315588),(338,123709488275508),(340,3959857188),(344,118761551708293),(348,120960709206068),(362,70126184012817578937352326),(363,2040001),(364,1466420),(366,1639361395613409321),(369,123708951216273),(371,29622114057800030328627237),(372,1116977928732704888),(373,855785087021907976),(379,103916265316404),(380,101715899752500),(381,9445849982156366151800),(382,1112492474402897972),(383,846764700742025268),(385,12416524340),(386,12416393268),(387,16711688345),(388,1008922872884494423),(391,12752191654),(395,1842030526073380910),(397,1581108),(398,9150449853404493840437),(399,864795044787617845),(400,136901815468084),(403,10268876852),(407,864783493606318120),(408,123709957873817),(409,46733271146501),(410,136901614182452),(412,1335320),(414,135252279459892),(415,981902929958592674),(416,864795043981426740),(417,633895426335075038124895051938),(418,122060220833990),(420,101553347939368098071150657),(421,137454054760658),(422,136901613322264),(423,16846110909),(425,963862687354888232),(427,262472306053458114634320543810),(428,117109330845748),(433,382845004546236437),(437,8117526751522548031528),(438,7969961819876021706887),(439,106115557081250),(440,136900204724276),(442,9999654957),(443,7859177758897700577320),(444,140754200363060),(445,828760199582089268),(450,74356280539201229489848452),(451,106115691282594),(452,1040437629144154287),(454,118760209064072),(464,382843355748802585),(469,50583239294995),(476,80273342496835),(478,262474421489161483201370275844),(479,490947339595644932),(480,3800470684180291043351),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(486,7969858232136789860416),(487,127006345150599),(489,1459212463857246212),(490,1459221259950268420),(493,8302016733900568805522),(496,8560320698225388011653),(497,2738387770309116216105238545154068),(498,120411020501188),(500,1026937276964839556),(504,1468220762757849094),(505,1468229558850871302),(511,74357498236005668710023303),(512,135252682154036),(513,8228229759804418359336),(514,7969952762092520382505),(515,4021845122214286106644),(516,1035945575865442438),(518,123709890871429),(521,123709353992340),(523,6778486829),(525,7896071208008161861657),(526,15369781453),(528,1013430876867526816),(530,6778527789),(538,436884902144024601),(541,262471398990104467996261335084),(543,15053020595190753755202),(545,923326993851793540),(546,135252279681076),(547,436884902143926289),(548,932334193106534532),(550,14610298739071461736514),(551,986377388634980484),(552,32040297765454109959757868),(553,119860593524899),(556,55531042119757),(561,1076480171736342663),(562,574469467897403966789476565124),(563,9445804950009255690412),(566,8117526774615312072845),(568,6778798125),(569,8707894648065815584913),(571,9187491979584291397839),(572,663631),(573,9445746396066469290144),(575,32947139744644019507281964),(577,4058707082415199346758),(578,8043730788922128744582),(579,32040076400021075927777342),(580,53332622925856),(581,8412201745201760739369),(582,8302025743848468627616),(583,8449437545956878884916),(585,954845043612090420),(586,113812205469850),(587,113260906021007),(588,14429986868),(591,53331481591825),(593,12396648917279309037584),(594,1008919579920130144),(596,14429610036),(597,8781663611061588770958),(599,140752589619405),(601,9076725930254493024400),(615,454889953395154949),(619,68915560921586090655162420),(622,12953526324),(624,103365100077108),(625,118210252128422),(635,103915527094324),(639,1031445275242807444),(640,136904298971296),(645,53881908666387),(647,122060287959238),(650,15101255887),(652,130857387729111),(654,7859141735599918301236),(667,125906430828596),(670,1941693),(672,647239),(675,557139516457641663908730273844),(678,968358592548855860),(679,1031425481684066356),(680,9076816019291618295955),(681,963886878691368984),(682,382835107532316680),(684,125904350126132),(685,1108009767241400475),(686,262471096758649564338632073236),(688,14295769140),(691,247613700556247612757293187076),(696,8302030245798761463872),(699,1112490274037334068),(703,68916741540233903724462132),(705,1013431426019229760),(707,1044961571145883813),(720,33551491960485439341019180),(724,101166076821556),(728,1112492474402644020),(729,9482734463104530923718),(732,7083986621302783254553),(733,135251675521076),(735,8043744303019680432249),(736,6510207023),(737,5192886188119527041940888235417737),(741,127008022667411),(743,15436906723),(745,104465953792135),(746,490947890223923237),(747,8264825944947502260245),(753,127006345199668),(754,684629065969598488),(756,15503532084),(761,7896161280000776478773),(762,391858250309730311),(763,136903425425432),(764,135252682408099),(768,14905446628855503986720),(769,8302021240249244057760),(770,1026944425064693846),(771,103366442246196),(772,70125999540869944216666244),(774,74357239914028594380767395),(776,633895426298181567571474153676),(777,1013431976446238880),(778,15101255873),(779,1108007568621101203),(781,62871005538427247334113413),(782,1013424826398081040),(785,414366354318458926),(786,125906699231284),(787,29140078370854),(791,77379554463064066933194792),(792,459418844273319980),(797,963886881375723584),(798,436884899660742676),(803,1044962118687047842),(804,12885778485),(805,14905203422929881440260),(812,990906280989720749),(813,1121515068901204103),(817,3557138452),(818,201217473757262),(822,118211795853459),(823,959382182504931380),(825,60480052543535),(826,1117010366607040552),(827,846777896961876020),(833,1112492474402766900),(834,88255311515560969450618884),(835,3910998008641085620268),(837,1044961022799028276),(851,4362584109),(852,1153045214430716119),(864,129757876101316),(865,6789203543977064112180),(866,6913007695),(868,16711950489),(869,532373459644927459483718492212),(871,105015374389413),(872,16846110906),(877,490918750682685478),(878,50581897322528),(883,12349390942),(886,117110337724468),(889,1751936540138848260),(890,1044958823105216708),(891,1153051260939010110),(892,1787965337157812228),(893,11953954086056383250441),(894,1013411081496887348),(895,1823994134176776196),(896,15503843494),(897,1842008532686258180),(898,14430101657),(899,15503655084),(900,7859159753297231028276),(901,6778396717),(902,3318031),(903,56631627382820),(904,101165808427141),(905,828750302635262087),(906,3318037),(907,1116976830026424440),(908,8117526774614708133940),(909,1108002617194389556),(910,8560158537849188417588),(911,1841985443277717510),(913,1153027619828400290),(914,1044961022799355956),(916,3252517),(917,118209849376820),(920,92918665748532),(922,3252519),(923,1121531562716495924),(924,936844940499099784),(925,614084758006532751171349807224),(926,1769972931565568044),(927,1787960941393371154),(928,1783483730447679532),(929,14757836656814993080338),(930,1819512527466643500),(931,1842030525603495980),(932,990909030103818292),(934,116556286443604),(935,436884902009708561),(936,1040455223477846212),(937,135255434215631),(938,14352044320389790793794),(939,14499618272979467206722),(940,238718270792998917),(941,29139474259987),(942,1008890439170834528),(943,65289927223913072338960408),(945,31133308248328310979305516),(946,32040076422537974687219772),(947,1044941227764793508),(948,95669055668379),(949,999893686149185678),(951,6107603012),(952,3252549),(953,127008693756039),(954,3318085),(956,262469585269279608980711620654),(958,3252551),(959,3318087),(961,14942340130748496445506),(962,2150158273189152981948456065581074),(963,490921499461754888),(964,968361891083747463),(965,923326994321678470),(967,32039854998555396720312336),(968,7969952762092855926825),(970,3318097),(971,9150521906049252991096),(972,2150175605558333572409563680178208),(973,262472305979671137239970709570),(974,3318109),(977,3318111),(978,16845832286),(979,80273342496875),(980,756685010740740136),(981,1026900988382969956),(982,954843394345042004),(983,7896075724802465906773),(984,864771401797632064),(987,963850593599782998),(988,292756517445337105),(990,1035908187637710950),(993,684627416702812184),(994,1008886589873487968),(997,3468379737510098706453),(1000,101165338624145),(1002,32988905766931),(1007,140754200338657),(1010,51681408983073),(1012,123708749963454),(1025,1013431976714739857),(1027,6778691661),(1029,972895730301075622),(1034,486444288650321940),(1035,9445746394417000456352),(1036,2150170653798176453410861072367660),(1037,292768063391211537),(1041,8523364153080813461596),(1044,101166009253940),(1045,1002757123929979716446500044806),(1047,391835709717291015),(1048,29140413947945),(1050,12819202210),(1055,454900949786730537),(1062,3579091739246523310141),(1066,1116968032187777040),(1076,2150098844208105591415719610859524),(1083,32040297616812779986280454),(1086,2150098844208105591415721020260358),(1090,1117012568181407864),(1094,770095),(1095,8301967167362874613896),(1097,9150598491986426708088),(1100,1116972980930379896),(1106,15101255893),(1117,56631426015279),(1120,135802438254779),(1130,32040223973969267557703684),(1131,51682885672982),(1132,779213455983067284),(1133,382838957635182617),(1135,53332622811168),(1136,1071984270166614182),(1138,51682885394454),(1140,1130524467246309524),(1144,1153049061848645807),(1145,262470492037476332793191841836),(1146,60480052568134),(1149,977386680309416000),(1150,119307280253012),(1151,119305065365528),(1152,119305065463832),(1153,1116981226327769152),(1156,119307280056404),(1157,119307280056406),(1159,977386682524008512),(1160,1008925076136075360),(1163,127008090284242),(1164,1108009217821393049),(1165,990910679573217485),(1167,122057334734993),(1169,122060287959175),(1171,104463940657294),(1172,140752589643984),(1174,1013430876934627488),(1175,101165338624136),(1176,15235268792),(1178,292763115857453076),(1179,7969952820925654245509),(1184,968383332164452484),(1185,1044958823038181538),(1186,15089828501747556081668),(1190,104465954054279),(1191,2048766033420227578026672261546020),(1192,495452588557590569),(1196,1044953875101622408),(1198,454896551270359060),(1199,16711983257),(1200,101715093651496),(1201,391830761445163027),(1202,105015844151461),(1203,119307280253014),(1205,118761551667347),(1207,104465954103465),(1208,2150185501824687095884667313881094),(1209,8214613602077204696530230297436181),(1211,123709555400902),(1213,382843355748802580),(1215,9445804950009255952581),(1216,9224371956932157210771),(1219,14429913251),(1221,125355601207437),(1222,118761551667348),(1223,972865490711117969),(1227,454896551270432809),(1228,972878685320454277),(1229,554661822141755223577707290760),(1230,8265105224756295368846),(1231,1044961022799683748),(1233,53332153090118),(1234,14905446628855973773344),(1235,140752857964720),(1236,274854729019115366590001463342),(1237,90712930852902),(1238,436895898468360217),(1241,454892702644117542),(1242,10847144908894574551076),(1244,106115355779234),(1245,7674638256168252833927),(1246,463926291520200745),(1250,16510288035),(1251,53332153114694),(1253,140752589594784),(1255,5839142991),(1256,486444289657053225),(1257,1153058409375523029),(1259,35737685065760),(1261,15503482966),(1262,1071984268622536753),(1266,53332018872340),(1267,6174548021),(1269,136904768659609),(1271,81919790981188),(1272,7248240693),(1275,414377898519330841),(1277,7674633752568625463432),(1280,382835108740366361),(1281,8707709976289488437393),(1284,436896998315434009),(1285,463893304023654407),(1286,118210453332121),(1289,1044962118283829335),(1290,53332488675360),(1291,121502545141792),(1293,140754200477909),(1294,269902968788186869195566759980),(1297,14899749018),(1300,238713322386694149),(1302,32989308690452),(1305,115460667506835),(1306,1745043),(1307,1040437078246555688),(1310,3911146644473500827673),(1313,1013431976244936864),(1315,972895731307806868),(1317,1121523864994226360),(1321,7382720599),(1323,118761685827731),(1324,60480052568102),(1326,33551491928950896100589612),(1327,7382769751),(1328,6107619350),(1329,108312969494662),(1331,4095636594410358423596),(1332,117108927635517),(1333,123709823844559),(1339,990910679573102613),(1343,990895284665188500),(1346,1013431976714698905),(1348,1107986675349397639),(1349,127005942497415),(1350,1130533264211607716),(1351,30528476340580330452099078),(1352,936845490254913671),(1354,1108016912322150575),(1360,122058140147872),(1361,8117414159882596286597),(1363,887310292400414868),(1365,1040455223477338247),(1366,6494006103054195196039),(1368,35737148006417),(1370,12953518246),(1371,16711950520),(1372,532369834048249402894339637383),(1374,968391031967482004),(1376,262470492258846274375257702404),(1378,999908531435208839),(1379,35737282355232),(1380,2150190453584585897409895756611588),(1381,91812442480676),(1382,118761685926023),(1384,6510305342),(1386,436899747228819481),(1390,6376087612),(1394,2150168177918171692144604718940204),(1395,102266460979345),(1396,53332421550112),(1397,454908646972080165),(1404,1026918033095172228),(1406,1117015317564457080),(1408,936845490254913669),(1409,123314344769850798227685442),(1410,15503909077),(1412,35737349513248),(1416,53332018855968),(1417,9187491979584290947217),(1419,1117010369560707136),(1421,127008492937429),(1422,401455),(1425,120960574849177),(1426,67707741960662928678068360),(1427,81915763957768),(1430,1548380),(1431,32038895664264827462058000),(1432,1040450275608494216),(1436,463926292795170823),(1437,15089733919008555704326),(1439,981901280825409620),(1440,32038858743756181790359570),(1441,136354073288824),(1442,14430150751),(1445,876636),(1447,47833453633555),(1448,6912745519),(1449,6174548027),(1451,382828510462550021),(1452,59380540940324),(1455,463924644199129120),(1456,1819512527936544812),(1457,59380540940356),(1460,55531578957860),(1462,876638),(1463,6308765755),(1464,14942340134597927993410),(1466,391842306787057683),(1467,14631444613),(1468,436884902009765913),(1471,1044943978355630216),(1473,463922444504342535),(1474,51682885181459),(1475,14610298741271156064322),(1477,1121517267924459668),(1478,53332153114692),(1479,53332622876704),(1481,262472003526792244406902038574),(1482,779210706197250184),(1484,8301823051074750234764),(1486,1044953874564259973),(1488,1108004270019068111),(1490,436884902143983641),(1491,1044953874094497927),(1493,436900846606229529),(1496,136905708208312),(1499,8117490733720645304465),(1500,936844940499099788),(1501,123314344747336098625716290),(1503,463926291318824992),(1507,120960776315027),(1508,262471096758649569834780794900),(1509,136904567431383),(1510,16711950551),(1512,7248289845),(1513,16846110911),(1518,1153045214162182304),(1519,1035950524204638342),(1522,70126110248360382821957830),(1523,1826926),(1524,104465954103431),(1526,8560320682272401825812),(1527,25390246427772384673071110),(1528,950348592085876873),(1529,123709890871459),(1530,7248552021),(1536,756688860038086696),(1537,9445746396616225063105),(1539,1153058410315161784),(1540,123709353918617),(1542,1108004270019092678),(1544,15101239489),(1545,123709555384453),(1546,8302034753247485034659),(1547,1013431426489106595),(1548,1121531562716487864),(1550,269902968640626434002379194434),(1552,1153051262550024368),(1556,118210453455014),(1557,1153045214564901024),(1558,52232909922324),(1560,14429986979),(1561,123709488152729),(1562,5704925261),(1563,990910679573217413),(1564,6510256195),(1565,972895729361166471),(1566,14942245541958624911366),(1568,7822077086474584399959),(1569,1153045214564942039),(1570,120960776315013),(1571,1121513419298078873),(1574,6510272579),(1576,7895967656007152246870),(1577,887265758219247657),(1578,118757994471557),(1579,55529833930793),(1581,14499438108649850052614),(1582,72241878047170970334658756),(1583,936836693155217543),(1585,121510330744965),(1587,136904097587413),(1588,118207768854673),(1594,1108009218089877719),(1595,8449622214436684669076),(1596,972878685320454279),(1598,8449613206687674122437),(1603,981897982155816976),(1604,15101255815),(1605,77378373754329416970027168),(1607,1153045214564941984),(1608,95118494408840),(1609,1153052362330136784),(1610,1013428675763445908),(1611,53332018831392),(1613,10847149439983603220486),(1614,1013431976714764496),(1615,1013431976446263501),(1617,35737685082148),(1619,923334691372802184),(1625,1044953874564677768),(1626,135254628827351),(1627,136904768757913),(1628,131407076245681),(1631,1044958823105200264),(1633,6510256188),(1634,140750441873570),(1635,981897982155882520),(1637,14698602694),(1639,2150170650171030010138756093460486),(1641,6174449709),(1642,828750302635262097),(1645,53332153114644),(1646,122060220809414),(1648,35737148137504),(1652,262472003526792244406432153644),(1654,1022438075987951764),(1655,12349464742),(1656,12349464745),(1657,1116976830227726456),(1663,32038674249289998237229062),(1664,1008926177124515936),(1665,6510272559),(1666,114905475416151),(1668,122060287959187),(1673,122060220710995),(1676,122060220711059),(1677,1459212463857246217),(1678,118209849376915),(1679,120960574496901),(1681,127558852821127),(1684,6510272574),(1685,1153045214162190541),(1690,972878685320454291),(1691,3726656680787848798228),(1700,972883633122779284),(1710,10773132750418941878293),(1713,53332018733109),(1715,855787843787800717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676027 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc2d089510e8d 0x1b5c2b1856b06d2 0x22b442189f10daa 0xfac00889a3115e) (w 0x11d43a980390856 0x94c01e81dd0c9a 0x179c20e86a10986 0xfc67684ff133e)) (q (w 0x14cc28d862b07ba 0x54017823f006e 0x135405c83c68023 0x33b427f868b0d42) (w 0x31400a823f037a 0x4416c83dd0c56 0x4c200ac011022a 0x247c3e7403780da))) (q (q (w 0xf640482571562 0x9745bc80030f35 0x118441e884b0ec6 0x1b8432f86d90dae) (w 0x12ec04081b4807f 0x1b942c08589108a 0x5fc016408189fa 0xa3422a87cf0942)) (q (w 0x180c24687a904d2 0x940c78579146a 0xb642284bb0a5a 0x29401685a115a9) (w 0x2d8438687950dfe 0x6d400a8847084a 0x20f442586df170a 0xdf41f783ed09fa)))) (q (q (q (w 0x290a016c08106fe 0x2960c7808b8976 0xc42086e10b02 0x17fa05cca5f108a) (w 0x132c01f836719fe 0xb45c185030d2a 0xe041bf80b90dbe 0xe7a016c0811096)) (q (w 0x205c134403f82a2 0x2e60cc85bc8103 0x18ba062c57914d5 0x11ec04041138dde) (w 0xddc1f181148103 0x104c42387a901c6 0x223451a80151826 0x9a425a8c9f0b02))) (q (q (w 0x20ec062883d1096 0x165404540c58226 0x316296818f018a 0x26a2089c1871605) (w 0x20ec56a802d0ac6 0x20f4425854100ba 0x162403a8d0314be 0x26a20a8c0c5108a)) (q (w 0x212c0c1802d023e 0x1d46818a5f107a 0x17441d41878b12 0x268c26581870333) (w 0x546062884502a2 0x2a9a0c3c1e104b1 0x5e436c866f0312 0xb64087870906b6))))) (q (q (q (q (w 0x7060a887ed12c2 0xd9436c855f06d5 0x1fb40e081890332 0x3543cc415182a2) (w 0xe942b5856304ba 0x1b645e88183044e 0x161424441c186ca 0x21140e0819883bb)) (q (w 0x316425883d018a 0x13d20f7c59d0805 0x147c08484d10abe 0x54442180c50fda) (w 0x1b641b28198818b 0x15f45db40c5818a 0x210c2be82b88333 0xcfc1a2423f82a2))) (q (q (w 0x210c404823f03de 0xae20f7c0c502a2 0x54442181ef0aea 0x2bc42240c5818a) (w 0x296062884f014a 0x2942cd818f0101 0x213c05788450a5e 0x2bc42286e9018a)) (q (w 0x1cda040c0c5109e 0x15467f40a58d6e 0x3161ae8a2c80ab 0x18a40578cb71089) (w 0x16f468483da82a3 0x31d40ca85991232 0xc42185250d7a 0x213c04088411012)))) (q (q (q (w 0x15a442686e483df 0x7bc422823f9986 0x1fb40a880811082 0x7be37487de82a3) (w 0x1934558861d0d11 0xde41978bd10876 0x197432f88450dd2 0x1b841bf8629015e)) (q (w 0xb444686e5109e 0x210441e884b1086 0x310a016c3930102 0x130c2d942458b32) (w 0x7ac22a8c350fd2 0x210441e884b0e8e 0x1664122803d0102 0x1af41bf838106fa))) (q (q (w 0xf45d58844807b 0x210437286e10cbe 0x54401685d10102 0xf6068883a805b) (w 0xb60408841005a 0x592068c43b0db1 0x21020a8c0970222 0x19d20f5c0811756)) (q (w 0x91604088410086 0x49201dcb770075 0xec3d483ff08c6 0x1ae430c85cd14ae) (w 0x1fb201dc3fb0a32 0x20ec01d852903d6 0x1741228007108a 0xfec665802d1092)))))) (q (q (q (q (q (w 0xb60168849048a 0x15a402e832f0081 0x2044208007108a 0x3bc0a289f6800f) (w 0x49625d8c9c8077 0x21042b488450b02 0x15a442285210102 0x5160408841005a)) (q (w 0x1fb40718c690f9d 0x325c4d684ed030a 0x117c22d87a10b22 0x11fc39e8433086e) (w 0x20ec5a984fd1096 0x2d44040884100ba 0x1b54131805d1076 0xb42e881450db2))) (q (q (w 0x21041a980071092 0x160428040078102 0x213c0578845031e 0x2352003c02d000e) (w 0x139c274845701da 0x1140ac8258805b 0x8f416c87a903ca 0x20442080e301de)) (q (w 0x115c5e44045800e 0x1064022414589da 0x3374288840b07fa 0xb426181450d7a) (w 0x16ac42185810b16 0x212c56a85af15d2 0x60c003855f0ba2 0xcf2016c0811082)))) (q (q (q (w 0xd941938045860a 0x1c2af86bd0db2 0x2044af884f036a 0x1ea2016c02d0fda) (w 0x315419384a90f12 0xf20a2c1890a52 0xb60408841005a 0x210400181ef109d)) (q (w 0xf601688450102 0x250c206857b0c11 0x1c404862b0976 0xf4421802d108a) (w 0x15cc28a8268800f 0x1054210402d8af6 0x14a460081391866 0xb6644802d0342))) (q (q (w 0x17441d8d630289 0x204420802d108a 0x2d840268ba4805b 0x201c36e8b5316e2) (w 0x16ac2c58ae90b5e 0x211c41e884b0306 0x1fb402e883b000e 0x15a40408841005a)) (q (w 0x143a016c0811082 0x63c2108573016a 0x12ec29088090b32 0x962016c02d108a) (w 0x30f4325403d81c6 0x1b4c276404d81da 0x1ba431a861080bb 0x34ac00380810086))))) (q (q (q (q (w 0x213c37482330976 0x210c04088410006 0x6d44274007805a 0xb40038845015e) (w 0xb619b80078102 0x15fa040c0271165 0x2be08782d9060a 0x28a405ac6ff0c01)) (q (w 0x181c33b8898828b 0xb6441b8cf109ee 0x85a0acc303129a 0x1de41ca81b59a36) (w 0xc3698b690bc2 0x7ae18b877706be 0x193c3bc83951369 0x1c39a81eb0daa))) (q (q (w 0x9640b48741037e 0x109416c835b06be 0x268c261874883d7 0x1f0c21c85410ade) (w 0x33a41e7879d0c62 0x193c1be837f16c2 0x1b6436b80950abe 0x2c51a811503d6)) (q (w 0x1fdc2f882d91002 0x1043fe84250006 0x180c66341eb8fe2 0x22a119c52d0826) (w 0x1fec2c083a302fa 0xe04681888d163a 0x1fc400187f703d6 0xa841ca877883d7)))) (q (q (q (w 0xc5c3bb424586be 0x85c1088d1b03e2 0x1c38780e7048a 0x45412c8169037e) (w 0xb64400800b06b6 0x24b4119416989be 0x1fec29684bb022a 0xdfc67486e10b42)) (q (w 0x2c1d2839d02fa 0x157c3f882271002 0x2c0454887c28467 0x91625f8a350316) (w 0x14743e183911299 0x1c1818359146a 0xa7c12287c9055a 0x1b6436b864f0466))) (q (q (w 0x1ff42e4847102d2 0xb643f887eb002a 0x163c24141698ffe 0x5a2119c4790cbe) (w 0xc3fb416983d6 0x4a0b4c16903d7 0x1fe4371865d0c3e 0x4e2c087fb0006)) (q (w 0x1f240df8ae71405 0x2c7414284470422 0x19342f48a67000e 0x1b8c1ad836506be) (w 0x4c661858b0daa 0x1b9412b85f10fd6 0xdf43f58835071e 0x13a2009c38b0fe2))))))) (q (q (q (q (q (q (w 0x152434d873f01a6 0xd941af874114ba 0x1b64330864f0ca2 0x172437286e30daa) (w 0x200400580130ffe 0x4e1c587f106fa 0x15b42b28003090d 0x200400580130ad2)) (q (w 0xa04020401386fa 0x1f0a069c00b0be2 0x250c684892307c2 0x16043f5862b0a42) (w 0x1ff400187f90dca 0x39c4f784e0848b 0x20d4330847f03c2 0xd6c1b2835f06ce))) (q (q (w 0x15a466186d50dc6 0x34c3ff82450ff6 0x20043f580130ffa 0x4e1c587f106fa) (w 0x5a43fc8b450dc9 0x1fc41be86d906ca 0x34e00987f70716 0x16843fc82a50ff5)) (q (w 0x2c1b2835f02d2 0x169c3cd41e18fe2 0x7841cf86d708c2 0x1a9c32f80d30a8a) (w 0x200400586e50dc6 0x1fdc1c587f106fa 0x26ac00340d38026 0x2c7414285e909c2)))) (q (q (q (w 0xd7c1b38a67022a 0x254240828106b6 0x200400586e50dc6 0x1fdc06987ff0fe2) (w 0x4e1c5837d0026 0x249a069c625000d 0x7860c48495092e 0x22aa122c2d710d9)) (q (w 0xa1a132c95d046a 0x2c745844269860a 0x1e0c21f803f062e 0xfe0c2849f03ba) (w 0x1a142cb770851 0x76c00342318462 0xa1e2fb88a683b7 0x1a146c0031179))) (q (q (w 0x14fc488407b80f6 0xa5e5068296851f 0x3402116c22d000d 0xba2152c59f0b3a) (w 0xaae0bd8177014e 0x13da15ac48114cd 0xb642fc831103f2 0xc3ec42c18606)) (q (w 0xbaa16dc7db0fce 0x16a41bd81bf106a 0x484104800705b2 0x1bf403183270726) (w 0x3c3d642e5860a 0xb94628824b0006 0x149429886fd02fa 0x5e411e8305192a))))) (q (q (q (q (w 0xdec41a400f864e 0x752125c2d90ba6 0x56c01c88350aee 0x8f4007824b1132) (w 0xc140a086fd02f2 0xc9c1c981210412 0x15dc2dd80ce801f 0x5f408581370072)) (q (w 0xe4c0908209060a 0x92c11e87c48283 0xc14193813702f2 0xcf2172c1210412) (w 0x5f417242e98d6e 0x3e0a0800f0726 0x8a172c30519a9 0x5e4172824b047a))) (q (q (w 0x3c0c28327026e 0x484104830502fa 0x151a007c1410726 0x2fa453141418582) (w 0x28d427c85770722 0x15e408a86ed0a3a 0x27ea125c6a105b2 0x84204bc0970072)) (q (w 0x16040f686e50732 0x25bc550830f000e 0x13dc0df883502fa 0x1a0c2bb837b0362) (w 0xc3db41b185b2 0x1fe2172c4930583 0x12dc061416982d2 0xb8c0b9801d02a6)))) (q (q (q (w 0x1a741a5830d00ae 0x317a175c0a70d42 0xc3c41a8099097a 0x6c0bf82db05d6) (w 0x44407f82e502d2 0xe4c35e824b0362 0x6c635f800f02fa 0xbfc3d68a890185)) (q (w 0xb640ad80b70132 0xbae41a81d48497 0xbaa125c81d0496 0x30a17fc82102b6) (w 0x181c3db805780ae 0x111441a84f70132 0x208417f81d5062a 0x12f416c824b0006))) (q (q (w 0x6c435f817d05b6 0xe4c007816902fe 0x77c1c881408497 0x15e408a86ed0a3a) (w 0x5060d882d90496 0x20d40ad8385018d 0x166425489c503aa 0x31e16c81b10282)) (q (w 0x5063e481830fb9 0x6160bf81850ff5 0x1f0c0d8c2c51571 0x6c43e2424b85b2) (w 0x56c04c824b0306 0x12a44e281d5106a 0x5040be82d90d7a 0x6c600780c7030a)))))) (q (q (q (q (q (w 0xb64222851d0611 0xa2c4cd424b904a 0x20d427b84d7061e 0x123c0ad85b10e62) (w 0x266a145c2d90222 0xaec1c887c50ba6 0xc44e851d146a 0x22a4125828b05b2)) (q (w 0xe4c0b48183104a 0x3c0c281410362 0x2ab2063c17d018e 0x2643e2832112ca) (w 0xe3c08880ff09ee 0xba418a8445106a 0x209445e86b7043a 0x2be419041b185b2))) (q (q (w 0x14dc04c8077155a 0x20d408885e509ee 0x8741748315088a 0x60c10488050d6e) (w 0x5f41c982d90362 0x3c0c28141018e 0x3c55b880480ef 0x1f9a0d8c077018e)) (q (w 0x31c0d8817f156e 0x262c02b41b180ee 0x1ba40608c07040a 0x111427b83210982) (w 0x10c35b89c5062a 0x6c403b817d05b2 0x33404d80c28497 0x97c41a891f0ba6)))) (q (q (q (w 0x30e2608837014e 0xd2c5dc809b1109 0x56434e86a1040a 0x7542f1830f05c6) (w 0x22620acc0c30982 0x20d427b815b0c0e 0x20dc06181590722 0x31c03b81b10496)) (q (w 0x39c5b1407782fa 0x2e4c3b240c78c9e 0x1b8c37286610cbe 0x133c5c286f882b3) (w 0xe641bf8ce90e82 0x109406381590702 0x41c12c41599672 0x17943e184f700e6))) (q (q (w 0x16640bd805b0526 0x6c616c84e30952 0x11a413c80bd01b9 0x331c0b2810708de) (w 0x2dc04c85e50f86 0x247c02d80ab0296 0x138c254817b02ee 0x83436c40bd85b2)) (q (w 0x83466140dd8abe 0x160406e82b90fee 0x6143fd8141017a 0x8240be80130362) (w 0x1dc114880502d2 0x144205ec393001e 0x14843098cb5090a 0x12a42cc8c890a2a))))) (q (q (q (q (w 0x54206ec17d0d7a 0x5a6155891f016e 0x13dc0a880571131 0x5a4066809b1772) (w 0xb6418c82e3013a 0x2740b040578982 0xb1412f80f702d6 0xe4441a84f70132)) (q (w 0x2ee412a41698982 0x33412f88c10136 0x226415580a700ae 0x15e0b484c102a2) (w 0x2a45cc809b0199 0x5ae26084f702aa 0x57a0d8c2e30139 0x15c106c14701fe))) (q (q (w 0x1f9c0b4816b0362 0xb94053817280af 0x8340a8815f022a 0xb940a989ba82d3) (w 0xb8c00e4153822a 0xc27c87ac82d7 0x5ac3db83c3078e 0x2b9c0a981650136)) (q (w 0x13040b4814b0292 0x5820b4c20d02a2 0x264162816502a6 0x5441068169106a) (w 0x359c5cc41538982 0x2dc27b88350152 0x5ac30d83c482d3 0x5d441a81470292)))) (q (q (q (w 0x16fc05584ab04be 0x1b8c372865d0b02 0x15ec2bc86d9072e 0x5a40a9855f0ae6) (w 0x2f40bf80570982 0x3740be80770452 0x54e2cd808a80af 0xc640ae86a108d9)) (q (w 0x16540b8816d190e 0x15e416c84970116 0xe4427b408b822a 0x321a0b4c15f02e6) (w 0x5f40b4814b0826 0x2f40bf81150af2 0x15c16d81530116 0x5fc03b822902fa))) (q (q (w 0x114a02bc0dd017a 0x4542098a430b2a 0x8a441b8003103a 0x22c2cd88028117) (w 0xc260881d0af2 0x6c41b88210046 0x37402b801f002e 0x5fc03b822902fa)) (q (w 0x324c45b4057817a 0x344326865f097e 0x19741c083970dae 0x1bc421286e10dca) (w 0x3c0bf81410726 0x15c5b788b91106 0x2f40c180770452 0x56415c88a88117)))))))) (q (q (q (q (q (q (q (w 0x11842b7843914ce 0x1e7436c86d70abe 0x1b945b08381072e 0xc0c00384250dc2) (w 0x1dc5b788b91106 0x60c02b808b113a 0x1b6c21d408b817a 0x138c36c86d703da)) (q (w 0x198432f837d072e 0x22a45b786e10dca 0x22dc017889d0006 0xb6404588b50082) (w 0x22e44418303000e 0x1dc1148057117a 0xbe3f280bd0306 0xbe446c84b90949))) (q (q (w 0xe5c32682790dee 0x3dc05b86d90daa 0x22e0be82c50132 0x29c00e84b904bd) (w 0x5440b087c50296 0xb1407b808b0abe 0x12a448f80b70132 0x16041c986f1104a)) (q (w 0x3c0bf8141005e 0x1dc114805702fa 0x1da2045c0bd0306 0x18c12f81750e72) (w 0x340410b84ad0156 0x13840cc81a5037e 0x1d9408a835b0736 0x22a4001858f113a)))) (q (q (q (w 0x5f401785810116 0x5fc0a08303000e 0x22e44128883001e 0x1dc1148057117a) (w 0x1642007c0bd0306 0x7b4271402f985a 0x1de1e28c3280af 0x22e2c9859708a5)) (q (w 0x201c271837d090d 0x6e40dd83b90f4e 0xf0c27e876f0b46 0x2f61e588a50f5a) (w 0xf6429085150c19 0xf0c35e80bd0f56 0x180c4968452817b 0x1b642af818f0a5a))) (q (q (w 0x30444088a690976 0x20da068c3d70786 0x3443d6800303de 0x3761e180bd0f6e) (w 0x171416680bf085d 0xb5c06086930812 0x18d4220846908d6 0x3741f484bb0a72)) (q (w 0xc41b80430dd2 0x2f43db80d10f5a 0x2f61e1824d048e 0xa6205fc9bd009d) (w 0x60c5af804b009a 0x17240dc871d1022 0x13b2026c00704c2 0x18e402680ef0ad2))))) (q (q (q (q (w 0x1c3c5b180bf000e 0x1e9c4ed83390f7a 0xf0c53183cb0772 0x1eb405e87c50f56) (w 0x1f141e58b8c809b 0x13602687ad017a 0x1222060c9db0785 0xabc3a5875715ba)) (q (w 0x60c5df8a69074a 0x6e4531876681a3 0x34206ec3c30c72 0x20440c18b5f007e) (w 0x984003864f01ba 0x172438780bf16c6 0xee43d380c10f7a 0x2f43e283c30796))) (q (q (w 0xf0c19c804d0f56 0x96c4e78450817f 0x177c131864f0d2a 0xce41e140c193a2) (w 0x26f4060883e81a3 0xa4412c40c1838e 0xf2c3d380c1022a 0x1eac1e181bb14c6)) (q (w 0x13405f80bd0f8a 0x47c0ee8ae48183 0x9fc327858902a3 0x2de436b839f04ba) (w 0xee43d3815394d2 0x60c02680bf0f56 0x30440880bd0f8a 0x1a060c0d10786)))) (q (q (q (w 0x54a060c0c101ba 0x1e9c06088110306 0x1343d583c30772 0x2fc05e87c501a2) (w 0x2fe0d68006809b 0x330c276835b0079 0x3bc19c403d8ad2 0x6ec2b4803d09da)) (q (w 0x1f1453183cb0f5a 0xf0c0de83c3017a 0x48419c403d809a 0x2f631c8006809b) (w 0xa92060c1150925 0x6140a040d18b32 0x49e0cb812681bb 0x120a0cbf30471))) (q (q (w 0x6f40514005836e 0x54e31f847e8147 0x1b2a0acc3650d85 0x19044d44169807a) (w 0x5b631f8a1c82d7 0x12ca0b9c3bb1581 0x13042e14175871e 0x6661f68232830b)) (q (w 0x40a0d6c3a90685 0x172402540ed81da 0x40e13784048097 0x1a0d8c33b000d) (w 0xaf400341bb8c6e 0x77615f8006837b 0x1a08bc117000d 0xb1c00342338566)))))) (q (q (q (q (q (w 0x91e31680068473 0x1a125c621000d 0xc8c003424d8656 0x976164800684b7) (w 0x1a137c2b7000d 0x244003408f811e 0x21604280068123 0x1a03fc07f000d)) (q (w 0xca400341d983b2 0x9fe181800684f3 0x1a0fcc1f9000d 0x75c00341fd83fa) (w 0x226044800683af 0x1a10dc21b000d 0x7ec0034225844a 0xa2e19a800683f7))) (q (q (w 0x1a115c22b000d 0x81c1024007845e 0x7a610381e8840b 0x24a0f3c20703cd) (w 0x81c18e4093840e 0xda43c386d6840f 0x19745f38cdc845f 0xf141e486b90c16)) (q (w 0x1572148c62b078e 0x1f0c51e89f705da 0x14a42b48cc30d8a 0x3374289858101a2) (w 0xf141dc87a70d7a 0x1bd214cc443078e 0xa643de42a58a42 0xa4600a87ad0522)))) (q (q (q (w 0x64a14cc1db0bd5 0xd20c9c3c9007a 0x27dc1ad87c3005a 0x8e40df81d70db2) (w 0x15a46b187b10446 0xd61e4803d0532 0xb3c35e825b0625 0x157c27c80e305e6)) (q (w 0x9c41e383870326 0xf414c85eb037e 0xf2401a87ad01be 0x64e315844f0892) (w 0x19340c98bd10f61 0x113c01a87ad01be 0xf431582990892 0x34466e40358792))) (q (q (w 0xf1c1e28291006a 0x9c40f340358886 0x1a068c5e70bd6 0x7f430740df8472) (w 0x14a4048842c8327 0x1eb45938a4683af 0x145a111c03d1622 0x160435e83c5078e)) (q (w 0x109c28d87ad171e 0xa9468085af0936 0x2f42218449089e 0x2dfa138c03d078a) (w 0x88a148c0bd011e 0x10b421380630936 0x9c42b487ad0a36 0x1f0c14880230302))))) (q (q (q (q (w 0x2f41528d0103ae 0x113c22183c5007a 0xf460441d78892 0x9c633086728447) (w 0xa4604880bd0859 0x68a14cc2470bd5 0x68e44c81bb0436 0x6d210dc03d1645)) (q (w 0x1dd41be83af053e 0x9c4479874515a2 0x172406381c7137a 0x6d636287a70772) (w 0x67c0da80150f55 0xd941b087b1064a 0x157c36c8cd306b6 0xa420dac4df0436))) (q (q (w 0xf402683c50a6a 0x1edc28f82968437 0xd420287aa8523 0xa443d8820906ca) (w 0x86c09087b70a3e 0x88c0da87c48523 0x1c0422941b58436 0x3414232421b8372)) (q (w 0x157c2ba861f0436 0xf429a8b23131a 0x1f140da87bd0212 0x1c220dac2910446) (w 0x2cb40da82d9060a 0x8241e387190abe 0xf40da81210636 0x1edc294875e836b)))) (q (q (q (w 0xc6c09081b51882 0x1edc02680768413 0xa5a026c1b51882 0x1f146b187b10a52) (w 0x1eb462087b7009a 0x64a026c209036a 0x14fc44c40778d76 0xcb444c4193809a)) (q (w 0x279c3d841b5809a 0x1eb42b483070413 0xce401e83c7188e 0x1b3437487c50242) (w 0x13444c8193036a 0x64c0268899014a 0x13602688990c6a 0x1f0c0e3803b16b1))) (q (q (w 0x30c43d840a5809a 0x6d631480d08327 0x64c1c98207130d 0x2943d58035036a) (w 0x29602683c9007a 0x3bc0e3803b1029 0x6d602687c30327 0x6d43d589db0069)) (q (w 0x29627e80a50f7a 0x2fb43d886ef1885 0x15a43e2808b0abe 0x1f0c077864d0daa) (w 0x6dc2f78655009a 0x294123803d006a 0x176402e83a08117 0x1b5a02ec0ef0076))))))) (q (q (q (q (q (q (w 0x17742ed86d505ce 0x1343e1814f00ba 0x82202ec08b0f56 0x1442af89d30dd6) (w 0x18d402e87ad007a 0x1bc3c984a28117 0x282c1e98bef0ee2 0x160458d87bd137a)) (q (w 0x71c32786d30b56 0x146c3d584050206 0x1743d68a29002a 0x8aa052c04d0f86) (w 0x2f40db81b904b6 0x296052823903ae 0x53e0fe825b061d 0xbd434b86d30bb9))) (q (q (w 0x30c401a41b585e6 0x1c2c13e41b98f56 0x812104c2170426 0x208c25f8c290e72) (w 0x4a40b381b5059e 0x71c154820900c6 0x5f402e87ad0f4e 0x1f0c05281810046)) (q (w 0x4a63d881b9009a 0xc3c1d781f906dd 0x59e12d838b130e 0x60401182cb0252) (w 0x1f0c3d880a502fa 0x1e9c1dc81c1009a 0x1f12052c04d0f86 0x1743d680a5114a)))) (q (q (q (w 0x50c5c1863080bb 0x89c4e78ce902a6 0x984230869905a2 0x279c5e882f105ea) (w 0xd942bc84fb01c6 0x1e9c1dc8c110f62 0x1edc02687c3007a 0x96c1da40a580ba)) (q (w 0x19f42f641298472 0x8e416180d103ce 0xecc29e868e836b 0x5fc55889a48373) (w 0x29629680a48413 0xbbc54786990be9 0x46c4728060842f 0xe0c3b08c5b0e7a))) (q (q (w 0x1862c486e51a06 0x18410dc6630d0d 0x16243728d030552 0x1743db80a50f8a) (w 0xee43d3804d0f86 0x21a408d88e480c3 0x108c118422385e2 0x38c27d80bd0d1a)) (q (w 0x1b5c2af864d0446 0x96c1d7835b0db2 0xa643d581cb039a 0x340c1e4803d0472) (w 0x1b941be8a5f0cba 0x1743db8589031a 0x2943e283b90f4e 0x88e0df804d0f86))))) (q (q (q (q (w 0x6d433d86790371 0x71c3d580d10bda 0x63403081bf0446 0x297c372865d06fa) (w 0x1f141e4803d0b12 0x1ec402e87b7014a 0x346299840480c3 0x1e9c1dc81c100c1)) (q (w 0x1343e180a50f8a 0x2961268ab680c3 0xb5c3d88d630f8a 0xb020dac0610f5a) (w 0x6e603087ad00ba 0x109c0c2cbdf0309 0x12ec29c843118ba 0x1ee43e280230dd2))) (q (q (w 0xb5c31a87b11ac6 0x6e444c8043036a 0x17403087ad01de 0x8e02687c3007a) (w 0x317421381850125 0x12ec29c828b0862 0x13401e8635156e 0x13f437480430046)) (q (w 0xb5c0b787b080bb 0x1343e1805d0f8a 0xc8410281a280bb 0x1b441a78311049e) (w 0xf1c22786b117a6 0xb6435b82290dda 0x10c1e4805d0f5a 0x306202ec0231132)))) (q (q (q (w 0x1ad401181bb0516 0x18644c805d0f6e 0xd431481b70bd5 0x1edc44c83c9007a) (w 0x2f343e2409380ba 0x1edc0308093009e 0x1343e1889900ba 0x166460a405d8046)) (q (w 0x31d428a83c50282 0x14844bb86bd0a42 0xf40608abc80c3 0x24e01187ad09a2) (w 0xd20a0c98703ad 0x13f40a0804f1052 0x1843e2802302d2 0x2fd20a0c04d0f86))) (q (q (w 0xd40db85ed0c9a 0xf40a0827f009e 0x1f1427e80230792 0x24c02687c300c2) (w 0x1edc001805c806b 0x1bb41e24061806a 0x8c1e4827f00ee 0x1de12580610f5a)) (q (w 0x1ec2049c1730d09 0x4c40a0c31b001e 0x1f0c0118d5d0052 0x5045f74029809a) (w 0x4014870f0df6 0x1d54396876d0126 0x8c3d383b90f06 0x31c2e4847100c2)))))) (q (q (q (q (q (w 0x1edc03b87bd0332 0x602687c3006a 0x19843728b851681 0x132c529858d0d36) (w 0x8c3d384710002 0x1f0c03b87bd0b92 0x601a87b7009a 0x33a42658b850e85)) (q (w 0x17240cc80c70f06 0x4c2014c2430e8a 0xf140318c1714ee 0xf42968751197e) (w 0x1843d6804d0f86 0x47c332403d8c3e 0x1d4c01e87c50b12 0x1f0401487bd0d76))) (q (q (w 0x2b1c06a84250e8e 0xee418d87b1001e 0x1f0c01183c90f4e 0x401a87b7009a) (w 0x543d640018f56 0xd2000c00100c2 0xa601c82251a3a 0x159a01ac25b01bd)) (q (w 0x11741ea40398d32 0x244003403d89d6 0x30f41d586fe809b 0x1de0fd880a80c3) (w 0x14a409e8cf307fa 0x11da049c2790122 0x166444d40df8a46 0x5a605382048283)))) (q (q (q (w 0x1b9a07ec0fd1a91 0x3e4000417383fa 0x35244cc836d030b 0x6120d1c325033e) (w 0x61609f813b1876 0x318c62241b59332 0x6e64a08c0c836f 0x32ca0dfc58703cd)) (q (w 0x9ca0ebc3d90c56 0x192085c10b03b2 0x5c412f406587ca 0x1ec0864171906a) (w 0x1a0ecc13b027e 0x88e18783150d9e 0x172112c1f904a9 0x5ec0a38149015a))) (q (q (w 0xcb414740ad82ee 0x22d43c880ae8463 0xc44e89090476 0x762057c231117a) (w 0x9e444e89090312 0x76611888bd0006 0x3f400040af815e 0xa8c0cf802518f2)) (q (w 0x71c238850b0552 0x8ec45a85c91672 0x227409088b91212 0x8c445e81d90006) (w 0x2bc43783250636 0x3f60ed85a8815f 0x90e140838b10dd 0xc3c18a837d05b2))))) (q (q (q (q (w 0x93e45b86bb1106 0x2094001871b1139 0x22f405788b70d76 0x18c49742618462) (w 0x7b41018213021a 0x71c05788b7049e 0x764001889d04c2 0x13e213ec231117a)) (q (w 0x4341f385ed03fe 0x1f140f18003113a 0x22d42e686af05c2 0x93c101870704fa) (w 0x2bc45b8231117a 0xc4c1be824283c7 0x22dc35d888303c6 0x1b020f1c261015e))) (q (q (w 0x2f44326830907ce 0x9840f1832510de 0x2bc45b8231117a 0x80e118828c83ff) (w 0x43426a855b01c1 0x7fc0008203113a 0xdf41e786bb0b9a 0x78c192886f0502)) (q (w 0x2bc45b888304c2 0x71c001821681c3 0xd9436c8bd108c2 0xc28580f4821b) (w 0x1d1c0e28715035e 0x20c465182f116c2 0x43445a80e1059e 0xd94140837f044e)))) (q (q (q (w 0x9840f1832510de 0x48445c888303b2 0x2be0578231117a 0x1412070c3611459) (w 0x54a07ac50708fa 0x45c17541af88c2 0x88c11641d9904a 0x7fe0fd807f03c7)) (q (w 0x29c05581b700b9 0x1b8445d8818814f 0x172452e86e311ea 0x19440e585dc8407) (w 0x88e2c48b828397 0xd2033c067165d 0x8c603f80bd03f6 0x2121c1a71915))) (q (q (w 0x66010801d0032 0x8a00ec0a902d1 0xb84010c07b010a 0x9fc0fd872a8047) (w 0x21605788a880f7 0x2f42054c0ab0031 0x4fa0b4c0e102a6 0x14ec0d0809104f2)) (q (w 0x98604287fa849f 0x62c04c81dd0195 0x9f61b08cc283bb 0xa2e0888aa304b1) (w 0x2fd20c3c0b7030d 0x54a146c569080e 0xa3e36c86d70ada 0x98e36c82630da9))))))))) (q (q (q (q (q (q (q (q (w 0xbd2148c3610db1 0x71c36c883f09ca 0x71c10b429786ca 0x27e04f81e6842f) (w 0x7c00b801b0001 0x8dc0b689f0802f 0x329c05480c88037 0x2a612e801f8316)) (q (w 0x329c00f84ad0031 0x5240f0401f84ba 0x67c01683ae8193 0x97c2cf876a83cf) (w 0x5c0c584ad0156 0x20c44cb8152846f 0xb3c0f68c288533 0x892152c8310c4e))) (q (q (w 0xc4c187825705be 0x6ec1268c18844b 0x62c00f42ab8d7a 0x215405487e6803f) (w 0x28d402e40a99686 0x157c28d8c45159a 0x1762b488a709a2 0x5c1be822516c1)) (q (w 0x95416f8312844b 0x172157c017106a 0x28d40dc405d8556 0x229c28d8c450d7a) (w 0x167400c41b9802e 0x319c02883d71742 0xace29386b509a2 0x27a15bc4250ec5)))) (q (q (q (w 0xa7432a809f8cb2 0x12c415b889f07b2 0x21ec2c0859f0032 0x1f6415689d6856f) (w 0x143c000833f173a 0x18d415b89230c2e 0x149c159874d196a 0x158c0dc86b50306)) (q (w 0x157c02e85690ad6 0x4243ff42b3802e 0xae608487fc856f 0xae415dc59f18f9) (w 0x2e2c1e582b7137a 0xa1c0218c6700a2 0x157c2b481b90566 0x27c14e405d80ba))) (q (q (w 0x3154000409f87b2 0x94400041b98f12 0xa1e0c4878918aa 0x624295832d0369) (w 0xace15d88b4836b 0x13f41598bcb0c09 0x26f45e688b68567 0x319c02883cb0566)) (q (w 0x1ba435440518086 0xacc25780188567 0x37e29180df0dd2 0x14602882b3913a) (w 0xacc0dd824d1495 0x14602e855f00a2 0x3424170817109c5 0x7d45dc82050002))))) (q (q (q (q (w 0x62c00c809b173a 0x32d400b84bf046e 0x1f7431a86b50086 0x149c3fd85d70f72) (w 0x6d402e80510556 0x1442af80de80a3 0x22f42cc812480a3 0x1484028855f00ba)) (q (w 0x146028805d117a 0x22a02ec4bb0841 0x134461b8bc70cb6 0xb5c435408b8abe) (w 0x21ba045c0510116 0x22c16b809b8ad2 0x21aa045c52700a2 0x6340b341258136))) (q (q (w 0x5c65628cdc82cf 0x5c211bc51b1889 0x134411b80010716 0x21e42b488a7031a) (w 0x246a0b8c55f00a2 0x13440b88afd0a36 0x157c45e8569114e 0x15a44538a350116)) (q (w 0xcfa045c08b117a 0x96c018414d829a 0x12ec6014171802e 0x21e4377855f0a42) (w 0x22c06f808b00a2 0x8cc15740518abe 0x96c35e8167037a 0x37e0fd83148117)))) (q (q (q (w 0x59e1b083690e81 0xf7c22583f50509 0x53211bc1b70112 0x428981010cda) (w 0x146c11b86bd159a 0x229a0a6c01709a2 0x22f443c814d1ac6 0x6dc00042378116)) (q (w 0x1af451a8acd1742 0x620dbc51b09a2 0x1d641df4285996a 0x13a427686d50d32) (w 0x201402882b381de 0x14466183691a6e 0x229c07788bd046e 0x6211bc805036e))) (q (q (w 0xade290851518ea 0xe1a12ac01704a9 0x5c39142bb802e 0xafe00b84f6857b) (w 0x1472160c01706dd 0x5c4dc42c3802e 0xb2600b833e858f 0xc2166c0171069)) (q (w 0x5c0674031802e 0x1ce00b8072819f 0x247a167c0170c8d 0x5c4a142df802e) (w 0xb9600b888e85c7 0x99a173c01717e1 0x5c6624267802e 0x6b600b81ac85d3)))))) (q (q (q (q (q (w 0x2502175c0170f15 0x5c05642ef802e 0x5e00b8242815b 0x21e437781a705f5) (w 0x1444f341a7846e 0x21c0df41a7834e 0x21e31581d7053a 0x245c5a182e71661)) (q (w 0x172c35c8529196a 0x75e15d83b0837f 0x4fc09d80f90041 0x24e04981a6827f) (w 0x1f409982511131 0xbbc62984288267 0x4cc462813901f2 0x2d0c4428185010e))) (q (q (w 0x6243828cb518aa 0x24c35e81a70a52 0x24e0d381bf1196 0xaf40c681bd03ad) (w 0x7c458e82148267 0x69e22f88f2830b 0xb220dec2ab0125 0xb7a0dfc2e10aa2)) (q (w 0x282c37f41d7858a 0x90e6b188a0846f 0x295c5e3896b037d 0x173c56682b10002) (w 0x1ad4021801509a2 0x174415941bf8a4e 0x21c2128ccc306d2 0x21ac07782511a6e)))) (q (q (q (w 0xb5c02881bd037e 0x2f3443741bd8126 0x279c04982d7037a 0x279c3f841bd80a2) (w 0x24c02881bd05ae 0x5ea028c093036a 0x33405c401d803a 0x2234343409383ea)) (q (w 0x6d62c680b98dca 0x6f60c682c1075d 0xb1c0a4849502e9 0x6fe0c6838b0596) (w 0xd20fac4bf0f2d 0x6f400081f90112 0x8e405e838b146a 0x8c643c823104b6))) (q (q (w 0x8c4128ca09114d 0x8c640280511166 0x297c4a2865f087d 0x1bc46f8489025e) (w 0x1f9a155c5890302 0x3ac15541f583ea 0xb2c3cb42ab81b6 0x28d415587e7097e)) (q (w 0x21e440288cd112e 0x8c402888b31196 0x144459880504a2 0x53e1c5814e8463) (w 0xba40d681bf0765 0x63435d861f0716 0x1cec12a41ad802a 0x9dc34686670cd2))))) (q (q (q (q (w 0x57c0b28b430292 0x59600a861f034a 0x19a410088e10711 0x5920d2c3a90582) (w 0x60406d80e3142e 0x6b40d2814f031a 0x187c02888b3100a 0x28d40fa88790462)) (q (w 0x21e411886bb037e 0x201402888b304a2 0x14b45ee8892829f 0x22120b2c6ef03ee) (w 0x231431589a711e2 0xecc00b835b12ba 0x23040df40178dde 0x24a400b82c7074e))) (q (q (w 0x1bbc09484bb0062 0x59445380ef0716 0x53c45e8903100a 0xe44058401790f2) (w 0x1b6460e86d68163 0x53e2ca82de8253 0x4ac4a2802b09d5 0x10fc26280ef0aaa)) (q (w 0x2312015c9e70ada 0x9d413683d1151a 0x19640b084eb1302 0x3dc3cb841f028e) (w 0xb7c04c82c5172a 0x10fc26280ef128a 0x279c2af85bd0ada 0x229c015817f0fce)))) (q (q (q (w 0x12ec2c0818f1486 0x16342c78589117a 0x225c46680511166 0x5da0b0c017100a) (w 0x2a40ee814b059a 0x1634015817f0fce 0x163c0b0812d00c6 0x63c52188a701de)) (q (w 0x162445e84bb0b02 0x201400b80511166 0x1be20b2c897119a 0x594034806d0faa) (w 0x279c2268161025a 0x63c52188a701de 0x16242c788bd0976 0x201445988cd112e))) (q (q (w 0x5c02883650b02 0x12fc12e8796825b 0x225c4b8843482c3 0x60c095811b119a) (w 0x231402888b306ca 0x5c6b188a7002a 0x1bfc1044165900a 0x1ae1b2806b034b)) (q (w 0x12ec05481dd029d 0x95c38340a98fce 0x30c37c82050e82 0x2a4103806d061e) (w 0x18c03587e70e72 0x4ac4b1811b0262 0x12ec1c988cd112e 0x22f40c780511166))))))) (q (q (q (q (q (q (w 0xdfc1c0837d02ca 0x5c1b28805073e 0x2a642a80a880d7 0x30e09a8a350001) (w 0x107c32c87a51301 0xb145ca879701ee 0x12ec16f85bd0132 0x81c0c789e70abe)) (q (w 0x5fc3f383930152 0x59445e812d00d6 0x11ca07bc017100a 0x257446241358caa) (w 0x3dc0668135029f 0x12ec1b289e70abe 0x1ac0bf80a90fce 0x5c0b288bd100a))) (q (q (w 0x2a60fe8a1280d7 0xef428440f79196 0x3ac46680f7026b 0x22cc46f848901ca) (w 0x4b400b818300a2 0x3de05e880500d6 0x1f9c07b811b0349 0x3ac466889702c2)) (q (w 0x5c1b28a3501ca 0x3bc45380511166 0x1bfa07bc80500d6 0x3dc2128b61105e) (w 0x233444b8183086a 0x231407280eb002e 0x1ac07788a7002a 0x5e02888b3100a)))) (q (q (q (w 0x104c0c780cd1485 0x38c00b88bd0976 0x201403580ef114e 0x4cc11982c0802f) (w 0x23f405d406b857a 0x2ee00b8cc3114e 0x21e405d8325002d 0x8601081368177)) (q (w 0xebc16580c9058d 0x3260cf838b061e 0x21e405d835b064a 0x9e40b940bb802e) (w 0xc5401181e281ef 0x9e435d824b03fa 0x62451a80208047 0x2c92010c10904f2))) (q (q (w 0x1c5c09c412d8722 0x229c47e8a350212 0x2ec00b8d630312 0x4ce0fd830e8177) (w 0x2ec45e824f002d 0x2a14124887882c3 0x2ec45e84bb0662 0x21c0a74165802e)) (q (w 0x5840718cf30ee6 0x34ac377887906ca 0x12ec29d8165019a 0x21e00b80bb117a) (w 0x1a840508175063d 0x51c11e815d02be 0x1bbc04381390e2e 0x3342cd857b1a56))))) (q (q (q (q (w 0x68425d853b02ca 0x21e00b80bb117a 0x4e404e809319e5 0x23425e853b05ca) (w 0x2ec45e80870352 0x87c3fc4017802e 0x23605f8016810f 0x2049c5630521)) (q (w 0x62044c08900fe 0x17cc45440a18c06 0x53e12188b68177 0x5760c481b1027d) (w 0x57e00b80510489 0x586028808d1135 0x226c0b2c0151155 0x58444d80d100a2))) (q (q (w 0x57c028801706ca 0x57c05280ba82c3 0x58426f8051002e 0x1ba435b8264814b) (w 0x2940af83650176 0x1440b084df01de 0x2fc43540a5802e 0x5a05dc01705ae)) (q (w 0x16e4437415f85ae 0x58605d815f014a 0x12ec5ee85830b89 0x57c00b818f0a72) (w 0x26c274415f82c2 0x3bc0af86e90dd6 0x29400b80bb098a 0x3ac07281348137)))) (q (q (q (w 0x1adc12686c68177 0x53a09ac0170376 0x18f20afc043017e 0x28542b584890176) (w 0x9400040bb8b12 0x89418986ff05c2 0x2ec08c811b03fe 0xdf404688a310f6)) (q (w 0x1adc0dd8d63086a 0x1ba40af80a5049a 0x9600b809b026a 0x279c2b281990055) (w 0x220c45c80bf113a 0x1ba404d815f004a 0x960528017026a 0x23c0ee8739055d))) (q (q (w 0x940be80dd097e 0x4d4374809b0242 0x9600b824d0d6e 0x311437f80470001) (w 0x109451a855f16c2 0x1d6c51485ab073e 0xd9445b81830b12 0x286c45f86e9038e)) (q (w 0xb5c4398533002a 0x94021888b118e 0xae05280170d6e 0x2fba04dc22710f9) (w 0xb54031812f0236 0x237c2ef83cb00ca 0x137c47d804300a2 0x172401281c70c6a)))))) (q (q (q (q (q (w 0x1624015801510e2 0x1adc50d86e910de 0x196052801705ae 0x12fc49b8ba70001) (w 0x29c12f82cd133a 0x6043e98a35097e 0x1ba4437806502fa 0x14447d86351436)) (q (w 0x5c16b84df0d6e 0x46408d80b480cb 0x940c180bb1452 0x2db403280a50056) (w 0xae0528589189a 0x5445a86e91435 0x1941b280d0814f 0xac35b80a7004a))) (q (q (w 0x106c435402b802e 0x5c16b802b00a2 0x21ec451814480cb 0xac5c7882f16ea) (w 0x942c480650306 0x34ac3084065814a 0x1ba429c8235014f 0x21bc31a80b58976)) (q (w 0x5c35b804305ae 0x227205dc02b00ca 0x1adc0218635016a 0x2d6032802b002e) (w 0x2fe29c818f1625 0x5c021814f0fc2 0x1b642af87b90056 0x2d407780bb06ca)))) (q (q (q (w 0x71417a402b804a 0x235427540d186ca 0x1b642b2856d098a 0x257406880ef06ca) (w 0x3bc1b284c50482 0x2d405d802b004a 0x2fc3f1402b814a 0x1b642af802b1172)) (q (w 0x19401280170f72 0x2ec05a836501de 0xae00a87fc804b 0x5c046815d0fed) (w 0x27aa032c02511fe 0xb5c3f8808d8c6a 0xd94202802a814b 0x23400b8025014a))) (q (q (w 0x19401288ff002e 0x5c01285f680cb 0x1fc46b1806580ca 0x236012801705ae) (w 0x982052c1ef002d 0x943fe80a5011a 0x12ec05340a580a2 0x23413089010dd2)) (q (w 0x10c31a80a50ba2 0x144012806509be 0xd341e6408d802e 0x19408e817d0a7e) (w 0x14404380af05ae 0x358c00b8025011a 0x21c032808d015e 0x2343648051004a))))) (q (q (q (q (w 0x1642044017802e 0x6cc43d4025884e 0x236c0e882f480a3 0x17ec02a85fc80b3) (w 0x1b9415a86e280ab 0x25cc3d940658d0e 0x2364f882dd08c2 0xa414a86ad1515)) (q (w 0x8e412d80350456 0x122a014c1fd0496 0x175201ac63f0c86 0xda420b40a58f0a) (w 0x1eec5c38664814f 0x22b40458872815f 0x198c0708064816b 0x96c13d81bc8177))) (q (q (w 0x297c45c40bf8716 0x95c16740d18c82 0x3765b0824b03fa 0xa040e08973116e) (w 0x1b6423083930c92 0x220a09acbd106ca 0x29400d4145989a 0xaa44f882910ac6)) (q (w 0x197c017401b85a2 0x1d1437186e50f46 0x169c06a402f8d0e 0x1b142b18ae511e6) (w 0x53e2e481ca814b 0x57658e820b1365 0x2220afc37f035d 0x1664286842f09b2)))) (q (q (q (w 0x92c35c85210976 0x23c00f416187f6 0x21cc30a88b6803f 0x584014886e811f) (w 0x6cc582887a8053 0x2aaa0b0c88b10fe 0x14b451a80c30112 0x5d616684e282e7)) (q (w 0x3bc01c80091401 0x18406c803c8013 0x1c9c39686f30eea 0xfc2004c0ef0012) (w 0x1dfc02a8c9b0cbe 0xe639e87330e8a 0x4c407680490011 0x1a004c0ef0256))) (q (q (w 0x28d40de808903f2 0x2024c25b0716 0x198437040559602 0x166464f82b681b3) (w 0xb2c093805481db 0x96c0354055832e 0x122035cb0510da 0x4c643681278472)) (q (w 0x5fe05a824b160a 0x65e435808b1135 0x13b41468033077d 0x65c2b48bf50076) (w 0x1bc2019c66302fe 0x5c35f806b024e 0x3bc05a81970496 0x86a019c5a30066)))))))) (q (q (q (q (q (q (w 0x1f2c08f406b81c2 0x44a05ac5890a82 0x1ac05a816b0126 0x340c52f86e500ea) (w 0xcc62680d10b12 0x31340b040338b46 0xcc1c986490382 0x15625f80548067)) (q (w 0x24e05e81b70261 0x6e148856b0035 0x5b2089c0ef032d 0xa3427684c701ce) (w 0x27942b48bf50076 0x1b140898663032e 0xee019809300a2 0x70402881b710fd))) (q (q (w 0xec049c3930c92 0x59c2b186d88077 0x3ac59d86f9087e 0x2e14372807500d6) (w 0x34468185890382 0x168c1118c4d0d8a 0x44e2b58bba81cf 0xce01980e70075)) (q (w 0x21b201dc08f1159 0xa4040c8a90102 0x5c01986bf0076 0xee30a886a8053) (w 0x23a4129834b0031 0x14b4209808f925a 0x142098c18f0af2 0xea0b0c883114a)))) (q (q (q (w 0x22c437403b914a 0x160a01dc03b02cf 0x30ac2de86ef05c6 0x59c05e84bb0a42) (w 0x160452c800902fa 0x198437186e10506 0x3840b0803b005e 0x5c35f80810cc6)) (q (w 0x3bc01d80808013 0x5c35f80290012 0x8e405f40098066 0x15c464e402990de) (w 0x28dc58b87010a5a 0xa425d802710e6 0x1afc05d888d0b02 0x49a014c01709fa))) (q (q (w 0x22dc437889d0496 0x4c40b8886a805f 0x38c077802f0077 0xa600480330052) (w 0x8e405e80491139 0x5c4378003005f 0x219c10188708093 0x21aa040c015004e)) (q (w 0x31c43840bf804e 0x2fc00a80270102 0x3840da80490006 0x21ba024c0170cc6) (w 0x38c077803b005e 0xcc00480290092 0x21d430a88ae8013 0x228c37789ca8053))))) (q (q (q (q (w 0x22e40cd80290006 0xcc00b800910ea 0x140c08d83f28013 0x10e42c684cb14c2) (w 0xbe07181308053 0x2284140897301b9 0xe4c324802f00a2 0xd9436c86d708c2)) (q (w 0x15ba01dc0170006 0x1d1c3c0879f0052 0xc01d80c50cc6 0x118411383930c92) (w 0x5c1b286d90dae 0x1a644e786308077 0x4d433182f119d2 0x1924441828106fe))) (q (q (w 0x1b5c23082270726 0x2401d83650db2 0x7c3ec403b8066 0x4a44b985430412) (w 0xe4c324802f00a2 0x1b6436b84610332 0x12600b800306ca 0x10f42c68b8310d1)) (q (w 0xef40068c9a8103 0x734399808111e6 0x1cf40a9869705a6 0x31433182f105ea) (w 0x6645a883930c92 0xd9436c86d708c2 0x82400f87dc801b 0x220c09489730a86)))) (q (q (q (w 0x118400680ef0092 0xd9436c86d70332 0xcc01d83930c92 0x184c15b400d8012) (w 0x50429086bd031e 0x3bc017801f9136 0x6dc44e403b801a 0x3bc01d80499152)) (q (w 0x28201dc00d0066 0x22405e84bb12b2 0x4c40c78101125a 0x162040c52d0af2) (w 0x25ec17a85d9044e 0xccc331807117a2 0x20400f405986ca 0x2401d800d00b2))) (q (q (w 0x2401980590092 0x592004c03b001a 0x3629688a50f22 0x240068c1110d9) (w 0x71c0b4400d914a 0x15b433182f5044e 0xce1b280ef13ce 0x9c436403b803e)) (q (w 0x148435e80ec80b3 0xec02c80818976 0x3600b8009001a 0xee04981b71151) (w 0x36c51a80550fb5 0xec0db88a910da 0x1d1411b806480b3 0x71c0ae80a70552)))))) (q (q (w 0x6dc038887f1156 0x394075803b002a 0xf6432c403b80b2 0x11d40a580190962) (w 0x16041ab8a2300e6 0x1a1c13d82890dc2 0x157c2b2856d090e 0x198c01980710566)) (q (w 0x64c0c680ef01c2 0xcc4378193116a 0xce01d8051113a 0x26f45ac8ad1034d) (w 0xaa403286870d8a 0x1660e3815d014e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9798992004),(1,8120885333),(2,66498890031601887407554612),(3,8560118009300832550952),(4,3557097497),(5,548888),(6,123700829921305),(7,4362502177),(8,15369674805),(9,105013561991192),(10,1876181),(11,983093),(12,14631420108),(13,2150175604349702954747708305743890),(14,69521425837985653746442281),(15,123709285908564),(16,117108256448552),(17,127003861098536),(18,70126184012817579743232196),(19,15101075577),(20,1468229559723417625),(21,117108189724696),(22,106115288473640),(23,15101239317),(24,15101075640),(25,8264573737868663791641),(26,125351506649129),(27,184665178586120197),(28,2150190463257025535048200787132422),(29,8265100659025066139673),(30,97926681156481205154250756),(31,3911146635675663081489),(32,15504023604),(33,2040039),(34,135250199085108),(36,123151745466452),(37,463926289104052231),(38,8560118009300832690216),(39,8412152194057900466201),(40,14227628085),(42,12953206929),(43,118210252128295),(44,32040260898976014493196329),(46,123709823836320),(47,74357498132406382861107335),(48,122407133819733020384477188),(50,3911169145976681513004),(51,2150093891843337966134717159907335),(53,3910998008640750075924),(56,876630),(58,6510329933),(59,7969961822626411241512),(61,118206560108584),(63,9195020328),(64,1843415),(66,123159664861280),(67,117655797940248),(68,9799016488),(69,14429986856),(70,1947341605094439254007499395899413),(71,68010194893609954471837844),(72,10268778536),(74,3911169147076663033916),(75,7674633755318411206789),(77,2150098845719521151876236813959174),(78,1117016417478754424),(79,71335072956955161270853673),(81,8449622217735689380000),(82,2150190462955052415637365245460524),(83,6778429485),(84,1044962113653235752),(86,8191210147224979800184),(87,119687567311012408261705794),(88,123708951093408),(89,391835709247488007),(90,436896997912551445),(91,12684992564),(92,477433241843220524),(93,3911169145976345968660),(94,1908776),(95,1013426472511766592),(96,81922609545268),(97,15101239430),(99,6913040461),(100,106115490054297),(102,1117016417612955768),(103,828757999954894900),(104,15033262167),(105,125906698272808),(106,4362559520),(108,6912983087),(109,436871705521192977),(111,1107986675349381160),(112,3959857172),(115,463924093772013593),(116,50583239565331),(121,207993875794613579707081441286),(122,47834259382294),(123,127003861434408),(125,84122639949876),(126,1031425479670136872),(127,10000425012),(129,7969952765943562543145),(131,95118829854772),(133,6936804518167793008680),(134,4464566977233194229801),(135,117108257234996),(136,10000310324),(137,15053020599040051101762),(138,14295408692),(139,95118829191208),(142,53332153114656),(143,6510207008),(146,1008922877649199168),(147,127557644591144),(148,32040076400019976550367292),(150,8265105211560142446728),(152,15101239444),(153,104465953775656),(159,7969822190145160781864),(161,2150185501824687082370019671310342),(162,15033098307),(166,14430150696),(167,56631627259949),(168,2150175606767259392028041145581600),(170,8191291221915823628433),(171,828760198978109492),(172,6789203543977064144957),(173,101166680678452),(174,55528894357545),(175,32946918352183890622660652),(177,1004423675800354956),(180,30225949688228049144086548),(181,33551455035463848864268334),(182,32946918338680239438708780),(183,436896998315532313),(185,127008694247464),(186,118209446772902),(188,116008745599028),(194,56628003282952),(195,1031422182813761588),(204,6912925775),(209,118761685786777),(213,963876433397809238),(215,4021840619162602684460),(218,3911119619025566908460),(219,1761493),(220,7969961801733610045586),(221,16712015912),(224,3911146629078526107673),(231,74961665497931820455960601),(233,10773348927599370608644),(234,135252682407988),(235,14899617937),(236,74357202876397763711893544),(237,125905154768936),(239,846777896961998900),(240,855775748757332112),(242,125905155432500),(243,7121298999746992742440),(244,1026915284114505769),(245,954846692007141400),(249,53881572859923),(252,11745419304),(253,11208286248),(254,15503515688),(257,262474421895003363621527306284),(262,990895282853142580),(263,117108995465268),(267,30528587057082366291255337),(268,454917442997755909),(270,16711663668),(271,117658012811350),(272,16712007833),(275,4362567727),(276,16711622708),(277,8560118009300832780328),(278,8560118003803140194344),(279,29140078370824),(284,12953460776),(285,15369674905),(286,14094074003),(287,53332622876737),(291,15638241320),(294,16711622696),(295,15100747816),(298,12483674284),(300,846774597487591476),(303,936843840987472014),(304,123159664394264),(305,753709),(307,12819341489),(308,1031441972680376372),(309,9445804950009255952588),(311,11879702568),(312,6913015855),(313,846777896022474804),(315,15906668685),(316,12416393256),(318,53332018683957),(319,12415565864),(322,1108004270019035340),(323,118761685459092),(325,8117414167029421744180),(327,3689731653699478339628),(331,454910295971110953),(332,269893900368656104646276137001),(333,131401304367238),(334,15369609380),(337,17614360175953655691944139750933315588),(338,968380026313875497),(340,3959857188),(343,135252279673004),(345,30226540074110400262905881),(346,4095636603756207259692),(348,1026937823028871192),(351,12685000756),(352,12953559214),(353,959367887646474292),(356,119861197504711),(358,1564844),(363,2040001),(364,1466420),(365,1117010369560313872),(367,14899576977),(373,112710210723974),(375,118210855846020),(379,103916265316404),(382,1112492474402897972),(386,12416393268),(388,1008922872884494423),(391,12752191654),(395,1842030526073380910),(397,1581108),(400,136901815468084),(403,10268876852),(414,135252279459892),(416,864795043981426740),(420,101553347939368098071150657),(421,137454054760658),(433,382845004546236437),(440,136900204724276),(442,9999654957),(445,828760199582089268),(454,118760209064072),(480,3800470684180291043351),(487,127006345150599),(505,1468229558850871302),(512,135252682154036),(526,15369781453),(530,6778527789),(543,15053020595190753755202),(546,135252279681076),(547,436884902143926289),(556,55531042119757),(563,9445804950009255690412),(568,6778798125),(579,32040076400021075927777342),(588,14429986868),(596,14429610036),(615,454889953395154949),(622,12953526324),(625,118210252128422),(647,122060287959238),(652,130857387729111),(667,125906430828596),(670,1941693),(678,968358592548855860),(679,1031425481684066356),(681,963886878691368984),(684,125904350126132),(686,262471096758649564338632073236),(688,14295769140),(720,33551491960485439341019180),(733,135251675521076),(735,8043744303019680432249),(736,6510207023),(745,104465953792135),(761,7896161280000776478773),(763,136903425425432),(768,14905446628855503986720),(770,1026944425064693846),(776,633895426298181567571474153676),(785,414366354318458926),(797,963886881375723584),(804,12885778485),(817,3557138452),(823,959382182504931380),(833,1112492474402766900),(835,3910998008641085620268),(837,1044961022799028276),(866,6913007695),(892,1787965337157812228),(895,1823994134176776196),(897,1842008532686258180),(898,14430101657),(904,101165808427141),(905,828750302635262087),(907,1116976830026424440),(911,1841985443277717510),(914,1044961022799355956),(916,3252517),(924,936844940499099784),(927,1787960941393371154),(928,1783483730447679532),(930,1819512527466643500),(931,1842030525603495980),(934,116556286443604),(935,436884902009708561),(942,1008890439170834528),(943,65289927223913072338960408),(945,31133308248328310979305516),(952,3252549),(958,3252551),(959,3318087),(967,32039854998555396720312336),(968,7969952762092855926825),(970,3318097),(971,9150521906049252991096),(983,7896075724802465906773),(988,292756517445337105),(1000,101165338624145),(1027,6778691661),(1034,486444288650321940),(1037,292768063391211537),(1045,1002757123929979716446500044806),(1047,391835709717291015),(1083,32040297616812779986280454),(1120,135802438254779),(1131,51682885672982),(1135,53332622811168),(1138,51682885394454),(1156,119307280056404),(1157,119307280056406),(1159,977386682524008512),(1172,140752589643984),(1174,1013430876934627488),(1176,15235268792),(1178,292763115857453076),(1191,2048766033420227578026672261546020),(1203,119307280253014),(1209,8214613602077204696530230297436181),(1215,9445804950009255952581),(1223,972865490711117969),(1228,972878685320454277),(1233,53332153090118),(1251,53332153114694),(1255,5839142991),(1262,1071984268622536753),(1266,53332018872340),(1285,463893304023654407),(1290,53332488675360),(1297,14899749018),(1305,115460667506835),(1306,1745043),(1310,3911146644473500827673),(1327,7382769751),(1328,6107619350),(1343,990895284665188500),(1346,1013431976714698905),(1354,1108016912322150575),(1370,12953518246),(1371,16711950520),(1379,35737282355232),(1380,2150190453584585897409895756611588),(1381,91812442480676),(1382,118761685926023),(1386,436899747228819481),(1396,53332421550112),(1397,454908646972080165),(1410,15503909077),(1416,53332018855968),(1419,1117010369560707136),(1422,401455),(1436,463926292795170823),(1439,981901280825409620),(1445,876636),(1447,47833453633555),(1448,6912745519),(1451,382828510462550021),(1456,1819512527936544812),(1462,876638),(1463,6308765755),(1464,14942340134597927993410),(1474,51682885181459),(1479,53332622876704),(1496,136905708208312),(1510,16711950551),(1512,7248289845),(1522,70126110248360382821957830),(1527,25390246427772384673071110),(1544,15101239489),(1552,1153051262550024368),(1562,5704925261),(1564,6510256195),(1566,14942245541958624911366),(1578,118757994471557),(1579,55529833930793),(1595,8449622214436684669076),(1596,972878685320454279),(1604,15101255815),(1607,1153045214564941984),(1608,95118494408840),(1610,1013428675763445908),(1611,53332018831392),(1615,1013431976446263501),(1628,131407076245681),(1633,6510256188),(1639,2150170650171030010138756093460486),(1641,6174449709),(1645,53332153114644),(1648,35737148137504),(1652,262472003526792244406432153644),(1655,12349464742),(1665,6510272559),(1673,122060220710995),(1676,122060220711059),(1679,120960574496901),(1681,127558852821127),(1684,6510272574),(1690,972878685320454291),(1713,53332018733109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676027 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3bc2b486630565 0x288c2c080b880e7 0x36c3ec8055028e 0x704435866301c2) (w 0x162c00d409380a2 0x1c437186e10d0e 0x1b641768a0a8143 0x3ac3a285a10dfe)) (q (w 0x2284362801b01ca 0x226c050865d0a32 0x1c40e08059113e 0xa6a00dc0e500a2) (w 0x16040bd8d1900aa 0x1464691865d0dc2 0xe2c0c683fb0b9a 0xbb466740558c56))) (q (q (w 0x614108869700d2 0x228406c81f104e2 0x6c2e08b1d00aa 0x227c04980e5054a) (w 0x164039889b10d6 0xcc03880510382 0x3600680090076 0x1940da864f0405)) (q (w 0x57405381030552 0x26a00dc1c70f22 0x9c438403386ca 0x198c0b4403b802a) (w 0x89c230802f00e7 0xec1b286d917a2 0x6e29680170036 0x6c62b8015110d)))) (q (q (q (w 0x160405180348037 0x2d2c5b6819b0abe 0xca00dc01b0c92 0x4a2017c0b30cc6) (w 0x48c34c8a61139e 0x23401ac6010532 0x89c230802f12e6 0x2fc1b286d917a2)) (q (w 0xc45180510b46 0xd200dc01b002e 0x89c046846112e6 0xd61b286d917a2) (w 0x6e004801b0019 0x2054327820300c9 0xee070866302ba 0x5c45a80150611))) (q (q (w 0x340c07380ba80a3 0xbc0da803b00a2 0xbe068866301c2 0x1943a08b390df1) (w 0x71c0ae80a70552 0xd444e8015116a 0x39407580ef01a2 0x5ac3be8028806b)) (q (w 0x39c05a8075015e 0xd46818a5f0b12 0x6c0a280d1005e 0x85a004c009001a) (w 0xd945e886d908c2 0x15cc164850e801b 0x6e0c78c9f00ba 0x53c2b582710149))))) (q (q (q (q (w 0x2c143ff85c90db2 0x2c66187f70056 0x2404087fb1002 0xbe04587f08053) (w 0xba014c0090052 0x243fc802906ca 0x5c0b985528053 0x243fd802909fa)) (q (w 0xbe01480bd0152 0x4c402380e30285 0x1fc41b282270186 0x154c400800b004e) (w 0xac00b800909fa 0x2427e87fb0aa6 0x1b6201ac029002e 0x20040058365014a))) (q (q (w 0x49c3f8403b8012 0x11c468180750076 0x1ffc05e802b0b92 0xa42c48009005e) (w 0x2400187f7006a 0x1fea014c0170052 0x1fc2017c0090102 0xa401587911822)) (q (w 0x5c01785530a5a 0x162017c0090ff6 0x2c0db87f71ac6 0x243fe802f1002) (w 0xd600487f90052 0x8441098b1d00cd 0xbb407882a31592 0x200400586c50aba)))) (q (q (q (w 0x334c661827d1ac6 0xbc014856901d2 0x2401a80150fee 0xec02a87fe8077) (w 0x543fb8d630fe2 0x243fc802f006a 0x20040058058806b 0xa40178003001a)) (q (w 0x3600b8009006a 0xd4006802b03d5 0x8c004c0170012 0x24016813e801b) (w 0x8601080088047 0x235a011c19f0045 0xa62c48cdb06c6 0xae29487050509))) (q (q (w 0xb02016c24f0109 0x9e40f3830f03f2 0x228401489c6805f 0xd631d80168053) (w 0x6243b18375026d 0xd9436c856b0ac6 0x16240148091006a 0x8400681210016)) (q (w 0x24016800904f2 0x34a41be802e801b 0xa600680090472 0x3448480910719) (w 0x5c00480290006 0x22a41278008801b 0x8444d83651986 0xd6c0644029801a)))))) (q (q (q (q (q (w 0x5c3d780090db2 0x9e4014886d005b 0x34010889b0012 0x860118008801b) (w 0x4143af82ef00ed 0x24409e812101f2 0x3400482790a52 0x2400685290042)) (q (w 0x861438008801b 0xbac011c0470065 0x13f403881210016 0x24d400486bd0056) (w 0xa6010800d01c6 0xbac56684c313c9 0x38c00486bd0056 0x6dc014886b0042))) (q (q (w 0x2c011875c8053 0x2427e80710242 0x8400680e3126a 0x15a010c02910de) (w 0x14a4010402386fa 0x149414340218012 0x2014c0090042 0xa407c81051912)) (q (w 0x68a010c0090042 0x8600480210a52 0x273c029871f0225 0x1a6416988e51346) (w 0x1b5c03a837f0532 0x340c69485890db2 0x3400481210016 0xae4098402986ca)))) (q (q (q (w 0x32015c1210476 0x263a017c3650e9e 0x1f6c0ce81090a6a 0x17cc0108009005e) (w 0x164455402f8042 0x22bc090800b0022 0x34010802f0012 0x44016889a8023)) (q (w 0x214017886d064a 0x23a008c0090042 0x15e408481a118ee 0x32016c0090a62) (w 0xb4455402f8f22 0x6ac4368531005e 0x8400480110b46 0x18c4858138805b))) (q (q (w 0xa3c039822f01c6 0x121c1bf82970342 0x1b642b2856d044e 0x484005889b06ca) (w 0x6ac43688af001a 0xb400880090b46 0xa404240118042 0xe4c32480210012)) (q (w 0x1e4401540298022 0xa400680090a62 0x42429a813a8057 0x2016c19f064a) (w 0x28d462a813900fa 0xbe0c48109121e 0x440018009005a 0x16fa015c02b002e))))) (q (q (q (q (w 0x24b4542809f0b2a 0x2f4432689090976 0x168c1b286d90abe 0x44001800d032a) (w 0x8401580170012 0x43400840298052 0x227a016c017001a 0xc015802d0052)) (q (w 0x1a32014c0170022 0xb2c25f83af0a7a 0xac014863b064a 0xb600480170042) (w 0x1c440a387130001 0x1ac55a81e101c6 0xdf432e819f005a 0x2146818d2914be))) (q (q (w 0xc9445180270c56 0x2401080290c76 0x5c00880030056 0x21402c889e805b) (w 0x4840058027005a 0x4400188a3001a 0x8401580290c76 0x5b2004c009002e)) (q (w 0x24079400d88b6 0x5e33380188023 0x8600482690ff1 0x2435e810f0089) (w 0x8b413385d2804f 0x240fd827f0456 0x1b640d786d68053 0x16bc2c2800c8057)))) (q (q (q (w 0x2006c11f0b56 0x2da016c0790106 0x2408340338012 0xee0048156806b) (w 0x752022c00902b5 0x240ef40478012 0x14e00484dc80a3 0x9ca02ac00904b1)) (q (w 0x2408a40578012 0x17600480fa80b3 0x74a031c00905b1 0x240f240658012) (w 0x1ae00482f680cf 0x872039c0090641 0x241a040778012 0x1f600482be80f3))) (q (q (w 0xdea041c00906e1 0x24222408b8012 0x23e0048498811b 0x1cfa048c0090951) (w 0x2402740938012 0x26e00482c2809f 0x153204fc0090a6d 0x242a740a18012)) (q (w 0x29600482fc8147 0x1562053c0090b75 0x2419e40a98012 0x2ce0048682815f) (w 0x1a2a05ac009019d 0x2433740b78012 0x2ee00487248173 0x10205fc0091479))))))) (q (q (q (q (q (q (w 0x2431140418012 0x316004820e8187 0x5e2064c0090635 0x2406040cf8012) (w 0x1600480048183 0x3fa06cc0090ac1 0x2418240dd8012 0x396004822881c3)) (q (w 0x43a073c009064d 0x2408840e98012 0x3b600481da81d7 0x3a077c0090419) (w 0x2413f400f8012 0x3ce004811681e3 0x3f2069c00901a5 0x2408540f98012))) (q (q (w 0x3f600481d881f7 0x61a03dc00900f5 0x2414540ff8012 0x2600484008203) (w 0x31e44cc8d350001 0xd7c1b382b48207 0x25604a86e50dc6 0x1a840738a330001)) (q (w 0x3ac00041058d46 0x4260778000820f 0x26604c802d0195 0x18c05180dd0001) (w 0x91c01480f101f2 0x1b52065c0d301da 0x1d1c089800d801a 0x174444e86c519c2)))) (q (q (q (w 0x228406a8ac710f6 0x32c0078041002a 0x13f4038801f01a7 0x15a4006401f802a) (w 0x38407380ae801b 0x1af42e8800d0ff6 0x32c007801f19c2 0x132401e400d8016)) (q (w 0xf661e86ff00c2 0x174444188b71416 0x2e3a076c0cb0082 0x3b461c8c9716e2) (w 0x1dc40068b5700ca 0x2b1c3a087450e52 0x3c2e88ce101aa 0x32c00f84fd00e2))) (q (q (w 0x174401e400d8102 0x18c07180fe803f 0x19c0758054807b 0x1dc04f82cc80cf) (w 0x5445180d281d7 0x194505801e81a7 0x1d043a287290ee2 0x2b1c5ab8ce101aa)) (q (w 0x5444d800f0ba2 0x104456887f00e2 0x7e065800d0042 0x57a075c0e501d5) (w 0xe7c36c82a1054e 0x3840ac83a50dae 0x18c00a85d10fee 0x2012076c00f0196))))) (q (q (q (q (w 0x41405740f98006 0x22c09b82cd0ba6 0x474042819501ce 0x2a4006800f00c6) (w 0x7c07680f901c2 0x2cfc0588254810b 0x23041a5841d0176 0x1a7434f86a10616)) (q (w 0x2a60c7862b002a 0x1974346865705bd 0x1f6437286e30b02 0x32c14f82ad072a) (w 0x2be00a84bb0c56 0x854108806d00c9 0xc62032c0cb0ba2 0x2a4187406d80c6))) (q (q (w 0xdf403281ed00da 0xd6c39480af0746 0x354670802b0e82 0x17444518ac701a6) (w 0x32c042800f002a 0x73c00f80030057 0x19600f802b010a 0x2b2036c18f0159)) (q (w 0x2dc20e80bb019a 0x18ac0c7869f0616 0x15ec02f81088153 0x17e0c7806307b2) (w 0x1b416d803d0f71 0x5402f80cd003a 0xc640c7800d0082 0x19a006c0cb00c6)))) (q (q (q (w 0xb143cb401d80c6 0x3fc40d80dd0fce 0x32c031837d059a 0x3600e800c807b) (w 0xa7414980cd02f5 0xc64006806b00fa 0x12ec315818f00c6 0x3625d803d0152)) (q (w 0x1b4498841d0199 0x3401e80a3013e 0x19400180630976 0x3ac042802b003e) (w 0x13f40648b16801b 0xaba00fc00d002a 0x1fc405380e1013e 0x7c01086bd011e))) (q (q (w 0x23c44d401f801a 0x86006801510d6 0x741778d131869 0xd6c2c0858502da) (w 0x2fc36a82630d8a 0x174404881250db2 0x7c0108071002a 0x104439886d10ce)) (q (w 0x21b4040800d10de 0x2c5a00ec0c9001a 0x7427e800d002a 0x40a006c0eb0192) (w 0x200ac5350312 0x3cc05a401d81f6 0x7e35e80a701c2 0x644010c5290205)))))) (q (q (q (q (q (w 0xb3400f84470fb2 0x1af4070800906fa 0xd6c0608056803f 0xabc1be839f01e6) (w 0x3c403d808d0626 0x6dc00f87f7009e 0x3435e800f00c6 0x560708014803f)) (q (w 0x1f6c044818b0259 0x47c01f8a350136 0x543fc804f01e2 0x18c00f889b10fe) (w 0x124006800f00e2 0x53402787f0802b 0x21ac437886d004e 0x6e200ac00d002a))) (q (q (w 0x624294809101ce 0x18c0098312803f 0x72013c0f10d7a 0x39c067823d00fa) (w 0x3c435e8027014e 0x3cc12a401d80f6 0x174050805706a2 0x1ff2013c0fb0002)) (q (w 0x1b62015c00d003e 0xac22c843f062e 0x8fc2c585690b5e 0x3c5748ac70016) (w 0x114166401d803a 0x18c04883130002 0xae03d80f10d7a 0x1c400e803d809e)))) (q (q (q (w 0x9a00ec00d002a 0x24070807b00fa 0x9e35e87fb014e 0x1f7407080e70fa1) (w 0xdf401383a3055a 0x3c35e87fb0012 0x70c56581748013 0x9e0318257054e)) (q (w 0x132406b8aeb09d5 0x1a461e86f90256 0x1a3a020c2150422 0x1f7436b864d097e) (w 0x10414f82ad072a 0xdf432e84e303da 0x1d0437286e10de2 0x18c5b780270e8a))) (q (q (w 0x2b1c5ab8883116a 0x1160068009001e 0x12fc0c5809905bd 0x24414f82ad0fba) (w 0xe8c01180408093 0x3543a287410092 0x18c0228581004e 0x2d5c44188b500e2)) (q (w 0x24007802b158e 0x260068015003a 0x3843f881890041 0x24437803d0fe2) (w 0x1c5c09e4009801a 0x39c067823d12ce 0x22f401e880501c2 0x1e3a004c00d0012))))) (q (q (q (q (w 0x201c588811f007e 0x22bc454800f15d2 0x24436887f1156 0x41a004c00d002a) (w 0x324004401581ba 0x3cc16680768013 0xe44188401d80e6 0x1adc00e807d03f2)) (q (w 0x76004824d00c6 0x1ad45d880e50011 0x1fe2010c0090a4e 0x7435f821f009e) (w 0x3400480211152 0x9bc05e804c8013 0x9e4031809b03f2 0x16843ca8348803b))) (q (q (w 0x197c238807516c2 0x1b94370837f0c82 0x227a010c5890b92 0x8400187fd003a) (w 0x2282010c00d0016 0x3c07b8589171e 0xc42011c01d0b12 0x1aec03180f10026)) (q (w 0x8401187ff03fa 0xc017863a8043 0x8601087f109fa 0x201400e811d114d) (w 0x240108879001e 0x3c40fc8cee803b 0x3c4031809b0043 0x9e07881328047)))) (q (q (q (w 0x16b401f85630f1d 0x514068811f15aa 0x242c4818300ea 0x22c13784668057) (w 0x2f432e80590136 0x3c403185890dc2 0xac31d8009001a 0x1bc4004801d09fa)) (q (w 0x1420f80b88057 0x1c54a807f0d42 0xec04580bd08ce 0x9bc0fc80f100c6) (w 0x26c50a800d0abe 0x3c4031800900b2 0x145c788a6800b 0x1bc401588790306))) (q (q (w 0x160048589003a 0x15a42c4800f0b55 0x8843f840078bee 0x5bc44f401d800e) (w 0x34a4004402b801a 0xbc1be8076805f 0x33840a84005800a 0xbe2c480751a06)) (q (w 0x2c00480d1001e 0x22c68f81e88017 0x157c03180e1018a 0x1b9437082890186) (w 0x162400587f101d2 0x2e0068009000a 0x240a280d1005d 0x86201dc183005f)))))))) (q (q (q (q (q (q (w 0x36c38185c917de 0x1e3c21f816b00de 0x2e1441785ad023e 0x29fc12a403d8b12) (w 0xb439c8c9100f2 0x5f40c087d3097e 0x21d44338871007a 0xa2402c8a35001a)) (q (w 0x1b842af85630ad6 0xec43a80bf0dca 0x142c484df0016 0x3c017400b8012) (w 0x4dc11e8716805f 0x39c0708189019e 0xbc58b403b900a 0x1400484fd0016))) (q (q (w 0xbc0058006805f 0x158c3b140078012 0x47443d874d0b56 0x60c01588df084a) (w 0x1c35f80090b12 0x7a2003c00b005e 0x144045807d012e 0x3407280630106)) (q (w 0x1dc64882cc8057 0x12fc01580dd005a 0x4740be81810fa6 0x1c4358635003a) (w 0x24002802f0016 0x132c4a740058192 0x24c0e484cf0d36 0x7cc09540078dfe)))) (q (q (q (w 0x6640038119099a 0x98441788830b92 0x2b1c3a0874509fa 0x35445c88b5084a) (w 0x24002886f001e 0x3d41f9400b801a 0x20bc08c84cd169e 0x460088036803b)) (q (w 0x2c43b801d0dfe 0x2b1c41787450efe 0x109400780d50046 0x220c27e8261116a) (w 0x1443784df1172 0x1b92005c00d0012 0xc541be81ed0782 0x1adc072806300ee))) (q (q (w 0x2e06c800a8047 0xae00280090612 0x20c03980290029 0x1adc07281bb01fa) (w 0xa6002802b117a 0x12fc166815500f9 0x38c3ee808b00a2 0x1604097812b00de)) (q (w 0x394031802311ae 0x984437800f0b92 0x24005889d09fa 0x22f402188b70052) (w 0x3400288b50056 0x1401588bd05ae 0x12ec302801a800b 0x3445580050a42))))) (q (q (q (q (w 0x2e02980308013 0x227c00dc0590261 0x3400480050006 0x140728ab68013) (w 0x260068009118a 0x168c0ca890b0205 0x152011c0e1000a 0x1f400a8001006a)) (q (w 0x524149805b04aa 0x2440bb84e302f6 0x18c0098599031e 0x4e00280230ff2) (w 0x2012011c0e71929 0x4c043801f179a 0x2040024013800a 0x80c2b28060803f))) (q (q (w 0xe2014c8070096 0x3542e48b510096 0x7f418a402b884a 0x22bc01588ad0d76) (w 0xae078800f00c6 0x9dc36b835b02c5 0x1b8432e86890c9a 0x140c78c8f0b02)) (q (w 0x5c135402d801a 0x14494802d0af6 0x4040004017801a 0x2772000c06301de) (w 0x1f436b83a50cd2 0xfdc00c402d86b6 0x16dc2b9857b17ca 0x5400b802d0002)))) (q (q (q (w 0x25430f837d079e 0x226c5ab8029115a 0x18c43f801b031e 0x2b1c3a280050976) (w 0x22bc21280130056 0x7c007800901aa 0x2c00f886d001a 0x6c0024001800a)) (q (w 0x5405980468027 0x8403e4017804e 0x37c00a4017802e 0x3cc01980a500ae) (w 0x3c40318017059a 0x168c4848022802b 0x38400080050006 0x400180130fee))) (q (q (w 0x33a45c28006802f 0x242e480c70332 0x1e3a287410002 0x7443b80110df1) (w 0x1d1c3a08781000e 0x3c4178ac701aa 0x5c00988a310f6 0x2400a8003084a)) (q (w 0x2c58b40038002 0x13f400280030026 0x1e01d80038002 0x4607781d70f2d) (w 0x5e03e839102a9 0x274055825f05bd 0x1b942c080170022 0x21e40c7881b0fce)))))) (q (q (w 0x4600284bb0016 0x5e08d81191055 0x4bc09580691879 0x42128b61002e) (w 0x4c45380110012 0x1c0058879001e 0x5400188cd112e 0x32e46104003800a)) (q (w 0x1104012846b12fe 0x14e425d86350c22 0x1ba4021800109fa 0x3400980050006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h62 h63 h64 h75 h78 h79 h91 h100 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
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
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2676027 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3934,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z980 91),Z1808,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z178,Z4084,Z178,Z178⟩,(R u21 Z1133 21),(R u37 Z1972 37),(R u120 Z2901 120)⟩,⟨(R u78 Z492 78),(R Z1338 u122 122),Z2188,Z3326⟩,⟨Z795,(R u63 Z1562 63),Z2382,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1022,(R u100 Z1861 100),(R u120 Z2680 120)⟩,⟨⟨(R u78 Z293 78),Z4117,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1187,(R (R Z2032 u36 36) u56 56),(R u121 Z2937 121)⟩,⟨Z565,(R u91 Z1424 91),(R u100 Z2254 100),Z3447⟩,⟨(R u78 Z816 78),(R (R Z1630 u64 64) u160 160),(R Z2429 u127 127),Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4023,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1057 21),(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z400,Z4142,Z400,Z400⟩,(R u120 Z1221 120),(R u120 Z2057 120),Z3085⟩,⟨Z617,(R u21 Z1449 21),Z2272,Z3521⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),Z2485,Z3825⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4044,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1083 21),(R u37 Z1913 37),(R u63 Z2824 63)⟩,⟨(R Z455 u75 75),(R u121 (R u91 Z1277 91) 121),Z2122,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u78 Z721 78),(R u62 Z1507 62),Z2330,Z3608⟩,⟨Z927,(R u100 Z1754 100),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3982,(R u1 Z9 1),(R u1 Z9 1)⟩,Z990,Z1817,Z2639⟩,⟨⟨(R u100 Z183 100),Z4088,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1144 21),(R u101 Z1986 101),(R u120 Z2906 120)⟩,⟨(R u78 Z498 78),(R u91 Z1372 91),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3359⟩,⟨(R u79 (R u78 Z804 78) 79),(R u91 Z1584 91),(R u63 Z2388 63),Z3666⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4002,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1036,(R u100 Z1866 100),(R u120 Z2684 120)⟩,⟨⟨(R u79 Z334 79),Z4124,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1194,(R u100 Z2044 100),(R u121 Z2941 121)⟩,⟨Z576,(R u91 Z1428 91),(R u100 Z2258 100),Z3491⟩,⟨Z821,Z1645,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3769⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4027,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1062 85),(R u101 Z1894 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,(R u120 Z1227 120),(R u57 Z2074 57),(R Z3101 u122 122)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1470 u61 61) u157 157),(R u37 Z2287 37),Z3545⟩,⟨Z899,(R u101 (R u65 Z1704 65) 101),(R u57 Z2490 57),Z3895⟩⟩,⟨⟨⟨Z149,Z4066,Z149,Z149⟩,(R u85 Z1105 85),(R u101 Z1936 101),(R u120 Z2839 120)⟩,⟨Z469,Z1294,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3307 120)⟩,⟨(R u79 Z760 79),(R u62 Z1518 62),(R u62 Z2341 62),Z3612⟩,⟨Z932,Z1763,(R Z2589 u122 122),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3988,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z1849 100),Z2645⟩,⟨⟨(R u100 Z187 100),Z4092,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1166 85),(R u101 Z1996 101),(R u120 Z2910 120)⟩,⟨(R u78 Z502 78),(R u91 Z1389 91),(R Z2219 u75 75),Z3415⟩,⟨(R u79 Z808 79),(R u91 (R u79 Z1596 79) 91),(R Z2404 u15 15),Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1041,(R u100 Z1870 100),Z2688⟩,⟨⟨(R u79 Z346 79),Z4128,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1206 u56 56),(R u120 (R u100 Z2049 100) 120),(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1432,Z2262,Z3498⟩,⟨(R u21 (R u1 Z842 1) 21),Z1655,Z2462,Z3811⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4035,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1068 85),(R u101 Z1901 101),(R u62 Z2771 62)⟩,⟨(R u1 Z411 1),(R u57 Z1242 57),(R u121 Z2093 121),(R (R Z3155 u126 126) u127 127)⟩,⟨(R u79 Z657 79),(R u85 Z1487 85),(R u101 Z2310 101),Z3553⟩,⟨Z906,Z1732,Z2541,Z3901⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4071,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1109 85),(R u101 Z1941 101),(R u120 Z2888 120)⟩,⟨Z479,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2147,(R (R Z3313 u126 126) u127 127)⟩,⟨(R u79 Z770 79),(R u78 Z1532 78),Z2356,Z3635⟩,⟨Z943,(R Z1787 u36 36),Z2594,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1016,(R u100 Z1853 100),(R u100 Z2676 100)⟩,⟨⟨(R u78 Z287 78),Z4098,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1170 85),Z2009,(R u57 Z2928 57)⟩,⟨Z516,(R u91 (R Z1393 u75 75) 91),Z2250,Z3425⟩,⟨(R u79 Z812 79),Z1614,(R u79 Z2415 79),Z3703⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1048 21),(R u37 Z1879 37),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R Z375 u136 136),Z4135,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u120 Z1217 120),(R u120 Z2053 120),(R u121 Z3039 121)⟩,⟨(R Z613 u75 75),Z1439,(R u100 Z2266 100),Z3505⟩,⟨(R u85 (R u65 Z868 65) 85),Z1659,Z2474,Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1077 21),(R u37 Z1907 37),(R u120 Z2795 120)⟩,⟨(R u1 Z421 1),(R u121 (R u91 Z1265 91) 121),(R u121 Z2106 121),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u78 Z717 78),Z1496,(R u101 Z2320 101),Z3561⟩,⟨Z923,(R u100 Z1750 100),Z2560,Z3907⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4076,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1128,(R u37 Z1960 37),(R u120 Z2896 120)⟩,⟨(R u78 Z486 78),Z1328,(R Z2168 u122 122),Z3321⟩,⟨(R u79 Z774 79),(R u78 Z1543 78),(R u78 Z2368 78),Z3642⟩,⟨(R u91 Z967 91),(R u100 Z1798 100),Z2613,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3935,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z982 91),Z1809,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u100 Z180 100),Z4085,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1140 21),(R u37 Z1974 37),(R u120 Z2903 120)⟩,⟨Z495,(R Z1339 u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨Z796,(R (R Z1574 u15 15) u27 27),Z2383,Z3661⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3999,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1027,(R u100 Z1862 100),(R u100 Z2681 100)⟩,⟨⟨(R Z296 u69 69),Z4118,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1188,(R (R Z2034 u36 36) u56 56),(R u121 Z2938 121)⟩,⟨Z566,(R u91 Z1425 91),Z2255,Z3449⟩,⟨(R u78 Z817 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2435,Z3755⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z401,Z4143,Z401,Z401⟩,(R u120 Z1223 120),Z2064,Z3097⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u21 Z1452 21),Z2276,Z3522⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),Z2486,Z3854⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,(R u21 Z1085 21),(R u101 Z1932 101),(R u63 Z2826 63)⟩,⟨Z459,(R u121 Z1280 121),Z2124,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u78 Z722 78),Z1511,(R u62 Z2332 62),Z3609⟩,⟨Z928,Z1755,Z2583,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3983,(R u1 Z10 1),(R u1 Z10 1)⟩,Z992,(R u100 Z1846 100),Z2641⟩,⟨⟨Z184,Z4089,Z184,Z184⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R u120 Z2907 120)⟩,⟨Z499,(R u91 Z1374 91),Z2198,Z3376⟩,⟨(R u79 (R u78 Z805 78) 79),(R u91 (R u79 Z1585 79) 91),(R u63 Z2390 63),Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4003,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1037,(R u100 Z1867 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u79 Z335 79),Z4125,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1196,(R u120 Z2045 120),(R u121 Z2942 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u91 Z1429 91),Z2259,Z3493⟩,⟨Z822,Z1647,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z405,Z4151,Z405,Z405⟩,(R u120 Z1228 120),(R u57 Z2076 57),(R Z3102 u122 122)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1475 85),(R (R Z2299 u61 61) u173 173),Z3546⟩,⟨Z901,Z1712,Z2511,Z3898⟩⟩,⟨⟨⟨Z152,Z4068,Z152,Z152⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R u120 Z2842 120)⟩,⟨Z473,Z1296,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3308 120)⟩,⟨(R u79 Z764 79),(R Z1521 u14 14),(R u62 Z2343 62),Z3613⟩,⟨Z933,Z1765,(R Z2591 u122 122),Z3921⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3989,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u100 Z1850 100),Z2646⟩,⟨⟨Z188,Z4093,Z188,Z188⟩,(R u85 Z1167 85),(R u101 Z1997 101),(R u120 Z2911 120)⟩,⟨(R u78 Z503 78),(R u91 (R Z1390 u75 75) 91),(R Z2220 u75 75),Z3417⟩,⟨(R u79 Z809 79),Z1606,Z2409,Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4007,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),(R u37 Z1873 37),(R u100 Z2689 100)⟩,⟨⟨(R Z349 u69 69),Z4130,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1213,(R u100 Z2050 100),(R u121 Z3027 121)⟩,⟨Z605,Z1434,(R u100 Z2263 100),Z3500⟩,⟨(R u21 (R u1 Z847 1) 21),Z1656,Z2467,Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1073 85),(R u101 (R Z1904 u69 69) 101),(R Z2776 u56 56)⟩,⟨(R u1 Z414 1),(R u57 Z1245 57),(R u121 Z2096 121),(R u62 Z3178 62)⟩,⟨(R u78 Z702 78),(R u85 Z1488 85),(R u101 Z2311 101),Z3557⟩,⟨Z908,(R Z1734 u36 36),Z2547,Z3903⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4072,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1110 85),Z1957,(R u120 Z2890 120)⟩,⟨(R Z480 u14 14),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2164 u122 122),Z3317⟩,⟨(R u79 (R Z771 u75 75) 79),Z1537,(R u78 Z2359 78),Z3637⟩,⟨Z946,(R Z1788 u36 36),Z2606,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1017,(R u100 Z1855 100),Z2677⟩,⟨⟨(R u78 Z288 78),Z4114,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1171 85),Z2011,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z521,(R u91 Z1421 91),(R u100 Z2251 100),Z3427⟩,⟨(R u79 Z813 79),Z1620,(R u79 Z2417 79),Z3742⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4019,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1049 21),(R u37 Z1880 37),(R u100 Z2693 100)⟩,⟨⟨Z382,Z4136,Z382,Z382⟩,(R u120 Z1218 120),(R u120 (R u100 Z2054 100) 120),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R Z614 u75 75),Z1440,(R u100 Z2267 100),Z3506⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1666 1) 37),Z2482,Z3821⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1078 21),(R u37 Z1908 37),(R Z2804 u126 126)⟩,⟨(R u65 Z437 65),(R u121 Z1268 121),(R u121 Z2109 121),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨(R u78 Z718 78),Z1500,(R u101 Z2322 101),Z3598⟩,⟨Z924,(R u100 Z1751 100),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨Z175,Z4081,Z175,Z175⟩,Z1129,(R u37 Z1961 37),(R u120 Z2897 120)⟩,⟨Z488,Z1331,(R Z2169 u122 122),Z3322⟩,⟨(R u79 (R Z775 u75 75) 79),(R Z1548 u126 126),(R u78 Z2370 78),Z3644⟩,⟨(R u91 Z970 91),(R u100 Z1799 100),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3937,(R u1 Z6 1),(R u1 Z6 1)⟩,Z985,Z1810,Z2630⟩,⟨⟨Z181,Z4086,Z181,Z181⟩,(R u21 Z1142 21),(R Z1983 u167 167),(R u120 Z2904 120)⟩,⟨(R u78 Z496 78),(R Z1340 u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨Z797,(R u91 Z1580 91),(R u63 Z2385 63),Z3663⟩⟩,⟨⟨⟨Z35,Z4000,Z35,Z35⟩,Z1029,(R u100 Z1864 100),Z2682⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4119,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1190,(R u100 Z2042 100),(R u121 Z2939 121)⟩,⟨Z567,(R u91 Z1426 91),Z2256,Z3475⟩,⟨(R u78 Z818 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2437,Z3756⟩⟩,⟨⟨⟨Z87,Z4025,Z87,Z87⟩,(R u85 Z1060 85),(R u101 Z1891 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z402,Z4145,Z402,Z402⟩,(R u120 Z1224 120),(R u57 Z2067 57),(R Z3099 u122 122)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u21 Z1455 21),(R u37 Z2278 37),Z3524⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),Z2487,Z3866⟩⟩,⟨⟨⟨Z146,Z4047,Z146,Z146⟩,(R u85 Z1103 85),(R u101 Z1933 101),(R Z2829 u56 56)⟩,⟨Z462,Z1288,Z2135,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u78 Z723 78),(R u62 Z1513 62),(R u62 Z2335 62),Z3610⟩,⟨Z929,Z1757,Z2586,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3984,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1001,(R u100 Z1847 100),Z2642⟩,⟨⟨(R u100 Z185 100),Z4090,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1157 85),(R u101 Z1988 101),(R u120 Z2908 120)⟩,⟨Z500,(R u91 Z1385 91),Z2217,Z3388⟩,⟨(R u79 (R u78 Z806 78) 79),(R u79 Z1587 79),(R u63 Z2394 63),Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4004,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1039,(R u100 Z1868 100),(R u120 Z2686 120)⟩,⟨⟨(R u79 Z343 79),Z4126,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1199,(R u120 Z2047 120),(R u121 Z2943 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u91 Z1430 91),(R u100 Z2260 100),Z3495⟩,⟨Z830,Z1650,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4029,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1065 85),(R u101 Z1896 101),Z2753⟩,⟨⟨Z406,Z4156,Z406,Z406⟩,Z1229,(R u57 Z2080 57),(R Z3104 u122 122)⟩,⟨(R u78 Z651 78),(R u85 Z1481 85),(R u101 Z2304 101),Z3548⟩,⟨Z903,Z1729,(R u121 Z2516 121),Z3899⟩⟩,⟨⟨⟨Z155,Z4069,Z155,Z155⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R Z2858 u127 127)⟩,⟨Z474,Z1305,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3309⟩,⟨(R u79 Z765 79),Z1527,(R u62 Z2346 62),Z3632⟩,⟨Z936,Z1782,(R Z2592 u122 122),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u100 Z1851 100),(R u120 Z2674 120)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4094,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1168 85),(R u101 Z1999 101),(R u57 Z2926 57)⟩,⟨(R u78 Z504 78),(R u91 (R Z1391 u75 75) 91),(R Z2221 u75 75),Z3418⟩,⟨(R u79 Z810 79),Z1608,(R u79 Z2412 79),Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4008,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1045 21),(R u37 Z1874 37),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z353,Z4133,Z353,Z353⟩,Z1214,(R u120 Z2051 120),(R u121 Z3028 121)⟩,⟨Z611,Z1435,(R u100 Z2264 100),Z3501⟩,⟨(R u21 (R u1 Z849 1) 21),Z1657,Z2471,Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1905,(R u120 Z2791 120)⟩,⟨(R u1 Z415 1),(R u57 Z1254 57),(R u121 Z2100 121),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u78 Z705 78),(R u85 Z1490 85),(R u101 Z2316 101),Z3559⟩,⟨Z920,(R Z1735 u36 36),Z2548,Z3904⟩⟩,⟨⟨⟨Z172,Z4073,Z172,Z172⟩,(R u85 Z1111 85),Z1958,(R u120 Z2893 120)⟩,⟨(R Z481 u14 14),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2166 u122 122),Z3318⟩,⟨(R u79 (R Z772 u75 75) 79),(R u78 Z1538 78),(R u78 Z2362 78),Z3639⟩,⟨(R Z957 u27 27),(R u100 Z1796 100),Z2607,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3996,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1020,(R u100 Z1857 100),(R u120 Z2678 120)⟩,⟨⟨(R u78 Z290 78),Z4115,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1180,Z2020,(R u121 Z2935 121)⟩,⟨(R (R Z533 u15 15) u27 27),(R u91 Z1422 91),Z2252,Z3428⟩,⟨(R u78 Z814 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2421 79),Z3747⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),(R u37 Z1882 37),Z2700⟩,⟨⟨Z385,Z4138,Z385,Z385⟩,Z1219,(R u100 Z2055 100),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R Z615 u75 75),Z1446,Z2268,Z3517⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1672 1) 37),Z2483,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1080 21),(R u37 Z1910 37),Z2806⟩,⟨(R u65 Z441 65),(R u121 Z1271 121),Z2112,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u78 Z719 78),Z1501,Z2325,Z3601⟩,⟨Z925,(R u100 Z1752 100),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3909⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4082,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1130 21),(R u37 Z1969 37),(R u120 Z2898 120)⟩,⟨Z489,(R Z1336 u122 122),Z2170,Z3323⟩,⟨Z777,Z1553,(R u78 Z2373 78),Z3645⟩,⟨(R u91 Z971 91),(R u100 Z1800 100),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3981,(R u1 Z7 1),(R u1 Z7 1)⟩,Z989,Z1811,Z2636⟩,⟨⟨(R u100 Z182 100),Z4087,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1143 21),(R u101 Z1985 101),(R u120 Z2905 120)⟩,⟨(R u78 Z497 78),(R u91 Z1369 91),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3351⟩,⟨(R (R Z801 u14 14) u15 15),(R u79 Z1582 79),Z2387,Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4001,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1033,(R u100 Z1865 100),(R u100 Z2683 100)⟩,⟨⟨(R u79 Z331 79),Z4121,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1193,(R u120 (R u100 Z2043 100) 120),(R u121 Z2940 121)⟩,⟨Z570,(R u91 Z1427 91),(R u100 Z2257 100),Z3488⟩,⟨(R u78 Z819 78),Z1643,Z2439,Z3765⟩⟩,⟨⟨⟨Z88,Z4026,Z88,Z88⟩,(R u85 Z1061 85),(R u101 Z1892 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,(R u120 Z1226 120),(R u57 Z2070 57),(R Z3100 u122 122)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u21 Z1458 21),(R u37 Z2281 37),Z3525⟩,⟨Z898,(R u101 (R u65 Z1703 65) 101),Z2488,Z3868⟩⟩,⟨⟨⟨Z147,Z4065,Z147,Z147⟩,(R u85 Z1104 85),(R u101 Z1934 101),(R u120 Z2838 120)⟩,⟨Z463,Z1293,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u79 Z754 79),(R u62 Z1515 62),Z2340,Z3611⟩,⟨Z930,Z1758,(R Z2588 u122 122),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3987,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1010 u28 28) u148 148),(R u100 Z1848 100),Z2644⟩,⟨⟨(R u100 Z186 100),Z4091,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1159 85),(R u101 Z1995 101),(R u120 Z2909 120)⟩,⟨Z501,(R u91 (R Z1388 u75 75) 91),(R Z2218 u75 75),Z3412⟩,⟨(R u79 (R u78 Z807 78) 79),(R u91 (R u79 Z1591 79) 91),(R u63 Z2399 63),Z3689⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4005,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1040,(R u100 Z1869 100),(R u100 Z2687 100)⟩,⟨⟨(R u79 Z344 79),Z4127,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1205 u56 56),(R u100 Z2048 100),(R u121 Z2944 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1431,Z2261,Z3496⟩,⟨(R u21 (R u1 Z836 1) 21),Z1653,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3810⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4031,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1066 85),(R u101 Z1898 101),(R u62 Z2770 62)⟩,⟨⟨(R u1 Z408 1),Z4157,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,Z2086,(R u121 Z3150 121)⟩,⟨(R u79 Z656 79),(R u85 Z1482 85),(R u101 Z2307 101),Z3551⟩,⟨Z904,Z1730,Z2537,Z3900⟩⟩,⟨⟨⟨Z158,Z4070,Z158,Z158⟩,(R u85 Z1108 85),(R u101 Z1939 101),(R u120 Z2887 120)⟩,⟨Z475,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2144,(R u120 Z3310 120)⟩,⟨(R u79 Z766 79),(R u78 Z1529 78),(R Z2351 u14 14),Z3633⟩,⟨Z942,Z1785,(R Z2593 u122 122),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3991,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z1852 100),Z2675⟩,⟨⟨(R u78 Z284 78),Z4097,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1169 85),(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨Z505,(R u91 (R Z1392 u75 75) 91),(R Z2222 u75 75),Z3424⟩,⟨(R u79 Z811 79),Z1609,Z2413,Z3697⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4012,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1046 21),(R u37 Z1875 37),(R u120 Z2691 120)⟩,⟨⟨Z372,Z4134,Z372,Z372⟩,(R u120 Z1215 120),Z2052,(R u121 (R u91 Z3029 91) 121)⟩,⟨(R Z612 u75 75),Z1437,Z2265,Z3503⟩,⟨(R u85 (R u65 Z862 65) 85),Z1658,Z2473,Z3818⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R u37 Z1906 37),(R u120 Z2792 120)⟩,⟨(R u1 Z420 1),(R Z1256 u27 27),(R u121 Z2102 121),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u78 Z707 78),(R u85 Z1493 85),(R u101 Z2317 101),Z3560⟩,⟨Z922,(R u100 Z1749 100),Z2551,Z3905⟩⟩,⟨⟨⟨Z173,Z4074,Z173,Z173⟩,(R u85 Z1112 85),(R u37 Z1959 37),(R u120 Z2894 120)⟩,⟨(R Z484 u14 14),Z1325,(R Z2167 u122 122),Z3319⟩,⟨(R u79 (R Z773 u75 75) 79),(R u78 Z1540 78),Z2366,Z3641⟩,⟨(R Z962 u27 27),(R u100 Z1797 100),Z2610,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,(R u100 Z1859 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u78 Z291 78),Z4116,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1182,Z2026,(R u121 Z2936 121)⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 Z1423 91),Z2253,Z3430⟩,⟨(R u78 Z815 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2426 79),Z3749⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1052 21),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z396,Z4141,Z396,Z396⟩,Z1220,(R u120 (R u100 Z2056 100) 120),Z3052⟩,⟨(R Z616 u75 75),Z1447,(R u100 Z2269 100),Z3519⟩,⟨Z883,(R u37 (R u1 Z1677 1) 37),Z2484,Z3824⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1081 21),(R u37 Z1911 37),(R u63 Z2823 63)⟩,⟨(R u65 Z450 65),(R u121 (R u91 Z1274 91) 121),Z2117,(R u63 Z3231 63)⟩,⟨(R u78 Z720 78),(R u62 Z1504 62),Z2329,Z3602⟩,⟨Z926,(R u100 Z1753 100),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3910⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4083,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1131 21),(R u37 Z1970 37),(R u120 Z2899 120)⟩,⟨(R u78 Z491 78),(R Z1337 u122 122),Z2181,Z3325⟩,⟨Z794,(R u63 Z1557 63),(R Z2376 u126 126),Z3649⟩,⟨(R u91 Z979 91),(R u100 Z1801 100),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
