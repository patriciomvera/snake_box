import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s1864711 : Store4 := (node (node (node (node (node (lf 57349) (lf 15101305051) (lf 136354743648356) (lf 57349)) (node (lf 56628003282983) (lf 66527500738601) (lf 56628003282983) (lf 56628003282983)) (node (lf 4094124083) (lf 3350935) (lf 4094124083) (lf 4094124083)) (node (lf 15906480325) (lf 3342701) (lf 15906480325) (lf 15906480325))) (node (node (lf 2751602697) (lf 69825364451415) (lf 2751602697) (lf 2751602697)) (node (lf 385069) (lf 1007715) (lf 385069) (lf 385069)) (node (lf 4228309039) (lf 3309863) (lf 4228309039) (lf 4228309039)) (node (lf 1712273) (lf 1277980) (lf 1712273) (lf 1712273))) (node (node (lf 47832446984211) (lf 53332622934096) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719401) (lf 1702429936633724986) (lf 3288719401) (lf 3288719401)) (node (lf 1459212463857246212) (lf 3178821) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 51682885648454) (lf 2080894) (lf 51682885648454) (lf 51682885648454))) (node (node (lf 270365) (lf 15839568068) (lf 270365) (lf 270365)) (node (lf 103366442524820) (lf 2105599) (lf 103366442524820) (lf 103366442524820)) (node (lf 118761216049288) (lf 3260753) (lf 118761216049288) (lf 118761216049288)) (node (lf 6376104027) (lf 117659958689846) (lf 6376104027) (lf 6376104027)))) (node (node (node (lf 4630585349) (lf 15101305037) (lf 139654620758136) (lf 4630585349)) (node (lf 10847144912192706764806) (lf 1941709) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4094124085) (lf 3244301) (lf 4094124085) (lf 4094124085)) (node (lf 6376005711) (lf 3342703) (lf 6376005711) (lf 6376005711))) (node (node (lf 9887797121270329483268) (lf 123710025195735) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4094009381) (lf 811059) (lf 4094009381) (lf 4094009381)) (node (lf 17114325175) (lf 3244331) (lf 17114325175) (lf 17114325175)) (node (lf 6107603027) (lf 123155772080156) (lf 6107603027) (lf 6107603027))) (node (node (lf 2214780937) (lf 9445746397716005191888) (lf 2214780937) (lf 2214780937)) (node (lf 3288670225) (lf 140754267504828) (lf 3288670225) (lf 3288670225)) (node (lf 125358554316997) (lf 3211591) (lf 125358554316997) (lf 125358554316997)) (node (lf 999917878962176198) (lf 117659019165736) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 6509830161) (lf 61029942616135) (lf 6509830161) (lf 6509830161)) (node (lf 30239925518358) (lf 2105593) (lf 30239925518358) (lf 30239925518358)) (node (lf 181425459019852) (lf 3195229) (lf 181425459019852) (lf 181425459019852)) (node (lf 6376087579) (lf 139650191573046) (lf 6376087579) (lf 6376087579)))) (node (node (node (lf 4764803079) (lf 14832738461) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663433) (lf 1648386740299874350) (lf 26940786663433) (lf 26940786663433)) (node (lf 4094074909) (lf 3277083) (lf 4094074909) (lf 4094074909)) (node (lf 7449862223) (lf 3342715) (lf 7449862223) (lf 7449862223))) (node (node (lf 369322658980085779) (lf 15101321431) (lf 369322658980085779) (lf 369322658980085779)) (node (lf 3288719399) (lf 2048210) (lf 3288719399) (lf 3288719399)) (node (lf 4094042145) (lf 3227955) (lf 4094042145) (lf 4094042145)) (node (lf 14698586323) (lf 1474612) (lf 14698586323) (lf 14698586323))) (node (node (lf 262152) (lf 9445746397715736690848) (lf 262152) (lf 262152)) (node (lf 3557187603) (lf 69827176546366) (lf 3557187603) (lf 3557187603)) (node (lf 1468229558850871302) (lf 3162443) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 123709622509781) (lf 100067638165556) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 15100813457) (lf 495453140528414758) (lf 15100813457) (lf 15100813457)) (node (lf 12752183446) (lf 3162371) (lf 12752183446) (lf 12752183446)) (node (lf 5436448837) (lf 3342685) (lf 5436448837) (lf 5436448837)) (node (lf 53332555816989) (lf 123159664394326) (lf 53332555816989) (lf 53332555816989)))) (node (node (node (lf 1122313) (lf 69825498701915) (lf 1122313) (lf 1122313)) (node (lf 468396903785332744) (lf 139654017630414) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 12685058205) (lf 3162407) (lf 12685058205) (lf 12685058205)) (node (lf 15101206733) (lf 116557896908816) (lf 15101206733) (lf 15101206733))) (node (node (lf 5838659603) (lf 17114587351) (lf 5838659603) (lf 5838659603)) (node (lf 7449468967) (lf 16711876792) (lf 7449468967) (lf 7449468967)) (node (lf 4026925088) (lf 3309885) (lf 4026925088) (lf 4026925088)) (node (lf 5704925252) (lf 1835104) (lf 5704925252) (lf 5704925252))) (node (node (lf 51131384569869) (lf 486445941139456068) (lf 51131384569869) (lf 51131384569869)) (node (lf 4026966066) (lf 1153061709118554302) (lf 4026966066) (lf 4026966066)) (node (lf 118761216065732) (lf 3293515) (lf 118761216065732) (lf 118761216065732)) (node (lf 15101272277) (lf 126455917625396) (lf 15101272277) (lf 15101272277))) (node (node (lf 55528088969221) (lf 15973802182) (lf 55528088969221) (lf 55528088969221)) (node (lf 136901614280873) (lf 3252619) (lf 136901614280873) (lf 136901614280873)) (node (lf 6241755205) (lf 3178861) (lf 6241755205) (lf 6241755205)) (node (lf 53332555702301) (lf 126458870415456) (lf 53332555702301) (lf 53332555702301))))) (node (node (node (node (lf 155653) (lf 14832853149) (lf 139653278580836) (lf 155653)) (node (lf 56628540153895) (lf 1941613) (lf 56628540153895) (lf 56628540153895)) (node (lf 4228341811) (lf 3211529) (lf 4228341811) (lf 4228341811)) (node (lf 15906611405) (lf 3211631) (lf 15906611405) (lf 15906611405))) (node (node (lf 9740061023700435124228) (lf 69825364418639) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 163831125229612) (lf 1007699) (lf 163831125229612) (lf 163831125229612)) (node (lf 8523341879) (lf 3326247) (lf 8523341879) (lf 8523341879)) (node (lf 15101206673) (lf 92369446043676) (lf 15101206673) (lf 15101206673))) (node (node (lf 47832446984199) (lf 53332622934048) (lf 47832446984199) (lf 47832446984199)) (node (lf 3288719377) (lf 2089211) (lf 3288719377) (lf 3288719377)) (node (lf 1459221259950268420) (lf 3195205) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 51682885648406) (lf 98967321215016) (lf 51682885648406) (lf 51682885648406))) (node (node (lf 6509830173) (lf 1933541) (lf 6509830173) (lf 6509830173)) (node (lf 34638307581975) (lf 17249067233) (lf 34638307581975) (lf 34638307581975)) (node (lf 647245) (lf 3293521) (lf 647245) (lf 647245)) (node (lf 6241869907) (lf 123157516910646) (lf 6241869907) (lf 6241869907)))) (node (node (node (lf 4630814725) (lf 15101304989) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 1957999) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4094124061) (lf 3326221) (lf 4094124061) (lf 4094124061)) (node (lf 7449747535) (lf 3252619) (lf 7449747535) (lf 7449747535))) (node (node (lf 1812127763) (lf 15101321435) (lf 1812127763) (lf 1812127763)) (node (lf 3020201997) (lf 679987) (lf 3020201997) (lf 3020201997)) (node (lf 4228358193) (lf 3260715) (lf 4228358193) (lf 4228358193)) (node (lf 5704933395) (lf 126454307012636) (lf 5704933395) (lf 5704933395))) (node (node (lf 262166) (lf 8302034753247350751392) (lf 262166) (lf 262166)) (node (lf 11879653521) (lf 140754267373756) (lf 11879653521) (lf 11879653521)) (node (lf 1630279) (lf 3227975) (lf 1630279) (lf 1630279)) (node (lf 999917878962176150) (lf 123156577386536) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 794657) (lf 61029808365639) (lf 794657) (lf 794657)) (node (lf 12752191671) (lf 17249018081) (lf 12752191671) (lf 12752191671)) (node (lf 1695949) (lf 3244381) (lf 1695949) (lf 1695949)) (node (lf 14832853203) (lf 117661971955796) (lf 14832853203) (lf 14832853203)))) (node (node (node (lf 2617434119) (lf 8265136760400524181660) (lf 2617434119) (lf 2617434119)) (node (lf 26940786647049) (lf 17114718439) (lf 26940786647049) (lf 26940786647049)) (node (lf 4094009373) (lf 3326235) (lf 4094009373) (lf 4094009373)) (node (lf 6375989263) (lf 1179664) (lf 6375989263) (lf 6375989263))) (node (node (lf 117110136348821) (lf 15101321423) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 2039929) (lf 4228259887) (lf 4228259887)) (node (lf 4161241136) (lf 3309875) (lf 4161241136) (lf 4161241136)) (node (lf 1744981) (lf 1490998) (lf 1744981) (lf 1744981))) (node (node (lf 1270064576834273307) (lf 9445746396616225063072) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 3691405331) (lf 69827176415294) (lf 3691405331) (lf 3691405331)) (node (lf 14430101703) (lf 3195211) (lf 14430101703) (lf 14430101703)) (node (lf 14564384981) (lf 116560312827956) (lf 14564384981) (lf 14564384981))) (node (node (lf 123705863938193) (lf 468430992672604198) (lf 123705863938193) (lf 123705863938193)) (node (lf 101717107974313) (lf 3187075) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241787981) (lf 3162463) (lf 6241787981) (lf 6241787981)) (node (lf 51133398294557) (lf 125358687682646) (lf 51133398294557) (lf 51133398294557)))) (node (node (node (lf 2751537159) (lf 53332690001999) (lf 2751537159) (lf 2751537159)) (node (lf 468400752277372936) (lf 16040730801) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 1564735) (lf 3211559) (lf 1564735) (lf 1564735)) (node (lf 1712333) (lf 123154966773776) (lf 1712333) (lf 1712333))) (node (node (lf 3691175943) (lf 17114587343) (lf 3691175943) (lf 3691175943)) (node (lf 7449600047) (lf 2056315) (lf 7449600047) (lf 7449600047)) (node (lf 1613893) (lf 3211583) (lf 1613893) (lf 1613893)) (node (lf 6174711876) (lf 1867876) (lf 6174711876) (lf 6174711876))) (node (node (lf 270233571774644236) (lf 486445941139456036) (lf 270233571774644236) (lf 270233571774644236)) (node (lf 3557179428) (lf 1153061709118423230) (lf 3557179428) (lf 3557179428)) (node (lf 972891882010476680) (lf 3342667) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16711885013) (lf 136351522422836) (lf 16711885013) (lf 16711885013))) (node (node (lf 55528894341157) (lf 66527500755045) (lf 55528894341157) (lf 55528894341157)) (node (lf 101717040857256) (lf 3260675) (lf 101717040857256) (lf 101717040857256)) (node (lf 7315497029) (lf 3195245) (lf 7315497029) (lf 7315497029)) (node (lf 51132995575837) (lf 136354475212896) (lf 51132995575837) (lf 51132995575837))))) (node (node (node (node (lf 155655) (lf 123709890928845) (lf 136354877866086) (lf 155655)) (node (lf 56627600613383) (lf 200118431744044) (lf 56627600613383) (lf 56627600613383)) (node (lf 4228341787) (lf 3326217) (lf 4228341787) (lf 4228341787)) (node (lf 1695823) (lf 3285391) (lf 1695823) (lf 1695823))) (node (node (lf 11342585993) (lf 12913288357932669026382) (lf 11342585993) (lf 11342585993)) (node (lf 3288703013) (lf 1007667) (lf 3288703013) (lf 3288703013)) (node (lf 8523341871) (lf 3162411) (lf 8523341871) (lf 8523341871)) (node (lf 1728595) (lf 100066027552796) (lf 1728595) (lf 1728595))) (node (node (lf 10256777044238822162438) (lf 53332622835744) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3288703017) (lf 2056411) (lf 3288703017) (lf 3288703017)) (node (lf 14295867589) (lf 3227973) (lf 14295867589) (lf 14295867589)) (node (lf 47834259308566) (lf 100066832859176) (lf 47834259308566) (lf 47834259308566))) (node (node (lf 6509830173) (lf 1876164) (lf 6509830173) (lf 6509830173)) (node (lf 34088551858214) (lf 141304358969569) (lf 34088551858214) (lf 34088551858214)) (node (lf 745549) (lf 3342673) (lf 745549) (lf 745549)) (node (lf 8255152219) (lf 125356540198966) (lf 8255152219) (lf 8255152219)))) (node (node (node (lf 1543577607) (lf 14832804045) (lf 1543577607) (lf 1543577607)) (node (lf 1384489) (lf 69826438291535) (lf 1384489) (lf 1384489)) (node (lf 33539064504349) (lf 3277079) (lf 33539064504349) (lf 33539064504349)) (node (lf 6375989319) (lf 3187075) (lf 6375989319) (lf 6375989319))) (node (node (lf 3422740499) (lf 123710025162959) (lf 3422740499) (lf 3422740499)) (node (lf 7315234853) (lf 67076786634802) (lf 7315234853) (lf 7315234853)) (node (lf 4228358177) (lf 3309867) (lf 4228358177) (lf 4228358177)) (node (lf 6107619411) (lf 139648446742556) (lf 6107619411) (lf 6107619411))) (node (node (lf 180232) (lf 9445746397716005191840) (lf 180232) (lf 180232)) (node (lf 3691421747) (lf 140753327849660) (lf 3691421747) (lf 3691421747)) (node (lf 56630687948871) (lf 3293511) (lf 56630687948871) (lf 56630687948871)) (node (lf 972895731106496662) (lf 125355600674856) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 6509830161) (lf 61029808136231) (lf 6509830161) (lf 6509830161)) (node (lf 12349530262) (lf 2105569) (lf 12349530262) (lf 12349530262)) (node (lf 14631420108) (lf 3277149) (lf 14631420108) (lf 14631420108)) (node (lf 1810525) (lf 123159530176596) (lf 1810525) (lf 1810525)))) (node (node (node (lf 4764917767) (lf 1826911) (lf 4764917767) (lf 4764917767)) (node (lf 57727649128457) (lf 16040911055) (lf 57727649128457) (lf 57727649128457)) (node (lf 33538661785629) (lf 3178789) (lf 33538661785629) (lf 33538661785629)) (node (lf 1513254010252525584) (lf 98965710602256) (lf 1513254010252525584) (lf 1513254010252525584))) (node (node (lf 1237015) (lf 17114603743) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 17181909208) (lf 7449485359) (lf 7449485359)) (node (lf 4161241120) (lf 3178813) (lf 4161241120) (lf 4161241120)) (node (lf 50583239802948) (lf 1736788) (lf 50583239802948) (lf 50583239802948))) (node (node (lf 1270064576834265106) (lf 6913040483) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 11289668611578937106450) (lf 69826371108926) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 15503843527) (lf 3244363) (lf 15503843527) (lf 15503843527)) (node (lf 15101272279) (lf 123157382692916) (lf 15101272279) (lf 15101272279))) (node (node (lf 55528357437477) (lf 1949927) (lf 55528357437477) (lf 55528357437477)) (node (lf 136901614297269) (lf 3195139) (lf 136901614297269) (lf 136901614297269)) (node (lf 7315529805) (lf 3211615) (lf 7315529805) (lf 7315529805)) (node (lf 53332555767885) (lf 139652339056726) (lf 53332555767885) (lf 53332555767885)))) (node (node (node (lf 1140924421) (lf 69825498701911) (lf 1140924421) (lf 1140924421)) (node (lf 468400752277356552) (lf 140753462198480) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 4228341815) (lf 3227943) (lf 4228341815) (lf 4228341815)) (node (lf 1843409) (lf 126453501706256) (lf 1843409) (lf 1843409))) (node (node (lf 5838659591) (lf 1843297) (lf 5838659591) (lf 5838659591)) (node (lf 4058562945784431820814) (lf 8523833435) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 55531042086981) (lf 3277119) (lf 55531042086981) (lf 55531042086981)) (node (lf 990910679573217476) (lf 1884262) (lf 990910679573217476) (lf 990910679573217476))) (node (node (lf 414348759850500108) (lf 468429893160960036) (lf 414348759850500108) (lf 414348759850500108)) (node (lf 4026966052) (lf 1153061708313116862) (lf 4026966052) (lf 4026966052)) (node (lf 114362498449544) (lf 3211601) (lf 114362498449544) (lf 114362498449544)) (node (lf 16711950553) (lf 139650057355316) (lf 16711950553) (lf 16711950553))) (node (node (lf 55528894275589) (lf 57731273498665) (lf 55528894275589) (lf 55528894275589)) (node (lf 136351858458792) (lf 3293443) (lf 136351858458792) (lf 136351858458792)) (node (lf 7315628109) (lf 3244397) (lf 7315628109) (lf 7315628109)) (node (lf 12839366271999406604316) (lf 139653010145376) (lf 12839366271999406604316) (lf 12839366271999406604316))))) (node (node (node (node (lf 141838207991812) (lf 15101305045) (lf 139653412798566) (lf 141838207991812)) (node (lf 10847144907794660253702) (lf 1941733) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1548349) (lf 3178765) (lf 1548349) (lf 1548349)) (node (lf 5436465223) (lf 3309935) (lf 5436465223) (lf 5436465223))) (node (node (lf 11275468937) (lf 12913288357382577635406) (lf 11275468937) (lf 11275468937)) (node (lf 7315267629) (lf 811091) (lf 7315267629) (lf 7315267629)) (node (lf 11732696719070832541742) (lf 3195179) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 5839167571) (lf 116558702215196) (lf 5839167571) (lf 5839167571))) (node (node (lf 14429905047) (lf 53332488618016) (lf 14429905047) (lf 14429905047)) (node (lf 3288702993) (lf 140754267504860) (lf 3288702993) (lf 3288702993)) (node (lf 15369674949) (lf 3342661) (lf 15369674949) (lf 15369674949)) (node (lf 51682885550102) (lf 116559507521576) (lf 51682885550102) (lf 51682885550102))) (node (node (lf 270353) (lf 1892455) (lf 270353) (lf 270353)) (node (lf 34088551858198) (lf 17249067233) (lf 34088551858198) (lf 34088551858198)) (node (lf 745551) (lf 3178845) (lf 745551) (lf 745551)) (node (lf 6376087635) (lf 126456051843126) (lf 6376087635) (lf 6376087635)))) (node (node (node (lf 2617319431) (lf 14832803997) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663461) (lf 1648378493358686254) (lf 26940786663461) (lf 26940786663461)) (node (lf 4094074925) (lf 3244315) (lf 4094074925) (lf 4094074925)) (node (lf 7449731143) (lf 3219847) (lf 7449731143) (lf 7449731143))) (node (node (lf 5570224147) (lf 140202833862871) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 2056403) (lf 7315365933) (lf 7315365933)) (node (lf 4228259873) (lf 3326251) (lf 4228259873) (lf 4228259873)) (node (lf 14430150867) (lf 1376296) (lf 14430150867) (lf 14430150867))) (node (node (lf 2147663880) (lf 9445746397716005126304) (lf 2147663880) (lf 2147663880)) (node (lf 3959857203) (lf 69827176546398) (lf 3959857203) (lf 3959857203)) (node (lf 56630687883271) (lf 3342663) (lf 56630687883271) (lf 56630687883271)) (node (lf 999917878962077846) (lf 139649252048936) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 15100813469) (lf 495453140528414790) (lf 15100813469) (lf 15100813469)) (node (lf 104465954168982) (lf 17249018081) (lf 104465954168982) (lf 104465954168982)) (node (lf 1679437) (lf 3293533) (lf 1679437) (lf 1679437)) (node (lf 53332555817045) (lf 139652204838996) (lf 53332555817045) (lf 53332555817045)))) (node (node (node (lf 4765048839) (lf 53332690034775) (lf 4765048839) (lf 4765048839)) (node (lf 468400752277372964) (lf 17114718415) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 11658617006051033448476) (lf 3309861) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15101206735) (lf 100065222246416) (lf 15101206735) (lf 15101206735))) (node (node (lf 3691175955) (lf 17114587355) (lf 3691175955) (lf 3691175955)) (node (lf 4228243495) (lf 17181909176) (lf 4228243495) (lf 4228243495)) (node (lf 4161142816) (lf 3277117) (lf 4161142816) (lf 4161142816)) (node (lf 6174711890) (lf 1753174) (lf 6174711890) (lf 6174711890))) (node (node (lf 51131384569883) (lf 55531981545509) (lf 51131384569883) (lf 51131384569883)) (node (lf 1482805) (lf 1153061709118554334) (lf 1482805) (lf 1482805)) (node (lf 15503909063) (lf 3260747) (lf 15503909063) (lf 15503909063)) (node (lf 16711885015) (lf 125356405981236) (lf 16711885015) (lf 16711885015))) (node (node (lf 55528894308389) (lf 1892550) (lf 55528894308389) (lf 55528894308389)) (node (lf 136901614297257) (lf 3227907) (lf 136901614297257) (lf 136901614297257)) (node (lf 5436448781) (lf 3318163) (lf 5436448781) (lf 5436448781)) (node (lf 53332555767837) (lf 125359358771296) (lf 53332555767837) (lf 53332555767837)))) (node (node (node (lf 2751537157) (lf 69825498701903) (lf 2751537157) (lf 2751537157)) (node (lf 11812544648) (lf 140753461969072) (lf 11812544648) (lf 11812544648)) (node (lf 8523341883) (lf 3260711) (lf 8523341883) (lf 8523341883)) (node (lf 15101206673) (lf 139647641436176) (lf 15101206673) (lf 15101206673))) (node (node (lf 5838921751) (lf 53332690051105) (lf 5838921751) (lf 5838921751)) (node (lf 1450033) (lf 8523833403) (lf 1450033) (lf 1450033)) (node (lf 55531042021381) (lf 3350935) (lf 55531042021381) (lf 55531042021381)) (node (lf 1761367) (lf 2031736) (lf 1761367) (lf 1761367))) (node (node (lf 1318945) (lf 486445941139210276) (lf 1318945) (lf 1318945)) (node (lf 12617949332) (lf 17249067257) (lf 12617949332) (lf 12617949332)) (node (lf 118760544960648) (lf 3244369) (lf 118760544960648) (lf 118760544960648)) (node (lf 1117015867454570708) (lf 116560447045686) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 10773348923201055662084) (lf 66527500754985) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4228358203) (lf 3326211) (lf 4228358203) (lf 4228358203)) (node (lf 14832738501) (lf 3309933) (lf 14832738501) (lf 14832738501)) (node (lf 12839352759550854397980) (lf 126459138850916) (lf 12839352759550854397980) (lf 12839352759550854397980))))))
set_option maxRecDepth 65536 in
private def p1864711 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4a205c1a70385 0x33406c440d8546 0x6c00f8006881f 0x104e01f804a8823) (w 0x8ae119822b02d9 0xb1a20ac2ab0385 0x69c0db44178586 0x8b40a981ce8833)) (q (w 0x106e08880d8839f 0x105a18fc385063d 0xe3c1a9441d85be 0x108616f82b4883f) (w 0x982077c12901dd 0x51e0a38261850e 0xb3a0e6c1570399 0x5140de44238546))) (q (q (w 0x109616182c8828b 0xb32213c0cd01b5 0xddc1ac4429850e 0x10ae0518169065a) (w 0x16c0f681070595 0xc04197442d80ba 0x464165432f8146 0x84414482cc885f)) (q (w 0x10c616f82b68423 0x6e2219c2830599 0xaf41694435834e 0x10e61048248886f) (w 0x28a21dc2ab0371 0x10340e1432d865a 0x10fe03b80dc887b 0xe0a220c12301c9)))) (q (q (q (w 0x4941478169083e 0xb5e16182d68887 0xca4222c38b05ed 0x11141aa4447800e) (w 0xd52222c169000e 0x8740e044498716 0x113609181368897 0xbfa227c07704b9)) (q (w 0xa9c12c42ff8602 0x1dc04b4301836a 0x114e16282b088a3 0xad222ac06b0485) (w 0xfc0e3445783b6 0xbdc0034459843a 0x1ac028445b85f2 0x117e197838888bb))) (q (q (w 0x28a230c0350095 0xa9406c4447888e 0xca619480a288c7 0x9121aac35502d1) (w 0xbdc208446580d6 0xa9416942f785f2 0x1a208c44105f3 0x712178c2f305e2)) (q (w 0x7dc12142f3807e 0x11a601a81c688cf 0x13a235c1a705e5 0xb0c16c446d8076) (w 0x11be0d381c485b3 0x2ec147811f08bd 0x3a222fc2cf05a6 0xf3a238c1c50556))))) (q (q (q (q (w 0xa7a239c3c9043a 0xba415a429f85d2 0x5a420f837488eb 0x3d415b441f844e) (w 0x11e60ee82b488ef 0x104a23dc2310495 0xaa412d447d80c2 0xe3c1a1447f81b6)) (q (w 0x94a240c35d0687 0x9420ccc2090332 0xb220cbc197045a 0xbfc0034251850e) (w 0xbfe12a82708593 0xd12241c25504e5 0xd160a181690892 0xae20e7c1d5039d))) (q (q (w 0xbf4003444981ee 0xbd617a800685fb 0x28a003c2fb000d 0xc9c05142fb864a) (w 0x28e19580a2864b 0x352193c33101a9 0xd440b440d58666 0xcc61a981688657)) (q (w 0x5a2199c35702d1 0xd6c0b4435186b2 0xb061c882c082d3 0xdca18cc38d0631) (w 0xe3417d4353871a 0xcae1c6832a85f7 0xdea1abc38f06d1 0xe3c17a4359871e)))) (q (q (q (w 0xc961c7832485eb 0xc72198c38f0661 0xe2c1a5431d8716 0xc9e1c583268697) (w 0x1a1adc38506c1 0xe140514007870a 0xcce1c283328147 0xd8a1a6c3770699)) (q (w 0xddc1b7436186ee 0xbf61bb82fc86c7 0xc4a1a8c37706a1 0xcfc1914313867e) (w 0xc1619f83048647 0x36a185c33f0615 0x1dc23f433f8552 0x344067844686d3))) (q (q (w 0xdce088813886df 0x90a1bbc29304e9 0x6a4222437b83da 0x10ec06c43858356) (w 0x20404284468717 0xb6e16182da8103 0x10da1c6c03708b5 0xc34022438f8432)) (q (w 0x38c04d4045800e 0xdc025430d809e 0x10de06980e68723 0x17c230443b806e) (w 0x6d60f781b4888f 0x10ca23fc2190485 0x28c19b448583da 0x7c423f40a3822e)))))) (q (q (q (q (q (w 0x96c03c814088ff 0x1226150848784b2 0x48418682f70651 0x4e40898137023a) (w 0x2bc05141218722 0x9ce041827285ef 0x5120c1c1830595 0x7b40db448b841a)) (q (w 0xe3601d838c891b 0x27412f801f0281 0x2cc05a82d4891f 0x12460d481b68167) (w 0x62414283790656 0x1ac123824302ea 0x24c0284493814e 0x125e198835c892b))) (q (q (w 0x126624b80c90329 0x6c02780130131 0x4f424884988027 0x90c0c484930602) (w 0xb6a248c06b048e 0x126617084938252 0x126e19583790509 0x125c0ca449d814e)) (q (w 0x29e0538284892f 0x72e0d781d30395 0x5c40ba849504bd 0x62410c80c9092e) (w 0xa4c17082d6893f 0xfba250c3e707d2 0x128402381cb0932 0x29c24381cb84aa)))) (q (q (q (w 0x6541ae834306b2 0x962251c189042a 0x128c0b881750396 0x24407441cb842a) (w 0x7c02844a3809e 0xdc01d82f5094b 0x29c24382a90946 0x6541ae834306b2)) (q (w 0xbd41ba8226890f 0x1e425180370076 0x5d412c825f0552 0x72c243816502e2) (w 0x124424f80c90312 0x72e0358243048e 0xca2243c2e105b5 0xb42193c103064e))) (q (q (w 0xd840ca4491851e 0x12062408194893f 0x2d605a80b105fd 0xe12251c25504b5) (w 0x4f60db81bb027a 0x6341c2c19104dd 0x5060b88140894f 0x101c254c15704ed)) (q (w 0x12b612a82588957 0x5960b381650329 0x12be0bc817d04bd 0x1252258c17d0939) (w 0xe0c24844b380d6 0xa842158331023e 0x12cc257825b0946 0x72c0f0821f0962))))) (q (q (q (q (w 0xe021c1c0c50182 0xe3a197c0a7065e 0x124619784b1023e 0x96c25182a108bd) (w 0xcbc12d445f8922 0xb54167811f0542 0x12cc0b9845f0316 0x1ac0e58383048a)) (q (w 0xb4a1c1c0c50182 0x107a15fc11f057e 0x8e4250441f83c2 0x12bc20f423987d2) (w 0x5040f78330883f 0xd0c1ac80a704be 0xd0e257819506ba 0x9121acc4a30115))) (q (q (w 0x5721a1c41f0686 0x101c1cf81570342 0x107e09d82e106bb 0x42c02d445f8372) (w 0xd8c014845f03fe 0xcbc1c0837f0616 0x107c12f432f814e 0x12aa197c4af065e)) (q (w 0x4d21bfc2c70586 0xb6c165811b020e 0x97c09d835d0586 0x120c197837f0506) (w 0x634022802f0056 0x107e0b381ed042a 0x41c09a811b01e1 0x4ec1ae82c30596)))) (q (q (q (w 0xcbc1bf828304be 0x114017802b0472 0x107c12281870906 0x64048834302ce) (w 0x4c06281ed00a2 0x324060804b006a 0x72c25984a500d6 0x142017c06b0706)) (q (w 0xcb408e80e50122 0xe04053825b0552 0x31406082c905fa 0x12c01b84a5095e) (w 0x72c01784950026 0x62c167402f80d6 0x11b201bc21f048a 0xbc1dd40458036))) (q (q (w 0x24601b8126805f 0x2bc04b801306b1 0xcf4192831f00ea 0x122401b411d8676) (w 0x7c40fc8351050a 0xcd41a08379022e 0x47409382fb065a 0x72e09b813901fe)) (q (w 0x123c0458323068d 0x25c25780130946 0x4e40e58075015e 0x1e400f809c8397) (w 0x7840b2824483f3 0x5cc1138244843f 0xd8c10f81ff02c6 0xcdc19c835306b6))))))) (q (q (q (q (q (q (w 0x10b210fc117066a 0x73211cc2c305c2 0xfbc20381af03a6 0xbfc02b84610472) (w 0x26c010821f00b2 0x28405d8125016e 0x4e409b80ff01ae 0x12a02cc0d70396)) (q (w 0x38e03a809701c6 0x840718121043d 0x35c02c830d0246 0x16609c813701fe) (w 0x22c18d80910661 0x128c12d82a10026 0x28c03a80af012e 0x7dc0fa80ff023a))) (q (q (w 0xb2a009c0d703de 0xd74048c2c305c2 0xbc40d581b90276 0xcd400c801b0042) (w 0x2dc08b805105fe 0x4c05080bb024a 0x3fc08381ed01ae 0x7dc0fc8139026e)) (q (w 0x45a009c02f00b2 0x114003833701c6 0x1640fb80130722 0x4e409b80ff03f2) (w 0x9e2009c02f01ae 0x1ac00940458526 0x16602380f08027 0x38e0b881750601)))) (q (q (q (w 0x8422d835f0329 0x6dc02881ab0036 0x91c121818901c6 0x5c4240411d894a) (w 0x2dc17b41218282 0x25e07f809704be 0x59411381250145 0xcd419b835306b6)) (q (w 0x62404b8075022e 0xc2c1b2409781fe 0x28e0bb8029032a 0x7a402a80070621) (w 0x12c051805d0056 0x8409080970226 0x4dc07f80510036 0x6240fc80d70272))) (q (q (w 0x4c01782470486 0x1c009811c800f 0x41c048400780d6 0x121a009c06b0272) (w 0x4c0f68243042a 0xbc03581370236 0x48c02c83e48027 0x46c00984030057)) (q (w 0x1c017806b026e 0x4e04a8050800f 0x100c09b811b0055 0xffc0ab8013008a) (w 0x1ac003828104fe 0x304062832c800f 0xcc08c80de8027 0xbe09281368057))))) (q (q (q (q (w 0x1e1df8007076d 0x11608d803501e1 0xa3a02cc25504b9 0xa2c167405d870e) (w 0x25e0c48242812b 0x28e14a815504f1 0x109208ec1a90369 0xba4003412185be)) (q (w 0x55e229816c82ab 0xe92090c1830241 0x5de0f681f7085e 0x1c0eb81550569) (w 0xa241068416800f 0x60e174847682ab 0xeda0c4c2e908ad 0x3cc1f24007800e))) (q (q (w 0x2d409b41a9879a 0x6d625382448357 0x27a04bc097048d 0x61c13741cb8032) (w 0x4e20c5c1b50316 0x4fc0dd40c7818e 0x6ee17682c6836b 0x50a0e6c2150381)) (q (w 0xada0a1c2f10682 0x81c16641d385d2 0x7840f381b683d3 0x7e6030804a83cf) (w 0x68e17681a3049d 0xb72106c0cd0835 0x11e210fc2970476 0x75c23a422785ca)))) (q (q (q (w 0x9fe17782b48473 0x932131c28704c5 0x48c073424d80de 0xfc0734287819a) (w 0xb1e0ce824e852f 0xa1a172c02100a1 0x1ac20942ef807e 0xc0608c842885ef)) (q (w 0x946161811904a1 0x3c2185c19d02c1 0x4a4075430d8252 0x4a610381bc81d7) (w 0x9120dec0cf01b1 0xdbc06c40498092 0x51610281448623 0x10c07480170389))) (q (q (w 0x8160c381508087 0xc7e091821d0879 0x3b2191c21d0815 0x6840b04047808e) (w 0xc9621181c282c3 0xa3c0ca8361070d 0x90c0b982cf006e 0x65610e806b048a)) (q (w 0xb62197c03f0815 0x76c21042d98526 0xcde0838432866b 0x7fa15bc0f7056d) (w 0x87422a433d82e6 0x6740ec82528683 0x61c151844a8687 0xb8416c4353806e)))))) (q (q (q (q (q (w 0xd6613d848285b3 0x128a128c2e104a1 0xb0c090435b84f6 0x5cc071412185be) (w 0xd7603b842681c7 0xd7e0f781f502d1 0xc021b1c255089d 0x1f406d43018416)) (q (w 0xb14101842e86cb 0xdfe0cf825286df 0x9221c1c03f0099 0x11121c8c19d03b2) (w 0x102c0e08039029a 0xcc41ba8224883f 0x10406980e8844b 0x964056828481a7))) (q (q (w 0x96615380e984ba 0x31a094c1d10251 0x88416740c780ce 0xd3c0a841d1857a) (w 0xdd61718492854f 0x5ce12281730485 0x21a15bc2e9056d 0xdb2211c2fd0642)) (q (w 0xcf619e83338666 0xd8c12d817b0509 0xc5a1b6c07704aa 0x90a18bc07f05fa) (w 0x36a212c21703de 0x85c1aa442d80ee 0x33414b44338436 0xd541a58150852f)))) (q (q (q (w 0x10f603b83ba8697 0x11a2153c2c9054d 0x4da227c0f10296 0x6bc094445380d6) (w 0x11560f683408253 0x2a605480af04b5 0x272057c2fd0025 0x13212dc075018a)) (q (w 0x4fc12e44578072 0x53c1ac407980f2 0x88c0b44085810a 0x11860ea847a88bf) (w 0x11a601c803d0591 0xfc008800f08e1 0x14e0828052801f 0xcb2236c0c70045))) (q (q (w 0x5a208fc125023e 0x2ec1384471831e 0xf40264271816e 0x5c04d447b8036) (w 0x47a00bc1510022 0xdd204dc1390226 0xb8c16d4375846a 0xb240a781c485c7)) (q (w 0x404099414f88d2 0xeb2080c0d50206 0xa42081c3a5061a 0x23c17f8359031e) (w 0xe041c480a706b6 0x88415f40b5816a 0xbfc146832d02d2 0x2d4053835b011e))))) (q (q (q (q (w 0x3140a782fd0702 0xab2053c0850182 0xdc408081fd03ca 0x7f205ac14f05fa) (w 0x79c0c681018666 0x2d401c840b038a 0x4fc0db817901ae 0x21412a81a70372)) (q (w 0x107c0a68384816b 0x12c23481690267 0x21405a806103e6 0x4fc0db817904aa) (w 0x5b2042c1a70372 0xdbc16382110466 0x7b403782ed0232 0x5360338022816b))) (q (q (w 0x79c0c6849d06b5 0x115c20581c50126 0x6dc0bc80a70072 0x29e0d381b9027e) (w 0x69c22d813306a9 0x1c40e681a28267 0x840ae839d0296 0xeac03080510032)) (q (w 0x4ec0f6819d016a 0xfe40d381b70372 0xafc0574085810a 0x102c2038039007a) (w 0x1c40d18215046a 0x324053839d07f2 0x4fc0db81ed010a 0x7f2042c1a70372)))) (q (q (q (w 0x70423481e706e2 0x6dc0dc8179038a 0x6740ef40af834e 0xb5a05ac15f02ba) (w 0x1c408f839f0526 0x4e408982ed058e 0x5841cd414f826e 0x144010814f03be)) (q (w 0xf410a806105fa 0x7140e080af0072 0x6cc15980b50296 0x4ec0db81ed037e) (w 0x7f20a7c1a70372 0x2bc00b816182ce 0x11a4030834f06e2 0x53c00c804d00a2))) (q (q (w 0x69c0db81b902f2 0x69c0dc813f04ce 0x7f40b38150802f 0x1841a78371029f) (w 0x134028803d08d2 0x6fc0a580b50032 0x4d4082805a816b 0xc1c014832d0216)) (q (w 0xf403082fd05e2 0x2d40e280af0072 0x5e409d81b30566 0x69c0dc813f036e) (w 0x30406280c904ce 0xdc40a780ae820b 0xf42348061069e 0x6e40bc804d00a2)))))))) (q (q (q (q (q (q (q (w 0x5a085c1a7036e 0x94a00bc085020a 0x9540ca408580e2 0x28405481270542) (w 0x114c09c80ff022e 0x8140e040a180d6 0x2840538433048a 0x840db81f702f2)) (q (w 0x11a41a7845b00a2 0xbf419c82f50676 0x1ac025803d0072 0x2860d381b9027e) (w 0x4ca00bc0d7002e 0x7cc0258039007a 0x6dc0dc817900c2 0xc1401140a7834e))) (q (q (w 0x5c1d7410582d2 0x61c0f78354802f 0x9140e081730486 0x38c1234117834e) (w 0x45c10d843306be 0x1ac01e846908b6 0x20c069844481c7 0x5e409f800f0696)) (q (w 0x6dc0dc838303ce 0x102c0d382f3031a 0x3c08240d3807e 0x79c0bc813f00ce) (w 0x6dc0dc84130706 0x102c0d382f3031a 0x5c069800f807e 0x274058808a802f)))) (q (q (q (w 0x634195408b8132 0x79c0fe80af06ce 0x69c0db81b902f2 0x416234835e815f) (w 0x6dc11f821b0096 0x6c0264127834e 0x54200dc4690592 0x6c1a481c5000a)) (q (w 0x160b4833108d2 0xf40a7c0390285 0xbb4180419582f2 0x40c186840307fa) (w 0xe9412883e88207 0xb54081c10307ca 0x1ac030826d025e 0x2c2528099013a))) (q (q (w 0xca20d1c1430012 0x274058831d018a 0x2400580990116 0xf401f82bf032a) (w 0x7ce03081fc839b 0xd5c1a6815102ce 0x22c035831b0642 0x654004800b094a)) (q (w 0xd40d381c10346 0x5e401e8039007e 0x102c0d381b70372 0x88c19541a3802e) (w 0x8fc0fe83670206 0x129401f8061006a 0x79c23d8179029e 0x69c0db80170372))))) (q (q (q (q (w 0x7c1a241038346 0x40c0e2804d031a 0x6dc0dc81e702f2 0x5e0d18017034e) (w 0xeba081c1790285 0x240a14017802e 0x63400483448347 0x1420fbc1c5009a)) (q (w 0x49c11f82338012 0x49e0d381b9036e 0x5e420581e703ed 0x8fe0d381b70372) (w 0x1142128c375079d 0x3540e8828d84da 0xdb2148c2bf0026 0xa8603b80dd021e))) (q (q (w 0xa841e880ef07b9 0xa9c12a82ad0522 0xbf40fe816703ca 0x4c04d81368523) (w 0xf72150c2bf0137 0xb5e1e883d506ea 0xb5c03b811101b9 0xd414880610542)) (q (w 0xbf40db8179007e 0x6c1c08371007a 0x6e420580390382 0x6e42058195034e) (w 0xb5200dc1a7036e 0x37416b81cd04da 0xfc0e0812f0262 0x69c0dc81b70816)))) (q (q (q (w 0x2c2528099013a 0x6e400d813f0012 0xacc00b80fd034e 0x1412a80a68037) (w 0x79c16b80af0446 0x69c0dc81b702f2 0x444057400581a6 0x16002807701ba)) (q (w 0x1423d814f03ed 0x6dc0dc817903ce 0x1600b801b034e 0x266234845f05ad) (w 0x402053c2fd01a9 0x3bc03083dd0446 0xe0c0f383d101fa 0x6dc0bc801b094a))) (q (q (w 0x69c0dc804d006a 0x1400f82b3002e 0x6c09880dc8037 0x12940dc800b013a) (w 0x160d38005003e 0x102c01f80a10329 0x6e0d381b70372 0x6e00d806b0949)) (q (w 0x107c0c380490115 0x11a417a835f0636 0xe401f813f00ee 0x6e40e0840b007a) (w 0x69c0db81f503de 0x22e0d1845c8093 0x6dc0dc81f50092 0x102c01c803d0036)))))) (q (q (q (q (q (w 0x160028127034e 0x6e087807b01b9 0xb4c16a81e508e1 0x11a4024c2fd023e) (w 0xe40bc813f0036 0x4b417c407b807a 0x65400580db01ba 0xf3c03d81a300a2)) (q (w 0x6dc0dc817906ea 0xe40d381c10786 0x102c01f83c5007a 0x141e58005002e) (w 0x12c008814c802f 0xc1423481c5009a 0x5a411182508023 0x4fc00783c50022))) (q (q (w 0x69c0db81b902f2 0x1400b81e70796 0x240f98050813b 0x5a4195846906ce) (w 0xf141ba83cf0446 0x5e404e823f007e 0xf2c0d381b70372 0x5e002801703ce)) (q (w 0x4fc22d806b022d 0xf401c81a70372 0x22c00b81270816 0x49c2058039007a) (w 0x6dc0dc8179002e 0xb9c1634017834e 0x54413582ac8117 0x2760b381e503a2)))) (q (q (q (w 0x402024c2c90091 0xb4c16a82bd031e 0x34e0c382448143 0x6e206ac16302c1) (w 0x5b2077c1b70206 0x124c1f14103846e 0x1be03782c6822f 0xff2097c45b06f9)) (q (w 0x1040184117822e 0x536110845e8063 0x10da0a7c2ed07c5 0x63411240418082) (w 0x58e0ce824882c3 0x10a002c08d0009 0x3cc00b4043819a 0x576012815c802f))) (q (q (w 0x59e084810f0659 0x11aa0cac10f0855 0x5e40dc416182c2 0x11ac0c68101039b) (w 0x79e20c81e1034e 0xecc0f381fb02c1 0x586093841903c2 0x3ae0b0801701d5)) (q (w 0xf54045805f0825 0x10640f68215024e 0x85424c408b81d6 0x22e075808b07a2) (w 0x116c02080530061 0x33406d81b90016 0x10618981a70086 0x3e007803f047d))))) (q (q (q (q (w 0x3c10a82e1022d 0x892029c005024e 0xdaa075c1e1039a 0x3ac06a83710082) (w 0x2f2020c1a703c2 0x43c18c82fb0112 0x33c1378131025a 0x6340c9819106ce)) (q (w 0x14406d833f01ba 0x2c000810103fa 0x6e405781790012 0x10640f08005034e) (w 0x226029823d0116 0xa4057c0c306e5 0x15402d80ab0622 0x2c22d8309061e))) (q (q (w 0x44403081bd01ba 0x6340e2803d0072 0x7840d381b9044a 0x7ec0458053047a) (w 0x1062014c4190112 0xa4029823d0082 0x95c03f40418116 0xbc41608315055a)) (q (w 0x15c08a80310592 0x3640dc800b021a 0x10c0668041084e 0x140d3808b0052) (w 0xa61e0841903c2 0x6e2018c005001d 0x1060d384690466 0x104122818706bd)))) (q (q (q (w 0x106420581c100d6 0xeca021c029034e 0x8d4037405381da 0x14a02ac2e7074a) (w 0x14e014840b006a 0xeca02bc19f02b9 0x10c02982d7002e 0x3ba00bc029065e)) (q (w 0x19c1cd40538016 0x57c00c802500a2 0x7040a581b90276 0x69c0df81b303be) (w 0x141e580290566 0x2bc01140258086 0xbf400d8303065a 0x14400581a305ea))) (q (q (w 0x44403080cf01ba 0x5400280550836 0x6dc0bc81ed0382 0x102c01c81a70372) (w 0xa400b802506ea 0xc5a00bc029065e 0xd7a011c00b021e 0x9603582430082)) (q (w 0x54200bc0170781 0x2e40438321069a 0xb54208818f04da 0x70400a80050246) (w 0xa600b840b034e 0x140d3813f0021 0x6e411f817902d2 0x5c11182210832))))))) (q (q (q (q (q (q (w 0x1841194041834e 0x5a408080110087 0x69c20c81b902f2 0x88c110821d000a) (w 0x11b40854011802e 0x2740fe841f0226 0x1241a783710606 0xafc16482f5014e)) (q (w 0x1260d381c1002a 0xd4076826507c9 0x5e4024813f0276 0x5c008840b0832) (w 0x6a202ac435000a 0x12409f805504c2 0x4409d840b000a 0x10d400b841902f2))) (q (q (w 0x156008840b0072 0x16e0d380e301dd 0xe402d800908b9 0x70400a843500aa) (w 0xa4008840b034e 0x15c1ca40298022 0x404021809880ab 0x10d420c804102f2)) (q (w 0x5c10e82210446 0x19c02a40418052 0xf54024800900a2 0x69c0e0813b0296) (w 0x10e0bc80390786 0x704012806b01a5 0x10c0db4025834e 0x1042058435004a)))) (q (q (q (w 0x140148017034e 0x4b406e40058062 0x68c07780510016 0x5e40d3807b0072) (w 0x5e40508029802a 0x106c01482f88063 0xa401280308053 0x1420581a70382)) (q (w 0x106400b8011086a 0x46033804e800b 0x9e200bc20b0499 0x6e2012c14b0516) (w 0x2e06d80ef0016 0xc014c1f50689 0xe00581b9036e 0x36a000c0010051))) (q (q (w 0x412005c0d90046 0x69c0dc81b7027e 0xa600e80508047 0xc61c5805301b9) (w 0xcbc10a81dd002d 0xbdc1fe820d075a 0xb6c08d8296802f 0x10e04a82748083)) (q (w 0xda2024c06905c9 0xf8a027c0dd066e 0x98c1dd405383ba 0x15e1d780558502) (w 0x16e0db848506d1 0x1a621a82330285 0xb1413a829502d9 0x1234166406f8512))))) (q (q (q (q (w 0x1fe24682ca80f7 0x1bc16581ed0831 0xec2037c1a700f6 0x1bc1dd8107087e) (w 0x4c08f813680df 0xe40dc813f05fa 0x12c0878109007a 0x10240d3843f00d6)) (q (w 0xb841ed840107f6 0x1be03782e905da 0x16a03dc107087d 0x100c203808784fa) (w 0x8ec0b64089834e 0xb2c10182110926 0xac2045c2e90586 0x22c090821303d6))) (q (q (w 0x6cc04482c30596 0x10c2045c23d05d2 0xba4045808901f6 0x22e0ee83fc8113) (w 0xad404582c300fd 0xba40378089034e 0x614011407f8762 0x8e035804b02da)) (q (w 0xeea044c27d0945 0xb2c14482c50046 0x8e1748455059a 0x69c1fb808707f1) (w 0xad401181dd05d2 0xec403f806f05d2 0x41c21f83ba8047 0x1e409940238046)))) (q (q (q (w 0x90c01e803903ea 0x95413e804b084a 0x8e01183b080f3 0x16e13e81a700b5) (w 0x20417e801308a1 0x43c084803d0072 0x4fc035843f0096 0x9f412a807704ba)) (q (w 0x2060f7849a80ff 0x1fe176807f07f5 0x101403f807b00b5 0x8c1ed840100de) (w 0xba423c402384c6 0x8e01183ae80b7 0x142021c2bb0085 0x6e2037c02100ce))) (q (q (w 0x600181b70002 0xd8a001c0f301d9 0x9f41b6407b84fa 0x46401980e080ff) (w 0x22e0c18022810f 0x7b4217847d0751 0xb7c17b82c30832 0x22c1e083b3044e)) (q (w 0xba40bb40958046 0x87403580430486 0x10a2021c05b07c6 0xf9408c82e906f6) (w 0x1e610e806b00f2 0x1ac03c84670749 0x10e10e804307ce 0x10c1f1805304fd)))))) (q (q (q (q (q (w 0x14e02d83b88087 0x22c021803f0646 0x8e1d78023012a 0x8c0e980f70765) (w 0x5e00b83dc8087 0x16e16f82f707f9 0xff419782150081 0x10c02d82f707aa)) (q (w 0xbac11380168083 0xec200bc0430082 0x5e00b804305de 0x5c020c0f903a5) (w 0x4200bc3bf0046 0x4b423140118042 0x63c12282cf05aa 0x69c10e844b030e))) (q (q (w 0x7d40f7834a8047 0x69c0e180150832 0x69c10e844b0046 0xb3c15280008087) (w 0x112c011826903a2 0x600281a7043a 0x8e1e2828107c9 0x15e00b80570009)) (q (w 0xef202dc3770781 0x1403cc3bb04f6 0x9ec1ec408b802e 0x16c045409587ae) (w 0x704234814c80b7 0x5e409f80b508de 0x6cc21a81b70276 0x10c045c2b3034e)))) (q (q (q (w 0x52c13b409984ce 0xf54050c44b013b 0x2841fb40ab834e 0x16c0d380ab0132) (w 0x99c0454099802e 0x26402d8017047a 0x10c1fc40998776 0x1404c809504f6)) (q (w 0xfda021c01700b6 0x25402183ff0002 0x5c02d80050132 0x16c13d808a8003) (w 0x411e8017000a 0xb1c10a82f88087 0x2c018805f025a 0x7b401e803900d2))) (q (q (w 0x10d40db823f02f2 0x15c04681a70086 0x16c0028099012a 0x98c00082ed002e) (w 0xd404e846e8003 0x1e402b80010006 0xeca000c017000a 0x402b808d001e)) (q (w 0x88c153400184c6 0x2e0c483ee800b 0x41df81890769 0xb3c01b8442801f) (w 0x1dc0274017881a 0x10e01c804a8063 0xc42027c03d0095 0x6e00d80dd00fa))))) (q (q (q (q (w 0xd4410281e30381 0xf40e14057869a 0x16e1a8805703c6 0x1a609c809301b9) (w 0xb34051828902d9 0xeea045c2cb058a 0x3b2046c3b106d2 0x3f40258093806a)) (q (w 0xf9204ac00f0566 0x51c05b802308a2 0x4240b38013026e 0xbf41e883c500d2) (w 0x144025801f0072 0x2541e283df08f6 0x1ac009c00f0002 0xbe060802e8047))) (q (q (w 0x81c0ec819f0109 0x24a034c3fd073e 0x21600782b301fa 0xfb2049c28106d1) (w 0x41da409585da 0x2760ec837e8133 0xa0c02a81470119 0x140e2405583d2)) (q (w 0x36415580d1082a 0xdd40348055020e 0x8c04c83b904ce 0x13400f802108f6) (w 0x252002c00f010a 0x10f406d400f8002 0x67c1258215082a 0x81c0ec81470726)))) (q (q (q (w 0x1400783b90042 0x134009805f0046 0x6942454005810a 0x92c10a822b0386) (w 0xe5410381d9033e 0x8400283d307aa 0x40118085009a 0x161d7801300be)) (q (w 0xe5c0a782070139 0x141ef83e300ce 0x4011801300be 0xdc0928194800b) (w 0xa8c0d6840d01b2 0x28415f81730556 0xc341f7400f843a 0x1ac0258035001e))) (q (q (w 0x4e00083d307da 0x22c010c20f0741 0x4d201bc1110047 0x11603081f9008a) (w 0x4c1d880370046 0x14405f81ca8027 0x1ac1dc40378272 0x4e0098107006e)) (q (w 0xee4035800f0781 0x1160888044801f 0x5a007c2e1001d 0x5cc05082a3035a) (w 0xf541ee806b043a 0x4c13382e1001e 0x113c13c400f800a 0x1034167811b0516))))))))) (q (q (q (q (q (q (q (w 0x4e10e80a10546 0xe9a00bc0230769 0x5a011c2070416 0x401b810705da) (w 0x400b4037808a 0xb441a183ee802f 0x3c408d82750516 0x93c14d827880ab)) (q (w 0x6410a814b013e 0xaac0268415038a 0x13401a8054809b 0x5c08380d9054a) (w 0xbb400080450046 0xec41ba803700be 0x972002c00f000a 0xabc0dd400f8012))) (q (q (w 0xeca00bc2890916 0x941924005800a 0x12c096840e8047 0xec401f80cd01ce) (w 0x8c22c4005800a 0x37405281388047 0xfc0114025821e 0x1ac09a4023843a)) (q (w 0x11601f831e806f 0xac2026c26300f1 0x26a02ac16d0362 0xb22033c47f06a2) (w 0x13c0b48497003a 0x5cc23f80510086 0xc2021c21d048a 0xc6140824303da)))) (q (q (q (w 0xc2027c0630741 0x40c16e403180d6 0x22404782ff0516 0x46c16c821f077a) (w 0xa0c14081350272 0xb0c1658107082e 0xeca031c06b02aa 0x90c10a80698926)) (q (w 0x18c0f6802100ca 0x8617b83af0782 0xc610e8031075d 0x125c2158113018d) (w 0x7c12d406386a6 0x96a00fc327014e 0xc9c0538075001e 0xf6412a82ad005a))) (q (q (w 0xe8401583d10026 0x112c0e18125002a 0xcf40d682bd071e 0x90c0b9835300ce) (w 0x87415f8001048a 0x11401883af0502 0x4e1dd802100d6 0x9140b9847f00c5)) (q (w 0xee2010c21d057e 0x127a009c1470026 0x9140b9811f06a6 0x4e406280c9026a) (w 0x2cc229402d843a 0xf3c2398021024a 0x4c03281bf05c2 0xa40b24021847a))))) (q (q (q (q (w 0x1ac0b3836105fa 0x70c01c838f024a 0xcc06f4029835a 0xe8c08380290786) (w 0x112c00a806b048a 0xf0a014c1ad0386 0xe8c014801b0056 0x112c00a838f024a)) (q (w 0xd4c19e81ad0386 0x840358173048a 0x11cc00083cf0682 0x6fc11e801305c2) (w 0xccc0ff401b879a 0x12a014c4af0043 0xd4c122403188d2 0x90403684968067))) (q (q (w 0x8600080210486 0x59c095828d00ad 0x90c0928281005a 0xc40b4402d848a) (w 0xe040a082588063 0x7040e38469068e 0x7c42528031030e 0xa040b98243048a)) (q (w 0x8741e0406380ca 0x4170806300cb 0x18e00d823d0026 0x2409740218042) (w 0x101c03d807f00a2 0x35c21f810f000a 0xae01583dc8013 0x172004c3ad0012)))) (q (q (q (w 0x7c156825500b6 0xe3c0e8802f005a 0xfc01c8009057e 0x18c140824303ca) (w 0x6b40e081c3002a 0x4c170802108ca 0x7e035801b047a 0x71c01e80390011)) (q (w 0x6c1228353030e 0x8f400982e100c6 0x5ca004c06b003e 0xc2004c00900d6) (w 0x1dc015401f894a 0x5d40b8825e8043 0x7c0108029048e 0x86c10b83ad00d6))) (q (q (w 0x41708009043a 0x6c140823d0026 0x874019400980c6 0x2600483ba8027) (w 0x103416780bb051d 0x541a5401b8546 0x2200ac1c10386 0xb840344009828e)) (q (w 0x860798086803f 0x152014c2f70765 0x41c01b811b043e 0xb0c17081550122) (w 0x3a015c24303da 0x3a2007c05100fa 0xb241a383810282 0xeea007c255001e)))))) (q (q (q (q (q (w 0xe401e800f028e 0x412281730096 0x494147400f8762 0xcf4016c38f03a2) (w 0x4c02d8043070e 0x5cc007802b080e 0x1400082450486 0x85417b801e801f)) (q (w 0x194007401f801e 0xd4001400f803e 0x2400780290096 0xb400a400380d6) (w 0xf402b83870036 0xd04025824502e6 0xa007c013043a 0x14001c26300f2))) (q (q (w 0x13c00783c08027 0xddc13380130042 0xe00480290006 0x142004c06100a1) (w 0x81c00b400f80be 0xc1dc401383b2 0x4c11583908007 0xe00182ed040e)) (q (w 0x262009c20102c5 0x72200ac3b70006 0x5e11681d502a6 0x4a00dc1d5032d) (w 0x111c0e740138452 0x8bc171401b8036 0x144006813c803f 0xf02006c1b50096)))) (q (q (q (w 0x7e08d8123003e 0x861f0800107bd 0xeda014c0070791 0x6bc158402b8952) (w 0x1141d9402d8586 0xc60cf8460805f 0xce12a82710355 0xde12a827d0315)) (q (w 0x114a01cc07304a5 0x7640a2403d817e 0xc603880308087 0x12b2027c0f50571) (w 0xbb421c405584f6 0x3604b800c80af 0x11d40ed81d70041 0x16e0ee83f08043))) (q (q (w 0xeda003c0070761 0xad423b81d7000a 0xfd2010c2e90042 0x82c01c405d8002) (w 0x2c11c805c8073 0x48c02ec3770017 0x1041d8405f8042 0xa4c01e829e8083)) (q (w 0x8c005403d80a6 0x441cc81a1007a 0x75c1f5803f00be 0x1040298021078e) (w 0x2e23a81db08ea 0x11d41d881d70051 0x74c07c826300a6 0x2e00583b10002))))) (q (q (q (q (w 0x2c06b800500b5 0x108c058844c8023 0xa1c220843b0076 0x10b41b2806b0246) (w 0xfcc01080cd04ce 0x98c00580d7000a 0x11d402e81d70022 0x2e06b80fc800b)) (q (w 0x10a008c04f0761 0x6bc00b8157035e 0x3941548272802f 0x8c402b40218106) (w 0xa614c829c8047 0x1a018c2090061 0x7541dc803b86ba 0xee201ec3bb037e))) (q (q (w 0x6840ce83930092 0xe400483a0807f 0x6401383b905da 0xec01e803f02b6) (w 0x261d781bf0776 0x3e176800f0331 0x7c004814b0041 0x6fc1de803b0772)) (q (w 0x8e41df83bb0502 0x8c0a44009875e 0xec1dc8017033a 0xebc1dd8009007a) (w 0x2613184a9037e 0xbb402b822f0051 0x6040ce81d502d6 0x6fc01580170292)))) (q (q (q (w 0x7e11c83be802f 0xefa00bc263002d 0x861db80030312 0x5c1db8099002e) (w 0xa7420e8298802f 0x5ac0cd82e9000a 0x8e0a4818102fe 0x126a013c07b000d)) (q (w 0x2b412a806b0316 0x1e408e8059095a 0xeec09d802b077a 0x8c1df814902de) (w 0x2641da80170772 0x86415f82fa8047 0xa6142849b06f2 0xa40ba817d048d))) (q (q (w 0x2b403580330316 0xef412a805500b2 0xb41e083bb0276 0x5c1dc83b70046) (w 0xac02640298056 0xac03c40298052 0xedc014801e805b 0xe0118003003f)) (q (w 0x1141d9807b0021 0x76c21083bd0782 0x4ec00183bf000a 0x5c1dc80230776) (w 0xcd41e04005803e 0x4600183bf0046 0xee40ed8449005d 0x141d7801f002e))))))) (q (q (q (w 0x4400183bf0046 0x2c023400384c6 0x1c00482390766 0xebc0df81290772) (w 0x16010800304c2 0x6c009803102d9 0x1bc1c982ed03aa 0x940bd80808013)) (q (w 0x9c00680370126 0x241dc806b000e 0xac11c83bd077e 0x141da8001076e) (w 0xc13083bb075e 0x3c41c683b2800b 0x46c07f801d0652 0x4e422983930152))) (q (q (w 0x6404f80bf0196 0x1ac0258051006a 0x1e12a806b0066 0x640a9800f02d9) (w 0x674185801302b2 0x1c1dc82ed03aa 0x8e41de83bf005a 0xc13083bb0056)) (w 0x14a001c005037e 0xecc19a83c1008a 0x41df83b5056e 0x1400183b7002a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1864711 : (runProg 5 (evenMask 217) (s1864711,get4 s1864711 0) p1864711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h12 h28 h32 h44 h58 h59 h62 h64 h76 h79 h81 h100 h116 h120 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u15 := (R u79 Z724 79)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u126 := (R u81 (R Z4014 u62 62) 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1864711 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z2358 126),Z4145,(R u1 Z3 1)⟩,⟨Z943,Z2662,Z943,Z943⟩,⟨(R u21 Z1452 21),Z3328,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u101 Z1937 101),Z3817,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u12 Z158 12),Z2394,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u21 Z1044 21),(R u57 Z2923 57),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u32 Z1558 32),Z3505,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u120 (R u100 Z2056 100) 120),(R u81 Z3942 81),(R u120 (R u100 Z2056 100) 120),(R u120 (R u100 Z2056 100) 120)⟩⟩,⟨⟨Z528,(R (R (R Z2456 u44 44) u64 64) u176 176),Z528,Z528⟩,⟨(R u32 Z1187 32),(R (R Z3129 u53 53) u62 62),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z1734 u33 33) u36 36),Z3632,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨(R (R (R Z2191 u44 44) u59 59) u171 171),(R u81 Z4016 81),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z2191 u44 44) u59 59) u171 171)⟩⟩,⟨⟨(R u32 (R u12 Z789 12) 32),(R (R (R Z2588 u113 113) u116 116) u122 122),(R u32 (R u12 Z789 12) 32),(R u32 (R u12 Z789 12) 32)⟩,⟨(R (R Z1340 u82 82) u122 122),(R u126 (R u120 Z3292 120) 126),(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨(R (R u100 Z1870 100) u116 116),Z3692,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u37 Z2278 37),Z4055,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z2369 126),Z4166,(R u1 Z39 1)⟩,⟨(R Z960 u17 17),(R u126 (R u120 Z2793 120) 126),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u32 Z1501 32),Z3375,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u37 Z1960 37),Z3825,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R Z270 u5 5),Z2409,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u21 Z1081 21),(R u57 Z2927 57),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u79 Z1598 79),Z3521,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u57 Z2070 57),Z3952,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R u12 Z570 12),Z2482,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u32 Z1199 32),(R u126 (R Z3206 u122 122) 126),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R Z1763 u66 66) u97 97),Z3644,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R Z2217 u123 123),Z4024,(R Z2217 u123 123),(R Z2217 u123 123)⟩⟩,⟨⟨(R u12 Z795 12),Z2600,(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u126 (R u120 Z3301 120) 126),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3743,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨(R u37 Z2291 37),Z4064,(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u126 Z2375 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z995,(R (R Z2830 u53 53) u56 56),Z995,Z995⟩,⟨(R u32 Z1512 32),Z3446,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u37 Z1972 37),Z3872,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R (R Z429 u10 10) u137 137),(R u79 Z2415 79),(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,⟨(R u21 Z1130 21),(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u32 Z1620 32),Z3557,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 Z2096 121),(R u81 Z3984 81),(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R (R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44) u140 140),Z2486,(R (R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44) u140 140),(R (R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1245 57),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z1788 u33 33) u36 36),Z3661,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2250,Z4034,Z2250,Z2250⟩⟩,⟨⟨(R u79 Z812 79),(R (R Z2616 u59 59) u179 179),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R (R (R Z1393 u83 83) u89 89) u123 123),Z3317,(R (R (R Z1393 u83 83) u89 89) u123 123),(R (R (R Z1393 u83 83) u89 89) u123 123)⟩,⟨(R u37 Z1906 37),Z3749,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2333,Z4124,Z2333,Z2333⟩⟩⟩,⟨⟨⟨Z141,Z2385,Z141,Z141⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2858 u87 87) u117 117),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u126 Z1545 126),Z3498,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u100 Z2048 100),Z3907,(R u100 Z2048 100),(R u100 Z2048 100)⟩⟩,⟨⟨(R u12 Z516 12),(R u79 Z2427 79),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u21 Z1142 21),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z3603,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160)⟩,⟨(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u81 Z4000 81),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170)⟩⟩,⟨⟨Z691,(R (R Z2562 u58 58) u178 178),Z691,Z691⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R Z3259 u123 123),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R (R u100 Z1865 100) u116 116),Z3668,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u100 Z2260 100),Z4043,(R u100 Z2260 100),(R u100 Z2260 100)⟩⟩,⟨⟨Z899,(R (R (R Z2645 u83 83) u116 116) u123 123),Z899,Z899⟩,⟨Z1435,Z3322,Z1435,Z1435⟩,⟨(R u37 Z1910 37),Z3810,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2344,Z4134,Z2344,Z2344⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z2365 126),Z4147,(R u1 Z5 1)⟩,⟨Z945,Z2753,Z945,Z945⟩,⟨(R u21 Z1458 21),Z3352,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u101 Z1939 101),Z3820,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R Z164 u36 36),Z2399,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2924 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u32 Z1560 32),Z3506,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u120 Z2057 120),Z3943,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨Z532,(R (R (R Z2458 u44 44) u64 64) u176 176),Z532,Z532⟩,⟨(R u32 Z1190 32),(R u126 (R u121 Z3132 121) 126),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z1735 u33 33) u36 36),Z3633,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨(R (R (R Z2193 u44 44) u59 59) u171 171),Z4017,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z2193 u44 44) u59 59) u171 171)⟩⟩,⟨⟨(R u12 Z790 12),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),(R u12 Z790 12),(R u12 Z790 12)⟩,⟨Z1358,(R u126 Z3293 126),Z1358,Z1358⟩,⟨(R u37 Z1873 37),Z3694,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u37 Z2281 37),Z4056,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 Z2371 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z962 u17 17),Z2806,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u32 Z1503 32),Z3380,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u37 Z1961 37),Z3854,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R u1 Z417 1),(R u79 Z2412 79),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 Z1082 21),(R u57 Z2928 57),(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R u32 Z1608 32),Z3522,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 Z2074 57),Z3954,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R (R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44) u140 140),Z2483,(R (R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44) u140 140),(R (R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44) u140 140)⟩,⟨(R u120 Z1227 120),(R u126 (R Z3207 u122 122) 126),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1765,Z3645,Z1765,Z1765⟩,⟨(R Z2219 u123 123),Z4025,(R Z2219 u123 123),(R Z2219 u123 123)⟩⟩,⟨⟨(R u32 (R u12 Z796 12) 32),Z2606,(R u32 (R u12 Z796 12) 32),(R u32 (R u12 Z796 12) 32)⟩,⟨(R (R (R Z1389 u83 83) u89 89) u123 123),(R u126 Z3302 126),(R (R (R Z1389 u83 83) u89 89) u123 123),(R (R (R Z1389 u83 83) u89 89) u123 123)⟩,⟨(R u101 Z1889 101),Z3745,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2307 101),Z4114,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2377,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1001,(R u120 Z2837 120),Z1001,Z1001⟩,⟨(R u32 Z1514 32),Z3449,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u37 Z1973 37),(R u81 Z3899 81),(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩,⟨⟨Z504,(R u79 Z2417 79),Z504,Z504⟩,⟨(R u21 Z1131 21),Z3052,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3560,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩,⟨Z2117,(R u81 Z3986 81),Z2117,Z2117⟩⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z2487,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,⟨(R u57 Z1251 57),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u100 Z1796 100),Z3663,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2251 100),Z4039,(R u100 Z2251 100),(R u100 Z2251 100)⟩⟩,⟨⟨Z818,(R (R Z2618 u59 59) u179 179),Z818,Z818⟩,⟨Z1422,Z3318,Z1422,Z1422⟩,⟨(R u37 Z1907 37),Z3750,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2336,Z4125,Z2336,Z2336⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z2387,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 Z2895 120),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1553,Z3500,Z1553,Z1553⟩,⟨(R u120 (R u100 Z2049 100) 120),Z3909,(R u120 (R u100 Z2049 100) 120),(R u120 (R u100 Z2049 100) 120)⟩⟩,⟨⟨(R u12 Z520 12),(R u79 Z2428 79),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u21 Z1144 21),Z3105,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1712,Z3608,Z1712,Z1712⟩,⟨(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u81 Z4002 81),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170)⟩⟩,⟨⟨(R (R Z692 u10 10) u142 142),(R (R Z2563 u58 58) u178 178),(R (R Z692 u10 10) u142 142),(R (R Z692 u10 10) u142 142)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z3260 u123 123),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R u100 Z1866 100),Z3670,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 Z2263 100),Z4047,(R u100 Z2263 100),(R u100 Z2263 100)⟩⟩,⟨⟨Z901,Z2649,Z901,Z901⟩,⟨(R (R Z1441 u76 76) u96 96),Z3323,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u37 Z1911 37),Z3811,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2347,Z4138,Z2347,Z2347⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2366,Z4151,(R u1 Z9 1)⟩,⟨Z946,(R (R (R Z2777 u53 53) u56 56) u62 62),Z946,Z946⟩,⟨(R u21 Z1461 21),Z3359,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z1958,Z3823,Z1958,Z1958⟩⟩,⟨⟨(R u100 Z186 100),(R Z2406 u15 15),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u21 Z1077 21),(R u57 Z2925 57),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u32 Z1562 32),Z3517,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2064,Z3945,Z2064,Z2064⟩⟩,⟨⟨(R Z538 u15 15),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u32 Z1193 32),(R u126 (R u121 Z3137 121) 126),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u100 Z1749 100),Z3635,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2194 u44 44) u59 59) u171 171),Z4018,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z2194 u44 44) u59 59) u171 171)⟩⟩,⟨⟨(R u32 Z793 32),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z3296,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1875 37),Z3696,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u37 Z2284 37),Z4057,(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 Z2372 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z989,Z2823,Z989,Z989⟩,⟨Z1506,Z3427,Z1506,Z1506⟩,⟨(R u37 Z1969 37),Z3866,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u1 Z420 1),Z2413,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u21 Z1083 21),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u32 Z1609 32),Z3524,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u57 Z2076 57),Z3960,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨(R (R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44) u140 140),Z2484,(R (R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44) u140 140),(R (R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1239 57),(R u126 (R Z3210 u122 122) 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1782,Z3649,Z1782,Z1782⟩,⟨(R Z2220 u123 123),Z4026,(R Z2220 u123 123),(R Z2220 u123 123)⟩⟩,⟨⟨(R u32 Z797 32),Z2613,(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R (R (R Z1391 u83 83) u89 89) u123 123),(R u126 (R u120 Z3304 120) 126),(R (R (R Z1391 u83 83) u89 89) u123 123),(R (R (R Z1391 u83 83) u89 89) u123 123)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3746,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨Z2329,Z4115,Z2329,Z2329⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2382,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1008,(R u120 Z2838 120),Z1008,Z1008⟩,⟨Z1517,Z3488,Z1517,Z1517⟩,⟨(R (R Z2034 u36 36) u56 56),Z3901,(R (R Z2034 u36 36) u56 56),(R (R Z2034 u36 36) u56 56)⟩⟩,⟨⟨Z512,(R u79 Z2418 79),Z512,Z512⟩,⟨(R u21 Z1133 21),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z3598,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160)⟩,⟨(R (R (R Z2138 u44 44) u58 58) u170 170),(R u81 Z3996 81),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R u57 Z2490 57),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,⟨(R Z1256 u17 17),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u100 Z1797 100),Z3665,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2254 100),Z4041,(R u100 Z2254 100),(R u100 Z2254 100)⟩⟩,⟨⟨Z896,(R (R (R (R Z2642 u83 83) u113 113) u116 116) u123 123),Z896,Z896⟩,⟨Z1424,Z3319,Z1424,Z1424⟩,⟨(R u37 Z1908 37),Z3752,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2340,Z4132,Z2340,Z2340⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z2388,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u120 (R Z2906 u116 116) 120),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u32 Z1554 32),Z3501,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u120 (R u100 Z2054 100) 120),Z3911,(R u120 (R u100 Z2054 100) 120),(R u120 (R u100 Z2054 100) 120)⟩⟩,⟨⟨(R u12 Z521 12),Z2435,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R Z1154 u151 151),(R u57 Z3117 57),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1729,Z3610,Z1729,Z1729⟩,⟨(R Z2164 u122 122),(R u81 Z4004 81),(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩,⟨⟨(R (R Z693 u10 10) u142 142),(R (R Z2565 u58 58) u178 178),(R (R Z693 u10 10) u142 142),(R (R Z693 u10 10) u142 142)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R Z3262 u123 123),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R (R u100 Z1867 100) u116 116),Z3690,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u100 Z2266 100),Z4049,(R u100 Z2266 100),(R u100 Z2266 100)⟩⟩,⟨⟨Z903,Z2651,Z903,Z903⟩,⟨(R (R Z1446 u76 76) u96 96),Z3325,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R u37 Z1913 37),Z3813,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2353 u62 62),Z4140,(R Z2353 u62 62),(R Z2353 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u126 Z2367 126),Z4153,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z959 u17 17),(R u126 (R u120 Z2790 120) 126),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1500,Z3372,Z1500,Z1500⟩,⟨(R u37 Z1959 37),Z3824,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),(R Z2408 u15 15),(R (R (R Z188 u66 66) u67 67) u76 76),(R (R (R Z188 u66 66) u67 67) u76 76)⟩,⟨(R u21 Z1080 21),(R u57 Z2926 57),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R Z1579 u15 15),Z3519,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u57 Z2067 57),Z3950,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1196 32),(R u126 (R Z3205 u122 122) 126),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u100 Z1752 100),Z3641,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2195 u44 44) u59 59) u171 171),Z4023,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z2195 u44 44) u59 59) u171 171)⟩⟩,⟨⟨(R u32 (R u12 Z794 12) 32),Z2594,(R u32 (R u12 Z794 12) 32),(R u32 (R u12 Z794 12) 32)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u120 Z3298 120),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1879 37),Z3742,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2287 37),Z4058,(R u37 Z2287 37),(R u37 Z2287 37)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 Z2374 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,(R (R Z2829 u53 53) u56 56),Z990,Z990⟩,⟨(R u32 Z1511 32),Z3445,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u37 Z1970 37),Z3868,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R u1 Z421 1),Z2414,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u21 Z1085 21),(R u121 Z2940 121),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u32 Z1614 32),Z3525,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2093 121),(R u81 Z3982 81),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2485,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1242 57),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1785,Z3651,Z1785,Z1785⟩,⟨(R Z2221 u123 123),Z4033,(R Z2221 u123 123),(R Z2221 u123 123)⟩⟩,⟨⟨(R u79 Z807 79),(R (R Z2615 u59 59) u179 179),(R u79 Z807 79),(R u79 Z807 79)⟩,⟨(R (R Z1392 u83 83) u123 123),(R u120 Z3307 120),(R (R Z1392 u83 83) u123 123),(R (R Z1392 u83 83) u123 123)⟩,⟨Z1905,Z3747,Z1905,Z1905⟩,⟨Z2330,Z4123,Z2330,Z2330⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2383,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u120 Z2840 120),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R Z1525 u62 62),Z3495,(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u120 Z2045 120),Z3902,(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩,⟨⟨(R u12 Z515 12),(R u79 Z2424 79),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u21 Z1140 21),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z3602,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160)⟩,⟨(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u81 Z3998 81),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170)⟩⟩,⟨⟨Z681,Z2551,Z681,Z681⟩,⟨Z1288,(R Z3258 u123 123),Z1288,Z1288⟩,⟨(R u100 Z1799 100),Z3666,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2257 100),Z4042,(R u100 Z2257 100),(R u100 Z2257 100)⟩⟩,⟨⟨Z898,(R (R (R (R Z2644 u83 83) u113 113) u116 116) u123 123),Z898,Z898⟩,⟨Z1429,Z3321,Z1429,Z1429⟩,⟨(R u37 Z1909 37),Z3756,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2342,Z4133,Z2342,Z2342⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z2390,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R u120 (R Z2910 u116 116) 120),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R u32 Z1557 32),Z3503,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u100 Z2055 100),Z3917,(R u100 Z2055 100),(R u100 Z2055 100)⟩⟩,⟨⟨(R u12 Z522 12),Z2439,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1182,(R u57 Z3118 57),Z1182,Z1182⟩,⟨Z1732,Z3613,Z1732,Z1732⟩,⟨Z2170,(R u81 Z4012 81),Z2170,Z2170⟩⟩,⟨⟨Z777,(R (R Z2567 u58 58) u178 178),Z777,Z777⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R u126 Z3291 126),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R (R u100 Z1868 100) u116 116),Z3691,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2272 u76 76),Z4054,(R Z2272 u76 76),(R Z2272 u76 76)⟩⟩,⟨⟨(R Z906 u17 17),Z2656,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u21 Z1449 21),Z3327,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z1936 101),Z3816,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2354 u62 62),Z4141,(R Z2354 u62 62),(R Z2354 u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1864711 ok1864711)
