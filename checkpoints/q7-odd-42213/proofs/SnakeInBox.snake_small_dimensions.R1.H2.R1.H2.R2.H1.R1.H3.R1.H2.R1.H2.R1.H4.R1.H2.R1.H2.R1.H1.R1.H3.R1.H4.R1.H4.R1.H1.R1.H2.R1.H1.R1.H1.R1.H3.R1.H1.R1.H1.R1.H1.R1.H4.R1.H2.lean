import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2690190 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315267629) (lf 972894631594852500) (lf 3178813)) (node (lf 110511187370117) (lf 12282388627) (lf 53332555735073) (lf 123156577386536)) (node (lf 12282175639) (lf 35738154827808) (lf 7584194605) (lf 12282175639)) (node (lf 55528894275589) (lf 1786062) (lf 16980599003) (lf 55528894275589))) (node (node (lf 10000375941) (lf 401455) (lf 9076770979996205891734) (lf 3252619)) (node (lf 113811198713999) (lf 3691405335) (lf 15436906723) (lf 117659958689846)) (node (lf 17593863946248) (lf 6778691653) (lf 132507191861423) (lf 17593863946248)) (node (lf 30239321546759) (lf 14966972559) (lf 1139548160517701820) (lf 30239321546759))) (node (node (lf 11208302727) (lf 62126769446957) (lf 14967087323) (lf 138548129792016)) (node (lf 1204243) (lf 1548349) (lf 56631493189671) (lf 123158724870216)) (node (lf 10805797015) (lf 1468229559387742214) (lf 141303419314385) (lf 10805797015)) (node (lf 819750800968704134) (lf 123709085573265) (lf 3195139) (lf 819750800968704134))) (node (node (lf 40133852209157) (lf 106114751766673) (lf 123160135155924) (lf 1490998)) (node (lf 810731505810817156) (lf 139100905971885) (lf 132506789404841) (lf 125359358771296)) (node (lf 12953329817) (lf 44535120453641) (lf 2023635) (lf 12953329817)) (node (lf 128104447385737) (lf 14698586323) (lf 3293473) (lf 128104447385737)))) (node (node (node (lf 1106053) (lf 11879686309) (lf 52232641470535) (lf 3277119)) (node (lf 110512261177481) (lf 4026966066) (lf 53332488618016) (lf 138549740404776)) (node (lf 118209782161559) (lf 140750441906352) (lf 132507057823917) (lf 118209782161559)) (node (lf 125905692598437) (lf 761925) (lf 2072701) (lf 125905692598437))) (node (node (lf 13221666949) (lf 11879702695) (lf 119311441764553) (lf 1179664)) (node (lf 13892968591) (lf 100617260679318) (lf 59380406698020) (lf 131953610063926)) (node (lf 119307280507017) (lf 125907571875973) (lf 131407076245678) (lf 119307280507017)) (node (lf 10846928735012546469894) (lf 7583965257) (lf 909407) (lf 10846928735012546469894))) (node (node (lf 13355835527) (lf 62126769446929) (lf 14698569883) (lf 100065759117336)) (node (lf 12013707411) (lf 68723839311925) (lf 56631426072614) (lf 138551887888456)) (node (lf 999887088542466190) (lf 127008023060679) (lf 9445818464107209818288) (lf 999887088542466190)) (node (lf 26940786663461) (lf 132505178546321) (lf 3293443) (lf 26940786663461))) (node (node (lf 40134926016521) (lf 132504104607913) (lf 192420978090070) (lf 1753174)) (node (lf 47830433718291) (lf 532539) (lf 128108474212521) (lf 126459138850916)) (node (lf 15101075617) (lf 43985364615176) (lf 2056371) (lf 15101075617)) (node (lf 1044928033423917192) (lf 1744981) (lf 3162407) (lf 1044928033423917192)))) (node (node (node (lf 1089541) (lf 12684992677) (lf 51682885648406) (lf 3277139)) (node (lf 7379454313395251101828) (lf 103915996881045) (lf 9445746397716005191840) (lf 116560312827956)) (node (lf 12282159239) (lf 1153027620096835744) (lf 138554573168812) (lf 12282159239)) (node (lf 125906229502117) (lf 14027448519) (lf 68726725247036) (lf 125906229502117))) (node (node (lf 1543577607) (lf 16040452239) (lf 119311441666201) (lf 105562780467216)) (node (lf 2951623176328392572936) (lf 135252212498582) (lf 130307766132901) (lf 117660629778496)) (node (lf 972865490711134356) (lf 125358554259588) (lf 508967238280806448) (lf 972865490711134356)) (node (lf 96218610196615) (lf 62128917192777) (lf 141304224555201) (lf 96218610196615))) (node (node (lf 7305658333200028598407) (lf 97318524493969) (lf 6510321749) (lf 117657945423896)) (node (lf 7748434236364146507923) (lf 11658900736126696767532) (lf 8781695141208057757862) (lf 126458065109076)) (node (lf 1318945) (lf 118211393151111) (lf 1007699) (lf 1318945)) (node (lf 26391030841380) (lf 1080978823360086160) (lf 3178761) (lf 26391030841380))) (node (node (lf 92918464454791) (lf 3691421747) (lf 15101321431) (lf 1966192)) (node (lf 47832446984211) (lf 483383) (lf 1080992019110232232) (lf 138553901154406)) (node (lf 1351717) (lf 128106595147913) (lf 1126035161941164210) (lf 1351717)) (node (lf 163831125229612) (lf 6174711876) (lf 3162411) (lf 163831125229612)))) (node (node (node (lf 9463472261) (lf 15906349229) (lf 135804653084887) (lf 3342691)) (node (lf 9731956871) (lf 846776247694688404) (lf 1859683) (lf 131953475846196)) (node (lf 1253401) (lf 4899512325) (lf 7449927727) (lf 1253401)) (node (lf 1026915284316102788) (lf 14966972615) (lf 139104127525053) (lf 1026915284316102788))) (node (node (lf 4764917767) (lf 62125695688745) (lf 123709622395033) (lf 123154966773776)) (node (lf 7674638247921714299016) (lf 12685107355) (lf 1044961022799544484) (lf 131954281152576)) (node (lf 12550627475) (lf 56629748359175) (lf 132507192107217) (lf 12550627475)) (node (lf 127004935774343) (lf 123709085573321) (lf 141304157438144) (lf 127004935774343))) (node (node (lf 40134925950983) (lf 132503030849681) (lf 123709890978005) (lf 131951596797976)) (node (lf 99516071190661) (lf 139100906021045) (lf 132506789404901) (lf 125358687682646)) (node (lf 53330676293649) (lf 1035941177416278150) (lf 679987) (lf 53330676293649)) (node (lf 97318121824421) (lf 5704933395) (lf 3293463) (lf 97318121824421))) (node (node (lf 110512261111943) (lf 12282405043) (lf 1843297) (lf 105564391079976)) (node (lf 10268893331) (lf 4362575921) (lf 7584194661) (lf 10268893331)) (node (lf 55528894308389) (lf 8560262138234951729288) (lf 2056315) (lf 55528894308389)) (node (lf 12483674284) (lf 119311307415701) (lf 3309867) (lf 12483674284))))) (node (node (node (node (lf 155653) (lf 4094009381) (lf 990909030104334484) (lf 3244349)) (node (lf 110512261111941) (lf 12550824083) (lf 53332622934096) (lf 125355600674856)) (node (lf 14429659287) (lf 106115557105825) (lf 8389501029) (lf 14429659287)) (node (lf 10773348923201055662084) (lf 663621) (lf 16980598971) (lf 10773348923201055662084))) (node (node (lf 11074117765) (lf 385063) (lf 9076798002144061472918) (lf 3187075)) (node (lf 11745222791) (lf 3691307031) (lf 1876069) (lf 123157516910646)) (node (lf 2147688456) (lf 55531042021381) (lf 131407143362735) (lf 2147688456)) (node (lf 56628540153895) (lf 16040714383) (lf 1153060608667254972) (lf 56628540153895))) (node (node (lf 13355786375) (lf 35737416572945) (lf 16846135515) (lf 1245208)) (node (lf 5570224147) (lf 35738222026805) (lf 61029808136231) (lf 125357748158536)) (node (lf 10805797007) (lf 118211393167559) (lf 9445818464107210014928) (lf 10805797007)) (node (lf 1035923583082487942) (lf 132505178595473) (lf 3227907) (lf 1035923583082487942))) (node (node (lf 40134925950981) (lf 132504104607917) (lf 138553499295962) (lf 1572928)) (node (lf 954862087049461892) (lf 864795044787683500) (lf 128108608430249) (lf 126458870415456)) (node (lf 15100813465) (lf 43985364631620) (lf 2023603) (lf 15100813465)) (node (lf 792726454291169416) (lf 14295916691) (lf 3178789) (lf 792726454291169416)))) (node (node (node (lf 1204357) (lf 12685025453) (lf 47834326425623) (lf 3293511)) (node (lf 110512261243017) (lf 3557179428) (lf 141302345474209) (lf 100067638165556)) (node (lf 12282159251) (lf 140750441906336) (lf 139104396091565) (lf 12282159251)) (node (lf 99517145063557) (lf 892997) (lf 68727664902236) (lf 99517145063557))) (node (node (lf 13221798021) (lf 16040468655) (lf 119311441764505) (lf 92368640737296)) (node (lf 927837190414786694) (lf 135252212596902) (lf 55531914428452) (lf 138550679928886)) (node (lf 119307280490633) (lf 125908377182341) (lf 1974385) (lf 119307280490633)) (node (lf 10847144907794660253702) (lf 5436416017) (lf 8188182622) (lf 10847144907794660253702))) (node (node (lf 11208417415) (lf 91880723694654925561987088) (lf 16846119067) (lf 105563317338136)) (node (lf 10403111059) (lf 68723839311917) (lf 60480052314150) (lf 117661971955796)) (node (lf 122056529363094) (lf 118210990497927) (lf 9445818464106941382832) (lf 122056529363094)) (node (lf 22542605918217) (lf 132506252353681) (lf 3318163) (lf 22542605918217))) (node (node (lf 40134926082057) (lf 132503030800529) (lf 123710025195735) (lf 1835104)) (node (lf 30238247673863) (lf 4362526767) (lf 132506789159081) (lf 131956697071716)) (node (lf 106113677861009) (lf 114912455614661) (lf 1859795) (lf 106113677861009)) (node (lf 1044931881915957384) (lf 50583239802948) (lf 3211559) (lf 1044931881915957384)))) (node (node (node (lf 2483101701) (lf 11611185293) (lf 47834259308566) (lf 3318163)) (node (lf 95117487743109) (lf 103366241173668) (lf 9445746397716005126304) (lf 123157382692916)) (node (lf 14429642887) (lf 1613893) (lf 1957999) (lf 14429642887)) (node (lf 125905692565637) (lf 14966989007) (lf 141304224768189) (lf 125905692565637))) (node (node (lf 2617319431) (lf 1071953480082833550) (lf 123709622493385) (lf 109960827043856)) (node (lf 114910844690577) (lf 1107986125593821334) (lf 130307497435301) (lf 123158187999296)) (node (lf 972861642219094152) (lf 1630279) (lf 62129789599792) (lf 972861642219094152)) (node (lf 127005338443943) (lf 53331750363153) (lf 141303419248833) (lf 127005338443943))) (node (node (lf 1122313) (lf 132503030849705) (lf 68725987057749) (lf 123155503644696)) (node (lf 99516071190675) (lf 11658900734477227950124) (lf 9076843046387410583718) (lf 131955623329876)) (node (lf 35736342700049) (lf 127007486173319) (lf 1007667) (lf 35736342700049)) (node (lf 22542538801160) (lf 1080987069898670224) (lf 3293449) (lf 22542538801160))) (node (node (lf 110510650499207) (lf 3959857203) (lf 15101321423) (lf 2064508)) (node (lf 47832446984199) (lf 450607) (lf 1080992018976014504) (lf 138554572243056)) (node (lf 29140078370853) (lf 8560262142083443769540) (lf 16577781975) (lf 29140078370853)) (node (lf 1433773) (lf 121510599237843) (lf 3195179) (lf 1433773)))) (node (node (node (lf 10000343173) (lf 15906218125) (lf 9076798002144061571270) (lf 3244399)) (node (lf 113809185431687) (lf 103366241058964) (lf 6913040483) (lf 105565330604086)) (node (lf 18143619768329) (lf 55531042054213) (lf 1648379043718676526) (lf 18143619768329)) (node (lf 1368103) (lf 16040714439) (lf 1153060609606910172) (lf 1368103))) (node (node (lf 4765048839) (lf 62126769446959) (lf 1008925627905638600) (lf 125353990062096)) (node (lf 7674638256168252850316) (lf 12550824091) (lf 1062975421309026468) (lf 138551351017536)) (node (lf 14698111123) (lf 56630687883271) (lf 132507191877809) (lf 14698111123)) (node (lf 127005875364007) (lf 132505178595529) (lf 141303352131776) (lf 127005875364007))) (node (node (lf 13745036271621) (lf 106114751766697) (lf 139103322218715) (lf 138548666662936)) (node (lf 117108257235077) (lf 106115557138605) (lf 128108608659657) (lf 126458199326806)) (node (lf 1297071879269580816) (lf 1035945575865442438) (lf 67076786634802) (lf 1297071879269580816)) (node (lf 92919941079177) (lf 5839151123) (lf 3178785) (lf 92919941079177))) (node (node (lf 84122371432581) (lf 12550840499) (lf 53332690051153) (lf 109962437656616)) (node (lf 100615582834835) (lf 4362575905) (lf 62129722662957) (lf 100615582834835)) (node (lf 55528088969221) (lf 8560262142083443769480) (lf 1024123) (lf 55528088969221)) (node (lf 1417261) (lf 121510330671253) (lf 3326251) (lf 1417261))))) (node (node (node (node (lf 155655) (lf 7315234853) (lf 990910679573102740) (lf 3277117)) (node (lf 92919001391241) (lf 1482805) (lf 53332622934048) (lf 126455112319016)) (node (lf 100615582834823) (lf 141300197728433) (lf 68726792429613) (lf 100615582834823)) (node (lf 99517413531813) (lf 761937) (lf 16846119099) (lf 99517413531813))) (node (node (lf 13221601413) (lf 7449468967) (lf 9076798001593970114710) (lf 3219847)) (node (lf 13892706439) (lf 30239925518358) (lf 59930162274341) (lf 125356540198966)) (node (lf 88520954929301) (lf 125908377215173) (lf 131957436235982) (lf 88520954929301)) (node (lf 56627600613383) (lf 1712209) (lf 1007727) (lf 56627600613383))) (node (node (lf 10134610055) (lf 62126769446953) (lf 14832853147) (lf 92369177608216)) (node (lf 10134659219) (lf 68723570860085) (lf 60480052543558) (lf 126457259802696)) (node (lf 10805764239) (lf 127007486189767) (lf 9445818464107210014896) (lf 10805764239)) (node (lf 1035927981531652230) (lf 132506252353737) (lf 3252619) (lf 1035927981531652230))) (node (node (lf 22541666230281) (lf 132503030833297) (lf 1826911) (lf 1638472)) (node (lf 1237015) (lf 1135012671898730668) (lf 132506789388489) (lf 131956428636256)) (node (lf 12953329809) (lf 40136872591368) (lf 2056419) (lf 12953329809)) (node (lf 1044931881915957412) (lf 14698602707) (lf 3227941) (lf 1044931881915957412)))) (node (node (node (lf 1204359) (lf 11879686285) (lf 52232641372183) (lf 3342663)) (node (lf 6198790635083801870468) (lf 4026966052) (lf 9445746397716005191888) (lf 105565196386356)) (node (lf 14429642899) (lf 1153027620096835744) (lf 139104127590573) (lf 14429642899)) (node (lf 125906229469349) (lf 893021) (lf 68727664902204) (lf 125906229469349))) (node (node (lf 7231862348606289805445) (lf 11745419407) (lf 123709622509769) (lf 98965710602256)) (node (lf 26940249612297) (lf 135252212596886) (lf 59380406452260) (lf 109964048269376)) (node (lf 720660063086346376) (lf 116561655931012) (lf 62129789829200) (lf 720660063086346376)) (node (lf 10847144912193109417990) (lf 7584096337) (lf 141304224686305) (lf 10847144912193109417990))) (node (node (lf 13355901063) (lf 91882494649641645491191824) (lf 9224371956933029675162) (lf 109961363914776)) (node (lf 12013723795) (lf 68723570810925) (lf 9076870068535266394310) (lf 123159530176596)) (node (lf 122056529363086) (lf 127007083520135) (lf 9445818463007429755056) (lf 122056529363086)) (node (lf 26940786663433) (lf 1080987069898670280) (lf 3326211) (lf 26940786663433))) (node (node (lf 79791760605864921497911300) (lf 132504104607889) (lf 15101321435) (lf 1867876)) (node (lf 47830433718279) (lf 532535) (lf 1080992019110461640) (lf 138553766936676)) (node (lf 123708011454617) (lf 119311039013063) (lf 1859763) (lf 123708011454617)) (node (lf 1044931881915941000) (lf 6174711890) (lf 3227943) (lf 1044931881915941000)))) (node (node (node (lf 4630585349) (lf 15906218149) (lf 51682885550102) (lf 3342687)) (node (lf 11543879812) (lf 103366241173652) (lf 9445746397715736690848) (lf 125356405981236)) (node (lf 14429905047) (lf 5704851525) (lf 7584211047) (lf 14429905047)) (node (lf 125906229436549) (lf 16040730831) (lf 139105067180221) (lf 125906229436549))) (node (node (lf 4764803079) (lf 1450033) (lf 123709622493337) (lf 116557896908816)) (node (lf 6493974569610265067656) (lf 499771) (lf 1062977070778040516) (lf 125357211287616)) (node (lf 972865490711134344) (lf 56630687899719) (lf 62129655382064) (lf 972865490711134344)) (node (lf 100616656707719) (lf 62127843385361) (lf 141304157569248) (lf 100616656707719))) (node (node (lf 22541666164743) (lf 106114751783057) (lf 8389402717) (lf 125354526933016)) (node (lf 117108257235091) (lf 106115557187765) (lf 9076870068535266164902) (lf 138552693194836)) (node (lf 53328528744465) (lf 127008023044231) (lf 811091) (lf 53328528744465)) (node (lf 26391030841352) (lf 1728595) (lf 3211535) (lf 26391030841352))) (node (node (lf 92919001325703) (lf 3557187603) (lf 14967070935) (lf 98967321215016)) (node (lf 10256632912558071889926) (lf 1432179869768663086) (lf 1941613) (lf 10256632912558071889926)) (node (lf 55528357437477) (lf 7969930299079227113608) (lf 16577781943) (lf 55528357437477)) (node (lf 1532077) (lf 117112149942421) (lf 3244331) (lf 1532077)))) (node (node (node (lf 11074084997) (lf 1433647) (lf 8191327264458147414166) (lf 3285391)) (node (lf 11745239183) (lf 1499191) (lf 194620404039779) (lf 109963377180726)) (node (lf 2147688470) (lf 46734143692805) (lf 132507192058063) (lf 2147688470)) (node (lf 30239724216359) (lf 13893165199) (lf 1153060609606910140) (lf 30239724216359))) (node (node (lf 9597689991) (lf 35737416605737) (lf 1008925627905540248) (lf 126453501706256)) (node (lf 7674638256168252850312) (lf 16845856923) (lf 1062977070777794724) (lf 116561655005256)) (node (lf 14698373275) (lf 1468220762355195910) (lf 141303419347153) (lf 14698373275)) (node (lf 127005338427527) (lf 114912858284177) (lf 3162371) (lf 127005338427527))) (node (node (lf 40133315338245) (lf 97318390276241) (lf 139103053766869) (lf 1376296)) (node (lf 117110136316053) (lf 139101174472885) (lf 128108608659625) (lf 131955757547606)) (node (lf 1297089473536073744) (lf 1646665) (lf 2056439) (lf 1297089473536073744)) (node (lf 97318121808009) (lf 1522263958689046546) (lf 3211553) (lf 97318121808009))) (node (node (lf 92918464454789) (lf 12148170899) (lf 53332690051105) (lf 116559507521576)) (node (lf 118207768879251) (lf 4362477601) (lf 8389533805) (lf 118207768879251)) (node (lf 29140078338053) (lf 8560262142083443753096) (lf 8389615675) (lf 29140078338053)) (node (lf 3288703013) (lf 990910679573217476) (lf 3178801) (lf 3288703013))))) (node (node (node (node (lf 141838207991812) (lf 7315365933) (lf 1761367) (lf 3211583)) (node (lf 110511187435657) (lf 32988906012708) (lf 53332622835744) (lf 131952670539816)) (node (lf 118207768879239) (lf 106115489988768) (lf 139104396091621) (lf 118207768879239)) (node (lf 95119098552453) (lf 893009) (lf 138555311210682) (lf 95119098552453))) (node (node (lf 11074183301) (lf 909359) (lf 123709622509781) (lf 83572547584016)) (node (lf 113811198697607) (lf 100617327796375) (lf 59380406698052) (lf 126456051843126)) (node (lf 88520954929289) (lf 117111478853765) (lf 131957436039342) (lf 88520954929289)) (node (lf 56628540137479) (lf 6510223433) (lf 1007711) (lf 56628540137479))) (node (node (lf 11208351879) (lf 62125695639569) (lf 16846151899) (lf 98966247473176)) (node (lf 10403094675) (lf 35738221977645) (lf 60480052543526) (lf 131954818023496)) (node (lf 87971266216078) (lf 113812943986823) (lf 8892402629997261095088) (lf 87971266216078)) (node (lf 1384489) (lf 123709085524113) (lf 3260675) (lf 1384489))) (node (node (lf 40133852274697) (lf 106114751733905) (lf 6510338135) (lf 1736788)) (node (lf 30238247673875) (lf 4362559543) (lf 132506789388457) (lf 138553498501216)) (node (lf 15100813457) (lf 43985364631560) (lf 2056403) (lf 15100813457)) (node (lf 8560081976655523119240) (lf 14430134419) (lf 3309861) (lf 8560081976655523119240)))) (node (node (node (lf 9798992004) (lf 15906250925) (lf 51682885648454) (lf 3227987)) (node (lf 7379382255801213173892) (lf 99517816152213) (lf 8302034753247350751392) (lf 109963242962996)) (node (lf 118209782145171) (lf 140750441808032) (lf 131957302001836) (lf 118209782145171)) (node (lf 125905424130181) (lf 761869) (lf 68727664771132) (lf 125905424130181))) (node (node (lf 1105927) (lf 16040452263) (lf 123709622509721) (lf 100065222246416)) (node (lf 44533509529617) (lf 1107986125593821334) (lf 130307497681061) (lf 116561118134336)) (node (lf 7969714099905612644488) (lf 125357748953220) (lf 62129789829168) (lf 7969714099905612644488)) (node (lf 100617059377319) (lf 6510223377) (lf 141304224686273) (lf 100617059377319))) (node (node (lf 13356032135) (lf 106114751783081) (lf 1810525) (lf 116558433779736)) (node (lf 14161240211) (lf 11658630518499585720364) (lf 9076870068535266394278) (lf 125358553464916)) (node (lf 122056529330318) (lf 127008023109831) (lf 1007715) (lf 122056529330318)) (node (lf 26940786647049) (lf 1008921229322158224) (lf 3350935) (lf 26940786647049))) (node (node (lf 84122371432583) (lf 1466419) (lf 123710025162959) (lf 1884262)) (node (lf 47832447000599) (lf 532527) (lf 1049465172316979368) (lf 131956831289446)) (node (lf 123708011454609) (lf 128107132035271) (lf 1728691) (lf 123708011454609)) (node (lf 385069) (lf 5704925252) (lf 3309863) (lf 385069)))) (node (node (node (lf 4630814725) (lf 12684992653) (lf 122610110882003) (lf 3228003)) (node (lf 148437156880390) (lf 99517749035156) (lf 9445746396616225063072) (lf 126455917625396)) (node (lf 118209782145159) (lf 6778593349) (lf 7584210991) (lf 118209782145159)) (node (lf 810742502202318980) (lf 14027448463) (lf 141304224653501) (lf 810742502202318980))) (node (node (lf 2617434119) (lf 35737416622121) (lf 119311307448473) (lf 117657408552976)) (node (lf 7674566190327676371080) (lf 8254890043) (lf 1062977070778040484) (lf 126456722931776)) (node (lf 972865490711117960) (lf 47833655336967) (lf 141303419363565) (lf 972865490711117960)) (node (lf 127005875314855) (lf 62128917192721) (lf 141304157569216) (lf 127005875314855))) (node (node (lf 40133852209159) (lf 132504104607919) (lf 8389369941) (lf 126454038577176)) (node (lf 117110136283283) (lf 139101174472891) (lf 9076870067985174806694) (lf 123159664394326)) (node (lf 53330676293657) (lf 963883583378350214) (lf 811059) (lf 53330676293657)) (node (lf 26391030824968) (lf 5839167571) (lf 3277079) (lf 26391030824968))) (node (node (lf 110511187370119) (lf 3691405331) (lf 14967038159) (lf 100066832859176)) (node (lf 10256777044238822162438) (lf 1581121) (lf 68727060930661) (lf 10256777044238822162438)) (node (lf 29139809902597) (lf 8560226109437932765320) (lf 16577650871) (lf 29139809902597)) (node (lf 1532079) (lf 121510599237781) (lf 3260715) (lf 1532079)))) (node (node (node (lf 13221568645) (lf 3288719399) (lf 9076798002144061571222) (lf 3342703)) (node (lf 13892722831) (lf 3691405351) (lf 15504023779) (lf 116560447045686)) (node (lf 1677901832) (lf 55530236715013) (lf 132507192058031) (lf 1677901832)) (node (lf 56628003282983) (lf 16040845519) (lf 1153060609606779068) (lf 56628003282983))) (node (node (lf 10134560903) (lf 62125695672361) (lf 1008925627771322520) (lf 131951059927056)) (node (lf 7674638256168252833928) (lf 1126003273486450842) (lf 1892455) (lf 117661166649416)) (node (lf 119859250946194) (lf 1468229558448218118) (lf 132507057660081) (lf 119859250946194)) (node (lf 127005875298439) (lf 132506252353743) (lf 3187075) (lf 127005875298439))) (node (node (lf 22541666164741) (lf 132503030833321) (lf 139103322218709) (lf 1474612)) (node (lf 117110136283269) (lf 139101174472877) (lf 132506789404873) (lf 138552827412566)) (node (lf 10805780625) (lf 44535120453701) (lf 2023651) (lf 10805780625)) (node (lf 128104984289445) (lf 14430150867) (lf 3244321) (lf 128104984289445))) (node (node (lf 92919001325701) (lf 12550856883) (lf 53332689952801) (lf 117659019165736)) (node (lf 10268893319) (lf 35738221944865) (lf 68727060930605) (lf 10268893319)) (node (lf 55528894341157) (lf 1794255) (lf 1007675) (lf 55528894341157)) (node (lf 4094042157) (lf 990910679573217428) (lf 3211569) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xac237ac335081d 0xab2154c2a90ac6 0x9c414442b184f2 0x1be619a84148def) (w 0x1bee02a805f000d 0x17142fa82f303e1 0x133a37ec0070b86 0x47237fc5630ada)) (q (w 0x26c05c470181de 0xcba04dc381012a 0xff41ff85070052 0x1c0e1f085810b36) (w 0x11cc382c46d0701 0x1c262ac84108e0f 0x1c2e2cd856707fd 0x3a386c57b0b1d))) (q (q (w 0x1c4607c870f81fe 0x107620e85610845 0x1002211c46f0686 0x4fa389c0df064e) (w 0x4d238ac28104fe 0x58409a471782c6 0x1c6e24d84c48e33 0x4ba38ec0dd07fd)) (q (w 0x10dc366471f82c6 0x10d435e47218d82 0x1aca390c7210872 0x1c8e09a81630e32) (w 0x134a392c5550955 0x15dc15647278692 0x1cae1a484208e53 0xa2a396c57b0b55)))) (q (q (q (w 0x11c420f472f84e2 0x1cce2a885aa8e63 0xd2c20e4735881e 0x1a7421b869e8e6f) (w 0x1cee0c281f88e73 0x1cf632f80dd0ccd 0x7e239fc5630529 0x4c397474184b6)) (q (w 0x1d1613483108e87 0x16823a3c3c5092d 0x168a3a4c44f09ea 0x172c2ec474b8a0e) (w 0x35c13e82948b97 0x1d3613483088bb3 0x167a3a7c34b001d 0x173c2fd475185ba))) (q (q (w 0x1cbc33045fb83e2 0x1d561ef83fe8ea7 0x7e23abc1b50551 0xd2c21047598b06) (w 0x1d760d782a88eb7 0x1a323afc2810559 0x1aba3b0c69302da 0x168a3b1c6cd02da)) (q (w 0x11ac39b476589ea 0x1da6238841c8ecf 0x1dae2b0856f055d 0x51a3b6c5810899) (w 0x584096476f818e 0x1dce2ac83ee8ee3 0x7aa2fcc5f903e1 0x14a23bac4e30372))))) (q (q (q (q (w 0x11041c047778736 0x125424b87798732 0x1df628a84c48ef7 0x15dc157477f8936) (w 0x41407d800e8f03 0x13ac13481ea8f07 0x1e1e04381348f0b 0xc023c4c44f0b1d)) (q (w 0xc9425c478b8492 0x16162c285708f1b 0xd8a3c7c5590511 0x1a431347918626) (w 0x17d431085c28f27 0x8542884795800e 0x7e23cbc4b50972 0xa1a3ccc2d905c2))) (q (q (w 0x153c254479b84e2 0x1e7e233840e8f3b 0x3422e6c5cf0b99 0x155425345cf84fa) (w 0x7421f5c3eb0f43 0x9fc0fc47a382f2 0x1e9e2bd858a8f4b 0xc323d4c1790955)) (q (w 0x13dc35447ab8582 0xec424447ad8d4a 0x1ec607784148f5f 0x1a3d9c3b7090d) (w 0xc223dac5c50b86 0x15641f647b78452 0xe942a547b98516 0x16161f285848f77)))) (q (q (q (w 0x163a3dec06b06c9 0x17ec30f47bf8592 0x1f06072811c8c3f 0x1f0e352831b0d39) (w 0x19923e2c38b0b15 0xab23e3c65d00d6 0x1f260dd87a58f4a 0x7e23e5c2790525)) (q (w 0xec41b347cd8366 0x1e540f847cf80d6 0x1f462a982888f2b 0x7c23dfc7bf0592) (w 0x153c25345f58bea 0x1f560a881228fa7 0xd8a3ebc2d503f1 0x1dcc14547d98636))) (q (q (w 0x1f7610882948fb7 0x1f7e1d883b70c65 0x170e2e285c30df5 0x198a2e2c50d096d) (w 0x16f400346fb82ae 0x39420a45bd8b7e 0x1f8623284848b7f 0xc1a3f1c0eb0241)) (q (w 0x9fc15f47e582ca 0x146c174861e8fcf 0xa923f4c5ab044e 0x156415247eb84e2) (w 0xcac25c47ed8826 0x1ac0bc81d28fdf 0x1fce233867e8fe3 0x1fd61f182810ae1)))))) (q (q (q (q (q (w 0x2da3fbc2450ce1 0xf3405e47f980f6 0x1ff606381488ff7 0x15c23ffc3df083d) (w 0x163215dc2bd0576 0x2aa400c4ff059a 0xb6c3eb4803845a 0x2016238848e8faf)) (q (w 0x1002403c391091d 0x155c254480987be 0x1ac0ea480b8516 0x104c2aa84c4901b) (w 0xc2c12a87d6901f 0x8241494811861e 0x204e107859d0ad2 0x2f240ac3b506cd))) (q (q (w 0x14542d54817813a 0x206e237841a9033 0x20761f2846b0835 0x207e03580650c65) (w 0xa4a410c49b098d 0x208e0fa827b0332 0x2096026804f055d 0x1322413c39b0a4d)) (q (w 0x15bc15648298aaa 0x4dc00e82969057 0x11c424a482d81b2 0xefc2378494905f) (w 0x20ce27b858c9063 0x20d6289833309ad 0x20de09a801b0261 0x1a441cc3b506d1)))) (q (q (q (w 0x20f60dd82aa9077 0x20fe24d83350991 0x16aa420c8290825 0x113c38648438a26) (w 0x211e19984c8908b 0xa6a424c4270ffd 0x103a425c01b003a 0x1672426c3351052)) (q (w 0x1454368484f8a0e 0x10c26948518da6 0x215606e840090a7 0xa4a42bc5150e59) (w 0xc4c1b448598ada 0x21762b6829690b7 0x1a42fc3df10a9 0x15cc26945cd8b9a))) (q (q (w 0xda2430c49f09b2 0x95c3eb486380d2 0x219e1da853490cb 0x132a434c1bf055d) (w 0x26405e486b866a 0x21be0fb82e490db 0x20f2438c195052d 0x15d4158483d8aea)) (q (w 0x21d61a6837a90e7 0xaa23eec7dd052d 0x145429748778336 0x21ee11482a890f3) (w 0x196243ec49b0991 0x66243fc627048e 0x137c1bd4881864a 0x91c3194883878a))))) (q (q (q (q (w 0x5a418748858d8e 0x222622f83fe910f 0x222e16f82d703f1 0xc3a446c49f0999) (w 0x7c200487b90f6 0x22461a68882911f 0x219618788650615 0x224e2cd85650975)) (q (w 0x1bb244ac2dd0615 0x66244bc6c90636 0x200a44cc0230426 0x10b42114803808e) (w 0x217e215885e8847 0x1dd244dc1110ead 0xb84409477580f2 0x1f262ba87c89027))) (q (q (w 0x1a415c5611055 0x170400345c98b92 0x1e2e380068b83 0x7c22e3c5f103e1) (w 0x17dc0f845f18be6 0x17ce30783dc83e3 0x12721eec61107b9 0x186424e45f78c2e)) (q (w 0x17a631185e8893b 0x17022e3c6230b8d 0x18942f845c18c4a 0x179631085e48be3) (w 0x17ca2f6c6210bd9 0x18842fb45f38c42 0x1e30e80068bef 0x174a0f8c61d03e1)))) (q (q (q (w 0x184c2f045d38c26 0x182e309860a8bc3 0xaa22e4c6130b91 0x2404d460f8f92) (w 0x18462ab828a8137 0x12b2309c1791015 0xc9c007461782f2 0x117c1ff840507c6)) (q (w 0x187616486728c33 0x188613a82730f29 0x188e146828902ee 0xf14272832506f9) (w 0x1f7400e81988c4b 0xca41be480b852e 0x134a44ec4e5078a 0x22860db889f8aea))) (q (q (w 0x228e28782190b3d 0x229606a80db001d 0x229e34783350d2d 0x10541ed83370f69) (w 0x145434b48a98822 0x41400748ab8d32 0x22be0c58296915b 0x228c2cd48b184f2)) (q (w 0x22ce1df848c9147 0x22d638e83e3001d 0xc3a45bc179050d 0x22e6185888b04aa) (w 0x1eba45dc3130805 0x9c14947af82ae 0x208e411827b117b 0x122245fc3b106d1))))))) (q (q (q (q (q (q (w 0x85428748c1875a 0x23163b982889187 0x168c2cf820f0eb1 0x67c0d287948eb3) (w 0x231e289852e8f2b 0xa5401382150331 0x168c2cf85690526 0x171c30082d29193)) (q (w 0x9ec411829485a7 0x98412a81f89047 0x75c02980be9197 0x23360e381711132) (w 0x131a467c0e70f69 0x234624d85150346 0xbc40e881750bf1 0x39c2e482f30546))) (q (q (w 0x48c08e805f00aa 0x16962d2855a91a7 0x23560ea82a3023d 0x14b246bc5690b41) (w 0x236e2d488d989f2 0x121a46ec3ad0906 0x3da46dc3ad11b6 0x14d246fc0070bae)) (q (w 0xc023a4c4890e92 0x13e429a48e1848a 0x232a471c66d075a 0x59431d48e59046) (w 0x23a6228848891cf 0x45415648eb875a 0x23be2bb827911db 0xc2a478c1510f81)))) (q (q (q (w 0x66c15948f382a2 0x23de2c1859e91eb 0xc1a47cc099001d 0x43400748fb9196) (w 0x2f247fc11311fb 0x3a47cc0d711f2 0x9f4480c41f0226 0xbb433149038ac6)) (q (w 0x241e015832e920b 0xdd2484c20705a5 0x114446e490b868e 0x24360d082a491bb) (w 0x21b246ec8dd0cd9 0x13d4296486d80e6 0x24462bf82f4921f 0x199a489c8ef0cc1))) (q (q (w 0x23bc31748dd91ba 0xb74331491582ca 0x233e07588ce922f 0xa8408f4919854a) (w 0xa860e9817b1232 0x8d40a883070df5 0x1f3c356491991c6 0x109420f83330852)) (q (w 0xeb4243491b87be 0x119408a891a923b 0x246e2bb8245123a 0x1d3a48fc06b0245) (w 0xffc20d80d701be 0x247c46d86c30852 0x1194244844f07be 0x73c25648db890e))))) (q (q (q (q (w 0xff418989218246 0x145437486c50852 0x15cc2d084f50a5a 0x113c46d83df0aba) (w 0x236e1d6891f0912 0x47400780e50e6d 0x248e1ff80d701be 0x246e122891b0d35)) (q (w 0x121c23287c1083d 0x1454296492587be 0x238c46d8668924f 0x3a46dc91911ba) (w 0x15cc35b4919822e 0x9141d688d1124a 0x246c48f86ad0852 0xb7435a86b10df6))) (q (q (w 0x238c12288dd11b6 0x1cde089873691a3 0xc3246dc4530f4d 0x16d411a88dd82a2) (w 0x20ca471c4790a56 0x1804167491b8af6 0x162c15b89258b8e 0xa842fa42b78b22)) (q (w 0x15f425481cf0392 0xeb429a42a18a9e 0x7c4304492989ee 0x19cc494866c8c13) (w 0xb3e15a82ce9253 0xa8441982c111c5 0x8e411f84f71226 0xffa150c6fb0ce6)))) (q (q (q (w 0x115446048e38852 0x234433686730542 0x1d6e089875a8543 0x163a460c4770839) (w 0x17242f3457d8afa 0x234415089289257 0x110423142a18cd2 0x16bc16e830c91a3)) (q (w 0x24a60a886710df6 0x74a496c673046a 0x24be02a8121006e 0xc32498c32107d5) (w 0x171c2fe49338b5e 0x24b249ac24d0bfb 0x24cc354492d8542 0x7f41788934926f))) (q (q (w 0x15cc1a4841a9273 0x24f61a183809277 0x48a49fc2790529 0x10a420f494180ca) (w 0x73c091494387be 0xe0c1c38920928b 0x4840e682a49243 0x251e02f8122839b)) (q (w 0x248649689210911 0x245616e8915126d 0x3a496c2ed0d59 0x162a49bc117021e) (w 0x24c24a4c57b0a06 0x1f4c2c549318a06 0x24823e9c5030706 0xe426449219292)))))) (q (q (q (q (q (w 0x252e24d84a89293 0x19ca4a6c32107e1 0xb7449f494f85ba 0x252601b894892a3) (w 0x73c2ab83870951 0x129a0e6c121039a 0x1e6414c49538936 0xb743e549558d76)) (q (w 0x1a6c2d786a892af 0xe3425649598d56 0x454159495b8712 0xf7c471495d8aee) (w 0x3ac07385c091c7 0x93409085ff12bf 0x25860fe81cf02f6 0x175404b838f0161))) (q (q (w 0x48407580e70b82 0x256c0e7817b12c2 0x47a04bc47d08f6 0x9342ff895f039e) (w 0x5544ad81fd02f6 0x186c28d40b18442 0x251c3da85ab049b 0x12a449780e70a9e)) (q (w 0xe1c4b081cd1296 0x2c424389410442 0xa844898221012e 0x15a42cf40979242) (w 0x73616e80b18532 0x24844ad81571289 0xd242664097812e 0x11ee24d8948871f)))) (q (q (q (w 0x166a2eac3df0805 0x1ac1b345ff89ea 0x14140ff858c9243 0x2516015800e925f) (w 0x24ba4afc3b306d1 0x19b23cec5050f3a 0x35c0074097812e 0xc0415a82d2925f)) (q (w 0x25840ba895a92c3 0x5ec02f81d692c3 0xf7c214872a92c7 0x1154177896092cb) (w 0x72c1524961850a 0x258604b896092cf 0x3a4b4c5770561 0x26c007496b81be))) (q (q (w 0xffc285858101ae 0xf7c2d1859f0e26 0x16bc21483c904da 0x199431486670ce6) (w 0x194331894f0ce2 0x1154091805300d6 0x11444b0844f0542 0x1c4c47c83fe8137)) (q (w 0x10a41e4826d07be 0x19c433286290cce 0x244a47cc05300d6 0x55437d88f911aa) (w 0xa8422788d582a2 0xc3247cc09b012e 0x18a42d7826d129e 0x5440aa86730ce2))))) (q (q (q (q (w 0x23e422986fb12c3 0x3a04dc2a10136 0xf7c49148f98e6e 0x119433286670852) (w 0x248e48f809b090a 0x12b24b6c4650839 0x15bc20f496f82e2 0xe0c1c383ea92e3)) (q (w 0x394199896c87d7 0x253604d894c92db 0xad430f49239246 0x16ac11384c30a36) (w 0x12941b2836908fe 0x754386857b0b16 0x187e03581d702ea 0xa8404b88d51245))) (q (q (w 0x25ce132854891ab 0x1ed41038603059d 0x15441ec858b0b1e 0x55c142805507da) (w 0x12941f842cf92c6 0x5d40ea819d056e 0xb3c48982b783ae 0x1bec4b08157050a)) (q (w 0x25c150892311aa 0x1f4c24446038136 0x2422491c09b11ab 0xad40e884ad0446) (w 0x5d417782d29213 0xc041c182b51212 0x1072169c489050a 0xe04389834311fe)))) (q (q (q (w 0x1aec1ef845d0852 0x119416986af0d5a 0x26c3018097090a 0x2452169c91f1246) (w 0x1aac354862f04da 0x48c477806511a6 0x25c15082d311aa 0x25ca169c94d0136)) (q (w 0x1bec16948d38a26 0xa64468890291ab 0x1cc1ba490387be 0x35c1fd800f0696) (w 0xf2438988cd1206 0x199431488e50852 0x23361ef81c70b6a 0x19c4314826d0619))) (q (q (w 0x24a2466c589119a 0x19cc338862904da 0x54423c88cd11cb 0x1c344a748cd82aa) (w 0xb3c15b49038582 0x55c14289130cce 0x240c0aa88cd11ca 0x9b44998672856f)) (q (w 0x19c40aa862902a2 0x235448182b70c3e 0xa8404d860305a6 0x39447a4097812e) (w 0x25e04b866c8137 0x8de11b823d0bf1 0xd9204bc0970cd1 0x68c0e942a1863e)))))))) (q (q (q (q (q (q (q (w 0x9b40b2830c856f 0x24ea169c5af059f 0x2e2301c42907be 0x10720a2c0bf028a) (w 0xdea30fc0e50666 0xcbc20048cd8692 0x239600580d711ab 0x167247ac37f08c5)) (q (w 0x142c2ce49038b06 0x244e18983649213 0x245623a84770701 0x1222408c1651021) (w 0x7e21d7c451075e 0x121a131c26304ae 0xccc21249238766 0x134a499c0e51253))) (q (q (w 0x25aa4a6c4250ad6 0xf7c38949618226 0x25ae06b896a92e7 0x25d61bd801f06e5) (w 0x10024bbc33106e5 0x22f414a497981ae 0x25ee1f3800e917b 0xa624bec0990169)) (q (w 0xe54293497f87f6 0x257e033895e9303 0x260e18b8503094d 0x261612f825303f1) (w 0xa924c3c05303cd 0x17244678989834e 0x16324c5c5f90bea 0x11641c0498d8592)))) (q (q (q (w 0x1c2eb80f4931f 0x3d60aa8922800f 0x2ec05e80190129 0x175e07282a88033) (w 0x11cc4c8c3b90929 0x83401080949327 0xd6a4cac0b7017a 0x1dc00749978732)) (q (w 0x20406c81369333 0x26762d888949337 0x10124cfc5ad0b35 0x141c2cd49a188be) (w 0xb5c131830e9347 0xc6c1f849a58616 0x1e261608788934f 0x11bc4d4c04306b1))) (q (q (w 0x1cc24d5c41f0842 0x214a4d6c42f0206 0x10409948538082 0x42420f49af855e) (w 0x26ce07284109363 0x26924dac04f0551 0xec424349a58b5e 0x26e61db8488936f)) (q (w 0x108420f839906b1 0x26f607f81349377 0x1cda07cc0f9001d 0xfc09b49bf88ca) (w 0xc9c44049c18262 0x270e3ee81989103 0x16824e2c1510909 0x2ac0a749c78a1a))))) (q (q (q (q (w 0x98613083068157 0xaa40cd88290de9 0x272619a86f901ca 0x12da4e5c2c10e19) (w 0x12da4e6c5090322 0x44400749cf893e 0x10824e9c10b13a3 0x220420249d587be)) (q (w 0x275e02581c29103 0xaac062804b001d 0xf7c1fe49d9855a 0x27760b288fa93b7) (w 0xff2011c0230169 0x22024efc433064a 0x19c41c48818866 0x278e440829693c3))) (q (q (w 0x20524f2c45f0b45 0xf1424a481580ce 0x3bc20949e7885a 0x27ae24f857093d3) (w 0xffa4f6c57b0ab5 0x25124f7c3fd0052 0x251614d829504fa 0x100a4f8c1570239)) (q (w 0x58c24849f3928a 0x27de21a871c93eb 0x27e61e2842d0919 0x27ee2d683cb0925) (w 0xa6a4fec3450999 0x11bc40349ff831a 0x28062b9838e900f 0x1082501c3bf0701)))) (q (q (q (w 0x8540cb4a058ae6 0x28260b08130940f 0x4ca505c161026d 0x15cc3954a0d8116) (w 0x283e25984028e57 0x25da508c3250801 0x127c3c6497792ea 0x285607287309427)) (q (w 0x108250bc3c10929 0x121250cc41f0732 0x2140964a1b82ae 0x13420f4a1d82be) (w 0xd4420e4a1f8836 0xb2437b4a218226 0x28961cf85269447 0x12da513c1130849))) (q (q (w 0x141c1974a298a0e 0x28b603381209457 0x7aa517c0ef0241 0xd442124a3180ea) (w 0x271622789c486a3 0x1cda519c34d06f1 0x9a42a64a3588e2 0x28e61928404946f)) (q (w 0x1d9c1c04a3b81ba 0x141c48147678846 0x2276040889c9207 0x14423b3c1070ecd) (w 0xf8c5084a3d8436 0x290624f84b8947f 0x1db2521c473091d 0x16c43a8476d88d6)))))) (q (q (q (q (q (w 0x15cc1a484d4948b 0x29260b68494948f 0x1442525c3b50a65 0xf9450f4a4d8432) (w 0x29461228532949f 0xdca529c3e70e55 0xd0c1dd84e5064a 0x295e0b884bc94ab)) (q (w 0xdd252cc5210a89 0x41c20e80770726 0x11041ac841a94b7 0x28ea52ec46306fe) (w 0x10ac3aa4a3b886e 0xc944ed475581ba 0x297e1f2841e93b7 0x29861f28475083d))) (q (q (w 0x12d2531c56b0969 0x281e2b584b9140e 0x4d2532c0d5147d 0x29a60828a6780ee) (w 0x1d2a4d7c105135d 0x117c1fe4a6b8b5a 0x29be0db82ae94db 0x4ca538c0dd052d)) (q (w 0xa22539c01f0052 0x15b41574a7584de 0x1ffe2bb87fe94ef 0x168253aca750559) (w 0x9e414b4a79889e 0x634069829694f7 0x29fe2f681ac94fb 0x29ea15fc139057d)))) (q (q (q (w 0x1c241524a81831a 0x34c06c800e9507 0x107c1aa897a950b 0x149a4bdc573083a) (w 0x9ec1494a878456 0x93c3a04a89831a 0x6cc12981ea8e83 0x2a362ba82aa9517)) (q (w 0xdf41cd804306b5 0xfec1984a8f86e6 0x15cc4b243318052 0x2a46015819692cb) (w 0x131426482250351 0x2a5624f88a09527 0x2a5e1b3811b090d 0x173e1f180d70b9d))) (q (q (w 0x1db23fec0c50ff9 0xe023b6c45b07ca 0x4041544a998772 0xa2254ec8031537) (w 0x10dc09b46218c42 0x9740f34a9f8116 0x1072550c07d030e 0x2a52551c109085e)) (q (w 0x24340c14a9589ba 0x17d42e485e501e6 0x37c4574aa58bf2 0x25ce2148972915f) (w 0x1042553c4370e25 0x117c3aa47338e66 0x2aae2b782969553 0xc2a2cec50f0b39))))) (q (q (q (q (w 0x10a45084aad82c2 0x127c1c74aaf87be 0x2ac61c58362871f 0xc3a559c4651031) (w 0x119c2d54ab582da 0x5841834ab78af6 0x2aee16a8a889573 0x2af6267839b06ad)) (q (w 0x100a55fc0750259 0x2af44504ac1864a 0x6e41a684d2957b 0x2b1613f82aa9587) (w 0x1d923a3c4390e8d 0x40409647658582 0x4b4045843a958f 0x4e40684ac98262))) (q (q (w 0x4e61c9849681a3 0x286a565c4670909 0x10cc24b4a1b88ce 0xe942434acd878a) (w 0x20d43994acf88ca 0xaac072856d082a 0x119c41ac5750552 0x294e07e8a5295a3)) (q (w 0x28d2569c02b0659 0x10a44ed4a35885a 0x299621b8a6493b7 0x1892529c43114a5) (w 0x10e444e46258866 0x2a2e2708a8a913b 0x1c0a52ac42914a9 0x10cc30c470388ba)))) (q (q (q (w 0x24c622b89308c33 0x1d9a4b0c0c512c1 0x7f43ce47678862 0x278e3ee89e28f3b) (w 0x1346268855f09a9 0x239226ac27d14f9 0xe141f548e587c6 0x1f4e1c287d287d7)) (q (w 0x1ea253ec1790e5d 0x159c5074ad58936 0x2b5e2cf85a30162 0x1e4e40f87930c99) (w 0xa2a40fc49d0ab5 0x1540e94ad98302 0x9942a64adb834a 0x68c1524add8a16))) (q (q (w 0x1286250857095bf 0x125a3ddc5130f75 0x3a42094ae1878e 0x2b9619a8ae387b6) (w 0x126c573c3350989 0xd8c1ea88ba95d3 0x3bc08f4aeb881e 0x2606115898095db)) (q (w 0x2bbe28582e10b45 0x1232578c45b0701 0xfb2579c3c50866 0x3a42084af58aaa) (w 0x3c413b82a495ef 0x3f4069813084ef 0x2bee0778a8295f3 0x270e06e89c314e1))))))) (q (q (q (q (q (q (w 0x297257ec83f0dad 0x1b8c57e87550856 0x1d040f1819b0366 0x1fc37086c10fae) (w 0xa6c16e827b0ac6 0x15bc55380dd0316 0x5b409b4a5d915e 0x1fc5054afd886a)) (q (w 0x1d041874aff81ba 0x19a441f866e861f 0x119c37c4b018cca 0x2c0436186d90dd2) (w 0x7b40cd85b509c2 0x62c187830503c6 0x22bc13d80e505ba 0x28f2182c18b0536))) (q (q (w 0x1fbc25d802d09ce 0xc140964a3d8656 0x10ac51e8a5d02c2 0x15bc16e8aa715fe) (w 0x62c457829b10ba 0xc1606e800900fe 0x1c4251ec4630805 0x1d43b84a5d860a)) (q (w 0xc1406e84d5001e 0x3743b844d594ba 0xcbc51e477194ba 0x3c1f185cf0276) (w 0x297426a877100ea 0x10dc18280dd05ba 0x13541278ab889ab 0x28f607f812c8ee3)))) (q (q (q (w 0xa5413d877103f1 0x37426a829b030a 0x1dc60d881e289ab 0x28c61828a31001d) (w 0x297618181dd026d 0x7ac518808b11c9 0x37426a8a5d031a 0x1d043b881f89463)) (q (w 0xb5413e800f00ea 0x37414d829705b6 0x76c50542db860a 0x1dc616d84d501ba) (w 0x9f400781611381 0x135418280dd052a 0x28c40f08a0a860b 0x135416d8771060a))) (q (q (w 0xecc36342db81ba 0x4e42484305876e 0x13562138a6c8273 0x1dc6025804f0839) (w 0x282e01f80430839 0x2c238810d12f5 0x12ac1c584a89463 0x15cc1a4881c94bb)) (q (w 0x2a9e306833e903b 0xe0257fc2730511 0x14342cd4b018782 0x2c162b584029607) (w 0x2c1e24383850909 0x2c262e485ef0355 0x1afc36c8a130db5 0xe3e26d838e9427))))) (q (q (q (q (w 0x127c0db84dd099d 0x1b241d986409617 0x151c1d180b8961b 0x151a05cc50b0426) (w 0x1742104c2150412 0x60a109c06d0b7a 0x17b40d4492b9256 0xec42994b0f8bea)) (q (w 0xa942ab84c69623 0x107a58ac1a31627 0x2c5e1f38577021e 0x79258cc1790515) (w 0x166a58dc1eb003a 0x1f342684b1d8ad2 0x33c224813e963f 0x41c505812e819f))) (q (q (w 0x158408482ac8893 0x4243ff4b218ade 0x25ec1ac841c8fff 0x2c960c984bc9647) (w 0xb8a593c31b07dd 0xa1a594c1f303ee 0x15d45374b2b82fe 0x2cb621b840494df)) (q (w 0x2c2a597c32701b6 0x10c1ab4b0b8aea 0x2cce2b788549663 0x3744e08295128a) (w 0x2cd60358aec928b 0x20fa513c355144d 0x68c0ea4b378346 0x4d406281369673)))) (q (q (q (w 0x26e60aa89b89677 0x2bea59ec1550911 0x275c1564b3f8346 0x36c57e49d78556) (w 0x1bda5a0c08115fb 0x1ac42d4b43858a 0x17362e68aa690b7 0x16fe15983330b7d)) (q (w 0x27a2553c57509ae 0x3bc4f4c2a50ab2 0x12dc54884b4968b 0x2d1e1ed855a9523) (w 0x10425a4c5f70ab5 0x1a40ea4b4b81e2 0x2d3e0848134969b 0x2d4601480c7001d))) (q (q (w 0x13524e1c2791385 0xf7c4f744d587be 0x80c2f84b5388be 0x40438b4b558bd6) (w 0x2caa5abc08b0872 0x2d665878b2b858e 0x4b25adc2790555 0xb1c2fd4b5d8206)) (q (w 0x3cc4204b5f8586 0x17942fa48418676 0x2d8e08482a896c3 0xa4a5b2c1030839) (w 0x1ac0eb4b678ac6 0x2dae027835896d3 0x26da5b6c57b0b19 0x17242f74b6f88ce)))))) (q (q (q (q (q (w 0x2dce0b8828c96e3 0xec45bac4670905 0x40c41b897a96ef 0x1241ac4b7982c6) (w 0x2df603088ce96f7 0x65a5bfc8cf0be9 0x119c3d84b81804e 0x272623389c88f63)) (q (w 0x123a5c1c273050d 0x237a5c2c471084e 0x8f40eb4b8784ea 0xc8c2554b8982ea) (w 0x10b4402432382f6 0x2e2e1628afe900b 0xda25c6c06b023d 0x88c0ea4b8f80d6))) (q (q (w 0x17d40d087b49723 0x2e4e1c684888343 0x14b25cac5170be9 0x27a25cbc5330402) (w 0x27a607780350066 0x14b25ccc5f10bd5 0x2e6e27e858b070a 0x6aa5cec1151091)) (q (w 0x15dc5ce4b999732 0xbbc17485f8973b 0x20642a784c6973f 0x18041684ba18a2a) (w 0x69c4204ba38b8e 0x88c11384c6834f 0x28362188a0c9083 0x5e418d86110f51)))) (q (q (q (w 0x2e9610385348f53 0x47a5d3c0490291 0xd6a5d4c05501da 0xddc05e839d0132) (w 0x1636282858c9757 0xfb45d6c38907dd 0x23221ebc3d7175f 0x8845c84bb18b62)) (q (w 0x75c10f81ac9767 0x25443304bb583a6 0x2ec616e8bb0976f 0x16845dcc5790b55) (w 0x2ede5db86729777 0x18125dec195001d 0x5fc146460583e2 0x17245cf4bbf858e))) (q (q (w 0xb2e165858c9783 0x7264a581c91041 0x163626f83c506e5 0x2f0e16e85b10621) (w 0x29fe1778a7f0be9 0x134a5e2c8771741 0x13d44b74bc7837e 0x2ed2058c5a30162)) (q (w 0xe40034bc98bd6 0x5cc163828c9797 0x2f3e10081d6979b 0xab25e8c51f09ad) (w 0x2f562ae8bd38ad2 0x12ea37ec1730df9 0x2640284bd78a1a 0x191c4a8864880a3))))) (q (q (q (q (w 0x754112853092a3 0x5dc00345318472 0x8fc11c85f4800f 0x141c27284bc97b3) (w 0x2e0e1628b8297b7 0x1a325eec1770e5d 0x2dcc449495592aa 0x2f7e283874b0582)) (q (w 0x2f862d685af0d65 0x132a46bc50d11ad 0x207a5f1c1a30b52 0x207e15281a30b4e) (w 0xcde19b805906c9 0x1aa25f2c1a30995 0x12d25f3c6a30b5a 0x14340cb4be989b2))) (q (q (w 0x2fb6122853497d7 0x156a5f4c49f17d1 0x5a4329429f853e 0x16cc4324bef82c2) (w 0x21de43b81d290cb 0x2b1e13c880b158d 0x2fc633181650c51 0x16725f9c1690cd5)) (q (w 0x204c3a08abb0b06 0x167616e8bc30e8a 0xc2c187c2d7061d 0x3fc052814e8e8b) (w 0x2aee4a48a92814b 0x29025e1c553050d 0xb1c2fc4a4189ba 0x42c0074bf58586)))) (q (q (q (w 0x2f0e5e1858e97ef 0x12425fcc1530c51 0x58c3354bfb95e2 0x29060c68a4097fb) (w 0x1d5a05ac09d0169 0x5b43314757820a 0x30060c687ca97ff 0x168a601c1590f65)) (q (w 0x2a043704c058422 0x13ac2a546e18d26 0x21ec4454c07878a 0x9e45374c098616) (w 0x303611181aa9817 0x254432d4c0f84ee 0x5a435149518c96 0x16762d8859c9823))) (q (q (w 0x9a42758a8f180d 0x6bc4e982a8951f 0x22c449f8799180f 0x16c40b487449163) (w 0x304e0cd8ba08e8b 0x3a51ec0751479 0x1d044434c158eae 0x305e2d88aad05ae)) (q (w 0x196a60cc43914d1 0x7f418048b19162 0x305660a86609837 0x1a8a60ec38506d1) (w 0x5844d246e18dc2 0x16b41df8492983f 0x16cc2d686ba9843 0x309628b852e9847))))))))) (q (q (q (q (q (q (q (q (w 0xe02613c9a50ce1 0x181c17a4c2988e6 0x80c0c142f58be2 0xd8a615c2890c0f) (w 0x98c1864385870a 0x4040b18130985b 0x30c641384ce985f 0x2492619c1b70551)) (q (w 0x30de1138c35840e 0x133a61cc1890b89 0x11cc6104c3b8a3e 0x30fe2908548987b) (w 0x268a620c38706c5 0x14340fc4c438b5a 0x21642e281f8988b 0x7b411487991512))) (q (q (w 0x22c2748a8983d2 0x6345444c47831a 0x31261108c249513 0xa625c80290659) (w 0xa5414d827b0e75 0x2e9e0268ba68e77 0xe02625c44108c1 0x8ec6124c4d868e)) (q (w 0x314602b811e989f 0xd6a463c8c7099d 0x314e1bc837d0722 0x1dfa62ac51309a1) (w 0x157c25c4c57866a 0x316e11481c498b3 0x1d0262ec2c1060d 0xccc1bb4ac5958a)))) (q (q (q (w 0x2cec4564c5f80a6 0xccc62a48ad826a 0xa2c163818298ab 0x2d840c14c618512) (w 0xb4417986048307 0x2d861d283628c0b 0x2ab2631c35709ad 0x7e2187c161061e)) (q (w 0xacc2b6827f1876 0x80c5d14c658aea 0x2eaa634c2b518cf 0xcec4074bab8112) (w 0x2d540d54c6b81da 0x1bf60bb86fc96ab 0x2f125f1cbe3081d 0x218a636c41101ca))) (q (q (w 0x5544a04c6f8766 0x75c2f68bd89283 0xb041464c71976a 0x22e60b288b898e7) (w 0x1ede15587b713ad 0x1d9614687650c25 0x12e263ac0770259 0x12e25f5c4b517d6)) (q (w 0x153263bc329032a 0x160413183810776 0x31ee3a081ea98f3 0x141c427890318f1) (w 0x31f62d7867098f3 0x31fe0b0810110f5 0x1c52618cc3109a5 0x32060a7814708da))))) (q (q (q (q (w 0x1bda63cc4e518f1 0x98a303c72f0c0e 0x311c3254c839206 0x6fc0074c478cf2) (w 0x321e28581f8990b 0x27f240bc259102d 0x8a42a249fd8a3a 0x66c62a4c89845e)) (q (w 0x273e26c89ce98ab 0x12325dccbb90b3d 0x32361dc8c8b88e6 0x2a42647c1010269) (w 0x188a648c59b0aca 0x1bf41434c9385de 0x15602a8120992b 0x264c57887070921))) (q (q (w 0x32661c38a50992f 0x171264dc1bb0565 0x12ea2e2c50d180a 0x5cc1434c058422) (w 0x4bc01384b8993b 0x326a64fc0810652 0x8c46314c9b8aea 0x2072051c0a90146)) (q (w 0x9e44574231885a 0xe3e2b9838e903b 0x2d4a3ffc42b0ffd 0x137c4fe4b53884e) (w 0x25362b9894c93fb 0x28a5bcc47116f1 0x99405c40a3845a 0x303e0028c0e8173)))) (q (q (q (w 0x2e25bcc42f16f1 0x116c24640b98786 0x66c4264ca188da 0x32961c884cc9947) (w 0x321a653c3870a65 0x321e2cf85a30b06 0x54c654c0670245 0x160422d88a29957)) (q (w 0x15742b482b2995b 0x32c628a85cc995f 0xd8a659c2070a5d 0x5dc1454cb58752) (w 0x4dc1988374996f 0x32e60ab86428663 0x208a65dc3b10ce1 0x1e6439d4cbd85b2))) (q (q (w 0x32fe17d87d08e77 0xe02650cca10701 0x11b424849fd93fa 0xee45214cc188b6) (w 0x330e2ae8c3a9487 0x33162af856d0559 0x127c4e782111521 0x331e1a6800e8423)) (q (w 0xccc0728a7709a5 0x119c2ba879f0822 0x1e7c5e5841094ef 0x7e25e5c46705da) (w 0x2c7a47bc79911ee 0x7dc28f8a8b1662 0x2c7e2b2859e9517 0x1b1a598c2c30511)))))) (q (q (q (q (q (w 0x1d92664c6590116 0x9d4145476582f2 0x33361638b9e9997 0x2efc14681810c41) (w 0x33461ed8cb0999f 0x3304669c1390701 0x335e01981ac99ab 0x268266cc5810b35)) (q (w 0x1e342198beb004e 0x336e24f84db064a 0x14266ec45d0701 0xd34088805180e6) (w 0x22e43144073837e 0x147e28f854a99bf 0xb4e169826d1116 0x1fbc670c0270809))) (q (q (w 0x9543ac4ce38656 0x113c50d4255861a 0xc040e7828c99cb 0x33a65ea859e99cf) (w 0x3946728ce70582 0x183a672c123023a 0x18b407283c915ba 0x1a6426f8941023a)) (q (w 0x247c672868f19ca 0x15a41d6874895bb 0xb0408e80e5055a 0x15d456e82450602) (w 0x8642cd47498cc2 0x286c2278bd50b3e 0x19dc08e80e50c1e 0x137c16947498e92)))) (q (q (q (w 0x127c26d85c485a7 0x3943b286b50c1e 0x247c34686ad023a 0x2f5416f859e95bb) (w 0x339608e80e50c1e 0x2b7248ec4671239 0x1d24565844f19ca 0x1d243f98b068e93)) (q (w 0x19c23a4c661080e 0x1bea169c62905a6 0x1d263a4815519be 0x337e2278a1b0cc5) (w 0x143432f86130cd9 0x2f043464ce589ea 0x33942d082c10512 0x15d4156826f0ad2))) (q (q (w 0x2ea466f860f03f6 0x394074812300be 0x19c266fc65d023a 0x1d2466f85af123a) (w 0xad4638491d8cc2 0xeb42414c71851a 0x2f6415a862299bf 0x12041c685350a62)) (q (w 0x14c623387b519be 0x1460df834d00a1 0x1cca66fc26f0565 0xf6c23384151962) (w 0x14c2672c4670822 0x46c638817302ee 0x17c668453181d2 0x104420a873300d6))))) (q (q (q (q (w 0x197c2338531023e 0x1bec2d78ba90ce2 0x197448e8749097e 0xa240dd8cde8a63) (w 0x1d262ba82c11116 0x2eec30082270b8d 0x13d427d82b505a2 0x16240bc8613051a)) (q (w 0x14c62988642923b 0x2eee2e48ccd19cd 0x117c3354ccd8d5e 0x15d45e9859e99a3) (w 0x334456e8ce70582 0x3941eb805f199a 0x197409180ed01d2 0x2f4e5dd8be095bb))) (q (q (w 0x59c2478a430e09 0x1ab43188433078e 0x33445e985bb1776 0x19402f83d7199a) (w 0x48c07680e9123e 0x12ac341470595ba 0x4c33d861119b6 0x2e7c2e48061002a)) (q (w 0x19e4340860f03f6 0xf5c09187050cfa 0x39407680e90a62 0x48c02f8bc08c23) (w 0x19d4346860f03f6 0x39407480ed0c22 0x33a20fdc11d0cc2 0xb0453a461188be)))) (q (q (q (w 0x15d433586110e0b 0x235c15746118cce 0x7540bc819b0cda 0x183c338824503ae) (w 0xb0464948d78aea 0x19ac22f85ad11ae 0x5dc5da48d7979a 0x14345ea85a094eb)) (q (w 0x117c07281790d6a 0x183c35c8c710e0a 0x199c46b86b317c2 0x12fc5d485310c22) (w 0x3940fd811b07ae 0x199a308c65f0aea 0x10cc570470587ae 0x9d42e6841291af))) (q (q (w 0x336c3364add8ab2 0xa2c0bc8ae18cca 0x14c4382866b15ba 0x47c02f806b1752) (w 0x123a5dac4bf0c22 0x117c21983c70e0e 0x1a44349868f0c5a 0x47c0358065176a)) (q (w 0x5441eb85310c22 0x7ee330865d03f6 0x11cc308c09f029d 0x127c26d878c976b) (w 0x53c1c980bc9777 0x6ec6574bd3813e 0x31c6186859f0eb2 0x31c2298c5310cd5))))))) (q (q (q (q (q (q (w 0x16c422f80e50e92 0x16c422f82548e93 0x1e4c66d863a999b 0xa240bc82c1199a) (w 0x19402f8add0516 0x12fc3a4811f00d6 0x10cc64b47499752 0x15b464080a315bb)) (q (w 0x394638888b1936 0x16c422f8575080e 0x1a3c46b862c98e3 0x31c408f806b00ca) (w 0x1d262d8845f0e92 0x235e10281fd0a69 0x14c40b487490cb9 0x190c33081fb0e0a))) (q (q (w 0x14c654381e683f7 0x1d260db85751579 0x2c1a55ec3a90a59 0x325e0ab8c7188ce) (w 0x33462278a1b0cd5 0xc040918235130d 0x336e0ab866a930f 0x261a673c241173d)) (q (w 0x325c335498796e6 0x127c0c787ee96e7 0x134437f85be992f 0x29dc2a885ab0a26) (w 0x1acc2dfc57508ce 0x29de0fd81b716e6 0x167a5b9c45f0ccd 0x33a65b981b7195e)))) (q (q (q (w 0x22840b8839b0a61 0x9bc2b686ff0516 0x14c5378531836e 0x261c1608ce90b5a) (w 0xf5c08e812301ca 0xdb42494987836e 0x10543a484650922 0x3944508333009a)) (q (w 0x2dcc2038ce9163e 0x15d4159436d87ae 0x134429d89809143 0x119419981e70926) (w 0x47c384841300a6 0x394537453b8ab2 0xa3413781710a76 0x2dcc1b682c10512))) (q (q (w 0x3a1b6c3d7036e 0x14c442987490106 0x29bc2ba856d0502 0x143c2d04531880e) (w 0x8c0f3450f8b06 0x143c0fc8251013a 0x3c64b86291542 0x199c0858111036e)) (q (w 0x14cc338402396e6 0xd8411a84d10a26 0x79c19980350b9a 0x156413a81710826) (w 0x8c1608289051a 0x47c029800f0022 0x14c407281110216 0x16b40db84bf07ae))))) (q (q (q (q (w 0x261c0a8815306da 0x29dc0fd86630cbe 0xd862b488a28047 0x22821b6c15716dd) (w 0xd8666885bb06c2 0xd840728cdb0239 0x2fd46674361836e 0x2642938c628a1f)) (q (w 0x59c5da8c81013a 0x101c3328cab0c52 0x29bc2b681b70aea 0x333a298c4e309c2) (w 0x15c29dc2ef05f6 0x47408f866d0cca 0x1374271853101ca 0x339c180453183f6))) (q (q (w 0xd84298865e8b9b 0x8c0fd84dd09c2 0xd8627c8abc8047 0xa32011c0230cc5) (w 0x2b140f1817118ba 0x47408f815100a6 0x14c60db85750bae 0x1d142988ad10d25)) (q (w 0x8e0fd8023036e 0x2fd20fdc0150955 0x7be5cf85cd03de 0x326a011c0230cc1) (w 0x8c32144ab8222 0xbc44f48b548047 0xa9457686f705e6 0x14c607782710e5e)))) (q (q (q (w 0x12fc29882ed0d19 0x15c5aa45cd838e 0x2bb437b82b50446 0x3bc138872f054a) (w 0x17362e680228e93 0x197a450c3db1611 0x71c01184bf0e92 0x26062d88adc8e93)) (q (w 0x1ec45418c550e65 0x26043498467130f 0x1a44077811d02a2 0xf8c0704a6f87ae) (w 0x10cc22f89df080a 0x29bc2e64a77864a 0x71c298868f09c6 0x17363a484bf0046))) (q (q (w 0x9c439789670a61 0x3394349474981de 0x29bc26f86991302 0x3bc08e815113d2) (w 0x1a3434783d70d22 0xbb425f8aed0e92 0x1d2433a8b3500be 0x8c25f85cd15da)) (q (w 0x104417988a08047 0xa3202fc0ef1506 0x261a2e6c2c71836 0x190a348c46701de) (w 0xad430240238046 0x1d2601d84148c0b 0x117c23c8bef19a9 0x17162e28c909143)))))) (q (q (q (q (q (w 0x28e24b3c3910701 0x210c55349818866 0x210e2b285690af2 0x2c2c19985130e69) (w 0x59c4fd4735952a 0x27a60db85be930f 0x93639988a90499 0x1524fdc5c11791)) (q (w 0x138c4f4405581da 0x934113873281db 0x5e40b98aa4849b 0x2a0c3a4805e9473) (w 0x98c443405f81de 0x27a4335474985ae 0xba411b4a6f8cc2 0x9c451c42378602))) (q (q (w 0x14cc2808b949473 0x2a565ec83a90a6a 0x2942550c3db1695 0x2ff424783a50b52) (w 0x2f346494aa588ca 0x18a404c8c80954f 0x13d45fe88670566 0x210c55382c10b42)) (q (w 0x1d5c32e8245154a 0x19c40178105037e 0x117c21a8575001e 0x2c62017c0db01aa) (w 0x30cc32e8ae119be 0x8c0078105037e 0x36c335802f0aea 0x123a017c02301aa)))) (q (q (q (w 0x2c041c087f90742 0xffc1f08405004a 0x10d461743a1886a 0xbe01780230cd6) (w 0x198c08285b11811 0x35406d8bff001e 0x26ba3fcc02f0046 0x3a421c4350aea)) (q (w 0xf8c2b7884314e6 0x40421a89a11112 0x1d7a3fcc0230ff2 0x91c31c48438aea) (w 0x14c03d886783aa 0x18e41238b4c935f 0x3c4d7812d02d6 0x6dc340819b1086))) (q (q (w 0x210e15481bf114a 0x4cc0b5805310cd 0x229442187210262 0x66c0db81bf0d02) (w 0x2a52390c6e50552 0x40439048439152 0xf5c01787f90d66 0xf5c39e402f8046)) (q (w 0x7c38f47218046 0x268444483e3001e 0x15bc4348023086a 0x10d42ba87211112) (w 0x40401786930046 0xbb4330402f8046 0xc2a3fcc02f0e3f 0xb0433188678b62))))) (q (q (q (q (w 0xbc0b186610dee 0x4c2017c0230ff2 0x1c823fcc163086a 0xbe01187f9005e) (w 0x354390c0db0e1d 0x3c00f81368ff3 0x22241f189a102c6 0x22a601184350ff2)) (q (w 0x123a4d7c3950701 0x26bc208846502c6 0x22a4026804b09ae 0x15841ea856b07c2) (w 0x10d422f87f91112 0xbe01780e50046 0x2a8440f82230bf5 0x1bf41ed80f104ee))) (q (q (w 0x1bdc101827114fa 0x3cc48640f18e5e 0xbc413880f101e7 0xbe017866a81e3) (w 0x1d1c09c87030701 0x9de2d6843508be 0x8c01787f982c6 0x207e64d81f8805f)) (q (w 0x168c2b485830a16 0x5e414648a98b3e 0x167c2c18c2c921b 0x29ce017866a935f) (w 0x32042d080a31889 0x15d41598caf04fe 0x29cc3334aa5893e 0x160c40f4a7387ae)))) (q (q (q (w 0x168c2cf850d0ad2 0xd1426d8378954f 0x199421b8325010e 0x2a9c2278cdd16ee) (w 0x2fb255ec6290202 0x19941d88b77071a 0x3242562c1711776 0x298c5084add85be)) (q (w 0x298e283832509ca 0x2b8622e83e107f9 0x2b7a585c0d5001d 0x13641084adf84e2) (w 0x3bc56f42118a0e 0x23dc2ae8bd09697 0xb743a88aef163e 0x25fe4bf84ba963f))) (q (q (w 0x6625a6c2dd0e99 0x22525aac8131906 0x22f45aa4b6f82c2 0x2d344ab82790612) (w 0x82c2a44b5585ba 0xedc31d4b738a16 0x2e7e19783fc972b 0x24d25e4c5590f3d)) (q (w 0x16041c0421f843e 0x5b413b49359346 0x302622f876497a3 0x1eec4904c1b8cda) (w 0x13bc34b88a715d2 0x13be34786950cea 0xc2a3ddc56707f9 0x15223a4c74902d2)))))))) (q (q (q (q (q (q (q (w 0x30b61df8c21073e 0x2e0625d8b810805 0x30f2616c1691859 0x30fa181cc2d0606) (w 0x30b616b888b04c6 0x662181c3030701 0xb7413c8957117a 0x255e06e82948333)) (q (w 0x30ce1c081691879 0x31163a88c3f8b02 0x159c16e88bb0161 0x117c62240b18ea2) (w 0x26840158a709177 0x37421a82791386 0x278c4838296988b 0x117c44489a10ade))) (q (q (w 0x32064458c8698c7 0x30e44c28a5903f1 0x139c28385650b06 0x186e2f6861a930b) (w 0x26842b788af065d 0x117c21a89f701ba 0x22be6548630865f 0x2d1249ac9851269)) (q (w 0xe024c2c1a3066a 0x5b409c4a59995a 0x32c09f4139886a 0x135a065c14f029a) (w 0x6f629181bd06a6 0x1d440c685690525 0x314070435385ba 0x117c09c8a58968b)))) (q (q (q (w 0x195c5e886b694b3 0x322e1df8c8a990f 0x23da655c31715a9 0x20a45f14cad95de) (w 0x1be2414c1a3066a 0x26925f1c84d0546 0xe9c54b4ccf82d6 0xcd437c8c1f0c8a)) (q (w 0x101c33d86790fe6 0x2a5e65586648fe7 0x307c01147f38fe6 0x1fcc33182850cde) (w 0x29cc65586e28fe7 0xa143f986810d82 0x15645ac47f38cda 0x1bd428c8a7388f6))) (q (q (w 0x19ec41f8ae90df2 0x2a5e2338a9705d2 0x22de160826f116d 0x22a422782fb0909) (w 0x243416086610202 0x119c142866f0046 0x1fcc1768a970cba 0x19323f9c66d0cd6)) (q (w 0x2cfc34786ad16de 0x271444a48a9966e 0x2a5e06e80b1138b 0x2cde0f982590031) (w 0x2e7a5b7ca970cc5 0x1d44058856701be 0x152428580188163 0x189c28e826d013e))))) (q (q (q (q (w 0x5ec39247518702 0x1ec4126841106be 0x544337875101de 0x120c24283a50766) (w 0x119c29580b1089e 0x1bec517435f8e06 0x10f41af864b00d6 0x22a4203865f16de)) (q (w 0x19943f984670cba 0x3d4136862c86bf 0x307c011864709de 0xecc31847038d1a) (w 0x2b1c0a8815f090e 0x1c9606e8a970d36 0x10f433189c50161 0xd7c20387030e4a))) (q (q (w 0x1ab2058c7f308ce 0x2c434e868f16aa 0x2c633587f306be 0xd7e06e815f158d) (w 0x18a41af891f0c85 0x119c24383b30cc2 0x198406e8ac68e07 0x1c0c0a881570c86)) (q (w 0x2c4176865f0cba 0x19b433586650fe6 0x4bc1f189988163 0x113c3b2470387fe) (w 0x2cbc3814725890a 0xb3c3144703886e 0x190c66e8155185a 0x1d942278483074a)))) (q (q (q (w 0x8c337894b09ea 0x1c940bc8285183e 0x1c0a3a8c66308ce 0x197a381cb2f0e22) (w 0x2cfc34b47f3952e 0x19ba454c6470046 0x190c59f815505a6 0x26bc2278483074a)) (q (w 0x5443f988a905ba 0x198c233852b18e2 0x1982169c65d0ea2 0x113c32f8aef0332) (w 0x197a3f9c467090a 0x1d443f98151112a 0x270a169c2d30cba 0xb4c3314751965e))) (q (q (w 0x2c6335866d0162 0x14ea169c2ff1219 0xb4c3d181d70066 0x119c32e81790e4a) (w 0x19843a8864285a7 0x1cf438147258cbe 0x19841af86428e07 0x55c0ac86290cbe)) (q (w 0x2c417682d318e2 0x2d82058c66b0cda 0xe0433d8c2d066a 0x2e043428313064a) (w 0x160416f82dd0422 0x268c3a585650ace 0xbc464a42d38a0e 0x3ce13880f31542)))))) (q (q (q (q (q (w 0xe4c24381510195 0x32e61683a5072e 0x1ab4426809b0df1 0x3cc065869b0d6e) (w 0x2f7c10883250702 0x15742838b1d050a 0x1d2c16085810b06 0x2d8204dc4671346)) (q (w 0xc4c2a4868f114e 0x32445c0826309ca 0x141c16e82df0422 0x160c2b385650e96) (w 0x245c34640cb9346 0x16ac289809b0196 0x119c4d1874b0af2 0x32e6168cdc8137))) (q (q (w 0x16ac2898c830a91 0x141c065884f0af2 0x85c00c40cb88ce 0xae40a340bb8176) (w 0x7e446985aa8423 0x85e42789030af2 0x120c1d280cb0cc5 0x1974233809b089e)) (q (w 0x8d42a4409b8162 0x32e2438301074a 0xf0c3138711029d 0xb8a15cc3970726) (w 0x55c0ac82b916e6 0x16ac28980cb02a2 0x2f7c195838108ce 0x15e428382f7050a)))) (q (q (q (w 0xb044d185810b06 0xa4420142b98e96 0xae432f43979126 0x190c38882b08573) (w 0x144c06581570cc2 0xcac23385ab05da 0x15e416082b9072e 0x268c3a5855d0ace)) (q (w 0x40410840cb8a0e 0x3cc132866105c6 0x85c14282c10176 0x190c314809f166e) (w 0x5440ac865d19ba 0x286c2418485074a 0x113c17b850708ce 0x96405d42118196))) (q (q (w 0x18a43cc80a90786 0x5440ac865f19ba 0x7e2054c44f1596 0xf0c04f8191166e) (w 0x197c66e862912fe 0x15a4565815102b2 0x2a442789030aca 0x26c065844f0422)) (q (w 0x26e33580b10a0e 0xbb435189d30565 0x2c63b2866c8153 0x2ee43c85150391) (w 0x245c32e80b10cbd 0x232c05080188163 0x6616f82d71116 0xe9434c83b70c5a))))) (q (q (q (q (w 0x1bac00c8b948143 0x198c1c080a1121a 0x12142418151074a 0x197448b82c108ce) (w 0x26c058844f08ba 0x2860b582548033 0x1ecc374863b0046 0x15e423386eb1032)) (q (w 0x28431640b18b3e 0x1a6445587b30046 0x119c2d580b10eca 0x2c6479859f0af2) (w 0x32e32c87b30c4d 0x4744a080ef0c5d 0x952065c4670196 0x232405841c982ca))) (q (q (w 0x2c604d80190cba 0x8c33785150ce1 0x119c47984848423 0x9560aa8628842f) (w 0x64058844f042d 0x1c9434740198cc6 0x2c4486866c8163 0xd7c31440b182ae)) (q (w 0x197a10bc6610c86 0xbb410b866d121a 0x31c40ab81590cba 0x2c212cc0190582) (w 0xbb41d882fb042e 0x55c2d184f517da 0x40438f40b182b2 0x10dc0438995025e)))) (q (q (q (w 0x1994321809f074a 0x18a466e8b770906 0x56433880b1089e 0x119c638815102ae) (w 0x26c00c82590cba 0x2c604d86708033 0x206210bc9170cbd 0x6ec56842599222)) (q (w 0x222c63f86608377 0x8443e885aa84cb 0xb74160846704ca 0x3ce160846701e6) (w 0x85a108c5790bfd 0x3ce04d865d01e6 0x99640c855118d9 0x26ca079c0f30cc5))) (q (q (w 0x154437a42b987aa 0x10dc599435f9032 0x10dc1fe43c392ae 0x28431945ff864a) (w 0x2862cf85670bfe 0x32a0e4c1c90c79 0xc244658759107a 0x160c40c80a10392)) (q (w 0x113c2cf85690af2 0x2c44db84850f66 0x119c00c809b0cba 0x6fc54640a181e6) (w 0x7263dd859e8197 0xccc50883d50f3d 0x21c04f8375132a 0xe041d283b70c5e))))))) (q (q (q (q (q (q (w 0x2b840e4844f0906 0xf5c39c869d064a 0xe020e4c15108ce 0x189e0078579837a) (w 0x23ca392c0d701be 0x2e82050c0a101e6 0x1bec32540f38346 0x28605086628ea3)) (q (w 0x19723b2cc4d06e9 0x2c416080a111c2 0x1f4665388788f77 0x2b1433747f38a2a) (w 0x91400c828d0fe6 0x28416080b10cba 0x304c337484d8cbe 0x9e40808c9b0552))) (q (q (w 0x119c42686610f32 0x190c05080b105da 0x1eee05087bb02ae 0x23dc2ae85810e49) (w 0x1c9624f859f15ae 0x190c0e48abd0cdd 0x14545f682ed0762 0x300c2d18bb909ea)) (q (w 0x726638815708ce 0x265409782b91421 0xef404f8437010e 0x18a45bb86430cca) (w 0x55c0e4844f19ba 0x19746018c7102a2 0x2843dd80b108ce 0x21e200cc66b0032)))) (q (q (q (w 0x2972050c8190422 0x16a457d40b18936 0x84628a8b148393 0x1dfc636840b0e65) (w 0x6ec44542b98a2a 0x1eee2d786628377 0x2472426c4790032 0xcc2427c485089e)) (q (w 0x18a421b8087068a 0x2ddc1d283b70cca 0x24742278cdd0906 0x19bc0dd884f02a2) (w 0x3c607886610572 0x2ddc22789070805 0x5844a284370cca 0x1cf44ab856f0536))) (q (q (w 0x19c407882170cbe 0x213432e866307ae 0x19c2078c66d08ce 0x3a465841bb909a) (w 0x15543cf84110072 0xe240bd8b8f094e 0x13e4241852d12b6 0x3c40dd8643075a)) (q (w 0x3c6233866d0cba 0x5d42a7849b0fd1 0x256c1c484a702f7 0x5ec256454f871a) (w 0x120c1c38383094e 0x14ac32e80f10a9e 0xbdc23c80190b76 0x3c6336846701e2))))) (q (q (q (q (w 0x9620bdc157123d 0x146a12ccba10446 0x129e2a885ab044e 0x19ba28dccbb090d) (w 0x177c0ad454f89b6 0x22fc41d80630f6a 0xcde1ed8389066e 0x12ec25e849f09e1)) (q (w 0x75c18984f502e2 0x91c03488630a6a 0x1cf409645df86ba 0x17742f882b5051a) (w 0x8fc0e7805302b6 0x14b429a88bf0a2e 0x3940a8838d0712 0xec424183370822))) (q (q (w 0xec42ef83d70232 0x197463880f118fa 0x119c23c80190b5e 0x31f400c41cf8cc6) (w 0x216c1fe45dd88f2 0x113c1d883d5066e 0x8c1588660866f 0xc4c1fe85610cde)) (q (w 0x3943218b8f01de 0x113c1af83370822 0x10f432e83b10906 0x119c1ae8479080e) (w 0x1d440e78c710bba 0x1e1a0e7cc71039e 0xf54208862901ca 0x206219bc4370bfe)))) (q (q (q (w 0xccc337879f0aa2 0xef41be837509b6 0xcdc3148cdd010e 0x281a043c437064a) (w 0x2cbc2ff8a3b0a9e 0x120c299844f0a2a 0xc9404383b7048e 0x19740dd81510cca)) (q (w 0x119c07881cf18e2 0x6ee0cd85d6810f 0x3cc5d087330cc2 0xa3c06543378a2a) (w 0x1a445db866112d6 0x19bc5dd84db0046 0x19742c48643066e 0x3c40e786650bba))) (q (q (w 0x21c3a88467010e 0x14ac2dd408798e2 0x30464285be8197 0x12d45e586610656) (w 0x136424f840b05da 0x18c19a866f049a 0x120c1c4836306d2 0x19740438c7102ae)) (q (w 0x19941d380f10a0e 0x1dc05c8380839f 0x36c00781970c52 0x2f6c5318ae101ba) (w 0xc9421b8a6509ca 0x31c40ac80f1039e 0x2cb205cc671010e 0x32c05c40f1864a)))))) (q (q (q (q (q (w 0x21c17b84790032 0x21c63881570c86 0x16bc187408788ce 0xc3c04340b9810e) (w 0x1bdc0bf86048197 0xbdc2c4866d0e5e 0x2cec3908134839f 0x197a126c08b153e)) (q (w 0x21c23c82db039e 0x3b415c863c839f 0x1ecc31786330c76 0x10dc0808718851f) (w 0x4644ac8cc90d8e 0x114007433785ee 0x1ce45978b3b026a 0x2cbc45640458d3a))) (q (q (w 0x19ba21ec6c3086e 0x3b615c866501da 0x5ac05e8045087a 0xcdc1478267010a) (w 0x12141d2844f0a36 0x6dc5684045890e 0xa3e1af86610cde 0x54434e87390499)) (q (w 0x934076866c849b 0x32c0228671051e 0x2e404383d70b12 0x32e4828045839e) (w 0x3b606d80d51829 0x198431481011439 0x3b40438159039f 0x11404380cb0cc6)))) (q (q (q (w 0xbec37b4045960e 0x3b62d78a368197 0x19c405cc0b91209 0x80c302424d936e) (w 0x1624147c6f70e5e 0x85c4ff865e8573 0x1141eb82b90e7a 0x16ec2d142b9810e)) (q (w 0xb0417f853509ea 0xec424186f7089e 0xbdc05c84790ce2 0x2a2217fc24d0572) (w 0x197c337808509ba 0x113c57583350c52 0x1cf433883b10906 0x2e415c815905fe))) (q (q (w 0x11404383d7049a 0x2a6c651866e8173 0x139c23c866114de 0x19c405c8045010e) (w 0xd7c39a866e849b 0x2e4022824d0cc2 0x13a41be40b9810e 0x93619284370116)) (q (w 0x121c15cc3a50cca 0x1c3c38c42ff810e 0x10dc532808b165e 0xae424143378cca) (w 0xef41c042b9889e 0x10dc1268ae1087b 0x5643328629064a 0xbfc15c83370cc6))))) (q (q (q (q (w 0x119c05c8045010e 0x2c240308aec808b 0x190a05cc03b066a 0x16bc5a642b9808a) (w 0x129c30d81aa85ff 0x21c0e387330986 0x3bc20a803b0822 0xcfc30585ee866f)) (q (w 0x2e419b88190356 0x1044111803b0aa2 0x71c5418aa1082a 0x119c15c80ef010e) (w 0x13a419283768173 0x6d4497873a8357 0xcde40e82a90eba 0x207419b889b17ed))) (q (q (w 0x155420484c4866f 0x2e605c86608813 0x7ee091818103f5 0x309a243c4e90f19) (w 0x31c40ab866302a2 0x19bc05c82650572 0x116022802308ce 0x24fc253c89b12d5)) (q (w 0x55c05c8045122e 0x11604382b918e2 0x29941928cc706f1 0x21e64b84370116) (w 0x2b8405cc96706f1 0xc9421b808b049a 0x15141ca83ce8573 0x9a42d780ed199e)))) (q (q (q (w 0x94c28f43cf8a0e 0x31cc2d0451b995a 0x2744605451f8aca 0x147e0b8851e8a8b) (w 0x2eec043818d0045 0x19e460486b4810f 0x2f8413b8bd10ec2 0x1954604864684ef)) (q (w 0x9de5f082770c8a 0x9dc3fc88bb0c95 0x153e0228be10136 0x1145f087490135) (w 0x1ad4604868c8b77 0x26c2dd86790baf 0x1ab22ddc04517c2 0x19e434d86b7130a))) (q (q (w 0x26c2a785bb1176 0x19522ddc04517c2 0x17762d686451812 0x16b433d8c090d85) (w 0x11417686a28c37 0x16ee38f85ba8c77 0x1adc59f81630c95 0x11940b486790d36)) (q (w 0x26c22f8acd15e6 0x26e2dd804517c2 0x2f822ddc5dd0c8d 0x6602280190c76) (w 0x1ab204dc71f0135 0x2f4464386791052 0x267c2b389df0232 0x6404d845f0a0e)))))))))) (q (q (q (q (q (w 0x321c41486448bbb 0x159c4ef85dd0c9a 0x117c04d8507133e 0xb4c33c45dd8032) (w 0x1adc56f868c85a7 0x177407782d31866 0x117c283899f0b02 0x177600c85ad0136)) (q (w 0x27942ee83030d35 0x141c4cf85810b5a 0x177600c845f0136 0x1adc35689850c95) (w 0xb744fb86790d36 0x277c2d689e50bba 0x26c283899f0ace 0x1ef22eec01908be))) (q (q (w 0x2f7c324863b8626 0x1a7434583350ff2 0x16b417686770d4e 0x141c4cf856713be) (w 0x177400c845f0136 0x1a2e19a87bc8c7b 0x19dc353869d0c92 0x27dc1cb831305da)) (q (w 0x159c4ef85dd0c7a 0x117c2d689e5133e 0x6604d85070032 0x3a04dc0450cd5) (w 0x1c14345dd8182 0x15642aa83db1292 0xd9a003c6f50df2 0xc0a31ec3650706)))) (q (q (q (w 0x141c5358c430b02 0x117c02282770c96 0x98c27742778b5a 0x16b416b83039836) (w 0x175e2d685d689df 0x13bc2cf85830605 0x19742d6845f0bae 0xc0e04d87f904ee)) (q (w 0x13be22f8c3f1885 0xcd4035891317bd 0xc0c27786ad0d1a 0x117c3fc82770cba) (w 0x1c2a13bc09b0b5a 0x29c44d08c630966 0x16b422f80dd086a 0x66433145d784f2))) (q (q (w 0x9dc22f85ad15de 0x18ea0ccc09b0032 0x1ab43258397066a 0x310c16982dd0ace) (w 0x175c0cc850714d6 0x16b422f801904ee 0x13bc18141998136 0x9de04d81990d6e)) (q (w 0x95c13b82dd0611 0x117c0cc86b71902 0x18f20ccc09b0b5a 0xb4e19a827780d6) (w 0xba43ca43038c36 0x2e243de831f863e 0x1a540358ae510fa 0x1974181868f114e))))) (q (q (q (w 0x26c0cc87f90b76 0x1a5c60486e88607 0x26c32e83030b5a 0x19c0b3862a8607) (w 0xc4c1c08365187a 0x191433a833517be 0x16042d686850cf6 0x1e4a277c45f1886)) (q (w 0x18f41c08c2102ce 0x195c003833508ca 0x29ac16086470c9a 0x1e22f8c430b02) (w 0x59c18082430c65 0xe043458c3d02a2 0x160453582c10626 0x2e02121c45f1886))) (q (q (w 0x90c33745bb980a 0x159c27780070b76 0x141c5358c430aca 0x6414e87f90606) (w 0x1e0cc809b08be 0x6400385d70c85 0x2e2418f42438136 0x2b94345866d107e)) (w 0x90c337866500d6 0xccc1990cba 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,626470506145495851097000312919),(12,76473450457213847802806359),(17,1139537711398584407),(20,70126147164364328548991125),(23,76473081499814375340114007),(34,139102515896407),(40,8523301086194295775367),(42,391835709717291015),(47,30831076779902308186267652),(57,1040442027123286151),(67,626467786099367271071049130071),(75,8412530502476195242009),(77,139103255044183),(80,77380587498691611555774512),(81,74357461319992925010387087),(82,999912927468396679),(84,74357202849376718119764033),(85,67102983830884593691656326),(88,6913040420),(90,6494042131851214160008),(92,70125741290957061465079944),(93,508966138433806377),(101,35737819324449),(103,14161494171),(104,7748474781954932375699),(118,76473450484245892672528553),(120,8449599694788474642580),(121,508963389050380329),(122,436900845800595473),(124,84122774061188),(156,77379554481078466382405785),(162,7674638251220450508936),(189,436889300391763993),(193,30225285519868054475153412),(204,626470506145563412239578628183),(208,143617668984422448746939432964),(211,56630687752199),(213,69218862422772157221511304),(221,12281241623),(222,9076838540037728886919),(228,499947391085232153),(230,77380587498735597255950484),(231,761192459597692944),(247,1819516376227160096),(248,220455974060076),(253,3726683684792017559557),(260,8892402627796626940069),(264,508963386433019926),(265,21762140573662811898560516),(267,139100905013300),(271,33852284393686771089858576),(280,1040455223679312073),(283,1819489987612450848),(294,8449568166842304110745),(298,79171347030041),(300,11732638194268325281846),(304,869298093786661009),(305,132504104681649),(306,824220861128753239),(315,40136872370201),(327,68174016340021),(335,549493036112338983),(336,454903699236519941),(340,12282282134),(344,135252212621462),(347,463901000940683272),(348,76473118411316922678583449),(349,1108009767241474203),(351,1126003273486450835),(357,563017030409134125),(359,1153054008711544977),(361,463918595274252313),(365,8265100717857529208985),(378,288262265613172780),(383,1139543209829376169),(386,1080973868241920017),(391,1153060605781155993),(401,454917444138770437),(407,626466576952114662815154118809),(408,4624936624419614004798504805015688),(411,1139527815995498665),(424,74357129229057803783684231),(425,77380587539282838114705577),(431,508963389050642505),(432,62129789771849),(438,4169401057655868891161),(450,51132190212164),(455,1071983720276877513),(459,42540427899123949468938286470893379765),(464,557139516457533563772435832965),(471,53332018462737),(481,7859218306690127929497),(487,5132046386948955325901687708000409),(491,712789),(494,1801487135586017298),(501,6778691665),(516,495452590235639891),(526,999917878962077846),(529,1013428127551529110),(542,119860794826897),(548,67103352950413652806238343),(573,56631627014151),(579,8449626716386238996644),(590,224307217989731),(592,9224480048822248685746),(595,959367338091946133),(597,1040432131183337607),(616,1071984270166769830),(618,1139534415213011140),(647,14905424110857367175174),(653,5192923329041046992433678455840937),(655,9335115475618427609141),(664,3763527634444456624153),(669,454899300049362950),(674,8523220020302766555268),(679,626470506071708857203734085656),(700,9076838540038467084423),(702,68725651243067),(706,9076816018191838306482),(710,72846304040972138493558980),(718,9335065917328211648672),(722,61029472682034),(734,213856219611140),(735,8560329682331609342039),(736,216055242866692),(737,1787951593732325385),(738,5192923327529889708911492072898728),(739,213858904293420),(740,222652312633348),(741,3318039),(742,35737685041184),(743,959366236768223379),(745,3318025),(746,990910129817288852),(748,117110606307475),(750,8993669139),(751,594280436058770428981498159121),(752,3318049),(754,3252517),(756,3186983),(758,3252519),(760,216057927548972),(761,1787976336703905810),(762,217707194990636),(763,218259904036963),(764,222105241501740),(765,224854020571180),(766,167679415926828),(767,8449599694789079015577),(769,1040453574143418569),(770,558481542260121644),(771,10773348929249242054660),(772,175375997321260),(773,3318087),(775,127005875339414),(776,999912927468372113),(777,59380406329385),(779,486444289657053225),(780,9335065928324669931654),(782,138542827675701),(783,999917878961037335),(784,2213848004917117108228),(785,2213848004917117394950),(786,8892362091552025682056),(787,74357461319995122355683460),(840,8560329635047307403289),(880,67706081564503874487107636),(890,463922444504809545),(891,4026982453),(892,463922444504735766),(893,105559626096665),(894,17531453764973553806098438),(895,1071984270166614182),(896,47832447057945),(897,66498779297091501177864244),(898,1736791),(899,1843423),(900,51682885394454),(902,8389361724),(904,10268893316),(905,7969952822025367494789),(906,119859049816219),(907,1013428673683046536),(908,972883632652992648),(909,60480052568134),(910,8117540287063797440665),(911,1491009),(913,7969682573058013659200),(914,5192923326018621713389217727815852),(915,74357498236005668642955430),(916,118209782366358),(917,8523368657784919367830),(918,8389509214),(919,3691421732),(920,9076811512942943682710),(921,60479448473622),(923,999917878962102407),(926,84122639433780),(927,135802303979668),(928,106115355779241),(929,30240126607365),(930,139103321989289),(931,77380144799410671112683673),(933,9445872508951536042172),(934,1153054008711545001),(935,968384434159108228),(937,12214247460),(938,990910129817165977),(939,100616656593031),(940,9445872497403912134830),(941,9076770979996205916295),(942,100617059377302),(943,135252212367507),(945,7822144650911939199040),(946,65894427099296369113890951),(947,1013428127148482695),(948,1013428677844189334),(949,116010759012502),(950,1139534415481462938),(951,720658413751787662),(952,999917878961823879),(953,5704810547),(954,1040442026653720711),(955,131407076188334),(956,14967087303),(957,9445746394416664862880),(958,62129319985222),(959,62129320009798),(960,968374537145335958),(961,100615582834820),(962,8892235973167320187016),(963,7969898751338826875025),(964,121508719468666),(965,508942496047562769),(966,8560320698775009566884),(967,5570527285),(968,108307264643142),(971,9298240004618901536964),(972,139100905971886),(973,32989040255012),(974,68726255132717),(975,53332153090118),(976,59380406575172),(977,454892702644117542),(978,1107986125325435030),(979,8389492828),(980,454910296507981865),(981,1153027619291398205),(982,8855464076159572877366),(983,4169401060404647960601),(984,436896997308817433),(986,218254266122244),(987,633899657538392572443447673000),(988,50583239565348),(989,141304224686144),(990,328801260268757017),(991,68725651284021),(992,10133700633),(993,8412616117598292582454),(994,68727664771141),(995,109962437271561),(996,1040432130780618902),(997,103366375415972),(998,1040433780048076967),(999,4169401049959085973529),(1000,62129789788208),(1001,8389435473),(1002,10804731912),(1003,106115557138606),(1004,454910296977907782),(1005,46733808017444),(1006,99517749108884),(1007,900799097895395409),(1008,122602056810528),(1009,247715573369208839),(1010,106115489988753),(1011,1126003273486491802),(1013,30240126844950),(1014,391851654179504150),(1015,8560320698775009263749),(1016,3726571094801937383449),(1017,7584145456),(1018,9224480046622218576019),(1019,131945757810729),(1020,1139543211977121945),(1021,4868332964281059952614886513688712),(1022,999887088206897294),(1023,999917329071923353),(1024,563017031214342189),(1025,113260906021007),(1026,8302025743298780012704),(1027,68010194893611054185111712),(1028,972895731307806868),(1029,8412530547011919970441),(1030,328789163828887577),(1031,495452589698629654),(1032,140750441848977),(1033,1153060604975915181),(1034,508946894765105169),(1035,8892267488468502978696),(1036,67077793439838),(1037,74357239914028594649227462),(1038,959367338091946117),(1039,8523233532201764487318),(1040,60480052568102),(1041,1026924081684324520),(1042,1107994922022486151),(1043,131957435981998),(1045,14161469590),(1046,7969808689242353901701),(1047,9445746394417134698656),(1048,77380144799408473029337248),(1049,563017031214735420),(1050,1040432130377367639),(1051,972865490711134341),(1052,508946894630821896),(1053,508946894631018513),(1054,127005875388591),(1056,6913015855),(1057,279802861845319149399656546308),(1058,14832083004),(1059,109408319979558),(1060,9076811516241478590614),(1061,103366240837765),(1064,1080990368634101844),(1065,9076843046387410083975),(1066,7969952822025031950489),(1067,68727060881502),(1068,124807187701924),(1070,124806717800596),(1071,968391031027835033),(1072,8892371100950437871782),(1074,1085491218207908000),(1075,1139534413736411296),(1076,9076838516396282527879),(1077,495452589698654246),(1078,7674750854956036792455),(1079,1135012671898640556),(1080,1031423832416747653),(1081,127005875413142),(1082,70126220906302428157116551),(1083,824241197932642312),(1084,62129655570480),(1085,9445602261084432236694),(1086,56631627399206),(1087,8855121781692070961176),(1088,557139516457718221803860828308),(1089,72846304040972138493558920),(1090,8855337954475728314409),(1091,140752589430960),(1092,9335065929974743187604),(1093,139101174472878),(1094,9076870068535266418886),(1095,7969952822021810364549),(1096,72846304040972138493051015),(1099,9298185943824139460677),(1100,125355601207437),(1101,12282306695),(1102,8892362091551219982469),(1103,8560329705973257527462),(1104,77380587521266241924243480),(1105,9445872513900076630236),(1106,117108257235078),(1111,7084198282787278815257),(1112,55315034729915877442945048),(1113,77380144799411771899838671),(1114,66498890031610683836121220),(1115,851278742642139177),(1116,140754468479121),(1118,103366241173637),(1119,508960089106317320),(1120,972895730905170070),(1121,131957302001829),(1122,46733808074805),(1123,609136625549358410579149946928),(1124,77380587534779238151790760),(1125,106115355779217),(1126,70126220906306276918108296),(1127,1787959290313760772),(1128,138553499312349),(1130,68916741670855888258367620),(1131,62127776047141),(1132,62129789771856),(1133,68726725288021),(1134,1153027620096835617),(1135,3173083187703512612868),(1137,990910129817329812),(1138,8412688192242479177875),(1139,1026926828717899792),(1140,53332018855968),(1141,62128917225504),(1142,135254360121522),(1143,14429905077),(1144,10805764121),(1145,140750441906209),(1146,138553499295951),(1147,9445872497403442348204),(1148,8191327264457543008388),(1149,869298094659076241),(1150,118207634522244),(1151,14429642884),(1152,74357129233564152391417988),(1154,1572919),(1156,9445872513900143411373),(1157,65289669037080275546341511),(1158,55529364168745),(1159,130299712094288),(1162,1827031),(1164,968374535333232772),(1165,68727060865084),(1167,40134926139417),(1168,360328107062009881),(1169,436900845800652817),(1170,2361457992901419450412),(1171,62129655570512),(1172,9076798001593969721415),(1173,30224768984008543076139012),(1174,109964048269367),(1176,8389435477),(1177,9076798001593969074199),(1178,77380587638373577205186729),(1179,118209782145156),(1180,33852284380175972341948432),(1181,8523395679932775022793),(1182,119861197480135),(1183,103366375415956),(1184,53329065615377),(1185,9076798001594171465878),(1186,7969952809929397239961),(1187,22542136057861),(1188,56631425687559),(1190,70126220933327874010955926),(1191,106115557138556),(1192,45944641940083268456448024),(1193,59380540940356),(1194,475422778704764485921533329460),(1195,959370086871089305),(1197,6778757156),(1198,118209782366374),(1199,436889300592959505),(1200,968391030020956309),(1201,454889953395154949),(1202,1040449725718405270),(1203,14631444679),(1204,118209782390934),(1205,117110136283270),(1206,972895723387936791),(1207,90716957876292),(1208,9076798002144061317270),(1209,968391031363379333),(1210,8560262142083443769477),(1211,70126110225840185393356998),(1212,7969952822025031950483),(1213,8523395679932774531204),(1214,6493974569610130817159),(1216,8449622216635707891860),(1217,68726255534153),(1219,9335137992517187502225),(1220,463901001544548359),(1221,2089231806845254059076751080964100),(1222,563017030878896181),(1223,123709890928846),(1224,77379554490087314904653984),(1225,9445746394416597770400),(1226,7674566192526900969608),(1227,1035950524204638342),(1228,905307647540011140),(1229,7969898762884168753285),(1230,1139534413736353952),(1232,9335065929974743072916),(1233,9445872513900143747292),(1234,139104395731104),(1235,55531511914569),(1236,1035941177416278153),(1237,4990042282926429514369593045598345),(1238,1108009217821393049),(1240,74357129233564152391721113),(1242,109413689114759),(1243,508960090515644448),(1244,508960090381033489),(1245,609136020532996765652469596294),(1246,972865490711019655),(1247,972895730502000735),(1248,972865490711117959),(1251,9335178527112722612397),(1252,824215363167903817),(1253,12684599388),(1254,8892375604550803300525),(1255,1085497268072390820),(1257,12282159236),(1258,9076770979996407218326),(1259,9076834012796655354024),(1260,1107986125593682052),(1261,1031445275377049801),(1262,106115490070673),(1263,8449622216635707965641),(1264,508946894630887441),(1265,557139516457718226752334266516),(1266,9445872506202488479932),(1267,77380144799411771564171424),(1268,8560329682331810668631),(1269,9224480049372071608498),(1270,68726054076466),(1271,990910679573217413),(1272,53330676228118),(1273,66498779337639292866560134),(1274,9445746397716005191833),(1275,8302025742199402438809),(1276,77380144799411771899830473),(1277,252556090025577527100190015492),(1278,9076883578784057082057),(1280,8781695141208057897161),(1281,132506252427473),(1282,8523368657784919343254),(1283,70126147096801536703266948),(1284,972883632652992660),(1285,999917878961578119),(1286,7933005268139210096788),(1287,71637304411861567680061588),(1288,8449581680390569533588),(1289,574468863618817452035002777672),(1290,9076811512942943682583),(1291,77379554490087314904318097),(1292,9076770979996205965462),(1293,436899747228819481),(1295,9076798002144061571207),(1296,999917878962151559),(1297,68723839262773),(1298,131957436178606),(1299,9076838537839242788999),(1300,9335137996365948010660),(1301,9335137999112780685444),(1302,328780366661992465),(1304,1040455223477985427),(1305,70126220906298579530875015),(1306,123709488177287),(1308,1764713253186938012756388855562244),(1309,8449599694788474871961),(1310,761196308224704647),(1311,8449581680389965119635),(1312,1040457421158785193),(1313,8302025743848468717728),(1314,9335178524913699397813),(1315,8781695141207319584934),(1316,77379554490087314971697305),(1317,508967235931734033),(1318,138554573168829),(1319,9076798003793396162695),(1320,508967236401635369),(1321,1040449724912705683),(1322,8892362086054467592393),(1323,1062977070777794597),(1324,633901773527669425848630911129),(1325,534855084371945943980223701127),(1326,6778798116),(1327,9076798003793396162710),(1328,1108005919353659542),(1329,76473450452711899523522708),(1330,1031441426146336915),(1331,7969898751338826875015),(1332,7969898763983680381063),(1333,9335137994716412084412),(1334,9335065929974743187652),(1336,959366238378950809),(1337,140213118358474378349418364937538652921879),(1338,727939572700690847966047551493),(1339,626466879183569567022136361092),(1340,1139548160517439581),(1341,100617461989524),(1342,55529028624425),(1343,30830006738141094351265798),(1344,1031424932129874068),(1346,99516071190662),(1347,131957436039345),(1349,4888635188481643205678709427503273),(1350,127005875388582),(1351,348489191385925354324619846342153684394153),(1352,71335183677961894102401192),(1353,88859848212345678522023942),(1354,1783487579745108009),(1356,123709689569481),(1357,12282282137),(1358,927842138821099663),(1360,51682885427219),(1361,8302034750497363517593),(1362,2821358726574874240806849203805260363081187478),(1363,633901773195632533371029479574),(1364,9335065929424987136153),(1365,116010624778388),(1366,140750441906329),(1367,1031442526463664276),(1368,59928753020998),(1369,122603734704231),(1370,1153045212618424473),(1371,68726859505751),(1372,106115489988761),(1373,88859848212345678522023959),(1375,6235720156976914792583),(1376,8449599694789079015572),(1377,74357498236005667703169159),(1380,554661822953380429376729038996),(1382,77380144799410671918325920),(1383,122609573044256),(1385,116561655931045),(1386,463926291520200745),(1387,633901773121805020831254225044),(1388,55528894382085),(1389,463893304023654407),(1390,42540427899124856495375906620619260072),(1391,463901001746030614),(1392,1139531116745236676),(1393,47833453633555),(1394,463918595274121235),(1395,495452590436966473),(1396,495452590638293065),(1398,47832447000584),(1399,9445872508950931742893),(1400,139103322218702),(1402,6644531285),(1403,423386199231766547),(1404,7969961813278951940243),(1405,423386197419933721),(1406,8301994206003068993669),(1407,4027015221),(1408,123709689569425),(1409,9445872513899338367149),(1410,1022438075987951764),(1411,6510329888),(1413,959350843269759108),(1414,9298059812248247607377),(1415,17531416839961858464342022),(1416,508967237542551600),(1417,495452587550883862),(1419,999917878961954963),(1420,55528894382121),(1421,1044931881915957381),(1422,1153060608667254963),(1423,5192923329041010049393839501123750),(1424,118211661455513),(1425,549710667369995835210221011076),(1426,8707908163811694452869),(1427,55531042127945),(1428,105565801316527),(1429,454899300049502253),(1431,990909029500002437),(1432,35738087759922),(1434,391853303446970393),(1436,463901001410486280),(1438,436899746758729745),(1440,8301994210403799998597),(1441,68723436609589),(1442,810731505945059460),(1443,549493036447842323),(1444,14647264289761727758386),(1445,3800421122591875735577),(1447,7969961814378463568008),(1448,108312298430598),(1449,1139534415213011077),(1451,1013420429359259801),(1452,16782821947026167265237107175562993670),(1453,135252212621478),(1454,968361891083747464),(1455,1842007985816510510),(1457,118209782268057),(1458,999917878962077849),(1459,135802303979684),(1460,328789163828871193),(1461,1035941177416278183),(1462,8389492796),(1464,162179173105668),(1466,53332488675408),(1468,127008694263961),(1469,1035941177416278159),(1470,14647043587536429703177),(1471,17531453733450004876681220),(1473,68723436593188),(1474,8302025743299115614368),(1475,25993897608793307228454916),(1477,8389091381),(1478,40134926082070),(1479,360328106927792153),(1480,26391433519112),(1481,59929893928992),(1483,62129789599789),(1484,30829748429675369062522886),(1485,68727664943214),(1486,1013431976379195575),(1488,62129319952422),(1489,4575080794195117850668),(1490,508950742452011053),(1491,999908529421893767),(1492,47831507476487),(1493,38552277361872608571644550916405985425),(1494,6241820754),(1495,696402),(1496,76472970819353782246613160),(1497,3154452488),(1498,1013423726350483601),(1501,1040457422299799716),(1502,1031423831544316038),(1503,55529699713069),(1504,292758166242902020),(1505,563000534983155748),(1506,824241202765029470),(1507,74357498236005667501957255),(1508,53332152991795),(1510,35737685041193),(1511,490917101146767368),(1513,7637744768021169315976),(1514,16845824150),(1515,9335083949869669654692),(1516,1783487578738401321),(1517,9335137994714801275044),(1518,30240126869509),(1519,77380587593330983257538613),(1520,1157564208629153856),(1521,463922444504735799),(1522,495452588557656105),(1523,9482765964655509372982),(1524,1085497268072390852),(1525,626467786025566774630070681732),(1526,508966136890007593),(1527,106113677393944),(1528,10805051408),(1529,12953329760),(1530,1819489987679658030),(1531,100615448477828),(1532,79169199546393),(1533,77380587521269540660560032),(1534,10805780576),(1535,123705863905344),(1536,1031427681043259561),(1539,100617059377284),(1541,1040432131384615062),(1542,1324114368224616454),(1543,10847144930335655264275),(1544,869294794445946934),(1547,1139534413736255641),(1548,8301940157310452310151),(1550,51132190195720),(1551,139104395731097),(1553,1157557610485874752),(1554,62129655119919),(1556,15101321434),(1557,88255274419400942389862404),(1559,1013428675696337044),(1560,74357793388417197140197542),(1562,4021678471983831351342),(1563,4095668111911370047540),(1564,9335097462319832473769),(1565,74357830281905344559308966),(1568,59928283234372),(1569,9335178533710396661980),(1570,626466576952114653469305274521),(1571,626466878298031264889001279512),(1572,7584186415),(1573,123160269398228),(1575,62129655259183),(1576,40133852315655),(1577,574473699433001609407595872390),(1578,1044962114592628775),(1579,508963389520404553),(1580,1112516666678870180),(1581,1035927981732978822),(1582,106114684551229),(1583,8560226109437797523465),(1584,88255274473445787856863236),(1585,626466576952128180760861802644),(1586,72846340961463739788607638),(1587,4575080794195117850661),(1588,558481542260047909),(1589,495452589698260999),(1591,436889300593090577),(1594,7416311777694326096007),(1595,8560320698774204096645),(1596,77380587593330981982445756),(1597,8560158547195238596744),(1600,9445872508950931841198),(1601,77380587593330981445533873),(1604,9445818463007429484711),(1605,9445818456959310561487),(1606,9445746396616225054921),(1607,972878135564640392),(1609,2398346974699895201798),(1611,8560329707623531487365),(1612,508967238347792425),(1613,1040432131183337622),(1614,270245118056177705),(1615,4706086072897458949499553295024261),(1616,9445872500154570506446),(1618,74357719601440902302277839),(1619,62129789837360),(1620,40134322102289),(1622,9445872508950931742894),(1623,138000991568022),(1625,508967235126427693),(1626,62127306489924),(1627,29140413915141),(1628,83569393803297),(1630,1139536062601142440),(1631,67624327618593),(1632,9445872500154771898528),(1633,75868987556423631027691686),(1634,15235211414),(1637,3557064723),(1638,76472860084831300718166161),(1641,9445746396616359346336),(1643,10847144912193109417993),(1644,1153060608667255003),(1646,139103053717710),(1648,8117540287062857785477),(1649,70126147164368727669645445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690190,get4 s2690190 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690190 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32bc29082290a91 0xe041df89d3195a 0x159c2c083970656 0x6642838a6b1886) (w 0x16b422f8019000e 0x5a433c40078136 0xf146458ca08033 0x16b400381998866)) (q (w 0x1a0a003c09b08be 0x1712114c68718ae 0x124c24c83a5121e 0x119457380190487) (w 0x16c4114835f0a2a 0x1a1433d86790d0e 0x26c22f800709e2 0x196462b86548453))) (q (q (w 0x315c35a430394b2 0x239c249431f8d72 0xed41af8c5708ca 0xc0c49083a50ce2) (w 0x199422f8335063e 0x8a404d80070cde 0xc4c1ea8a6c8607 0xe9423283630dea)) (q (w 0x5b421a84970922 0x90a18fc33508be 0x14542328ae717de 0x11418f865906be) (w 0x13d466c424388be 0x125c1d2852d0702 0x14540b68139086a 0x117c12186c70c9a)))) (q (q (q (w 0x15fc11f86088273 0x20640508259033e 0x2b744f240a19742 0x124c1d2852d09ea) (w 0x2d2c0b480a108ca 0x19c428a82d30d1e 0x27d209cc45f0272 0x117c21a835f08ca)) (q (w 0x90c169864a8487 0x19bc09c86b90d5a 0x26c00384f10606 0x1e445f541398452) (w 0x58c2478ce3074a 0x1264169864b086a 0x119462b8ae70d6a 0x1ab428a833506be))) (q (q (w 0x4e42d886b70d72 0x117c00384f10452 0xb7446441398136 0x532114c09b08be) (w 0xd7c05384650032 0x19ec1c0896b11ee 0x5bc186401988be 0x29e43c823510fe)) (q (w 0x96616e88f3123d 0x21e4442816f1999 0x4fc00c80a704b2 0x2b5c286867101ae) (w 0x13d42c085830452 0x159c4fb82dd13ca 0x26c09c845f148a 0x3941584019800e))))) (q (q (q (q (w 0x1ac59a811f0d4e 0x6434286c50cae 0x29142ae856713ee 0x6609c809b08be) (w 0xd7c23281670925 0x24841d283b50c62 0x1ab419a82430c96 0x6433c86b70d72)) (q (w 0x6604d845f000e 0x29e40781bb0995 0x145419a8be50d36 0x19e435b86b90d5a) (w 0x26c00380190b62 0x2c60bc80b08033 0x91428a8c9910f1 0x2ee27c80ba8273))) (q (q (w 0xbb458782410fa1 0x132c01b82e905de 0xcd43438515101e 0x8a606d8a068377) (w 0x6ec121c1390ce1 0x19ec09c86c68377 0x19bc00c80070376 0x19642d88a588033)) (q (w 0x2ec32e41bb8d72 0x2ee00386710cda 0xdca12ccc8d0701 0x282169c37d0086) (w 0xe94246846501e6 0x166c27a85150a5a 0x117c4ef85670866 0x16c433140a18ce2)))) (q (q (q (w 0x1d92050c0a10607 0x44415943979532 0x2ec12180a089df 0x64003865d0136) (w 0x1d1432540078cde 0x2860b48acc8033 0x1be205dc45f0331 0x1aa20cccae90b52)) (q (w 0x26a121c69d18ae 0x169c14f45218e8a 0x198c2908006853f 0x16ee0cd88468a93) (w 0x6622e2c2ed0a91 0x175e24d83351576 0x190a05dc5ad0175 0x4c2304c09b0ff2))) (q (q (w 0x1d5c30dc8371616 0x18ce0b1862b8202 0x21e2121c4350486 0x13e452e8b0f03fa) (w 0x14543bf88210676 0x2d5c31dc49b0d52 0x71c17482ef0486 0x90c31986a48487)) (q (w 0x5fc3234243886a 0xbbc19b8b0f14ba 0xcec32481c705d2 0x145424d877f1042) (w 0x13e41208878866f 0x1dfc410833b161e 0x18ce17782e90a2a 0x90c32a83370cb1)))))) (q (q (q (q (q (w 0x152400385c50c12 0x154c5ac42438136 0x208438d85ab0676 0x103a19bc2ef05d2) (w 0x103e261841514e6 0x1c6c19d8bbf161d 0xbbc17485a91042 0x17161dd8380882b)) (q (w 0x1c241ed8b2b1781 0x172428746098822 0x132419d860901d2 0x126c1768337081e) (w 0x7ea19bc2ef05d2 0x105419b80010a76 0x2dc20fdc49b05da 0x2b940cc85d708f6))) (q (q (w 0x207460388f68333 0x18415043378d3a 0xcda0ccc3350332 0x66405d868f15de) (w 0x7ec22f85ad038e 0xbb4003809b038e 0x2ee33685490486 0x7ea150c3db15ed)) (q (w 0x35c30c41fb838e 0x1b1c40e889b001e 0x18ec31986e50d32 0x11417482ef0332) (w 0x19b40fd82ed038e 0x90c05d8549000e 0x117c49a8c428177 0x7ee27482b88333)))) (q (q (q (w 0x90e40782a30995 0x16bc37282a38a2a 0x139c1e7430f861e 0x29e28a80a6866f) (w 0x1b0419a83370dca 0xc3c3514337808a 0x7ec3608335066e 0x1c02286b30ca6)) (q (w 0x2f840cc430f8176 0xcee60b86b8866f 0xcea1e7cc170d59 0x7ec1e783350546) (w 0x11400380bb066e 0x90c19a864c8547 0x16c428a88a10866 0xcdc151864b0cb2))) (q (q (w 0x11400380bb061e 0xc7e2d8831e8547 0x1454265819b1535 0xcd418f86b90d36) (w 0x2ec19b81fb079e 0xa8c00c8045000e 0x66200cc007061e 0x90429941998b5a)) (q (w 0xdc2478b0f074a 0xd7c40784cb08ca 0xbbc17486a90a2a 0x20dc58542a3866a) (w 0x1d5c21a8101185e 0xa8e21a81c70546 0x10d4151862b0d39 0x7ec22f82ed02c6))))) (q (q (q (q (w 0x2ec04d81990032 0x140443c41fb800e 0xdc120cb0f0482 0x145419a880f0996) (w 0x382151c2ef05d2 0x26042b583e319c6 0x117c21984e913be 0xc3c151864c861f)) (q (w 0x6640fd865905da 0x1c0e380190136 0x1b8200cc2850176 0xb6c06e86b305da) (w 0x6425186530d26 0xc3e02280070176 0x121a18fc5b106a5 0x2a0219bc9df0ad6))) (q (q (w 0x192c1768649094e 0x117c0fd8647063e 0x2ec0038019061e 0x1be42d4880e8033) (w 0x1ae20fdc33501de 0x1841b3430f8e8a 0x6a42f585c10752 0x145463584cb0446)) (q (w 0xcd457281fb061e 0xc3e04d8199038e 0xcee53b818f066d 0x5a42198cc104b1) (w 0x117c35c86c70b62 0x102414f42598332 0x145412187330982 0x3bc13882a504b2)))) (q (q (q (w 0x13ba12cc09b061e 0xf8c0c7800f036a 0x277c19b85610ade 0x9643a286ad0d36) (w 0x96604d845f061e 0x1a34356818d066d 0xc7c19d868e853f 0x46412c830f053e)) (q (w 0x2ec00c809b08be 0x9cc5984259800e 0xa2417c87f2853f 0xa7c12084c70aae) (w 0x329c62742f98a2a 0x145417c823b8476 0xc3e177824085f3 0x19c428a8c6b05f1))) (q (q (w 0x26c0cc81c705da 0x6412c80070176 0x18b41e381aa85f3 0xcdc332433b8d1e) (w 0x14c0a9833b031a 0x203c08f811d0666 0x2e841748240866f 0x8ee28a840d0476)) (q (w 0x8ec26582e9061d 0x14541518c6b066e 0x71c17c82ed0ce2 0x2ec04d819908be) (w 0x1e00c8259000e 0xe7c0a640198cde 0x4fc0cd84d70746 0x15b413e827b054a))))))) (q (q (q (q (q (q (w 0xa6205dc56304de 0x13d42b7831312de 0x3742d0871d080a 0x64022802e8333) (w 0x138c561402f8136 0x4ba11dc56b0ac2 0xe8445a871110a6 0x13cc41d863102c6)) (q (w 0x64356854f0376 0xc4c2b585610232 0x19e421a80dd1342 0x117c4fb8567148a) (w 0x18620ddc09b005e 0x6643cc81bb0af2 0x10d406e80190d6a 0x29141f0856b0ac2))) (q (q (w 0xbc22f89f70ace 0x1fe404d41bb8136 0x6ee17681ba8483 0x28c1d08711028d) (w 0x1e643178163019e 0x1a740cc883b05b2 0x6ec35486770d4a 0x311400c84070482)) (q (w 0x27dc2b585670ac2 0x3744d0831308be 0x66604d8435005e 0x6ee2d088c30531) (w 0x6ec30c85790f31 0xf840cc87f90377 0x15842b3856f0ad6 0x117c00c80dd13ee)))) (q (q (q (w 0x190c0ccc09b005e 0x190c3e38aec8483 0x274c64d42598332 0xa8e13c883c84df) (w 0x16b412c8661195a 0x26c017845f0032 0x73446185a284b3 0x198c22f85b105ba)) (q (w 0x117c5d88662839b 0x75a17cc09b005e 0x1992187c06b0fee 0x8940d64337966a) (w 0x20342e485ef06c2 0x19b4338824512c6 0x2ea4035811f01d2 0x190c32e83370cca))) (q (q (w 0x6425f825905f2 0xf840dd41ad8332 0x15842b3856f0ad6 0x6ee219845f1112) (w 0x25aa112c43318c5 0x89409180531122 0x16b456681510482 0x10cc017845f0032)) (q (w 0x13ba112c09b035a 0x1443144241837e 0x194072896b0cc2 0x18a2028c123023a) (w 0x54c4b5866100e6 0x6ec176865d00a2 0xbc00c82250c86 0xbe404d81ad0332))))) (q (q (q (q (w 0xbc197809a80a3 0x2fbc2ce407380a2 0x26c02280730c96 0x32b2022c051005e) (w 0x10c047407383ee 0x31ec58f816f1636 0x1f34331859d04d2 0x13842d68aef00e6)) (q (w 0xbc04d845f0032 0x1ce022811900a2 0x66604d802f039a 0x18402f85a906c1) (w 0x14202fc0ef023e 0x44460541ad8a42 0x3c02f869b039b 0x6b435a86ad0d72))) (q (q (w 0x1cc0cc80d701be 0xbc00c84bf008a 0x146a022c051038e 0x1ce27185ad078a) (w 0xdec1dc8a870ee9 0xd340dc807909a2 0x35c06f800f0333 0x138c21980730376)) (q (w 0x26c22f8019008a 0x2a2a022c051005e 0x1384656851b077e 0x101c2d6845f15de) (w 0x144017809b0032 0x1161768044835b 0x162419788b10c91 0x114028802f0136)))) (q (q (q (w 0x37c2a286488377 0x1140dd80dd01ae 0x6ee028802f0032 0x1f34330857516b5) (w 0x19820fbc2e105b2 0x6402281f7127e 0x1992022c051005e 0x12fc336867100be)) (q (w 0x25ac0e6866080bf 0x6b40dd804500be 0x1440e3802f0032 0x222411d8618808b) (w 0x1cc0cc405f8866 0x17c06b80df001e 0x11421984e308be 0x26c00c802f00a2))) (q (q (w 0x15bc50785a0808b 0xb744ab829b0ad2 0x1684259829880a3 0x255425985a080bf) (w 0x3c1c081bd0f32 0x15bc1f183e10656 0x1444d085610ace 0x162421a80dd13ee)) (q (w 0x146142845f093e 0x1ce33c8b350c95 0xb742d1850d0e49 0x14422f80730b62) (w 0x64022809b005e 0x1044232814c80e7 0xcac20183d5019e 0x444090800f02a2)))))) (q (q (q (q (q (w 0x28c64d80e50216 0x1a6c035857504f2 0xb7416c87990cf2 0x117c24f840715ae) (w 0x64022805112a2 0xbc14280730b12 0xcac25d41998136 0x26c1818198835b)) (q (w 0x15d413c89d88333 0x189c0fc41bb8cee 0x15742c185810a1a 0x127c16e8a450b46) (w 0x326c3cc8aa6839b 0x1ac13c811f01ca 0x6ec0e6864b0d36 0x15d413c82408377))) (q (q (w 0x1a6c0fbc00f039b 0x35c06f81bb0b62 0xbc028845f0332 0x1cc00c80450136) (w 0xe040de88f680a3 0x35c06f850d001e 0x2b5c2d1855d0b02 0x1ab42d882dd148a)) (q (w 0x11424f802f00a2 0x14604d845f0032 0x17c00781bd0f31 0xf8c1f0832b0702) (w 0x26842b085670ade 0x127c21a80dd13ee 0x3224661405f88be 0x127c62184d90a0e)))) (q (q (q (w 0x666176805080e7 0x100c23280cf0299 0x3c008832b1086 0x326c072810b0222) (w 0xc040a882e90146 0x1924122857504f2 0x197424f84070cb2 0x117c039802f00be)) (q (w 0x14400c80450136 0x326c072811e8023 0x44035866104f2 0xb040cc80190cba) (w 0x46017879905b2 0x9ba039c1950359 0x3a051c67704f2 0x9e43fa80cf8956))) (q (q (w 0x164c03986610aea 0x127c3cc80110b2e 0x66400c8045005e 0x1fd4434800e8023) (w 0x9e40fc858313a6 0x127c33b80a30aea 0x33a051c019008a 0x335c2f585c10182)) (q (w 0x30632484bf043a 0x168427a84b1118d 0x66c06081f90b06 0x75c0e8806300b2) (w 0x1924122857504f2 0x29ac00c849f0cb2 0x654051817108be 0xc3c01780450322))))) (q (q (q (q (w 0x5c40c881950146 0x6640088a6b0536 0x144017805f08be 0x4600c80450136) (w 0x643cc82a30cc1 0x7dc3244051805e 0x440cc80df01ae 0x11400c802f00be)) (q (w 0x6fc552405f8136 0x544072896b0cc2 0x1974035891f023e 0x440cc805100be) (w 0x26c017845f080e 0x463328019008a 0x214c37f822b03cd 0x9ec00787cd03f2))) (q (q (w 0x198a028c56304fa 0x44017845f063e 0x1c7a02fc0450136 0x44017805f1502) (w 0x15d42b840a3808a 0x14425b85950e3e 0x127c26e8c39031a 0x144600871e80a3)) (q (w 0x290464b80a307ea 0x114008802f09ba 0xdca008c05f0032 0x35c0078a99069a) (w 0x117c219888115c2 0x143401781950136 0xc9426d84b5010e 0x11424f80111776)))) (q (q (q (w 0x56449140118032 0xbe5b582a88033 0x163a022c0df10e1 0x109c20d405188a6) (w 0xf9c4d5405f87be 0x26e28e888c810f 0xfb2051c975001d 0x6740d040c18f1e)) (q (w 0x53627a898c819f 0x6662368459091d 0x686202822907f9 0x1b5437686250d91) (w 0x4433341ad8dce 0x1b720dec3d70377 0x2ef462c41f78f16 0x10741b5836f14be))) (q (q (w 0x7dc31b4225946a 0xf1445182250d62 0x12340b38151037a 0xb8c0a0813b0582) (w 0x8642488169027a 0x160422d859f0b36 0x2dac11981f883ef 0xdfc52f841d0ae6)) (q (w 0xf4429f85390cd2 0x4f40a0814303ee 0x12440b381bd06fe 0x166c2cf8219091a) (w 0x19a20a0c58108b6 0x5060de81410eda 0x50e35780110d61 0x7de090893306cd)))))))) (q (q (q (q (q (q (q (w 0xc40308271170d 0x86608e81230512 0x199a112c1bb0cd1 0x8a60a08225084e) (w 0x48a119c3d70cd1 0x8cc114423b8062 0x19b41f587d88483 0xccc0a0842d0cca)) (q (w 0x15dc1f28115084a 0x16040fc8b030452 0x9043b6813d08b6 0x9062ac8bae827b) (w 0x9661eb81150cd1 0x21ea137c2290562 0x167c1378b2902d2 0x116c114813d04b2))) (q (q (w 0x15dc334413d8b02 0x11ac11483d7027a 0x11b4114413d8b62 0x4f609e86688453) (w 0x16c409e83d70451 0x15dc08782ac827b 0x2c5c48042298502 0x109c5a9838108de)) (q (w 0x4f4334857707be 0x222a0ddc1bb0cce 0xc6c4a942598eba 0x6ee11981ba84df) (w 0x1e82151c1790f71 0xb042d183ef09ea 0xab216cc31b118a 0x5a408a814b0e2a)))) (q (q (q (w 0x6ec2bb813d08e2 0x10b42378990827b 0x12544b38b648377 0x10bc22d816d0b62) (w 0xb8e2378380855b 0x1242156c45b055a 0x5b415682f988e2 0x285a156c5b1085e)) (q (w 0x11ac0a0430388de 0x16c421683810283 0x6ec4788422861f 0xcbe2bb88ec863f) (w 0xafe2c182d7057d 0x1fba19bc2cd1939 0x164219dc19510ba 0xd4264434d89ea))) (q (q (w 0xd4e23d81210066 0xd8635083d70d3d 0x177a1b5c3d70d61 0xeb446c436f876a) (w 0xd7e233835e873f 0x12f21d0c27f04c5 0xa240b88553029a 0x1b320a6c2c9051a)) (q (w 0x273a1e3c3d70022 0xe241c243cf8a0e 0xf461ec83ec870b 0xfae08e8b7d0245) (w 0x20ba125c5fd0495 0x116424843f582d2 0x1e9a204c46b0807 0xcc08f440d89ea))))) (q (q (q (q (w 0x10bc0818768881f 0x133411785268823 0x13dc309441589a6 0x123628a8ae6890f) (w 0x129e23981630149 0x21c2209c5510825 0xf8c15d44ab84f2 0x36c20044b18b9e)) (q (w 0x1ec037800e8967 0xe9c22a848880f7 0x26e1a7809a8983 0x281a266c02b19c1) (w 0x20ca26bca11064a 0x1de421044ef8aa6 0x14062b983df12f6 0xe0215bc06b056d))) (q (q (w 0xdc090450f88ea 0x1ac0fb451b80ae 0xd3c40d452188ca 0x263c26645398ae6) (w 0x20c420483808a77 0x151602b87e28813 0x25e22a4c49f113d 0xb14067454f87c6)) (q (w 0x160e13185b48af3 0x12ca2c9c46b14bd 0x35c1ff44b3864e 0xb74526459587c6) (w 0x7fc0fe828c8b37 0x9c064800e8b3b 0x17062388b228b47 0x10822ebc0fd0841)))) (q (q (q (w 0xf7c4a18475127a 0x23fc4bd45ef822a 0x182600480e08bfb 0xc22204c4270811) (w 0xbcc49243a18742 0x8fc29a461385e2 0x95c4458c828c33 0x107c22385708c4f)) (q (w 0x15c2064c0c50192 0xffc2218501019a 0x127c2b983df0192 0x26e2b9809a8193) (w 0x151a005c00b0191 0x15dc21240c9846a 0x15c3da40cd822a 0x15dc4d8444780c2))) (q (q (w 0xe041dc84628a03 0x15c604c81488773 0x2fa2309c2ed0c25 0x25244c4462b8a12) (w 0x168429b859e8c5b 0x14de2b58a010ace 0x13122b3c5af0c4d 0xf542aa841b0666)) (q (w 0x136c11784d28b3f 0x149c2b98349093e 0x2044cc422f8a4a 0x986130860e8a4b) (w 0xd0204dc4d90135 0xd061b18369006a 0xad42c58c370e59 0x2812313c57b0e1a)))))) (q (q (q (q (q (w 0x55c313463386aa 0xa0408782ae8c77 0xd1c0d542af8aee 0x36c44741ab80f2) (w 0x12b610184ac81b7 0x182231dc63b0909 0x2d442264609801a 0x554516444d87fa)) (q (w 0xd4608983508c7b 0xcb2322c1611591 0x1e845934025804a 0x1c62323c31b09ee) (w 0xdc44d4464d8206 0x48a1b8ca190842 0x6b437944218e86 0x6543f7800e835b))) (q (q (w 0xd545e34659801e 0xabc00746758aea 0x45c0df87808cf7 0x64417082988d07) (w 0x1a1613c881e85c3 0x112c34282e10b0d 0x35c13c85cf0962 0x42c24f85750fea)) (q (w 0x3c06f84aa85c3 0x19720e6c2e1039a 0x8cc33342e189ba 0x21cc0e681150897) (w 0x6460c88bd6839b 0x1002255c61d0cc5 0x18aa258c3e10c12 0x58c0cc44dd864a)))) (q (q (q (w 0x16461c385908b0f 0x163c2e7c2b51869 0xd401987ec8c57 0xc0e0b783028d0b) (w 0xa92343c1691339 0x164c580468b981a 0x1e9c18c8c408d1b 0x14642fc83850b92)) (q (w 0x69c17885a91542 0xe1c55841a7866a 0x1cb218cc3850f4e 0x12fc003468f844e) (w 0x1a4e2388b9c800f 0x28f234ac1671769 0x37c19d469782c2 0x175e1f385d68677))) (q (q (w 0x320234cc5af18f1 0xdfc05d46e18b5e 0xdbe0e3836e8177 0xb345b682050f35) (w 0x1be60f9886e8deb 0x23a237fc3d70d9d 0xdac357470b874e 0x1c3e083800e86d7)) (q (w 0x15cc24f84db0e4d 0x1c6e06c829a8e2b 0x170238ec5ad13c9 0x58c41b81350086) (w 0x17060818411085e 0x1c861eb80110da1 0x1b6a392c5770d4d 0x1c33947218e42))))) (q (q (q (q (w 0x4433e40078cce 0x89c265467d8d12 0x11b420146898446 0xf8422c89de8807) (w 0x1c9e0aa864088db 0x36e06d856f1059 0x27da342c0310d09 0xfc239ac3e108b2)) (q (w 0x11c45054739862a 0x299a39dc42f026a 0x1e023a2c1070862 0x11c42fe474984f2) (w 0x1d1457c800e8ea3 0x1d5e21887459336 0x1d7618d838d07e1 0xfd2198c4e50661))) (q (q (w 0xfd62d983c5085a 0x1e1a347c4670d1d 0x113c3d3476182d6 0xc5c3e983688ecb) (w 0x281c00e878c862f 0x18ac3d347698ad6 0x16cc050462b8af6 0xd3c2378aa28143)) (q (w 0x1036227840c8edb 0x162a2c8c5910911 0x1dd622a8483070e 0x9b613683c910d9) (w 0x1de61d38315171d 0x193227fc4ff0c31 0x1040e2464d8862 0x1e1e03083688eff)))) (q (q (q (w 0x92a3c5c0eb18a1 0x80629685330402 0x2923c7c39d16f5 0x1bc05e83cd0726) (w 0x208c13143938132 0xf3613482dd0ace 0x197a05cc4e90171 0xf1454747918fae)) (q (w 0x1e5616e865e8f27 0x280a3d0c3890f89 0x4433947b388b2 0x1f16073898a8f73) (w 0x136624f84d91399 0x1bfa3e3c5610561 0x18cc00746ff8022 0x18ce08386328f9b))) (q (q (w 0x36e094812701b5 0x3a093c27914e1 0x1dc4de412993de 0xc423e9c0f90fa3) (w 0x1cba3ebc2dd079a 0xbc407380eb0dfa 0x28d400746fd95be 0x1f8e21088ce8fb3)) (q (w 0x319a2bec2c50af9 0x1fa615282b50446 0x108a395c1030e55 0xd1c1b947ed821a) (w 0x191434b80f88fe7 0x1d1207cc29b0316 0x2832322c43102c2 0x17ba07ec0d301fa))))))) (q (q (q (q (q (q (w 0x9d45a345ef8852 0x1d164b8832e8d2f 0x21921d0c3a10f6d 0x16323dbc65f02d2) (w 0xc4c52b458d868a 0x10cc2d989928feb 0x10401f82a88fef 0xe040b487f68ff3)) (q (w 0x116405047f78896 0x286338844b0fee 0x2823fbc5930701 0x286332867107ea) (w 0x15ec407c7a107e1 0x207e477865e9037 0xb345b682050519 0x119c47786689053))) (q (q (w 0x20c617b8626905b 0x115432f882d0c75 0x20ce2338668905b 0x199a416c82d0ce5) (w 0x3174386483d88a6 0x114c381883c907f 0x190c4188161089e 0x197c47788330cca)) (q (w 0x20c641e870c8e07 0x19ac41687030ce5 0xf3418447038142 0x197c38185af05ba) (w 0x6c00742dd8ce2 0x1c0e1e386d6879b 0x19fc32889410c6d 0x1bfc058867c905b)))) (q (q (q (w 0x1c84381882d07ae 0x15dc2f740b18b12 0x20b648481f88bdf 0xb3c05885770741) (w 0x16bc3a682dd0142 0x307c33886650d32 0x16bc55640b18ce2 0x17bc22284608743)) (q (w 0x8c3f386e10cd2 0x16bc41682850742 0x15942c089fc8743 0x28405885750742) (w 0x2c6338866505ba 0x16bc05882570611 0x243432e40b18ce2 0x1b621d0c2c10cda))) (q (q (w 0xe8405844618dfe 0x6f433443a185ba 0x32242b6895d0b03 0xe8427285071522) (w 0x16bc16e82850cca 0x19c4058888b05be 0x2c6c03c8bf68743 0x13ac12c81af18f6)) (q (w 0x222c16b82570742 0x2c633886650162 0x8da12bca430701 0x263211bc2ef17ea) (w 0x123a12cc2890aa6 0xb5e23881150d1a 0x1ad435787a90d59 0x1a6649b87cc8743))))) (q (q (q (q (w 0x1a6400781bf0ed5 0x25e04b865e837f 0x27ea34cc3c50ef5 0xd3c268451b8a36) (w 0x35c14c451d8a3a 0xb342bc46e184fa 0x1bfe08188c08af3 0x2523a6c85310e9)) (q (w 0x2de05e80b7041a 0x125a106c3050c7d 0x5bc1818b0115e2 0x48c0338bf08607) (w 0xc1618382f702a2 0xa2224bc4710db1 0xc9c62944ef89de 0x1dae1078b248db3))) (q (q (w 0x197a3bdcba706b5 0x40c50447cd928a 0x20b645e865e8fcf 0x1bfa419c061023d) (w 0x1072421c3430862 0x15ec5cd484791fa 0xd0e1a18a5a909b 0x213e28b82210a65)) (q (w 0x68233ec3d70cf9 0x197a0d0c437064a 0x81443c427d84fa 0x216e1d48368840b) (w 0x145c5cd48638f42 0x1a5a436c57b10d3 0x24942fd8617093a 0xea428a861917da)))) (q (q (q (w 0x2a543da87a11736 0x15ec43684fd16da 0x259202cc06300b2 0x61432f4063820e) (w 0xa4e149865e830b 0x197a14bc2970cbd 0xa5432f42b18562 0xb5616a865e852b)) (q (w 0x197a06ec0dd0cbd 0xa6c32f42998532 0x38614280e08537 0x197a071c28501c5) (w 0x35c32f40d381a6 0x36606c865e81af 0x197a06fc0df0cbd 0x9e432f418b8316))) (q (q (w 0x9ee13d865e84f3 0x197a0c6c18d0cbd 0xa140cb4195832a 0xa46148865e832f) (w 0x197a30bc7cb0cbd 0x215432f46199096 0x1f2e42f865e8d2f 0x197a409c8130cbd)) (q (w 0x1e6432f47dd8fba 0x212e438865e8f33 0x197a42ac8590cbd 0x208c32f485990ba) (w 0x202e405865e9047 0x197a42ec9690cbd 0x1c4c32f485f91ca 0x21b64a7865e8e27)))))) (q (q (q (q (q (w 0x197a437c96b0cbd 0x266c32f48119022 0x21d64b0865e90e3 0x197a43cca3b0cbd) (w 0x278c32f487b93e6 0x22064fb865e90ff 0x197a442caa90cbd 0xa145034889950a)) (q (w 0x223e4b9865e911b 0x197a448ca810cbd 0x1d5432f489394f6 0xb6e16d865e8eab) (w 0x197a44acaf90cbd 0x2d9c32f481d903a 0x21ce439865e9137 0x197a432c8650cbd))) (q (q (w 0x311c32f473f8e7e 0x228e65e865e9143 0x197a453cc770cbd 0x2ec32f42ff85fe) (w 0xf0e1e1865e8177 0x197a039c0730cbd 0xa14011433b8676 0x22a61428b448047)) (q (w 0x197a455c9570cbd 0x166c32f45958b2a 0x153e2a7865e8b37 0x197a2ecc5d90cbd) (w 0x196432f46878d0e 0x22b64e6865e8cb3 0x1822258c2850961 0x11432f4609850a)))) (q (q (q (w 0x6460c8865e808b 0x197a0e6c1cd0cbd 0x1d2432f47358e6a 0x1da614287688e93) (w 0x197a458caab0cbd 0x49c32f471b8e36 0x3e607c865e824f 0x197a3abc7570cbd)) (q (w 0x191432f47d78fae 0x1f1e3e3865e8c8b 0x197a370c6e10cbd 0xa1426b40db81b6) (w 0x3f607e865e89af 0x68226cc4d90cbd 0x4c3ed41a1850a 0xcc41bd4015802a))) (q (q (w 0x5b41e285b30e8e 0xcc6467811e850b 0xa321b7c52b06dd 0xbcc5bf465f82e6) (w 0x5cc1788271054a 0x10b446642a582ee 0x19642b58a108e8f 0xdcc1be804310de)) (q (w 0x11341c048b58a9e 0x15744f788a90846 0x11ac52f83df085a 0x165406284230702) (w 0x4a2006c42d001a 0x3451a83df085a 0x3543b3800e801b 0x10b41ff800d165e))))) (q (q (q (q (w 0x1fb41c0400d87be 0xf32094c00d08b2 0xf361fd83751416 0xf3420083270fb1) (w 0xe0454c893d08de 0x3422c83df085a 0x724589400d8252 0x5843eb41298346)) (q (w 0x2d4c51584d48393 0x50a1e6c00d0e3a 0xf1c0088361027a 0x1a4c35543c7880e) (w 0x113636a86e70dbe 0x4f435786930285 0x16c40a08cd28287 0x1a6c213845f02d2))) (q (q (w 0x19ac0a1869f0d42 0xf1c3394143889a 0x203434e41438286 0x1d6422d83810376) (w 0x19dc324888b061a 0x4f42d882ad1822 0x1e921e3c3e90896 0x1a431c89dd03ea)) (q (w 0x329c297406983aa 0x45403480b108b3 0x1a8c340888b0aee 0x1a61eb83c70dae) (w 0x1e9412d8bf3060d 0x1a8c4458577022a 0x6ec5fd43c78dae 0x292c34e41bb885a)))) (q (q (q (w 0x99c354862f0376 0x11c4445830d04d2 0x112c09e85b11822 0xf5c1f48069078e) (w 0x2bc2034c1430ce6 0xed424986310d2a 0xf1e35c8533074a 0xdac08a85770f49)) (q (w 0x124e394869a88b7 0x2c74212839d15e1 0x116c28584930ade 0x53c3568577078e) (w 0x1a6c1b5811508e2 0x308c22c86b8878f 0xfa433986b3078e 0x59c457864a878f))) (q (q (w 0x1acc1e3815102c6 0x10b43a243c78d5a 0x11c42bb8115078e 0x1a434d836b0d66) (w 0x88c113814307d2 0x87417782f30442 0xf7c213873080d3 0xf1e117838e8287)) (q (w 0x203a22cc563052d 0x2f3a22dc57b08a6 0xe44417449382e6 0x13a40c684bc8723) (w 0x15761f188d48a17 0x89e11c82270a65 0xa522b1c5990a21 0x86c016459584fa))))))))) (q (q (q (q (q (q (q (q (w 0x19a2016c1930976 0x1efc33e41938022 0x1df210dc67f0cf2 0xa1c0d686f10aae) (w 0x144425d81711786 0xfa425180110f3e 0x1b7409c86b0835b 0x12aa0d6c1ad0db6)) (q (w 0x113c0d686690022 0xf541ae844f0436 0xb4078833309ca 0xd1c452800f0ad6) (w 0xc941ba837d09b6 0xf7c5328525049a 0x4447a41ad886e 0xf7c0d686691682))) (q (q (w 0xd1c452800f01e2 0x2994292843706ea 0x158c14c41ad864a 0xb40d6819500e6) (w 0xd1c452800f01e2 0x13941ba856b0ade 0x2994292843706fa 0xb61f08381064a)) (q (w 0x18a2039c3e10772 0x13f429a8247087a 0x19cc32e8671074a 0xb403981a109ca) (w 0xc9405c407387c2 0x299429283e1086e 0xf7c0c940b9805a 0x118a039c0b900e6)))) (q (q (q (w 0x1cc43c86690022 0xf841ef802d1532 0xf4c0c988f4805b 0x91c27e853480e7) (w 0x19743388629076e 0xd1c66e866b0ce6 0xe5a039c07306ea 0x3c03b832508da)) (q (w 0x10dc01684b314ca 0x3c61de890a8173 0x110422280ff0ae1 0x3c466e815f08c6) (w 0x1ce03b843700e6 0x2342078c4db1465 0xd2c1a1841d19ba 0x1ce0398437020e))) (q (q (w 0xf4c09a80b303d5 0xde447a804d009e 0x1cc27482b9049a 0x299400780b900ee) (w 0xb42ff84370966 0x26641be404f864a 0x12240a8877a80e7 0x11141a580b38cd6)) (q (w 0xe0407883790882 0x17fc1d2844f00ee 0x139403983bb078a 0xb40278a650966) (w 0x12cc0078325086e 0xb65328437005a 0x19ac3218b3d0c51 0xdcc1d283c50792))))) (q (q (q (q (w 0x113c272802d064a 0x27ac2ba8752809f 0xf842218a110b46 0xd6c5dd817108c6) (w 0x13c203801111ea 0xcbc330407388f2 0x12f42b681710e5e 0x113c3d384f5096a)) (q (w 0x295466e867309ca 0x1ce0398669064a 0x19aa03bc45f0e05 0x122c0a440b980e6) (w 0xe741cd854b01e3 0x31c1c081dd0732 0x85407088a9032e 0x316425a8a11003a))) (q (q (w 0xb4192855f0ac2 0x189423683c509ca 0x6b62d987928343 0x5bc508801b0119) (w 0x265c0d684950ed2 0xf14272802d064a 0x27f2046c5b30c4a 0x1f5424a41ad893e)) (q (w 0x31402983c501e2 0x265c0078a3f018e 0x6840d6835b073a 0x13c05c862508da) (w 0x6c3b48a10818f 0x192a078c3250106 0x196c2c6808d029a 0x11b407880c70702)))) (q (q (q (w 0xc9403b80b90c4a 0x1cc02784e5005a 0x1de006866a809f 0x118a027c073009e) (w 0x298c26b80790c4a 0x13c00486090962 0x13e272802d064a 0x15ac1f18ce301c1)) (q (w 0xc9402783fd080a 0x6aa027c4e5005a 0xe04446800f0776 0x1ce272832507c6) (w 0x2361c083bb0fe5 0xc94027854f001d 0x229c2b587128173 0xc9404680b8818f))) (q (q (w 0x236272804f018e 0x11b41bf83a50165 0x127c1698445089e 0x31c007855f143e) (w 0xff4220854f09ca 0x2341f08325009e 0x48c0a881488167 0x1104222802d0c86)) (q (w 0xfc02983e107fa 0x3c0598379007a 0x153c27280c7011a 0x1bea01ec325009e) (w 0x19ac24481510622 0xa4429f853d0c86 0xe9401e878d096a 0x28441fe844f05a6)))))) (q (q (q (q (q (w 0x23423683e1001e 0xc94027854f018e 0x190a01ec4e5005a 0x13e1e48255005a) (w 0x197409180650c51 0xb41e4804f0c86 0x19a422a8b74809f 0x19601e83a50852)) (q (w 0x196a046c3250299 0x55431b40b38e4e 0x2cc00886510173 0x142c28f84b4818f) (w 0x1394192850717b6 0xe94244844f0ce6 0xf2403280c7009e 0x19ac016803d0852))) (q (q (w 0x19aa027c03d0866 0xa32032c03d0866 0xfc15940c78592 0x1e9a070c3770082) (w 0x10a433440f188aa 0x13d40784149807a 0x1bc20d0c065029b 0x2bec3d887330986)) (q (w 0x68432d80ef0d22 0xb4283814908ce 0x142a0d0c06509ca 0x68425e81710e5e) (w 0x13220d5c4e5064a 0x1b6c0d181d318be 0x3bc09441ad8cfe 0x1bc42bd87748253)))) (q (q (q (w 0x4432e84670252 0x5c40d581ad0c86 0x12d45f484bd0932 0x139401683250342) (w 0x194027803d0852 0x1ce1f080728343 0xb240b8834d0979 0x113c2728325018e)) (q (w 0x10a432880110cb6 0x20fa063c02d007a 0x9a4233848502a2 0x4432d80c70c96) (w 0xf4214802d0ca2 0x19a2063c44f00ca 0x13d42a38513156e 0x2ca0d5c2690f4e))) (q (q (w 0x27a424281511756 0x6ac36f86ab08ce 0x10a4272802d04d2 0x684032804f007a) (w 0x3b2059c44f064a 0x13c27280b30a0e 0xf421481928167 0x94c3bb837681db)) (q (w 0x16e42a6854303ba 0x10cc2728be9097a 0x2cc0768325009e 0x286c35d41ab807a) (w 0x10a43d381ad8dbe 0x3b4063803d089e 0x6ac27a80b300ca 0x13d43b286728167))))) (q (q (q (q (w 0x13941928bdb097a 0xf421988f4818f 0x27ac15387c88357 0x110c33485bf0aea) (w 0x1940d5838106b6 0xc9400e837707e6 0xf4214804f09ca 0x2cc06381970012)) (q (w 0x6ae47a85288167 0x2cc0f984dd0412 0xf4027843309ca 0xf42148193018e) (w 0x1aaa059c1a10cc2 0x192400884670c76 0x194214802d0d42 0x2cc01e844f0342))) (q (q (w 0x150c11581aa818f 0x113c3d384f50a9a 0x6ac0d6865a8357 0x3220d5c5b9089e) (w 0x66c26381d10a26 0x19fc24c89d30552 0x1c8425a8171032a 0x6ac2838bdb0022)) (q (w 0x31c0e682dd1122 0x10a4295802d06ba 0xfdc032804f0866 0xc9427280b3007a) (w 0x31e0d086608167 0xa2a064c82501c1 0x19a419980e19792 0xddc0ed82a88357)))) (q (q (q (w 0x10a402780c50356 0x65c0328171007a 0x9c19284b50a12 0x3c27280c70f1a) (w 0x316272878d004e 0x1b7c04687850d61 0x1e41bb833301c2 0x14240cb80c5036a)) (q (w 0x12d40b880270a0e 0x13c27283250f1a 0xf421480c700ca 0x1c240728cc4804f) (w 0x31c145814908ce 0x9e0328171004e 0x3a046c0f10ce5 0x13d404640c58192))) (q (q (w 0xc940138bdb097a 0x1b7a013c06509ca 0xddc199879f01e2 0x1cc27a8507003a) (w 0x2b043c684b507aa 0x13941928027160a 0x194027803d0852 0xf8c06240278166)) (q (w 0x2c1456088a70ac2 0xc9427280b3009e 0xf6063802704f2 0x48c02989b506ed) (w 0xc94272804f0222 0x14ac16e80650df6 0x21bc01380c706ba 0xf4013802d0cb6))))))) (q (q (q (q (q (q (w 0x157c0a684b480e7 0x234064886e811b 0x9e419284e5009e 0x31c0138065007a) (w 0x3a013c0ed00e6 0xf6557888f01ae 0xb24027c4550e19 0xee01d8b0e80cb)) (q (w 0x1402039c3b10a59 0x5c43ed408d885e 0x2ce25a84b70626 0x27e2062c4530e71) (w 0x65414c40c78b5a 0x3861c183f08193 0x14542a88ab30b3d 0x3c610384ac81db))) (q (q (w 0x6ea0a4c3330821 0x132a0a6c4710b62 0xb0443341978c3e 0x1a1c0b482710512) (w 0x6b61ca8ca48357 0x1f1a0ddc18b0535 0x49c44084cd0f06 0x251c2e48236824f)) (q (w 0x7760e385de83b7 0x8262bd85151735 0x16f210ac2c909dd 0x1a2a075c0e701d6) (w 0x3ac3f5811f0066 0x86e30385e30bd2 0x86a115c83d0ce5 0x2b6c0ed423784e2)))) (q (q (q (w 0x6ac09e86a0849b 0x3dc001806c84a7 0xa460af861084ab 0x110439f879508c5) (w 0x5b40218a0b13aa 0x37408389c10266 0x1972153c7550856 0x10bc3f341ed83da)) (q (w 0xace33480d90cd6 0x10bc0b68895001d 0xb4e3ca82948573 0x19a415982b90cd5) (w 0x6360c6865c8567 0x41c335816d0e75 0x20fa159c6690566 0xae611a82a7107a))) (q (q (w 0xae615c88890fcd 0xb7630c82c11061 0x10ac41e8235107d 0xacc33481610572) (w 0xd0e13e82968573 0xd2e0b8834781a6 0xb7600f87cb05b9 0x189a1a6c9cb0535)) (q (w 0xd34095841d08ca 0x2441538043107a 0x24616e810305ee 0x244037834b001d) (w 0x75c0b8864505ba 0x14c15986690572 0x294c00740918cba 0x1d3c3f0841c8257))))) (q (q (q (q (w 0x37441e881a8573 0x2640a742dd8566 0xb7616e873c8697 0x2d72106c7df0419) (w 0x24416e834d82c2 0x31bc31440918cd2 0x1974332866d0636 0x77433842dd8566)) (q (w 0xb7432e86650c52 0x7220eec2b3041a 0x24433981dd0b5e 0x7762d787d68393) (w 0xb4a16ec16b0695 0x1c6a169c0d304fa 0x312c16e434b832a 0x3c1f484790206))) (q (q (w 0x72416987950696 0x19a415980910ce6 0xa4c25785a086b7 0x106413d82bd0576) (w 0xb744658147082e 0x1bc09a83930132 0x1e541a5800f020e 0xd6c0b581dd05a6)) (q (w 0x24433982b308f2 0x23ea037c1c90cd2 0x5ac3ca806f1146 0x1be04886730392) (w 0x199a0e4c6190699 0x1be334806f054e 0x1bc44481c9001d 0x19cc16987950cd2)))) (q (q (q (w 0x1be33486450122 0xae2048c20d0911 0x3f40a880d9024a 0xb0455c41258862) (w 0xb6c134883d0e1a 0x726159806f08f2 0x1bc0e482ff0ce5 0x3c0838abe8393)) (q (w 0x77616987950376 0x11e416d84510ccd 0x6ec3878a0c854f 0xae6045864c8377) (w 0x2460a8816b0121 0xe4a0b5c2b9054e 0x1e5455c42bd84ce 0x1b4c4288b1085bb))) (q (q (w 0x12426886650e72 0x1194052814f0a4e 0xa4c0ec81df0906 0x8d43a0824f04f6) (w 0x41c15e820d05ba 0x5ac0ee80d9001e 0xb6c3ca82d30572 0x2ab2024c2a708f2)) (q (w 0x1242da874105aa 0x24418840a588f2 0x16d415380a51396 0x246024867308f2) (w 0x1d5c09289cb0375 0x124339809101fa 0x19a403781c9054e 0x34c2ca40498566)))))) (q (q (q (q (q (w 0x24608482b080df 0x3e2052c0ff18e9 0x3e6024840705b6 0x3c008843b1381) (w 0xc2c13d82630b6a 0x101c0b082951572 0x29400740fd8092 0x1be037816101fa)) (q (w 0x1c12052c7050091 0x160a07ec0490786 0x3f421d80111046 0xac55c81370616) (w 0x584037834b0c32 0xa6c07c8049080e 0x29421a87cc8057 0x122015c02b02c2))) (q (q (w 0x13f45b6404987ae 0x2db41c6858e80df 0x1e5433982c10af6 0x684360402b8056) (w 0x29a052c6a30d9a 0x272433740a7866a 0x3f60b087d081f3 0x1cf203ac0750cb9)) (q (w 0x1972015c02b0092 0x102c65a404983d2 0x15e411387eb0706 0xb141ed81771472) (w 0x27b207fc6f70e5e 0x5e413885f50bee 0xba411e85fa824b 0x5ae1778b5f0602)))) (q (q (q (w 0x275a0d0c4fd124d 0x6ee13c882d0df2 0x112a0e4ccb90cd5 0x17043fc812d01ba) (w 0x4040a884a71832 0x224c0b8887683b3 0x10d4217844a83bb 0x19ac0ec8889185e)) (q (w 0x1cf442e823283b3 0x77432e41df8202 0x14c0ac829d039e 0x7640ef8151025a) (w 0x1c1c0a741598202 0x54408882a9008e 0x21ea088c1590392 0x70c22586f910de))) (q (q (w 0xac4154882b0aee 0x19940b88b68839f 0x21bc43f81bb08b2 0x454085844b001e) (w 0x71c386844f039e 0x73e2c482f704f2 0x42c225881d001d 0x34417241d9822a)) (q (w 0x20743ee873f001e 0x15842bb844b10de 0x34613c81d90562 0x112c37c886f0e7d) (w 0xac415485770386 0x51411a81ce83b3 0x202c44c82c10796 0x20b433881bb08b2))))) (q (q (q (q (w 0x3c104886f1096 0x76408a810b0896 0x34432e82790cde 0x742085c2f70b12) (w 0x21bc14b817105fa 0x2a3408a819b0896 0x34432e810b10e6 0x72417b82790b12)) (q (w 0x3465fc811102b2 0x344339881f0b01 0x254a068c1590c86 0x332085c5030f42) (w 0x441b0411188e2 0x1d7413741458d42 0x6ee275865c82b3 0xafa0e4c02b0c85))) (q (q (w 0x21bc33341cf8506 0x76623b8a2083a3 0x9b2003c3d7000d 0x50418141dd82ca) (w 0x7a6164825883bf 0xb5a0dfc937037d 0x5dc51c420d8aee 0x8d624d83528467)) (q (w 0x197211ec25b0cb9 0x97c32e425984ba 0x61e0c3865c84b7 0x19720c2c1850cb9) (w 0x99c32e424f849e 0x97e134865c84bb 0x1972131c4e70cb9 0x138432e426789d2)))) (q (q (q (w 0x9b6271865c84d3 0x1972135c26b0cb9 0x21432e425184a2 0x226044865c810b) (w 0x1972045c08b0cb9 0x1f432e407f80fe 0x1c6038865c80fb 0x197203cc0790cb9)) (q (w 0x6bc32e418b8316 0x6c60d8865c835f 0x19720d9c1b30cb9 0x6dc32e41b98372) (w 0x6260c4865c836f 0x19720c7c18f0cb9 0x78432e40838106 0x6d60da865c83c3))) (q (q (w 0x19720f2c1e50cb9 0x7ac32e41e383c6 0x79e0f3865c83d7 0x70a0e0c1c70381) (w 0x71c27941c3838e 0x71e0e384f084df 0xa0e166849316d9 0x7aa153c18d0971)) (q (w 0x6dc26942b184be 0x10c404583788567 0x1ab401686ae8573 0x9e445542bd8d6a) (w 0xb4e13182a6857f 0xaa2159c5750565 0x1e7410f42d5836e 0xbd210fc1d703a6)))))))) (q (q (q (q (q (q (q (w 0x1540ed42d79052 0x15ec233877485b7 0x47c009828a85bb 0x6dc13481e685fb) (w 0x7600e867a85ff 0x7aa181c07f0cf5 0xf143a343118116 0xd3623d840e8697)) (q (w 0x2fa1a9c0eb0fd1 0x24e049825900fa 0x1b6212cc3d10b91 0x1b2a1adc009086e) (w 0x134307437388e2 0x4c2026c2b306ae 0x1fc57e40d581aa 0x35607d80d486eb))) (q (q (w 0xde664787f9001d 0xdf620380230e41 0x3a1bfc1b71069 0x7921c1cc8f00ea) (w 0x45c1544393831e 0x28640174397836a 0xbe2bb83df13aa 0x8bc1ca874d0145)) (q (w 0x15cc1c784db093e 0xe408f40a38692 0xb244864035806a 0xbe084802e8073) (w 0xb8424f818f0fdd 0xe661958808845f 0xa561ff87890529 0x1c8a1dbc0750e45)))) (q (q (q (w 0x1e3c0a743b98116 0x229409943bb883a 0xf0e19587ca877b 0x36606c818b0535) (w 0xa5a181c1b70605 0xf2e42f827d031a 0x4d41e9c0751149 0x316c02441358262)) (q (w 0x96c0f643db83da 0xcd40d3824287c3 0x90e0c68892834f 0x1cba1f1c24f03f1) (w 0xb141194017802e 0x162a119c72f0dee 0x3a1c2c4fd070a 0x1d403f81e1068e))) (q (q (w 0x6dc170854883c3 0xfde038897c87e7 0x79a002c0050c41 0xc744954187830e) (w 0x6ec0da82b087fb 0x6140f6440580f2 0x105e0d8804103f2 0x30ea20cc08b0c99)) (q (w 0x28a221dc2690366 0x268c2b284b515a6 0x22ca21ec2630a0e 0x4f434e444388de) (w 0x4f434f44458356 0x2312231c6af0356 0x1d2c5ef82c10626 0x98c0c684bc88df))))) (q (q (q (q (w 0x105e20b81e4890b 0x1242245c4351491 0x10d40b6848b0f66 0x3541ba83828917) (w 0x30a21c1c43502da 0x5b421a848b0806 0x7c0dc808e8807 0x63416981ed03ca)) (q (w 0x12da047c269093e 0x3a0c4c50d0312 0x1d22169c07500fe 0x3182245c1b5022e) (w 0x7fc5d244918aae 0x1cbc009885a8927 0x63427644a7802e 0x178a0f5c1e303d6))) (q (q (w 0x1f12255c60706a6 0xfac2fa44ad8b9a 0x12aa1f5c2eb05f6 0x12ae39786f704e2) (w 0x20e2257c23d07c5 0x1d0c45f405d80ba 0x175c00744b1802e 0x12d63f1811c8967)) (q (w 0x201225dc61d0ded 0xcf454944c39532 0x8d624d8235067b 0x7b20c2c18507c1) (w 0x60a1f0c25d0112 0x1bdc3978b8b059a 0x5b434c828489a7 0x2d8a142c08b0872)))) (q (q (q (w 0xca409544d7836e 0x6e41a4826d0572 0x5c10d44dd8e2a 0x114c46d83f109ee) (w 0x86e36e865104e2 0x12dc0148a4d0535 0x138624f82e1031a 0x1e640fc827b0525)) (q (w 0x1e4041800e89c7 0xa42cd829a80f3 0x127c170818d096e 0x17b460787b489cf) (w 0xa2c3fa83f089d3 0x70e11681c289d7 0x33a116c1cb0e5d 0x33e4068b8d01ce))) (q (q (w 0x2e3440680e70af1 0x39c4678bd881cf 0xdbc3e140e7971a 0xa2276c69d1076) (w 0x9ec2c244ef90aa 0x14cc1378c5489e3 0xed41b7880d1242 0x247c3324247848e)) (q (w 0x24dc0e880c884df 0xde2064c279022e 0x11c0e14117906e 0x70e1388336808f) (w 0x81e2c782070b15 0xcde35a802b0ca9 0x27c2198c3310be9 0x55c13882eb095a)))))) (q (q (q (q (q (w 0x1bdc0ab82c30842 0x1c403e800e85d7 0xbe215802e80fb 0xd645b5804303d5) (w 0x99c0c781ec8087 0x55465441eb8106 0xde602981e286b3 0x1faa256ca230cc5)) (q (w 0x34448f44f3919e 0x140e16486628a03 0x1426332870b0ccd 0x1bda096c1090259) (w 0x22fa285c72f18ce 0x14cc10080ad062a 0x12aa18ac2f105e6 0x46c1b4831d0636))) (q (q (w 0x55c24084530fd2 0x120639786f704e2 0xf441f889a707f9 0x12ae229828e87fb) (w 0x302286c1af1115 0x32fc2d5451f85f6 0x147e228851e8a53 0x1994284847d0e71)) (q (w 0x2f1426b866e8a7b 0x198c08489a50ce2 0x38a26bc22b0c86 0x4b405f80210ebe) (w 0x9ac2bb8109010a 0x2c32010c6310d72 0x24c41f83071116 0x6bc00781f9047a)))) (q (q (q (w 0xe5c5b1828104fe 0xecc1d28021065e 0x54426b84830762 0x142428f853d0cc2) (w 0x26ea010c6650c86 0x454154856f036e 0x198419783970aee 0x11e40108119087e)) (q (w 0x12ac042c2ed0043 0x307c33940938042 0xc5406280bf8ce2 0x198c33285a908fe) (w 0x3162848021010a 0x19c412f883f017d 0x31424186650762 0x214049866302a2))) (q (q (w 0xff2042c6430a12 0x1994240878b0406 0x9c404286f70516 0x8633385090042) (w 0x1ce2042c2b51745 0x1bec48f409388a2 0x24e0498664817f 0xa24145817305a1)) (q (w 0x1bdc15a850a818b 0x2c42096c3b1044e 0xa2a113c5170472 0xb5a135c28918d2) (w 0xb8425b42d79716 0x11fe26f8536862b 0xe02240c3c51009 0x5062d681410886))))) (q (q (q (q (w 0x197a05ac2510169 0x8bc0074251859a 0x110e1ef8573144e 0xb8a255c573144d) (w 0x2a1c1c942e388d6 0xabc267834f001e 0x127c0db82b30cea 0xc743c343938aee)) (q (w 0xe4e1708392863b 0x1fea204c5b30811 0x73c5e981f9013a 0x127c1178189001e) (w 0xc22235c25d05c2 0x135e08a82a90a1a 0x17d2041c083030d 0xe020c3c2c5059a))) (q (q (w 0x11c3c044df94c2 0x11e3c780cd0ade 0x33621684230fed 0x7ac25e876b0a21) (w 0x117c0a0442384ce 0x11c0a74141884e 0x1c641e987e6808f 0x58c02344bd8206)) (q (w 0xbc410040478212 0x67c11081d48a13 0x3c0838a18833f 0x7561d681a0820f) (w 0x142e0f2877f03d9 0x143637186930d4d 0x133c0f985230099 0xb842ba81b71862)))) (q (q (q (w 0x127c18a404d893e 0x133a18ac4f503e7 0x133e24f81b705c2 0x92a28fc1b718c9) (w 0x14b429a8517015a 0x2e8a056c17f094a 0x229409b417f8926 0xede1db861a8497)) (q (w 0x58c61783d3191d 0x3ec16943d3886a 0xca40c7842281f7 0xa162d98284831f) (w 0x4c454e876f022d 0x8f428843298202 0x1ab211ec1ed096e 0xd7e35c86b706be))) (q (q (w 0x7120d0c3b10341 0x3a0e2c1e7102e 0x43423541e78aba 0x12ac5f8862900a6) (w 0x24544af88bf0886 0xb8424f84b90626 0xd7433886630cde 0xbcc0c1442387be)) (q (w 0xc5618a8b6c8307 0x60e25882f10305 0x5940a7809d03f1 0x110c31f810d039e) (w 0x624189891512be 0x1ae4170849f0972 0x5c40c186ef0dba 0x276138828b0406))))))) (q (q (q (q (q (q (w 0xec424981830515 0x9c404e86f30307 0xc1ee855a813b 0x17d40f884d30bee) (w 0x15ec17986f50a62 0x27416283e904e2 0x60c375409d8a62 0x2763358271013a)) (q (w 0x3ac30082b505a1 0x13ca0c1c2030fd2 0xbcc0c381cf9732 0x2b641018183058a) (w 0x60e138878b0516 0x73c2fa409d813a 0x1bdc04e8642839f 0x86c179826a813b))) (q (q (w 0x8413885310d96 0xc720f8c09d06ba 0x1bdc0c182370752 0x2740f886e50d9a) (w 0x194c049864e83e3 0x2761ae809d03e2 0x8841738545039d 0x1084180879b03fa)) (q (w 0x276176809c83e3 0x6841d882f102fd 0xbac37b867105e6 0x1454426828e82ff) (w 0x7f60ff8cb28343 0x190c04e817f0cd5 0x5fe57f82f4813b 0x86e1d881ff909e)))) (q (q (q (w 0x1984135c575099d 0x12a2168c66f0cda 0xa1c2ab82d109f6 0x86c5cb851311ae) (w 0xd41b3421b8762 0xb1417a428780ae 0xad442782f485cf 0x86e1d8821b0926)) (q (w 0x48a180c11505a9 0xde6145817106f2 0x86e04e821b0ce1 0xd021c9c3930099) (w 0xdb40f7860b0712 0x7be0ab83b10f5e 0x3d607a846503ed 0x7be10d81ef0ce1))) (q (q (w 0xec428a8b9703fd 0x7dc15a82f483ef 0xec428a884f172e 0xe3403941f78ce2) (w 0x7dc33885150f5e 0x190c335809d03de 0x39a096c12d013b 0x12c409686f7058a)) (q (w 0x14844db40e7813a 0x39c330412d8762 0x7be049866681cf 0x45430782df04c1) (w 0x5540a8866f0c52 0x19cc1be8669123e 0xbd20fbc0e7013a 0x13fc11381ff9716))))) (q (q (q (q (w 0x39c14e81f70762 0x5ec3388663013a 0xe2c03940e7813a 0x1ac039c8bf0a2a) (w 0x276338809d01ce 0x2f7437b83530e5d 0x27433540e784e2 0x203401b8622813b)) (q (w 0x86e11c8b9083ef 0x89e035857b10c5 0x1bc204ec09d0c85 0x64c33942618e42) (w 0xb7e20983848327 0x21221a0c33501de 0x1bc42b984710f82 0x15cc39243538356))) (q (q (w 0x109c3e089d486db 0x6fc29d81e2870b 0x14e40db825d055e 0x135437886ab0c82) (w 0xd9c1b180530626 0xdb41c28333102a 0x6fe1ef842706a6 0x14e40b781990701)) (q (w 0x109c0d586f10c82 0x77c317419987be 0x77e21385b1027a 0x6641b68a150239) (w 0x109c0df83a5076a 0xd542ee41bf87be 0x15c030850d11be 0x11e45a98123023a)))) (q (q (q (w 0x24141b68385089a 0x6fe0df83e908f2 0xd9c17880ad0e5d 0x17c376833306c6) (w 0x15cc51884710886 0x198c21381ab0de2 0x77c18989e0815b 0x11e422681df89aa)) (q (w 0xed40cc435387d2 0x198c1a980ad074a 0xccc238805e815b 0x113426a831306c6) (w 0xfa423c80cb06da 0x117c5c2405f813a 0x2b402f83a50ce6 0x2740df8151013a))) (q (q (w 0x8dc0c186f680bf 0x8620ccc421015b 0x18bc0b7825d0f56 0x27465485b1027a) (w 0x156412e837882df 0x225c65483ef0c82 0x1aac36a81b70726 0x664331816f0de2)) (q (w 0xfaa0b7c05f06ba 0x6660f882c3058e 0x237c1ec8bad07a1 0xea418e8287037f) (w 0x5bc0cc8667023a 0x129c056416f80be 0x66609e8660815b 0x66437883010d55)))))) (q (q (w 0x2b604e80ad0cc6 0x2ca0ccc0cb0cc1 0x127c170852d09ea 0xc6c168866d0a26) (w 0xccc08841f18cde 0x7c41f7836307aa 0x199c1d481990196 0x27402f816f015a)) (w 0x5f8cd2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2213848004917117214724),(3,8322342999),(5,69823915677937673894011027),(6,123709488275657),(8,16980287575),(10,46732801024005),(11,37936842579973),(12,436900845800923153),(14,7932924201697455186054),(16,7933054824773782511656),(17,1139537709519003701),(18,116561655931021),(19,132506520821961),(20,70126147164364328548991125),(21,12953264180),(22,125908377215129),(23,8486470664937690030233),(26,4764934151),(28,563005483121025065),(29,21460573363691889757585447),(30,8449577176790337634356),(33,594280739692569760836153147432),(34,1031441424602669108),(35,569520428339951001955044892713),(36,1044926384022028328),(38,72544072604081780130504744),(39,8389402684),(40,563017030140862524),(42,391835709717291015),(44,37783101218971123716530185),(46,508946894630821893),(47,39879923106850516901720213980207972377),(49,8523364153085175996551),(50,68725986828341),(52,8322285615),(55,8389533756),(56,79723788034088),(57,508963389251854344),(58,84121834545192),(59,118211795820640),(60,110510717607976),(61,84122438606985),(62,80274080735272),(63,84121834528808),(65,70125113921494776686878760),(66,558481542260047916),(67,4990042282926429514364092131991689),(68,110510650499112),(69,110511187370024),(70,8302034750498168823961),(71,4888632711996585081142401992917032),(72,1108003718115303476),(73,13422567509),(75,8412152194057900466201),(77,1085494519158989007),(78,1080987066072375349),(80,123708011053128),(81,72544072604082880648913042),(82,72846230249473545282945096),(83,824220861128695881),(84,74357202849376718119764033),(85,67102983830884593691656326),(88,1139516820878655560),(89,8707908163813706997813),(90,6457081081462711713832),(91,7674566190327676338308),(92,7895855035226115022873),(93,571990867366727629550089830422),(95,864744459668365337),(96,50583239622709),(98,95509714830348250316685353),(99,76473450434700800018800841),(100,69218936119666560752844852),(102,1108009217821319318),(103,180756777189407977340477317124),(104,100609676443681),(105,84122639949876),(106,7969952807179208827027),(107,117107988783156),(108,846760851511083048),(109,7859002109165579575348),(110,117108257234996),(111,117107988668468),(112,6174711889),(113,954845044417790005),(115,117572611038313583487557657),(117,1751930493294796804),(118,9076770979989695553619),(120,55529901105197),(121,508963389050380329),(122,40878122108415084103726418137956098056),(124,1035928526119428169),(125,824242854582886440),(126,972888033383882887),(127,309519165185856489729366073385),(131,609131789255712106652380577924),(133,68727664861285),(139,7969817686545534206098),(146,20771256442958580881072569323023048741),(147,68010194893609953062494260),(148,463918594066292761),(149,8523364146484884848772),(150,4990005140187978568627219251593241),(154,7969952794534355320872),(156,62129319714857),(158,139103321989303),(160,1139543211977138389),(161,1108009217821417622),(162,139102583701558),(164,123709487784007),(166,9335065929424181928096),(172,56631627522121),(181,1842007985279541280),(189,436889300391763993),(191,2361453487102835933228),(193,2069055865525663696016383911723033),(194,8892375573758436868136),(195,1783494176009527342),(196,9335097462319832473640),(197,90718635196456),(198,125905154768936),(199,9298240002967754285096),(200,9335083949869669654580),(201,14363041916),(202,125905155432500),(203,67103352950386161659199511),(207,56628003282952),(208,508963387037114421),(211,4612149937022662271020),(213,139103321989175),(214,9076843046387410673871),(215,100617059360808),(216,96218475716648),(217,127005338427432),(218,100616522227752),(219,127005875298344),(220,127004801294376),(221,132506789158952),(222,2072663),(223,3173222816334726873092),(224,819750800901324841),(225,562980193548214313),(226,2687555616678966790126412044116633841499684904),(227,1080992019110232105),(228,12952436760),(230,127008962437172),(231,16948833462204113462208488191410880516),(232,81922609545268),(234,68727060881505),(236,118761685901447),(237,19647000108274715887550470),(238,1085478024068079751),(239,5132006767729173024900932979572761),(240,1049422835011190824),(241,792724804889280552),(242,1044931881714614312),(243,68916741670850387210453124),(244,68726725025845),(245,1031434827398684712),(246,1044931881580167208),(247,14228717665),(249,1062976521021718568),(251,1480764469891324391095824787120151),(253,463918595274367001),(254,62129789444141),(255,4611974278493910712364),(256,279807697290302658488111005712),(258,508963385963290661),(259,68727664771117),(260,8389533799),(262,68010194893611052574179473),(264,508963386433019926),(265,21762140573662811898560516),(266,563012082606809141),(267,139100905013300),(268,3173168776439746789401),(269,62125561421832),(271,2535578529552997117917126090424328),(274,16980295764),(275,563012080727564313),(276,14429905043),(277,138552692973661),(278,247727119315296265),(279,1040457422299242536),(280,1040455223679312073),(281,37782141844153106822406162),(282,54172004111704972054832653754895171609),(285,17593863954439),(286,5111761501465225093720539676082216),(288,696371),(289,1031424929914322984),(291,594281041702271853163058503697),(293,7969952794534355206278),(294,255035295092896613544600215570),(295,106114751782952),(296,68723033874473),(297,1139534415145738326),(298,46196027622608640038666204618059489286),(299,8302025744948584325280),(300,1824008432324231172),(301,132503030833192),(302,106114751537192),(303,132504104607784),(304,126458199507046),(305,132506789388328),(306,824220861128753239),(307,128108474212392),(308,132506789404712),(309,1071983720276615208),(310,128108608430120),(311,109953914503193),(315,40136872370201),(316,12282388532),(317,12550823988),(318,12013690932),(321,562979093499682824),(322,8892344063958034096168),(327,68174016340021),(328,999912926998610065),(329,103366039732276),(330,534854480019612990823908458548),(331,97867541938228),(332,846774597487591476),(333,103365100077108),(335,4362559541),(336,51682885181459),(337,454914145603985449),(338,2029380561430840123417),(339,8560320698773867495464),(340,12282282134),(342,1139534415212847257),(343,118209782268051),(344,8892375584755567099944),(345,8560329705973257527336),(347,3800358072196287201305),(348,70125630542932577147363368),(349,1108009767241474203),(350,7084238830028674629696),(351,959370087005102132),(357,563017030409134125),(359,1153054008711544977),(360,1071912793118523432),(361,84122438541352),(362,127005875159080),(363,562985141417713710),(364,77380587498685013277876277),(365,26296534892061089178263570),(366,8389402711),(367,4612194973018936098838),(368,128108608659496),(369,15101321431),(371,37781293320947864172871724),(373,3800466164085841895449),(378,288262265613172780),(380,9445746396616225120416),(382,238718269719232517),(383,72846303851798961427906600),(384,127008022913064),(385,69823399006939383589814312),(386,869298093987274777),(391,9335065929424517537985),(392,8560194570494497988648),(394,8523427176536823267368),(395,68726255329288),(396,8389206086),(399,9445746393866841956377),(401,454917444138770437),(404,7969921281981817233552),(407,14429905074),(408,17531453733450004876558340),(411,1026875694917255192),(413,1044961021926613044),(414,6612793470667000166072746921754630),(416,37783101291036415342600217),(417,90169886793780),(419,90170222338100),(421,72846340961486832418758792),(422,463926289573814279),(424,9076798001593970188423),(428,53331213099025),(429,574473699359210129510244614277),(431,72544035579977141976752192),(432,117661972742198),(437,117661972824128),(438,135804115271734),(439,1031386441974095889),(440,609136927743874817037295599753),(441,1013432525932642388),(442,8301994206003068969000),(446,1139494275454263349),(447,1040432125545472040),(449,8301994206005082398760),(455,1071983720276877513),(456,77379554463065167384600736),(459,118209782013992),(460,8449581681490282053765),(463,62129789771873),(464,68916594038346598693904425),(471,53332018462737),(475,534854478174825994559834030120),(476,65289410539440819476627496),(477,69521425955105635021619350),(478,7969952790685863182470),(481,8449577176787116400692),(483,8855477612803018834121),(485,65289853472966674903105576),(486,9335137992516717682876),(487,1139543212379906212),(488,6174711827),(489,1013427026428895272),(491,712789),(493,70126183859667699789512744),(496,8560194579840212541480),(497,869296994543566888),(505,1040457421293019176),(506,1085491219684466881),(507,6493974569610130808872),(510,27808430126415966380531718),(513,9445818456958840610969),(514,8892235973168259457064),(516,8892344071655957995680),(518,15906611325),(519,21442154643463),(520,123709488152729),(522,74357793388417197140459718),(523,70124560519167615516966952),(524,968384433756512296),(526,999917878962077846),(528,247727118711201797),(529,23112671041454596913579837691978280082776971870233),(541,9076883578784056729640),(542,633901773564567414846831263784),(546,1139534414206214216),(547,1787969185918369801),(548,67103352950413652806238343),(549,1753300),(550,9297717512285738139702),(556,135800693096500),(557,8389402709),(560,139103523487844),(561,1139534415010627648),(566,1031448024424554697),(567,77380587593330983256629301),(573,56631627014151),(575,626470506182420872690228863164),(576,8892344074404871348384),(578,8892393618947298459688),(579,563012082606710825),(581,968374534258720808),(582,508963389319077961),(584,88255274626574772458553348),(587,1026944425064693846),(590,224307217989731),(592,9224480048822248685746),(597,1040453574143393927),(598,105561505325109),(599,106115355779112),(601,74356907868122318575288452),(602,1787959292192882713),(605,138542827626549),(606,7969961830873352577064),(608,68725986893856),(609,8302025744948517216416),(614,990910679572848773),(616,1071984270166769830),(617,37782621459499023270739972),(618,1139534415213011140),(619,77380587476217599253413928),(620,1085494519158644788),(622,8523427204579470811176),(623,1108004270019035286),(624,623994323872435739229776412712),(625,1139506374780420148),(627,594281042772628935630511308840),(628,119989651124386389173518340),(629,71335183677888220447023154),(630,60453006104527779773358097),(631,574473397053909695616869638196),(632,9076816018191838306356),(640,6751837129488111837209),(641,105561505374261),(644,279807697290302656838843564048),(645,70126183859674299409661992),(646,8486470664931112648758),(647,14967038158),(653,138847336004556071919163742092154506379268),(654,8892375605649576943782),(655,72846340961463739788476456),(658,110511187443849),(660,495447640419770401),(664,3763527634444456624153),(668,8523409190731657134287),(674,328793011515498503),(691,1139543212245393585),(702,68725651234869),(704,2072790),(707,8302021240249244057753),(712,563003285909766176),(713,9076811514592278274198),(718,3557171245),(722,61029472682034),(733,109412614987874),(734,213856219611140),(736,1013428127484412057),(737,1787951593732325385),(738,132505782591689),(739,213858904293420),(740,222652312633348),(741,3318039),(742,35737685041184),(743,490927547849539630),(745,3318025),(746,990910129817288852),(748,117110606028852),(752,3318049),(754,3252517),(758,3252519),(759,118211795820727),(760,216057927548972),(761,1787976336703905810),(762,217707194990636),(763,218259904036963),(764,222105241501740),(765,224854020571180),(766,1040453574210543748),(769,1040453574143418569),(770,558481542260121644),(773,3318087),(776,999912927468372113),(777,33538796060716),(779,103366375276596),(782,138542827675701),(783,999917878961037335),(784,2213848004917117108228),(785,2213848004917117394950),(789,563000535251583022),(790,463924641380319239),(793,8523368657784918974599),(797,4612122919274463789081),(798,436889297707253777),(803,563012082606973001),(812,70126147164364874680680500),(826,8560329705974398378119),(833,1040449723704950919),(834,47832446869511),(835,139103321989172),(836,6912786479),(837,88859811125191751070040070),(838,74357239914028594581651601),(839,68725987008559),(841,123709488275639),(843,7969952822025031721012),(880,959370085729984564),(890,68723168157741),(891,4026982453),(893,105559626096665),(894,463901001746030617),(895,972895730905170073),(896,47832447057945),(897,139103255052384),(898,1736791),(902,8389361724),(904,10268893316),(906,1040457422434017446),(907,1013428673683046536),(911,1491009),(913,7969682573058013659200),(917,8523368657784919367833),(918,8389509214),(919,3691421732),(922,1013430326977044532),(923,999917878962102407),(933,9445872508951536042172),(936,1040455223477985412),(938,990910129816936500),(941,9076770979996205916295),(943,135252212367507),(944,7969898769480768733329),(945,7822144650911939199040),(947,1013428127148482695),(950,8523409190181364228249),(952,999917878961823879),(953,5704810547),(956,436895897998401561),(961,100615582834820),(965,40135865606151),(967,126457260597391),(968,106115557081140),(970,139101174472756),(971,9298240004618901536964),(972,139100905914420),(976,8389607493),(977,454892702644117542),(979,8389492828),(980,454910296507981865),(981,1153027619291398205),(982,8855464076159572877366),(986,218254266122244),(987,132506252222516),(988,14295203927),(989,141304224686144),(990,328801260268757017),(991,68725651284021),(992,10133700633),(997,968391031027605556),(998,7969952809927987896372),(999,4169401049959085973529),(1000,972888031169290375),(1001,7969898751338826883204),(1010,106115489988753),(1011,972895729965277332),(1013,30240126844950),(1016,3726571094801937383449),(1020,12282044551),(1022,999887088206897294),(1023,999917329071923353),(1024,563017031214342189),(1025,113260906021007),(1027,68010194893611054185111712),(1030,328789163828887577),(1031,68727664771157),(1032,140750441553972),(1033,1153060604707446836),(1036,67077793439838),(1037,8389361749),(1039,14429904948),(1040,60480052568102),(1043,131957435981998),(1044,8389042221),(1046,103366039478324),(1047,9445746394417134698656),(1049,40133852315653),(1054,116556621946973),(1056,6913015855),(1057,118211393167513),(1058,14832083004),(1059,8191327264457341583492),(1060,9076811516241478590614),(1062,8389533806),(1063,7583957039),(1064,1080990368634101844),(1065,9076843046387410083975),(1066,124807187562548),(1067,68727060881502),(1068,124805576818740),(1070,118209782136884),(1072,8892371100950437871782),(1073,563017031214505992),(1074,1085491218207735860),(1076,68727664943151),(1077,495452589698654246),(1078,106115556671540),(1079,117107988676660),(1080,7969898751338826735668),(1082,968391028007673908),(1086,56631627399206),(1089,72846304040972138493558920),(1090,9335065929424986906676),(1091,140752589430960),(1095,968391031362986036),(1101,135802303840308),(1102,8892362091551219982469),(1103,8560329705973257527462),(1104,626466878298031200566765748248),(1106,117108257235078),(1107,8560320698774203703348),(1110,8892375604550803234868),(1112,116009483796532),(1114,574473397201542205999301558324),(1115,851278742642139177),(1116,140754468479121),(1119,508960089106317320),(1127,1787959290313760772),(1131,62127776047141),(1134,1153027620096835617),(1135,3173083187703512612868),(1137,990910129817329812),(1141,62128917225504),(1146,138553499295951),(1148,8191327264457543008388),(1150,118207634522244),(1154,1572919),(1158,55529364168745),(1162,1827031),(1164,968374535333232772),(1165,68727060865084),(1167,40134926139417),(1170,2361457992901419450412),(1172,9076798001593969721415),(1174,109964048269367),(1176,8389435477),(1179,118209782145156),(1180,33852284380175972341948432),(1181,8523395679932775022793),(1182,119861197480135),(1184,53329065615377),(1187,22542136057861),(1188,56631425687559),(1190,70126220933327874010955926),(1194,475422778704764485921533329460),(1197,6778757156),(1198,118209782366374),(1202,1040449725718405270),(1206,972895723387936791),(1210,8560262142083443769477),(1211,70126110225840185393356998),(1217,68726255534153),(1219,9335137992517187502225),(1222,563017030878896181),(1223,123709890928846),(1226,7674566192526900969608),(1234,139104395731104),(1238,1108009217821393049),(1244,508960090381033489),(1247,972895730502000735),(1248,972865490711117959),(1251,9335178527112722612397),(1252,824215363167903817),(1258,9076770979996407218326),(1261,1031445275377049801),(1264,508946894630887441),(1267,77380144799411771564171424),(1271,990910679573217413),(1285,999917878961578119),(1289,574468863618817452035002777672),(1292,9076770979996205965462),(1295,9076798002144061571207),(1298,131957436178606),(1300,9335137996365948010660),(1304,1040455223477985427),(1315,8781695141207319584934),(1318,138554573168829),(1319,9076798003793396162695),(1320,508967236401635369),(1328,1108005919353659542),(1332,7969898763983680381063),(1338,727939572700690847966047551493),(1340,1139548160517439581),(1342,55529028624425),(1343,30830006738141094351265798),(1347,131957436039345),(1350,127005875388582),(1356,123709689569481),(1360,51682885427219),(1370,1153045212618424473),(1383,122609573044256),(1386,463926291520200745),(1388,55528894382085),(1391,463901001746030614),(1393,47833453633555),(1398,47832447000584),(1400,139103322218702),(1402,6644531285),(1407,4027015221),(1408,123709689569425),(1411,6510329888),(1415,17531416839961858464342022),(1417,495452587550883862),(1419,999917878961954963),(1420,55528894382121),(1424,118211661455513),(1434,391853303446970393),(1436,463901001410486280),(1441,68723436609589),(1444,14647264289761727758386),(1447,7969961814378463568008),(1449,1139534415213011077),(1460,328789163828871193),(1462,8389492796),(1468,127008694263961),(1473,68723436593188),(1477,8389091381),(1478,40134926082070),(1479,360328106927792153),(1481,59929893928992),(1489,4575080794195117850668),(1492,47831507476487),(1494,6241820754),(1495,696402),(1497,3154452488),(1503,55529699713069),(1510,35737685041193),(1514,16845824150),(1516,1783487578738401321),(1517,9335137994714801275044),(1518,30240126869509),(1520,1157564208629153856),(1521,463922444504735799),(1522,495452588557656105),(1523,9482765964655509372982),(1524,1085497268072390852),(1528,10805051408),(1529,12953329760),(1532,79169199546393),(1534,10805780576),(1535,123705863905344),(1550,51132190195720),(1554,62129655119919),(1557,88255274419400942389862404),(1572,7584186415),(1580,1112516666678870180),(1582,106114684551229),(1584,88255274473445787856863236),(1587,4575080794195117850661),(1589,495452589698260999),(1591,436889300593090577),(1607,972878135564640392),(1609,2398346974699895201798),(1613,1040432131183337622),(1615,4706086072897458949499553295024261),(1627,29140413915141),(1637,3557064723),(1646,139103053717710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690190 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b633181ab03bd 0xe842ed836f02b9 0xd7423c81ab01ce 0x22e431740cb923e) (w 0x198c09e85b109da 0x27405684630196 0x94c35840ad86ba 0x27402f80ad0197)) (q (w 0x39419989d4815b 0x1354189811f0f7a 0x29fa073c06b084e 0x2e3414f8037019e) (w 0x2da40bb8173101a 0x15cc0734037848a 0x17c01b80ac819f 0x2e2c0e740378ce6))) (q (q (w 0x20042a2842105e6 0x13dc168405f8af6 0x8741108c250a4e 0x39e3498660815b) (w 0x1740ae411180be 0x17e40e785e1002e 0xbcc37a8b8b0f16 0x7fa0b7c47900bb)) (q (w 0x14e42bd8801015a 0x11e4088816f0a1a 0x73a056c42707be 0x5be37b878b059a) (w 0x16dc386844f05f1 0x162405682f70592 0x19a40888151084e 0x176176805c815b)))) (q (q (q (w 0x44633783010cc1 0x44202fc03700be 0x27423c805f00ba 0x274056844b006e) (w 0x2e2c198405d806e 0x2b61388cb700bf 0xde02e8227006d 0x57412282c903ed)) (q (w 0x2e2c08f85f90bc2 0x2084630405d80d6 0x12d422381a904ea 0x17d45d185e50bda) (w 0x86402b8061056a 0x8620bbc5150246 0x11e4034817703fa 0x18431041778a2a))) (q (q (w 0xa320ccc12300ae 0x6a60fe859d040a 0x5dc04e41df8a2a 0x118c36a4177806e) (w 0x5fe042817e83e3 0xec26341a18342 0xbec144403b898a 0xba4176803b0aae)) (q (w 0x11e403485150342 0xdc04e85150352 0x9cc01d417782ee 0xee04282890aae) (w 0x5da065c0cb0dbd 0x132a0bbc0370412 0x188a0d0c339034a 0x14540d081a5810a))))) (q (q (q (q (w 0x6860ef847900d2 0x14540d083a914a1 0x6860bb8037013a 0x2e2c02e815305e9) (w 0x15ec400821b123e 0x5dc0d0806b0dfa 0xde01b809d08f2 0xdc02ec37d0ce5)) (q (w 0x17b453a87b482ef 0xbd409c8b0e8343 0x155c1448069056a 0x12340ef886b18d6) (w 0x11e40bb81fb0a2a 0x218a04ec037013a 0x12ba0bbc57b00ce 0x6a6155830704fe))) (q (q (w 0x2fc42ba81b70cc6 0x1bc16081770cc2 0x7a20bbc5310cde 0x20320bbc17709fa) (w 0x6842fa8bd90446 0x2cd45d4811f01d2 0x2e2c0bb806b04a2 0x20a434482f482ef)) (q (w 0xd0419a81a19716 0x155c24641e982ee 0x5dc0f482c90512 0xde3388037013a) (w 0x2b204ec4ab001d 0xcd418c417785e6 0xde01b864283d3 0x156c345840b06c9)))) (q (q (q (w 0x17dc00080170026 0x17b4397827109a6 0x50a009c6f7030e 0x50e2bb8b53126e) (w 0x1cbc5c580ff0249 0xbd207fc2f30386 0x15ec40080590436 0x5541d980f480b3)) (q (w 0x80c176860481eb 0x1b2a092c6f70e5e 0x19820fbc6cd0042 0x15b434141fd824a) (w 0xac40f2801d0cea 0x760db826904be 0x96c28f42058cc6 0x332c10cc17105fe))) (q (q (w 0x15c03080e511be 0xa74091811d00a6 0x814335815704d2 0x19a40fe80370cde) (w 0x199c16c866c844f 0xd742d6843d0b5a 0x9a40db851d15e2 0x19bc3498673006e)) (q (w 0x17433481fd044e 0x66c199886083fb 0x5c418981d30f7a 0x1ac28383cf17d2) (w 0x269453e86b483a7 0x198448f817b02a2 0x5ee0fe80370cd6 0x1fc403589470a35)))))) (q (q (q (q (q (w 0xb3a113c1791996 0x16bc314895d116e 0x66c11381550df6 0xdc0e9866d0fe2) (w 0x74c0bd866b053a 0x19a433781fd006e 0x19b43d4866682f7 0x5ec33480cf03a6)) (q (w 0x19cc0fe80370cde 0xc0b740cf80ba 0x61c2fb855b0be6 0xbcc13886f7058a) (w 0x60c027416f8af6 0x13c1f4816e809f 0x1e2c1fe404f85da 0x13c0fb872f08a6))) (q (q (w 0x33c33586f506ba 0xb342828b6c809f 0x13e027866082df 0x5ee33782050cd1) (w 0xe34386418380ca 0x1acc0cdc2c9131a 0x60c37186d7003a 0x33c2bd8037009e)) (q (w 0x1ac1418176809f 0x5de02780cf0cc2 0x7fa0c1c4550af9 0x74e0358bb30506) (w 0x33c14e857b0336 0x1eaa027c04f02ee 0x16cc12f817797e6 0x11e401b86630dee)))) (q (q (q (w 0x13e330804f05da 0x13e027817b006d 0x1c342bd838d1319 0x66c027417b8592) (w 0x7fa027c0cf0af6 0x33c5d98283015a 0x15ec0cd804f00d6 0x14c4330404f819e)) (q (w 0x119c1bf40ad809e 0x19aa0fbc66b0cde 0x7dc02741fd8d1e 0x97c44340ad815a) (w 0xdc05686630b66 0x2b459a81d2815b 0x33c0bd804f019e 0x19e03380f4809f))) (q (q (w 0x97c2d784d70cc1 0x198c01b86690ce6 0x126c4c140ad851e 0x33e179883309a6) (w 0x46c00b83a706d1 0x17d425a80cf119e 0x3d65a186f505e6 0x57400b83ab06d1)) (q (w 0x178425a88cf0236 0x2e2c2fc85f5019e 0x3d400bc6f505e6 0x155c62e8288819f) (w 0x97c5f882d71082 0x13c1ac8037019e 0x5a067c66b015a 0x5dc144401788f2))))) (q (q (q (q (w 0x11e417a88410aae 0x97c4148b8b0b66 0x13c01b80cf002e 0x208200bc663015a) (w 0x1794630849b0b4a 0x9d406185f5161e 0xbb40cc88df0586 0x18402b85cd023a)) (q (w 0x15e17781570246 0x423d84911291 0x1794223811f01ee 0x19ac1e6866680c3) (w 0x31841608159089a 0x1840018275000a 0x17e42fa85cb0bca 0x1600b804f006e))) (q (q (w 0x5c027805700d1 0xa7c02b82ed000a 0x16334804f002e 0x2fe43398471130d) (w 0x39c33383ed089e 0x156400b80370cd6 0xb1c2e686690512 0x5c02b82ed000a)) (q (w 0x1600b817b009e 0x1a00bc1450d55 0x16027800503d2 0xde0b9859d16d1) (w 0x67c01b83390349 0xce431182fb00d6 0x1ac0cf8037123e 0xa242ab894880af)))) (q (q (q (w 0x15c13b40618c46 0x15c16482e680af 0x47c37e819f00c2 0x14027803700d6) (w 0x80c39740058c86 0x1a1418b40378dee 0x4c0c085f509d2 0x15ec179872f1716)) (q (w 0x15e087875e809f 0x18611082230f45 0x2b617a8ba30ded 0x2bfa067c51305a1) (w 0x19b2056c0ad010a 0xb44413866107e6 0x87429582f30cde 0x8ec08e40f5815a))) (q (q (w 0x5161368a468237 0x5660db85750351 0x1b320b9c0cb0dad 0x145c1cf417783e2) (w 0x2b607a80ad00d2 0x106c1bd83e700f1 0x10b41188a9908e2 0x1e61a4826d0ae6)) (q (w 0x474091811b04a9 0xeb45c9852c81eb 0x6dc33040cf819e 0x19a40a286648303) (w 0x516289866f0302 0x55c17680cf073e 0x14bc27c8c60819f 0x3dc124805b04ea))))))) (q (q (q (q (q (q (w 0x4742e585d301ea 0x6062f2811b0246 0x5140c084690a51 0x17e42fa861505da) (w 0xbbc067829f0bf6 0x1a72056c005015a 0x198a067c6ad003a 0xa3c0a2c6610162)) (q (w 0x1aec00e86aa8303 0x19bc14781810dbe 0x60605680050ce2 0x1b1435b83f50dc5) (w 0x69648a86028333 0x1e4359801d0d45 0x15b464d8a24803b 0x227c08a84d1129a))) (q (q (w 0x1aa41368349036e 0x6a636386ef0dba 0x10920e9c7c112c9 0xc4c23f8377159e) (w 0xa241f7844f0582 0x237c13a80c307a2 0x46c029801501ca 0x74c3338123023a)) (q (w 0x25320e9c34904d2 0x6dc08a851d0a1e 0x19941a481d30d56 0x19bc334826906da) (w 0x6a60ab82ed0352 0x1b1c36e80790dc9 0x332c10c86a283a7 0x14c00a88df0696)))) (q (q (q (w 0x474091811b01ca 0x11c44f341f784d2 0x80e3518be703ff 0x96c04184710151) (w 0x45428f894d0ada 0x54410181b70566 0xd242b9826903ee 0x199433981a50cce)) (q (w 0x19bc176866903a6 0x60405680050352 0x2a61f9869e8107 0x2b635780b10d3d) (w 0x20a054c0a90d9d 0x14332405d80ba 0x17601b805c8107 0x4f6335813d0cc5))) (q (q (w 0x19a202ec05d0221 0x174011c2610046 0x11dc308405d8ce6 0x24e04986bc8303) (w 0xa8a0d4c5ef0cc1 0x6041e3866d08a2 0x199c314811502ca 0x53a0e9c9410a56)) (q (w 0xe3c1e383a308ee 0x140e980b083ef 0xc3a0e9c6610cc6 0x1a6c35185b1063e) (w 0x4f60d281d3027a 0x12742ad85a7160d 0x76c13a80c31632 0x5ac08e81230062))))) (q (q (q (q (w 0x20c02e813d02ae 0x33202ec1250cde 0x19841b6866b022a 0x176092808300ba) (w 0x20e35280b10d69 0x19cc011805d0ce5 0x1fac1168aec8047 0xa8416d405d81de)) (q (w 0x1992092c46702ae 0x77c01d413d8352 0xeb4427403b8a2a 0x696011803b02d7) (w 0xa2427582c114f1 0x904059c0b30aca 0x19c404181a98a0e 0x140d2814483a7))) (q (q (w 0x1bf409e4145851e 0x19a40028023028a 0xad406241a58022 0x32dc07586f70c02) (w 0x199a062c27115be 0x5ac04240eb834a 0x154c23e8818810b 0x23ac04282890182)) (q (w 0x21601180eb03be 0x19c40e984e50105 0x20c1908ad48107 0x3140498085015a) (w 0x140118145034a 0x9d411a8c608107 0x17b407a80f700b6 0x174c2e5860b0bca)))) (q (q (q (w 0x48c08d85f90bea 0x55c14f85cd023a 0x20c175840705de 0x16e2c080050046) (w 0x91428a83ad0a65 0x2b6002813c810b 0x6a2060cccb0499 0x199c338866d09ca)) (q (w 0x3040bc80ad0126 0xbb40ab8005010a 0x2b602d80830046 0x1b2c18987730165) (w 0x9c5ed84e50a0e 0x1b740b8817908c2 0x49404280c10d7e 0x8c00280ad02ae))) (q (q (w 0x1b0202dc05b0106 0x1dc041c6ad088a 0x904615828a80ef 0x1a6c0a686a2810b) (w 0x2f840ff86b2815b 0x20c05686710162 0x9640618bac815b 0x2142f185e70b7a)) (q (w 0x15fc0348c66810b 0x30c66582890ab6 0x21446f849b04ea 0x474091811b002a) (w 0x2b4034803a8163 0xd41a6887c8077 0x2c40a8803a8167 0x1dc0bb8407051e)))))) (q (q (q (q (q (w 0xf5c00881f08077 0xec03bc70302e6 0x1bf42f786a28077 0x6fa041c083001a) (w 0x1bf408e811b128e 0x77c034817e8163 0x2c40a886fd015a 0x101c01d808302ee)) (q (w 0x1de176803b80ee 0x3dc17e85570679 0x182c2e580030002 0xa7c2f885eb0bf2) (w 0x252420784c88003 0x9d42e48035806a 0x178c0008c610aae 0x614f85f90b8e))) (q (q (w 0xd446f8213023d 0xa342ab827502fa 0x173416381530512 0x182c19e40018002) (w 0xd62f885eb0bf2 0xec20380770001 0x2efc05980348107 0x126c01d8407053e)) (q (w 0x8c02d80770106 0x2efc01a4077800a 0xec1778076806b 0x1de011800500b6) (w 0x2cc24d829f0069 0xf5c17682ef0002 0x16c01d8077044a 0x212000c0050046)))) (q (q (q (w 0x47409180150062 0x1af40a1869c802b 0xd600686668063 0xec176866b0062) (w 0x31c23784968063 0x19c42d6831f15e2 0x19ac20386650272 0x172203bc03b0062)) (q (w 0x126c19180b31996 0x2f342fc807702f2 0xec0348031053e 0x8c02d80010b02) (w 0x1faa000c673000a 0x73c02f88cf0066 0x8e37b81871716 0xc56c85f31691))) (q (q (w 0x9c441481870046 0x116c2bd82f30dee 0x21a417a40318002 0x20a45c5857b0067) (w 0x16e08886688077 0x1a3c16b40318062 0x19400080310a62 0x1b402f40318002)) (q (w 0xbcc24d8ad90c5a 0x712034c6f504e2 0x97c04481dd0792 0x19b401386af0c6a) (w 0x19c422d81bb00d2 0x7540b8815102aa 0x17d439785d1096a 0xbcc14e84bf0b8e))))) (q (q (q (q (w 0x1a63328b430dea 0x16ec4ea406d8076 0x10a42bb849b0552 0x19a4330866d022a) (w 0x1a40368671004e 0x1400080310cca 0x199c41e880e8063 0xc400080698af6)) (q (w 0x416e800100ca 0x20a417980228063 0x1b6000805b0047 0x1b6036842100b5) (w 0x19a433281f70cd9 0x2b6417e80e50cde 0x14ac0a882710046 0x1b4002800100b6))) (q (q (w 0x1afc06786c480b7 0x1de0cc86da80db 0x17cc041c4571035 0x17d4001849d0ab6) (w 0xbcc0118ad90bf6 0x2e2c414857b04e2 0xc00e806c8007 0x16c33880770cd2)) (q (w 0xe00280310002 0x1aba00eca310145 0x19ac332800d07ea 0x97c2d9830c8047) (w 0x16c24086ac80b7 0x113c25a81510cd6 0x1bdc40d85f50582 0x8c5c5882905e6)))) (q (q (q (w 0x16e10486710cd2 0x19944f385b30cc5 0x208400a81510cd6 0x1464396822308ca) (w 0x2e2c011805b05ea 0x82433886691052 0xc400080050006 0xb040ac86608007)) (q (w 0x14c43378bf300de 0x28435640158cc6 0x16e05086628047 0x5429882d703fa) (w 0x1400080310006 0x82402d866a8007 0x8e01186c0802b 0x400280150005))) (q (q (w 0xe000817b0062 0x14332800d0cd1 0xc622b87be802b 0x904144405b8cce) (w 0x14050850280db 0x684337406f8002 0x45420e83330692 0x1a9a03bc42d08e2)) (q (w 0x82403b86a5003a 0x1b4037852b1262 0x199c02d844b085a 0xa9202dc001002a) (w 0xbcc397805f0396 0x20a402d805f97ba 0x8a02dc0010006 0x2e2c414857b0066)))))))) (q (q (q (q (q (q (q (w 0xce414805e8047 0x16c35e80310046 0xc0028479002a 0x19433540158002) (w 0x87c2e181868047 0x5e4030890d1996 0x9c33589410cda 0xec5c580230ce2)) (q (w 0xbd2011c0330046 0xc6030816f1706 0xc01180690cd5 0x1433280150002) (w 0x5e401c8030802b 0xc61648c928047 0x19c401380a10d69 0x8e2bd80230336))) (q (q (w 0x20045d4803105ad 0x8c2bd88690af6 0x54332870500ba 0x1600280010006) (w 0x1a3c092803305ad 0x400a80050cd6 0x211a000c6430006 0xc9c49e847703b2)) (q (w 0x238c200845d19ba 0x332001c3df0852 0x1052002c1150aee 0x17f42b58975035a) (w 0x561a485731276 0x2f9200ec42d0039 0x8e0798adf12da 0x1e0c082889d06ad)))) (q (q (q (w 0x16cc55a403185aa 0x40416a403384be 0xee2d984028073 0x19a43378b790001) (w 0x1064000405b8cd6 0x17e01c86a080bb 0x18636d800105da 0x196000878305a9)) (q (w 0xe04034c4350b0d 0x22c1e28883068a 0x1aaa036c001086a 0x19ac0bd806f87a6) (w 0x1de02d80110002 0x101c03b803906c1 0x211201cc05b0002 0x1fc02484cd0a06))) (q (q (w 0xb541c187830d76 0x19ac21a8011036e 0x1a6a03bc2690002 0x433580770076) (w 0x1aa41c186b880ef 0x1de000866b00ee 0x6dc16a80fb0561 0x1b4c1b0836b04d2)) (q (w 0xf5c203803900ee 0x12ea01cc05b0002 0x1ab203bc05b0022 0xe402d86f5009e) (w 0x21601d8000809f 0x21435d806d009d 0x4401c866b00ee 0xdaa027c67100b6))))) (q (q (q (q (w 0x13c36982ed0066 0x19ac1eb84070072 0x1eb2019c05b0002 0x19ac1648b6d07a6) (w 0x44037852b0002 0xbb4000805b0cd6 0x13e38883b68073 0x1f4c1dc406d86ea)) (q (w 0x58c036866280df 0xe4000866b086a 0x16c203844b0066 0x5c10a86a48067) (w 0x8bc0324039880e 0x1b60bd801680cb 0x4403284bb080e 0x13a032c03300b6))) (q (q (w 0xcc117806502c6 0x13e000866b086a 0x1c44032c1350001 0xe6c018800080ef) (w 0x2a1c188403184d6 0x9ac1cd8031009a 0x41b080a9036e 0xbb4018c2e10946)) (q (w 0x19ac1eb8033009e 0x1ba026c05b080e 0x1be1428439031e 0x1bc35e82f30025) (w 0x5dc3b1836b0af6 0x13c018804d08c6 0xf5c20380330946 0x19bc02d80010cd6)))) (q (q (q (w 0xc61ba80768027 0x4aa019c05f0001 0xd2403182b9064e 0xce000803304da) (w 0x13608483030265 0x64317815f0261 0x1a74081841f08ca 0xf7c31988a5009a)) (q (w 0x433485730856 0x6625f80130066 0x101c233837f00d9 0xbb400c84bf0026) (w 0x16d2019c6630033 0xb04183830b04be 0x423c86f702c2 0x198c0088013009b))) (q (q (w 0x92a00cc4bf0032 0xdfc330404f81fa 0x6425f801308ce 0x16e21584bc8033) (w 0x401980190cd2 0x10dc0b0804e8033 0xbb41eb86ae8067 0x13c03086b0809f)) (q (w 0x1caa027c019097e 0x10c44bb85c507ca 0x9b4000834909ba 0x4c00c804f0042) (w 0x245400a405f897e 0x9b402f80010862 0x12fc009804f0042 0x6422540158032)))))) (q (q (q (q (q (w 0x13c20c8020809f 0x12fc0098001002a 0x210c26f40158032 0x8402fc4310206) (w 0x6400a804f06da 0x5600084bf0026 0x10d401840198cde 0x13e335816d0063)) (q (w 0x464780fb00c9 0x18e1e9866a80c3 0x54416484550b21 0x186000843700c2) (w 0x1a6c3568037034d 0x4e16e801302f6 0x4c00b84bb0d75 0x7a434e40138022))) (q (q (w 0x13c00a804d0d4e 0xde00080130022 0x19aa026c46717c5 0x1b240b0804d0062) (w 0x4c01b8261002e 0x4e00880150002 0x113c0b1806904ad 0xb24354870d078a)) (q (w 0x19ac482869b0072 0x4c016843705ba 0x4c04580330002 0x1992009c7b90002) (w 0x6403180319392 0x198a019c0010026 0x4c019806300c2 0xc400c40338002)))) (q (q (q (w 0xd6c3c183bc8033 0x99433881bb080a 0x6421b808b0cde 0xcc1c1866b08ce) (w 0x1ee40008013002a 0x6f433940138cd2 0x4e009844a8033 0x19b2018c9050cc1)) (q (w 0x1740094033805a 0xdc02d8020806f 0xe600080310026 0x13633582ad0ce5) (w 0x38a027c42f0cd5 0x1c5c3c7801b0ffa 0x1f9c25e810308e2 0x4c00a866b0822))) (q (q (w 0xdc027800102c2 0xc401c80130002 0x42bb805e806f 0x16e00980370073) (w 0xdc00a802f0041 0xb4a010c0130002 0x4242bb8015010e 0x560098001006e)) (q (w 0xbe02d80210cd5 0xbc00a8bfd169d 0x840098001006e 0x16c010804f00b6) (w 0x1aca009c0130002 0x1ffa00ac6a305da 0x860188001122a 0x840f780390061))))) (q (q (q (q (w 0x201c1c040218cd6 0xbe0008411085e 0xbc227870d0ce5 0x187401885770b26) (w 0x840b18103085e 0x326c055402f8002 0x1ec29280470eda 0x58c009812f0892)) (q (w 0x15bc2178103162e 0xde0008471011a 0x53c4ae839d1005 0x265404f8af08073) (w 0x6c01c820d1602 0x164c2b7803701c6 0x15dc3498b17011a 0x1044217802f0062))) (q (q (w 0x11c400081630206 0x4a00dc6630042 0x19b2010c5150046 0x52a011c01314fa) (w 0x327c39b800f0276 0x17c1c0855f08ea 0x584081843109ca 0x8c00088430036)) (q (w 0x8433740238cc2 0x198433880010862 0x15cc02f40218046 0xca2010c0210002) (w 0x58442180210ec2 0x6c00084310206 0x8448a83ba8043 0x6c00081610206)))) (q (q (q (w 0xbe01081ee8047 0x4011842b009a 0x31bc0ad40378036 0x11543d3838b0982) (w 0x24c0c185f90bc2 0x6c17b80010232 0x4c17981c30042 0xe404186cc8073)) (q (w 0x4011842f0856 0xe02011c661006e 0x15cc0818a611432 0x4215802307be) (w 0xe61a786fe806f 0xe02017c037005d 0x40c2b98a610072 0xbc33540378002))) (q (q (w 0xbc2178036805f 0x7ba011c0010046 0xcbc14081170856 0x400d810902c2) (w 0x26b433580210046 0x401185771642 0x19a2010c1930037 0x12b401040238036)) (q (w 0x2a84119402f8cc2 0x8c00982f308ce 0xe601d8670806f 0xde01b866b0002) (w 0x3fa019c0330cc9 0x121c0e18033034e 0x8c01b80010026 0xbe3308021005e))))))) (q (q (q (q (q (q (w 0xbe017801b0895 0x8c33582dd0041 0x860bd80208067 0x323c5348081001d) (w 0x198a01bc43701aa 0x401080330072 0xe45c580588073 0x2ffc0c980370cca)) (q (w 0x6c00080210066 0x4c011802f053a 0x601183d70cce 0x63413188591451) (w 0x245414840138002 0x1ab463786310206 0xac06e80130e3e 0x19cc3aa8cdd005a))) (q (q (w 0x4e00087cb0626 0x6341e58459020d 0xf7c215802d01ba 0x5200dc0010786) (w 0xac33988850026 0xd3c25940138002 0xeea010c5730c66 0x1224072846502a2)) (q (w 0x1adc1d882110906 0x1c7c34d86ad0d72 0xac3aa844f0856 0xac00980150002) (w 0x8400d8885005a 0xf0c339875519ba 0x4e000842b07be 0x4c00ac5770121)))) (q (q (q (w 0x13c2009c1930002 0x10ec1c081f90002 0x15cc24f84d90136 0x136c3cb40238002) (w 0x3a017c49f064a 0x31643ad40338686 0xc9401e842904ce 0xde000818d07be)) (q (w 0x8f42ec8853001d 0xb840f9822f149a 0x40c68573093e 0x276c47a83c68073) (w 0x4c321400d801a 0x122c43782428027 0x11e1fd82988077 0x1682026c0370cc9))) (q (q (w 0x85a023c001008e 0x15942b6804705da 0x141c24282631452 0x1422023c001031a) (w 0x19c428a82f30762 0x1e5444d80670846 0xf7c0c684790cc6 0x6441f1404f8002)) (q (w 0xd4421283f90086 0xf7c48a8113143e 0x9ec42a889b006e 0xa6c06f800f0526) (w 0x40c687950dc2 0x6e442980488087 0x37c007804305c2 0x1b8442a889b0536))))) (q (q (q (q (w 0x40c686b30f2a 0x10c0d586628087 0x1343398047009e 0xea021c2ed0026) (w 0x10c330803b8002 0x4633980110cd2 0xc941338c590555 0x10e0008279031a)) (q (w 0xf421481d919b9 0x9c332404793b6 0x19940008046809b 0xcac48a809c808f) (w 0x12ac47e404f87be 0x19ca02cc4770302 0xaec09f4047808e 0xc2202dc14708ea))) (q (q (w 0x42d785670f2a 0x11c0088013017e 0x1cc338405d8ce6 0x2ec14c405f80d6) (w 0x1640c0819501ca 0x41ef85d519ba 0x16e04c805a80b3 0x35c43a81d1084a)) (q (w 0x594199831300b2 0x19c431487cf117e 0x19bc2b9849f00ce 0xbb4331821700be) (w 0x403583df07d2 0x15dc096867080bf 0x17c1ef866102ae 0x15dc37d812c80c3)))) (q (q (q (w 0x18e1ef86b90d36 0x433080c910b9 0x17c03080630f2a 0x19cc02e800107d2) (w 0x17600880470026 0x19cc02e81410cd5 0x53c04c865880bf 0x39423284990dc2)) (q (w 0x3cc0e384c702e2 0x14540d182b70422 0x186000835d097e 0x13c3de810d1251) (w 0x15cc1ef8313122a 0x39402d84aa80c7 0x35c06f811f001e 0x16e000857307be))) (q (q (w 0x1642ea834f19b9 0x1b8c24f806300b6 0xdbc31c816500c2 0x198c0d587950dca) (w 0x4c035867305da 0x17c02e8011008e 0x50c33040118002 0x19cc02e80110cd6)) (q (w 0x37c1cc40118326 0x3c2208a4e8027 0xf0c22c83470702 0x37400d842b0eaa) (w 0x19a4000818d0c86 0x98c45682e48037 0xc541af40478002 0xb0413d804705da)))))) (q (q (q (q (q (w 0xb442c829b052e 0x634008858901ba 0xbb432540478002 0x6e00d804700b3) (w 0x1d40f1804b0265 0xb94195820b001e 0xa5c1a3869704f6 0x37421a829b1162)) (q (w 0x40c680110b12 0x6e00d866b0c86 0x22d2023c0010f6d 0x99c23684331532) (w 0x6a025c001064a 0xeea00dc0010392 0x18c448a815f0bfa 0xf0c1898c6f0206))) (q (q (w 0xaf4358842b0f96 0x6c1f484a305da 0xe0202ec001005a 0x18cc007800b0042) (w 0x41e1842b07be 0x40c0b183ba8017 0x1acc215800b05c6 0xb402e82ed0d62)) (q (w 0x8616e80108017 0x113c38682c10f99 0x58c00883bf091e 0x10d439a838108e6) (w 0xf04318402d8002 0x16dc35c849506de 0xaf40b18473005a 0x10d439a838105da)))) (q (q (q (w 0x128c00580210cd6 0x6c008858907d2 0x722005c6430002 0x2e005801b8002) (w 0x442c48a4d03e5 0xca016c001031a 0x93c3c8403390de 0x282c3b8889b03c6)) (q (w 0x198a02ec001143e 0x1b1a02fc0010056 0x18602686dd006e 0x1ab2032c2090021) (w 0xdc36282ed0072 0x284a01bc0110b12 0x19401b86bf04ce 0x184295818d0946))) (q (q (w 0x1b8402740378002 0xa5a027c02d054e 0xca030c27d01ae 0xcec0f2850b0362) (w 0xa74131890504be 0x12fc3388001031a 0xcc011866e8067 0xbb401c86b88047)) (q (w 0x442c480230dde 0x802011c6690066 0x145417682f106b2 0x13a019c3b1109e) (w 0xcc337849f05c2 0x19ac000852b031a 0x2c0118669006e 0xb043f2808e8047))))) (q (q (q (q (w 0x13d43598b6d04be 0x7ec37181f305da 0xb743728027014a 0x63408c829d07d2) (w 0x19c2013c0010022 0x14c5764033809a 0x634131825f03da 0x9c00540378002)) (q (w 0x55438040278046 0x199413383e10c52 0x1364828001031a 0x198c31485b51021) (w 0x1624176804d0c7a 0x2c01180ef0022 0x19ac00080270a56 0x212443784588047))) (q (q (w 0x400940278002 0x9c086800f0027 0xf7c213847100ba 0x8c0c689050cd2) (w 0xdc48240278002 0x9e00580270ce2 0x113c02e81d107fd 0x19a431583df084e)) (q (w 0x119400083e90cc6 0x440c6885705e6 0x19a201bc00105da 0x1624331866f0072) (w 0xbb429580370022 0xe619a82de806f 0x19640fa820f082d 0x7cc01686e10a22)))) (q (q (q (w 0x442c4849f05c2 0xb6000852b031a 0x199401680390cdd 0x9c025803701de) (w 0x8e00580110046 0x24e2013c00100c1 0x1ac15b8b39033e 0xde3d08b8e805b)) (q (w 0x1ac59c802d015e 0xcc48f866f0af6 0x247c019402d8022 0x2fa420685d48073) (w 0x44314806300b6 0x5540a8849f00d6 0x1024335404b8cd2 0x54402586690cc6))) (q (q (w 0xb6019802d0072 0x4e21380130ea1 0x215a016c02d0ce1 0xe601e8429137e) (w 0x19ba01ec2090db5 0x400886650072 0xe6008802d007a 0xb4295800d0cc9)) (q (w 0x19a400885890072 0x36005802305da 0xb401cc2090cdd 0x2c01182ed0022) (w 0x1154000862a807b 0x19aa025c06b0436 0x44016804b0026 0xbb4006803d0cd2))))))))) (q (q (q (q (q (q (q (w 0x3072006c00b0046 0xe1c01b40138f42 0x1ac009857b0f4e 0x4e008857b0066) (w 0x1624337802f0cc9 0x4409480130a56 0xb40358862805b 0x34011857b0026)) (q (w 0x52005c0110016 0x19a433086430002 0x2c330400d8016 0x34010866a8017) (w 0xb044228126801b 0x190c00082bf086a 0x36008800b001a 0x4e0da87f90091))) (q (q (w 0x19ba00ac03b0cd1 0x199400a8671014e 0x98c0e681b50086 0x114013800f0026) (w 0x4e000818d04f2 0x246200ac0010a01 0x19a442e8229008a 0x86005800104f2)) (q (w 0x440e680390065 0x3e4011c00b0002 0x400581cd0042 0x247c0a888648043) (w 0x433586630ce2 0x40e68038804f 0x8c00a8021004e 0x44006800b0026)))) (q (q (q (w 0x3c03f83da8017 0x204c0d884e2801b 0x403a81ed0092 0x1240d987988023) (w 0x3c006807f01b2 0x4600083470022 0x17a009c00b0ccd 0x6c402440218e3e)) (q (w 0x8601086428047 0x14540d18af5098d 0xb60058704804f 0x1d2a017c00b0455) (w 0x113c01782170f76 0x184a017c0010e3e 0x15ec0288033840e 0x401780130ce6))) (q (q (w 0xe60708488806f 0x42d7879511b9 0xdc01885670072 0xbe3308013005e) (w 0x20f42bd80330e19 0xce000800b0ce6 0xfc1b880b90245 0x78c21f805300fa)) (q (w 0x105c0d882e104ce 0x634005811908f2 0xc1433240378002 0x93c01b800f03d6) (w 0x9f413d89c703f2 0xa4c44d85690ade 0xf5c22782170cc6 0x19ba01bc001031a))))) (q (q (q (q (w 0x10fc338866901da 0xc4c15382e104ce 0x226c42a83f107da 0x11e401b86630f2a) (w 0x6341eb800b0232 0x1040e040378002 0xe5429188a7016e 0xf1c38a84db0746)) (q (w 0x1994337849f071e 0x41eb8669004e 0x26e43148bf10ef2 0xcc01b84510ce2) (w 0x8438f802f0026 0x13bc14d40138cc2 0xa5a010c0010016 0x414d40278002))) (q (q (w 0xce00080d2805f 0x37a01bc00101ad 0x413e40398002 0xf600082788077) (w 0x1e5201fc00104f5 0x430b40418002 0x11600087988087 0x25a024c00110d9)) (q (w 0x4438404b8002 0x13e000882c809b 0x2552029c001111d 0x4492405b8002) (w 0x17e00088a080bb 0x1762030c0010c25 0x434340638002 0x19e00085ce80cb)))) (q (q (q (w 0x21ba034c0010c75 0x406d406d8002 0x1ce00081d080df 0x204203bc001103d) (w 0x406e407b8002 0x1fe00082a680fb 0xaa040c0010319 0x40c5402b8002)) (q (w 0x21600080d08107 0x782043c001068d 0x40c240898002 0x23600082948117) (w 0x139a047c00109c1 0x419b40918002 0x99c3b3800c8003 0x8a049c081010e))) (q (q (w 0x84006804500ea 0x19aa006c081010e 0xcc09840238026 0x1f440268711001e) (w 0x136005844a8067 0xb8400885970041 0x198a008c08103e6 0x8c1768021808e)) (q (w 0x1d60d58672808f 0x11e33080470ce1 0x14542638555175d 0xbb402f40878346) (w 0x1c8a02fc0230356 0x10bc00680890206 0x8c0d582ed0c96 0x36009867300be)))))) (q (q (q (q (q (w 0x3400e801100b1 0x19cc0d580470a56 0x2134023400d8046 0x24c32b8515001a) (w 0x1702008c0470046 0x16dc20881630722 0x1624011802b085e 0x3432180470a56)) (q (w 0x7404740118022 0x2c00685890022 0x3601180470a56 0x8c17680750cc5) (w 0x4410480468023 0xfc02d40598cde 0x59c0c480b503f2 0x278417686bb0c62))) (q (q (w 0x244014800d125a 0xcb400f80250626 0x8c00e800b0102 0xb8403f80470a56) (w 0x1aba006c059093e 0x2c17687a708ae 0x24425b84f5001a 0x16424f801d05c2)) (q (w 0x11c295800b0102 0x5245f2400d8046 0x199200fc6b70a2a 0x57448f401d803a) (w 0x8e42fc40258bc2 0xea446b4029847e 0x2da4406819d0bf2 0x7a012c0250052)))) (q (q (q (w 0x187c589401f8056 0xdcc0d18be5085a 0x101c36888510d7a 0xfe0cb8b128053) (w 0x2c01480870cdd 0x11c011800d0a56 0x2c10486d08053 0x16604386568017)) (q (w 0x164012c2f10049 0x7c014836f0016 0x4402382ed0026 0x74005c023001a) (w 0x76023852b0046 0x18c441781030d19 0xac21781630b6e 0x14ac2c485730c86))) (q (q (w 0x2c00e836f004a 0x44011800d0026 0x198402682ed008e 0x2c03b86688017) (w 0x10a447c400b805a 0x764287400d80a6 0x10a401b806d001a 0x20c01340038006)) (q (w 0x1dc018400d8072 0x15c00740118cd2 0x15dc01e8397001a 0x4e005866c801b) (w 0xba00ec20700c1 0x19ca00fc00f0106 0x97418340038006 0xd64011cbf10c52))))) (q (q (q (q (w 0xc024866505ee 0xe33380110036 0x1cdc232845500d1 0x3c01d808c804f) (w 0x14c214802700e6 0x252013c3df0af6 0x16d405e85410116 0x97404c807107ee)) (q (w 0xd645f8862900f6 0x7a004c2f70012 0x11542c7401f80c6 0x24039801f0582) (w 0x16242bd80270cca 0x4400d80030cce 0x12c00d40038cd6 0xc00580110013))) (q (q (w 0x6c00840038cd6 0x114c00e80508037 0xeba00ec6730af6 0x10417b802302aa) (w 0xc00d8011003a 0xc03b86608007 0x2c00440038cd6 0x19a400180110cd6)) (q (w 0x2a32004c0190007 0x2200ec03d036e 0xe335800305ba 0x2b8c090806b067d) (w 0x1982004c05501d2 0x1282002c003000a 0x43c1578bd5036e 0xe5c027800f07ce)))) (q (q (q (w 0x3e005803d0aee 0x3c4ae81af0089 0xbb43398661007a 0x1984042826e801f) (w 0xbb400d8005001e 0x3e01a8002800b 0x7e00180e70d3d 0x24c400f800d0ccd)) (q (w 0x3617680050026 0x1af2011c931001d 0xc00f8693002a 0x3401189310036) (w 0x1600282ed0026 0x14006c0210005 0x27ba00ac6710cd2 0x11c42fe8539131e))) (q (q (w 0x5a00fc42707be 0x98200bc40705da 0x101c00b801d000e 0x15ec0854007802a) (w 0x7433780178026 0x1e00680070e3e 0x79a00ec0190029 0x2704019813100de)) (q (w 0x10d403e8163026e 0x112c00186430016 0x1ed2010c015080e 0x17d43068009128e) (w 0xba400b80550bf6 0x15ec165808505de 0xbb433080150026 0x34003801d0042))))))) (q (q (q (q (w 0x1433440078ce2 0x1a6c03286aa800b 0xc03a80108013 0x1dc00180050012) (w 0x2600280030196 0x1e4001400d802e 0x7c33340118cde 0x56006866f0006)) (q (w 0x4400a86470cc9 0x240068013000e 0x1b3c213803e801b 0x3cc04381a308ca) (w 0x2c00180070a2a 0x1e9c17980668023 0x5a4261844f0e1a 0x1435a80090462))) (q (q (w 0x2c00886e90006 0x1b0c1238024802b 0x1a9400886e9002a 0x14ac00184790002) (w 0x2c0068005000e 0xe49880088003 0x1840ba823f03ad 0xc007866500d6)) (q (w 0x34000801b1236 0x1dc33080070012 0x10a000c0190cd2 0x2db4160895b02e2) (w 0x1c00984f70f4e 0x3c2001c71f0002 0x15ec624805d0f42 0xad4003800109ee)))) (w 0x1c27b8b6d0006 0x130002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h15 h28 h31 h38 h44 h52 h58 h59 h60 h63 h64 h78 h79 h92 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690190 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1080 21),(R Z2167 u122 122),Z3598⟩,⟨Z182,(R u121 Z1277 121),Z2450,Z4025⟩,⟨(R u79 Z544 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u38 Z2769 38),(R u79 Z544 79)⟩,⟨Z903,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117),(R u121 Z3137 121),Z903⟩⟩,⟨⟨(R u65 Z66 65),(R u31 (R u21 Z1131 21) 31),Z2220,Z3854⟩,⟨Z336,(R u31 Z1353 31),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4055⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u38 Z1729 38),Z2842,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z944,(R u101 Z1999 101),(R Z3209 u122 122),Z944⟩⟩,⟨⟨(R u65 Z117 65),Z1197,(R u101 Z2304 101),Z3916⟩,⟨Z406,Z1500,Z2610,Z4105⟩,⟨(R u79 Z751 79),(R (R Z1791 u33 33) u39 39),Z2902,(R u79 Z751 79)⟩,⟨(R Z983 u81 81),Z2046,Z3319,(R Z983 u81 81)⟩⟩,⟨⟨Z156,Z1222,(R (R Z2377 u78 78) u102 102),(R (R Z3945 u14 14) u78 78)⟩,⟨(R Z506 u78 78),Z1544,Z2680,Z4133⟩,⟨(R u79 Z809 79),Z1825,(R u121 Z2937 121),(R u79 Z809 79)⟩,⟨Z1031,(R u121 Z2096 121),Z3473,Z1031⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1103 85),Z2181,Z3610⟩,⟨Z186,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4032⟩,⟨Z548,(R (R Z1654 u92 92) u95 95),Z2792,Z548⟩,⟨Z922,(R u38 (R u37 Z1910 37) 38),Z3158,Z922⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1156 85),Z2251,(R (R Z3896 u14 14) u78 78)⟩,⟨(R u79 Z346 79),(R (R Z1388 u92 92) u95 95),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4061⟩,⟨Z600,Z1754,(R (R Z2858 u117 117) u127 127),Z600⟩,⟨(R Z957 u17 17),(R u38 Z2023 38),(R u63 (R u31 Z3231 31) 63),(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z127 65),Z1202,(R u101 Z2320 101),Z3924⟩,⟨(R u65 Z440 65),Z1513,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4112⟩,⟨(R u79 Z772 79),Z1799,Z2909,(R u79 Z772 79)⟩,⟨Z990,Z2056,Z3325,Z990⟩⟩,⟨⟨Z160,Z1226,(R (R (R Z2404 u15 15) u39 39) u45 45),(R (R Z3951 u14 14) u78 78)⟩,⟨Z516,(R u63 (R u31 Z1557 31) 63),Z2689,Z4141⟩,⟨(R u79 Z813 79),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z2941 121),(R u79 Z813 79)⟩,⟨(R Z1039 u92 92),Z2117,Z3498,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1107 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3703⟩,⟨Z190,Z1331,Z2484,Z4039⟩,⟨(R u79 Z555 79),(R Z1658 u92 92),(R (R Z2803 u102 102) u117 117),(R u79 Z555 79)⟩,⟨Z927,(R u101 Z1985 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z927⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1171 85),Z2258,Z3903⟩,⟨(R Z375 u136 136),(R (R Z1392 u92 92) u95 95),Z2580,Z4069⟩,⟨(R Z614 u92 92),(R (R Z1763 u97 97) u102 102),(R (R Z2882 u52 52) u184 184),(R Z614 u92 92)⟩,⟨Z968,Z2028,Z3306,Z968⟩⟩,⟨⟨Z139,Z1214,(R u38 Z2340 38),Z3930⟩,⟨Z455,(R Z1524 u14 14),Z2643,Z4117⟩,⟨Z777,Z1809,(R u57 Z2924 57),Z777⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2060 u102 102),Z3351,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z173,(R u57 Z1239 57),(R u79 Z2415 79),(R (R Z3957 u14 14) u78 78)⟩,⟨Z528,(R u63 (R u31 Z1566 31) 63),(R Z2698 u124 124),Z4152⟩,⟨Z883,Z1854,(R (R u121 Z2945 121) u122 122),Z883⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3517,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1111 85),Z2202,Z3774⟩,⟨(R u79 Z331 79),(R Z1339 u122 122),Z2488,Z4046⟩,⟨Z565,(R u38 Z1725 38),(R u63 Z2824 63),Z565⟩,⟨(R Z932 u81 81),(R u101 Z1995 101),Z3204,(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z103 1),Z1189,Z2267,Z3909⟩,⟨Z402,(R u85 Z1481 85),(R Z2591 u122 122),Z4075⟩,⟨(R u79 Z656 79),Z1775,Z2888,(R u79 Z656 79)⟩,⟨Z972,Z2042,(R (R Z3313 u124 124) u127 127),Z972⟩⟩,⟨⟨Z151,Z1218,Z2356,Z3936⟩,⟨Z499,Z1533,Z2674,Z4125⟩,⟨Z797,(R Z1814 u97 97),(R u57 Z2928 57),Z797⟩,⟨Z1016,(R u57 Z2074 57),Z3428,Z1016⟩⟩,⟨⟨Z177,(R u121 Z1265 121),Z2435,Z4019⟩,⟨(R u79 Z539 79),(R u31 Z1608 31),(R u38 Z2765 38),(R u79 Z539 79)⟩,⟨Z898,Z1868,Z3105,Z898⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2158,Z3524,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1081 21),(R Z2168 u122 122),Z3601⟩,⟨Z183,(R u121 Z1280 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4026⟩,⟨(R u79 Z545 79),Z1646,(R u38 Z2770 38),(R u79 Z545 79)⟩,⟨(R Z906 u17 17),(R u38 (R u37 Z1906 37) 38),(R u121 Z3138 121),(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z67 65),(R u31 (R u21 Z1140 21) 31),Z2221,Z3866⟩,⟨(R u79 Z343 79),(R u31 Z1358 31),Z2541,Z4056⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1732,Z2851,(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z945,(R u101 Z2000 101),(R Z3210 u122 122),Z945⟩⟩,⟨⟨(R u65 Z118 65),Z1199,(R u101 Z2310 101),(R (R Z3918 u14 14) u78 78)⟩,⟨(R u1 Z421 1),Z1501,Z2613,Z4106⟩,⟨(R u79 Z752 79),Z1796,Z2906,(R u79 Z752 79)⟩,⟨(R Z985 u81 81),Z2047,Z3321,(R Z985 u81 81)⟩⟩,⟨⟨Z157,Z1223,(R (R Z2379 u78 78) u102 102),(R (R Z3946 u14 14) u78 78)⟩,⟨(R Z510 u78 78),(R Z1547 u78 78),Z2683,Z4134⟩,⟨(R u79 Z810 79),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2938 121),(R u79 Z810 79)⟩,⟨(R Z1036 u92 92),(R u121 Z2100 121),Z3488,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1104 85),Z2185,Z3649⟩,⟨Z187,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2477,Z4034⟩,⟨(R u79 Z550 79),(R (R Z1655 u92 92) u95 95),Z2794,(R u79 Z550 79)⟩,⟨Z923,(R u38 (R u37 Z1911 37) 38),(R (R (R Z3179 u58 58) u64 64) u190 190),Z923⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1159 85),Z2253,Z3900⟩,⟨(R Z349 u69 69),(R (R Z1389 u92 92) u95 95),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4063⟩,⟨Z606,Z1758,Z2859,Z606⟩,⟨(R Z959 u17 17),(R u38 Z2024 38),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z128 65),Z1203,(R u101 Z2322 101),Z3925⟩,⟨(R u65 Z443 65),Z1515,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4114⟩,⟨(R (R u79 Z773 79) u95 95),Z1800,Z2910,(R (R u79 Z773 79) u95 95)⟩,⟨Z992,Z2057,Z3326,Z992⟩⟩,⟨⟨Z161,Z1227,Z2409,(R (R Z3952 u14 14) u78 78)⟩,⟨Z520,(R u31 Z1558 31),Z2692,Z4144⟩,⟨Z820,Z1845,(R u121 Z2942 121),Z820⟩,⟨(R Z1040 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3500,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1108 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3756⟩,⟨Z285,(R (R Z1336 u92 92) u122 122),Z2485,Z4041⟩,⟨(R u79 Z556 79),Z1712,Z2806,(R u79 Z556 79)⟩,⟨Z928,(R u101 Z1986 101),Z3188,Z928⟩⟩,⟨⟨(R u1 Z91 1),(R Z1180 u95 95),Z2260,Z3906⟩,⟨Z399,(R Z1393 u95 95),Z2586,Z4070⟩,⟨(R Z615 u92 92),Z1765,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z615 u92 92)⟩,⟨Z969,Z2029,Z3310,Z969⟩⟩,⟨⟨Z141,Z1215,Z2341,Z3931⟩,⟨Z488,(R Z1525 u14 14),Z2644,Z4120⟩,⟨Z794,Z1810,(R u57 Z2925 57),Z794⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2061 u102 102),Z3357,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z174,(R u57 Z1242 57),(R u79 Z2417 79),(R (R Z3959 u14 14) u78 78)⟩,⟨Z532,(R u63 (R u31 Z1571 31) 63),(R Z2699 u124 124),Z4163⟩,⟨Z894,Z1865,(R u121 Z3039 121),Z894⟩,⟨(R u85 Z1060 85),Z2144,Z3519,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1112 85),Z2217,Z3821⟩,⟨Z333,(R (R Z1340 u92 92) u122 122),(R u57 Z2490 57),Z4050⟩,⟨Z570,Z1726,(R (R Z2829 u39 39) u53 53),Z570⟩,⟨Z936,(R u101 Z1996 101),(R Z3205 u122 122),Z936⟩⟩,⟨⟨(R u1 Z104 1),Z1191,(R Z2270 u124 124),Z3910⟩,⟨Z403,(R u85 Z1490 85),(R Z2592 u122 122),Z4077⟩,⟨(R u79 Z657 79),Z1785,Z2895,(R u79 Z657 79)⟩,⟨Z980,Z2043,(R (R Z3315 u124 124) u127 127),Z980⟩⟩,⟨⟨Z152,Z1219,Z2358,Z3938⟩,⟨Z500,Z1537,Z2676,Z4126⟩,⟨(R (R Z798 u14 14) u15 15),(R Z1817 u97 97),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z798 u14 14) u15 15)⟩,⟨Z1018,(R u57 Z2080 57),Z3469,Z1018⟩⟩,⟨⟨Z178,(R u121 Z1268 121),Z2437,Z4022⟩,⟨Z541,(R u31 Z1609 31),Z2766,Z541⟩,⟨Z899,Z1869,(R u63 (R u57 Z3106 57) 63),Z899⟩,⟨Z1076,Z2161,Z3525,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1083 21),(R Z2169 u122 122),Z3602⟩,⟨Z184,Z1288,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4027⟩,⟨Z546,Z1647,Z2771,Z546⟩,⟨Z920,(R u38 (R u37 Z1907 37) 38),(R u121 Z3150 121),Z920⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1142 21),Z2222,Z3868⟩,⟨(R u79 Z344 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2560,Z4057⟩,⟨Z592,Z1752,(R (R Z2853 u117 117) u127 127),Z592⟩,⟨Z946,Z2011,(R u63 (R u31 Z3226 31) 63),Z946⟩⟩,⟨⟨(R u65 Z125 65),Z1200,(R u101 Z2311 101),Z3922⟩,⟨(R u65 Z434 65),Z1507,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4107⟩,⟨(R u79 Z755 79),Z1797,Z2907,(R u79 Z755 79)⟩,⟨(R Z988 u81 81),Z2054,Z3322,(R Z988 u81 81)⟩⟩,⟨⟨Z158,Z1224,Z2382,(R (R Z3949 u14 14) u78 78)⟩,⟨Z512,(R Z1550 u78 78),Z2685,Z4137⟩,⟨(R u79 Z811 79),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z2939 121),(R u79 Z811 79)⟩,⟨(R Z1037 u92 92),(R u121 Z2102 121),Z3491,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1105 85),Z2188,Z3651⟩,⟨Z188,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2482,Z4035⟩,⟨(R u79 Z551 79),(R Z1656 u95 95),Z2797,(R u79 Z551 79)⟩,⟨Z924,(R u38 (R u37 Z1913 37) 38),(R (R (R Z3180 u58 58) u64 64) u190 190),Z924⟩⟩,⟨⟨Z87,(R u85 Z1167 85),Z2254,Z3901⟩,⟨Z370,(R (R Z1390 u92 92) u95 95),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4067⟩,⟨(R Z612 u92 92),(R (R Z1760 u97 97) u102 102),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z612 u92 92)⟩,⟨(R Z962 u17 17),(R u38 Z2025 38),Z3304,(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z129 65),Z1206,Z2325,Z3928⟩,⟨(R u65 Z446 65),Z1518,Z2641,Z4115⟩,⟨(R (R u79 Z774 79) u95 95),Z1801,Z2911,(R (R u79 Z774 79) u95 95)⟩,⟨Z995,(R Z2058 u102 102),Z3327,Z995⟩⟩,⟨⟨Z164,Z1228,(R u79 Z2412 79),(R (R Z3953 u14 14) u78 78)⟩,⟨Z521,(R u63 (R u31 Z1560 31) 63),(R Z2694 u124 124),Z4146⟩,⟨Z822,Z1849,(R u121 Z2943 121),Z822⟩,⟨(R Z1041 u92 92),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3501,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1109 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3757⟩,⟨(R (R (R Z298 u69 69) u78 78) u102 102),(R (R Z1337 u92 92) u122 122),Z2486,Z4042⟩,⟨(R u79 Z557 79),(R u38 Z1723 38),(R u63 Z2811 63),(R u79 Z557 79)⟩,⟨Z929,(R u101 Z1987 101),Z3193,Z929⟩⟩,⟨⟨(R u1 Z92 1),Z1182,Z2262,Z3907⟩,⟨Z400,(R u31 (R u21 Z1449 21) 31),(R Z2588 u122 122),Z4071⟩,⟨(R Z616 u92 92),Z1773,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z616 u92 92)⟩,⟨Z970,Z2030,(R (R Z3311 u124 124) u127 127),Z970⟩⟩,⟨⟨Z149,Z1216,(R u38 Z2343 38),Z3932⟩,⟨Z489,Z1527,Z2645,Z4122⟩,⟨Z795,Z1811,(R u57 Z2926 57),Z795⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2064,Z3384,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z175,(R u57 Z1245 57),(R u79 Z2421 79),Z4017⟩,⟨(R Z533 u15 15),(R u31 (R Z1574 u15 15) 31),Z2753,(R Z533 u15 15)⟩,⟨Z896,Z1866,(R u121 Z3040 121),Z896⟩,⟨(R u85 Z1062 85),Z2152,Z3521,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1129,Z2218,Z3823⟩,⟨(R u79 Z334 79),Z1341,(R (R (R Z2511 u17 17) u33 33) u53 53),Z4053⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1727,Z2838,(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z941,(R u101 Z1997 101),(R Z3206 u122 122),Z941⟩⟩,⟨⟨(R u65 Z115 65),Z1193,(R Z2274 u124 124),Z3911⟩,⟨Z404,(R u85 Z1493 85),(R Z2593 u122 122),Z4103⟩,⟨(R u79 Z660 79),(R (R Z1787 u33 33) u39 39),Z2899,(R u79 Z660 79)⟩,⟨Z981,Z2044,Z3317,Z981⟩⟩,⟨⟨Z154,Z1220,Z2361,(R (R Z3943 u14 14) u78 78)⟩,⟨Z501,Z1539,Z2677,Z4129⟩,⟨(R (R Z801 u14 14) u15 15),Z1818,(R u121 Z2935 121),(R (R Z801 u14 14) u15 15)⟩,⟨Z1027,(R (R Z2086 u33 33) u45 45),Z3470,Z1027⟩⟩,⟨⟨Z179,(R u121 Z1271 121),Z2439,Z4023⟩,⟨Z542,(R u31 Z1614 31),(R u38 Z2767 38),Z542⟩,⟨Z900,Z1870,(R u57 Z3112 57),Z900⟩,⟨(R u21 Z1077 21),(R Z2164 u122 122),Z3545,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1085 21),Z2170,Z3608⟩,⟨Z185,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4030⟩,⟨Z547,(R (R Z1653 u92 92) u95 95),Z2790,Z547⟩,⟨Z921,(R u38 (R u37 Z1908 37) 38),(R (R Z3155 u117 117) u127 127),Z921⟩⟩,⟨⟨(R u65 Z69 65),(R u31 (R u21 Z1144 21) 31),Z2250,Z3895⟩,⟨Z345,Z1381,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4058⟩,⟨Z596,Z1753,(R (R Z2856 u117 117) u127 127),Z596⟩,⟨Z956,(R u38 Z2022 38),(R u63 (R u31 Z3227 31) 63),Z956⟩⟩,⟨⟨(R u65 Z126 65),Z1201,(R u101 Z2316 101),Z3923⟩,⟨(R u65 Z437 65),Z1511,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4110⟩,⟨(R (R u79 Z771 79) u95 95),Z1798,Z2908,(R (R u79 Z771 79) u95 95)⟩,⟨Z989,Z2055,Z3323,Z989⟩⟩,⟨⟨Z159,Z1225,(R u63 Z2388 63),(R (R Z3950 u14 14) u78 78)⟩,⟨Z515,(R u31 Z1554 31),Z2686,Z4139⟩,⟨(R u79 Z812 79),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z2940 121),(R u79 Z812 79)⟩,⟨Z1038,(R u121 Z2106 121),Z3495,Z1038⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1106 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3701⟩,⟨Z189,Z1322,Z2483,Z4038⟩,⟨Z554,(R (R Z1657 u92 92) u95 95),(R (R Z2802 u102 102) u117 117),Z554⟩,⟨Z925,(R u38 (R u37 Z1914 37) 38),(R (R (R Z3181 u58 58) u64 64) u190 190),Z925⟩⟩,⟨⟨Z88,(R u85 Z1168 85),Z2256,Z3902⟩,⟨Z373,(R Z1391 u92 92),Z2574,Z4068⟩,⟨Z613,(R (R Z1761 u97 97) u102 102),(R (R (R Z2881 u52 52) u64 64) u184 184),Z613⟩,⟨Z967,(R u38 Z2026 38),Z3305,Z967⟩⟩,⟨⟨(R u65 Z130 65),Z1213,Z2329,Z3929⟩,⟨(R u65 Z450 65),(R Z1521 u14 14),Z2642,Z4116⟩,⟨(R (R u79 Z775 79) u95 95),Z1808,(R u57 Z2923 57),(R (R u79 Z775 79) u95 95)⟩,⟨Z1001,(R Z2059 u102 102),Z3328,Z1001⟩⟩,⟨⟨Z172,Z1235,Z2413,(R (R Z3954 u14 14) u78 78)⟩,⟨Z522,(R u63 (R u31 Z1562 31) 63),(R Z2697 u124 124),Z4150⟩,⟨Z823,Z1850,(R u121 Z2944 121),Z823⟩,⟨(R u21 Z1044 21),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3505,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1110 85),Z2197,Z3769⟩,⟨(R (R (R Z326 u5 5) u15 15) u39 39),(R (R Z1338 u92 92) u122 122),Z2487,Z4043⟩,⟨Z558,(R u38 Z1724 38),(R u63 Z2815 63),Z558⟩,⟨(R Z930 u81 81),(R u101 Z1988 101),Z3199,(R Z930 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),Z1187,Z2264,Z3908⟩,⟨Z401,(R u21 Z1456 21),(R Z2589 u122 122),Z4072⟩,⟨(R Z617 u92 92),Z1774,Z2887,(R Z617 u92 92)⟩,⟨Z971,Z2031,(R (R Z3312 u124 124) u127 127),Z971⟩⟩,⟨⟨Z150,Z1217,(R u38 Z2346 38),Z3933⟩,⟨Z495,Z1530,Z2646,Z4124⟩,⟨Z796,(R Z1813 u97 97),(R u57 Z2927 57),Z796⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u57 Z2067 57),Z3427,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z176,(R u57 Z1251 57),(R u79 Z2426 79),Z4018⟩,⟨(R Z538 u15 15),Z1606,Z2764,(R Z538 u15 15)⟩,⟨Z897,Z1867,(R u121 Z3041 121),Z897⟩,⟨(R u85 Z1066 85),Z2156,Z3522,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1130 21),Z2219,Z3825⟩,⟨(R u79 Z335 79),(R u31 Z1352 31),(R u121 Z2516 121),Z4054⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1728,Z2839,(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z943,(R u101 Z1998 101),(R Z3207 u122 122),Z943⟩⟩,⟨⟨(R u65 Z116 65),Z1195,(R Z2275 u124 124),Z3914⟩,⟨Z405,(R Z1496 u95 95),Z2594,Z4104⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z1788 u33 33) u39 39),Z2901,(R (R Z669 u69 69) u78 78)⟩,⟨Z982,Z2045,Z3318,Z982⟩⟩,⟨⟨Z155,Z1221,Z2367,(R (R Z3944 u14 14) u78 78)⟩,⟨Z505,Z1541,Z2679,Z4131⟩,⟨(R u79 Z808 79),Z1819,(R u121 Z2936 121),(R u79 Z808 79)⟩,⟨Z1028,(R u121 Z2093 121),Z3471,Z1028⟩⟩,⟨⟨Z181,(R u121 Z1274 121),Z2444,Z4024⟩,⟨(R u79 Z543 79),Z1620,Z2768,(R u79 Z543 79)⟩,⟨Z901,(R u101 Z1895 101),(R u63 (R u57 Z3118 57) 63),Z901⟩,⟨(R u21 Z1078 21),(R Z2166 u122 122),Z3546,(R u21 Z1078 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
