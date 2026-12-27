import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117660629778496) (lf 57349) (lf 57349)) (lf 1417261) (lf 14027448519) (lf 679987)) (node (lf 112161729912964) (lf 3959873587) (lf 9076798002144061571270) (lf 1153061708850118878)) (node (lf 12282159251) (lf 68723570860085) (lf 123710025162959) (lf 3326257)) (node (lf 10773348927599370608644) (lf 125358554259588) (lf 60480052543558) (lf 83572547584016))) (node (node (node (lf 11074084997) (lf 139652339056726) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 663629) (lf 16577781975)) (node (lf 114910844559497) (lf 846777897163571364) (lf 6241869907) (lf 3293443)) (node (lf 119309428072601) (lf 864795044787683500) (lf 53332689952801) (lf 3195205)) (node (lf 30239321546759) (lf 117661570228358) (lf 15638249700) (lf 100065759117336))) (node (node (lf 10134610055) (lf 16040452263) (lf 5704933395) (lf 1144052860663316666)) (node (lf 14161240211) (lf 9076626847213796245654) (lf 53332555767885) (lf 3211543)) (node (lf 122056529330318) (lf 4362575905) (lf 8302034753247350751392) (lf 3195229)) (node (lf 127005875298439) (lf 1794253) (lf 138554371768492) (lf 1867876))) (node (node (lf 22541666230281) (lf 3288670225) (lf 120960776315090) (lf 1153060609606910172)) (node (lf 47830433718279) (lf 864792845361676440) (lf 1135030266232520908) (lf 3326245)) (node (lf 15101075617) (lf 1613893) (lf 59380406698020) (lf 3195245)) (node (lf 128104447385737) (lf 15906480325) (lf 131407076245678) (lf 116560312827956)))) (node (node (node (node (lf 1106053) (lf 138551351017536) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 14966972615) (lf 2023635)) (node (lf 13892722831) (lf 12550840499) (lf 9076798002144061472918) (lf 141304358772929)) (node (lf 14429642887) (lf 68723570810925) (lf 15101321423) (lf 3309875)) (node (lf 99517145063557) (lf 5302181895) (lf 128108608643271) (lf 100065222246416))) (node (node (node (lf 13221798021) (lf 139653010145376) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 6510223377) (lf 8523849851)) (node (lf 7674638256168252850312) (lf 103366442524836) (lf 4501428942933745877018) (lf 3178761)) (node (lf 972878685320454294) (lf 4362526767) (lf 53332622835744) (lf 3211591)) (node (lf 56628540137479) (lf 5436399625) (lf 8389501029) (lf 123155503644696))) (node (node (lf 13355901063) (lf 35737416622121) (lf 14430150867) (lf 68726792364093)) (node (lf 5704687635) (lf 101717107974313) (lf 12839366271999406669900) (lf 3326231)) (node (lf 53328528744465) (lf 106115557105825) (lf 9445746396616225063072) (lf 3342685)) (node (lf 26940786663461) (lf 5436448837) (lf 8523735143) (lf 98967321215016))) (node (node (lf 79790579942186610048679940) (lf 97318524493969) (lf 1761367) (lf 1153060608667254972)) (node (lf 10256632912558071889926) (lf 8254890043) (lf 69825498701915) (lf 3260711)) (node (lf 123708011454609) (lf 6778691653) (lf 130307766132933) (lf 3162479)) (node (lf 8560081976655523119240) (lf 15906480269) (lf 7449747505) (lf 126455917625396)))) (node (node (node (node (lf 1089541) (lf 125358553464916) (lf 1089541) (lf 1089541)) (lf 3984766962290204639244) (lf 14966972559) (lf 2056371)) (node (lf 113811198697607) (lf 12550824083) (lf 123709622509721) (lf 141304291655872)) (node (lf 2214797335) (lf 11658900734477227950124) (lf 17114587355) (lf 3162431)) (node (lf 125905692565637) (lf 56630687948871) (lf 131407143297191) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 138553901154406) (lf 2617319431) (lf 2617319431)) (lf 385063) (lf 123709085556881) (lf 8523833403)) (node (lf 221203) (lf 30239992635415) (lf 14967070875) (lf 3211535)) (node (lf 155035032051730) (lf 8523276335) (lf 123709890961617) (lf 3162443)) (node (lf 100617059377319) (lf 4698177544) (lf 8389500973) (lf 139648178307096))) (node (node (lf 1140924423) (lf 3288719377) (lf 14430134419) (lf 563017030879117372)) (node (lf 5704687621) (lf 101717107875993) (lf 139103322218715) (lf 3244321)) (node (lf 1297089471455625232) (lf 141300197695649) (lf 15504023779) (lf 3293535)) (node (lf 26391030841380) (lf 7315497029) (lf 8523735087) (lf 117659019165736))) (node (node (lf 84122371432581) (lf 106114751766673) (lf 51682885648454) (lf 8523833439)) (node (lf 100615582834835) (lf 3959840795) (lf 69825364451415) (lf 3195179)) (node (lf 55528357437477) (lf 55531042021381) (lf 1062977070778040516) (lf 3285391)) (node (lf 385069) (lf 6376005711) (lf 60480387940400) (lf 116560447045686)))) (node (node (node (node (lf 303109) (lf 123159664394326) (lf 303109) (lf 303109)) (lf 15906250925) (lf 6510223439) (lf 1126035161941164210)) (node (lf 26940249612297) (lf 4094074917) (lf 123159866687640) (lf 3195139)) (node (lf 17593863946248) (lf 106115557138605) (lf 17114587343) (lf 3309887)) (node (lf 1368103) (lf 118211393151111) (lf 9076843046387410583718) (lf 139647641436176))) (node (node (lf 4765048839) (lf 11879702695) (lf 123159329734800) (lf 16980599003)) (node (lf 10403111059) (lf 100617327796375) (lf 1810525) (lf 3227925)) (node (lf 87971266216078) (lf 1432213955031777326) (lf 141302345474209) (lf 3293515)) (node (lf 127005875314855) (lf 745549) (lf 13429788191944442740780) (lf 1572928))) (node (node (lf 1140924421) (lf 35737416605713) (lf 6241820741) (lf 139105067180221)) (node (lf 1237015) (lf 106115288604825) (lf 139103322218701) (lf 3195173)) (node (lf 12953329817) (lf 1153027620096901280) (lf 59930162520101) (lf 3195235)) (node (lf 92919941079177) (lf 14832771277) (lf 140203773452495) (lf 138549740404776))) (node (node (lf 756683911430455428) (lf 1466419) (lf 122610110881943) (lf 9445881521099734106334)) (node (lf 14429659287) (lf 1126003273486450842) (lf 12913288357382577635406) (lf 3326251)) (node (lf 29140078338053) (lf 125907840311429) (lf 1062977070777794724) (lf 3187075)) (node (lf 1433773) (lf 5302181903) (lf 1007699) (lf 126456051843126))))) (node (node (node (node (node (lf 155653) (lf 123158187999296) (lf 155653) (lf 155653)) (lf 3288703013) (lf 14966989007) (lf 67076786634802)) (node (lf 1216014783430647814) (lf 3691405331) (lf 8191327264458147414166) (lf 1148555360443678942)) (node (lf 14429642899) (lf 35738221977645) (lf 140202833862871) (lf 3162419)) (node (lf 99517413531813) (lf 1630279) (lf 60480052543526) (lf 1179664))) (node (node (node (lf 13221568645) (lf 125359358771296) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 6510223437) (lf 16577781943)) (node (lf 6493974569610265067656) (lf 103366442524850) (lf 8255152219) (lf 3318163)) (node (lf 119309428007049) (lf 1135012671898730668) (lf 53332555735073) (lf 3227973)) (node (lf 56628540153895) (lf 126457663250566) (lf 15638249640) (lf 105563317338136))) (node (node (lf 11208351879) (lf 16040452239) (lf 6107619411) (lf 2072701)) (node (lf 945853788618670227) (lf 1107986675685179542) (lf 68725987057749) (lf 3227927)) (node (lf 122056126677134) (lf 4362477601) (lf 9445746397716005191840) (lf 3244381)) (node (lf 819750800968704134) (lf 1794255) (lf 130307430383788) (lf 1884262))) (node (node (lf 1677860873) (lf 4362477585) (lf 118761551708356) (lf 1153060609606910140)) (node (lf 47832447000599) (lf 1531963) (lf 1135030266232471756) (lf 3162407)) (node (lf 106113677861009) (lf 5704884293) (lf 55531914428452) (lf 3260781)) (node (lf 128105521160329) (lf 13758931085) (lf 139654017433774) (lf 117659824472116)))) (node (node (node (node (lf 1204357) (lf 139650862661696) (lf 1204357) (lf 1204357)) (lf 3020201997) (lf 16040714439) (lf 2023603)) (node (lf 113811198713999) (lf 12148170899) (lf 9076798001593970114710) (lf 141304224555201)) (node (lf 14429905047) (lf 11658630518499585720364) (lf 17114603743) (lf 3178813)) (node (lf 125906229469349) (lf 6912925767) (lf 131407277777095) (lf 105562780467216))) (node (node (node (lf 882795696314450053) (lf 126459138850916) (lf 882795696314450053) (lf 882795696314450053)) (lf 3288719399) (lf 663569) (lf 8389615707)) (node (lf 7674638256168252833928) (lf 1499191) (lf 14967087323) (lf 3211529)) (node (lf 972878684850667656) (lf 8523358263) (lf 53332488618016) (lf 3227975)) (node (lf 10846928735012546469894) (lf 5436383241) (lf 7315693645) (lf 125354526933016))) (node (node (lf 13356032135) (lf 26941189333009) (lf 14698586323) (lf 68727664902236)) (node (lf 3556974597) (lf 101717107974297) (lf 12839492374438441861196) (lf 3244315)) (node (lf 53330676293657) (lf 141300197728433) (lf 1859683) (lf 3211615)) (node (lf 22542605918217) (lf 6241787981) (lf 7449927759) (lf 100066832859176))) (node (node (lf 84122371432583) (lf 106114751783057) (lf 52232641470535) (lf 2089087)) (node (lf 10256777027746147745798) (lf 483379) (lf 53332690001999) (lf 3309863)) (node (lf 1351717) (lf 5704818693) (lf 130307766132901) (lf 3211631)) (node (lf 8560118005452542083208) (lf 8707854109071898083468) (lf 7315529777) (lf 138550545711156)))) (node (node (node (node (lf 73733) (lf 126458065109076) (lf 73733) (lf 73733)) (lf 11879686309) (lf 16040714383) (lf 1859795)) (node (lf 13892968591) (lf 837769598330101906) (lf 123709622493337) (lf 141304157438144)) (node (lf 1677910025) (lf 106115557187765) (lf 140202699579599) (lf 3211583)) (node (lf 125906229436549) (lf 56630687883271) (lf 9076870068535266394310) (lf 125353990062096))) (node (node (node (lf 4764803079) (lf 139653412798566) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 123159329751244) (lf 8255135803)) (node (lf 417811) (lf 3691307031) (lf 14698569883) (lf 3244303)) (node (lf 12550627475) (lf 1432179869768663086) (lf 141302345474265) (lf 3195211)) (node (lf 96218610196615) (lf 5369282568) (lf 7315497005) (lf 1376296))) (node (node (lf 22541666164743) (lf 35737416605737) (lf 981902380739747986) (lf 68726725247036)) (node (lf 1243022086067339268) (lf 106115288703145) (lf 139103053766869) (lf 3293473)) (node (lf 1297089473536073752) (lf 141300197630113) (lf 15436906723) (lf 3318163)) (node (lf 22542538801160) (lf 7315628109) (lf 69826438291535) (lf 123156577386536))) (node (node (lf 92918464454789) (lf 106114751733905) (lf 51682885648406) (lf 8523735135)) (node (lf 118207768879251) (lf 16845873339) (lf 69825364418639) (lf 3244331)) (node (lf 29139809902597) (lf 11953940565911115702276) (lf 1062977070778040484) (lf 3309935)) (node (lf 483373) (lf 7449747535) (lf 7382630448) (lf 117659958689846)))) (node (node (node (node (lf 565253) (lf 125358687682646) (lf 565253) (lf 565253)) (lf 12684992677) (lf 663631) (lf 17114783975)) (node (lf 44532435656713) (lf 32988906012708) (lf 123159866671256) (lf 3227907)) (node (lf 88520954929289) (lf 139101174472885) (lf 1843297) (lf 3326271)) (node (lf 30239724216359) (lf 127007486173319) (lf 9076870068535266164902) (lf 1245208))) (node (node (lf 10134560903) (lf 11879702671) (lf 1728595) (lf 16980598971)) (node (lf 12013723795) (lf 828762948696850582) (lf 53332555817045) (lf 3277077)) (node (lf 999887088542466190) (lf 1432213954629124142) (lf 141302345441489) (lf 3342667)) (node (lf 127004935774343) (lf 745551) (lf 139104127590605) (lf 1736788))) (node (node (lf 22541666164741) (lf 4362477613) (lf 50583239802948) (lf 141304224653501)) (node (lf 30238247673875) (lf 864792845495992488) (lf 139103053717709) (lf 3227941)) (node (lf 15100813465) (lf 1153027620096835744) (lf 55531981545509) (lf 3228003)) (node (lf 128104447402149) (lf 15906513101) (lf 140203773452463) (lf 139649252048936))) (node (node (lf 756688309476966532) (lf 3691421747) (lf 119311441649815) (lf 1153061709118619886)) (node (lf 100615582834823) (lf 1548349) (lf 123710025195735) (lf 3178801)) (node (lf 55528894341157) (lf 125908377182341) (lf 1892455) (lf 3219847)) (node (lf 1532077) (lf 7449862223) (lf 1007667) (lf 138550679928886))))) (node (node (node (node (node (lf 155655) (lf 125357211287616) (lf 155655) (lf 155655)) (lf 4094042157) (lf 16040730831) (lf 2056439)) (node (lf 9731956871) (lf 11289668611578937106450) (lf 9076798002144061571222) (lf 141304359002337)) (node (lf 118209782145171) (lf 68723839311925) (lf 15101321431) (lf 3227955)) (node (lf 95119098552453) (lf 5839118407) (lf 56631426072614) (lf 92368640737296))) (node (node (node (lf 11074117765) (lf 126458870415456) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 53331750395921) (lf 16577650871)) (node (lf 7674566190327676371080) (lf 101167217918116) (lf 6376087635) (lf 3326211)) (node (lf 828750302635278472) (lf 4362559543) (lf 53332622934096) (lf 3293509)) (node (lf 56627600613383) (lf 5436399685) (lf 15638233256) (lf 116558433779736))) (node (node (lf 13355835527) (lf 1071953480082833550) (lf 5839151123) (lf 68727732019293)) (node (lf 3556974611) (lf 1107986125593821334) (lf 68725987057741) (lf 3277079)) (node (lf 1318945) (lf 35738221944865) (lf 9445746397716005126304) (lf 3277149)) (node (lf 1035923583082487942) (lf 14631420108) (lf 138554371571884) (lf 2064508))) (node (node (lf 2751602697) (lf 91880723694654925561987088) (lf 120960574963908) (lf 1153060609606779068)) (node (lf 47832446984211) (lf 499771) (lf 1826911) (lf 3211559)) (node (lf 123705863905425) (lf 6778626117) (lf 59380406452260) (lf 3309933)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 7449976913) (lf 123157382692916)))) (node (node (node (node (lf 1204359) (lf 117661971955796) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 13893165199) (lf 2056419)) (node (lf 11745222791) (lf 12550856883) (lf 123709622509781) (lf 141304291885280)) (node (lf 118209782145159) (lf 11658900736126696767540) (lf 140202699612375) (lf 3244349)) (node (lf 125905424130181) (lf 5839052807) (lf 131407277777063) (lf 116557896908816))) (node (node (node (lf 1105927) (lf 138553766936676) (lf 1105927) (lf 1105927)) (lf 401455) (lf 6510223377) (lf 8389615675)) (node (lf 1204243) (lf 3691405351) (lf 16846135515) (lf 3227913)) (node (lf 7969822190145161576584) (lf 8523358255) (lf 123710025212121) (lf 3293511)) (node (lf 10847144907794660253702) (lf 5369282628) (lf 7315693613) (lf 126454038577176))) (node (node (lf 7305658333200028598407) (lf 3288719401) (lf 14295916691) (lf 68727664902204)) (node (lf 5704458245) (lf 106115288719529) (lf 12839492372788973043788) (lf 3178785)) (node (lf 53330676293649) (lf 141300197728417) (lf 6913040483) (lf 3244383)) (node (lf 26940786663433) (lf 7315529805) (lf 7449927727) (lf 105564391079976))) (node (node (lf 92918464454791) (lf 106114751766697) (lf 47834326425623) (lf 69827243663455)) (node (lf 10256777044238822162438) (lf 483355) (lf 69825498701911) (lf 3326247)) (node (lf 29140078370853) (lf 6778560517) (lf 128108474179749) (lf 3244399)) (node (lf 8560118009301034123400) (lf 1695823) (lf 7382859856) (lf 139650057355316)))) (node (node (node (node (lf 2483101701) (lf 138552693194836) (lf 2483101701) (lf 2483101701)) (lf 12685025453) (lf 8781650092566125265038) (lf 1859763)) (node (lf 927837190414786694) (lf 1482805) (lf 123159866687700) (lf 3162371)) (node (lf 18143619768329) (lf 139101174472891) (lf 14967038159) (lf 3244351)) (node (lf 810742502202318980) (lf 12027736550504854511622) (lf 9076870068535266394278) (lf 126453501706256))) (node (node (node (lf 2617434119) (lf 139654889193596) (lf 2617434119) (lf 2617434119)) (lf 385039) (lf 114912791199888) (lf 13946306041455445753914)) (node (lf 679955) (lf 30239925518358) (lf 16846119067) (lf 3178773)) (node (lf 14698111123) (lf 1432213955031810102) (lf 123709890961569) (lf 3244363)) (node (lf 127005338443943) (lf 5369266184) (lf 68726792429645) (lf 1474612))) (node (node (lf 1677795335) (lf 26941055115281) (lf 1744981) (lf 141304224768189)) (node (lf 1243039678253383684) (lf 106115288703129) (lf 123709890928845) (lf 3326241)) (node (lf 1297089473536073744) (lf 869298094524989600) (lf 1876069) (lf 3342687)) (node (lf 26391030841352) (lf 6241755149) (lf 69826438291503) (lf 125355600674856))) (node (node (lf 92919001325701) (lf 864788446912544936) (lf 47834259308566) (lf 69827176546398)) (node (lf 10268893319) (lf 12550824091) (lf 12913153249393756520526) (lf 3260715)) (node (lf 55528894308389) (lf 125908377247941) (lf 1044961022799544484) (lf 3342703)) (node (lf 483375) (lf 6375989319) (lf 7248412720) (lf 123157516910646)))) (node (node (node (node (lf 4630814725) (lf 126458199326806) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 6510223439) (lf 17114783959)) (node (lf 2951695233922430500872) (lf 103915996995749) (lf 1794139) (lf 3252619)) (node (lf 119307280507017) (lf 139101174472877) (lf 53332690051153) (lf 3350935)) (node (lf 25841275035655) (lf 127008023044231) (lf 9076870067985174806694) (lf 92369177608216))) (node (node (lf 11208302727) (lf 16040468655) (lf 5839167571) (lf 17114816731)) (node (lf 14161207443) (lf 1107986675685277862) (lf 68725987057755) (lf 3293461)) (node (lf 122056529363094) (lf 1581121) (lf 141302345441441) (lf 3162451)) (node (lf 127005875364007) (lf 181425459019852) (lf 139104127590573) (lf 1753174))) (node (node (lf 1677795333) (lf 35737416572945) (lf 121510599237829) (lf 141304224522429)) (node (lf 47830433718291) (lf 833265998702641304) (lf 1008927827197329612) (lf 3260709)) (node (lf 12953329809) (lf 1153027619828400288) (lf 59930162274341) (lf 3309923)) (node (lf 128105521160359) (lf 14027432077) (lf 131407143362735) (lf 100067638165556))) (node (node (lf 95117487743109) (lf 3959857203) (lf 118211661586583) (lf 1153061709118619870)) (node (lf 118207768879239) (lf 35738222026805) (lf 140202833862875) (lf 3211569)) (node (lf 10773132750418941878276) (lf 116561924366468) (lf 56631493189671) (lf 3309947)) (node (lf 1532079) (lf 7449731087) (lf 811091) (lf 139650191573046))))) (node (node (node (node (node (lf 141838207991812) (lf 126456722931776) (lf 141838207991812) (lf 141838207991812)) (lf 7315267629) (lf 14027448463) (lf 2023651)) (node (lf 11745239183) (lf 12282405043) (lf 9076770979996205891734) (lf 141304359002305)) (node (lf 12282159239) (lf 68723839311917) (lf 140202833862863) (lf 3277107)) (node (lf 125905692598437) (lf 6912860231) (lf 60480052314150) (lf 98965710602256))) (node (node (node (lf 13221601413) (lf 138553498501216) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 794705) (lf 2056315)) (node (lf 7674638256168252850316) (lf 103366241173668) (lf 8255168603) (lf 3350935)) (node (lf 972865490711134344) (lf 8523358267) (lf 53332622934048) (lf 3342661)) (node (lf 56628540203047) (lf 4765294601) (lf 1941613) (lf 117657945423896))) (node (node (lf 11208417415) (lf 1450033) (lf 12470404365078758055954) (lf 68727732019261)) (node (lf 5704458259) (lf 106115288719541) (lf 68725718556749) (lf 3293463)) (node (lf 35736342700049) (lf 35738154827808) (lf 9445746397715736690848) (lf 3293533)) (node (lf 1384489) (lf 1679437) (lf 1957999) (lf 2080894))) (node (node (lf 2751668233) (lf 106114751783081) (lf 120960776315076) (lf 1139548160517701820)) (node (lf 47832446984199) (lf 4094124083) (lf 53332690034775) (lf 3227943)) (node (lf 123708011454617) (lf 5167947781) (lf 125909316706469) (lf 3342701)) (node (lf 8560118009301034123428) (lf 14832738445) (lf 7449976881) (lf 125356405981236)))) (node (node (node (node (lf 9798992004) (lf 123159530176596) (lf 9798992004) (lf 9798992004)) (lf 7315365933) (lf 16040845519) (lf 2056403)) (node (lf 13892706439) (lf 12282388627) (lf 119311441764505) (lf 141304291885248)) (node (lf 1253401) (lf 11658900736126696767532) (lf 14967070935) (lf 3326269)) (node (lf 125906229502117) (lf 6912794631) (lf 128108608413863) (lf 117657408552976))) (node (node (node (lf 1543577607) (lf 139653278580836) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 123709085573265) (lf 8523833435)) (node (lf 188435) (lf 3691405335) (lf 14832853147) (lf 3293449)) (node (lf 972878685320454280) (lf 8523309111) (lf 141302345490649) (lf 3342663)) (node (lf 10847144912193109417990) (lf 43985163288584) (lf 8389501005) (lf 138548666662936))) (node (node (lf 1122313) (lf 4362477615) (lf 14698602707) (lf 68727664771132)) (node (lf 5704687641) (lf 106115288719513) (lf 123709890978005) (lf 3211553)) (node (lf 1297071879269580816) (lf 141300197695665) (lf 194620404039779) (lf 3277151)) (node (lf 26940786647049) (lf 6241755205) (lf 8523735119) (lf 116559507521576))) (node (node (lf 92919001325703) (lf 97318390276241) (lf 52232641372183) (lf 8523833455)) (node (lf 10268893331) (lf 1007675) (lf 69825498701903) (lf 3162411)) (node (lf 24741763391493) (lf 55531042086981) (lf 130307497435301) (lf 3260783)) (node (lf 8560118009301034107016) (lf 5436465223) (lf 7382859824) (lf 105565330604086)))) (node (node (node (node (lf 4630585349) (lf 139652204838996) (lf 4630585349) (lf 4630585349)) (lf 11879686285) (lf 1712209) (lf 1728691)) (node (lf 1187857) (lf 3557187621) (lf 119311374647448) (lf 3187075)) (node (lf 2214797321) (lf 139100906021045) (lf 17114587351) (lf 3277119)) (node (lf 1026915284316102788) (lf 127008023109831) (lf 8781695141208057757862) (lf 138548129792016))) (node (node (lf 4764917767) (lf 909359) (lf 123159329751184) (lf 17114833147)) (node (lf 3422740499) (lf 101717107859607) (lf 9224371956933029675162) (lf 3195157)) (node (lf 119859250946194) (lf 1432213955031810094) (lf 141302345474257) (lf 3260747)) (node (lf 100616656707719) (lf 647245) (lf 68726792429613) (lf 1490998))) (node (node (lf 2751537159) (lf 3288703017) (lf 6241820755) (lf 139105067180253)) (node (lf 1243039680132431876) (lf 101716973658265) (lf 139103322218709) (lf 3178789)) (node (lf 10805780625) (lf 1153027620096901296) (lf 59930162520133) (lf 3162467)) (node (lf 26391030824968) (lf 14027432133) (lf 13503584176538181550126) (lf 126455112319016))) (node (node (lf 92919001391241) (lf 797232803100295312) (lf 51682885550102) (lf 141304358887647)) (node (lf 12282175639) (lf 16845856923) (lf 12913288357932669026382) (lf 3309867)) (node (lf 55528088969221) (lf 117111747289221) (lf 1062975421309026468) (lf 3252619)) (node (lf 163831125229612) (lf 7449731143) (lf 1007715) (lf 125356540198966)))) (node (node (node (node (lf 9463472261) (lf 138552827412566) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 6510223437) (lf 17114783927)) (node (lf 2951695242168969052172) (lf 103916265447589) (lf 6376104027) (lf 3260675)) (node (lf 119307817394313) (lf 139100905971885) (lf 53332690051105) (lf 3178821)) (node (lf 56628003282983) (lf 126458200178887) (lf 128108608659625) (lf 98966247473176))) (node (node (lf 13355786375) (lf 11745419407) (lf 6107603027) (lf 17114816699)) (node (lf 12013756563) (lf 1107986675685277846) (lf 68725718605909) (lf 3326229)) (node (lf 122056529363086) (lf 4362575921) (lf 9445746397716005191888) (lf 3178845)) (node (lf 127005338427527) (lf 1695949) (lf 130307497500845) (lf 1835104))) (node (node (lf 2751537157) (lf 4362477609) (lf 990910679573217476) (lf 139104127525053)) (node (lf 30238247673863) (lf 864792845495894168) (lf 1135030266232520916) (lf 3309861)) (node (lf 15100813457) (lf 9445602263833815416992) (lf 59380406698052) (lf 3342691)) (node (lf 97318121808009) (lf 14832738501) (lf 140203773255855) (lf 105565196386356))) (node (node (lf 94567664820356) (lf 3557187603) (lf 122609976533143) (lf 1153061709118554334)) (node (lf 118209782161559) (lf 68723839311931) (lf 15101321435) (lf 3309873)) (node (lf 10773348923201055662084) (lf 125358017388676) (lf 61029808136231) (lf 3342715)) (node (lf 12483674284) (lf 4058707078566841466894) (lf 811059) (lf 116561118134336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb0a41bc38b08e1 0xafa15dc2bb0c16 0x10f423942c3850e 0x192c2fc845a9073) (w 0x20f634485489077 0x120241fc2d50545 0xad2420c61d0a26 0x11da421c5850bfe)) (q (w 0xcc40fb48458716 0x1a6c34e88478de6 0x90c04a4849800e 0x62c0c185c29097) (w 0x213630b83e1054e 0x213e304860f0cf1 0x214628484ff0789 0x1182429c60108e5))) (q (q (w 0x198242ac6610c1e 0x187424248578c6e 0x193a42dc0f910b3 0x3d4007485d8c52) (w 0x1824244485f81de 0xa3409b44838906 0x1dc43744489851e 0x209c0b088088dd3)) (q (w 0xb5c16a87cc90c3 0x21962a6858090c7 0x219e31b86870cc9 0x1d8a434c77b0e65) (w 0x18dc33247638ee2 0x21b618d886690d7 0x142c437c6890a85 0xc7c332487182c2)))) (q (q (q (w 0x158a439c6850c6e 0x187c15f48758bfa 0x1f3416887ee90ef 0xb3c16c87ca90f3) (w 0xb343d1487990f2 0x21ee43c87a10f3a 0x19d243ec625057d 0x1414242487f8c52)) (q (w 0x220e2fc86749103 0x56409c488588e2 0x1e7416987a2910f 0x18dc331488990c6) (w 0x21ae342886a9117 0xa8a446c18303fd 0x1b04075488f8c16 0x1b0613681fe81d7))) (q (q (w 0x1ee4448c2d90f65 0x12e42d386669127 0x1a8e35186c6912b 0x218c3ef82d90f91) (w 0x1bdc3a987388d8f 0xa8a431c1f7077a 0xff444248978516 0xc6c33243f987f2)) (q (w 0x22660ac835c87fb 0x1be60fb86a70df1 0xaea44dc44908c1 0xc6c1ab489d836e) (w 0x22862ff8562913f 0x216a451c63b03fd 0x1ddc361485b8a2e 0x1f2416887dc8d87))))) (q (q (q (q (w 0xb5c16587ca914b 0xb443db48a5914a 0x1b22454c7b3114f 0xa3c00746c98d4e) (w 0x22b60d882ba9157 0x22be3f281670fbd 0x22c640781670ffd 0x120a459c5a70cd1)) (q (w 0x185c16048b58a0a 0x56409248b78c12 0x1bde37b81f69173 0x151a45dc4d710d5) (w 0xf1245ec15b0a16 0x17242c048bf87be 0x142c0a048c18a9a 0x189416048c382c2))) (q (q (w 0x3ec078800e918b 0x23260a28346918f 0x1daa465c263068d 0xeb2466c3bd10d2) (w 0x18dc33c48cf86c2 0x234603287808cf3 0x1bcc469c7770d35 0x87c2e248d5800e)) (q (w 0x7fa46bc5710aea 0x197423248d9863e 0x197615282a90c2e 0x236246dc4b908c9) (w 0x234c39a48d9862e 0xa6a469c3bd000e 0x17dc2b048dd84f6 0x2386276847091bf)))) (q (q (q (w 0x1a92471c5bb0ae5 0xa2c06146a58d4e 0x116c2fe855e8d4f 0x239e146861891cb) (w 0x7fa474c17503a1 0x10f423848eb851a 0x23be314864a91db 0x158a478c6390c31)) (q (w 0xda440248f382ea 0x23de2d487f691eb 0x7fa47cc4270a55 0xc141a348fb8c7e) (w 0x23fe071847691fb 0x752480c5b10c99 0x10b4294490384be 0x241e1b4845a920b))) (q (q (w 0x1a6e34e869b000d 0x1f9a34ec0670761 0xc14327490986d2 0x243637c87749217) (w 0x192a487c3690fed 0x19c3d9491187a2 0x245647582be9227 0xa1c1504917837a)) (q (w 0x246e0da81fe9233 0x19c48ec4270765 0x235646a81f6923f 0xeb2490c4290a55) (w 0x1bcc0fb4923884e 0x24962fb855e8de7 0x7fa39ac7350779 0x17e432749278626)))))) (q (q (q (q (q (w 0xeb2495c45b1253 0x16fc2b9492d86d2 0x24c612f88e8925f 0x1ed2499c21b0545) (w 0x2fc1494935819e 0xa4e13c82a6817f 0x1ee249bc5bd0ae5 0x130422d49398296)) (q (w 0x1a5c34a80069277 0x1a5e06c84768d2b 0x149a49ec5110d05 0x37c08c493f89ca) (w 0x250e31b867a9283 0x4624a2c27b0569 0x12e42304947809e 0x252e30082b49293))) (q (q (w 0xc8a4a6c37b0ae9 0x192a4a7c22305e6 0x5d40e949518b52 0x25562fd864e92a7) (w 0x254a4abc37b08cd 0xa3c30c495980ce 0x6e43e6495b889a 0x514294495d8fde)) (q (w 0x258603880a492bf 0x2a405183dd0865 0x259602783b292c7 0x18624b3c4490909) (w 0x193217bc2f705ea 0x1d2a4b4c5b10612 0x13e4434c3bd10d2 0x25b631f868292d7)))) (q (q (q (w 0xd1a4b7c23f0129 0x98c3c4425d84ba 0x4fc077813692e3 0x249e18c892692e7) (w 0x119a4bac5d10ce9 0x169c2b9497786c2 0x25ee224846292f3 0x7524bec5ff0ac1)) (q (w 0x17f42c0497f80ce 0x249a4c1c4751303 0x26161ae835904d6 0x198c30882130541) (w 0x10ac1d949878432 0x262e04380a89313 0x7fa4c6c5c90ce9 0x85413b498f8bb6))) (q (q (w 0x26461ae8359047a 0x121a4c9c5010901 0x2656312810508a2 0x265e31285030cf9) (w 0x15da4ccc50b0cf9 0x15342c1499b86c2 0x1c863bd8720933b 0x267e024804b0581)) (q (w 0x178a4d0c16b0551 0x175443149a38816 0x17f42c249a58ba6 0x26a62a88594934f) (w 0x26724d5c4af026d 0x8415249ad8b92 0x14142a349af825e 0x26ce2d4864c9363))))) (q (q (q (q (w 0x171c4dac3830b39 0x26e62d48564936f 0xed24ddc4b908cd 0x26fe03289bd8856) (w 0xa8a4e0c23906b9 0xaf24e1c6650c22 0xe2c2c249c5837a 0x171c2c049c78a9a)) (q (w 0x272e4d384749393 0xaf24e6c5c70ce9 0x12344b349cf8c3e 0x274e1b0856293a3) (w 0x265a4eac0210551 0x269c23849978d12 0x11d24ebc38b134f 0xfc2cc49d98716))) (q (q (w 0x27762e4887e93b7 0x15924c5c34b1315 0x185415049df9342 0x278e30d859893c3) (w 0xa924f2c3610769 0xf6c2a449e78c2a 0x1a96352800693d3 0xed24f5c2190aed)) (q (w 0x10ac2fa49ed80ca 0x27064e082bc93df 0x161a4f8c1c10581 0x21c0a049f38716) (w 0x27de0fe832293eb 0xaf24fcc1930549 0x18dc33d89fb8482 0x188c4e249fd8c3e)))) (q (q (q (w 0x27fe31182c2938b 0x2162499c9330549 0x66415d4a018a06 0x28162e485ee9407) (w 0x1a0a4d0c2fb1341 0x8fc0a04a078b8e 0x8e415d4a098576 0x28362a685849417)) (q (w 0xb0a507c21304e9 0xe2c1d84a118c3e 0xa1c4fe88d89427 0x2856130879693fb) (w 0xd7250bc2610f19 0x10ac3c04a1982c2 0x287626b84609437 0x7fa50fc23d11f5))) (q (q (w 0x250a510c31d062a 0xd72511ca21047a 0x8c2314a0b9416 0x289e07b8876944b) (w 0x18342bb4a29850e 0x23ec33e4a2b8cc2 0x28be18d8358945b 0x19fe33f86050d01)) (q (w 0x65a340c3691059 0x212a518c025043a 0x10c4b7484b8826 0x2fe17a80be92df) (w 0x284217ac659129d 0xb2c514494f858e 0x28ce247897a9453 0x261a44ec1071139))))))) (q (q (q (q (q (q (w 0x188c48b4987863e 0xfe627983f8922f 0x1a511c34b1445 0x1a6400346a18d42) (w 0x1e34f80068d33 0x7da34fc6ef03ed 0x1bd40fb46ef8de2 0x1bc6382828483ef)) (q (w 0xa1237ac7070509 0x1c0c14247058e12 0x1c0e39883bc850b 0xef2383c7330779) (w 0x1ce41de47098e6e 0xef639d83bc8e63 0x153a223c73d088d 0x1d7c2a747338eb6))) (q (q (w 0x1ce63ac854e8e6f 0x153a39dc75d0a9d 0x1dfc31a454f8eae 0x18d63be86348e7b) (w 0x1b8a388c7790e21 0x1de43b446e38ef2 0x1a7e3bc869e8eaf 0x1c0a142c7790509)) (q (w 0x1de422347038ef2 0x153e3bc854e888f 0x1b6235bc77b0d6d 0x1dec3a046d98ef6) (w 0x1d663bd87608e83 0x1bba34cc77b0d31 0x1dec38346ef8ef6 0x1ce63bd87388e0f)))) (q (q (q (w 0x1ae2356c7770d59 0x1ddc36d46b98eee 0x1b9e3bb86e68db7 0x1caa391c7770e45) (w 0x1ddc378472b8eee 0x1cce3bb87328de3 0x1dba36ec7710db9 0x1dc4003475b8ee2)) (q (w 0x7de3b881f6800f 0x1aba384c7710e11 0x1d4c35e46af8ea6 0x1b4e3a986d28d7b) (w 0x1cb2392c7530e49 0x1d4c3a3472d8ea6 0x1d463a987508e8f 0x1cc2350c7530d41))) (q (q (w 0x1c7438d47318ea6 0x1b8638e86e08e37 0x1afa376c71d0dd9 0x1c7438746bf8e3a) (w 0x1b5638e86d48e1f 0x2272380c71d0e01 0x245c15d471d859a 0x1d76169889e8ea7)) (q (w 0x1d7e32985a70aed 0x119c23184b90c26 0x1da60ba85648ec3 0x1dbe0ba88a10535) (w 0x65a3b8c3050f89 0x1dde15289330042 0x6e43bcc6230b31 0x170c11186648ef7))))) (q (q (q (q (w 0x119c1f0860f0efb 0x1dfe26b885508c2 0x18fc49983230545 0xa2c152489f8c22) (w 0x16a44f748a18316 0xe2c3f4491784c6 0x28de1c6869a946b 0x28e62398477088a)) (q (w 0xa9251dc5c90fd1 0x28fe1438a3d8312 0x1982520c3050f69 0x1134007477d8efa) (w 0x75a522c4611487 0x85450f406180c2 0xd6433e8a1f8cfe 0x291e30e851706ba))) (q (q (w 0xa6a030c26100c1 0x288c1ae4a4982ea 0x292e1b084649447 0x2922511ca2306b1) (w 0x23e2526c9b30bf6 0x105c0554a4f8296 0x15842fb864a94a3 0x110421f88d294a7)) (q (w 0x295e21383b494ab 0x244e3dd891306d2 0x218a52cc4230a55 0x5ac2b14a5b85ca) (w 0x297622d85fd0552 0x122a52fc21f0b85 0x8644514a6189ca 0x2352451c6690cca)))) (q (q (q (w 0x19f20cfc19f034a 0x171c2f74a638c6e 0x742533c5a714cb 0x246415e816b0332) (w 0x1c2c1884a69850e 0xa241514a6b8d3e 0x9c413581fe94db 0x75c02780aa94df)) (q (w 0x29c60e3816b1462 0x160a539c0db0d35 0x29d62a685c90346 0x29de20e84230779) (w 0x29dc53cc62f0951 0x180a53dc5230a42 0x17d42f985590cde 0x1a8405880b514f6))) (q (q (w 0x9e419786f90dee 0x5dc0d0819b054e 0x75c0ea816b02e2 0x18bc33a40b1822e) (w 0x14842f48a770cdf 0x29f62d585ec94f7 0x13bc27486730e62 0x1be437b8a7b0a4a)) (q (w 0x13a43374a7b865e 0xef253fc5e914ee 0x13bc274867314fa 0xcbc37c8a7f0a52) (w 0x2a060d1899c94ff 0x2a0e00386c501d9 0x225629588950be9 0x2a1637787130675)))))) (q (q (q (q (q (w 0x2a1e08c82b303a9 0x15842a585a50b29 0x2a260e381990392 0x2a22545c28111a9) (w 0x14a2544c5c70bce 0xd1a546c5f30ce6 0x2c43e04a8f84be 0x68406388d49523)) (q (w 0x75c0ea817102ee 0xb1c54887b69527 0x2a5e5378788952b 0x2a5c54cc62514d1) (w 0x29b41aa8a911537 0x2a560a28149152a 0x4c425d84e914f1 0x295434d86cb0e6a))) (q (q (w 0x2a4c06680c700a6 0x108c20e832f0662 0x1b2e3e08131951a 0x1b2a53cc15d0f25) (w 0xd454146cb952a 0x4640ea80cd018e 0x2a7e16387b6953b 0x29b454d4aa186aa)) (q (w 0x2a643db434f869e 0x10b41a78aa106a2 0x1eec54a86cb151a 0xbb417784a8869f) (w 0x29543528a9314ee 0x33406381a10336 0x1074211811703aa 0x1f1a1a8c5230a42)))) (q (q (q (w 0xb1c53446cb8d0e 0xd3c3654a698c4a 0x1cc43b285b8869f 0x31c06f86a48ecb) (w 0x1a92549c119019a 0x31c549805b00a6 0x130427783bc952b 0x2a5453b852b0a52)) (q (w 0xb1c08582be9533 0x1bca54dc625050e 0x2c40984aa18336 0xa1c16382a28263) (w 0x206c09887f31547 0x1a1c3dd834f1042 0xd3e25d845a8263 0x2a44543c067150d))) (q (q (w 0x51454f8358954b 0x12ec2748526953f 0x14c063869a954f 0x107439a8a9d00b6) (w 0x2a3454ecaa70846 0x1eec0988aa5153e 0x187428b8a62951b 0x1f1a554c82f154b)) (q (w 0xd442fa85a71116 0x18745314aa99552 0x12ec29384e50f8e 0x12e44594aab94ee) (w 0x2ab629585f51167 0x2a7a557ca951555 0x7d419c4a9f9552 0x2aac557871b066a))))) (q (q (q (q (w 0xcd619e8a9f155a 0x1f1a19cc4271559 0x19fa54fc6650c6e 0x199425c8351127e) (w 0x17bc2e385f50c6e 0x246249fc88b0b4e 0x87c49f87f3058e 0x222c33283e50b86)) (q (w 0xcd440d88210c6e 0x4c609887bb151a 0x198c19ac3e50b85 0x1a0c2e385f2927f) (w 0x7521a8c63706a2 0x42c1628199022e 0xd443f78a8d850e 0x2004402861d0a2e))) (q (q (w 0x145c34143518296 0x109c44a4aa98b8e 0x4c431b83511557 0x189454643518f76) (w 0x20044058a910fde 0x2a9c3e34a8d8296 0x2ab2548ca9514ee 0x2ab454887c7153a)) (q (w 0x146c1a88691151a 0x75a098c1310f76 0x19921a8c16b009e 0x130452c4a8d8c76) (w 0x2c605887c694b3 0x424548c103001d 0x2c605887c0953b 0x2c60588a690f6d)))) (q (q (q (w 0x2c4552c6871549 0x29c2058c7bd1272 0xb1c536891914de 0x105c21687830f6e) (w 0x1332538c0b1150e 0x127c556c7030e7e 0x17d42f983d307f6 0x1154321852b0a52)) (q (w 0x5745348788955f 0x2a1c557842d14e2 0xdfa098c1310162 0x1a4419c4a698052) (w 0x4c609880b10a36 0x2aaa19cc3e114d1 0x68c2c24a698c6e 0x4c2555c54d14e3))) (q (q (w 0x2c63de80b114d2 0xf12098c3e50cc9 0x15742fa4a698a1a 0x109c1da81d7155f) (w 0xd1c3dc4ab180ce 0x2c418d893905f6 0x2ace2918a7a8163 0x2ad603383690769)) (q (w 0xad2489c1c71225 0x244c3e04ab78342 0x2ae6343835a9227 0x1f1a55dc68714c5) (w 0x2ae60a289391572 0xd5255ec5a70bd9 0xb1c15f4abf858e 0x24e454d87b69583)))))))) (q (q (q (q (q (q (q (w 0x57454d87889587 0x2b1e43387c6958b 0x2a62564c25f0f71 0xc6c3dc4a99954e) (w 0x93412b8a7a9597 0x29ca566c2471572 0x2b3e15a8a7381be 0x159454485ff02ee)) (q (w 0x16ac1e785ed0abe 0xa0c06b4ad18c42 0x1ae40e98177159e 0x1884544806715a7) (w 0x2a2433784cc9513 0x1bcc34f873f15a2 0x1f0c566851f065e 0x1edc55c8a751566))) (q (q (w 0x24e43e087bd157e 0x91c3218295028a 0x11540588257049a 0x19c08c466f9226) (w 0x14ac1b088da9513 0x2ace0338427076a 0x17242f64ab98892 0x244c55c87bc957f)) (q (w 0x24e455c466f8cde 0x244c337831b1002 0x23ba058c0b104be 0x1fec47b866f8986) (w 0x16a42af49138fe2 0x91c0a2835a9573 0x2b3628d866b0d1a 0x244c1638ac506bd)))) (q (q (q (w 0x29fc4084ad1848e 0x9845668ad11532 0x19ac3468257049a 0x91c1ae4a7f8a36) (w 0x2b361308ac5058e 0x2044568c6291365 0x2b344894ad5902a 0x1f042618a7a9227)) (q (w 0x2b544898a990f8a 0x95c1268a7f05f6 0x244e28d866b0d1a 0x20143ff85a90cdd) (w 0x19be12f89131012 0x1a7c489c70b0615 0x194c32582e914f7 0x2a662d484c314ff))) (q (q (w 0xd5416387fb0fee 0x29da566c295028a 0x14ac31582e90df2 0x130c56ac6530c96) (w 0x2b5e3fd87f70b52 0x2b662d484c314a5 0x2b5c1638ac506a9 0x93412b8acd04c2)) (q (w 0x1eec058824704be 0x14ac2f58652958b 0x2b0c17d87c50986 0x2b160588ac50f76) (w 0x192c2fd81110569 0x130c56c85a90392 0x2b5e1728a7a959b 0x2b363e28acd0f81))))) (q (q (q (q (w 0x17ac325862b14ed 0x2a543e284c30a56 0x2b4c3794a95959a 0xba4566c1cf0392) (w 0x2b4e329864b14a6 0x1a0c3138ad71365 0x2b4c29185ed0b8e 0x95c126825f0a2e)) (q (w 0x2b4e30e88110b52 0x17dc3168acd0ac1 0x17b41fd8a5a959b 0x2b5e12b824d0a52) (w 0x2b5c53b82e50df1 0x131425e8acd1366 0x205c2d48ad315aa 0x2b1454a88151022))) (q (q (w 0x19bc12b824d052a 0x2a643ff466f8162 0x95c3378809100a 0x2c414a825f049a) (w 0xba438189128cdf 0x192c20e84230c56 0x16a40b885f50ca6 0x1c5a54ac4c315b2)) (q (w 0xb9454cc33703ee 0x1f1454a87c0958b 0x14a2569c33d052a 0x29dc1de85f307f6) (w 0x19bc0588ad295af 0x2b4c558881095a7 0x2a544024ad38cde 0x8dc56a4a958296)))) (q (q (q (w 0x2b642d481710bde 0x1f1454a87c10986 0x12f456b4a95852a 0x108c11b86f915aa) (w 0x17d42f782ff060e 0x1ffc2d4814b068e 0x2b4c54a88151022 0xd6a337c0b10cde)) (q (w 0x146c562866b0d1a 0x26cc17d8145048e 0x16a45618455159a 0xa5412f824d04ae) (w 0x112455989390f8a 0x2c633780b10f82 0x120a337c2810c05 0x18b43274a958a2a))) (q (q (w 0x2b0e35086de9567 0x18743414acd8302 0x2c455887c095a7 0x1a1c44540b18f7a) (w 0xa9c14382de9563 0xda44724ad58552 0x1bee34f86fa95af 0x35a56dc01b0ac9)) (q (w 0x2b6a56ec6950d6a 0x5ac1494adb82ee 0x1a9439742938c06 0xef419386f895bf) (w 0xbac37886f295c3 0x2b8e12088d88de3 0x2b960868105001d 0x296a573c7010779)))))) (q (q (q (q (q (w 0x35a52dc205045a 0x194a076c0ed0002 0xdbc4724ae9840a 0xbfc5594aeb8b6a) (w 0x2bbe492864a95db 0x202a578c5b50792 0xdc2c24af38a2e 0x2bde2a6856095eb)) (q (w 0xfd457cc3fb0b01 0x2bf618d87c495f7 0x2bd257fc31b1545 0x145c41a4af5806a) (w 0x2c0e17783369603 0xa9a582c54d0abd 0x2462583c80911b2 0x1592584c2c70636))) (q (q (w 0x1332585c3cf07a6 0x1c2434d8745018e 0x42c1624b0d8e6a 0x74a588c625161f) (w 0x18443324b138566 0x2c5e18d8b15854e 0x2c661638afd0551 0x2bd258dc3d30abd)) (q (w 0x11242324b1d8a9a 0x2c8619286f2963f 0x1592591c0670765 0xfcc33a4b258b6e) (w 0x1932593c4ef0a52 0x180a594c5b7040a 0x1932322c6450ab2 0xa1c5604925924a)))) (q (q (q (w 0x2cae20c83b29583 0x3a596c0af15b9 0x10a41da4b2f8052 0x16dc46f8b289663) (w 0x2cce02989409653 0xef259ac01903a5 0x81c5744b3787a2 0x2ce6349867c95d3)) (q (w 0x16e0bb805b03ad 0xb1259dc6251581 0x3642414b3d8382 0x2d062728482967f) (w 0x23925a1c16b0ac9 0x2d025a2c3c9079a 0x20ea5a0c0d90706 0x23525a3c3c9079a))) (q (q (w 0x18ac3274b49860e 0x92412986f69697 0x2d3e224848a969b 0x74a5a8c43f08b5) (w 0xfdc2c24b538346 0x2d560d1854d1502 0x118423183df06fd 0x13825acc00b16af)) (q (w 0xd841d84b5b8786 0x15925afc46316bb 0x22fc2314b6182e2 0x13a439848bf88c2) (w 0x13a439a4b6389de 0x127c27c4b6589de 0xd3e21f834e89f3 0x143c21fc5150789))))) (q (q (q (q (w 0x2da6085887696cf 0x17d25b5c5d70bdd 0x102c3414b6d8b52 0x2dc60ae898496df) (w 0xa92212c4250a55 0xe0c2454b738c22 0x130c3fd4b7581b2 0xabe157860296ef)) (q (w 0x2de652e82fb1255 0x239626185a911c9 0x192a5bdcb710f19 0xc1c1a34b7d8c56) (w 0x164c12081c296ff 0x114400741c38b32 0x2e0e1438b689703 0x2ac0528087141d))) (q (q (w 0x1cbe3978394941f 0x14a2598c0631661 0x2e1620c83ad07ea 0x2e1e1b285b50abd) (w 0x7a257dcafb0a51 0x6a415a4b89809e 0x1bcc3508a731717 0xfbc2c04b8d8dee)) (q (w 0x29a57dcafb07e6 0xd1a5c7c0a9003e 0x6c415e425984b2 0x2e4e28684809723) (w 0x17dc34185c70b05 0x19325cac64f0c4e 0x102c1d14b97860a 0xf125cdc58b1733)))) (q (q (q (w 0x2e7e26a8b9d899e 0x11fc1d04ba188be 0x137a23fc0490812 0x3a226fc4e30782) (w 0x2412271c0070d8a 0x7c0404ba38292 0xaea00fc0a70152 0x1a2c5174ba581b2)) (q (w 0x2ea630f8942974f 0x119a5d5c4e508e1 0x28841ac4bad89ae 0x288a5d7c0f71416) (w 0xda45bc4a238c3e 0x27c631189f096f3 0xda45d8c5a91249 0x2ed61b483b09767))) (q (q (w 0x121c280803f0745 0x3e44404bb7890a 0xf44ed48818922 0xb0401e812a93b7) (w 0x2eee1828bb09773 0x12125dec5a70abd 0x1a1c5114bbf81fe 0x2f0634389429447)) (q (w 0x4ba5e1c4270a51 0x10241d14bc580e2 0x4b25e3c487090a 0x2f26035815701ea) (w 0x2f2e2e583870b01 0x9da5e6c0ef001d 0xe2c1d64bcf847a 0x4a401d812e97a3))))))) (q (q (q (q (q (q (w 0x212e425868297a7 0x2f561528933032d 0x2f5e11f86230389 0x212a5ecc0950281) (w 0x6644d3484b8c22 0xe2c42280d90576 0x2f6e2e3896c934f 0x149252ec36914b9)) (q (w 0x41c0074bdd884e 0x121a5f0c10117bf 0x11c0e24be38892 0x2f9e2e7867497cb) (w 0x2fa606e80e10d49 0x2fae39a83bd1472 0xe141fcc3f907fd 0xd8422f43ff8b9e))) (q (q (w 0x19f44fd88fa97db 0x29bc1aa4bef8cfe 0x50a5f9c15d17e3 0x18c4de4143826e) (w 0x2fde26b866897eb 0xd1a4c4c0631311 0x11d25fcc30715d2 0x154430c4bfb81c6)) (q (w 0x2ffe1828a4c97fb 0x2cba600c6290c05 0x300e15482a30516 0x9ec3014c0588ca) (w 0x30260ad8542980f 0x19fc605c2430281 0x303e2498460981b 0xaa2608c193054d)))) (q (q (q (w 0x216a609c2d70316 0x19fa42dc449091e 0x13c1d84c158a0e 0x30663108486982f) (w 0xb6460dc1590251 0x307e0ac812e983b 0x30860c582d30551 0x19fa611c56f08c9)) (q (w 0x146433f4c258a16 0x18dc18e8662984f 0x10bc2a34c298b7a 0x121420484869857) (w 0x55c03b8124985b 0x11841ef8462985f 0x30ce1cb88409863 0x121261ac4d508cd))) (q (q (w 0x120a61bc4810092 0x178a61cc1090732 0x16642c981bf081e 0x30f6084848a9877) (w 0x7b261fc0630231 0x122a620c06f05b2 0xb545174c438732 0x311e3078664988b)) (q (w 0x3126302860f186d 0x150a4f4c9e90cd1 0x1512625c68b02ce 0x62c1524c4d8a16) (w 0x31460ad8548989f 0x3cc14584510185 0x315611285c498a7 0xff262bc5510ae9))))) (q (q (q (q (w 0x101433f4c598d16 0x183c3304c5b8806 0x31761eb83db08be 0x17ca480c3071201) (w 0x31861318c5f8856 0x30da631c2230b89 0x97c2f94c65889e 0x31a6182829a98cf)) (q (w 0x1202635c0f9024d 0x130c22d4c6d8746 0x31c6247889a98df 0x1212639c44f0909) (w 0x2ee263ac44f0a1e 0x105c2a24bb981f6 0x18941624c7789ca 0x31ee30f868298f3))) (q (q (w 0x215a63ec4d708bd 0xb0263fc4d70d0a 0x18944b34c818372 0x320e272854092cf) (w 0x250a642c2870549 0x6ba643c61f0b8e 0x8740ca4c898dce 0x322e30f82c4843b)) (q (w 0xa8a646c13305f1 0x62c6424c8f8592 0x214c15a4c918592 0x12141ce8b809927) (w 0x23525c0c6210906 0xca415a8325015e 0x62c14482a0992b 0x1b0613386c0992f)))) (q (q (q (w 0x11d264cc6230579 0x186c2c94c9b887a 0xf4c24f83bc993b 0x239e31188e6993f) (w 0x3286197833110c5 0x6aa651c0290329 0x16162c085850466 0x14a2652c5510ef5)) (q (w 0x291a653c3b3022a 0x1a92523c68902c2 0x24aa654c0c901a2 0x894053492b8986) (w 0x11343534cab8432 0x32be07b82ba995b 0x2e4e30e844f1725 0x4a2658c3090c9d))) (q (q (w 0x12442414cb3892a 0x16fc2bb4cb581fe 0x32962cf8ca4996f 0x1b6c0738ab702fd) (w 0x32e637b86f30d42 0x178265dc20d0ca5 0xa6a65ec2430826 0x11d265dc3091976)) (q (w 0x32fe07382b50072 0x32d2660c62b0c05 0x13942394cc38a06 0x26a2663c683198b) (w 0x220c23949a9837a 0x332626b8c709107 0x198a665c6170549 0x2662666c4d90b86)))))) (q (q (q (q (q (w 0x63c49b4ccf8c36 0x334e0ac835899a3 0x169c66ac2fb0ccd 0x14ac2fa83470972) (w 0x98c216814d19af 0x336e1e883ac99b3 0x33762e384e50cfd 0x122a66fc3e106f9)) (q (w 0x338e3418ce18c1e 0x339631484ed0ce9 0x19f2673c2d7185d 0x5641aa4ce98c36) (w 0xb4c1898c9699d7 0x33be1d2852499db 0x33c62ca840b0741 0x3ec679c06f0249))) (q (q (w 0x33de2e385ec99eb 0x492678ccf10ef5 0xe2c48f4cf981ee 0x334e16c8cd299f7) (w 0x287267ec1330185 0x311e24984d7188e 0x180a67fc4030a91 0xf2c2664d018c5e)) (q (w 0xfbc2fc88e09a07 0x188c4d44d05964e 0x11dc4db88829353 0xaec15e80d90c2a) (w 0x34262768d078c46 0xd1a685c2190b85 0x1d40974d0d8296 0xbec4594d0f85b2)))) (q (q (q (w 0x27a626c89e89167 0x3446224848d1439 0xed2689c6270cf9 0xf441da4d15809e) (w 0xfa61f48c549a2f 0x28fa614c6871851 0xf6462e4a3f8592 0x317616b8c4e98ab)) (q (w 0x227a67ac2d119e9 0x131c575489f8c6e 0x1d76343875c9a33 0x2d6a594c2031651) (w 0x13cc1ff4b5b877e 0x2fbe30f8bee87ff 0x10da59cc61b1671 0x166a21bc439077e))) (q (q (w 0x317221cc5970c0e 0x11345ac45978516 0x2d161e58b448b37 0x2d1a578c3cb15e1) (w 0x106c1ff4b47898e 0x12ec26083bc87ff 0x23ce2a688f296b3 0x19a458a860f1845)) (q (w 0x19c4684c238cca 0x317608587ee91a3 0x1dbc48388b30ed1 0x2bc57a88d49167) (w 0x74414d822d05ca 0x346e0d1827b056a 0x346c0e882050535 0x74c00981a304f6))))) (q (q (q (q (w 0x346e0ba854d0346 0x19e268ec7370c05 0x68c15a4d1f8d0a 0x348e1f086689a43) (w 0x11d2692cca916b1 0xe2c693c44501ba 0x34ae24b85429a53 0x3a696c61f14c5)) (q (w 0xe2c2c04d2f80de 0x292a699c54d1a63 0x11c41d68d358876 0x18dc3438ce89a6f) (w 0x18dc30f861899d3 0x134426c83c49a73 0x11d401a85869a77 0x1a9439d838d0b92))) (q (q (w 0x17f41ff83bd0e62 0x34fe01881aa9a7b 0x1ebc3fd8a291069 0x6dc0f54d418fd6) (w 0xe444694d4380de 0x351641c847101ba 0x351e383874b09ed 0x17f41b285ab0abd)) (q (w 0x352e14182b49a93 0x244422d4d4d81ca 0x6c5a44d4f898e 0x175a5a4c45b0c9e) (w 0x1ad40694d518466 0xb5c6594d538d2a 0x23b41f883b29aab 0x80c0c04d57870a)))) (q (q (q (w 0x33c0638acc9ab3 0x7540e98203019a 0x38c6494acd80ce 0x124c0b3812e9ab7) (w 0x357e360835c9abb 0x14646b0c5110789 0x357c34686831ac7 0x9040f24d658636)) (q (w 0x35a649386c11acf 0x182c01583771ac9 0x28f41448d690c22 0x4fa6b2c1890552) (w 0x12ac2578927047e 0x9c23283e709c2 0x357c1a581e51aca 0xc6c51e82890c2e))) (q (q (w 0x1d40ac81890552 0x138423244af85aa 0x35a6257885e9acb 0x165c007806f1171) (w 0x35ae6b484af05aa 0xd240f281b3124d 0xa2c007806f024a 0x35b625782d5054a)) (q (w 0x35a445cc2d51171 0x35961bf8d649adf 0x2bda6b8c5db0871 0x1f0457e87c30b52) (w 0xe8418d868d1ae2 0x4d41ae8d65077e 0x1bc007844d195a 0x35bc08f81e103b2))))))))) (q (q (q (q (q (q (q (q (w 0x35b40b589270d82 0xc6c1898d691ad6 0x4d624784af05aa 0x33aa6b2c5db0d05) (w 0x35a616a813504ce 0x7fa6b5c0f50249 0x60c15182891ad2 0x4d609a82d50552)) (q (w 0x26ca6b4c1b303c9 0x310400748df91be 0x77c0974c41895e 0x166c6204d6d8692) (w 0xb5409a8d6d0316 0x1b046b481fe9883 0xc4c145800f00de 0xb5415482a50632))) (q (q (w 0x76460f4d69895e 0x7666b4813505aa 0xa2c007815917a5 0x4d425782d50546) (w 0x31040f08c1e895f 0x4d46b481d9095e 0x263c2ce413585aa 0x33fc2a141d98c36)) (q (w 0x263e2618524895f 0x38c07280e71aa5 0x1874281848a983f 0x33fe16682ba9883) (w 0x129625084a50a49 0x35a611582330be5 0x1d925f3c5f917cd 0x35b62f685f3040e)))) (q (q (q (w 0x193a647c287191d 0x22842cd4d6f860e 0x11c02584829ae3 0xec01f84829ae7) (w 0x14140818b809aeb 0x16b44314d778016 0x35e62b1856107a2 0x35ee31784f10ce9)) (q (w 0x218a09dc15f0275 0xf126bec4f109e6 0x34b2218c431085e 0x184c2324d7f8d0a) (w 0x14a41e585269b03 0x1eb403b87949b07 0x1a8437581ac9b0b 0x6e42cf85949b0f))) (q (q (w 0x10a43cb4d898aa2 0x363665483bc9b17 0x6aa561cac302fd 0x17ca6c7c6f30dce) (w 0xc945a64d91884e 0xe141d64d93868e 0x17fc2c14d958832 0x12126cbc1a3056a)) (q (w 0x36662288625020a 0x1eaa691c3df1a45 0x18542d385a90aee 0x367606787ba9b37) (w 0x4da6cfc2cb0585 0x49a6d0c0c10966 0xafa6d1c0fd1aea 0x182407f8da5859e))))) (q (q (q (q (w 0x3fc4b34da78c2e 0x1c0c39f84c892cf 0xa6c00c8ac29b53 0x88c10c835a9587) (w 0x19d41f885ec9b57 0xa642b24dad8b9e 0xe142384daf86d2 0x32a439b4db189e6)) (q (w 0xc826d9c38b071a 0xa6a6dac1f903fa 0xb2448c4db782f6 0x36ee0578d529b73) (w 0x36f627584e70e69 0xaec43b81b111d5 0x36fe16589f891d7 0x32026e0c36311a5))) (q (q (w 0x6644da4c818c46 0x37163118d889b87 0x75a6e3c03f0741 0x185c2314dc982ea) (w 0x372e5e982a31806 0x271a61ec39d1879 0x68c0ea4dcd8346 0x37462d888629b9f)) (q (w 0x2f9615e8be5057d 0x27926e9c44515b9 0xe0c34b4dd580ce 0x1a5e311859d058a) (w 0x375e15a860117f5 0x328c2b84dd981c6 0x11143014ca38ae6 0x2d605a86029bb7)))) (q (q (q (w 0x11ca6eec6710c05 0x186c5e04ddf81ca 0x378e03281d49bc3 0x4aa6f2c0ef0251) (w 0x3fc0964de781e6 0x37ae16582a49bd3 0x37b614382cb17a9 0x36da6f7c4e308e9)) (q (w 0xb446574df18606 0x274e4e984649be7 0xaf26fac32910c5 0x640be4df7850e) (w 0x82410785609bf3 0x37f607c81249bf7 0x23ca6ffc10b0575 0x1a640754e0186d2))) (q (q (w 0xe4c07389ca81d7 0x381636d86f29c07 0x381e31584bf0c95 0x120a704c0ff0575) (w 0x182c1504e0b81f2 0x383e03381d69c1b 0xe8a708c0c909c5 0x5ac14d4e138096)) (q (w 0x385e2e688629c2b 0x2bda70cc299068d 0x38762d48e1b82ea 0x11da70fc6290c99) (w 0x329e213838b194e 0x1492710c4ed1785 0x218a711c42709da 0x4a2712c5ad0b56)))))) (q (q (q (q (q (w 0xe8a713c15b01f2 0x3145c64e29808a 0x38b60b585769c57 0x149247fc4ed11fd) (w 0x130c5bc4e2f897a 0x269e27689a69c63 0xa6a719c0c511a5 0x174c33a4e3584fa)) (q (w 0x6c5964e3789de 0x1a943938372965b 0x2c7658e86a09c73 0x2d4271dcb2911a9) (w 0x38f61b48b51897e 0x38fe0b8825303ad 0xdc60bb83710ac5 0x28360d283931419))) (q (q (w 0x107c1da83cf0a55 0xd9458d852a9c83 0x1b4c0aa4e43883e 0xef436a81549c8b) (w 0x39262e785f29c8f 0x752725c0670769 0x68434d4e4d8462 0x38c41c4e4f8de6)) (q (w 0x18ac24f864a9ca3 0x395608888389ca7 0x149c29484bd14ed 0x18b4180864c9caf) (w 0x396e2e886f29cb3 0x17b272ec2c90585 0x39862f98e5f840e 0x1c2638487450995)))) (q (q (q (w 0x375a731c38d0765 0x399607180330062 0x17d2733c6ef0dc9 0xf2c2f64e698796) (w 0x19fa735c5af0c96 0xfd41d64e6d8d12 0x39c61b08e6f87e2 0x2742739c5a90bd9)) (q (w 0x399c0d64e758216 0x39d63128e749ccf 0x39de19683270ded 0x39da6a7c43d1a9d) (w 0x1ac0934e7982da 0x39f6167835c9cf7 0xa6a73fc6891131 0x12e47114e818406))) (q (q (w 0x3a163bb81249d07 0x160a743c3690edd 0x3a262e4898d0bee 0x1c2e34f870b061d) (w 0x218a745c1a31a99 0x13142124e8d89ce 0x3a3e11b85f2884b 0x380a748c0e70d35)) (q (w 0x8dc2c14e938352 0x13c5ae4e958462 0x3a6610785f49d2f 0x116a43ac36910e9) (w 0x34434d4e9b874e 0x3a7e01c81d49d3b 0x3a861fd83f10be5 0x11c4751c0371b75))))) (q (q (q (q (w 0x351a752c43d1072 0x142c6bf4ea79ca6 0x3aae00e81d69d53 0x1a92756c3f508e9) (w 0x1a145314eaf81ce 0xb9410486f69d63 0x7540eb86a10462 0x44408980e1068e)) (q (w 0x1a941c984749d67 0xbc64d4eb597d2 0x3ade0d2839303aa 0x3ae6021823f0389) (w 0x157a75dc2eb0e09 0x1cd41b7845b193e 0x20e423a83f5094e 0x31c066843d1d66))) (q (q (w 0x1a8434d8ebb0c06 0x31c066843d1d6a 0x12a275ec54d1d6e 0x2c6c22d42f185e2) (w 0x322c3e34b1b86de 0xbac3014ebf8f6e 0x1a8437b862d1d83 0x3b0e06380cd087a)) (q (w 0x2be2762c4a30c05 0x3ad41de8d450722 0xfdc43f4af9887a 0x3b1e27984711a8b) (w 0x1c0a764c3bb0995 0x97c75e4ecb87ea 0x14c74f4ebd852a 0x3a7e5f486a508ea)))) (q (q (q (w 0x44c0ea8231035d 0x156417f864c9d9b 0x3b0c37981d30bee 0x1a6c34c86e5035e) (w 0x31c066811301c2 0x2bb2761c24904a6 0x3b3e39a86f3097e 0x462768c4bf1695)) (q (w 0x3aca769c0530686 0x31c066883904be 0x1b9412f8ecc9dab 0x2c32766c0e10d32) (w 0x241c1c68b45093e 0xfd4066843d156a 0x10f476684751daf 0x3af476a80c7019a))) (q (q (w 0x3347618eb29d9b 0x38f41de4ec3818e 0x33421e8e9f1db3 0x1a6a76dcd19018e) (w 0x94c1248ecf1da6 0x3b0c23a83f51db6 0x33421e8ecd1a32 0x92675e8ed5018e)) (q (w 0x193275ec6a51db1 0x9243d94ec38b6e 0x3b361b7845a8493 0x3b3e0d18d4d11a5) (w 0x2ad476b8b451d79 0x2d1606380cd07ea 0x684029834303a9 0x10f45fd8b451666))))))) (q (q (q (q (q (q (w 0x9243d980e31072 0x128c14985628493 0xbc4382429388b2 0x253c3dc42f18bf6) (w 0x18bc769c7c70f6e 0x2b2c14982f10c06 0x10f441c80d9052a 0x18ac17886028527)) (q (w 0x2be414987c5097e 0x15341b88b1b0d42 0x3741248295087a 0x199a149c83901c2) (w 0xbc64058637157a 0x202a76ac6231581 0x3b5e40187ef1d52 0x20c43fd8ed51011))) (q (q (w 0x3b6e43f8ed29db3 0x74c0eb822b035d 0x2b5458487b69dbb 0x5ac124810f1596) (w 0x33434c86e51dba 0x384149811301ba 0xfdc76d4b099072 0x2c2476c8d191d7a)) (q (w 0x3740708293019a 0x10f441c847101b2 0x2a8c3db42938492 0x2022584cacb1dae) (w 0x1a241ac4ebd9da2 0x209c57e8861106a 0x3af43db82c70c9e 0x180c38282e71612)))) (q (q (q (w 0x139c24f84a709e2 0x2c6c0638af90d42 0x10f42a68a0d06e2 0x2be61498249052a) (w 0x2c2623a80d91da5 0x11d475ec03903a5 0x3b7276dc0e100a6 0x1a6423a86e50226)) (q (w 0x33421e8edb168a 0xa144894edf818e 0x156c328860305ce 0x127c253845b0aba) (w 0xb94322864c850b 0x18a411686f71d76 0x9243dc465182e2 0x3aee57f87b69227))) (q (q (w 0x3a7c39f86510995 0x13cc1de87030e62 0x2c643fd465189e2 0x33421e86509633) (w 0x23ba328cedf018e 0x10f4328845b0aba 0x2c22328cd191dbe 0x34643288d4707ea)) (q (w 0x5ac75d8b19050a 0xa540638edf02e2 0x18b41854651887a 0x157438786530c96) (w 0x130c275845b077a 0x2c6468c82850ca2 0x5ac0b889131d76 0xa4c57c80c71dbe))))) (q (q (q (q (w 0xa161248295087a 0x1bbc6be8713066d 0x7540b8822d1636 0x14c76d85ff0502) (w 0x2fec5a281a1197e 0xa140718839087a 0x270a124c7b30492 0x3b0a142c31b0d16)) (q (w 0xa4e2788ca11bf6 0x1fec41a82871915 0x244e316864c8ca3 0x6040ea81f1035d) (w 0xcea57ccedd1ab2 0x2c260c081f303e2 0x2c663fd82c70575 0xfdc1de86ed1db9))) (q (q (w 0xe2c57c4b458afe 0x1a6435086e50dbe 0x37407080cd0226 0x10f441c847101c6) (w 0xef2761c249052a 0x11bc5f48b2307e2 0x3b8619e8ed29dbf 0x11bc08984590761)) (q (w 0x3acc1938b4c9dc7 0x3b0a759c4f70f72 0x97c0eb4ee39dc6 0x13c43dc8b091dcb) (w 0x1a8436f87131dbe 0xa5407180e10d32 0x1a843a58eb29613 0xf2429580e10d32)))) (q (q (q (w 0x116c58483b70772 0x3b0c124843d1dc6 0x44c08880c7019a 0x3b7c2788ed29613) (w 0x3ace19e80e301b2 0x1f12769c24706b5 0xf4422d4ebb9d76 0x3aec26388ef1dbf)) (q (w 0xee41db843d09ee 0x116c1e4852a9d77 0x3acc1db8ebb16b2 0x1a64352874b1612) (w 0x31c0668ec3087a 0x2c2608880e101c6 0x3a7c3528d591db5 0x64c0074e9f8dc2))) (q (q (w 0xef41e58e4a9d67 0x3340638e9f1d77 0x11d41fa82950492 0x3b0c24f843d1612) (w 0x18d43014edb88b2 0x1b9436f8af88c6b 0xe34771c6990d42 0xef2773c0670716)) (q (w 0xfd42788ee986c6 0x3b9c23a4eeb88ea 0x3b9e21e80cd018e 0xa92775c43d1dd5) (w 0xa045a681d702d6 0x1cdc350860304f2 0x129c033838b071a 0xaac16f8eeb09ee)))))) (q (q (q (q (q (w 0xfd408787b91dce 0x3a7c3aa8ec308ea 0x92406680c71612 0x10f476d845b052a) (w 0x33de67b86829dcf 0x3a7c23a83f51dd1 0x92406680c71612 0x10f476d845b052a)) (q (w 0x3b6e7738ec309ce 0xfd422c849f1d75 0x3340638e9f08ea 0xef275dc43d052a) (w 0x82c04e4ee789e2 0xa0437b825503ae 0x3b9c27b84a70c06 0x55457c819b0106))) (q (q (w 0x1ac436786e50dbe 0x1cdc34c86a1159a 0xd8c1d2838d0232 0x3aec22d80670716) (w 0x3a7c3aa847507ea 0x10f414a80cd018e 0x35640ea409d867a 0x2ba453f420b83a6)) (q (w 0xcda358c5f5049a 0x3ba422d4acd846e 0x2742738b5915d3 0x11d41fa8e9f1db6) (w 0x3b0c06680c71612 0x1ecc1248295087a 0x92613185f4813b 0x1fac3f28ea90fd9)))) (q (q (q (w 0x8143854b098fba 0xb9411b83329d3f 0x24d275dc85d10fe 0x1a84382409d813a) (w 0x18a46a783bc8e0b 0x14aa761c4f109e6 0x3aa43d04edb8296 0x186c2ed89429dcf)) (q (w 0x3bb604e879a9dd7 0x3bbe57b81c91339 0x2be2778c4fd0789 0x153c39b86d70dda) (w 0x3bd651487f49de7 0x244a77bc18103a1 0xe14469491385fe 0xb3c15d4ef986d6))) (q (q (w 0xc6c345835e9df7 0x3bf473f88349dfb 0x20a273fc2d502ce 0x39fe73f882710da) (w 0x1bca770cee10f69 0x2b2c1784c899912 0x5c75542f19012 0x1edc51487c69d57)) (q (w 0x1f1443687c69dff 0x3a22781c4b91e03 0x3c043dc4f059406 0x3c260e085989e0f) (w 0x19a458a85a71685 0x2cd60098b34962b 0x3c2e009801903ad 0x3c363d782cb0ff5))))) (q (q (q (q (w 0x3c3e042806b0099 0x3a94788c25f1e15 0x3c5604e87b91e27 0x3c5e57f82b30f6d) (w 0x131c25f8b4510fd 0x640e980370f8a 0x11c414a8ea50026 0xacc04e8839087a)) (q (w 0x4c00c81d31e2e 0x3c5441c809d1d4a 0xfdc2f64b45852a 0x59c5d34f1587de) (w 0x2bfc3d087f505aa 0x92e12586f29e2f 0x3a8a78cc1591965 0x20e422d84710036))) (q (q (w 0xa5404e8ea3887a 0x3447084b45968a 0x1dbc107830e9e37 0xdc7084f1d8aca) (w 0x34441c843d08e2 0x3be46d98d009c23 0x32421e836906c6 0x3c8619587b89e3f)) (q (w 0x3b8e00d83691dc5 0x3b725a2cb450f69 0x138a791c3a70716 0xda44594f2581a2) (w 0x21260b688489167 0x211a793c5bd0aed 0x21402648478612 0x4c00c8b129e53)))) (q (q (q (w 0xc3c10281d09627 0xa6c423832b0566 0x1a6c386832f1092 0x384413d80e501a2) (w 0x11c401b809d168a 0x17c2423c839087a 0x17c612681d50466 0x1cea5a2c61f1b49)) (q (w 0xe141c58da58e62 0x384439886349c23 0x9343794f2b870a 0xf4c2dc4f2d84ae) (w 0x131c25f87349e5f 0x92e12a824a9e63 0x3b8a12ac3011c69 0xa8a71ac38b074e))) (q (q (w 0x3b8e165828713fa 0x3c92764c3b71d91 0x11c401b80af013a 0x138a792c839087a) (w 0x2747894f33815e 0x15642f64f139e4a 0xef437681ae9e6b 0x1ee279bc3850716)) (q (w 0x20e406c88471dc2 0x1cf2770cf131e4a 0x180c2518f13864a 0x9ec21e81751b66) (w 0x2a8655081d09e4b 0x3be431983291971 0x36cc22d860306c6 0x9ec352843d1e4a)))))))) (q (q (q (q (q (q (q (w 0x3252792c16d02ea 0xba439e4f398346 0x15da79ec4a31e77 0x3cb40e8465f8cbe) (w 0x66c0e84f3f85ca 0x39c0688f249e83 0x2d345504f2581ca 0x9ec14d830305fa)) (q (w 0x194c76f83bc9543 0xa647928ed11e62 0x1a6c352843d1542 0x39407380d10d42) (w 0xbbc39e4edf870a 0x752792c4a30e7b 0x18cc65c819b045a 0x116c1d38363077a))) (q (q (w 0x9ec21e816d1e4a 0xe9c0eb4633870a 0x3cf4187845b040a 0x10f4319829b05d2) (w 0x18ac57442e984f6 0x36cc30182e91e62 0xe14386843d04f6 0x3cc41728f1c85d3)) (q (w 0x5d41b489071d0e 0x10f41c28edf05d2 0x34434d870d0d4a 0x20a174c0e501ce) (w 0xf443294083846a 0x1f944368826846b 0xbbc301430f9052 0x18ce2fd864a85df)))) (q (q (q (w 0x11c4174809d1d49 0x211c7708839087a 0xba677088391626 0x3492423ccef08b5) (w 0x130c4834ae9870a 0x2c1e58387de9627 0x3a8a677c2d50551 0x10c0e24d258986)) (q (w 0xd8c1c68ef89d0f 0xf1276fc4751d4b 0x34b43fa4ee18c72 0x3af60198ebc9df3) (w 0x11d401a802f03a5 0x187c3db4ebd9d7a 0x3c963e38a631e3b 0x2ebe34582cf175d))) (q (q (w 0x39a279ec3d10be9 0x1ec2734c70907a6 0x3be44144ee79dce 0x3d0e75487b69df3) (w 0x87277ccef90f8e 0x1a143e34025804a 0x8762728ef90f7e 0x39a6750849f1cd1)) (q (w 0xef210ec21d0f89 0x1d9277cca771e7a 0xd1c29085f507a2 0x32a475e816d0532) (w 0x10f412f8ea11df2 0xa6475e4ef989ce 0x2d6428f8ca9068e 0x97c7508ef908b6))))) (q (q (q (q (w 0x19cc6334ef9887a 0x32a473c8ebc9e7b 0x3cf41e483bd0e62 0x39a410e845b09e2) (w 0x10f412f8ea11df2 0x187c55d421d85d2 0x3cf63fb88051df3 0x2aea7a2c68b1051)) (q (w 0x1a144014f1d9e3a 0x3d144054f478d0e 0x34b43f74f459e8e 0x1ee278ecf1d1e93) (w 0x13943e38f1d0d0e 0x3c7610e82e90f8a 0x180c12686311af9 0xd40b6829703aa))) (q (q (w 0x32a423a8ebd00ae 0x10f469e83bd1d4a 0x32406884f309e2 0x1a2c07b8cb29e97) (w 0x1edc0ac82cf1cfa 0xf442fa8e7d848e 0x11a422a8f4b0792 0x116c73e8e689e97)) (q (w 0x11543dc879b1e96 0x87404e843d08d2 0x39f678e82e909da 0x13c0388a1503a9) (w 0xafc147800f024a 0x10c11f81c50c46 0xb3c15d81410332 0x1ebc3fd80f710c2)))) (q (q (q (w 0x3c742768e7d1012 0xba4272809d043a 0x28561fa8dee843b 0x2c2c24f8dbd0995) (w 0x1a6c3a4836908b6 0x3af406880c91952 0xba421e821d02ea 0x37be0728474843b)) (q (w 0x180c73c84a71e25 0x2a840b68f390e6e 0x32434d86a11952 0x34421e827b197e) (w 0x1cdc39e86029543 0x180a39ec27b0b0e 0x72c39b829b1e76 0xfec1d9873d0346))) (q (q (w 0x9ec27b83f507e2 0x15d4417473d8eaa 0x209a73ccf450cfe 0x39e441a88091cda) (w 0xcdc172829b02d6 0x168c2c385c70b9a 0x152c39d857b0346 0x1cf425386031b66)) (q (w 0x1c5c3508ca909ca 0x9ec1b080c9000e 0x13cc7744e6d887a 0x39b66548e6d09e2) (w 0x1cf6654843d0e79 0xad40d186711a39 0x347423783ac9a3b 0x127c26583cb0e7a)))))) (q (q (q (q (q (w 0x1d245508e6d08b6 0x32fc06882e91952 0x1cf610e843d04f6 0x2d64550c36308b5) (w 0x1a6c39e84eb1b7a 0x34417480c91952 0x87421e827b197e 0x39b630d87c28e7b)) (q (w 0x132a73cc6370cfa 0x10f44838b0b093e 0x132e654874902ea 0x13ac6de8b591d99) (w 0x324654869b0996 0x9ec0688cbf0e7a 0x876174843d043a 0x11d2265cea10779))) (q (q (w 0x1a6437284e31e46 0x34421e82971d7a 0x2854798473d8192 0x34421e8ebd0d36) (w 0x1cf422d8a158192 0x132a39ec43d052e 0x2d34768865307a2 0x180a265c30515da)) (q (w 0x3a946d98e7d894e 0x32406884e308ea 0x187c33e4ecd887a 0x1cf639e8ecc9dd3) (w 0xfc423a802f0765 0x3c4e6a38ecd87ea 0x21747688235087a 0x116439e8ebd0532)))) (q (q (q (w 0x274174821d087a 0x3c8e02b891c9e3b 0x87439e8f1d071a 0x11d239ec09d05d2) (w 0x1b1478ec3f501d2 0x10f46548007077a 0xec2003c0c901a2 0x1c79cc38d00ae)) (q (w 0x1cf422d849f098e 0x10f410e82e9013a 0x5d450a89068e7b 0xba404e843d0e7a) (w 0x68c2c3473d843a 0x11647378f30942b 0x9ec65f80c90d36 0x3cfa79dc0d1087a))) (q (q (w 0x1cdc76881a30532 0x32434d84a70c06 0x9ec65f8ca901a2 0x3d0437b4f3f887a) (w 0x53c14c83010496 0xf442958cbb0ca6 0x9ec1de84f70792 0x73c750424b8eaa)) (q (w 0x7420e7c27b0536 0x1bdc7a0c19b045a 0x18b40e782990612 0xecc50a87370c06) (w 0x92c1fa83f107f6 0x3cec22d84cb1e7e 0x1a8434d8ec30d9a 0x2740648ca90d2a))))) (q (q (q (q (w 0x32fc068821d05d2 0x73e39e843d04f6 0x1bdc0cd822d11d1 0x32418083090d42) (w 0x32fc0e781750536 0x87439e827b01a2 0xe9c57c41cf887a 0x3b7210ec47513b2)) (q (w 0x97c734424b8dd2 0x82c01a84748997 0x1b7c1c6873d80ae 0x2be60008ecd0e62) (w 0x335a5ebc04317ad 0x231c5084cd784be 0x20d4786828713f2 0x1fac3d7882d0ff6))) (q (q (w 0x1b7c375821c9e77 0x38d423a421d815e 0x38d600d843d09c6 0x3bd67a18ef50f51) (w 0x3dc64283510249 0x1ff441482cb02b6 0x2c2412f8ef50f62 0x34b43ee43519e76)) (q (w 0x3b8c4054d2d8fda 0x34b478b87ef0f46 0x139479d83511e8a 0x1cc410e8e3486a3) (w 0x10f400d836315f2 0x874734845a843b 0x13cc278843d04be 0x101c4b74e6986a2)))) (q (q (q (w 0xaec0a0835d0142 0x3dc34581250a8a 0x1f743ef88af059e 0x1ee2050c7e50f3e) (w 0x116c25c80a11e2e 0x139421e8e69043a 0x2861a884f309e2 0x188c10e8a131061)) (q (w 0x56c092804f0586 0x1fec4138f0d01ee 0x13cc05087eb0f5e 0xba404e835109e2) (w 0x87422d40a1839e 0x1f7c2e38c670a3a 0x18dc30f8abb0d06 0x139421e87ed0fba))) (q (q (w 0xd4627384ed09d6 0x101e27384eb0439 0x147c3e3863719ad 0x10f4203845b0a3a) (w 0x28a4405440789da 0x284e57f896f8f46 0xc6c0ac868706b1 0x1e843f787fd05aa)) (q (w 0x13b41a884071426 0x1f7c3438d2c86a3 0xd446a044078fda 0xba404e80a109da) (w 0x171c50a40a1839e 0x186c33f87e9146a 0xd4634586371332 0x236430d85db1a3d))))))) (q (q (q (q (q (q (w 0x284e436886b100e 0x74a66bc2831bb9 0x3534352801d002e 0xd6411d89269a5b) (w 0x1a2473f82d51186 0x11d406c8c671012 0x351c1fa83f107f6 0x3776413815b106a)) (q (w 0x39a612f8f0b1aa5 0x311273fc0130769 0x1ec4414880b02ce 0x59c1ac4c459e8a) (w 0x16f40ca4ee385aa 0x3c3612f85f49deb 0x1a14667cccf0f85 0x3cee21e89d90c6e))) (q (q (w 0x17d40eb85a71c59 0x3cfe2a88e2d84be 0x20927a1c833105e 0x3d0c79d88231e7e) (w 0x11bc1d289d9074e 0x19fa79dc361087a 0x3d0e50a8f3f8b8e 0x3cec7a5cc1f08e9)) (q (w 0x6c0e782e9087a 0x132c22d4f3b8142 0xba479d843d0997 0xe941d38e2c9e77) (w 0x38b6416855106c2 0x11bc71689d91061 0x2bc7344e2d887a 0x10f4716847501ce)))) (q (q (q (w 0x73c050832b1e76 0x10f4265809d05d2 0x31143f644cb85d2 0x3d142728e78988b) (w 0x11bc4ec8e2d988a 0x6c21e8f4b087a 0xd461a887de9cd3 0x335c39d83630e61)) (q (w 0x13cc278843d1d4a 0x38b41744e799cd2 0x73c32184cb013a 0x17c419b4e2d838e) (w 0x1d5414080130e36 0xad46a983d30796 0xfd42378d4709ee 0x68c7a18d4d1c06))) (q (q (w 0x39a422d849f1c5a 0x139421e8f45188a 0x73c32180a10996 0x38b60e3809d05d2) (w 0x307c734c3cb1cfd 0x73c23a86430e12 0xba471684f309e2 0x71c32180a108b6)) (q (w 0x39a46a94f3b887a 0x13c4734cf390e12 0x10f422d8e2d09e6 0x27417481cf0c86) (w 0x72c1084f4d838e 0x1be418683b5039a 0xf541e983cb0e1e 0x1c2468e819b065e))))) (q (q (q (q (w 0x132c7a680b31a9a 0x38b427984f1039e 0x10f432180a108b6 0x71c1748f3b08de) (w 0x6c73c8f4a8423 0x73c050843d0422 0xba432184cb013a 0x2cd46a94211838e)) (q (w 0x68c6a68e03061b 0x2740e782111a3b 0x8460e386430142 0x175a716c28105dd) (w 0x39e62f685f5045e 0x2740e7801b1aa5 0x39c76f4f3b838e 0x190c050843d1e76))) (q (q (w 0x71c174821109ce 0x1fb467487e89e77 0x2c0c3014ce98fbe 0x38441778f2a9607) (w 0x394059847506c6 0x190c050843d1e76 0xba410884e709da 0x190c6b642ef838e)) (q (w 0x353459a80d29e77 0x68c6a88f3a9e9b 0x1c0c3b986b51e9a 0x116c28e84c10e62) (w 0x2740e7843d05de 0x13b427586430142 0x71c174821109ce 0xc941b18f2a8423)))) (q (q (q (w 0x3cee156860285df 0x1a940cd80b31605 0x2be438d801b1a5a 0x13ac1de8dbd0e66) (w 0x10f41b184e709da 0x2c0e0e381cf05d2 0x34b635d86dd0301 0x73c04e8b030439)) (q (w 0x71c17484e709d6 0x3d3e10681809607 0x10f45818c6f0f89 0xb9c37a4b038422) (w 0x1b5c36e854f0c06 0x129c7298ed11e9e 0x6c050809d043a 0x73c7668ebd000a))) (q (q (w 0xb9e21e81c705d2 0x11d430183a71de5 0x10f471a80af0166 0x6c0e381cf013a) (w 0x73c174821d094e 0x1bd617381c7013a 0xb9c37a8f331d59 0x71c04e801b05d2)) (q (w 0xb543d042e7887a 0xfd439e46f5858e 0x1ad435d87030dba 0x1cf6002800101a6) (w 0xfd47088c011a8d 0x3ccc6a984750166 0x1c1c3518f1c9803 0x6476e86e50dd6)))))) (q (q (q (q (q (w 0x1cf460080030026 0x175c12685f48007 0x131c00146a38bda 0x284173845b093e) (w 0xba404e81cf087a 0x11d2375cb03038e 0x10f4600c0e7071a 0xcdc172864e9c6b)) (q (w 0x129c30187370e36 0x83c65043379a8e 0xcdc278885d11de 0x354c0598d4d0336) (w 0x307c23a83f51c6a 0x2740e782e9087a 0x11643758b03038e 0x176c49343378036))) (q (q (w 0x38d6344867f06b2 0x1cd4352873319ad 0x13c42798af9077a 0x218416a8e35106a) (w 0x1ebc4048831104e 0x73c21e83370fd6 0x71c17484e5013a 0x6c3758b030422)) (q (w 0x2be65e68128866f 0xd8c19b4cd797a6 0xd7411e8926866f 0x1a2416a81671dc6) (w 0x20d416a8e349d5b 0x2024418882710c2 0x351c263879b0fd6 0x3cea430c49f09ca)))) (q (q (q (w 0x3cc435f8f4d0e66 0x73c21e8ec30c52 0x1f140e382e9013a 0x73c174809d10c2) (w 0x116c5818211038e 0x84621e86eb066e 0xfd41f883370759 0x8460e382e90422)) (q (w 0x34a19bc62d0cdd 0xef435f89d9015e 0x1b746ac466f8036 0x354c35d8ebd1d6e) (w 0x2740e7843d01a6 0xf4435846bb838e 0x130c637866f0792 0x8440e7809d087a))) (q (q (w 0x71c17484e709d6 0x1ac468e80a08d63 0x8440e3809d039e 0x1b764b787ee8d63) (w 0x1ea2375c2fb1da1 0x502430c15902c2 0x2c0e33f896f997a 0x22bc3f680f70d12)) (q (w 0x1f943cf87dd0fbe 0x187c4e08be49a3b 0x59c3df49c1850e 0x1a24756867e97cb) (w 0x1ee43e387bf0f36 0x3dc5044d1d9a3a 0x1e6c3db8aa3124e 0x1bd63dc86f510c2))))) (q (q (q (q (w 0x4940278a350761 0x1f7c45782cf01ee 0x87437a879f0fba 0x27468e84f109e6) (w 0x71c17484e5039e 0x1ac635882110af6 0x71c0e7809d0619 0x8440d18d4d1c06)) (q (w 0x280c0e942118d62 0x1ac64b28124861b 0xaec15f8bd70281 0x87237ac28701ee) (w 0x139c27581cf013a 0x10f463781c705d2 0x280e74586ba843b 0xc1c0eb8f4f0ca5))) (q (q (w 0x218c36d8b4d074e 0x139c2758dbd0e62 0xd0432943a795da 0xf241e8852b17af) (w 0x11d419483a71a3b 0x31bc00d821d183e 0x73c174843d0986 0x34a10ec211038e)) (q (w 0xe9e0028ebd1a5a 0xb9c35d80af13b1 0xb9e21e845b0036 0x1aee23a83f51a8d) (w 0x2740e7843d1b76 0x71c174849f043a 0x131c39e8f11098e 0xba421e82e7093e)))) (q (q (q (w 0x8440e3809d039e 0x34b615981d085cf 0x1d3c3998e7d09ed 0x35340cd81f70de6) (w 0xfd41d38d530166 0x351a1d3cc1f08ea 0xc1c768865307a2 0x280c576821d074e)) (q (w 0x6c60f847507ea 0xb9c04e81cf08b6 0x71c174843d0422 0x10f460f86ba874f) (w 0x127c173821d039e 0xe9c26381c705d2 0xfd4159847485cf 0x84478882e6874f))) (q (q (w 0x1cf46dd89d885cf 0x8743148d4f0006 0xb9c21e81cf09e2 0x3c440e382e9013a) (w 0x844173832b0422 0x8760a883468007 0x3caa173c3290ded 0x11d42768ea50166)) (q (w 0x116c00d8c1f064a 0x132c17484e7087a 0x71c00180a1039e 0x10f422d83630422) (w 0x68c6a88d6c8e7b 0x1afc7a687310ee6 0x1cf428e84c116b2 0x132c27584ed09ce)))))))))) (q (q (q (q (q (w 0xba410880030142 0xe0e3809d039e 0x2860ea802f08e9 0x16a452989a10ca5) (w 0xc21e8b128423 0x1cf621e89068997 0x2ec40014a038006 0x1aea589ca0308b2)) (q (w 0x127c21e86bb815e 0x280c26184c705d2 0xbc0ea4d59838e 0xfc41fd8f349c07) (w 0x356406986b50e06 0x192456d855f0aca 0x131c174849f1626 0x71c04e81cf0006))) (q (q (w 0xc2a2afca0308b2 0x19242b2817105ca 0x153476e4b1395a2 0x4009801906e2) (w 0x1c3c5894d5981a6 0xc174855f1d86 0x280c22c81c7039e 0xfd40ce80a08abf)) (q (w 0x1af4381869f169a 0x2860698d530d6a 0x1aea0cec3690005 0x1b9c6ac46bb893e) (w 0x92c3624b138d72 0x3af46a980e90026 0x249437886448497 0x5c405081f505fe)))) (q (q (q (w 0x11d4432824b0032 0x2c4c79883f507f6 0x73c21e819d0d76 0x132c0018d19013a) (w 0xba42af8a03093e 0x16dc73b40a1838e 0x127c27987310aca 0x7d40b88e7683eb)) (q (w 0x34642798731033a 0x284501849f0006 0x2860e3855f05d2 0x2c920facca11a8d) (w 0xfd41b481f502e2 0x346421e80e508ea 0x127c26180030142 0xba2125c1c705d2))) (q (q (w 0x28468c81c703ea 0x354c59a83a70006 0x73c2b28ebd0b6e 0xba424f84c3013a) (w 0x674501824b038e 0xe9e00180a1087a 0x34c23a8ecb0d69 0x92c1d38019183e)) (q (w 0xba421e8a03093e 0x34640e3809d039e 0x37aa050c0030142 0x33a43f5424b850e) (w 0x2a047168acc874f 0x3c1c20344cb8a9a 0x12e427284ed1a82 0xc3e18788028abf))))) (q (q (q (w 0x191607b815b0251 0x2c640a0857b1d71 0x1ebc3fd80f71db2 0x1f7235dc8611e2e) (w 0x1f943cf87eb175e 0x3a1235dc8610d76 0xa1c16580f702b6 0x1f7c3d187ef1006)) (q (w 0x73c04e855f0d76 0x15540e382e909ca 0x157e50180a10006 0x18dc2eb824d1129) (w 0x202440582f11596 0x1dcc26583a71e02 0x13045ac87310e36 0x13ac276851d0a3e))) (w 0x28427281cf087a 0xba4501849f0972 0xbc6001855f038e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,54981420556329),(3,1927051767851252924138447939239942),(15,62871669684270893737582734),(18,98967322140813),(45,454889953395154949),(48,22542404493329),(65,148439304364038),(78,92364815900697),(80,68725315903529),(88,8412530502476195242009),(90,67076786372627),(95,100067639189659),(117,3172948079714691497988),(118,688378080897443154994013593618),(152,9445872513899875115196),(154,8265100717857529208985),(157,8302034716959037333646),(161,8191336255710456594574),(206,47834460626985),(207,31131979875570177766735876),(225,609136625549358428175966994566),(231,756652571858739241),(236,77077544414117043620905126),(250,29017724957491957525307436),(251,220455974060076),(261,88255274414892394825711620),(264,828761845627920476),(270,87046201079882417162092560),(282,563000536124137532),(292,59378997141521),(293,100617461989529),(298,68723436593188),(300,292766964148076561),(302,292766963879641105),(322,9335065932172424052917),(329,21104030036373894519718715196072099895),(343,549493036112338967),(349,101167352037526),(353,1107986675685302422),(371,1819489987478347820),(372,756656420283916329),(375,1405115744178597622997664681526676739863273522),(376,436896998315524137),(378,138004615659709),(379,1108009767241474203),(390,6789226060323047637000),(391,67707963033333395198836788),(410,130307430523052),(411,563003834994483255),(412,130307430326437),(423,53332421550148),(424,42374274372414037024055559215896756265),(440,454917444138770437),(478,224306412503116),(500,16913375373),(508,38387453479846891496267846),(510,9445872513898734166197),(511,8523538511),(515,76472749255711228795732020),(530,563003284902903825),(536,123709689569425),(539,15034097808),(540,1071984270166769830),(543,122610177990860),(547,14351972260597132320786),(575,14966907031),(577,999917878962077846),(580,119859049816219),(594,53332421533776),(599,9445746396616225054880),(623,138553499295956),(625,1992356458997280194564),(636,12913288357382778961998),(679,213861857525859),(687,391859901120823337),(706,88859848212345678522023942),(715,1031423831812808851),(717,125358822826131),(760,486432743375577096),(793,68726725247027),(794,1000293637481139055464473378866),(802,1013428675763691673),(808,76169005104756330836492342),(814,77682818922115706626941092),(815,76473007717346079250292900),(823,2089311044680355616084878648836120),(828,9445881522749001547998),(831,140754603065566),(832,1135032458745126981),(842,213856219611140),(843,589329282504676333603024257111),(844,216055242866692),(845,218254266122244),(846,38487470710809),(847,213858904293420),(848,222652312633348),(849,110621361560689984511000617),(850,224851335888900),(851,945855437886111891),(854,3252489),(855,3318025),(856,6789122479188200783942),(859,3219733),(860,3252501),(862,3318037),(863,3350805),(864,106115355779241),(865,3252503),(867,833250047998459944),(868,3350807),(869,141304224292990),(873,3318049),(874,3350817),(876,3219749),(877,3252517),(878,7084364945110549839896),(880,3350821),(881,3186983),(883,3252519),(884,3285287),(885,103912238178389),(886,3350823),(887,216057927548972),(889,217707194990636),(890,67102172214689293197901977),(891,222105241501740),(892,224854020571180),(893,167679415926828),(896,3350833),(897,213861052039244),(898,17531416866987303042596868),(899,216060075294796),(900,4575224926977527496780),(901,4575080794195117850668),(903,3350845),(904,3187007),(909,3350847),(910,106115154387079),(912,3219781),(913,3252549),(914,3318085),(917,3252551),(918,3318087),(919,15053002578593220976646),(920,222657145061452),(921,218259904036963),(922,217709342736460),(923,224307217989731),(924,216060880781411),(925,222108194734179),(926,55531511930965),(928,3219805),(931,3318109),(936,3318111),(937,1040432681274671254),(939,3187055),(940,3219821),(941,3285359),(942,9408978994412616286377),(943,69219341984054532276715580),(944,69218973125751846554542140),(945,3285357),(946,37480722248671019093557292),(948,486444289657053225),(951,454900949786730537),(952,138542827675701),(955,8412544059460740776073),(956,8560329705973257527462),(957,8560329705973257527465),(958,9445872513899271258316),(959,9445872501804441993429),(1051,56631157776466),(1052,51682885672982),(1053,563009333223923780),(1054,77077323026176458423279776),(1055,869298094323679385),(1056,9408812373322977894598),(1057,463909248217432086),(1058,56631157776406),(1059,3579091739247865643079),(1060,2576009637333004807194080471728132),(1061,77078097798414408218697862),(1062,8744707058774215925929),(1063,1153061708313116883),(1064,15101321420),(1065,51682885394454),(1066,9445872506202152960213),(1067,1153061709319864540),(1068,9408839395470833500310),(1069,140202162692249),(1070,69827377725500),(1071,10268893316),(1072,106113677393944),(1073,3320765255823988736044),(1074,60480052568134),(1075,1148557007965921468),(1076,192970331111500),(1077,1148557008301686972),(1078,1148557007965921461),(1079,77077323035185857238147232),(1080,1148541614803321025),(1081,9408979012007419617453),(1082,55531042136100),(1083,1148519072331612310),(1084,833250047998476328),(1085,833201119059836952),(1086,968375087236792470),(1087,69827377872990),(1088,1108009217821393049),(1089,572017632124526614),(1090,572017632124526662),(1091,869279400746729614),(1092,833265441161150488),(1093,1153061709319864508),(1094,837769048171552933),(1095,135802304004277),(1096,106115288473640),(1097,101715093749800),(1099,103366442524819),(1100,1153027619828400281),(1101,120960776331477),(1102,101167352062087),(1103,1148555906575171765),(1104,1031425481885687955),(1105,9445872497403912134830),(1106,833250047327371304),(1107,101716168220726),(1108,101715093667880),(1109,100617327526020),(1110,828762948495548566),(1111,6641553030194527731764),(1112,7822144650911939199040),(1113,77380586962747861326274601),(1114,1013428677844189334),(1115,950360688727212182),(1116,869294244153704584),(1117,1148557008301629628),(1118,9445881507353825247385),(1119,981903480318476494),(1120,69825901404230),(1121,1148541612990840974),(1122,7932928714643804045462),(1123,100615582834820),(1124,88515048603696),(1125,35738154696721),(1126,201766424133708),(1127,13221101638),(1128,83572547723273),(1129,3320765255821304053764),(1130,2140029502323630850052),(1131,9298203974172413624516),(1132,139100905971886),(1133,117112082825309),(1134,32989040255012),(1135,563009333827698724),(1136,572010484829143110),(1137,9335097462319832735908),(1138,563005485268770884),(1139,9224412492627606724791),(1140,454892702644117542),(1141,9408668240540165546134),(1142,51682885673030),(1143,69827377856604),(1144,9335160511064878760114),(1145,463926291520200745),(1146,1026926273861558336),(1147,1026920778988101686),(1148,6510313504),(1149,140204578291884),(1150,562985691106377760),(1151,4685909891719534927897),(1152,68727664549933),(1153,35736879677448),(1154,53332622442513),(1155,55531511914578),(1156,1026919676791791668),(1157,563017029805154357),(1158,201764276387884),(1159,1026920776303419446),(1160,563017029805252677),(1161,68726725025851),(1162,9076626847213527859350),(1163,68726255263761),(1164,846777897297813668),(1165,1040433780048076967),(1166,6510133256),(1167,53331011903513),(1168,53332488224785),(1169,6510133316),(1170,563009333827764284),(1171,106115557138606),(1172,68725651431484),(1173,563003285440069692),(1174,55531042111558),(1175,8560320698774472466596),(1176,454899300049428518),(1177,101167217918125),(1178,12080291865),(1179,9335097462319832473764),(1180,105559626096665),(1181,436895898602676292),(1182,1148555360443678939),(1183,77380587633862830215102636),(1184,247715573369208839),(1185,1153061709319946478),(1186,30240126844950),(1187,75318694191126),(1188,118761551708253),(1189,45633423851542),(1190,8560320698775009263749),(1191,1148524020133961878),(1192,68727664844892),(1193,454892702174330888),(1194,68725651243059),(1195,1031445275444158597),(1196,454892702174330905),(1197,9224480046622218576019),(1198,8523260544995784310824),(1199,88517196365904),(1200,62870046267194771252543621),(1201,67707446749699107198189704),(1202,9194569798),(1203,8191327264458348617881),(1204,68727664451629),(1205,4649007398023202455628),(1206,1148553160883421371),(1207,1076486769678221462),(1208,819734301381148721),(1209,67103426606785558450725006),(1210,69827176415279),(1211,120960776314949),(1212,1044961022799282285),(1213,118761685950660),(1214,59380406312996),(1215,26391030841369),(1216,60480052420678),(1217,495452589698629654),(1218,9445602261634590703761),(1219,9445872477612233072813),(1220,4697825297),(1221,636364051456599911014700556424),(1222,69827176489054),(1223,563003286044188752),(1224,77380070868299394774728848),(1225,74357239914028594649227462),(1226,972895730301067411),(1227,9408965501208202059959),(1228,1153061709118619873),(1229,1062975421308764229),(1230,60480052568102),(1231,9076694401758298259591),(1232,101167216959525),(1233,139654017376430),(1234,38387490413869084560539692),(1235,6789226047682825166935),(1236,8781695141208258961583),(1237,121508518387858),(1238,69825901404198),(1239,65288783476258500376731781),(1240,9445746394417134698656),(1241,68727664844860),(1242,9076870067985174544455),(1243,9076838540034976899143),(1244,68726255288356),(1245,118761551593565),(1246,4563542024),(1247,4563738641),(1248,5192928277475219072287273213296800),(1249,9445872497403912192181),(1250,1040432681274720431),(1251,56631627538470),(1252,131398552535110),(1253,463918595072901142),(1254,131400163344478),(1255,1148519072331612326),(1256,9076811516241478590614),(1257,8117526774608332341284),(1258,846777897163235461),(1259,56631157776422),(1260,56630687973398),(1261,9076843046387410083975),(1262,69827377815646),(1263,6936804533559278477380),(1264,1022420481855627428),(1265,9408884439714182512806),(1266,13221101576),(1267,124806919266468),(1268,77380587521266241387331744),(1269,8449626707038779580580),(1270,43985028849681),(1271,7248150545),(1272,8523224525002509566087),(1273,60480052453414),(1274,999895335282327697),(1275,1135012671898640556),(1276,1031425481885761669),(1277,9076874545743393079471),(1278,77380661434328480975610037),(1279,1040432681274744982),(1280,9408852906269715611798),(1281,50583374045225),(1282,69826236964912),(1283,1148555360443547759),(1284,8191183131675536392342),(1285,77378373727311667563593878),(1286,463926292795170823),(1287,515041090980908887234009202824),(1288,1148519072331636886),(1289,631425892895669318738854592576),(1290,495452588557656105),(1291,954842291477291049),(1292,1153045212618490032),(1293,83572548050968),(1294,1139534415280120018),(1295,9445881521647878906033),(1296,139101174472878),(1297,9408978994412817670304),(1298,972894631594369157),(1299,1148519072331612313),(1300,140200014946457),(1301,77380587570812985120686244),(1302,9445881518899099713708),(1303,9445872482560236757152),(1304,125355601207437),(1305,118211795779737),(1306,1035926876180766772),(1307,1787976885586771972),(1308,1787980734951243780),(1309,1035926878865449012),(1310,828761849185247365),(1311,100617462030469),(1312,98964435640381),(1313,117112149426308),(1314,990910679572594820),(1315,1148541614467588280),(1316,454896551270432809),(1317,120960574963781),(1318,563005482785480745),(1319,53332488495129),(1320,6493974569610130817105),(1321,563009333827960868),(1322,3136320334185749331972),(1323,6510116872),(1324,53332018831392),(1325,405366852517601329),(1326,6936804533558808641621),(1327,130307430383781),(1328,9076766473646993752159),(1329,1153061709319946462),(1330,16039903280),(1331,16040960048),(1332,1148540514956067020),(1333,4575067281746565644332),(1334,103366643876021),(1335,106115355779217),(1336,463924642386993193),(1337,1787959290313760772),(1338,572013784303329321),(1339,224306882363473),(1340,1026926828717899792),(1341,2361457992901419450412),(1342,60479918178381),(1343,37782916774043436552929324),(1344,495452590638030889),(1345,3173083187703512612868),(1346,567485442510143532),(1347,247724370536169497),(1348,22542136057878),(1349,16624611794786442849337348),(1350,1153060607593251003),(1351,35738154770464),(1352,118207634522244),(1353,15089819488501457166344),(1354,972895730905170070),(1355,7121280982050014674960),(1356,567488741313462316),(1357,118210453495989),(1358,14429642884),(1359,1153060607593250942),(1360,50583239802957),(1361,106115490046133),(1362,140204712845505),(1363,572010485097603104),(1364,1148555360443490415),(1365,463926291654434857),(1366,4575211414528975290444),(1367,454907547460436005),(1368,1148557009039663292),(1369,68725651243067),(1370,454910296977645593),(1371,247725470047715335),(1372,68726255534148),(1373,1148557009710989505),(1374,15905701968),(1375,69826236964944),(1376,1107991623487627414),(1377,247606143699950350403966746630),(1378,567488741514788908),(1379,1139531664957341822),(1380,12885303337),(1381,139100905971776),(1383,14646962519995230396420),(1384,69827377799228),(1385,1148555359906676951),(1386,7084396500551491420312),(1387,59380406648917),(1388,563005485268770852),(1389,59380406231045),(1390,378330957209452548),(1391,179771359150084),(1392,38386715538020300755419180),(1393,1139542110049312935),(1394,118209782145156),(1395,167681563672652),(1396,29319882611912369053802502),(1397,563005484933226573),(1398,68725651284027),(1399,563009333827960900),(1400,68726255394893),(1401,1004420927289540672),(1402,56631425687559),(1403,59380540940324),(1404,7969822190145161445508),(1405,463924644199129120),(1406,106115557138556),(1407,139101174423733),(1408,1135029716073300092),(1409,9445881510103006576790),(1410,59380540940356),(1411,58035007166108944424239156),(1412,6641395388264651079732),(1413,55531578957860),(1414,307037240588845604125068541956),(1415,1108003718115508390),(1416,118209782366374),(1418,77380587498732848476364868),(1419,9445872497404247711908),(1420,76169447894176891979923510),(1421,454917444139106381),(1422,14942326625993236824068),(1423,120960709206212),(1424,1783461190257983532),(1425,43985163067417),(1427,572024229395554336),(1428,68726255132717),(1429,53331616120840),(1430,378340305340129286),(1431,108312969494662),(1432,53330877554705),(1433,247720521641435143),(1434,2751774725),(1435,1837528577391312965),(1436,77078319285472674971369664),(1437,968380035039142038),(1438,9076838516396282527879),(1439,999917878962077719),(1440,972895723387936791),(1441,90716957876292),(1442,9408708772937214402710),(1443,68725181653069),(1444,20771662115917615945649282286008549382),(1445,68725651497020),(1447,9076798001594171441302),(1448,68725584339012),(1449,463901000940683272),(1450,463926292258414633),(1451,1026939476592181380),(1452,1837521980522930254),(1453,138553499295951),(1454,13221019656),(1455,972894631593820168),(1456,486444289656987689),(1457,1824027674583752780),(1458,1783495277937418316),(1459,14967038156),(1460,1148536114828992690),(1461,110621361560689984376537134),(1462,68726255386672),(1463,9408965512753544028359),(1464,1153027619828441233),(1465,138001058799780),(1466,9076798001593969074199),(1467,9297978721614351212598),(1468,6789217039383924539477),(1469,77379074744119415330734096),(1470,68726725247067),(1471,562985690770808864),(1472,8523395679932774531204),(1473,1148536114828992693),(1474,53331616104480),(1475,68726255534157),(1476,8560081976655523119113),(1477,463901001544548359),(1478,2089231806845254059076751080964100),(1479,7674638256168252850309),(1480,9076626847213796319401),(1481,1148538315999994054),(1482,631423777164367615204283351078),(1483,563017030878896181),(1484,131407076188294),(1485,131407277514886),(1486,1013431426489106636),(1487,123709890928846),(1488,8302007727800893161668),(1489,53332622385169),(1490,101167352037399),(1491,9335065917328413073568),(1492,1153061709319880887),(1493,122601385640006),(1494,1139534415280120004),(1495,9335065917328345792665),(1496,68726255288380),(1497,68726255427644),(1498,55531042029576),(1499,609136020865042665328319053961),(1500,74356907728502485467472007),(1501,563005483322449973),(1502,130298906689604),(1503,74357129233564152391721113),(1504,1148557009711120577),(1505,6510329888),(1506,7969822190145161535621),(1507,74357424381469331744276614),(1508,972878684850626695),(1509,6913015887),(1510,84122774061188),(1511,1076457629264707728),(1512,56630687957060),(1513,972878685320454279),(1514,8412544059460740776068),(1515,563009333223759905),(1516,67102983830884593691656326),(1517,1148553159809392751),(1518,6510329948),(1519,100615448576132),(1520,12282159236),(1521,9076770979996407218326),(1522,106113677860960),(1523,69825297277007),(1524,1842020078028251140),(1525,28413077566733106960080900),(1526,990910679573217349),(1527,77380661294714143680905388),(1528,7121289991448763302033),(1529,869298094659272849),(1530,4563607569),(1531,9445872506202488479932),(1532,563000535318634528),(1533,391858252256043033),(1534,9224480049372071608498),(1535,563005483121025065),(1536,47834259185671),(1537,887312493034512518),(1538,66498779337639293068157062),(1539,549493036112338997),(1540,9445746397716005191833),(1541,1076482368477593750),(1542,9445881505701805949078),(1543,1013430876733325465),(1544,1031427680909017221),(1545,1031427680908943513),(1546,1153061708313141455),(1547,9194487876),(1548,8523368657784919343254),(1549,972883634733392022),(1550,972883633726759062),(1551,391843407640846340),(1552,1031430430157873321),(1553,77380587539282839456940213),(1554,140754603065569),(1555,140754603065551),(1556,1148557008569901229),(1557,77379554490087314904318097),(1558,9076770979996205965462),(1559,828755250437603473),(1560,118761551708365),(1561,9408879927867479834831),(1562,1013428677710028996),(1563,9076798002144061571207),(1564,999917878962151559),(1565,628947897455209185317934907527),(1566,9076838537839242788999),(1567,17593863946257),(1568,9408852905719624155286),(1569,74357129229057803783684231),(1570,76776124165536583529168920),(1571,9445872500154369015961),(1572,1130525566757953671),(1573,76472860125378542650794137),(1574,9445881507354093682848),(1575,1031425481885761705),(1576,9445746396616225063065),(1577,968373436022988947),(1578,9445872495206566863053),(1579,1044962122512498852),(1580,9335178524913699397813),(1581,140754602827983),(1582,968379483134885942),(1583,7382368273),(1584,7382507537),(1585,138554371571901),(1586,9076798003793396162695),(1587,60478508769321),(1588,562985691106394148),(1589,972895727750684808),(1590,609136020754362200886062203014),(1591,563003285440184388),(1592,120960709206169),(1593,9076798003793396162710),(1594,1108005919353659542),(1595,9445746396612466040913),(1596,968374537145335958),(1597,1148555359906676919),(1598,9335065929974743187652),(1599,1148557009039925461),(1600,8523224525002509721750),(1601,8302025743848535490655),(1602,101167352160420),(1603,1153061709319430255),(1604,30829748465705265861550086),(1605,1148518522240155798),(1606,1126003273486450835),(1607,103366375415977),(1608,125906363785385),(1609,423386197419933718),(1610,19647073935790005314174980),(1611,8449455565305607004329),(1612,1040432681274720422),(1613,47834460635158),(1614,9408911461862038323398),(1615,1837528577726980174),(1616,4685878361574743662636),(1617,71335183677961894102401192),(1618,1040457421293019305),(1619,463924094242054169),(1620,224855832567814),(1621,8744693534779314937998),(1622,959366236768223379),(1623,101167352037529),(1624,563017029805056045),(1625,67707742059747068282609814),(1626,8302034750497363517593),(1627,8449626711987856973988),(1628,16617114660564635238629881849370001412),(1629,563000534513369133),(1630,16040902799),(1631,391858251249369095),(1632,563003835598651442),(1633,9408852905718818726041),(1634,122601385639958),(1635,77078245480485820719317014),(1636,1139534415213011097),(1637,116010826244260),(1638,633901773896604307323358773420),(1639,1153061709118447718),(1640,9335097462319832539309),(1641,1153027620096778393),(1642,1139548160517701693),(1643,972878685320454276),(1644,1139548151188299793),(1645,59928753053766),(1646,140754602025055),(1647,130306356584580),(1648,9261373532570748764310),(1649,77078097870495646521802902),(1650,572025879535558743),(1651,815244451555491985),(1653,869298094524989593),(1654,1031430430090764457),(1655,869298094323564697),(1656,4990047236500344315675665480597638),(1657,6789163015433339715719),(1658,824251651280019591),(1659,9408965512753543217232),(1660,828762947488784520),(1661,463924093771915289),(1662,945858738031607955),(1663,869295344739205270),(1664,572011034853392434),(1665,12839492372788973043793),(1666,4685909891720273322016),(1667,69822255308813959751778391),(1668,69822255308813959751802967),(1669,130307430383793),(1670,436884902009765913),(1671,7969862727490080022661),(1672,139103322169557),(1673,1153061708849987707),(1674,9194569796),(1675,59928753053704),(1677,463926290647785513),(1678,4612122918173945667649),(1679,9408979023553500029150),(1680,463901001544704022),(1681,1153060606586691772),(1682,37782510954693660795895832),(1683,47833453633555),(1684,56630687506451),(1685,633893310382813301946463813784),(1686,247724370536202263),(1687,761192459464155268),(1688,60480052543575),(1689,60480052568151),(1690,120960573923397),(1691,8117526710835718258758),(1692,9408979012556504359090),(1693,139103322218702),(1694,314466996776837653948556001284),(1695,10846928735012546469897),(1696,9297726534876007923736),(1697,70124486763719268796407943),(1698,572025878461669447),(1699,4649011904371877331020),(1700,6778675277),(1701,30239120080915),(1702,47832447107091),(1703,563017029469773901),(1704,13503584176538181550119),(1705,234200375970807812),(1706,554661822953434477520529596566),(1707,47834460708872),(1709,423386197419933721),(1710,8301994206005149507720),(1711,9445602262734303731872),(1712,140202699505868),(1713,17114587340),(1714,9408965512754148130991),(1715,72240106916522971331068040),(1716,5369094183),(1717,828750302635163783),(1718,37480759142159166646894668),(1719,563017029805154349),(1720,7969952807730374058131),(1721,999917878961823879),(1722,999917878961578119),(1723,1040455223477985427),(1724,30528992912474685042966564),(1725,69826371084375),(1726,38386900045993434027507756),(1727,1148557008301703351),(1728,124809335447748),(1729,53332622811168),(1730,8486263457566811160592),(1731,30829305680793252013326340),(1732,9076870067985376010409),(1733,1134986279256858705),(1734,3320796782122099974150),(1735,17531416839961858464342022),(1736,7382769712),(1737,14905261978522136944672),(1738,53332153065540),(1739,495452587550908438),(1740,999917878961954963),(1741,59243969834169127742054424),(1742,14227513369),(1743,1107986125795041430),(1744,14161494171),(1745,8191327264454791602311),(1746,3763586205431351590988),(1747,968389931314897049),(1748,3542193746401240399948),(1749,1153051809688166560),(1750,69827176529999),(1751,486444290797969461),(1752,69824827506767),(1753,3689794718939480645685),(1754,105565801316527),(1755,454896551270432813),(1756,846777347407683748),(1757,234200376306352132),(1758,1783478785128718412),(1759,8449433044008532385925),(1760,27203967239140392348729348),(1761,9076870067985173766183),(1762,1071983720276615337),(1763,117661570228361),(1764,454892702644117512),(1765,65289853418943272866545817),(1766,463926292795285545),(1767,463901001410486280),(1768,37782953658532082909397038),(1769,3210111816827383365636),(1770,108307264380953),(1771,3210048751038498021398),(1772,391851654179504153),(1773,549493036447842323),(1774,23021104116323417022323087315422155192409017385001),(1775,423386199232012307),(1776,1148557009174192321),(1777,26391030841361),(1778,972878685320454291),(1779,7969961814927749570696),(1780,65289927187904618030112904),(1782,8412539555860442194052),(1783,391858252256043027),(1784,454899300049502253),(1785,100616656699545),(1786,27203708975713964821766188),(1787,1107986675685302438),(1788,1315079681447624741),(1789,55531914371117),(1790,968375085693083784),(1791,118209849516198),(1792,463926292661051433),(1793,216195324652478471),(1794,161082346160172),(1795,68726725238869),(1796,968375087236694169),(1797,999917878962077849),(1798,1112492474403037348),(1799,26391030824985),(1800,3689794720588882346055),(1801,126457663250599),(1802,90713736257586),(1803,33551491928951996283306028),(1804,292763116058746912),(1805,486445391383273513),(1806,563006585048571945),(1807,69827377856572),(1808,69825498636320),(1809,69825498677335),(1810,4021845121114304888878),(1811,1013428677844074649),(1812,126457663250575),(1813,2089231806845364757556692634509316),(1815,563003286044237904),(1816,6789217039383924580437),(1817,27203708975707365537005572),(1819,572024229798355023),(1820,30226244885681618611650564),(1821,309515537338333352333466976260),(1822,68726255476821),(1823,454899299512557576),(1824,53331481591816),(1825,454917444944371744),(1826,1824010629938421776),(1827,29017540436006924584230928),(1828,69824357720112),(1829,43985028849689),(1830,26391433519112),(1831,143617668984422448746939432964),(1832,423386199433338905),(1833,68726725271643),(1834,423386199433158681),(1835,1837537373954228256),(1836,68726724976693),(1837,1783495278876639276),(1838,1107986125795172502),(1839,60478508638253),(1840,7382630445),(1841,47834124582919),(1842,391843405828792327),(1843,30829748429675369062522886),(1844,168796006615221845511999943814504564064274),(1845,68727664918605),(1846,17114783846),(1847,6375989316),(1848,13221224527),(1849,68726859538512),(1850,1013431976379195575),(1851,222109872169004),(1852,13503584174888914124878),(1853,7969714099905612619911),(1855,5369266181),(1856,270245118056210477),(1857,121504558489687),(1859,1035923583082487951),(1860,69825901346854),(1862,240189082819664412155060797484),(1863,5369102383),(1864,14647106637931078631428),(1865,56630687752199),(1866,6913015855),(1867,13221568582),(1868,43984559145005),(1869,414377900465774601),(1870,1787975784867184646),(1871,4575080794195117875246),(1872,6375989296),(1873,3468402264857574277144),(1874,3320805793169309999122),(1875,38085775490320789081276492),(1876,140204712927415),(1877,37936372719621),(1879,15089828495700107870212),(1880,1148557009711014110),(1881,1031423831544316038),(1882,123616465476733266517180420),(1885,96114288695359378257608758),(1886,391858250309730311),(1887,801732003204415542),(1888,67076786634811),(1889,15053115190025522962517),(1890,441403896880578610),(1891,572025877991931983),(1892,1567320846489067599),(1895,2089311044680208033113542966165508),(1896,68725584339004),(1897,1153027620096704561),(1898,1040437629077069974),(1899,9334917261701163778102),(1901,436899746759057433),(1902,88859811120683203371794438),(1903,27204041057649034826792978),(1904,139105066926284),(1905,9445746381770938818713),(1906,35736879661064),(1907,9335065894784531349528),(1908,1153061709118423223),(1909,1153061709319823535),(1910,92369177993301),(1911,4058770141607484596265),(1912,1148541615004565708),(1914,76473302878739515617616004),(1915,722987208006830026910370938884),(1916,1148557008100139191),(1917,869295344537772182),(1918,76472859994754359898800288),(1919,99516071002166),(1921,869294242341552221),(1922,6789226060328819548254),(1924,74357498236005667501957255),(1925,3221561349),(1926,59378997141545),(1927,7305658334849832984711),(1929,311989907624873326180309762055),(1930,7248404551),(1932,67707742059752017695547542),(1933,3136189716049170718726),(1935,314463067251329494049802829830),(1936,12885942327),(1937,53331011903495),(1938,1153060607726960694),(1939,9335083949869669654692),(1940,7305658333200229924999),(1942,217707195015209),(1943,13429788191944442880044),(1944,1783494178157273166),(1945,243207575561093124),(1947,222855504012169952133688647686),(1948,47833319546887),(1950,77078356079876674463203382),(1951,140754602934383),(1952,30239724216356),(1953,77380661294669605875671081),(1954,1157564200911634496),(1955,1157565308946088000),(1956,77380661434346623453364278),(1957,3210102802481504747524),(1958,83419091534604808076181528),(1959,10773389486384832880644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9e0508f031405 0xe9c3f583510fd9 0xc3c2af82e909ca 0x28450184b905e2) (w 0x3b3a1a8c1c7039e 0x2d545068b1b06e2 0xdc6001843d0a9a 0x1f7c4048a131015)) (q (w 0x13940e7830f06a2 0xdc417884b90142 0xba4501849f0abe 0x2843e2430f838e) (w 0xdc617887be86a3 0xa1434582d51a55 0x11a422a835106e2 0x218450184b909ca))) (q (q (w 0x71c04e82f105d2 0x1c240e58b0a850b 0x24241da8e691a9a 0x1fac3458545082e) (w 0x73c43082850fca 0x2842aa84e5013a 0x157c501849f0972 0xc3c27982f10006)) (q (w 0xa163dc81c705d2 0x14842d38cd5068d 0x97c2e38c670bde 0x1e8431b861f0d06) (w 0xbc677f84e50f62 0x18dc34185c718cd 0xbc43ee87ed0c3e 0x350450184b90a3a)))) (q (q (q (w 0x28427281cf013a 0x71c17484ed050a 0x1594107831085e3 0x3d341da81cb064a) (w 0x1afc3878d93033a 0x147c2608b590e62 0x139c1788a030a3a 0x2740e782e909d6)) (q (w 0x71c14280a10006 0x1a0c4fd88d8833b 0xc3e0e38eec85e3 0x1ec43d78d7f0f41) (w 0x2840ce8eff0f52 0x71c04e82e909ca 0x67405081cf1612 0x92c3db4351838e))) (q (q (w 0xdc63848b0b02d6 0xb2c143877719f1 0xc1b8830e874f 0x280c24f819d0142) (w 0xd440e382e909e6 0xc3e0e381cf0f6a 0xca419281f70e9d 0x1c24585817109ee)) (q (w 0x67414280a10006 0x71c174849f061e 0xd441db8ddc86a3 0x1ebc50184b9093e) (w 0x73c174843d0fd6 0x6740e380a1013a 0x171c54087ac8143 0x1a14531867f0c36))))) (q (q (q (q (w 0xf6c3be41cf8f62 0x19840ad854506a3 0x73c3e386370d0a 0x12e404e819d0f7e) (w 0x155418780a11406 0x71c17484e50006 0xe142830f0656 0x2863dc815d0f05)) (q (w 0xd741ac8267124d 0x1e6a0e7c689033b 0x32fc6c64285926a 0x1e7c637827b06de) (w 0x1e8a174c43d0f5e 0xc3d9430f819e 0x132e13d8cbe86e3 0x3a941d9455f9952))) (q (q (w 0x194a35dc0c7022e 0x62c17d82a51b36 0x148435d87ab1842 0x139c77682d311f2) (w 0x1aee21e8c6f06c2 0x1aec4168afd1841 0x1efa35dc73d1dda 0x73c3df46c582c2)) (q (w 0x1f1c77682d30d8a 0xeca0e7c2850d76 0x1d4007405180a2 0x1bc665d8ac28d77) (w 0x4bc5e980ef0d75 0x51422a84950252 0x1dce128814e8d77 0x11a428d86bb11f1)))) (q (q (q (w 0x1aee0e7837105b2 0xb641ac86890f7d 0x11d406c86b0912b 0xf446a383f507e2) (w 0x116c3278653094e 0x10f444a82fb05b2 0xdc435d8be50f8a 0x1d7a0e7c7c7039e)) (q (w 0x62c15489e705f6 0x1aee07b88ea8d63 0x3dc43b86110cf9 0x1dcc379475f8c3e) (w 0x73c3dc47738da2 0x30bc4258140839f 0x187c67a80f710ee 0x22562e685869097))) (q (q (w 0x280e6d9873b034e 0x28361db83b909ed 0x1edc0718edf08b5 0x1a1c31b8ee9087a) (w 0x73c273879b018e 0x28bc49a4a1389ca 0x24d416986870d8a 0x1e6a566ceed0f36)) (q (w 0x284c5664b13819e 0x1b02509c7c7039e 0xc6c151875d0512 0xd6418a86c08ebb) (w 0x1a1c566c1591132 0xc546af4b1b85b2 0x2d363438b2586b2 0x73c5098b1b06e1)))))) (q (q (q (q (q (w 0x33b431d8ccc839f 0x99c4c386c11146 0x1f1a4c3c31b1dfa 0xcd20e7c7b9039e) (w 0xaa444586650306 0x502509c6371826 0x1e82047c0f5011e 0x2f963ee8b55819e)) (q (w 0x1e7c3f480c71d69 0x10f42af4c21887a 0x464732869a8abf 0x157c3cf80c714e6) (w 0x2fe437b4c6f97ca 0x335648387aa999b 0x14846de8c6f0779 0x6c27384eb0792))) (q (q (w 0x32413d86f098df 0xba43cf83050996 0x2f946378edb0f5e 0x116c27384eb0006) (w 0x2bb466642e9887a 0x17ec70a85788de3 0x1bc25f2c64f0b4e 0x2bd42c24c6f8652)) (q (w 0xca433781ac8b0b 0x1b9c06980051a9a 0x139c2758dbd0d72 0x15740bf4ccd8036) (w 0x36f414d8cbb0db6 0x194c32783d10bf6 0x33a63ec87c9060a 0xc14378822d068d)))) (q (q (q (w 0x33d63ee87fb19db 0x157c19486f10fd5 0x2e543f446f199ea 0xaec52081990372) (w 0x290630f87eb01ee 0x1bc45208ced0f89 0xf2429083bd0e62 0x33a427384eb09ca)) (q (w 0xc21e845b0036 0x33d62af8ccc8de3 0x139c27583bd0f6e 0x3466087843d08b6) (w 0x1fec695c3050ca5 0x2f5c3f54d418fba 0x356621e845b07a2 0x1f6468ecd1d1999))) (q (q (w 0x116c14a82d7114a 0x1a4a6afc10f087a 0x35fe0e7851b067a 0x3bb43af8d1d0f95) (w 0x1394001809d0fb2 0x35fc0e7843d08b6 0x1a940198474813b 0x52c0638be90232)) (q (w 0x33343d04d1d887a 0x139c27583bd1a3a 0x363621e845b0036 0x3b6c3d786b10f55) (w 0x364e1b0836f0792 0x3634143893317dd 0x116c27280031b26 0x2746bf81cf087a))))) (q (q (q (q (w 0x333477f409d852a 0x73c21e845b0006 0x27604e810f052a 0x364e3fd86b10fed) (w 0x10f422d83d117ad 0x116c1b1809c97af 0x17ec14d409d887a 0x16c4327817f1b37)) (q (w 0x1fec6a083050b52 0x3b7a67accf50fba 0x34ac3cb8c2f01b2 0x34641e88d590192) (w 0xba4378852b029a 0x6c04e8ce909ce 0xc0e7843d08b6 0x308448587ae8de3))) (q (q (w 0x3b6c3d74d199a3a 0x34641de83c91a9e 0x184431382bd0372 0x10f422d801b0cfa) (w 0x33a4378875f0c3e 0x13ac2728003013a 0x10f422d801b09ce 0x1eba04ecd7f039e)) (q (w 0xf2476d852b17ae 0xc14a8d5f1b1a 0x1bc60e7843d08b6 0x36f41de86db19e9) (w 0x6c27384eb0006 0xba4087843d08b6 0x116c1b181cf0de2 0x3bb2174c09d087a)))) (q (q (q (w 0x1e7a378c2cb0592 0xef2485c7af1216 0x6c76d8d1d0792 0x20ba67ac43d08b6) (w 0x357c666836f0d62 0x10f422d8361052a 0x1ac641a87b10fb6 0x1fb42af8b371a55)) (q (w 0xba441a87fd0d62 0x33d421e845b0006 0xba60e784eb09ce 0xba4378809d0f8d) (w 0x30bc0a687988d63 0x20d43f680f719da 0x139c67a809d0f62 0x1ac467482e909d6))) (q (q (w 0x73c21e845b0036 0x187c6894b378006 0x13943d8890b1afe 0x73c27584e719ea) (w 0x34aa666c6b105d2 0x20d43f6873107a2 0x3334168809d166e 0x6c17486b119d2)) (q (w 0x10f427584e708b6 0x1eda04ec1cf0006 0x351c1fa8475183e 0x27414a845b0036) (w 0x62c47b42e9887a 0x3bb432782fb0552 0x10f474d84748d63 0x2cdc1a08118966f))))))) (q (q (q (q (q (q (w 0x1ac460f879b166f 0xa540e78e530c9e 0x129c21e845b0036 0x243a174c7c505d2) (w 0xc3e58d930aaa 0x1ac621e845b06c2 0xa54487c3f51e95 0x333621e845b0036)) (q (w 0x1ad4674c3290d3d 0x1be439b4ced81a6 0xca42ab857d1a27 0x155e0598d4d0c06) (w 0x35bc60f847519da 0x34666a384a71ca6 0x73c57686b1199a 0x116c00d8295013a))) (q (q (w 0x2762358c10f087a 0x15d42cf8831183e 0x1fec340818b13ce 0xc17486b10fb2) (w 0x116c00d8361052a 0x1d4463742e9887a 0xee41db84f717ae 0x1ac621e8aa08773)) (q (w 0x2a866a38b371da1 0x243a174c6b105d1 0x1ac621e845b0036 0x11d42ab8b3719d9) (w 0x394c7688d6f183e 0x1edc3588d47094e 0x116c00d8295013a 0x155e0e78aed087a)))) (q (q (q (w 0x155a487c6b11a31 0x155e21e845b06c6 0x20c459bc59f18ad 0x1cf4416818b0716) (w 0x1ebc5fd845b06c2 0xba400187d905ae 0xba621e85570ff6 0x15e42c0859f0ff1)) (q (w 0x351c3fb83f507f6 0x17dc14d816b0aba 0x169c3278ed10bf6 0x1f2c3ee8d41060a) (w 0x116c1b0809d0006 0x155e21e81cf05d2 0x32ec14d855d1585 0x132c13d8d2b060a))) (q (q (w 0x2f5e21e845b0192 0x1e7c35880e31541 0x43c48746b1839e 0xc2ab8bd70d62) (w 0x10f422d801b013a 0x155e0e782e915da 0x155c1e883b91a81 0x73c174845b013a)) (q (w 0x15f40d642e9887a 0x11bc15a83290773 0xd1c4f781508aaf 0xa6c5618203041a) (w 0xc0c37b46b184f6 0xba43e2490f85fa 0x2a866488cd485d3 0x11d462bc1130765))))) (q (q (q (q (w 0x31be6a383f507e2 0x33da666c43d013a 0x353c41786270c3e 0x33341b783c907a2) (w 0x13947768c911542 0x2a86174843d08b6 0xc666ca290fb5 0x28a44174cd585d2)) (q (w 0xba466a8c910e7a 0x4040074aa19542 0x33b617d82a299ab 0x129c14386f10c9e) (w 0x1f92550c2e91542 0x39ca68cc7a9019e 0xdbc6a383f107f6 0x350621e845b013a))) (q (q (w 0x16042bc859f0f59 0xa6c1fa83fb02d6 0x34ac1828d470b4e 0x1e7c3d585fb0bee) (w 0x116c1b0809d1216 0x3bb4550843d039e 0x10f404e8c6f1a82 0x35663aa8a0c98df)) (q (w 0x30861c18ca51842 0x308423a8be91ab1 0xf44695879f0fce 0xba404e8d4118de) (w 0x73c21e845b0036 0x2422610ceed1542 0x33c21e845b0aaa 0x73c61084a71216)))) (q (q (q (w 0x27643f44c6f9542 0x10f41c1846f194a 0x8c42c34d418fce 0xecc30185e50e76) (w 0x38435087051692 0x31bc6a084750226 0x394c48580c7019e 0xaac7768c21094e)) (q (w 0x116c00d8aed05d2 0x1c1655081cf087a 0x1574485cd9b0c9d 0x3b44789800695db) (w 0x2d26695830507a2 0x1c1408782ab0f92 0xba421e845b1542 0x308600181cf013a))) (q (q (w 0x2a842728a410fd9 0x1c1461082d1039e 0x1c140878b4905d2 0x2740e7843d08b6) (w 0x2763e282e90556 0xba627584e719e9 0xf12382c1470f05 0x2cdc3e14a418b76)) (q (w 0x2fec3e0818b0716 0x116c1b087b7087a 0x3bb439e879b087a 0x187c1788c8e9543) (w 0x3bb43d882f18c6e 0x2fba5a4c6f1050e 0x24cc3df87c70d0a 0xa1c3788b4905d2)))))) (q (q (q (q (q (w 0x2740e784e51542 0x155c192863485d3 0x307c00280b308ea 0x190c001855781a6) (w 0x1cc400d809d052a 0x1b9c35c84e709d6 0x73c22d836f1b7a 0x1edc174810f087a)) (q (w 0x190c05982ee86df 0x6c14a8c1f08ea 0x11d4752843d08b6 0x116c00d8295183e) (w 0x139c1b787b7087a 0x298a177c09d039e 0x62c1b7c2a50c16 0x28b430d8b028c6b))) (q (q (w 0x2a842de86629543 0x18dc0ad8c0d11b2 0x196c2bb4b038d0a 0x62c609863513ce) (w 0x2764415463585ae 0x30344cc80d90c36 0x1a1450988d902b6 0xb5c31b86351046)) (q (w 0x49420b89648c6b 0xe2c0ad80d90a8a 0x167c32d883313b2 0x279c2ba865f0aee) (w 0x20a4417818b1826 0x10f41b882d70c6a 0x1cf422d836109ca 0xba404e843d05de)))) (q (q (q (w 0x33340d88df285df 0xa1c00182a311b2 0x27417482ef0de2 0x3592177c28505d3) (w 0x157c2ab46358c36 0x1cc41de86b90dce 0x139c275843d1b7a 0x190c00187b706c6)) (q (w 0x73c22d801b013a 0x197e177810f087a 0x10f439ec9070f81 0x355c131806892cb) (w 0x175a5a4c0031d42 0x2fbe2fa85ed049e 0x1ed2550cc0d1541 0x56c3df4c1f85d2))) (q (q (w 0xbf418186f29843 0x129c3018a030d62 0x1a6c0018b491a8e 0x9ec2af8755141a) (w 0x1a8434a86cd0d52 0x307c064843d0996 0x197c3db89650aaa 0x10f40e7845b0036)) (q (w 0x1e0a0e7c2ef021e 0x14ac21682ef82ae 0x212c3d944a7828a 0x129c15584e51152) (w 0x212a253c003050a 0xc3e982d11842 0x129c1428ea909ca 0x1f1c0e782e9013a))))) (q (q (q (q (w 0x4647328b0c813b 0x1ebc0e7c0e3019a 0x73c3d142e98ff6 0x33468e41cf8fde) (w 0x21b40e7879b094f 0x130c24f84b905d2 0x13ac5ac84c10a3e 0x21b43dc41cf813a)) (q (w 0x18dc66c82ee85d3 0x44007465f85d2 0x35542ab80ef01ea 0xba432f87b70f66) (w 0x11540e7810f0f8a 0x12e4001843d08d2 0x127c39884c30a36 0x2d6435f86ed0982))) (q (q (w 0xbc20e7c4eb013a 0x139477687c5050e 0x3bfc378809d0986 0x2fea0e7c1cf0556) (w 0x300434d42f1887a 0x13dc3a680cd018e 0x10f43cd82f107ea 0x73c3db809d093e)) (q (w 0xba617487c485e3 0x1ba41748e7f0aad 0x1d2c3a787510d6e 0x13dc26383cb079e) (w 0x12e4001843d1a8e 0x1edc087809d093e 0x1f4a2abc2f1039e 0x13c6ab465f9aaa)))) (q (q (q (w 0x3643d982d7024a 0xfd461080031936 0xbc617881cf0aae 0x1efa2abc18b166d) (w 0x36464d46b1839e 0x127c6a3887707ea 0x27426386f1050e 0x1ba636d8f308d6f)) (q (w 0x73e17881cf0d6d 0x1f1434289fd10d5 0x12e435881cf0de2 0x1e7a0e7c2f1013a) (w 0x73c3da42f1926a 0x1ac604380a2839f 0x1ade04e84c30f7d 0x1eda49acb13039d))) (q (q (w 0x73c2758b590abe 0x1c740074965813a 0x1ee238ec7d91012 0x2c363e28a039636) (w 0x171c3e1899d1ad9 0xaec34181990372 0x1f14454863701ee 0x157c4b2861f0f66)) (q (w 0x13ac28e84c116b2 0x27424f84e50006 0x259649a86b7039e 0x32f42f083c30285) (w 0x7ec0dc828f0287 0xaec43b868303f2 0x187c31b80f70d76 0x24d427287f505a2)))))))) (q (q (q (q (q (q (q (w 0x259441380030fa6 0x32a43aa46bb8d6e 0x1d223aac49f09ee 0x132c3aa8ec90abe) (w 0x259435d899d887a 0x1ade0e7809d0d6e 0x1e843d78ef90f45 0x25960b387b88d77)) (q (w 0xed41d680330ea9 0x139442547559cde 0x22a43d987b702b6 0x212e49a86b70006) (w 0x24d63ec8ea90f95 0x2d263f78b4d0ff5 0x351c1f884590ea9 0x73c28d84c7093e))) (q (q (w 0x180a3aac6b7013a 0x1d544ce43b98772 0x212c35b851b013a 0x62c6dc409d839e) (w 0x1ade6528832839f 0x1fba04ec09d0f8d 0x138a3aac6f105a6 0x149c00d80371caa)) (q (w 0x20e4057845b08e2 0x12e4174484b887a 0xba642587b50986 0x1d543ee82cd0fbd) (w 0x14a41f78b588eab 0x11c43cd814b094e 0x27421e884b05d2 0x39443cd42e99626)))) (q (q (q (w 0xba604e82e9094f 0x32ca425c10f1d45 0x11a422a8527028a 0xb6441c80d90a36) (w 0x130c58d87c4933b 0x2741748371133a 0x211c238499d8f72 0x2340264847887a)) (q (w 0xbbc6aa4b4d8366 0x18dc3d987b519b2 0xc23484550f8a 0x130c41c80d90a36) (w 0x274174899d108e 0x267610d866885d3 0xdc4238ae905d1 0x27421e883908e2))) (q (q (w 0x1f94648882285d3 0x2ba63088998908f 0x20e406c8a110f6d 0x6e451a4a11813a) (w 0x20e406c84710576 0x27421e8a110fba 0x1bc43db4a119dda 0x129c50887b5183f)) (q (w 0x165c0074a11813a 0x1bc03b80750f26 0x36ec00c89b9137a 0x13c01b810f08b2) (w 0x30841b880d9024a 0x31bc16b87b298df 0x20e421e84710006 0x15d2425c7b51096))))) (q (q (q (q (w 0x2c0c3ea4c6f8b3e 0x2c0e3ec850b120e 0xe2c4f38c6f1061 0x31be1b086810316) (w 0x56c509831f1541 0x284e16b86850a16 0x11c458182d718de 0x1efc41c80d908b6)) (q (w 0x28444258003087a 0x11c2581c09d05d2 0x16f42bb8551146a 0x116c1b08909030e) (w 0x1fac00187c9087a 0x303451a861b145a 0x364238850b02b6 0x1f943f586851072))) (q (q (w 0x2844425843d1606 0x2a82484c09d05d2 0x1a14439850b02b6 0x1bc5a648738fb2) (w 0x21cc50987c49607 0xc3df883901b2 0x2741748a111096 0x212e3da89090972)) (q (w 0x3cc2439c10f1e35 0x1a6c4398bd7070a 0xdc00180af01a2 0xba617487be90e7) (w 0x3c6a484cb131095 0x10f42388037019e 0x32943e14a119072 0x1a6c79889070f82)))) (q (q (q (w 0xe0c1c58385071a 0x1edc3d98471087a 0x32404e8003087a 0x3302509c84b01a2) (w 0x116c4838ea51b66 0x1a6c23883851e62 0x10f4509827b0996 0x212c06880c9013a)) (q (w 0x241c58687b2920f 0x1e0a483c9090006 0xe2c6674a1382ca 0x21cc3e286370d0a) (w 0x27441c843d08e2 0x212c1748909120e 0x36bc492409d8f8e 0x212e2e685f285d3))) (q (q (w 0x6b2439c2871901 0x24266a689078462 0x360c5f483ef0779 0x4440668529154e) (w 0x13b46924b0d89da 0x1e040a28904969b 0x6cc026806d06aa 0x1b040ff800f011a)) (q (w 0xa2414581830312 0x1ebc18d82a30552 0x1e7c3d18889169a 0x3641b88003161a) (w 0x23841c184ed1072 0x277a026c43d013a 0x26cc4a882fb08b2 0x1e8464887ab0b52)))))) (q (q (q (q (q (w 0x1f0c0dc8c9891c3 0x3b0c75a87b7050e 0x238406680c7087a 0x238604e83710c52) (w 0x17fc1498c4f0f81 0x3343528cbf04f2 0xdc421e879b018e 0x353c27988e11d86)) (q (w 0xa4e3da809d0c52 0x31c066838d0d49 0xc21e888917f6 0x1d543da809d1d86) (w 0x1f12149c3710526 0x1ee436287bf174e 0x22260b087f48eab 0x1ebc470c68b130d))) (q (q (w 0x2bfc41349878f52 0x40438e49df8fea 0x2e9c3fd8287057e 0x2d36154888f0312) (w 0x2c640808a3d0e39 0x249c3fd81b1050e 0x1d5238ecb4d0636 0xaea149c04d0526)) (q (w 0x323c46c81b117c2 0xa4c1424755947e 0x19c419883b88527 0xb4c3dc43b9856a) (w 0xa4e1b8829305e2 0x1a6c38a8f311d75 0xdc057879b019a 0x18a433a83f71072)))) (q (q (q (w 0x129c21e809d08e2 0xb4c362871c85e3 0x261a253c00313be 0xbc42538e5110c2) (w 0xdc41698293009a 0xa4e17c81fe809b 0x2c92026c04d0f71 0xa12178c68b02c2)) (q (w 0x3dc15f404d809a 0x1f02253c287111e 0xbec32687158b52 0x129e3148c91094e) (w 0x22e232fc85f0cbd 0x62467581df10be 0x16c4650471d8552 0x353c38e82fb0c9a))) (q (q (w 0x1edc27984f10c52 0x1f12253c09d094e 0xaa40c4865f11c2 0x564001846908aa) (w 0x2bf4253809d09da 0x384430144a7894e 0x1b1c25383708cbf 0x35aa253c003009a)) (q (w 0x129c3dc471d80de 0x1b0450c44a78f6a 0x22e63458cd3062a 0xd524c3c1590099) (w 0x277e15481df83be 0x21743c184591379 0x13c03b89df05f6 0x27441c80d9024a))))) (q (q (q (q (w 0xc36384a7130e 0x49250cc371009a 0x277e41c80d913be 0x13c3cb8c6f1379) (w 0x3640928ce708e2 0x277c18d843d1072 0x1b1c25389871432 0x1361b8804d0006)) (q (w 0x129e0d9806f03c9 0x1363da804d0f71 0x2724c3c0110d49 0x4c1d849df8656) (w 0xdac6e04a1986d6 0x31c06686a4947b 0x3b0c1c6879b1633 0x2d3604e843d08ea))) (q (q (w 0x1f0a5ebc7550f5d 0x80c1a34c0d90e6 0xed40be81170412 0xef436b83cb1616) (w 0x1f0458c869508b6 0x31c066838d1d4a 0x13cc2788003087a 0x2743788bd71922)) (q (w 0x2d343db804d06e2 0x21925a6c43d08ea 0x11bc3e087c30ce6 0x1edc3788c9110e6) (w 0x2741b88b4d01b2 0x21ca378c04d13be 0x27643db87c301ee 0x40694b4d85ae)))) (q (q (q (w 0x10f45a680af01d2 0x3b0c36486bf06e2 0x3a604e86f1021e 0x13c09280f70f6d) (w 0x1c241e582d7076a 0xbc1d846c99842 0x1b225a6c38d08ea 0x13cc27884ed08b2)) (q (w 0x3a43788371013a 0xe943368d6c8d93 0x2bc05984750c06 0x19bc39d86b501a6) (w 0xd8c1b487310e06 0x1bc408784f309e2 0x1b2422d801b01d2 0x1344ef843d013a))) (q (q (w 0x18a425f865e8167 0x211c3fa40d3887a 0x307c60687b681d3 0x11c441c838b01b2) (w 0x1cdc680465f887a 0x2cc32f83708cdb 0x1363da804d13be 0x188c65289a31b11)) (q (w 0xed40278cf88167 0x2d340038c210796 0x13c4276804d087a 0x1e08782d1013a) (w 0x1fba1b8cb130099 0x1eda32fc8791172 0x10f422d8371000e 0xdc66108124800f))))))) (q (q (q (q (q (q (w 0x39da337c20d0535 0x1eca364c62912d2 0x3612003c003000e 0x10ac57a87930166) (w 0x13c23a83b31a7a 0xdc46548c2f1d4a 0x274335843d0192 0x3dc504810f009a)) (q (w 0xd8c1b582d102b6 0x13941b183bd06d2 0x13c4279800709da 0x27427687bf013a) (w 0x3a9413f80d2800f 0x1c3db40d386d2 0xdc62e885ee800f 0x1e02680071625))) (q (q (w 0x1dec2ca8c0b1345 0xc00387b28de3 0x34434d8f30800f 0x23523bdc45b0192) (w 0x132423c0c901a2 0x17d2003c0071422 0x14241e248b9841a 0x1bbc38983329413)) (q (w 0x1dec25f80d28e27 0x10f46d886291a9e 0x1cdc6d78db681a7 0xcbc3778c9f0c06) (w 0x1b9437682310ce2 0x11bc1c583b9056a 0xee6279827b087a 0xef4338c3cb0759)))) (q (q (q (w 0x286407286a5147a 0x132c00183b908ea 0x13c40268007087a 0x15921dcc09d09e6) (w 0x1bcc39b85ad02f6 0x18bc198832f0c06 0x3a023bdc27b0e12 0x20c379809f040a)) (q (w 0xed40348331065e 0x54c3bd83cb07aa 0x1a5435986d10d52 0xc068855f0d36) (w 0xe2c6d889df04f6 0x132c476809d01a6 0x13441c80e5087a 0x1a943364003800e))) (q (q (w 0xc1b58369147a 0x9ec04e8db10716 0x394476843d0996 0xe003804d1072) (w 0x36c4001855f16b1 0x134728809d087a 0x28f2001c3b9000e 0x116c04e84f109e6)) (q (w 0x10f400180c90996 0x23b2041c04d000e 0xc22d80831e3e 0x27421e84cb04f6) (w 0x1652001c007009a 0x6c52b40079346 0x2c34238404d8026 0x29ea041c43d1072))))) (q (q (q (q (w 0x1394503409d841e 0x34e0c38936813f 0x15120a9c14d1241 0xf341d643b987b6) (w 0x10f649b81fe87ab 0x10f22afc6851285 0x8e446c8c9713c2 0x15ca0f5c1eb03de)) (q (w 0x314211cc57519be 0xf6e3be866107b6 0xdc20f5c18b03d5 0x182c152443d845a) (w 0xaa4144888c8cdb 0x69c2c146a98546 0x16bc6e846b38b9a 0x17d41f985ee8ef7))) (q (q (w 0x22362ef86829073 0xdc2476c147187d 0x29942ca4371849e 0x268e2e384389243) (w 0xe824efc38b1181 0x32f434149e18bb2 0x6e415d4a118282 0x2c361c688d29433)) (q (w 0x37d24cfc99f001d 0x66415a4bd7864a 0x131c25f88629817 0x307e17d8354981b) (w 0x313e15a82311589 0xb020a3c1471195 0x1b9c6de48cb81e2 0x31be362835898a3)))) (q (q (q (w 0x268a640c1a911a9 0x38140bf49a38706 0x326e36c86aa992f 0x32a6192832911a9) (w 0xb9a659c3a10b39 0x10a41d942e7864a 0x1c2621087089983 0x260a1a2c3450be9)) (q (w 0x2122666c0e10726 0x107c1da484982e6 0x11cc06c8f04999f 0x339e21489ec99bf) (w 0x1f0c51085db0cf5 0x19448e4ceb8c6e 0x19ec2078a6299eb 0x24fc4514cf98c6e))) (q (q (w 0x29bc13582710c76 0x1b9c796493f86b6 0xaea680cedd03ae 0x86c0ca4d1d8482) (w 0x15c477a85749a4b 0x2b3616c8acc9a7b 0x16526a0c5db1bc1 0x3dc5054d4f8bb6)) (q (w 0x224c3cd4a0b82b2 0x355e11e89a89aab 0x1222003c0070b31 0x12260a0813909fe) (w 0xbc26a0cd411441 0x1b145924d59859a 0x35644114b25859a 0x34260dc8d089abf)))))) (q (q (q (q (q (w 0x246c6a74d65859a 0x15ca6a7c61b03fe 0x6644d14d6b8436 0x171c0cc84389347) (w 0x250e2f089428873 0x328a6b7c0f70259 0xa6a651c6610c1a 0xf343b24d7f9092)) (q (w 0x362602981189b0b 0x3bc24a1ccf91285 0xd443304d8d99f2 0x364e0de82c486a3) (w 0x24da6d7c3611e71 0x26a249bc5bd133a 0x172c70b499d8bb6 0x3dc4b78c7a9b63))) (q (q (w 0x36ce0b6829a92df 0x114a6c9c6231b25 0xbe4060c0c10966 0x75217cc28d11ce) (w 0x90c659445380ae 0x259a046c093011a 0xa1c6df4093891e 0x12ce16488728487)) (q (w 0x2662439c2d11a85 0x123c6f349678d12 0x1d76169875c9967 0x23820cec2d30339) (w 0x1a1c67548e185a6 0x350e3448ee299d7 0x1bd232fc65f0f95 0xb1c4e046f5859e)))) (q (q (q (w 0x23611f808c9383 0x298a484c0051211 0xe3479b4db78c36 0x36fe1678a229b73) (w 0x1d526e0c4911c4d 0x56437a4dd18592 0x36de3428db68deb 0x25fa3aac2d10ea9)) (q (w 0x142c5314ddd84be 0x379e02f88d29bc3 0x13441ed4deb8842 0x342c1af43db8c72) (w 0x188c3784d0b8cc6 0x184416246f18372 0x83c2f74df58c0a 0xeb46f583b09c2b))) (q (q (w 0x4c6098888a9bd7 0x1e6a486c90d0bad 0xc5c5364e178296 0x223628c888c94db) (w 0x1be2713c071024d 0x1aa2716c25b049e 0x13b404146a991b2 0x134427f85428107)) (q (w 0x181c30a82be9c6b 0x23ae16888ea8c0f 0x2a3646c8a8d03fd 0x2b0a728c60d0cc9) (w 0x11ca72ac1f305fa 0x31541e24e6981c2 0x38d42a484af1ce7 0x214662a88509c6b))))) (q (q (q (q (w 0x150273ec031035d 0x136c1e24e7f885e 0x35044334e8189a6 0xd6c13588a290cf) (w 0x3a2e0de81fe9d0b 0x1f1a271cebd09c5 0x3b7274dc7bf1d52 0x1b3434c86e302e6)) (q (w 0xc3dd4ea38d9e 0x3ab60b986a09d4b 0x142475bc0890281 0x50420180a89d73) (w 0xdd42bb4ebb8112 0x6f46fa4ec38b76 0x228e1ad86651146 0x3b2610682030be9))) (q (q (w 0x33c20a8c6d302a1 0x17b2678c1b90c46 0x185c2304ecb8842 0x3b3e12d8e769d9b) (w 0x388276cc4d70f75 0x3b3c1a34edb8296 0xef42d58eca9d9f 0x352439a4ecb9af6)) (q (w 0x3b7e2398a390886 0x3782771c4ed07fe 0x243a6f0c61b0d0a 0x3bb673b8ecf03e2) (w 0x41c6c94ef38d42 0x3bf614682c49deb 0x171c2ce86151931 0x188c23b88830706)))) (q (q (q (w 0x3c0e2228d869e03 0xf12783c9a31105 0x219c26984db19f2 0x11cc1988f029e23) (w 0x219a781c0e31926 0xe423b4f1389ae 0x3c6e07382b51e2f 0x10d278ec9371945)) (q (w 0x1be47654f1f8862 0xcb433983271d97 0x3cae3dc8df109e6 0x35e279ac4050b39) (w 0x13cc27887b9065a 0x3cac2ff827d052e 0x3cde20083c49e57 0x2ce3db8db50165))) (q (q (w 0x329467880490de1 0x1992378c59f0aa2 0x102c1e240b38166 0x246c1ba85990b2a) (w 0x183c31d863908ca 0x2cc2cf85510c0a 0x1f042a8859f126e 0x3cac059c4d70cd6)) (q (w 0x273434b4cf18f7e 0x273630686110c4e 0x178c6c0828d0d2d 0x36d41df83e10642) (w 0x1994330877d0446 0x1edc0dc866b139a 0x2212190c4d70aaa 0x32946e283830b8e))))))))) (q (q (q (q (q (q (q (q (w 0x1efc19080b28d2f 0x10842f940b399e2 0x5b473b86730e62 0x1ee412f806703ae) (w 0xc8627984f10f66 0xa647808111068d 0x19c4bf81d70332 0x1edc3d987b904be)) (q (w 0x27361ba83c4910b 0xc8617083211109 0x2ce00187bb0166 0x2cc27689391785) (w 0x3840888ef28167 0x1f02442c0c50196 0x2c32678c6971dbe 0x2c361da83b306ca))) (q (q (w 0xe3423a8d350761 0x2c3421083bd0d4a 0x51408b86f10f82 0x314065866b08d2) (w 0x46402a86a08de3 0x139427886f11dda 0x1ee41ff888519e2 0xc76c80c50196)) (q (w 0x2cc33586910f6e 0x1eda059cea50642 0x9844f74321964a 0x3a8c39a815507a2) (w 0x11bc1c681190d36 0x151420b8e4b1646 0xcf427284f10d8a 0x3752378c3ff00ce)))) (q (q (q (w 0x110c39a84650842 0x22162398a390876 0x364c30a808d0911 0x36436288a31442) (w 0x3b641ff86f1110a 0xc23487b30f7e 0x1edc19086230af6 0xc8605980c50196)) (q (w 0x2212244cd650f6d 0xffc71181110972 0x32c3d984ed1786 0x2cc19084898912) (w 0x1efa190c0030f76 0xc8605983210d16 0xf3c378c71f06e5 0x44472586951dc6))) (q (q (w 0x2f0c2138e23071a 0x13b406280cb123e 0xc8424487ba9147 0x2ce3da80b30006) (w 0x2ca190c0e11b11 0xd841d744899e42 0x151420b87bb08ca 0x13943df868b1db2)) (q (w 0x46447f8477028a 0x132c01880390876 0xad400181c71b0e 0xebe198827b01c6) (w 0x2c360ba816d1971 0x9ec17d829b0f66 0x146c3458c6e964b 0x228c7814c6f8f7e))))) (q (q (q (q (w 0x2c9463784ed1e36 0xcc419783af05ba 0x32c13d82ab0006 0x2cc244857b018a) (w 0x324c78b8f028167 0x2cc3da43af81c6 0x122670c81d68167 0x228e3e38f130f7d)) (q (w 0x1efa592ce9b0f6d 0x2c32637c7c71bc2 0x2cc6374b0d84f6 0x1dac64f8e7898df) (w 0x33c605987c69973 0x2d3434c86a51971 0x119c23083610876 0x293c5e1849909d6))) (q (q (w 0x24e428d8469084e 0x32c2bd88670f72 0x14643414b4d818a 0x134c26d83c50bb2) (w 0x2d3630d8637169a 0x31ba65cc5d91399 0x1eec67880b3169a 0x171c63d40b38006)) (q (w 0x2ce05987b4969b 0x31be01380230149 0x38942f7437f86fe 0xcb419383430ce6) (w 0x34d6106876499e3 0x7762ce81dd0b25 0x142059c0b30f35 0x110c23940518856)))) (q (q (q (w 0x3526c4c4f11acb 0x396a6e2c6950d6a 0x10842fa85f30b66 0xa6a70cc7351e5a) (w 0x377a72dcdc50032 0xd44814ddf888a 0x240e1c6805708ee 0x3714799844508e5)) (q (w 0x3c2c27689031cef 0x1a1c7884e7984be 0x3a6e30d80030f4a 0x15242d384171e19) (w 0xb443224ea38cc2 0x258420885409dc7 0xddc0138431078a 0x124c230844b08ce))) (q (q (w 0x3c4638e7a8823 0x26fc3c18a130822 0x11842268ee30f66 0x124c4b0c46706c2) (w 0x98c3c24a1389ae 0x284c3df426384be 0x9846f14a138166 0x110c51c8e189bc7)) (q (w 0x8c0074a3988e6 0x28742268bad024e 0x1a2c16d4e7b8926 0x16942b488550252) (w 0x49c73d806f13b6 0x184c3048bad09ae 0x39ee0ad8493143a 0x1a2c62588510a91)))))) (q (q (q (q (q (w 0x39ea428c7df115e 0xb6a457c0b31426 0xf14097840503ba 0x15041eb800f0046) (w 0x11cc23a84e50706 0x36426b815b067a 0x184c21d8609175a 0x124c50e844b089a)) (q (w 0x10141e241dd8166 0x56c2a04e7b87ae 0x167473d847309ca 0x112c0ee8049008e) (w 0x2eb4304843b0c26 0x124c26b8a13143a 0x77645780d90166 0xad41e281991e69))) (q (q (w 0x15043f783d704f6 0x11d427283831896 0x135c0ad80d908e6 0x184c21d8609175a) (w 0x7742498a1d0896 0x77645780b31426 0x1fb43ee832b10a1 0x2cc26b849303ba)) (q (w 0x39c55b41dd9426 0x1f7419788488fbb 0xb6438e484984f6 0x7760ee87be8e3b) (w 0x2922428cd9303fd 0x25f60ba88af92fa 0x1dba509ca4b0edd 0x9ec72d497792ee)))) (q (q (q (w 0x266e2d3899a956f 0x260a72dc61f19f1 0x9ec6904e7b9e7e 0x3bce6b1867e9a43) (w 0x275a780c15906b5 0x38c6904f038346 0x3c4e52587689e23 0x274e21d85fd13a5)) (q (w 0x1e4a78bc601106d 0x302c2cc4f2b885a 0x33060318cc09817 0x215c3be83e108cd) (w 0xd843b44f2d8c6e 0x3cee307845e9e6b 0x183c18d8a4b1629 0xa41524f3f87fa))) (q (q (w 0xa1c1658ded175a 0x34cc3d64ded8926 0x3d366c382b49e97 0x2a2a7a8cd33100d) (w 0xad46a68e930d66 0x68c2a68af702ee 0x172c5258dea82ef 0x68c3ee8a151a9a)) (q (w 0x309a359c38b04f6 0x33744c14a8b8b8e 0x124c0b3883c984f 0x1e7470d87aa907b) (w 0x3d4e78887b299bb 0x3d4c49a8e1b0f81 0x1eb266ec64319ba 0x228c3e14e1b9d36))))) (q (q (q (q (w 0x169c3358cdd1d37 0x38c0bb4cdd98fe 0x1fa457b81711612 0x1f243f3879b10ce) (w 0x169c335864319ba 0xd4441e886d18fe 0x3cb20bbc4d70c6e 0x312a3f3c4d70926)) (q (w 0x16ec26b84931de2 0x1acc70d4cdd98fe 0xcf4321879d0d76 0x1edc7a98e9a8d67) (w 0x3be426b866b0d66 0x28d40d18dd88d67 0x1f2420388670fd2 0xcf433586b30f36))) (q (q (w 0x290422584fd093a 0x135c4368c7f19ba 0x135c2258c0e880f 0x68c1c58dd88d67) (w 0x15241ed8e728d77 0xf6e26b849302ce 0x386e2498167095d 0x2884739c5df1829)) (q (w 0x303a74dc4d710d6 0x124c29f8405109e 0x2e409b4ef18a0e 0x167205cc141027e) (w 0x3cb62ee81bf0736 0x135c41e8cdd06a1 0x10ec4ec43518c6e 0x38c23288a30f86)))) (q (q (q (w 0x135c3be83e10cd6 0x1eda41ecc7f0c6e 0x20f63cd883d1ab2 0x32f44c180d91185) (w 0x1eb41c5867f0b8e 0x2e241d84cdd9b6e 0x15bc1c586c10332 0x1f0c15a83610ad2)) (q (w 0x38c13d84651146 0x1fa451a8e7a8ad3 0x19ac071856910ce 0x337477c87b710da) (w 0x20f4520844b09fa 0x31fc435831506a2 0x35643fe435189ae 0x62c30882a08ad3))) (q (q (w 0xa8618d82d307fa 0x182421d8cc514c5 0x39ea3f4c0e308ca 0x3bc41e248a381c6) (w 0x167c6a746b38d66 0x135c70d83da946b 0x97c46881d687b7 0x31fc2838a409713)) (q (w 0x228c27284769483 0xcbc37b48a381c6 0x275c1598844998b 0x371474f8f0a99bb) (w 0x13b419882e51bbe 0x1f1a6acc27b0fba 0x55c1d34db78656 0xbec2d388ae874f))))))) (q (q (q (q (q (q (w 0x18dc0ba866510ae 0x39ee22583c4915f 0x3c923f4c3610fd1 0x3a7e74087c70a32) (w 0x1f746ef832f1afd 0x88400f4d7f84f6 0x25f43e04ef1814e 0x1ecc3da85a705f6)) (q (w 0x75c73e81d092fb 0x282e1678a0a9ea7 0x20bc3ed8a130fd9 0x164c0df83a09eab) (w 0x1f5c0dfc5a50b2a 0x11a43e6898d1442 0xbec50987c09eaf 0x28ec0df8a209427))) (q (q (w 0x171c7ab8a130fbe 0x189c7aa84ed0cea 0x1984302860d0c1e 0xbec234897d10ae) (w 0x28142e48eee837f 0x6fe56581be92fb 0x183c3d98a130f69 0x6fc56583bf0efa)) (q (w 0x29bc045801e837f 0x28842ef867e8efb 0x9f41148d789427 0x5d45248a210bfe) (w 0xf14509882f0fda 0x9ec7a44d7985f6 0x20143ef880b1492 0x13b427584e71af2)))) (q (q (q (w 0x284a6bcc2fb09ca 0xf143e38a138a32 0x44400d84e29ddf 0x2924300827f10a6) (w 0x138e6bf876f02ea 0xc7418a877d1441 0x105c21687870efb 0x138c3be8f2a9e93)) (q (w 0x1ee477783c51e92 0x149c2928145082e 0x1ecc56582fb1af2 0x6fc25c84d309b6) (w 0x134e0b18e84837f 0x222c3becdab0b85 0x35e629387c7028a 0xd5e78082dd06ad))) (q (q (w 0x170c16e82191e01 0x18dc4458ef91a16 0x109c29587c7028a 0x136c25c8d7909ca) (w 0x24fc3c14d0b958e 0x28bc16a879b0292 0x12e4517c527028a 0x2aec30582a69af3)) (q (w 0x136c44585c3043e 0x2b1c6858d7909ca 0x2ca55dc7b90f8e 0x2414415879309a6) (w 0x199431384ed131a 0x2cc2698786958f 0x2b1c7898a3b120a 0x19d430786690b4e))))) (q (q (q (q (w 0x134e332862709da 0x28ee2e18d2308c9 0x19a426981451b56 0x1182269c6650c1e) (w 0x1844269883f0932 0x1ecc23486650c1e 0x2a5a269c1bf1576 0x5d40eb809b1ab2)) (q (w 0x26e12384ed09c6 0x1e1e216893f0f0d 0x1e1c04d893f1e55 0xb3c3be86630c76) (w 0xc321835b06b2 0x1f0a04dc10f028a 0x26c3c3c0b30b92 0x1df433186270cea))) (q (q (w 0x13b42938525028a 0x134c25c84db145e 0x6fc55d84ed0f66 0x97c3d9409b8f72) (w 0x26c17d81bf868e 0x169c2138f0c89a7 0x19843078f548efb 0x24fe17d877d10ae)) (q (w 0x3bac77f8dcd0f85 0x1f043e3879b03fe 0x1ecc49f831f062e 0x134e04d84d30296) (w 0x186c2e38a810f85 0x14647928cf90cfe 0x3a043d987c10f8e 0x35ec39844d389a6)))) (q (q (q (w 0x34141a38ecf0bd2 0x17a627685291b06 0x1edc3cd83a70f05 0x1f0427187b4927f) (w 0x5343d9832b127e 0x134c27685e90296 0x2a7a269c09b05f6 0x19fa2f4c5270972)) (q (w 0x13943e3888b14ce 0x1ecc2f4c25f0bd2 0x22420b8caa927f 0x1e0c7408f0d0b86) (w 0x222c33285a707ca 0x5140a687c70c6e 0x19a249fc7b3127e 0x24fc3bece830efa))) (q (q (w 0x26e04d84d30f66 0x3c440d18d4d1b89 0x33aa269c27b0fba 0x134a49fc7b91cda) (w 0x1ed2269c1a3166a 0x134c49f4a2f9596 0x377c6e244d38006 0x3ba472d8d60927f)) (q (w 0x16ec26986370f6e 0x134e3e38a2f10ae 0x4fa509ca131d01 0x284c3dc4a678112) (w 0x1ecc04d84d30f8e 0x91c54585ee89a7 0x17bc12383569427 0x139414a867f0b8e)))))) (q (q (q (q (q (w 0x139477487b90a4e 0xd6a1abc6370a4e 0x222c2d38e811426 0x284e0a286370cca) (w 0x222c2d383570f72 0x134c31b86650972 0x2a2e25c88f886af 0x2a5e26986370cca)) (q (w 0x284e54b84d31425 0x2a843058c1110bd 0x24e43cd8d6314c6 0x2a5c0a28a130fbe) (w 0x222c2de85bb06ae 0xd5e3e384d30136 0x18bc059898d0f85 0x288450587b689a7))) (q (q (w 0x4440b98f329417 0x17ec2fb8af50536 0x2cc3e186751106 0xbec2768a0b0f0e) (w 0xbec2768d7f0636 0xd5c71087b3145e 0x26342fc8cde8f0f 0x1e1e3c387b89417)) (q (w 0x284e4c685f9106d 0x298e2768d591afd 0x15c254bce2106ad 0x3b4c2fa4abb8b4e) (w 0x388c25c86690b4e 0x68c7444ac7884e 0x1e1c56383569823 0x1e8a1abca97028a)))) (q (q (q (w 0xd5c3dc47879272 0x3c6c756829a86af 0x2a5e1738ddf04f6 0x6fe17d81bf06ad) (w 0x2a5e54b827b1b65 0x16ec2f785c71de5 0x97c3e388570b4e 0x215e3da8a971d3e)) (q (w 0x319c2e3867f0f8d 0xbec42b84e50a42 0x1bcc21388b890af 0x7446a680150d36) (w 0x1f0c0d18dcf1d26 0x3bfc1148eeb064a 0xc5c3e3879b03fe 0x97c0a58857063e))) (q (q (w 0xcac0018e7890af 0x52c3d9809b10ae 0x19fa0dfc357037e 0x2a1242bc275047a) (w 0x105c00f48b9846e 0x169c2de88571e1a 0x1f1c044888b0a32 0xcf426d8e810f06)) (q (w 0x17a40a2814d153e 0x6fc1ab809b0f66 0x26c3be87b28137 0x26e3df8357037e) (w 0x28142d385a31945 0x17246cb41bf8af6 0x337c236888286af 0xb9a2f4c5c91182))))) (q (q (q (q (w 0x2ab23bec34704b6 0xb546e548579616 0x2a5e0fd8bf29117 0x340254fc27d1491) (w 0x3af40578dc500be 0x43c00189d308e6 0x138c1728e8302ea 0x1edc16785e91786)) (q (w 0x43c001864314c6 0x1192271c6870f8e 0x388c25c86670672 0xb5430886170552) (w 0x138c51787b5107e 0x295a19cc6870f8e 0x1ee2271c05f06da 0x1ecc28d809b0672))) (q (q (w 0x13b436587b88673 0x26c3e083390bd3 0x377c75743398a36 0x274c4298f1a93a7) (w 0x2192429cddf0d4a 0x26a4e9c5cb0722 0x388a531c51b0d96 0x298c0018643155a)) (q (w 0x18c434f873e958f 0x19d4266824d04ae 0x10742e785250be6 0x1ecc0018643158e) (w 0x3b543db4ac794c6 0x36407184d30f86 0x110c3178473131a 0x134e19c8a630f36)))) (q (q (q (w 0x108c29283cf1c95 0xce43cd84d3158e 0x26c2f487b90f66 0xe9c3db43398a36) (w 0x34da1d3c7b50f06 0x742269c4b9070a 0xbac0d786030ab2 0x1dd437786ed10a6)) (q (w 0x138c1c585d70ed6 0x8dc2388473006e 0x97c6338f0d0b5a 0x190c55684430946) (w 0xbae292866b0006 0x149417583d31e19 0x26c19e8691084e 0xbae3d983390a36))) (q (q (w 0x138c23884450d49 0x1d2463383f71206 0xc3218525099a 0xbac20e83bb076e) (w 0x2a7a175c3390f66 0x24c46b48e25121e 0x2f5c1d344e39e1a 0x53478685ad09c6)) (q (w 0x190c55687310a56 0xbac27384eb0006 0x3c321d3c7b30672 0x1ecc1d384e38b56) (w 0x281c2f743a78672 0xe9e21383a68ab3 0x1f1a376c44508e9 0x108c271474989da)))))))) (q (q (q (q (q (q (w 0x214e2d68b6089c7 0x139c2758aad11f1 0x385c321800305d6 0x1ecc2718339074e) (w 0xdca175c7c10672 0x109c48e83ad00be 0x175c0f887648673 0x1dac19c838b0d46)) (q (w 0x35b438187070e3e 0x17a45e141f1884e 0x1d4a19cc51b0136 0x53a1d3c2cf152e) (w 0x26fc02f869b0da2 0x2ab41e78f3914ae 0x752271c443088a 0x1a64377805f04ae))) (q (q (w 0x1b3c6f1814e8bd3 0x377c159832f0bd2 0x1c4476083328bd3 0x53c36786cd0e72) (w 0x15442d14711821e 0x169c0b585770af2 0x27b42fa81d706c2 0x3cca2bcc26100ca)) (q (w 0x295c2e8805f0bd2 0x2ab41e983cf0bda 0x138c2398471071a 0x43c213852507fe) (w 0x1c42481c6430006 0x18bc6bd82370bd2 0x11cc1c685791206 0xffc50984e308e2)))) (q (q (q (w 0x190c21385250f8e 0xce417585550006 0x26c34387b3021e 0x26c34387490a36) (w 0x1b340a745e98a36 0x17a43dc47118e06 0x17b45ed81fe8bd3 0x18d430d85a70b7a)) (q (w 0x2fb41d849038c6e 0x24c641b838b0876 0x10ec2718dd508bd 0x1eda271c4b9084e) (w 0x18243e180b31582 0x392c071836108be 0x138c23980d90f36 0x12e43e383ff1426))) (q (q (w 0x109c00186430a4a 0x126404d86870f66 0x1a1c3a4851b08d2 0x146c2f483390136) (w 0xce619c85e90f0e 0xe2c2fe858508ed 0x3c343d944e3906e 0x109c2958aad07a6)) (q (w 0x13ac27380030c86 0x1a522f4c3391786 0xecc00b844500ae 0xe146ca873f08e2) (w 0xcea3c3caad099a 0x3cbc0f9820d1a5a 0x1dac3ba87590e36 0x8dc23988370bae))))) (q (q (q (q (w 0xf4c3c383bb0886 0x109c6c885251e1a 0x19ac12f80030c86 0x146c04d87b30d22) (w 0xce419e82eb0aaa 0x1f0c30d86828677 0xf441d6838b0777 0x319c78681f10b8e)) (q (w 0x13b427285550f66 0xc32184e709d6 0xcec29086910c6e 0xce419e82eb0bd2) (w 0x2b3404dc51b0136 0x4c52b41f18d96 0xc3e08dc506da 0x9ec78d8ddf021e))) (q (q (w 0x26c28d81350f6a 0xce63658acc85d7 0x284c3db8d090f85 0xbac0f8809b05b2) (w 0x1b943a08d0283e3 0xbae41b84e30886 0x30ba19dc1991749 0xe1476f44e381ee)) (q (w 0x1b2e0268dc48bd3 0x43c0018d37071a 0x109c29284b91bbe 0x1d06453809a8e37) (w 0x138e3db84e30f05 0x1ee404d8741029a 0x7c65e181f10e36 0x377c08780030d95)))) (q (q (q (w 0x1ed2365c27b1e36 0x7c43658a2f1826 0x167c0f5471b8136 0x1ed43e1807705ae) (w 0x1d061c581eb8f06 0x109c29284b91a6e 0x2f0c38d814d0d96 0x1f0a365c1f10136)) (q (w 0x36fc3e38a130d2e 0x1ff234bc7b70f72 0x1a5c0f846b78d6e 0x26c3658bc3028a) (w 0x71c45484e283e3 0x7c438dc14d0d2f 0x7c604d86cb1786 0x1a6a365c0e51d21))) (q (q (w 0x13b419c47598062 0xce63dc809b03e2 0x1e1e09a8b1b0fd9 0xad419483251ccd) (w 0x1a435782e6914f 0x542fa8c0104b6 0x2ab472083d31a92 0x13ac001864310ae)) (q (w 0x3364213852b09ce 0x7c419c810f038e 0x1f1c3e086370136 0xdca19cc1f109da) (w 0x1abe1d983ad002e 0x11bc1c58d510569 0x1c8c3b58d6d0d5e 0x13ac2768dbd0e0e)))))) (q (q (q (q (q (w 0x278a42bc42709ce 0x201c0cc85510b3e 0xe0c237838b056a 0x215c1e78b1b075a) (w 0xc32184270a56 0x278e27687c70aaa 0x175c3b583250ddd 0xeb4127825b0716)) (q (w 0xf4c1e785ed0bea 0x9ec27584ed10ae 0x190c21385550a56 0xce413d89e30006) (w 0x2c0a3b5c09b03e2 0xdec007839f10be 0x182c32e8635111a 0x18dc152836f0d52))) (q (q (w 0x1f7c405818b0b2e 0xeb21cfc1c70d8e 0x190c55683cf0e82 0xe7c66c852b0006) (w 0xce43b5851b0f0e 0x139c23484e509da 0x18dc04d81f109d6 0x7c427684270f8e)) (q (w 0x171c4ae8f508673 0x2c6c3f78c7b1be6 0x19760e386371e7a 0x6640dc89c71065) (w 0x19743fe882f1be6 0x7c427684e50136 0x390c6288d3e8cbb 0x271c2a685cd0766)))) (q (q (q (w 0x1d06213838b1a66 0x16ac2f68b4d0f6d 0x190c55684270c6e 0x139c27584e50006) (w 0x109c295833903e2 0x37cc0dc896e8ed7 0x1dac3fb879302ae 0x7c4272809b19b2)) (q (w 0x197631b83390cba 0x1d0441981b91be5 0x71c32e87fd105e 0xce40f884ed0136) (w 0x1abc3918dbc8cbb 0x1dae1d683cf0e83 0x18dc5018cd90d2d 0x14aa34bc09b0672))) (q (q (w 0xe2c35b476b8ed6 0x109c3b546b78706 0x13b435b85550006 0x26c19c865d0d2e) (w 0x1b2c376433983e2 0xdb41b28dbd0d36 0x19761c58e93075a 0x1c1a34bcb1b100d)) (q (w 0x1a0c37285c714fa 0xe3415a8231035a 0xad235bc4e508de 0x1b9c36589090eb2) (w 0xecc1b683651b7a 0x1a5c30d86b7075a 0x139c27581c70cba 0xd945eb46ed8c6e))))) (q (q (q (w 0x1f0c30d86b7075a 0x71c3768df10cba 0x148427384eb0136 0x9ec31b81f10672) (w 0x18d434b46ed8f82 0x20143ef865d0d52 0x148427281c70d8e 0x146c27687870c6e)) (q (w 0x26c0f883390dda 0xed400a85628d2f 0x1adc34d85ff06da 0x158e3738909071a) (w 0x1ade60080311295 0xecc1b680690d96 0x158e3568563075a 0x1db46de85ab17dd))) (q (q (w 0x19743e1861b0ac6 0x13ac276810f038e 0x7c431b852109ce 0x1a5c19c814d0136) (w 0x11146f745638f82 0xe2c7498dc50d2f 0x1aac34b86988d5b 0x11bc605469780d2)) (q (w 0x5c356446f8706 0x1b1e1c583ad0766 0xeb41b089030ae1 0x15442cf861b08de) (w 0xc13d86c70f86 0x1484272810f0136 0x11be2b181f10672 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(3,76775866388575340004229286),(15,62871669684270893737582734),(18,98967322140813),(38,794629),(40,4697759751),(45,454889953395154949),(48,22542404493329),(65,572010484829167641),(70,9076838540038198648975),(71,999912927468396679),(73,999917329071923353),(77,1139527814988177495),(78,4021678471983831351342),(79,1148555360442638431),(80,10805051408),(88,8412530502476195242009),(89,1139537711398584407),(90,67076786372627),(92,999918976527237262),(95,100067639189659),(96,117661972979867),(105,9335097462319832473769),(116,8264902508340929019956),(117,3172948079714691497988),(118,688378080897443154994013593618),(152,9445881522749269713084),(154,8265100717857529208985),(157,8302034716959037333646),(161,72241804224149383118241938),(163,35738154639377),(168,1824010627857973264),(169,53332488495121),(187,42540468506032816060994591444039368791),(206,1153027619627016352),(207,31131979875570177766735876),(223,42540427881790067359924633130800832560),(225,609136625549358428175966994566),(231,1031427681043259561),(236,77077544414117043620905126),(238,76776124638478873618284631),(239,58337607600932823713972361),(245,76473007460603510785474576),(248,9335011852136812888151),(250,29017724957491957525307436),(251,220455974060076),(261,88255274414892394825711620),(264,828761845627920476),(270,87046201079882417162092560),(282,563000536124137532),(284,8560320698774942154884),(289,1031424932129742981),(292,59378997141521),(293,100617461989529),(298,68723436593188),(300,292766964148076561),(302,292766963879641105),(305,92368640942129),(322,12080840789),(329,9224218811452934684826),(336,77380587539282838114705577),(343,549493036112338967),(349,101167352037526),(353,1107986675685302422),(371,222105711337516),(372,4612172462718185930805),(373,2515273834914088168106936467111976),(375,10805780496),(376,1139534413736378537),(378,138004615659709),(379,1108009767241474203),(380,619039843447665090482226553015),(390,6789226060323047637000),(391,864774697043623989),(400,391835709717291015),(410,130307430523052),(411,563003834994483255),(412,9335011852136812830752),(413,101167350997015),(418,486432744583700513),(423,53332421550148),(424,42540468506031908923876497505804615767),(427,572013781216206870),(439,77380661434346622917451940),(440,69826236653615),(447,68916446482411162749247630),(463,344403808978593902971666156467762707824692),(467,69822587372734632254685329),(471,314467601055266492132563820548),(476,77379997225459182223335584),(477,1148555359906676838),(478,224306412503116),(490,59928551669828),(493,77380587534781988608680089),(500,16913375373),(508,38387453479846891496267846),(510,9445872513898734166197),(511,8523538511),(515,42374274382318465250724420533541929047),(520,68010194880070015108915333),(530,563003284902903825),(536,123709689569425),(539,15034097808),(540,1044962120431427623),(542,8523710511),(543,122610177990860),(547,14351972260597132320786),(553,26391030841351),(567,631425892452636644969263063093),(575,14966907031),(577,999917878962077846),(580,2398315446753523138568),(594,53332421533776),(595,55617081744409742328144007),(599,9445746396616225054880),(601,1040432131384615062),(613,391858251249393671),(617,7858736364898371633231),(623,138553499295956),(625,828755250436816912),(636,12913288357382778961998),(679,213861857525859),(683,1040457421158785193),(684,9408965512753543217200),(687,1148557009711120609),(689,631425893006309213945188769847),(692,76776124611446279999832118),(700,1031416679013621777),(706,88859848212345678522023959),(715,1031423831812808851),(717,125358822826131),(756,3726665689087822970884),(760,486432743375577096),(771,124806919282838),(793,68726725247027),(794,1148555359436914863),(802,1013428675763691673),(808,76169005104756330836492342),(814,31133566534280987074494519),(815,76472859945197713714757672),(822,135802035544228),(823,490925348289396781),(824,51132458647620),(828,9445881522749001547998),(831,140754603065566),(832,1135032458745126981),(842,213856219611140),(843,1764742963747401147444132409556996),(844,216055242866692),(845,218254266122244),(846,38487470710809),(847,213858904293420),(848,222652312633348),(849,110621361560689984511000617),(850,224851335888900),(851,945855437886111891),(852,1139511872942620841),(854,3800421138534928416772),(855,11953940565911384195142),(856,6494042131851214160008),(857,633902378470181065532005515417),(859,391843405627465735),(860,3252501),(861,463918594066292761),(862,3318037),(863,3350805),(864,106115355779241),(865,3252503),(866,12953329760),(868,1819524076835184693),(869,1787976884513071108),(873,3318049),(874,3350817),(876,3219749),(877,3252517),(878,7084364945110549839896),(880,3350821),(881,3186983),(883,3252519),(884,1319623416538112078),(885,103912238178389),(887,216057927548972),(888,14315123807345938309124),(889,217707194990636),(890,8191223664072585445529),(891,222105241501740),(892,224854020571180),(893,167679415926828),(896,3350833),(897,213861052039244),(898,79169199546393),(899,216060075294796),(900,4575224926977527521358),(901,4575080794195117850668),(903,3350845),(904,27203708975713413387976720),(905,288262265613172780),(906,15301845101),(909,6235688600987492597793),(910,869287647553724551),(912,3219781),(913,3252549),(914,3318085),(917,3252551),(918,3318087),(919,15053002578593220976646),(920,222657145061452),(921,218259904036963),(922,217709342736460),(923,224307217989731),(924,216060880781411),(925,222108194734179),(926,125350500278354),(928,247617327813474943094565208134),(931,3318109),(932,139644487065687),(936,3318111),(937,1040432681274671254),(938,1139511323186765977),(939,3187055),(941,3285359),(942,1148557006153883817),(943,9445881505702410117273),(944,69218973125751846554542140),(945,3285357),(946,37480722248671019093557292),(948,486444289657053225),(949,247617327813474943094565158944),(951,454900949786730537),(952,138542827675701),(953,119686017586325442493947928),(955,8412544059460740776073),(956,8560329705973257527462),(957,4612176960270029504558),(958,1819489987612565536),(959,9445872501804441993429),(963,626465367583483101380093132852),(1006,391843407506776071),(1011,77380661434349924204060825),(1012,5192928284427538789802976402137113),(1051,56631157776466),(1052,7248404528),(1053,563009333223923780),(1054,348491518001420829171667693110124023119959),(1055,869298094323679385),(1056,9408812373322977894598),(1057,463909248217432086),(1058,56631157776406),(1059,3136207730449156767750),(1060,38386604753960421074182162),(1061,56630217932847),(1062,8744707058774215925929),(1063,1153061708313116883),(1064,8523233532201764487318),(1065,55529900974121),(1066,9445872506202152960213),(1068,9408839395470833500310),(1069,140202162692249),(1070,69827377725500),(1071,10268893316),(1072,106113677393944),(1073,3320765255823988736044),(1074,60480052568134),(1075,1148557008704340161),(1076,192970331111500),(1077,1148557008301686972),(1078,1148557007965921461),(1079,77077323035185857238147232),(1080,1148541614803321025),(1081,8560113501852780404871),(1082,55531042136100),(1083,1148519072331612310),(1084,833250047998476328),(1085,833201119059836952),(1086,968375087236792470),(1087,69827377872990),(1088,1108009217821393049),(1089,572017632124526614),(1090,4462657503673069910981425978589188),(1091,869279400746729614),(1092,869294794445946934),(1093,65289853441463470026653849),(1094,1148555360443424943),(1095,135802304004277),(1096,106115288473640),(1097,101715093749800),(1098,56629546836006),(1099,103366442524819),(1100,1153027619828400281),(1101,120960776331477),(1102,101167352062087),(1103,1148555906575171765),(1104,1031425481885687955),(1105,77380660758732454125559833),(1106,833250047327371304),(1107,252559415088153366084869865478),(1108,101715093667880),(1109,100617327526020),(1110,828762948495548566),(1111,77380661434345517834739753),(1112,7822144650911939199040),(1113,77380586962747861326274601),(1114,1013428677844189334),(1115,950360688727212182),(1116,567514579836780588),(1117,1148557008301629628),(1118,9445881507353825247385),(1119,981903480318476494),(1120,69825901404230),(1121,1148541612990840974),(1122,7932928714643804045462),(1123,100615582834820),(1124,88515048603696),(1125,74355727132375418844422291),(1126,201766424133708),(1127,13221101638),(1128,83572547723273),(1129,3320765255821304053764),(1130,2140029502323630850052),(1131,9298203974172413624516),(1132,139100905971886),(1133,117112082825309),(1134,32989040255012),(1135,563009333827698724),(1136,9335065917328211648672),(1137,9335097462319832735908),(1138,563005485268770884),(1139,9224412492627606724791),(1140,454892702644117542),(1141,9408663730893022765206),(1142,35735805804561),(1143,69827377856604),(1144,9335160511064878760114),(1145,463926291520200745),(1146,1026926273861558336),(1147,1026920778988101686),(1148,6510313504),(1149,140204578291884),(1150,562985691106377760),(1151,4685909891719534927897),(1152,68727664549933),(1154,53332622442513),(1155,1324114368224616454),(1156,10847144930335655264275),(1157,563000534983155748),(1158,38085258954455229361668140),(1159,1819489987679658030),(1160,563017029805252677),(1161,68726725025851),(1162,9076626847213527859350),(1163,68726255263761),(1164,846777897297813668),(1165,1040433780048076967),(1166,6510133256),(1167,53331011903513),(1168,74357498236005665353859120),(1169,6510133316),(1170,563009333827764284),(1171,106115557138606),(1172,68725651431484),(1173,563003285440069692),(1174,55531042111558),(1175,8560320698774472466596),(1176,66498890031567798922829832),(1177,101167217918125),(1178,9408852879875328360488),(1179,77380587552798587014054061),(1180,105559626096665),(1181,436895898602676292),(1182,1148555360443678939),(1183,28412966872745217947123716),(1184,247715573369208839),(1185,9445881522749001482414),(1186,30240126844950),(1187,75318694191126),(1188,118761551708253),(1190,8560320698775009263749),(1191,1148524020133961878),(1192,68727664844892),(1193,454892702174330888),(1194,68725651243059),(1195,1031445275444158597),(1196,454892702174330905),(1197,9224480046622218576019),(1198,8523260544995784310824),(1199,88517196365904),(1200,8302025743848871223449),(1201,67707446749699107198189704),(1202,123705863905344),(1203,1148555360443572417),(1204,68727664451629),(1205,4649007398023202455628),(1206,1148553160883421371),(1207,77078245408419437031456921),(1208,819734301381148721),(1209,67103426606785558450725006),(1210,69827176415279),(1211,66498890031566697129222185),(1212,1044961022799282285),(1213,118761685950660),(1214,572016533216993321),(1215,26391030841369),(1216,60480052420678),(1217,495452589698629654),(1218,9445602261634590703761),(1219,224859053506566),(1220,4697825297),(1221,636364051456599911014700556424),(1222,69827176489054),(1223,563003286044188752),(1224,77380070868299394774728848),(1225,74357239914028594649227462),(1226,972895730301067411),(1227,9408965501208202059959),(1228,1153061709118619873),(1229,1031448570488528965),(1230,9408884439714383716527),(1231,74356280539203979342659716),(1232,101167216959525),(1233,1044962114592628775),(1234,38387490413869084560539692),(1235,6789226047682825166935),(1236,8781695141208258961583),(1237,121508518387858),(1238,69825901404198),(1239,65288783476258500376731781),(1240,9445746394417134698656),(1241,68727664844860),(1242,9076870067985174544455),(1243,9076838540034976899143),(1244,68726255288356),(1245,118761551593565),(1246,4563542024),(1247,4563738641),(1248,633902377621486702610177392800),(1249,9445872497403912192181),(1250,1040432681274720431),(1251,56631627538470),(1252,131398552535110),(1253,463918595072901142),(1254,1031444175731146949),(1255,1148519072331612326),(1256,9076811516241478590614),(1257,56631627538511),(1258,846777897163235461),(1259,56631157776422),(1260,56630687973398),(1261,9076843046387410083975),(1262,69827377815646),(1263,69825901404247),(1264,9408915964910768808070),(1266,13221101576),(1267,124806919266468),(1268,77380587521266241387331744),(1269,8449626707038779580580),(1270,43985028849681),(1271,7248150545),(1272,8523224525002509566087),(1273,60480052453414),(1274,999895335282327697),(1275,1135012671898640556),(1276,1031425481885761669),(1277,9076874545743393079471),(1278,77380661434328480975610037),(1279,1040432681274744982),(1280,9408852906269715611798),(1282,69826236964912),(1284,123710025187532),(1285,6789226047682825142359),(1286,1576329145255452749),(1287,515041090980908887234009202824),(1288,77078245480481431733141654),(1289,69825901346903),(1290,495452588557656105),(1291,954842291477291049),(1292,1040432681274646678),(1293,83572548050968),(1294,1139534415280120018),(1295,9445881521647878906033),(1296,139101174472878),(1297,9408978994412817670304),(1298,972894631594369157),(1299,1148519072331612313),(1300,140200014946457),(1301,77380587570812985120686244),(1302,9445881518899099713708),(1303,139100905013300),(1304,125355601207437),(1305,118211795779737),(1306,77077544427643235665805481),(1307,1787976885586771972),(1308,314465182945332315094968877060),(1309,5192923327831973549323015547224236),(1310,3320796782121629925382),(1311,100617462030469),(1312,77078356084381931613667541),(1313,117112149426308),(1314,990910679572594820),(1315,1148541614467588280),(1316,454896551270432809),(1317,120960574963781),(1318,563005482785480745),(1319,53332488495129),(1320,6493974569610130817105),(1321,563009333827960868),(1322,3136320334185749331972),(1323,6510116872),(1324,53332018831392),(1325,405366852517601329),(1326,6936804533558808641621),(1327,130307430383781),(1328,9076766473646993752159),(1330,16039903280),(1331,999912927468404881),(1332,1148540514956067020),(1333,4575067281746565644332),(1334,139100771778741),(1335,106115355779217),(1336,463924642386993193),(1337,1787959290313760772),(1338,572013784303329321),(1339,224306882363473),(1340,1026926828717899792),(1341,2361457992901419450412),(1342,60479918178381),(1343,37782916774043436552929324),(1344,495452590638030889),(1345,3173083187703512612868),(1346,567485442510143532),(1347,247724370536169497),(1348,22542136057878),(1349,14831853600),(1350,9445872497403442348204),(1351,35738154770464),(1352,118207634522244),(1353,15089819488501457166344),(1354,972895730905170070),(1356,567488741313462316),(1357,118210453495989),(1358,14429642884),(1360,9445881505701604622486),(1361,106115490046133),(1362,140204712845505),(1363,572010485097603104),(1364,1148555360443490415),(1365,463926291654434857),(1366,4575211414528975290444),(1367,454907547460436005),(1368,1148557009039663292),(1369,68725651243067),(1370,454910296977645593),(1371,25389656068923175989297158),(1372,68726255534148),(1373,1044961022799544429),(1374,15905701968),(1375,69826236964944),(1377,247606143699950350403966746630),(1378,567488741514788908),(1380,12885303337),(1381,139100905971776),(1383,14646962519995230396420),(1384,69827377799228),(1385,1148555359906676951),(1386,7084396500551491420312),(1387,59380406648917),(1388,563005485268770852),(1389,59380406231045),(1390,378330957209452548),(1391,179771359150084),(1392,38386715538020300755419180),(1393,1139542110049312935),(1394,118209782145156),(1395,167681563672652),(1396,1153061708850012339),(1397,563005484933226573),(1398,37782953708079374922121269),(1399,563009333827960900),(1400,68726255394893),(1401,1004420927289540672),(1402,56631425687559),(1403,59380540940324),(1404,7969822190145161445508),(1405,463924644199129120),(1406,106115557138556),(1407,139101174423733),(1408,1135029716073300092),(1410,59380540940356),(1411,58035007166108944424239156),(1412,6641395388264651079732),(1413,55531578957860),(1414,1764713253186938012756388855562244),(1415,1108003718115508390),(1416,118209782366374),(1417,10201243701),(1418,77380587498732848476364868),(1419,9445872497404247711908),(1420,224855832338438),(1422,14942326625993236824068),(1423,120960709206212),(1424,1783461190257983532),(1425,43985163067417),(1426,139096677417014),(1427,572024229395554336),(1428,68726255132717),(1429,53331616120840),(1430,378340305340129286),(1431,108312969494662),(1432,53330877554705),(1433,247720521641435143),(1434,2751774725),(1435,1040457421158686884),(1436,77078319285472674971369664),(1437,968380035039142038),(1438,9076838516396282527879),(1439,999917878962077719),(1440,972895723387936791),(1441,90716957876292),(1442,9408708772937214402710),(1443,68725181653069),(1444,631405037338622252277144485942),(1445,68725651497020),(1446,1148555358832615535),(1447,9076798001594171441302),(1448,68725584339012),(1449,463901000940683272),(1450,819738700769837109),(1451,1026939476592181380),(1452,1837521980522930254),(1453,138553499295951),(1454,13221019656),(1455,972894631593820168),(1457,1824027674583752780),(1458,1783495277937418316),(1459,14967038156),(1460,1148536114828992690),(1461,110621361560689984376537134),(1462,68726255386672),(1463,9408965512753544028359),(1464,1153027619828441233),(1465,138001058799780),(1466,9076798001593969074199),(1467,9297978721614351212598),(1468,6789217039383924539477),(1469,77379074744119415330734096),(1470,68726725247067),(1471,562985690770808864),(1472,8523395679932774531204),(1473,1148536114828992693),(1474,53331616104480),(1475,68726255534157),(1476,684626312559927332),(1477,463901001544548359),(1478,2089231806845254059076751080964100),(1479,7674638256168252850309),(1480,9076626847213796319401),(1481,1148538315999994054),(1482,631423777164367615204283351078),(1483,563017030878896181),(1484,131407076188294),(1485,131407277514886),(1486,1013431426489106636),(1487,123709890928846),(1488,8302007727800893161668),(1489,53332622385169),(1491,9335065917328413073568),(1492,1153061709319880887),(1493,122601385640006),(1494,1139534415280120004),(1495,9335065917328345792665),(1496,68726255288380),(1497,68726255427644),(1498,55531042029576),(1499,609136020865042665328319053961),(1500,74356907728502485467472007),(1501,563005483322449973),(1502,130298906689604),(1503,74357129233564152391721113),(1504,1148557009711120577),(1505,6510329888),(1506,7969822190145161535621),(1507,74357424381469331744276614),(1508,972878684850626695),(1509,6913015887),(1510,84122774061188),(1511,1076457629264707728),(1512,56630687957060),(1513,972878685320454279),(1514,8412544059460740776068),(1515,3320765255824458571820),(1516,67102983830884593691656326),(1518,6510329948),(1519,100615448576132),(1520,12282159236),(1521,9076770979996407218326),(1522,574473396463276071850569334837),(1523,69825297277007),(1524,1842020078028251140),(1525,28413077566733106960080900),(1528,7121289991448763302033),(1529,869298094659272849),(1530,4563607569),(1531,9445872506202488479932),(1532,563000535318634528),(1533,391858252256043033),(1534,9224480049372071608498),(1535,563005483121025065),(1536,47834259185671),(1537,887312493034512518),(1538,66498779337639293068157062),(1539,549493036112338997),(1540,9445746397716005191833),(1542,37782363340203724858834988),(1543,1013430876733325465),(1544,572013783833567273),(1546,1153061708313141455),(1547,9194487876),(1548,8523368657784919343254),(1549,972883634733392022),(1550,972883633726759062),(1551,869295894964731965),(1552,10805780576),(1553,77380587539282839456940213),(1554,140754603065569),(1555,77380660758736853313044502),(1556,1148557008569901229),(1557,77379554490087314904318097),(1558,9076770979996205965462),(1560,118761551708365),(1561,9408879927867479834831),(1562,1013428677710028996),(1563,9076798002144061571207),(1564,999917878962151559),(1565,628947897455209185317934907527),(1566,9076838537839242788999),(1567,17593863946257),(1568,9408852905719624155286),(1569,74357129229057803783684231),(1570,76776124165536583529168920),(1571,9445872500154369015961),(1572,1130525566757953671),(1573,76472860125378542650794137),(1574,9445881507354093682848),(1575,38083524775852071021019158),(1577,968373436022988947),(1578,9445872495206566863053),(1579,43985162936343),(1580,9335178524913699397813),(1581,140754602827983),(1582,968379483134885942),(1583,7382368273),(1584,7382507537),(1585,138554371571901),(1586,9076798003793396162695),(1587,60478508769321),(1588,562985691106394148),(1589,972895727750684808),(1590,609136020754362200886062203014),(1591,7674732831760427630725),(1592,120960709206169),(1593,9076798003793396162710),(1594,1108005919353659542),(1595,9445746396612466040913),(1596,968374537145335958),(1597,1148555359906676919),(1598,9335065929974743187652),(1599,1148557009039925461),(1600,255033179546521786635035754500),(1601,8302025743848535490655),(1602,101167352160420),(1603,1153061709319430255),(1604,30829748465705265861550086),(1605,1148518522240155798),(1606,1126003273486450835),(1607,103366375415977),(1608,125906363785385),(1609,423386197419933718),(1610,19647073935790005314174980),(1611,30225285519868054475153412),(1612,1040432681274720422),(1613,2400521),(1614,9408911461862038323398),(1615,1837528577726980174),(1616,4685878361574743662636),(1618,1040457421293019305),(1619,463924094242054169),(1620,2398324451752210907140),(1622,959366236768223379),(1623,101167352037529),(1624,563017029805056045),(1625,7933059319581075726472),(1626,8302034750497363517593),(1627,8449626711987856973988),(1628,77077839584557265688633541),(1629,563000534513369133),(1630,16040902799),(1631,391858251249369095),(1632,53331011772433),(1633,9408852905718818726041),(1634,1819524072137408556),(1635,77078245480485820719317014),(1636,1139534415213011097),(1637,116010826244260),(1638,495452589698260999),(1639,53331481886728),(1640,9335097462319832539309),(1641,1153027620096778393),(1642,100615448477828),(1643,972878685320454276),(1645,59928753053766),(1646,56631157776439),(1648,9261373532570748764310),(1649,77078097870495646521802902),(1650,572025879535558743),(1651,53330877685777),(1652,1751935993067790380),(1654,101167217918013),(1655,869298094323564697),(1656,38387121442958813484818465),(1657,6789163015433339715719),(1658,53331011903505),(1659,9408965512753543217232),(1660,1153061709319946447),(1661,463924093771915289),(1662,945858738031607955),(1663,869295344739205270),(1665,12839492372788973043793),(1667,69822255308813959751778391),(1670,436884902009765913),(1671,7969862727490080022661),(1672,139103322169557),(1673,3763586205429203845164),(1674,9194569796),(1675,59928753053704),(1676,1008905282778824789),(1677,463926290647785513),(1678,1076461478293659798),(1679,9408979023553500029150),(1680,463901001746030614),(1681,1153060606586691772),(1682,851279296895164548),(1683,47833453633555),(1684,56630687506451),(1685,563009333223759925),(1687,761192459464155268),(1688,60480052543575),(1689,60480052568151),(1690,37480722248671019093557285),(1691,8117526710835718258758),(1692,9408979012556504359090),(1693,139103322218702),(1694,626467786025566774630070681732),(1696,1148557008704118973),(1697,9408852893623519715481),(1698,572025878461669447),(1699,4649011904371877331020),(1700,6778675277),(1701,30239120080915),(1702,47832447107091),(1703,77077581330138582339649705),(1705,234200375970807812),(1706,101709120864280),(1707,8560329707621518287023),(1709,423386197419933721),(1710,8301994206005149507720),(1711,76472970675218251594367072),(1714,51683154124822),(1715,72240106916522971331068040),(1716,5369094183),(1717,8707908163813707849901),(1718,37480759142159166646894668),(1719,7969822202790015082632),(1720,7969952807730374058131),(1721,999917878961823879),(1722,999917878961578119),(1723,1040455223477985427),(1725,69826371084375),(1726,38386900045993434027507756),(1728,124809335447748),(1730,37480722248671019294900268),(1731,30829305680793252013326340),(1732,69825095983126),(1733,1134986279256858705),(1734,77380661434359819808792780),(1735,17531416839961858464342022),(1736,7382769712),(1737,1040432131183337622),(1738,53332153065540),(1739,495452587550908438),(1740,999917878961954963),(1741,67623992074276),(1742,14227513369),(1743,1107986125795041430),(1744,14161494171),(1745,8191327264454791602311),(1746,3763586205431351590988),(1747,968389931314897049),(1748,3542193746401240399948),(1750,69827176529999),(1751,108307734142983),(1752,4095641104608263618604),(1753,270245118056177705),(1754,105565801316527),(1755,17046183991),(1756,27204041017110589860069415),(1757,234200376306352132),(1758,1783478785128718412),(1760,123709488038041),(1761,9076870067985173766183),(1762,378315564046663684),(1763,117661570228361),(1764,454892702644117512),(1766,463926292795285545),(1767,463901001410486280),(1768,139100503318697),(1769,3210111816827383365636),(1771,3210048751038498021398),(1772,391851654179504153),(1773,549493036447842323),(1774,35736879677465),(1775,51682885427219),(1776,140204712976609),(1778,972878685320454291),(1779,27203708975700767997501446),(1780,65289927187904618030112904),(1781,27203708948694015183831046),(1782,626466576952114653469305274521),(1784,454899300049502253),(1785,100616656699545),(1786,138000991568022),(1787,1107986675685302438),(1788,1315079681447624741),(1789,55531914371117),(1790,968375085693083784),(1791,118209849516198),(1792,463926292661051433),(1793,216195324652478471),(1794,161082346160172),(1795,68726725238869),(1796,968375087236694169),(1797,999917878962077849),(1798,1112492474403037348),(1799,26391030824985),(1800,3689794720588882346055),(1801,126457663250599),(1802,60477233561645),(1803,83569393803297),(1804,14610393313013899149353),(1805,77379554481078466382405785),(1806,563006585048571945),(1807,69827377856572),(1809,69825498677335),(1811,7969714099905612619909),(1812,126457663250575),(1813,2089231806845364757556692634509316),(1814,224854490431537),(1815,563003286044237904),(1816,6789217039383924580437),(1817,27203708975707365537005572),(1818,77380587521268441148989600),(1819,572024229798355023),(1820,30226244885681618611650564),(1821,309515537338333352333466976260),(1822,68726255476821),(1823,454899299512557576),(1824,53331481591816),(1825,454917444944371744),(1826,1824010629938421776),(1827,29017540436006924584230928),(1828,69824357720112),(1829,43985028849689),(1830,26391433519112),(1831,143617668984422448746939432964),(1832,1153060608063275196),(1833,68726725271643),(1834,247607655078599311672366743558),(1835,1837537373954228256),(1836,68726724976693),(1838,1107986125795172502),(1839,60478508638253),(1840,7382630445),(1841,47834124582919),(1842,391843405828792327),(1843,30829748429675369062522886),(1844,423386199231766535),(1845,68727664918605),(1847,6375989316),(1848,13221224527),(1849,1153061707440578735),(1850,1013431976379195575),(1851,28412966872744668191309828),(1853,117112150016204),(1854,10847144912193109417993),(1855,68010268698602297288294545),(1856,139103053717710),(1857,121504558489687),(1858,77380587498735597725679761),(1859,1035923583082487951),(1860,69825901346854),(1861,1040433780786299047),(1862,240189082819664412155060797484),(1863,5369102383),(1865,56630687752199),(1866,6913015855),(1867,13221568582),(1868,43984559145005),(1869,77380661434348274131263681),(1870,1787975784867184646),(1872,6375989296),(1873,5192923331760871782607764018700329),(1874,1736791),(1875,38085775490320789081276492),(1876,140204712927415),(1877,37936372719621),(1880,1148557009711014110),(1881,1031423831544316038),(1882,123616465476733266517180420),(1883,999912927468372113),(1884,1013423726350483601),(1885,7637744768021169315976),(1886,391858250309730311),(1887,801732003204415542),(1889,9335083949870810767524),(1890,441403896880578610),(1891,572025877991931983),(1892,5369077797),(1893,314470019165160151068438806572),(1894,120960776315059),(1896,68725584339004),(1897,1153027620096704561),(1899,9334917261701163778102),(1900,139103322218580),(1901,572010484829003801),(1902,88859811120683203371794438),(1904,139105066926284),(1905,1013428675696468121),(1906,35736879661064),(1907,9335065894784531349528),(1908,1153061709118423223),(1910,1819524072808554528),(1912,62871669742819887916654734),(1914,1040432131183337607),(1915,722987208006830026910370938884),(1916,1148557008100139191),(1917,869295344537772182),(1918,1107988324952621206),(1921,463922444504588329),(1922,6789226060328819548254),(1923,574473998380395573308752715798),(1924,74357498236005667501957255),(1925,3221561349),(1926,59378997141545),(1927,7305658334849832984711),(1930,7248404551),(1931,56631157776435),(1932,67707742059752017695547542),(1933,423386197420032007),(1934,5192923327529889708911492072898728),(1935,1013429776953229516),(1936,12885942327),(1937,53331011903495),(1939,9335083949869669654692),(1940,7305658333200229924999),(1942,9076838540037728886919),(1943,13429788191944442880044),(1944,1783494178157273166),(1945,243207575561093124),(1946,887268506998317097),(1947,119860794851527),(1949,1130524467246309572),(1951,77380587498746593177673829),(1952,30239724216356),(1953,77380661294669605875671081),(1954,1157564200911634496),(1955,1157565308946088000),(1957,8486186881529672294424),(1958,2068941968090061800866585428148228),(1959,10773389486384832880644),(1961,88859811120687052333850660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb41d980170d2d 0x7ac34bc38b1d26 0x11bc3c3839f029a 0x71c28d84690ac6) (w 0x13b4272810f0136 0x7ae0f883390a42 0x1f1a1cfc60d0b39 0x7ae0f884ed03d6)) (q (w 0x2d244b780f71431 0x26c0e3864310f2 0xce40a281f109ca 0x26c38d863703d6) (w 0x13b43e381eb0672 0xb5c3da41eb83e2 0xce61c588a283e3 0x1ee4343879b0f86))) (q (q (w 0x11be0f582950166 0x158e2f683d31559 0x1b1e06580c50d49 0x1ee4376c75d0f69) (w 0x1c1c00d8cce8e37 0x361c0d6805d0dca 0x6b601c838b070a 0x11be04d846f0e35)) (q (w 0x19761c5865d0ed5 0x340a38dc1eb0f35 0x14a429384730886 0x1d64213865c8eb3) (w 0x39946c386950e7e 0xad406580c50652 0x190c38d80e30232 0x9ec04d81c70006)))) (q (q (q (w 0x7ac2378e1708de 0x4c6ef8adc8cbb 0x171c2bf83ba8eb3 0x158e2b1852a8777) (w 0x353423a83bb084e 0x13ac2738add088a 0x3994009875909ca 0x190c38d80e30232)) (q (w 0x385c32e86370006 0x6b21ddc1eb08de 0x11dc23982310886 0x26c0e38c931bbe) (w 0xeec3a4871b01c6 0xb245c888d8835b 0x16021ddc61f050e 0x288a235c5fd08d6))) (q (q (w 0x1eda237c7b9059a 0xbac2934581835a 0x26c0e381ad0a52 0x374a175c6430006) (w 0x11cc23b80130066 0xbac3e1465d8232 0x158a3acc1eb0166 0x3ad22b1c4e709d6)) (q (w 0x158a3aec0cb018a 0x11ac3ae84e714ee 0x139463d87b688d7 0x1d6423585c70c6e) (w 0x190c00181ad0e36 0x1f0c3da87590e92 0xa8a235c1eb0166 0x158e16482870776))))) (q (q (q (q (w 0x16023a4cdd10ff9 0x1d2404d846b0ac6 0x6b404d82eb09da 0x5c2b241ad88d6) (w 0x12cc3e142eb802a 0xa54001865d01b2 0x11ac2c081ad0e36 0x2f84259465d8136)) (q (w 0x197427685631066 0x11ac04d8581147e 0x11bc04d41ad835a 0x1c6c0d6814b028a) (w 0x282c3e3446b8b02 0x26c23587b9059a 0x160438d81ad0296 0x1f1c0a2846e88d7))) (q (q (w 0x11ac3e1446f89da 0x7ac04d80b308de 0x160438d81ad0296 0x7ac5658c8e83d7) (w 0x1c6c0d6814b0b02 0x213430c409b8136 0x186c6a783170512 0x37343d541ad8c6e)) (q (w 0x7ae3ce87a10f5a 0x1eda235c32b0f95 0xe2c34e446f8656 0x158e04d87be8967) (w 0xe2c0338b5d08c9 0xdb4193819e8b03 0x12cc3e089c71c7e 0x1f3232ec0671a52)))) (q (q (q (w 0x17c586471b82c2 0x35340e88329064a 0x1f6a3a4c1a31b9e 0x26c3ea817713be) (w 0x139450947598d16 0x124c20385430fb6 0x135c04d81671c36 0x24d23aec7590d16)) (q (w 0x1a2c3b5c6431146 0x105c55e8f1c8f0f 0x1c6c426c5450a96 0x284c2e484e51a62) (w 0x1d743ce87870fb6 0x1f341c5868b0eb2 0x158c26b85a30fae 0x1ec44ef87aa8e37))) (q (q (w 0x1d7604d817707b6 0x1f7c4ef88af1015 0x29e42a24787900a 0x1f1c50989df09ca) (w 0x1d7459184170856 0x26c1c5878702ee 0x1c6c2b187c309ae 0xd8421d8c7c82ef)) (q (w 0x105c27283ad106e 0x59c24985490a86 0x101a3aec38b09ae 0x2132203c09b1d36) (w 0x17242728d3110c2 0x135c04d87c71426 0x261c69e4787880e 0x161c2a581a5077a)))))) (q (q (q (q (q (w 0xd841e483ff1a62 0xe2c2598d291646 0x1f1c3ebc5c91af6 0x1aca3c3c4070f0e) (w 0x135c359cc7f0b76 0x284c2728c08909b 0x124c426880b10af 0x1f5c76b486189ae)) (q (w 0x1e1c43087a30d76 0x168c0bb87c30136 0x34f20bbc71b0ac6 0x15044ab8417119e) (w 0x1f5c3d1849302b6 0x277c69888050a96 0x17241c58a1309ca 0x5dc3458f45100e))) (q (q (w 0x135c2d1809b0e36 0x25f43fb41778ac6 0x7ac3ac86bb0ffa 0x169c43689c3058e) (w 0x183c607831b17ee 0x308c2b184d718b2 0x158c0bb84d70636 0x135c79f882a8e37)) (q (w 0xc6c38d8c230ac6 0x1c6e0bb856309ae 0x34cc4058c870fdd 0x29023acc9df1b9a) (w 0x1e1e31b8ee909fa 0x139443cc15f0a89 0x1e2c3c3880b1426 0x2c8c3f784170856)))) (q (q (q (w 0x201443087a30d76 0x1f34403838b0eb2 0x1c6e2b184d70e36 0xb2c30485810f45) (w 0x3640cc82bb058a 0x1fbc14389830b0e 0x201c2e4838b142a 0x1c6c3458f450f9a)) (q (w 0x158c26b809b02ee 0x1e7445187ca82ef 0x1f6c2e387e71752 0x1f541c589df1a66) (w 0x1c6e249877e8b03 0x277c2e38ba90f61 0x7ae3d581eb1e96 0x197632e86bb1649))) (q (q (w 0x26c2c0871b03d6 0x1f6a0f5c1770ac6 0x1e74249884d10ae 0x56c71a458189ae) (w 0x3b823acc49309ae 0x12bc2a48ea318aa 0x8046c2454989ae 0x6fc5028c671af6)) (q (w 0x1d2477385c907fe 0x16043ac879f04be 0x6fe2aa84d70c86 0x17244c1833b0b0d) (w 0x1dac3ed846b0677 0x5cc71c446b8716 0x25fc0eb8b09034a 0x2c8c1e4825f0fae))))) (q (q (q (q (w 0x11ac35d80670966 0xc321838b1a52 0xb842aa85a30136 0x7ac0df833d021e) (w 0x98a0dfc56302ee 0x24427280d90276 0x276409b89cd140a 0x169c1bd800f106e)) (q (w 0x112c3ed831711b2 0x21545d6843b089a 0x124c607884d188e 0x1522048c4d70f3a) (w 0x124c62382fb1192 0x171c612413b84be 0x1ec463f85a70bde 0x232209dc25f0276))) (q (q (w 0x105c3b28545041e 0x319c6bd84e5079a 0x17241ff8a13140a 0x190c048825f0276) (w 0x2a32048c55509ae 0x3640af893713ea 0x260c27287850a96 0x17245098c611a62)) (q (w 0xe2c26b876b0fb6 0x11ae5f4872684c7 0x28140eb8d7b1a69 0x2c9412f841b0b92) (w 0x19c2598b230792 0xe2c04882630d76 0x6fc2aa809b0c86 0x5dc2b185a303d6)))) (q (q (q (w 0x1f5446087da8123 0x23cc1b08bac837f 0x1ec441787ed0926 0x105c249854083d7) (w 0x319c3d584e502b6 0x7ac2e489df1426 0xe2c0df865d09ae 0x24434281770136)) (q (w 0x19743d841eb8ac6 0x20bc6e687fd1bda 0x6fc0bb81eb0136 0x158c04886850716) (w 0x83470787aa84c7 0x1fdc1e687651bda 0xffc5028c671af6 0x98c19585c913be))) (q (q (w 0x190c1c581bf04be 0x158c048868502ee 0xf3438341bf83d6 0x96c3728a050be6) (w 0xcb41958d8f0356 0x161c6bd8035064e 0x1f6c1ff85c91306 0x320c41b41eb8716)) (q (w 0x1e642fe841702ca 0x98e6308d3118ce 0xd842b8861318f9 0x152678683ad0b4e) (w 0x110c2228af51bcd 0x20dc42289310bfa 0x1e640b2854109ca 0x152420b84210856))))))) (q (q (q (q (q (q (w 0x135c24982630b96 0x7471c42638716 0x25fc0eb8421034a 0x34a403384b31646) (w 0x98c3d845498716 0x1554001825f0a92 0x1b54107821c84c7 0x319c1e683bd0eca)) (q (w 0x28142a48c611af6 0x98c12f83ff0b92 0x26c001864303d6 0x2440df85550d0a) (w 0x1f0c0bb85630b46 0x169c1b08a2a8123 0x1f9a0bbcf0d1c96 0x1a2c1ed41bf8d0a))) (q (q (w 0x87642687a283d7 0x1a2c3dc4263880e 0x101e08382c487b7 0x7ae2b181eb0f71) (w 0x1ec42a4c5c91e95 0x1eac3d1868b107a 0x24404d856303d6 0x169c3f48b0483d7)) (q (w 0x1a2c3e384d718fe 0x34cc33988448b03 0x15a22c0c0e30b02 0x1a2c41e858113be) (w 0x160604d810f0ac6 0x357c3fb80e31305 0x160441785c90716 0x26c2b1868b107a)))) (q (q (q (w 0x1ee40f58091021e 0x110c6a48d4683d7 0x1606159884513b2 0x1bcc35086cb1715) (w 0x271a32ec32505ce 0x26c19589d30b02 0xcac417458183d6 0x7ac2b18581037e)) (q (w 0x1b5619587b08b03 0x142c33f85c71e95 0x1eac19587b10d0a 0x16060f585630b02) (w 0x1ff416884930c89 0x16042b18091037e 0x250c1dd8db48e93 0x1ec4342861f10d6))) (q (q (w 0xcf404887490f42 0x16042b184d703d6 0xeee1018a0483d7 0x124c4ef8ee30fed) (w 0x1d242a487aa8e93 0x158c048858103d6 0x1f1c342833883d7 0x2c920f5c1eb0ac6)) (q (w 0x7ae0f585498136 0x7ae0f589df0f81 0x8741a8ce9b06a1 0x64356421d8136) (w 0x1aca2c0c27b0536 0x1602356c4d70d0a 0x135c001886b05f6 0x187c6c6867c8b03))))) (q (q (q (q (w 0x1a142dd86ad0f42 0x1f1c2c0863718fe 0x161a2c0c1eb0ac6 0x1724359c9830566) (w 0x3640cc8cfe8e93 0xe2c2e489830b0e 0x1d643a487f48eb3 0x24404d88030716)) (q (w 0xe2c3a447598b02 0x1d723b5c5810e93 0x6646f9475d8d16 0x1d743f785c90b0e) (w 0x1e8a3aec0910716 0x1dac43d875d05e2 0x2443ac8581038e 0x1c1c2d98a0485e3))) (q (q (w 0x6ac6c786e504b6 0xffc4c18587006a 0xc9c2e48d7b0716 0xbc42d9c32b065a) (w 0xbc62c08091038e 0x1a0c007823d094d 0xf14232851106f6 0x20a211ec88d1d02)) (q (w 0x185c11e84a78656 0xa94354860b0c22 0x279c761880301d2 0x165c0c5813505ae) (w 0xbc42aa87a90fca 0x3a604d809103d6 0x26c7a2821d1889 0xbc40748749043b)))) (q (q (q (w 0x1f7a11ec09103d6 0x1394625865f0eaa 0x71c10e8a13047a 0x3a424984d705e2) (w 0x332a10ec09103d6 0x1fb450e818b05ae 0x87435685b30926 0x7ac07482f1038e)) (q (w 0x1a2c150421d8122 0x105c43c8a1a847b 0x142c33f85c70bda 0x1ec463f86850b4e) (w 0x1e82150c32b09ae 0x8f43d182a11922 0x3a426b821d0f3e 0x3a60f5809105e2))) (q (q (w 0x3b5a0f5c8a30f8d 0x87604d8f4506a2 0x7ac10e85691015 0x7ae2b1809b1e8a) (w 0x38c42286731305 0x1741d9421d8716 0x1c1c150c6990842 0x161c11881ab0dca)) (q (w 0x17241ff8ccd1af6 0xe2c69481eb043a 0x6ae04880e9038e 0x1d2a0f5c27d1ca9) (w 0xfec27b8d470542 0x2fec4c184770886 0x34a41c580e31d26 0x16cc04d8b250543)))))) (q (q (q (q (q (w 0x3a40d58091038e 0x103c09f40918f86 0x4dc0cc859d0826 0x18541458289056a) (w 0xa9a074c60b04f2 0x169c30b83611686 0x6ae333846108ce 0x77216bc5e908ed)) (q (w 0x244059809b037e 0x276c09341bf8ac6 0x56c2088a4510be 0x2442d289bf0f16) (w 0x2eb41b086130c12 0x183c62c87cd0926 0x158c0df84d7181e 0x4e423f8c3a85e3))) (q (q (w 0x234208813f148a 0xc5c46c87991b42 0x20bc0ad81ab137e 0x182404884690fb6) (w 0x135c60786130c1e 0x16942498bad06c2 0x158c0df871b0d0a 0x4e2178c2f10656)) (q (w 0x3684046841110be 0xc5c46c878902b6 0x1f2c3fb81ab137e 0x37b4048846905e2) (w 0x303c309860f0c12 0x6fc5d6836109ae 0xa9a0d5c5630926 0x1e6a178c66714be)))) (q (q (q (w 0x2f846c943518356 0x87c3078a3a8823 0xc6c58b8c590cd2 0x6fc3dc84d70d16) (w 0x31dc442447f8ac6 0xcac6f087c68ad3 0x11fc2b185818122 0x1ec4342813a8b2f)) (q (w 0x28e42788cf08277 0x41c080800f0022 0xd1c6c9832701b2 0x97c14382fb11b2) (w 0x2c543078a4a8b67 0xffc04885b30cca 0x75c0278a0e8bd3 0x2b540b58a311712))) (q (q (w 0x17a429d853d0b66 0x1e8412f813b07fe 0x135c048879d0f56 0xcf42b181ab037e) (w 0x15222d9c59708fe 0x19cc51c45498b2e 0x364c19380d91d96 0xffc46c805b0452)) (q (w 0x19c3e08e3f04be 0x3b9202dc7b7050e 0x2b540b585e980ce 0x16cc2a487b300b6) (w 0x6ac0df80910b2e 0x1e720d5c47f067a 0xf84333413b8276 0x183c30b805b05e2))))) (q (q (q (q (w 0x135c50e8bad0f66 0x152419581ab037e 0x2442b1847f06a2 0x6ae0e0840680b7) (w 0xbc616486231bed 0xc7c18b891b0f6e 0xd4464787b686a3 0x16c0df80910b2e)) (q (w 0x6fe0dc82f080b7 0xa9a178c0af1b89 0x98a1a8c6670ade 0x2cc0ee810f1e8e) (w 0x98e02d80910136 0x135c56583db1845 0x98e02d856304c6 0x7721edc37b0aed))) (q (q (w 0x24404d80b30d5a 0x3cb446c41dd80b6 0xdec4e68351001e 0x183c30b844d0896) (w 0x124c6078bad0c12 0x98a1a8c4d70aa2 0x4fa203c5630b02 0x28e423284e51b42)) (q (w 0x41c007801106f6 0x2346c980d90202 0xa1c1a38145064e 0x1e8412f83ff0c46) (w 0x1ecc2a884690276 0x158c26b81dd06a2 0x236131809100b6 0x5dc0a280190ad1)))) (q (q (q (w 0xa7c06c834703ae 0x27146c9825f07fe 0x19c3db8287164a 0x135c04d87b3011a) (w 0xbec203809100b6 0x98c0ee88d9062e 0x64c1ed408d8ac6 0x1f2c14384108137)) (q (w 0x5de77a800e8277 0x1edc311828712b6 0x23432d86550136 0x158c0ee855111b2) (w 0x236203809100b6 0x2f844ad8b3d001d 0x188c14381ff0c76 0x16c2a887cb0276))) (q (q (w 0x2b40bb413b8122 0x8a473e86e50d32 0x24820bbc7a10af6 0x18ec33385a70ad6) (w 0x15c0cc817703fe 0xa1c0eb81d100be 0x15443d0825f0c46 0x4ec0b584d70122)) (q (w 0x77402d818f0326 0x63c0c9813b0bd2 0x101c0468ad502d6 0x98c19e81dd06a2) (w 0x236048805b0ac6 0x1ee209dc1dd0ac5 0x23409d84d7047a 0x1eda0bbc05b0ac6)))))))) (q (q (q (q (q (q (q (w 0x6b40bb8c911b6e 0x4ec0c585570ae6 0x1544046859f01a6 0x241202dc09100b6) (w 0x5343c1408d829a 0x34e20585e08123 0x37d424582410b22 0x187c33e867f0c1e)) (q (w 0x5de1b488e48277 0x193a0d6ce130575 0x123424041dd8986 0x53412e423d8892) (w 0x98e2288bb684bb 0x1a6a1a8c4490935 0x66c72743db8196 0x1a6c7988dc4880f))) (q (q (w 0x13fc26785408823 0x15262848e7e88ff 0x17ba2abc0ff0589 0x101c56745638b52) (w 0x15a613d80c50196 0xc2b7c05b0f75 0xf041e184348b03 0x134429f854302be)) (q (w 0x1ffc02d8800886b 0x4645ba83b28b2f 0x17a62b787bc8b67 0x10d42f4848d0f75) (w 0x195600187bc8bd3 0x197e001810b0f79 0x1f8a025c04b0589 0x3ba2354c7e10006)))) (q (q (q (w 0x18c3c646ad89fa 0x17a627f85e88e37 0x75a3a4cd110f79 0x5d403389530456) (w 0x15bc3a487ba8457 0x15bc57f82848adf 0x1544745859c8adf 0x15bc0b38bae8e97)) (q (w 0x1204309859c8adf 0x3cdc70547558c42 0x13440b3868b0a8e 0xf123acc49109b2) (w 0x134426c87590a02 0x1d6428285428eb3 0x1d66345849102ce 0x10d23aec5011855))) (q (q (w 0xe5c64e443589f6 0x16a4561476b8bb2 0x4c08c477f8b62 0x6a41c98dd88f0b) (w 0xc1c17f8d7c8727 0x18742818eb08f0f 0x199c31b86908f3f 0xc5464647b18cd2)) (q (w 0x7f413b43158c76 0xc246d947d583f6 0x1f6e30b8c308faf 0xc8a3efc93f1ced) (w 0xabc23941338266 0x1dec37984a10e66 0x263419785cf046e 0xabe2d8862910fe))))) (q (q (q (q (w 0xabc279849f1941 0xef2157c5b107a6 0x41406147e1897a 0x1202061c451051e) (w 0x1fc23f1c60b0c2e 0x20023f3c7f30006 0x1fb62cb87e98006 0x16e241ec42b0af1)) (q (w 0x29f2426c6f90ece 0x13b450944238846 0x18b4315877a90ab 0x110c278883690af) (w 0xc02d880e90c3 0x2bdc10381d090d7 0x12442a3487982e2 0x110c24f8470910b))) (q (q (w 0x19c61e786709147 0x22be2d485eb0d5d 0x13d2464c3d31b51 0x97c2b144f590d2) (w 0x119c25c865290d3 0x338a467c3610aba 0x50430e840d0826 0x23ce0648e9c8827)) (q (w 0x240e0d4838f0b0d 0x2212482c40d0281 0x11da442c6890a06 0x279458f491b870a) (w 0x1bec1324921822e 0xd8c2d7883a8df7 0x24d625e8b7c9263 0x274249bc6930cf5)))) (q (q (q (w 0x5844d8493f8a06 0x150e26785429297 0x2b724a9c10b1915 0x10ec22284651b5e) (w 0x110c2788e6892af 0x33c06284c90d42 0x31324bec7470196 0x22d24c3c68902c2)) (q (w 0x122a45ac49101f2 0x131c49849c38a2e 0x31c06686a09263 0x278e314895093b7) (w 0x366a3a7c75b0e9d 0x1d6e4b4830902f6 0x27aa174c36905d1 0x172469849e58426))) (q (q (w 0x110c729847093d7 0x109c273852493eb 0x21be0b3886e9407 0x2b52503c5f908e9) (w 0x64c04d82c718c6 0x1544648828713f2 0xa7c17a85769417 0x32b422682f685eb)) (q (w 0x3a842e7887e941f 0x253c02389ce9433 0x3a50ec287058e 0x1a62511c07100d6) (w 0x153474a4a2b818a 0x25564aa8a489463 0x1cc243ac87508b5 0x13142954a39870a)))))) (q (q (q (q (q (w 0x3642520c41f1477 0xa42334a4584be 0x298e12f81d094bf 0x31a253cc4eb08ed) (w 0x10244e64a7d84f6 0x11245c084870956 0x103c2404a8d8c42 0x2d4a207c6210b26)) (q (w 0x3141ed4a9780ce 0x2a7e03385b287b7 0xe5c4c94abd89ca 0x2e7c52f49938c42) (w 0x112426784609583 0x83c1038346958f 0x250602a89409597 0x101a566c5510ef1))) (q (q (w 0x3140658acf8602 0x9ec15a88dd0fae 0x1cd42088b4a95ab 0x2bde34d841b0842) (w 0x1c221e4c3c906e5 0x13ec63947098836 0x143e28789cc95ff 0x318a581c44d08c1)) (q (w 0x3cc2434b098636 0x2c561ba8c34890f 0x2e024c8c9910cf5 0x23343514a9d953a) (w 0x2c6e1408406919b 0x29ea592cc5b0a8d 0x17d259ec32f0662 0x2ec30c4b4384ae)))) (q (q (q (w 0x118423184ad151a 0x2c2a886210892 0x2e4c63283a28177 0x42c312848a951b) (w 0x17402a869a9693 0x124424986a896a7 0x112424784808d53 0x2d863128bbe96bb)) (q (w 0x2df615a86e5120d 0x2cf2420c84f1081 0x1004420484f8656 0x1c8c3574841880a) (w 0x2e2657a8b8a967b 0x251a5c5c61d19f1 0x21c778494781b2 0x19f25c8c26b02ba))) (q (q (w 0x2e2a5c9c6870c3a 0xae42454b9f8d0e 0x3a0423042b98c2e 0x24ee1b1893a974b) (w 0x106433a83f70759 0xcc1ca4ba989de 0x14921cac3ad076a 0x30625d6c4ef0832)) (q (w 0x4141604baf873a 0xf125dbc625051e 0x8242b24bbf89aa 0x218c183833297b7) (w 0x1c6443f823705ca 0x52461f47198e62 0x2fb631e867c97c3 0x310a5f7c37b163d))))) (q (q (q (q (w 0x2d4c39a4c098212 0xb6616c8f189817 0x9e01383e306f9 0x37aa1f1c0cb1455) (w 0x1f5a515c443088a 0x1e72609c9010bf6 0x124c3c087ab107a 0x11c42fe85849833)) (q (w 0x10245b7458588ee 0x88c1534b6f8742 0x1544611c18f0ae6 0xadc3534c2b850e) (w 0x8e215bc2870546 0x154417c89ff053e 0x1144226860f0016 0x4141d040bd817a))) (q (q (w 0x1de42ca82c50816 0x188c2a88287001a 0x186417b82f3056e 0xa1c2a88623017a) (w 0x7fc0808d92817b 0xa1c2a880bd1846 0xe6c6c985e2817b 0x7043bc85950092)) (q (w 0x3c2a882870c46 0xc4074239817a 0x20840018816856f 0x17741d0877885f3) (w 0xa9c46c81bd1352 0x154411c80090326 0xc5c0ff4239850e 0xde461182a70b8a)))) (q (q (q (w 0x3c0c985750ae6 0x188c2ca89a90382 0xe6e05e82870aa2 0x176c06088d90525) (w 0x334411c8d390c6e 0x3061cd82870aa2 0x7043bc80490589 0xa1c2a886230473)) (q (w 0x1712149c0bd001e 0x64c2ba857306f2 0x30ac06085510526 0x64c4a6800e8183) (w 0x154411c8293801e 0x188c06080bd050e 0x188c1ce8f088183 0x15cc18b85c48473))) (q (q (w 0x3c5978379054e 0x3acc2ba439b8aa2 0x6f461581ff0736 0x2f414386230b32) (w 0xe6e2a880c10472 0x113c30c86590b89 0x15cc1bc82a7078a 0x30ac00781930aea)) (q (w 0x8e405e82870c46 0x3041cd83970aa2 0x30622788f0817b 0x8e63ce883d0f01) (w 0xe6e007810518f1 0x2c3a227cbf50f15 0x2f42c782870c46 0x1a9e5db800e8cb3))))))) (q (q (q (q (q (q (w 0x1de614382c71931 0x1c0c5f4844308e9 0x108420d871f0e4e 0x383c591801d0792) (w 0x1ffa3cec25f0d3a 0xe0c3d2879d0ef2 0x231c16048f1901a 0x1f3c47882430596)) (q (w 0x167c14386230aaa 0xb0632c80bd0b1e 0x90c16588cb133d 0x196432a47cf850e) (w 0x1a743d342c18582 0x12466a46598fa2 0x232e1438193058a 0x15543d9879d0f35))) (q (q (w 0x163c3e783830b3e 0xb0422a8623017a 0x6bc00280d68f3b 0x1b8c35f85ef0466) (w 0x15dc38f87270b4e 0x2c8c0b5801d0792 0x97c1b0897f1c1e 0x1e743e887a70cb2)) (q (w 0x15442bd85550556 0x11541c1859f052a 0x163c31187cf0582 0x7476e40d7817a) (w 0x1b9438f83730002 0x15da0d7c7070e06 0x6bc4fa85a71196 0xd8459184210836)))) (q (q (q (w 0x200440480670d3a 0x35c3d187cd0b2e 0x15ec2aa82ab0ef2 0x1f3c1c1859f0aa2) (w 0x115431180bd0b1e 0xf941e240d78582 0xe6c5f7809b095a 0xe741cb84490c32)) (q (w 0x188c2c782c101ae 0x35e05e82870aa2 0x119426d85170c81 0x10fc25a844906ea) (w 0x32b4507848b096a 0x112430c80d7020a 0x6be3118551050e 0xa9c32b83e518c5))) (q (q (w 0xb065f781930136 0xe6e08681c118f1 0xe6c16081af001d 0x154431184490c32) (w 0xc7c15341af850e 0xa1c42842c1831e 0x8e40a387828737 0x8e432788088473)) (q (w 0x12e429b85390156 0x8e4227443f8d26 0x14ec29e80ab1832 0x19fc349843f1606) (w 0xd844e685d90a32 0x854110807b0aee 0xb2c32082fb0446 0x24cc16082a7058e))))) (q (q (q (q (w 0x283c25a839b031e 0x167c1438555195a 0x189c006800b017a 0x2e2a8862312b6) (w 0x249c03dc9fb0e95 0xb1c55189330626 0x88606b82870c46 0x1ee179807b03fd)) (q (w 0x762005c1010015 0xf0c2f142398c7e 0x18f465c443f8c82 0x3c0e0859d087e) (w 0xa9c11182f50136 0x188c0fc81fb031e 0x2c06b82870aa2 0xf045058bde85eb))) (q (q (w 0x1864005839b0c82 0xf063118551050e 0xb1421fc19317bd 0x8e41e082f3054e) (w 0xa1c30c800b01ae 0xa9a11cc6230aa2 0x1d2c17983c19d66 0xbd411c858d0382)) (q (w 0x186400580d7017a 0xb2c3118551050e 0xf1426d84648473 0x1d2c0ff85dd139a) (w 0x8e431c863b0582 0x1544143861901ae 0x1ec15142398c46 0x188c30c82391266)))) (q (q (q (w 0x1ee06b82870aa2 0xa7c1918ec30789 0x136c33342398896 0x8e421f82a6853f) (w 0xe6c0ff89fb0bba 0xa1c2a886230e96 0x1ee03d800b01ae 0x1ecc6d4841b1e19)) (q (w 0x1f14329864d0946 0xf9423384990a36 0xa9c2bb82fb0b4e 0xdd41e384550aa2) (w 0x188c0d5423980b6 0xb0611087b88357 0x6aa17ac18f196d 0x8e43de443f850e))) (q (q (w 0x3c12181930582 0x2f42cf8287087e 0x27c20d7c00b035e 0xc5c03d423981f6) (w 0x282c11082a70b7a 0x3c12181930136 0xa1c2a881af087e 0x3104320400b8016)) (q (w 0x186424d82f7096a 0x1ef422889950186 0x40400182870c46 0xb2c07882c280f7) (w 0x35c2a8862300f6 0x8e4007407b8016 0x26e14382430596 0x31e40cc897f0f35)))))) (q (q (q (q (q (w 0x197c32a825f050e 0x1eca03dc07b0136 0x1ec05e809b8b3e 0x1ee160800b0f76) (w 0x30e3d280030f4d 0x42c0d7c6550f75 0x188c6cf42218016 0x348c17a42398442)) (q (w 0x14041cd83c5063e 0x122c24d863b0a5e 0x30422889950c32 0x2c1108239035e) (w 0x1544143807b01ae 0x63c793400b8c46 0x198c29986668183 0xa1c2c682c48473))) (q (q (w 0x2f605e82210c46 0x6f40e088d90781 0x1ec06b80bd0b3a 0x2c3118551050e) (w 0x70431182c48017 0x8e414f849480f7 0x162c2af8494817b 0x16ec2a885731d86)) (q (w 0x6f631b80bc81af 0x6f4692821b1469 0x1544311839d01ae 0x122a06bc5bb0016) (w 0x18dc33180bd0cee 0x198433b813c817b 0x34942bb813707be 0xaec1708121017a)))) (q (q (q (w 0x32942ce81d91852 0x1ec30b828d01ae 0x70400585510c46 0x1ee1e285bb0c6e) (w 0x43424b8c7f0931 0xf142dd807b01f6 0x14ec5748c8a80f7 0x1efa05ec4d507d6)) (q (w 0x51458f84b90a4e 0x19dc15d82e106b6 0x1264224848b09ca 0x704311859d017a) (w 0x2c2a88577004a 0x1dc43dc4025994a 0x48415d40bd8536 0xb3c1aa40d78382))) (q (q (w 0x9e405e87b48243 0x188c06b8121058a 0x6544f280250382 0x27342bb816b1a4a) (w 0x154465283c50016 0x96007807b020e 0xb3c24b8c410935 0x48616282bb0c2e)) (q (w 0x126c17088b71881 0x70415d41bd892e 0x3184794878e8437 0x8860018cc31002) (w 0xa5c3bf8af718cd 0x242c32980190192 0x3ca43c84239860a 0xb463082390986))))) (q (q (q (q (w 0x29144134239821e 0x29143f2429f8fb2 0x1ee414f82390f92 0x171c10d81230442) (w 0x188c09081bd0b3a 0x3c0e08ca50aa2 0x3c3c3c641238016 0x6f409187ff18c2)) (q (w 0x2c08380250242 0x16742e38ca500f6 0x3c0e085510c46 0x7fc14681aa804b) (w 0x16742ed80250b7e 0xf140e085510c46 0x27342b84025801e 0x125c091c5bf0243))) (q (q (w 0xa342c585db03fe 0x1a246fa82c50cf6 0x7fa0d5c5510c46 0x2cdc4ce81871dfa) (w 0xaea0dec6230b3e 0x125c4e681bd05c2 0xe7402481ab0016 0x3c01281c1078a)) (q (w 0x3c012839d0932 0x4dc06b81388357 0x124005819503f6 0x6ac0078025008a) (w 0x37d41678936808b 0x15d42df858b0ea6 0x273424980450aee 0xf140e085510c46)))) (q (q (q (w 0x3c012804900f6 0x12415d40458356 0x1aa209cc1c101af 0x16fc2b9816b017a) (w 0x154413c828d03fe 0x4e416782c50016 0xf140e08623133a 0x11424a804900f6)) (q (w 0x3c01281ab073a 0x1a0c297867a80f7 0x125403d858b1bea 0xe740e08623008a) (w 0x11600780250092 0x167c475818710e5 0x9402481ab008a 0xe740d74025801e))) (q (q (w 0x1f6c1624045801e 0xf140e08623008a 0x960078049004a 0x1f1a022c15b08fd) (w 0x2f625c807b90ba 0x27632782e50139 0x2e9a09cc1690eb9 0x8ec05c419582c2)) (q (w 0xd5205cc7d504ee 0x30020d5c15905aa 0x187449f41bd8c02 0x86e48382b48383) (w 0x88602a89db0dbd 0x189c2fb89c90d05 0xa7e2a589b48473 0xf52160caff0861))))))))) (q (q (q (q (q (q (q (q (w 0x19c435088ef06ce 0x110c2ea89a50dee 0xcbc3398ddf106e 0x336a162c38b1d26) (w 0xbd633888ef079a 0x39ca1b3c23710fd 0x141473a439b8d12 0xf560af8eb88783)) (q (w 0x221221fc1590e39 0x18f4356444f82ce 0x125e085887c88ff 0x121a251c6250aad) (w 0x1234563448788a2 0x136e2898840895b 0x103a209c5190825 0x3dc1d3440f872e))) (q (q (w 0x14ce1c28a78874f 0x3a22abc36910e9 0x71c41e40e98786 0x162e22a89568abf) (w 0x163e3d780cf0fd5 0xd8422c8be51a55 0x3694301459d860a 0x387c10688dc8b3f)) (q (w 0x132447745bb8612 0x16fe381873f0ef6 0x193a2eac1f913ed 0x2c622eec62b093e) (w 0xaf22f1ca9300aa 0x1fa43ff4619858e 0x195e07e800e8c83 0x196630e8503186d)))) (q (q (q (w 0x2074001805b1025 0x19861fa8d448cbf 0xfce1f983f110fd 0xec233bc2311129) (w 0x150a33dc3b30792 0x176c47d44ff89fe 0x1aa60d188428a87 0x1972356c57f1105)) (q (w 0x144433e465d8652 0xf9c05345118c7a 0x289430b89ae814f 0x1ade01786b687cf) (w 0x1b7e22584cf181d 0x1b8e51280211995 0x2a7238ec2871189 0x1144500474b8a0a))) (q (q (w 0xf123aec49101e6 0x1cba257c4af13d2 0x94c5bf472f9632 0xef453b8a3a84a7) (w 0x1de672b84eb09ce 0x1e762db8dfb1c3d 0x17ca3e4c4ed06cd 0x11c204fc525013e)) (q (w 0xe9423847cf9e2a 0x1f464fa88d2874b 0x1f561b28af10769 0x119a3ecc3851655) (w 0x106429447db86ee 0x178447d86828a53 0x18a404e88ee8bc3 0xe5c2808cb4813b))))) (q (q (q (q (w 0x10ec5d586828fcb 0x1a2423f47e98c1e 0x7fc47d88e688ff 0x18f409183c48fd7) (w 0x4ee085813a8247 0x20f624585910d05 0x89a420c6370d25 0x2d4c6de4227804e)) (q (w 0x293c21384c50766 0x14941e6864a9087 0xd8c7254851898a 0x15dc0c685a290e7) (w 0x107c43948758ae2 0x21f62d88b4290e7 0x26413248839942 0x2256274877a910b))) (q (q (w 0x107620e84eb0a49 0xed2209c0f90825 0xd1432648b780ba 0x3d321a2c4210b5e) (w 0x8b430086b700ba 0x11d46938b230766 0x231607183851d42 0x86a3aac1990ea9)) (q (w 0x81c37d421b8506 0x34ea103c5ed0be6 0x38a237dc0f9120a 0x262c49348cb881a) (w 0x10cc201808e91a7 0x1ac05480a307ba 0x249c3da408f810a 0xc6e18d87b48807)))) (q (q (q (w 0x1f12473c3cf1221 0x2cd456e48eb80b6 0xc64138835a91e3 0x241630d8bec84e3) (w 0x367a0dec1bd0fb9 0x1dc16d49078c12 0x2c82488c1270252 0x249e0bf86db0652)) (q (w 0x3c6c3ef49378032 0xbce17981fe927f 0x17ca4abc427131d 0x1f6a4c5c3ad136e) (w 0x3f45d747db89aa 0x227e44f87b4931f 0x46e08e811b07cd 0x2fb21f3c2831635))) (q (q (w 0x29cc5b2499f8a1a 0x16ec4288ca09353 0xc0455949af8c52 0x26de0ba8ad4936b) (w 0x119a4aac4b912a9 0x272625c86491e6a 0x32021cfc39f0d05 0x279613d82b50462)) (q (w 0x27a630e850d18e5 0x62416c843f1799 0xb1c3da42d999de 0x27c613f8dda858f) (w 0x27de01e803b0575 0x1ed24ffc2231ad5 0x3aac0cf4a019536 0x282e72c8862833f)))))) (q (q (q (q (q (w 0x2172507c4c30f75 0xadc40c4a25983e 0x28d64358818856f 0x1e9251dc0cf1019) (w 0x1ef2142c295050a 0x32c7194a798b02 0x2a6e0628ac29527 0x23ea219c4050865)) (q (w 0xde41e241238246 0x13f627e890486f3 0x294a551cb631dd9 0x10ca4e4c1751392) (w 0x25d443143dd87ba 0x25d618386f88867 0x141408582c10a81 0x1f045ff87b894a7))) (q (q (w 0x2b565858da8958f 0x1ed24aac95512ed 0x16a446f40b18162 0x25de5a3886291bf) (w 0x3592574c28b054d 0x16a45774af189ce 0x39c1c6847695df 0x2bfe48480d495ef)) (q (w 0x1a82581c5171539 0x37c417380e70032 0x9ec15a8d4d0536 0x282e4b48a0a961f) (w 0x2432174c5a905d1 0x305258dc32b0652 0x195c5c04b218bb2 0x2b3e1848ace8caf)))) (q (q (q (w 0x195e32b80f31701 0x237a54ac0f91529 0x233e2d48925119e 0x55c5e48bc515f1) (w 0x4fe043813e95f3 0x2a405282170101 0x2ecc4d089b88103 0x144c33c40a586d2)) (q (w 0x139c71742178bb2 0x19e62e7877a8a27 0x4624d0ce8110cd 0x15a4379471b8e36) (w 0x1bc638186f08ad3 0x19be184866f0c99 0x15a613d87d70ad1 0x33a2531c1a314c5))) (q (q (w 0x273422f4b2b864a 0x16a42d786ae88bf 0x2d1e07c8c1a966f 0x3a3a1a8c3510905) (w 0xa8c3da4b7f845a 0x146628c8eb68547 0x16fa5c0cda913c5 0xcbc73584f30662)) (q (w 0x2e9e3148d7b10fe 0x2eae2e8822d0be5 0x27c25d7c5dd09ed 0x34a46054bb78c5a) (w 0x14a62758528978b 0x2a325e4c1571c4d 0x1ed21e1c3c30a1a 0x12f4293428b8516))))) (q (q (q (q (w 0x1f6e24987da951b 0xc0413e8ad11535 0x1ed25efc62912d2 0x80c6cd42d585aa) (w 0xc0c5658347172e 0x2fb6213887c97cb 0xed2600c8630b7e 0x11d2605c8e70842)) (q (w 0x19dc515859f016e 0x158c1d483ab0d36 0x8b45d58e191cd6 0x15c1ff86290ba2) (w 0x1cdc4f843ab80be 0x3c3453d86f90ed2 0x39ac21085c91686 0x3864600869b11ce))) (q (q (w 0x18a41d5877b1c3e 0xeae02f805707fe 0x180c78685a90e65 0x1b2c38b80b70666) (w 0x1bdc37981f70d42 0xd9c23983a910fa 0x110c27884711426 0x17c02b86290756)) (q (w 0x7de44587b4816f 0xcce227868909b5 0x1ed20c1c1830f69 0xb0c3da42a5854a) (w 0xc4e18987b48587 0x1ed218cc3190f69 0xaa43da42a7854e 0xb4e16987b48553)))) (q (q (q (w 0x1ed20c4c1890f69 0xb2c3da42c98592 0xa1e14387b48597 0x1ed214ec29d0f69) (w 0xc5c3da42898512 0x62e0c587b4862f 0x1ed20c7c18f0f69 0xa5417041938326)) (q (w 0xb7614a82dc85c3 0x1ed216dc29505b5 0x24643da431f863e 0x2fe14a80be8757) (w 0x1ed226dc94f0f69 0x28a43da471793aa 0x222e49987b48ed3 0x1ed246cc8d90f69))) (q (q (w 0x27e43da491993fa 0x253e4f387b49267 0x1ed2450c8a10f69 0x2cec3da47778eee) (w 0x21b643687b493ab 0x1ed24f3cafd0f69 0x2b8c3da49f1962e 0x27f65bd87b493f3)) (q (w 0x1ed2509cb710f69 0x30143da4a299706 0x2b8e60187b49457 0x1ed21fec3fd0f69) (w 0x32b43da4afd98a6 0x2cee64887b4962f 0x1ed25a1cc850f69 0x2de43da4135826a))))))) (q (q (q (q (q (q (w 0x2de66b887b496e3 0x1ed25bdcbd50f69 0x38343da4a3f947e 0x2f566cf87b49707) (w 0x1ed2121c2430f69 0x39743da4c019c62 0x194632887b49807 0x1ed2602cd430f69)) (q (w 0x1b743da42118422 0x305614a8d188dbb 0x1ed237ac6f50f69 0x73c3da49c19382) (w 0x6760ce87b4839f 0x1ed2470c8e10f69 0x19b43da488f911e 0xdbe1b787b48cdb))) (q (q (w 0x1ed2536ca6d0f69 0x6fc3da483f907e 0x3a607487b4837f 0x2ca60ccced0f69) (w 0x33bc3da40b3852a 0x2c2658487b49837 0x1ed244bc8970f69 0x6543da4a1d943a)) (q (w 0x6ae0d587b4832b 0x1ed22c7c2950b1d 0x3043da42938526 0x2e00587b48183) (w 0x1ed230cc6190f69 0x2dcc3da471d8e3a 0x307e66587b496e7 0x1ed2371c6e30f69)))) (q (q (q (w 0xb643da424b8496 0x234e46987b485b3 0x1ed2138c2710f69 0xa544884907920e) (w 0x244657487b4852b 0x1ed208dc11b0f69 0x26143da4a5d94ba 0x29605287b4930b)) (q (w 0x282a3dac26103ad 0x16a46d68e07087a 0x19841d94ae98c52 0x27bc3c74c2387e6) (w 0x7546e183b29853 0x1dee2ee877a9857 0x2c9628386891649 0x36b42f78e5314b5))) (q (q (w 0x18a4735887f1c3e 0x12be34584ae94b7 0x186c34188410cfd 0x30be17d88de9083) (w 0x381c6068aeb10c5 0x112422f4aeb8b52 0x2e44201445f891a 0x11941f285769723)) (q (w 0xa761ba8617053a 0x25d25a7c61d169d 0x114c350497585fe 0x38147a74c35880e) (w 0x296a61dc5a90b62 0x3c1c23b4c3f8b52 0x2e9a621c6731926 0x3a944064ba799ca))))) (q (q (q (q (w 0x1f9c2b78596988b 0x311e234886b00b6 0x209c40f83c10ff5 0xf042cb4c4b902a) (w 0x1fca2cbc56f0ffe 0x1efc2cb87f11a22 0x311c3e245979896 0x25fc3d045978b2e)) (q (w 0x6bc2b787590f96 0x7ec48a47cb88aa 0x1ea43c882cf17e6 0x42c0ea806700ca) (w 0x1fd43e98a210c4a 0x1f2e00187cb1032 0x245413686c506a9 0x2884312810b059a))) (q (q (w 0x1e22362c8190fea 0x28841ad827318be 0x1b142b7868b1112 0x165c3e280030f96) (w 0x1504248830e8d8b 0x10ac3c583d51a76 0x200c28285f3082e 0x190408586251806)) (q (w 0xc3e3f784550f8a 0x300c187815b1625 0x190408586251006 0x294a187c7ef08aa) (w 0x56c45a84910df6 0x19c03287a30f16 0x141418787cd03aa 0x1f1432086251006)))) (q (q (q (w 0x165c36287ef08aa 0xcc41168231046e 0x552187c229065a 0x21ba2cbc69b0da2) (w 0xf66281844f07b2 0x1d9a227c0f90915 0x14c0eb46c58e1e 0x1bee46384da80a7)) (q (w 0x2d5a387cbab1129 0x16744954767889a 0x16a464b459d860a 0x193c65d86530c5a) (w 0x1f361268e8e8f97 0x1f4e5b9866d1321 0x2061df842f0101 0x6442bb82250055))) (q (q (w 0x64602d87bc8057 0x12a112c24d1095 0x1ab41d7404b8092 0x13b40718d5b11fe) (w 0x1ab64288718875f 0x2e441358087014d 0x2772053c15d0806 0x2b944ea426b89da)) (q (w 0xe444c084708e33 0x233a238c4eb0b96 0xcc352484b85f6 0x9664ba825890df) (w 0x17ba444c4e91519 0xc0c12d829b041a 0x218c6068b4a912b 0x96c313855891ff)))))) (q (q (q (q (q (w 0x17b22acc9010b62 0x106c2f64915884e 0x26462488b609303 0x28861b1841f0759) (w 0xfc61f88e5f1d41 0x294e2b88b2f0ae5 0x122a546c193054d 0x2cbe3128451020a)) (q (w 0x1064292824f1d41 0x5fc36b869f0e06 0x18ac316890b1276 0xc142aa81dd0bf2) (w 0x17ec65d4b4b81a2 0xc140ee8b4b16c3 0xcc0688ade9697 0x288452b83950882))) (q (q (w 0x288621383631276 0xc146958aed1255 0x36b4575492b8986 0x18a4480891306e2) (w 0x109c38443718b52 0x39bc04680688e13 0x23cc34c87350d56 0xd3c06786ab8192)) (q (w 0x109c1d680330b56 0xeb401986aa8b57 0x109c1a78a570982 0x17dc5de86668d57) (w 0x83c5ed4adf8c4e 0x2e4614c855695db 0x2ed25dec3831169 0x6ba1f7c3b507de)))) (q (q (q (w 0x36741424bb58eb2 0x16c3a44285976a 0x19a2142c2850e93 0x6521dcc4d90772) (w 0x1e325dac28505aa 0x15140b5842f00c2 0xc6c1dc83c513e2 0x141476c868b0bd2)) (q (w 0x1ecc0338119028a 0x5a438d4bdb8f4a 0x1e945ed88e1028a 0x1c6e1428c45176a) (w 0x10ac0308aaf1021 0x1e3450b855f137e 0xee43d983c507aa 0x58428285e911c2))) (q (q (w 0x1e94622871b01b2 0x2ed4142831b0d16 0x91c02d8c2880c3 0x12bc246835b1d0a) (w 0x18e418d8bf70b4e 0x58434584d707fa 0x12ba26bc061050a 0x10d4142831b02c2)) (q (w 0x62415444af8d16 0x64c3e045e985a6 0x1eaa38dc2a7156a 0x26fe1da855f06d2) (w 0x3c468871b0f02 0x1ecc3f184830206 0x30e447084170802 0xa1418d81611296))))) (q (q (q (q (w 0x4e42808bb509ae 0x12bc26c8435078a 0x286c4df41398d16 0x238221ac8d10f02) (w 0x1052257c28502c2 0x22c0ff471b8b8e 0x30200fc3bf003e 0x29bc00f818f044e)) (q (w 0xc6c331860d0c76 0x30661a86f68117 0x3043e081710aad 0x1f1c7858331065e) (w 0xd6c123873d0882 0xa1418d868b0f3e 0x12e426b84af0f66 0x1052113c1390a6a))) (q (q (w 0x22c23d85a714ca 0xd6c05c808907aa 0x12bc298852d09a2 0x115409c8535044e) (w 0xa14345831b09ae 0x68422940b98402 0x1106063879a882b 0xb8c2de8a6f003d)) (q (w 0x74446884070116 0x105434a401f83ae 0x2e400f81810dae 0x14c429a84550d16) (w 0x110411385550272 0x135c14284af0f66 0x4e429a8ed3176a 0x7e142868b0636)))) (q (q (q (w 0x2ed400f80cd0f35 0x136426883c509ae 0x14140b083b8803f 0xff431c831b078a) (w 0x22e3458285003e 0x2e610f83bf0b85 0x10d42c98a970f85 0x151421784050802)) (q (w 0x5ac05c856b02c2 0x39443348bb513e2 0x7c1fe86050636 0x1ecc26b868b050a) (w 0x19540458501095e 0x2bc453401f89ae 0x2762002c27b000a 0x1974159808b888a))) (q (q (w 0x297c46389068173 0x199209cc24b181e 0x15e2113c663066a 0xcb46be4285838e) (w 0x17244ee8e6b064e 0xfe219ac6291202 0xee61f985d309e6 0x193a1fcc3051765)) (q (w 0x73c3d943fd9292 0xeb4009886e839f 0x23ec04f4013876a 0x105623e8c8a880b) (w 0x36e06d80df0d29 0x10d619885bb1989 0x1f12220cb770fe1 0x27842cc447b941e)))))))) (q (q (q (q (q (q (q (w 0xc3c7447d8b2a 0x15bc3f944af8f1a 0x10ac12444d1803e 0x135e2478b468493) (w 0xc6c27044d985aa 0x35d45f184ab111e 0x2f4c0958167007e 0xf7c24782d501fa)) (q (w 0x1eca1efcc711466 0x12445a341ef83de 0x13863de82d50f7e 0x2ac2296c31b0545) (w 0x14c618d886d07ca 0x2d1a0c5c18b0f65 0x283c03d453585aa 0x151616a871705f6))) (q (q (w 0x1f1c50782471449 0x56429a848f05aa 0x3cc2288a608a6b 0x247400785250706) (w 0x13c0358071084e 0x9843c140718c3a 0x31c423d407180e2 0x14d432180710972)) (q (w 0x1c627087bd0f66 0x18b41068f0b080d 0xbec507864f0ca6 0x5ac05684d91836) (w 0x145c31a8a1089b3 0x2dcc2018a330a8a 0xb5438b80230cda 0x1ea29ac0f902b2)))) (q (q (q (w 0x306c24582fb0a2e 0x3e416a866d183e 0x1e41ef803f141e 0x136400745458a6a) (w 0x5ac29a854500d6 0x1ef403881d703aa 0x1ae3d9804f09c2 0x1eda038c28b0549)) (q (w 0x1ef403584d99402 0x14d60ac8dfc80d7 0x1ae3de82d500d6 0x1f041b48ce70f05) (w 0x1e0a2a2c4e10f66 0x109c2a287b3050a 0x1943da454589c2 0xa2c296456b8f06))) (q (q (w 0x64c60d452d85aa 0xc6c5368bf08af3 0x1ac3e2854502c6 0x1c5c29a416385aa) (w 0x58c1ef87ba8a8b 0x151400741638f7a 0xc6c3de82d502c6 0x1ae03587c50a5a)) (q (w 0x100c1a58d670d05 0x343c2f48b7308f2 0x3f4007818900ea 0x67430e82d501e6) (w 0x176c2ef83a281e7 0x58e30e86830916 0x58c25a84130789 0x1fc2e083eb0a2e))))) (q (q (q (q (w 0x146c21b83190806 0x1fe0078afd08a2 0xe0403f81df0551 0x1d403b800f1142) (w 0xb54079812500de 0x146c09a86ed09be 0x3ce0a288f880ff 0x1bb43e28a0f00fe)) (q (w 0x1ac270851b026a 0x2dc43e0407f8f7a 0x3c07e8cf282c7 0x14b418d82d50bd2) (w 0x146c09a847b03bf 0x77c079831982b2 0x1b041898cd283bf 0xe0628d81df0d1a))) (q (q (w 0x3ce16a80f306bd 0xe0407982fb00f5 0x1f1428d868d0632 0x1ef4035807f03be) (w 0x3fc5ea406b89c2 0x1fe24a8bd280f7 0x1ac234813505b1 0x3c02d807e81e7)) (q (w 0xb540ac83590d1a 0xb5444b806b08d2 0x77e752806a80ff 0xd6424a805b0d19) (w 0x56403f8717025e 0x1fe16a806b08d2 0x84216cc6110545 0xc66407881108f6)))) (q (q (q (w 0x83c47b82e50181 0x111425c864f0c96 0xc646638a2b0bf2 0x3c00885790006) (w 0x4dc44380d901ea 0xa2c143861700d6 0x223c49e8bc10f8a 0x8a412387b305b2)) (q (w 0x3cc10982770476 0xb5460d8bf3180a 0x3060d5883f0512 0x6ac5f98213179d) (w 0x306c60282d501e6 0x306060883f0512 0x5640ef849303ed 0x4bc010800e81e7))) (q (q (w 0x3cc03f402197a6 0xb5457c407f8182 0x25c00189fc8183 0x1ac16a80c10926) (w 0x1b8c5e98078812f 0x59c16a8d5d0926 0x11a404b8079835e 0x11a403c409780d6)) (q (w 0x474469407980d6 0x21c29d852f0282 0x100c0b382d515f2 0x1e604b807900fe) (w 0x124c5bc86e31a5d 0x11a40d782d51aba 0x226203cc07900d6 0x15ac3d9409785aa)))))) (q (q (q (q (q (w 0x29bc1a487d302d6 0x25c16a83130d82 0x19e470f409780fe 0x10b443f832f1c5e) (w 0x1f1c3c187b709da 0xc6c3e282fb00d6 0x193a060c4030452 0x18a470f85a9055e)) (q (w 0x1ac06088290fea 0x25c18d87c505f6 0xb54509807f00f2 0x1e418d868c812f) (w 0x306335807f012e 0xd3460e8d0f1799 0x125421f807f012e 0x1e40358469026a))) (q (q (w 0x194c20e885681e7 0x23c0e1411d8c9e 0x2f443c183830f86 0x11941b089ed075a) (w 0x4d63d9866d183e 0x50423284b11399 0x3bc2268b170a32 0x1f04043808f0526)) (q (w 0x4d40b588df0ad6 0x290c46d41358f66 0xf120d5c56d0326 0xa94446893d053a) (w 0x1e0c04781ab16e6 0x168c142861b0bb6 0x12e421381350b4a 0xbec11487b3023a)))) (q (q (q (w 0xa42b38b7a811f 0x23c30a8d81129e 0xb543e3811d0972 0x1e418d87c505f6) (w 0x3cc04b834d0696 0x100c114806b0182 0x34da047c07f03be 0x1efa04bc4f307e6)) (q (w 0x331a03cc079011e 0x136c30f80d913f6 0x24a432787c70c4e 0x1cd2047c28710ba) (w 0x11c4213838b167a 0x131425e87c311be 0x5ac22a82fb011e 0xc6c3e2806b0496))) (q (q (w 0x1fc0ef8403138a 0x23e03c828705aa 0x20a2060c4e50de9 0x90c1c586fb0676) (w 0x5ac17d88df1046 0x2714412806b0496 0x1e414382d50806 0x1fc18d87c5011e)) (q (w 0x1a240ce89c0811f 0xb5408d8d5c81e7 0x1e407880fb001e 0x3dc03c411b811e) (w 0x22b43bb8124823b 0x59c14382d5023a 0x1e403f808f0806 0x2cec060898c823b))))) (q (q (q (q (w 0x1f143148079023a 0x4a2060c07f0636 0x59c16a84930236 0x30440b411b811e) (w 0x2714079811b1026 0x23c0b380030806 0x1ac03f8079050e 0x1bc3d9406b85aa)) (q (w 0xf242368dea80df 0x1f3438f89450836 0x5d45868695159e 0x111413d87dd02e6) (w 0xec203cc3010886 0x17c00d8c0b1472 0x1e47a08dc50dee 0x11142218ab70602))) (q (q (w 0x9ec3eb87dd0bf2 0x180c315873080f3 0x26e439b83850842 0x6c0d183b1076a) (w 0x1a8a03fc05f166a 0x18ac32387310842 0x394c56a408f8c52 0x180c39b85a912a2)) (q (w 0x11d44ec83f5011e 0x1fc34d86cb1bbe 0x1bcc37b86f90eea 0x1f747a088dd04aa) (w 0x2daa03fc27b0fae 0x724301862910ae 0x1be46a687330eea 0x5cc13d8b0d0de6)))) (q (q (q (w 0x127c708408f82ea 0xcdc32787df0b5e 0x1f74180862d1cb2 0xea40ea40c184f6) (w 0x23c3e6819b049a 0x9ec3eb838b0182 0x23e0ba817300f2 0x16541c181991bad)) (q (w 0x3822060c0e30b26 0x2e443b740f3859e 0x46e459836908ae 0x2afa08ec4910665) (w 0x6417841358b5e 0x6ae3b4879a833b 0x50460180871d0d 0xaac3828ebf0a16))) (q (q (w 0x187c3358145050e 0x6ac0a587bf0356 0x2e3c51f82748387 0x28b44b68537197a) (w 0x726285861f03fe 0x133c1e2813714cd 0x4de0fd81af09aa 0x4fe0fe89ab027d)) (q (w 0x142c09f81370391 0x162c4ec4137801e 0x4dc0d78a3f0f66 0x4043de800f0022) (w 0x1c143e1810b020e 0x52c0e180d90f7e 0x4de0a2833d0356 0x20e4486823312fd))))))) (q (q (q (q (q (w 0x97c2ac891310d2 0x19ac3e087c50b52 0x142c005857b0c3e 0x4dc0df87b31d52) (w 0x4fe45c8868826f 0x1efa09bc1370f35 0x1da409b81ab9c2e 0x2d0c0b5830c826f)) (q (w 0x124c24881ae837f 0x70e3df82cb0c8a 0xaac27181bf0f65 0x514092804f029a) (w 0x6fe16580f70386 0x1ecc3cd834312fd 0x41c15d889d0332 0x28fc0074107837e))) (q (q (w 0x33f419141018202 0x28fc445888f001e 0xa1c08082c30c12 0x7142ea888e8203) (w 0x1ef20e1c2c30576 0x1f0c0e1810b066a 0x70e19e86430202 0xa940b5834303a1)) (q (w 0x1ecc0e18c990332 0xcf414386430202 0x40609b87c7020e 0x29e4312810b0585) (w 0x1dea080c1010f8a 0x2814193832d0682 0x1f0400587c3131a 0x1ecc12f8a1906e2)))) (q (q (q (w 0x1f1c3dd86290592 0x6ac1e08101026e 0xd044d94107837e 0x18a43e1800b0f82) (w 0x1ef419a81370f8e 0x41e09b87c7020e 0x42c63c81991bb9 0xa1c08387c514f2)) (q (w 0x1e6c08082c90f66 0x18dc0984101837e 0x1fcc02d87e6820f 0x2c9c4448ae08263) (w 0x187407c89c2826f 0x70e035879a837f 0xae20e4c2910629 0x18744cf41df8c16))) (q (q (w 0x84e30d821683ef 0x152210bc61d0785 0x12441ec422982be 0x90e31b8b928477) (w 0x306213ac2870c31 0x174433c4277860a 0xa4630d847c850b 0x1fa214ec61b1079)) (q (w 0xd3446942af8c12 0xb561c883b88573 0x22ba178c1731619 0x27244aa430d8b5e) (w 0x222c17982d88627 0x9b43d942d98c22 0x9be13787b284db 0x1eca0c2c1850f65))))) (q (q (w 0x99c3d941838306 0x9ce13987b284cf 0x1eca166c2cd0f65 0x9a43d942d385a6) (w 0x1de03b87b284d3 0x1eca03ac0750f65 0x1b43d9407380e6 0x6260c487b280db)) (w 0x1eca168c2d10f65 0x78c3d942c98592 0x6c60d887b283c7 0xd9c1b30f65))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,30830006724629745713348627),(3,76775866388575340004229286),(5,127008962437172),(9,224855497146386),(15,139103321989175),(16,7969822192894410432658),(18,5172586446448372684998147017162884),(19,14228693133),(21,8449626707038510841989),(34,8302021240249244057753),(37,1107994922022486151),(38,794629),(40,4697759751),(41,216195324518277127),(45,16980287575),(48,1139534415011520596),(53,12953264180),(54,79723788034088),(55,84121834545192),(56,101166076813364),(57,79723788017704),(58,84121834528808),(59,84122371432488),(60,309511307057348520301734207512),(61,1108003718115303476),(63,2535538911241237594954164368384036),(64,68009715026025071334457476),(65,572010484829167641),(69,56630687481875),(70,53332622712849),(71,20770952211772331482560625765773516824),(72,79171347292193),(73,999917329071923353),(75,66498778963805882869735494),(77,128108608659496),(78,4686035995257477693486),(79,77078245480408305485086768),(80,10805051408),(82,828731057691598900),(83,8154397735417671721012),(88,8412152194057900466201),(89,1139537709519003701),(90,67076786372627),(91,38388006850642254647074825),(92,255041944627689409866260340740),(93,69823915677937673894011027),(94,139652808810556),(95,100067571884085),(96,609138438975003871652071530521),(97,117661972496408),(105,131407076188334),(107,896317493198766215),(109,1751930493294796804),(116,571990867366727629550089830422),(117,3172948079714691497988),(118,688378080897443154994013593618),(121,968380035039019161),(128,100609676443681),(131,1153061709319610556),(141,9445872431976057053225),(142,9408852905719422787737),(144,71335183677961896652873934),(145,631425288691045456954275774638),(152,139102583701558),(153,9298023808193461969043),(154,572025879065657421),(155,2576175541549399997815824071360544),(156,68010194893609953062494260),(157,1153061707239317687),(159,311998672558313855190858825769),(161,72241804224149383118241938),(163,35738154639377),(168,1824010627857973264),(169,53332488495121),(177,8412544028668643156020),(187,68726255525973),(193,95118829191208),(194,95118829854760),(196,90718635196456),(197,125905154768936),(199,125905692565556),(200,16980295893),(201,125905155432500),(202,1139534413736378420),(206,378322711275036678),(207,255036504203215198506912636946),(213,123155503390753),(214,8486430124843388559510),(215,1753300),(216,100617059360808),(217,96218475716648),(222,47832447131655),(223,1148536116573946009),(224,1148541614467752086),(225,12952436760),(228,139101174456467),(231,1031427681042202664),(236,77077544414117043620905126),(238,563017030140862524),(239,8191322751510859112615),(241,128105520898088),(245,30225543832836829366861830),(247,8560118009300698333224),(248,101716168220724),(250,29017724957491957525307436),(251,140754602909911),(259,33248411806716360908931088),(261,88255274414892394825711620),(264,828731057691656244),(265,9445881522747994726607),(267,1148544363515281623),(269,88859811125186252303917062),(270,572013783363805209),(272,161084157927433),(274,56630217924649),(275,9445872513899270996140),(276,1013430876934627473),(277,454892702577008665),(282,563000536124137532),(284,9408947485154250383430),(285,9408852905719288570009),(286,9076811516241478590662),(289,1148557008100319425),(292,7248289809),(293,100616321048628),(297,562985690569449504),(298,68723436593188),(300,123617277034373528068292625),(302,436884902009708561),(305,609136020865042665324292497545),(307,106114751782952),(308,97318524297256),(309,572025879065796695),(310,106114751766568),(311,97318390079528),(312,9445602255585867341876),(313,106114751537192),(314,1107991623487504436),(315,828760196360183869),(322,4686036005705858367546),(323,12282388532),(324,12550823988),(325,12013690932),(328,77077581330138584218648710),(329,70126147164364874680680500),(330,534848132125961283850170671157),(334,631424986422665533904655802518),(335,9076870067981147463751),(336,4649043430118823223321),(337,103366442500148),(338,101167016476724),(339,103366039732276),(340,103366442385460),(343,1148548761023864902),(347,123159665344608),(348,77681158625073229311574068),(349,101167352037526),(352,74357239914028594581651601),(353,1107986675685048372),(354,38388006958739093010702380),(355,106115288719412),(356,101717106917416),(357,101717107744820),(358,106115288719400),(360,101717107744808),(361,106115287646248),(362,572025879065714767),(363,454915245249576964),(364,138001058742324),(365,864792845495894069),(366,833265997897203765),(368,864792844556238901),(371,222105711337516),(372,68726255427637),(373,59380405968901),(375,10805780496),(376,215419098289421144135301373970),(378,69827377602630),(379,1108009767241474203),(380,139652339761278),(390,11954053169646232191025),(391,69827310649391),(393,65289853135174709530763305),(395,139100906020916),(397,139101174472756),(399,139100905906228),(400,391835709717291015),(410,572025879065714753),(412,9445881440274957656089),(418,563017028798521377),(423,53332421550148),(424,67708037221177892474650774),(427,572013781216206870),(435,69827377741871),(439,77380661434346622917312564),(444,1031444175261311109),(447,68916446482411162749247630),(457,463918594066161671),(458,12027736550504988786756),(461,1148541613930717359),(463,77078097870500594793889958),(466,423386199232225349),(467,8523265060148270538897),(469,846777897297674292),(471,38386973832958182785490948),(477,572016533216534565),(478,224306412503116),(480,123709488275639),(490,123708950888593),(493,218256615088134),(494,131406673617037),(497,216057591832582),(499,2029371555881054167044),(500,16913375373),(503,454910296910757896),(504,60479515516973),(505,69827377635407),(508,563005484463300661),(510,7969952822020266737724),(511,8523538511),(513,106115557081140),(514,631423775393691850012118089776),(515,17531453724441157293981700),(519,70126220951342823417462991),(520,37782363308648837968609284),(522,77076954050753240059232422),(526,53332488675407),(529,60479918317645),(530,563003284902903825),(536,123709689569425),(537,314473645684378088724119371820),(538,1819524076835102773),(539,15034097808),(540,1044962120431427623),(542,8523710511),(544,9298113876332685008950),(547,14351972260597132320786),(551,9076798001593970114713),(553,26391030841351),(559,69219305198682468769243342),(565,1463717709329129476),(567,12214853697),(568,56631359103055),(575,1148541614736023735),(577,999917878962077846),(579,9076770979995400216723),(580,2398315446753523138568),(587,118209849516210),(593,968374537145335961),(594,53332421533776),(595,1144037457097400375),(598,123709756727509),(599,117661972430864),(601,463918594938707993),(613,391858251249393671),(616,1139534415145738326),(617,7858736364898371633231),(619,968391030826533017),(620,118210452439092),(634,3542202753600629358668),(636,12913288357382778961998),(638,1153061707843379419),(639,9445746396066469290144),(647,8449613206687674122437),(648,140754603131099),(649,563003285842878544),(652,1148531715171598481),(660,53332153065504),(664,1148557006959288372),(665,53332153065494),(666,968380035106021512),(673,1148555909729673388),(679,213861857525859),(683,55531511914532),(687,15368265745),(689,68726859538480),(692,37781071932996831668412441),(695,139103321989303),(704,2072663),(706,88859848194340626935234600),(711,1134990677303271477),(715,29016581002621219397222404),(717,125358822826131),(718,70126146709437536547643445),(719,302088200883787143912926838834),(725,18112780206125507391107731209112854532),(729,609133602644441458769033109512),(733,572025875844210733),(735,2576175533691123951939648359972910),(746,138551351550127),(750,68725852823612),(752,77078097834466848898662572),(753,1842018980529963033),(760,486432743375577096),(771,124806919282838),(793,68726725247027),(794,1148555359436914863),(800,117661972824128),(802,1013428675763691673),(808,76168451630363331237691444),(810,1753173),(811,8523395679932774555780),(812,9408852906269715611783),(815,139103657705574),(816,69827377619015),(822,135802035404852),(823,563017027187785773),(824,6241755206),(827,6912786479),(829,11953940565910712549380),(831,140754603065566),(832,1135032458745126981),(842,213856219611140),(843,31133049948863736154619920),(844,216055242866692),(845,218254266122244),(846,38487470710809),(847,213858904293420),(848,222652312633348),(849,110621361560689984511000617),(850,224851335888900),(851,7932928714642998476932),(852,463909248217456662),(853,1967624014093701828622024595144708),(854,2576175541549400078894363406999606),(855,11953940565911384195142),(856,6494042131851214160008),(857,495452589698629687),(859,47832446869511),(860,3252501),(861,463918594066292761),(862,3318037),(863,3350805),(865,3252503),(866,2990397),(867,224853684854790),(868,1819524076835184693),(869,1787976884513071108),(873,3318049),(874,1143997872598343704),(876,3219749),(877,3252517),(878,7084117213045512896536),(879,123709756711065),(880,3350821),(883,3252519),(884,1319623416538112078),(885,103912238178389),(887,216057927548972),(888,30226466282644251840389124),(889,217707194990636),(891,222105241501740),(892,224854020571180),(896,3350833),(897,213861052039244),(899,216060075294796),(900,68175962783825),(901,4575080794195117850668),(903,314474552932176656450795978810),(904,27203708975713413387976720),(905,288262265613172780),(906,15301845101),(908,968380035038740532),(909,8191291231262276173935),(910,7932928714642998607924),(912,3219781),(913,3252549),(914,3318085),(917,3252551),(918,3318087),(919,30830781623002576042795014),(920,222657145061452),(921,218259904036963),(922,217709342736460),(923,224307217989731),(924,216060880781411),(925,222108194734179),(928,247617327813474943094565208134),(931,3318109),(932,16980386005),(933,1040455223477985412),(935,3006815),(936,3318111),(937,1040432681274671254),(938,71939609662750368669941799),(939,3187055),(940,1139534415212847257),(941,68726255165485),(942,1148541614467260563),(943,9445881505702410117273),(944,69218973125751846554542140),(945,3285357),(946,37480722248671019093557292),(947,1026939476591665284),(948,140200014716980),(949,9408884439714182652111),(951,454900949786730537),(952,138542827675701),(953,119686017586325442493947928),(956,1837537373954170912),(958,1819489987612565536),(959,309517955263777574485663825926),(962,17593863946245),(963,314474552415622775944287592494),(974,572025878931587117),(975,140204712927447),(984,9335115473969160388796),(996,572025878663061551),(997,2535528999559530187260511503294468),(998,5369094185),(999,486440442641662031),(1000,2535568621801959056138523656634372),(1002,68726255362056),(1003,562979093835259945),(1004,53332153065480),(1005,1013427027905290373),(1006,391843407506776071),(1007,3468379745206075965444),(1008,15053106167432971141196),(1009,999917878962077875),(1010,8523409190181364228249),(1011,117661972742198),(1013,77077544414123640489361580),(1014,139102583783488),(1051,56631157776466),(1052,7248404528),(1053,563009333223923780),(1056,9408911461311812714688),(1057,309514329777743949141932974098),(1058,56631157776406),(1059,3136207730449156767750),(1060,38386604753960421074182162),(1061,972894630184984677),(1062,37480722248663321169739820),(1063,571990691472113708),(1064,563017030140936269),(1065,55529900974121),(1066,69825901371479),(1067,563017580701925422),(1068,9408839395470833500310),(1069,140202162692249),(1070,69827377725500),(1071,10268893316),(1072,69825901322327),(1073,3320765255823988736044),(1074,60480052568134),(1075,1148557008704340161),(1076,563010433339367465),(1077,139103254085719),(1080,1148541614803321025),(1081,436895898266837017),(1082,8707899156614453166213),(1083,1148519072331612310),(1084,463926289976598566),(1085,833201119059836952),(1086,68724845813801),(1087,69827377872990),(1088,1108009217821393049),(1089,314474552231123811110050258985),(1090,752686888506613150203798364169),(1093,101167016550452),(1094,1148555360443424943),(1096,106115288473640),(1097,101715093749800),(1098,495431696695836717),(1099,103366442246196),(1100,1153027619828400281),(1101,120960776331477),(1103,1148555906575171636),(1105,51133398310982),(1106,833250047327371304),(1108,101715093667880),(1109,100617327526020),(1112,7822144650911939199040),(1114,123709488152729),(1115,43985028718597),(1116,567514579836780588),(1117,1148557008301629628),(1118,9445881507353825247385),(1119,981903480318476494),(1120,69825901404230),(1121,1148541612990840974),(1122,30831113673404202118209561),(1124,4021822604766240997454),(1125,15436669071),(1126,311993534660586583251208470569),(1127,972894625889820732),(1130,2140029502323630850052),(1131,9298203974172413624516),(1132,139100905914420),(1133,117112082825309),(1134,32989040255012),(1135,68726255222820),(1137,9335097462319832735908),(1138,563005485268770884),(1139,68727664648261),(1140,454892702644117542),(1141,14295203927),(1142,35735805804561),(1143,69827377856604),(1144,3099287214106366590982),(1145,218258762801158),(1146,1026926273861558336),(1147,1026920778988101686),(1148,6510313504),(1149,140204578291884),(1150,562985691106377760),(1151,309510702373046261654355296300),(1152,68727664549933),(1153,60480052191239),(1154,1153061707843354843),(1156,10847144930335655264275),(1157,563000534983155748),(1158,38085258954455229361668140),(1159,1819489987679658030),(1160,103365100068916),(1161,68726725025851),(1162,7382859873),(1163,68726255263761),(1164,77380661434328480975609908),(1165,51682885623830),(1166,6510133256),(1167,53331011903513),(1168,8117535783455444705305),(1169,6510133316),(1170,563009333827764284),(1171,30225543814817483055210500),(1172,68725651431484),(1173,4612140935321771057205),(1174,55531042111558),(1175,8560320698774472466596),(1176,8389304397),(1177,1031425481684066356),(1178,68726725288027),(1179,3689641578957212287013),(1180,105559626096665),(1181,53332018872397),(1183,28412966872745219692101636),(1184,30238717452295),(1185,9445881522749001482414),(1186,30240126844950),(1187,83022322073625),(1190,8560320698775009263749),(1191,124806919127092),(1192,68727664844892),(1193,1148536114761842854),(1194,65289853135170858488602665),(1195,68725987065941),(1196,454892702174330905),(1197,9224480046622218576019),(1198,8523260544995784310824),(1199,88517196365904),(1200,8302025743848871223449),(1201,67707446749699107198189704),(1202,123705863905344),(1203,1148555360443572417),(1204,68727664451629),(1205,4649007398023202455628),(1206,1148553160883421371),(1207,77078245408419437031456921),(1208,819734301381148721),(1209,67103426606785558450725006),(1210,1842040971433844782),(1211,309512213788597724866498904108),(1212,1044961022799282285),(1213,118761685950660),(1214,1002769818758124531896023425049),(1215,26391030841369),(1216,7382859855),(1217,495452589698629654),(1218,9445602261633181294644),(1219,1148541614803255489),(1220,4697825297),(1221,74357461319966528677380144),(1222,69827176489054),(1223,8523368657784918974599),(1224,8302034750498168823961),(1225,8523409190731657134287),(1226,972895730301067411),(1227,9408965501208202059959),(1228,1153061709118619873),(1229,1031448570488528965),(1230,9408884439714383716527),(1232,9408979015305484943553),(1233,1044962114592628775),(1234,38387490413869084560539692),(1235,6789226047682825166935),(1236,314466089934835922396606816260),(1238,69825901404198),(1239,314474552489441285133971152949),(1240,9445746394417134698656),(1241,68727664844860),(1242,68725651234869),(1243,37782658352987170354176022),(1244,68726255288356),(1245,118761551593565),(1246,4563542024),(1251,56631627538470),(1253,463918595072901142),(1254,1031444175731146949),(1255,1148519072331612326),(1256,9076811516241478590614),(1257,56631627538511),(1258,968380035038887988),(1259,56631157776422),(1260,56630687973398),(1261,222656809082886),(1262,69827377815646),(1263,69825901404247),(1265,69827377799260),(1266,255033179546553311831286497284),(1267,106115556671540),(1268,1148538315999994006),(1269,69825901379671),(1271,7248150545),(1273,60480052453414),(1274,563009333156831302),(1275,101167351799943),(1276,1139542110049198132),(1279,1044961022799487149),(1280,118210453495860),(1281,53332488708183),(1283,67625804152854),(1284,123710025187532),(1285,309521886043745401688390279214),(1286,1576329145255452749),(1287,116556621946973),(1288,77078245480481431733141654),(1289,1153027619828146228),(1290,495452588557656105),(1292,69827377618992),(1293,83572548050968),(1294,1148524020133584948),(1295,9445881521647878906033),(1296,30831187455879646041186357),(1297,84122438606985),(1299,1148519072331612313),(1300,1148536114828992564),(1301,66498779337639293067771956),(1302,9445881518899099713708),(1303,139100905013300),(1304,6913040431),(1305,118211795779737),(1306,139103255052384),(1307,1787976885586771972),(1309,963886874261626905),(1310,3320796782121629925382),(1312,68725986926624),(1314,60479649620009),(1315,1148541614467588280),(1316,454896551270432809),(1317,120960574963781),(1318,563005482785480745),(1319,53332488495129),(1320,6493974569610130817105),(1321,8707908163813707497606),(1322,3136320334185749331972),(1323,6510116872),(1324,53332018831392),(1325,69827377873004),(1326,6936804489577739493428),(1327,990910679572848773),(1329,463906499438387236),(1332,1148540514956067020),(1333,4575067281746565644332),(1336,463924642386993193),(1337,1787959290313760772),(1338,572013784303329321),(1339,224306882363473),(1341,2361457992901419450412),(1342,562985691240636452),(1343,37782916774043436552929324),(1344,495452590638030889),(1345,3173083187703512612868),(1346,567485442510143532),(1347,247724370536169497),(1348,22542136057878),(1349,14831853600),(1350,1031427680707321908),(1351,35738154770464),(1352,118207634522244),(1353,3320765255823653019654),(1354,972895730905170073),(1355,463901000940683289),(1356,567488741313462316),(1357,247606143699950350403966803974),(1358,1040453574210543748),(1359,609133602644441458769637146649),(1360,9445881505701604622486),(1361,38386973868998526354497568),(1362,140204712845505),(1363,572010485097603104),(1364,1148555360443490415),(1365,463926291654434857),(1366,4575211414528975290444),(1369,68725651243067),(1371,25389656068923175989297158),(1372,68726255534148),(1373,1044961022799544429),(1374,609131486839271778474338287641),(1375,69826236964944),(1376,8302007727800624390277),(1377,247606143699950350403966746630),(1378,567488741514788908),(1379,1026926276545781801),(1380,12885303337),(1381,59927746158624),(1382,8560329707622524969126),(1384,69827377799228),(1385,1148555359906676951),(1387,59380406648917),(1388,563005485268770852),(1389,59380406231045),(1390,378330957209452548),(1391,9335043396577402855492),(1393,887312493034127412),(1394,118209782145156),(1395,167681563672652),(1396,4686036000206689501237),(1397,37782658488108904211660844),(1398,55529901105197),(1399,68726255484996),(1400,53332421566486),(1401,1004420927289540672),(1402,56631425687559),(1403,51682885427207),(1405,463924644199129120),(1407,5963711797206095146526713565085700),(1408,1135029716073300092),(1409,1148544913069760644),(1410,59380540940356),(1411,58035007166108944424239156),(1412,1067465274826399796),(1413,55531578957860),(1415,30528586971505176942649382),(1416,118209782366374),(1417,10201243701),(1418,1031448024223228109),(1419,959351393092788276),(1420,224855832338438),(1421,33551454981413505302192172),(1422,14942326625993236824068),(1423,120960709206212),(1424,1153061707843379407),(1425,43985163067417),(1426,9408852906269178601632),(1428,68726255132717),(1429,213859374129196),(1430,378340305340129286),(1431,999917328065290387),(1432,53330877554705),(1433,247720521641435143),(1434,2751774725),(1435,11954053169646232272966),(1436,77078319285472674971369664),(1439,999917878962077719),(1440,972895723387936791),(1441,101167352021044),(1442,9408708772937214402710),(1443,972895729965531289),(1444,999917328870719671),(1445,567014320503649851264486252584),(1446,1148555358832615535),(1447,9408839394920943370390),(1448,68725584339012),(1449,218254735982601),(1450,819738700769837109),(1451,1026939476592181380),(1452,1837521980522930254),(1453,138553499295951),(1454,9076798001594171441305),(1455,972894631593820168),(1456,563017579560869933),(1457,1824027674583752780),(1458,1783495277937418316),(1459,14967038156),(1460,1148536114828992690),(1462,68726255386672),(1463,9408965512753007091846),(1465,138001058660404),(1466,9076798001593969074199),(1470,118478493705750165850341382),(1471,655407),(1472,314474552637024244923305148492),(1473,1112492474402897972),(1474,53331616104480),(1475,68726255534157),(1476,463924641380319239),(1477,1153061709319692495),(1478,2089231806845254059076751080964100),(1482,631423777164367615204283351078),(1483,563017030878896181),(1484,131407076188294),(1485,131407277514886),(1486,1013431426489106636),(1487,1148557007630491841),(1488,8302007727800893161668),(1489,53332622385169),(1490,1139529467276443854),(1491,4686036005154626109495),(1492,572024229395554372),(1493,8523481135),(1494,69825498677327),(1495,105785658358789363949223996),(1496,68726255288380),(1497,68726255427644),(1499,4612127419023585878035),(1500,74356907728502485467472007),(1501,563005483322449973),(1502,123709487784007),(1503,1013431426824708302),(1505,6510329888),(1506,31133160660866022603169801),(1507,74357424381469331744276614),(1508,972861642219069573),(1509,6913015887),(1512,56630687957060),(1513,972878685320454279),(1515,3320765255824458571820),(1516,67102983830884593691656326),(1518,6510329948),(1519,38388006724524421442379782),(1520,53327991848977),(1521,9076770979996407218326),(1522,562985691106353184),(1523,69825297277007),(1524,1842020078028251140),(1525,28413077566733106960080900),(1526,68725986664489),(1527,1031445275377049733),(1529,869298094659272849),(1530,4563607569),(1532,563000535318634528),(1533,391858252256043033),(1534,9224480049372071608498),(1535,563005483121025065),(1536,6788964824610383765556),(1539,549493036112338997),(1540,9076798001593970188423),(1541,68727664648200),(1544,572013783833567273),(1545,562985691106353193),(1546,1008889885857849397),(1547,9194487876),(1551,116010826104884),(1552,10805780576),(1553,69827377618952),(1554,140754603065569),(1555,77380660758736853313044502),(1557,609138438938087785239549386760),(1558,9076770979996205965462),(1559,103912238260260),(1560,118761551708365),(1561,9408879927867479834831),(1563,9076798002144061571207),(1565,37782953514402599168942084),(1566,9076838537839242788999),(1567,69827377872997),(1568,9408852905719624155286),(1569,70126220505428727356121110),(1572,1130525566757953671),(1573,9297717512285738139702),(1575,38083524775852071021019158),(1579,43985162936343),(1581,140754602827983),(1582,968379483134885942),(1584,7382507537),(1585,138554371571901),(1586,9076798003793396162695),(1587,60478508769321),(1588,562985691106394148),(1589,972895727750684808),(1590,609136020754362200886062203014),(1591,7674732831760427630725),(1592,120960709206169),(1594,1108005919353659542),(1596,968374537145335958),(1597,1148555359906676919),(1604,30829748465705265861550086),(1605,1148518522240155798),(1610,19647073935790005314174980),(1611,30225285519868054475153412),(1612,1040432681274720422),(1613,2400521),(1615,1837528577726980174),(1616,4685878361574743662636),(1619,463924094242054169),(1620,2398324451752210907140),(1623,101167352037529),(1624,563017029805056045),(1625,7933059319581075726472),(1626,8302034750497363517593),(1629,563000534513369133),(1630,16040902799),(1631,391858251249369095),(1632,53331011772433),(1636,1139534415213011097),(1638,495452589698260999),(1643,972878685320454276),(1646,56631157776439),(1648,9261373532570748764310),(1650,572025879535558743),(1651,53330877685777),(1658,53331011903505),(1659,9408965512753543217232),(1661,463924093771915289),(1667,69822255308813959751778391),(1670,436884902009765913),(1672,139103322169557),(1673,3763586205429203845164),(1674,9194569796),(1675,59928753053704),(1677,463926290647785513),(1678,1076461478293659798),(1679,9408979023553500029150),(1680,463901001746030614),(1684,56630687506451),(1685,563009333223759925),(1688,60480052543575),(1689,60480052568151),(1692,9408979012556504359090),(1696,1148557008704118973),(1699,4649011904371877331020),(1701,30239120080915),(1702,47832447107091),(1705,234200375970807812),(1706,101709120864280),(1707,8560329707621518287023),(1710,8301994206005149507720),(1716,5369094183),(1718,37480759142159166646894668),(1719,7969822202790015082632),(1721,999917878961823879),(1722,999917878961578119),(1723,1040455223477985427),(1728,124809335447748),(1731,30829305680793252013326340),(1732,69825095983126),(1733,1134986279256858705),(1735,17531416839961858464342022),(1736,7382769712),(1737,1040432131183337622),(1738,53332153065540),(1739,495452587550908438),(1740,999917878961954963),(1742,14227513369),(1745,8191327264454791602311),(1747,968389931314897049),(1748,3542193746401240399948),(1750,69827176529999),(1752,4095641104608263618604),(1755,17046183991),(1756,27204041017110589860069415),(1757,234200376306352132),(1758,1783478785128718412),(1760,123709488038041),(1762,378315564046663684),(1763,117661570228361),(1764,454892702644117512),(1766,463926292795285545),(1767,463901001410486280),(1774,35736879677465),(1775,51682885427219),(1778,972878685320454291),(1780,65289927187904618030112904),(1784,454899300049502253),(1786,138000991568022),(1788,1315079681447624741),(1789,55531914371117),(1791,118209849516198),(1792,463926292661051433),(1793,216195324652478471),(1795,68726725238869),(1799,26391030824985),(1801,126457663250599),(1802,60477233561645),(1803,83569393803297),(1806,563006585048571945),(1807,69827377856572),(1809,69825498677335),(1813,2089231806845364757556692634509316),(1814,224854490431537),(1815,563003286044237904),(1819,572024229798355023),(1820,30226244885681618611650564),(1821,309515537338333352333466976260),(1822,68726255476821),(1824,53331481591816),(1825,454917444944371744),(1826,1824010629938421776),(1827,29017540436006924584230928),(1828,69824357720112),(1829,43985028849689),(1830,26391433519112),(1833,68726725271643),(1836,68726724976693),(1840,7382630445),(1841,47834124582919),(1842,391843405828792327),(1843,30829748429675369062522886),(1845,68727664918605),(1847,6375989316),(1848,13221224527),(1853,117112150016204),(1856,139103053717710),(1857,121504558489687),(1860,69825901346854),(1862,240189082819664412155060797484),(1865,56630687752199),(1866,6913015855),(1867,13221568582),(1868,43984559145005),(1872,6375989296),(1874,1736791),(1875,38085775490320789081276492),(1877,37936372719621),(1883,999912927468372113),(1885,7637744768021169315976),(1886,391858250309730311),(1890,441403896880578610),(1891,572025877991931983),(1892,5369077797),(1894,120960776315059),(1896,68725584339004),(1901,572010484829003801),(1910,1819524072808554528),(1915,722987208006830026910370938884),(1916,1148557008100139191),(1917,869295344537772182),(1921,463922444504588329),(1922,6789226060328819548254),(1925,3221561349),(1926,59378997141545),(1930,7248404551),(1931,56631157776435),(1935,1013429776953229516),(1936,12885942327),(1937,53331011903495),(1943,13429788191944442880044),(1945,243207575561093124),(1949,1130524467246309572),(1952,30239724216356),(1953,77380661294669605875671081),(1961,88859811120687052333850660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eca0dac1b50f65 0x6e43d941bb8376 0x61e0c387b28373 0x1eca0c6c18d0f65) (w 0x76c3d941e183c2 0x6de0db87b283b7 0x1eca0f8c1f10f65 0x7943d941e783ce)) (q (w 0x7b60f687b283cb 0x7120f4c1e90f65 0x71c0cb41c5838e 0xb7e0e382de832f) (w 0x168a179c1c70b49 0x71c1704315838e 0xb760e382dc85c3 0x2e9a0e3c1c705b5))) (q (q (w 0x62c2ba42db8006 0xcce0db800e8633 0xa8a19bcebd1b89 0x38ea19dc2870596) (w 0x8ac6e48255006a 0xd6033817512b2 0xd72115c111136d 0x32c6c34349859a)) (q (w 0x7a21a5c0390716 0x1d4353434d830e 0x1cc055435d85a2 0xa7203ec07d04de) (w 0x369c77d8b450c22 0x50403e80948157 0xb8429d839d001e 0x12145a4853d0816)))) (q (q (q (w 0x266434187eb1322 0x185c14786351672 0x322c3288df50c2a 0x19ac31182ab0576) (w 0x6646ee87ae80fb 0x256404807d0372 0x2ce434185911969 0x1644420435f8c46)) (q (w 0xd7c30789911692 0x210203ec07d012a 0x232c22740958bb6 0x145c50881410c1e) (w 0x6e416689ce86e3 0xe46393867a8703 0x1aba1dcc5cb1301 0x1a9439a87270836))) (q (q (w 0xf0e02e805516a6 0xf2633f85430cf9 0x38c5fd857d1289 0x1d46ae43d98bfa) (w 0x35bc4fb800e87bf 0x104e6c0857687d7 0x10b63d7805b0f49 0x2ce23480b30cbd)) (q (w 0x5fa21fc1b91a0d 0x1bbc12a844d8032 0x6140f2444f8db2 0xc4e2d4831288af) (w 0x11b60db810d0575 0x11245f18c2d0359 0x2ec441141ad8c4a 0x11ee182895488f3))))) (q (q (q (q (w 0x30ba23ec0d91289 0x3fc0d644b182d6 0x17540e282bc835b 0xb2c143833b1772) (w 0x2b4a25ac06b0c3e 0x137e50a84db8b8e 0x3bea270c0750255 0x2532271c0fb036e)) (q (w 0x14b604d8551031a 0x502297c37b12f5 0x28ca29bc4831196 0x1024709453b86f6) (w 0x150e0c482a88813 0x166c145818b0549 0x21ac413454583e2 0xaec0d881fe8a93))) (q (q (w 0x351a2acc877051a 0xee439a43cb8796 0xe2c16286b28acf 0x15b60c58b428ad7) (w 0x9342b1823311d1 0x15e61478b448aef 0x3c136807508ad 0x185430b828f0fd6)) (q (w 0x22441c084e30372 0x1d6c72c8a9888af 0x1e403f457d8b52 0x11d41fa847280ff) (w 0x21f448685ec8b17 0x18545b781d88b23 0x6e40fc81fd0c22 0x186c22b838109c6)))) (q (q (q (w 0x16bc338864a83fb 0x15e22cdc1f508af 0x1c4007457981e2 0x786037807503c2) (w 0x2b3205cc2ad0171 0x2a3a2d1c1b90136 0x404165828704ee 0x16966948b5284ef)) (q (w 0x17062db817b0ac1 0x170e20181b104e9 0xe8c5a7849b0905 0x7fc0c181ee8bab) (w 0x366201ec1b3007a 0xd7400789950812 0x47e0378075023e 0x3c0cc847d09c1))) (q (q (w 0x6ce2478cb303ca 0xc6c1aec2d30551 0x84e10989a08813 0x31b2030c0610ffd) (w 0x11f630e85030cb2 0x13860fb823b0789 0x18fc2ed826d03fd 0x177e33e867f06b6)) (q (w 0x24ba2f4c1691309 0xf142ed81ff030e 0x19f4482867f0c7e 0x13f41e246058aa2) (w 0x8ee08e823b09fb 0x1382304c16904e1 0xb64341411d823a 0x8f423e840b0736)))))) (q (q (q (q (q (w 0x140c30e8449091a 0xfac3ed83c485b3 0xb3c0b38579164a 0x2e721cdc47f0926) (w 0x13f21f5c4611862 0x18444b344e19642 0x79a27ec61b0702 0x32c5f5403d807a)) (q (w 0x185641b84430c17 0x28a30cc4ff1411 0x17cc12380a907ba 0x25ba051c5c7197a) (w 0xb4430340a98a2e 0x61c2b943dd81fe 0x114469c41878b7a 0x1d40074451851e))) (q (q (w 0x87c0f745bd80de 0x18dc054421f8432 0x77a054c7b70d26 0x2da463d846d1736) (w 0x1a4c31b85170576 0xcca31cc2d101fe 0x199a199c2bb030a 0xccc0f782151516)) (q (w 0x156410f863708a2 0xb4407f869307ba 0x47c0a286390f7e 0x2a60d787b70152) (w 0xb0a08fc1830755 0x145c50840f181e2 0x1752199c61f043f 0x120c30b840b0096)))) (q (q (q (w 0x187c28b848518f6 0x42c24d86370097 0xeae05487b70d26 0x139c1eec6711559) (w 0x11c45e18a4f0716 0x52c3218a3b0006 0x1fb4061c0c30cbe 0x2a434983ab146a)) (q (w 0x6dc086871c8153 0xc7c08f410d8592 0x2364151411f8592 0xb2414382bd0362) (w 0x1a4c3db861f0152 0x15640fc89428153 0x1edc16880ff03f3 0x7e218fc0a90c3a))) (q (q (w 0x4c430f82d101ee 0x1fda0fcc0a9063e 0x1fec22081771696 0x1d7a18fc7ef0fe2) (w 0xc7c1d5c2d10a2e 0x1fd2220c1f90152 0xeae05484410756 0x130c4958b4b1035)) (q (w 0x13944af44418006 0x13c07b875f025a 0x20341c584270766 0xc7c16884411026) (w 0x12543df86410f8a 0x4b605481f90756 0x246408f81cf044d 0x73e3b487b6823f))))) (q (q (q (q (w 0x130c47c412d825a 0x4ee28b813a83f3 0x2032113c7b70152 0x34a4421431f8882) (w 0x1e94409838b194e 0x30c3e2831f0006 0x4b411382b70c82 0xb2431b811e8187)) (q (w 0x4b671683bc823f 0x272a18fc2c91451 0xaf406c838b0332 0x7e443b8813101a) (w 0x190408082b70c3e 0xa1c08f82270f8a 0x2a43db80c30592 0x32422c80128153))) (q (q (w 0x30e1028e988027 0x7940f6818b0b41 0x17b4192884c823f 0x2e141fd83f106d2) (w 0xca4295849f12d6 0x109c0018a591786 0xd0c5548d90844f 0x87a15bc6370c3a)) (q (w 0x51431b861d01f2 0x87e3e2866b044e 0x24403b80a30cfd 0x255c29584e5028a) (w 0x190c34984c3084e 0x1eec00187bd043e 0x87e3df87b90152 0x1a0c50889470145)))) (q (q (q (w 0xeae60a880e8147 0x6ac054866b044d 0x189c0ee43f1843e 0x14aa220c3410cfa) (w 0xfc426184270356 0xfd443243f1843e 0x39841e9884d10c6 0xca434185c70bda)) (q (w 0x114624f84e5064a 0x52c5e184270c3a 0x11c41ee44958c6e 0x205424a880d0716) (w 0xf760a58bc3093e 0xc3432487250ef9 0x25ac75083f50772 0x190c26286930672))) (q (q (w 0x52c5e1849f07ba 0xfc43d28813149e 0x1ee410f80a90cd6 0x31245cc84808153) (w 0x187433e867f0c1e 0x2a605487be843f 0x2ab419cc4a11d89 0x17dc5c443dd84f6)) (q (w 0x249c58e89e487e3 0x29f45f2832505ce 0x12563cf87c48903 0x37a22eac0a9035e) (w 0x3fc095463985a2 0x16f424887b71152 0x514635463b8eba 0x18ec3e180c90902))))))) (q (q (q (q (q (q (w 0x3443ae84910b7a 0x12062ea80a9035e 0x25942de849118d5 0x2a424086410eba) (w 0x7c46e044819626 0x18fe05484810c77 0x50430788cb1881 0x191e30e85031422)) (q (w 0x36c447f841b0be5 0xad2324c9311da2 0x17ec11c85ef0afe 0xc9432489010b62) (w 0x8e61a381110652 0x15fe173894113b5 0x1edc11c825b0686 0x187428187c3063e))) (q (q (w 0xc7c3db42398f36 0xd0e4ed82e6863f 0x15fe18383410afd 0x18fc3cd8239063e) (w 0x6bc2ea84810152 0x159a054c7bb0f72 0x3b4406488f30efe 0xfc40ee423984f6)) (q (w 0x101211cc27b0472 0xd54123826d04ce 0x56407c8370863f 0x1eba1b8c0a90c3a) (w 0x18440254405954a 0x1edc16684970216 0x12061b8849b0152 0x1a1c2988b8b0789)))) (q (q (q (w 0x85c20280cf0f8a 0x85e1b8849b0152 0x3ac56282371205 0xc0406480d113ca) (w 0x130c65d89310472 0x8e660a80cf04f6 0x1f8c51e86eb0545 0xecc1c1838f070e)) (q (w 0x1394063811714ae 0x130c213895711f2 0x8e43df82d30f36 0x126c234833d0cd6) (w 0xdc410b84810f86 0x4ec3db42178152 0x2c4c1698a468473 0x2a410b8689023a))) (q (q (w 0x364447d84da8153 0xd54123826d04ce 0x2a605487ba823b 0x195210bc6890275) (w 0x2f12054c7bb0152 0x11c45e883b311ce 0x3a1b8c38b084e 0x1a4c09d4405890e)) (q (w 0xc9412d8e2a8903 0x32c194827b1a1a 0x2f9428f8cba890f 0x159e2da8d2a8a63) (w 0x24fa27bc58b09ed 0x6413d89370a62 0x25dc2fa453194fa 0x25e22dace071072))))) (q (q (q (q (w 0x41c1e245d58a96 0x7de3438b9f03ee 0x7da31fc0031031 0xfc454d41f78636) (w 0xfc613d8cbb0c9e 0x1e6a324c4b9130d 0x1aac56b46519122 0x3441b48a570b56)) (q (w 0x16ae3df87b90f82 0x295c01980c91951 0x37c40268369125a 0x198e30981be8cbb) (w 0x21322d5c09b0b55 0x36442f6893b049e 0xbdc2e3843b112a 0x51409e884105c6))) (q (q (w 0x19ac0c3822703fe 0x15442aa827b0c36 0x4f6213859d012a 0x1ee409e859d0f89) (w 0x16ac3db80f90a2e 0x197209ec79b0152 0x1ee43e0842704f6 0x33c3df87b7027a)) (q (w 0xb4415d413d8caa 0x2a43cd81b901fe 0x185c20a413d827a 0x26742a881870fd6) (w 0xbde0dc809b159a 0x4f632a80cf0279 0x3e44f483790ae9 0x1e6c2488657031a)))) (q (q (q (w 0x26c3b5813d0a06 0x1f120c6c0a90aa2 0x6343cf87c107f2 0x6bc3dc80cf027a) (w 0xb340dc8dfe827b 0x63609e80a90f6e 0x1f121bcc1770f55 0x13721fcc13d154a)) (q (w 0x90c43381070a1a 0x27a083c6871a82 0x237431387cb045a 0x9ec08e82fb03ba) (w 0x5144ab84e5009a 0x194426184270a56 0x4f4054861b019e 0x27e3df83f9031a))) (q (q (w 0x6ba0c6c1070f89 0x3bc2de409f813e 0x8ea077c129025e 0x18444cb423b8d12) (w 0x27c0d787b70702 0x1eaa1fcc0a9027a 0x26c06782e985d2 0x8ec1fc801f0b1e)) (q (w 0x2a409e809f035e 0x15443b58604882b 0x8ec00f858f05d2 0x33c30d86890a06) (w 0x4f404f81af07f2 0xaa204fc4150152 0x15440c585730cb6 0x169c1b0883a827b)))))) (q (q (q (q (q (w 0x15440c585730aea 0xb240dc82bc85d3 0x2a430d87b7050e 0x29a41b743f9813e) (w 0x62c09e876b11c6 0x1ec209ec5510136 0xe0c2d381d9062e 0x1c241b4892d0aca)) (q (w 0x76c2ab84b90976 0x4f43e0816b0306 0x2a404f81f10f8a 0x109c1b4898a8307) (w 0x150a0ecc1e5048e 0x6ec0da800f11b2 0x186c0c1807103b2 0x1f1409e87c103c2))) (q (q (w 0x60e054809f03e2 0x60c3098589037d 0x326c03441838152 0xfdc2d68c6102fa) (w 0x544968f150712 0x561b483ef0836 0x3a034c1830f7d 0x6ec4fc8543112e)) (q (w 0x198c0f885930b32 0x186c213892d0706 0x4f43e080a9013e 0x1efc054809f03e2) (w 0x89a034c7c500d2 0x1efc3dc866b1c2e 0xba2034c3f900d2 0x30043e0413d8136)))) (q (q (q (w 0x293c1bc418383e2 0x2a409e84c30306 0x1c320c1c4c3013e 0x37ec6fc830b0db6) (w 0x25442ad86530c5a 0x201456c88e50b52 0x2a42618183027a 0x19543df8069013e)) (q (w 0x1a40c680a880d3 0xf8458482a8827b 0x26c0c585730aea 0x58c0c1c2d30aa2) (w 0x1a4169813d0986 0x19543df80a9013e 0x1eda09ec49500d3 0x58e054809f0016))) (q (q (w 0x1b5c11083ef0e05 0x1f020c6c01902fa 0x58c3db82c9014a 0xa720b1c13d013e) (w 0x185c0cc82b501b2 0xa9c0f482790c22 0x864111837d0046 0x15cc2ba83e10b8a)) (q (w 0x2a42a8809b0316 0x64374817c8153 0x26e441d8307002a 0x1eac1b48bb30b52) (w 0x1f042bf8bb2802b 0x2bb40c64015802a 0x24c45d98e3d1372 0x5440288f50f46))))) (q (q (q (q (w 0x4f40b180a90c76 0x1a404f85030f3e 0x291c0d74015835e 0x27c034801505a6) (w 0x390c2e3829e802b 0x1eea034c4230ce2 0x2cac35a4015802a 0x113204fc01901aa)) (q (w 0x1be448982550b52 0x1de45f2824f0dc2 0x2a6182814b1a1a 0x5ec002c005013d) (w 0x6e407981fc813f 0x17b41178264827b 0xdcc2d48b6d0eb6 0x1c8c39586ff072a))) (q (q (w 0x58e21387350e62 0x1a6a0bec38d00a1 0x2f0a0c6c6e71212 0x2bfa0dfca411b7a) (w 0xa420ecc6b90dce 0x154404d8acd01ae 0x132c73340d78372 0x26cc5878e590bf2)) (q (w 0x76e18285a90eb6 0x259c44c8a1f0bbd 0x2244344861b0a16 0x31a40ed892683c3) (w 0x1d3c27c41db84f6 0x2942110c3fb0bae 0x88e2f785ed048e 0x6d404382690489)))) (q (q (q (w 0xf8463141b58bb6 0x9e668e8c7a848b 0x21dc56980d303bd 0x18dc34140d38576) (w 0x145c12f8d910b8e 0x77e00a87bf0c3a 0x1ef2069c27901a5 0x8e20efc00303be)) (q (w 0x2a1211cc33d0d26 0x18b4001881d1d2a 0x242c327816d0bee 0x8e43e284c3060a) (w 0x8e60ef80150cd6 0x8e43fa813b0c7d 0x4ee19e81df0d26 0xc940b6802f108d))) (q (q (w 0xca46908a631b9e 0x5409d87c304be 0xe0c670867c8277 0x18746908f4301b2) (w 0x8e61c78f2283bf 0x1ef409d8aa50f71 0x12043f742798006 0x9e409d8801053f)) (q (w 0x255c58042e98006 0x1844069430b89ca 0x3fc1678b4501a7 0x183c42c43178f6e) (w 0x1edc24d810b0096 0x9e4335830b062e 0x12e00187bd05d2 0x2e5456282991e81)))))))) (q (q (q (q (q (q (q (w 0xc2c3e284c30fae 0x68c30e827b0cd6 0x183c1c184de85d3 0xc2e30e84850906) (w 0x5413c813b05d1 0x3aa09dc7c30096 0x9e66908239009a 0x207406780c90006)) (q (w 0x54001804b0276 0x183c199404b8f7e 0x30843db899101fe 0x2c4c02585030a36) (w 0xc2c29e86468277 0x4ec69081df01b2 0x1f0c00a804b0a06 0x4ee11f81c48097))) (q (q (w 0x1efa025c04b035d 0x97c42085c71b22 0x18dc5a68d90838b 0x1edc3df801504be) (w 0x145c3db8ef90f72 0x1f619e807c847f 0x3fc03e80ab1011 0x12c335823f1602)) (q (w 0x3fc055407d8f6e 0x1f428b86430902 0x12a03ec04b0f6e 0x145c00a833d038a) (w 0x12c08387b88157 0x30c56241078156 0x41e08387c4838b 0x8fe180862d03b9)))) (q (q (q (w 0x2a64075824d1c05 0x32411f8407128a 0x11a433581070fae 0x344055827b021e) (w 0x1bca03ec01500fa 0x1efa055c69b136a 0x185c14e407d80fa 0x1f458941078576)) (q (w 0xa761af84a280fb 0xa72174c1c71b81 0x140c4c8860f0c2e 0x12c3cf823b05d2) (w 0x1f211dc01500fa 0x1844083429d8f3e 0x2d54083cb690216 0x54281833d05c2))) (q (q (w 0xb7452387ee85c3 0xc5c10b87b8862f 0x5403e804b05c2 0xa742c7404b8476) (w 0x380c4a242178476 0xc9417384070d42 0x1f5c12f80d10192 0x54025827b042e)) (q (w 0x85c52387b8842f 0x8ec02582ab05ba 0xc3de807d002a 0x89a03ec1cf0097) (w 0x1f1403e866b056e 0x12c03587b90f7e 0x16e43628310839f 0x2b4c2e385ef041e))))) (q (q (q (q (w 0x97c5478a5905ca 0x1554058879a842f 0x73c23481ab042e 0x1efc31b804b002a) (w 0x2c0433f41cf8a2e 0x209c3498d910b8e 0x19ac19e825f039e 0x7dc3dc41cf802a)) (q (w 0x73e3e281cf0096 0x110210bc1171b9d 0x1a4c0fc82278c3a 0x145c0e78643067a) (w 0x43c33586dc8477 0x36ec6a5429d80d6 0x179c31942b79aa6 0xcc6cb82b51b9e))) (q (q (w 0x3d0c59a82b7006e 0x201c349829d0346 0x54025810f00d6 0x8ec0e784c30c86) (w 0x365c2f38a7e853b 0x85c088824d04ae 0x201c3d1829f042f 0xa7e0fc84c30c86)) (q (w 0xa7414f804b09b1 0x5402581cf0476 0xb940618a7a853f 0x68c2138225172a) (w 0xade261861d0f5a 0xadc3e184c3042d 0x5414e81f9053e 0x145c11d81cf0096)))) (q (q (q (w 0x7e60fc81ce842f 0x8ee5a8899b1c0d 0xfec737899b0bd9 0x63c14ec23b12d6) (w 0x5dc49888050aa2 0x19ac29280f91542 0x130c035814508d2 0x1ac3498427044e)) (q (w 0x85c0e786430096 0x64c14e417783f2 0x19ac498849b1606 0x1e6a0c7c55108d2) (w 0x63c29241f982ee 0x85c0bb81cf0986 0x5423481f90162 0x5de28b84270096))) (q (q (w 0x2ccc54783070685 0x5de0bb87be831f 0x74a0e7c9930789 0xc2c3e141f980ae) (w 0x85e24880f90a06 0xe5c307863517b1 0x22d444080f91792 0x5410b86570012)) (q (w 0x124403e85030c3a 0x260bb815b02ee 0x97c4bf819912a5 0x28043dc407d850e) (w 0x543cd87b700fa 0x2a3a10bc04b0012 0x19c6e742278202 0x1e6c3dc825f0f86)))))) (q (q (q (q (q (w 0x191c06c8d96853b 0x1f0c281867f0b8e 0x85c004829d0d12 0x268a14ec01502ee) (w 0x25fc59185f305e6 0xa7e130842b0abe 0x30ec58c88390779 0x5ac11d8325019a)) (q (w 0x25fc70781a10336 0x1ee43e0825f0aa2 0x1e7c3e28931014a 0x12c0bb829d0f36) (w 0x85c155800905be 0x18243c14217802a 0x1a241e4829f0d12 0x140c30e879b042e))) (q (q (w 0x5dc14e80150012 0x1f43db42178096 0x63c3e2407d8f72 0x1e7c03e81450f72) (w 0x2410b804b0f36 0x5dc0b0801502ee 0x2ccc4ed4009842e 0x260048654802b)) (q (w 0x106c1d983f718cd 0x243dd404b80ce 0xa1c5468ae48013 0x5de321848080fb) (w 0x35431387370169 0x3c2c35e867d0df2 0x77c17383250652 0x18745ff827b1826)))) (q (q (q (w 0x1b5c10540b584be 0x36e59a80db0226 0x15dc2d48f151415 0x35a42898db8831f) (w 0x2edc34a4217884e 0xdcc38f869f0a9e 0x25fc0e9824d02e6 0x21f4033821712b2)) (q (w 0x5ce1c6838b084e 0x396410bc5f10b21 0x1f641c581730b5e 0x109c033891f1c96) (w 0x9ec3ee8dc482e7 0x8c44348ef68477 0x1b844ba8f0b046e 0x52c6868779060e))) (q (q (w 0x11142cf429d84be 0x66c1f383d110ae 0x17d47858add0fb2 0x25fc725887d16da) (w 0x2bc42138067037a 0xa0454c41bd81c6 0x10c09d4281856a 0x5044b78df50087)) (q (w 0xf2c239413b81ee 0x18ac78688390ca6 0xc1c48085b10bf2 0x3a845d742b784be) (w 0xb7c1a08a8685bf 0xc9412f84071bbe 0x38c15b82e70ea2 0x75435b86a085bf))))) (q (q (q (q (w 0xadc17382df1a9a 0xade12f8f0b01c6 0x89e6098307044d 0xa0e14180af0569) (w 0x192a16fc27b0fad 0x1eaa107c64f041e 0x22170c80500d6 0x136c2f6430b90b6)) (q (w 0x1d8c797431187a6 0xee43a2854d1596 0xc4455684cd1796 0x52c5e184e5093e) (w 0x1fbc3d08427149e 0x2422a87f50ff2 0x2caa18bc6370c86 0x1334750873f04b6))) (q (q (w 0x14ac24f8311155a 0x190c00484551786 0x1efc0d584270c6e 0x284051425b8a2e) (w 0x16cc031878b084e 0x200c21380090892 0x1e8c49c861d0c6e 0xc2c18b825b1006)) (q (w 0x19ac18b825b15e6 0x114429540a38616 0x109c31b86431786 0x1b9c539821a84b7) (w 0x398417386f30d42 0xc9419486830b8e 0x16cc02a805d0437 0x112430e842704b6)))) (q (q (q (w 0x96e0a586370012 0x3a051c0a30d25 0x1e6a036c06d00e6 0x31435040738616) (w 0x19fc2e3889505ce 0x52c5e184e504f6 0xe1c2a686ae8623 0xb9c4b587251796)) (q (w 0x171c2f68e6107a6 0x139424f866b0cfe 0xfd439286ae8667 0x17b44b582e70b52) (w 0x189c2e38a411202 0xccc33e867f1062 0x127c27287b704b6 0x19ac52784271786))) (q (q (w 0x2430e846908aa 0x1efc039814b0146 0xb440d640a38f72 0xd8449141ad891e) (w 0x3a04199cb1f04b7 0x2d2463d83830816 0x28c00486370892 0x1efc28b80a30902)) (q (w 0xcce1c183328147 0xd0e70980470915 0x1782049c0930f35 0x47a1afc26d04ce) (w 0xfe1d18e13007e 0x122c1a1803b023d 0x10dc38d4343807e 0x47c12382731b22))))))) (q (q (q (q (q (q (w 0x122c02380410076 0x24224861d0732 0x57c1bf403b85a6 0x40c007837b0f26) (w 0xd845fa87c515de 0x123423084b912f6 0x10042058d1f0892 0x196411e83bf1196)) (q (w 0x28c0e0848d08fa 0x1cc00484490c3a 0x28e12187c48083 0x33043c1411f8082) (w 0x1240a0815d0f7e 0x1261c188cb0746 0x1f0400784b917dd 0x714081810907e2))) (q (q (w 0x1efc0d384270afa 0x3643db87c3128a 0x19ac08f80490916 0x1cc19e80090892) (w 0x1fea024c61d0082 0xe0c62b4109954a 0x112430e80d90916 0x1a920d3c4270012)) (q (w 0x12f41de81630352 0x237406287cb098a 0x2f844a28b7f038a 0x9ec00484550cd6) (w 0x11a40d3804d084e 0x1041f68073067a 0x12408f87b70f7e 0x1234344821e8093)))) (q (q (q (w 0x12602080090092 0x42c30e80d3057d 0x1260248041059a 0x5ac0c588df1045) (w 0xa2c44b82a505f6 0x8c43a85a081a7 0x17b40f281e70b4e 0x100c34185c70482)) (q (w 0x6241548b73129e 0xd0c2458103001e 0x112430e835f007e 0x100a01fc2d30012) (w 0x6245158b73111a 0xccc2458103001e 0x109c01f803b16b6 0x7dc16c84490c3a))) (q (q (w 0x104024800905a6 0x284c03682b88077 0x10ac0c487910552 0xd0c01f800f082e) (w 0xb64224861d06be 0x11e201fc00905a6 0xd84571837b05f6 0x30245ad800f08ca)) (q (w 0x47c01d80d3007e 0x7dc16c84490c3a 0x24020804905a6 0x123c6198ba48077) (w 0x250410d403f8892 0x1ee402684270296 0x18dc2bd861d0f6e 0xec004803f0f36))))) (q (q (q (q (w 0x804002403f8f7e 0x1e8c53e8095145a 0x2422a87af0f42 0x7aa002c6930af6) (w 0x189c54280c51366 0x16cc59c824f00aa 0xc140a58d0d17ca 0x19ac3fd87ef084e)) (q (w 0xec00480050892 0x10601f830b0c3a 0x1340a589410621 0x201404d81228093) (w 0x171c2ec85ed0b52 0x25459c88410c1a 0x2421380491012 0x47e01d80d38d26))) (q (q (w 0x2ce449386271365 0x1408f80408247 0xfc185861d0076 0x28b410081228083) (w 0x29f418280cb012a 0x10440187f5104e 0xec30e830b000a 0x84a002c03f0d26)) (q (w 0x24141e2403f8d0e 0x119c0d9837706a6 0x1edc29584b914be 0x1124619898f084e) (w 0x224403a812f028a 0x24247803b0cae 0x12da020c0050f7e 0x15445fe8121017e)))) (q (q (q (w 0x169c2d487ab0136 0x15c422e8a9c817f 0x1eac04d852d0aa2 0x33dc2d385a9017e) (w 0x2421384490c3a 0x47e4e68b1e817f 0x1bf45e188850765 0x243437783fb1e2a)) (q (w 0x2db472c85ed046e 0x47a091c4270b52 0x47e04d812107ca 0x25a41e281230f56) (w 0x2fc30686270c7a 0x1ebc19e857b0cd6 0x2fe004803b007e 0x3644a28199073d))) (q (q (w 0x18742ec83970916 0x1f12090c0090892 0xec0048163807e 0x37c5f08264834f) (w 0x7142278a9b0dfa 0x16a42e385f3045a 0x19ac67b86830b62 0x37e213827b067a)) (q (w 0xf14091811f0f81 0x1834313863d12d2 0xcf430e866b01be 0xec2bd81210012) (w 0x1edc09080bf034e 0x1efc020803b000a 0x233c29687c0800b 0x1f1418280091606)))))) (q (q (q (q (q (w 0xec246879f0f72 0x14fa020c009000a 0x138426a8ba107ae 0x12344c980410d12) (w 0x24002803b0892 0x322c1ce88aa800b 0x6e430e8ae50916 0x2404980048083)) (q (w 0xec2248040817f 0x31434a40418012 0x127c02a84cd0e7e 0x293c5e185b300d2) (w 0x10400887c1084e 0x112422a861d0296 0x1417b80bf0372 0x1efc3dc80090076))) (q (q (w 0x12020c0050902 0x41a020c04102ee 0x1401d8041059a 0x1600480050782) (w 0x17d42f6824f0441 0x52c5278bc3084e 0x25ac5258e6e8083 0x10425c849f07a6)) (q (w 0x19ac2348a4f1786 0x2401d84490af6 0x1ee403987bf0296 0x236c738896a8083) (w 0x2f0c2958a41093e 0x6d42014069884e 0x5140a4811d0f06 0x19ac23487c500d2)))) (q (q (q (w 0xec01f800505a6 0xd52002c0090892 0x9cc0ae81b50806 0x143df403f85a6) (w 0xfaa002c04100e6 0x106224848d1326 0x16004803b000a 0x137a01dca731289)) (q (w 0x1a630e8d2116ea 0x171c0348a45100d 0x187431b83170d06 0xc2c00280090892) (w 0x20243498048817f 0x2fc083c7af0ff6 0x18dc03440bf8616 0x1a641387f5104a))) (q (q (w 0x20c46908b75123d 0x2fc12187af0ff6 0x24224861d00d2 0x1e8a034c0050616) (w 0x2a3a05ac7a1016a 0x2fe3f783050296 0x2fc0ef8049100d 0x140048455016a)) (q (w 0x1fd40ef8824817f 0x141858693017e 0x2aa05fc0690c86 0x32c49080c50972) (w 0x109c43e8a9f044a 0x11243d087f90472 0x9e40d182828157 0x12e44da411d8f5a))))) (q (q (q (q (w 0x2a7c3e68a991242 0x112430e866b084e 0x1416f833d0012 0x2423480ab023a) (w 0x2fc3df80050c3a 0x2a7a034c30b00d2 0x42421387ef0296 0x2ae224861d0f42)) (q (w 0x109c0398921153d 0x48474084490c3a 0x41c03480050012 0x14004830b0156) (w 0x1efc034800902c6 0x2d402487b880d3 0x1a432184550d26 0x14004830b0f6e))) (q (q (w 0x1c7c60583728093 0x2a640d086950c5a 0x122c06c8945018a 0x392c54f83830456) (w 0x1f343cd8067123e 0x18743358427009a 0x2416f844908aa 0x1a4024833d000a)) (q (w 0x1263df830b0f6e 0x1a648f83831691 0x22039c0670911 0x112403440938126) (w 0x1400480490126 0xe0c12d40498f7e 0x18740048b5d1466 0x109c54f40698f36)))) (q (q (q (w 0x1400484490c3a 0x28c034c0691272 0x28e5bf8a988127 0x12602481c300d1) (w 0x2dfc5628ab31531 0x21f41b08b1f0972 0x24335842714ae 0x24c024800500ce)) (q (w 0x1c9a024c069067a 0x24cc38c40698d7e 0x1243df4093858e 0x594637800e8093) (w 0x1aa43d687950eba 0x3641d880650f6e 0x1a74200840d0382 0x264c1c1897b06c2))) (q (q (w 0x11842678c31078a 0x123430e823d0cb2 0x1402480090892 0x145c02480090782) (w 0x11242478c30800b 0x2ae18287b88093 0x109c05ac01316b1 0x14ac3e384ef0f76)) (q (w 0x2fe00284271786 0x3ca083c0050f8d 0xe0c59740f38372 0x42602785bd0766) (w 0x47616880ff0249 0x345429a411f80ee 0x42408e412188b2 0x2641b18a568213))))))))) (q (q (q (q (q (q (q (q (w 0x39842f982071942 0x1eda04cc32f0662 0x146c0d58091023e 0x4245894091828a) (w 0x14843db84e5028a 0x3cc3e14109817e 0x1e6c3dc80ff1e0a 0x24443d81090f6e)) (q (w 0x2f1a048c0bf020e 0x42c15d86170372 0xb3424b846d0c4a 0x43c49c849b0f6e) (w 0x24605f851b0122 0x42604880051b6d 0x1e6c3dc88930241 0x47605f81090a46))) (q (q (w 0x13a427785210131 0x24408481070ce6 0x367408e8bdd017e 0x4c22d40918f76) (w 0xe1c02f8a55077a 0xd3c1d683b5078e 0x15c4014836106fa 0x12ec25440138ae6)) (q (w 0x295431882ed09d2 0xd8c1b5884d0eca 0x2f2c2c181cd076a 0x39842d380130a96) (w 0x17241128d91122a 0x4e21385550472 0xa6213870f12ad 0x130c11f88ef175a)))) (q (q (q (w 0x4e321801280bf 0x1f0c009805f0f89 0x1404887c7062a 0x1f0c70087c08027) (w 0x319a009c0910026 0x97c61540999172 0x171c3668057029e 0x2d946b6870311e6)) (q (w 0x14ac2928a2109d2 0x15442aa857b175a 0x2d62e780b5084e 0x36441c1843903a9) (w 0x1961308cf500ca 0x157c21380b518cd 0x2d449c8072816b 0x18843dc805f04be))) (q (q (w 0xc741d3407388d2 0x3fc16787530f8a 0x1e0c0398b13016b 0x1f1c02f87b70abe) (w 0x1ce00280910026 0x46c3c180b50d21 0x33c3e080650f36 0x17c3e2807305e6)) (q (w 0x146c00287c70f6e 0x155a009c0130122 0x6840fc406582ea 0x32845ac816d0d4a) (w 0x1b42039c4c10976 0xed40a7805711e6 0x339c0398419170a 0x15e06780c908b2))))) (q (q (q (q (w 0x19cc6b682791441 0x2eb403280c9019e 0x196213852509d2 0x19447789b50051) (w 0xcac02b4029975a 0x4c06880050f8e 0xa43e340578122 0x4c002846900ae)) (q (w 0x9346c840138122 0x6e415d40578ba2 0x1ce04d857280cb 0x1ac205ac5150a1d) (w 0xe3c54940bf84d2 0x741b940c9870e 0x30f4296800e81a3 0x30f2084c4490c42))) (q (q (w 0x140422f411b8c42 0xdac45b411d89f6 0x7fc0438962823f 0x61c00781c91d76) (w 0x9cc04d85510a5a 0xc0418486f2810f 0x48e01c83b28243 0x2d2430b804318f1)) (q (w 0x17246c840439196 0x56c021814082c7 0x9840b1404381fe 0x5b6197820682c7) (w 0x4720bbc4310a8d 0x30b208ec501177e 0x4d207ec00f01fa 0x69e2748b6314ee)))) (q (q (q (w 0x10ca0d4c3c11045 0x18a427684bd098a 0x13c41b387128357 0x1b1c5a98e628367) (w 0x14cc6de83bd018a 0xef20dac0e3084e 0x38c57b86c70a66 0x71616680d68383)) (q (w 0x25443182011459 0x186c28d84e509d6 0x1ce2a88072812b 0x26c2ca41c98b4e) (w 0x19320e6c5510372 0x77e314885d1192 0x10fa0f3c0c30e15 0xb4403241eb85a2))) (q (q (w 0x18440a18c7a80cb 0x187c15f828f051a 0xb4415d81b10372 0xb44322414381ee) (w 0x39ec23041f78926 0x84e42a880683f3 0x32455f8723166d 0x109c09a84e916ca)) (q (w 0x13a4064421b93ba 0x230c65e8c24843f 0x14743a042218ffa 0x8de5788bd68457) (w 0x1e0c0278103010d 0x295c084811b0142 0x15d41b080b51662 0x1ee43e1809b0aa2)))))) (q (q (q (q (q (w 0x1efc3e280878892 0x2b4561423d8f82 0x17d408480330406 0x169c05a8a571246) (w 0x15442ba857306c2 0x1ea43d584270136 0x9ec24c823d0f5a 0x23e2084c8dd02d6)) (q (w 0xd8425c8a57022e 0x1efc224897b08c2 0x15442078ba4847b 0x1eb43d587af0136) (w 0x4243de8449047a 0x7260e48e1e8213 0x23740b587c70f86 0x16ec1988c96847b))) (q (q (w 0x42211fc82f065e 0x64084823f047a 0x3a0c413410991ba 0x10ec1fe8461106a) (w 0x361c01c84cb140e 0x38c24c82b50462 0x155408484690166 0x9ec06288dd0032)) (q (w 0x20bc1d78822847b 0x8f446e80190212 0x1a6c09182b48213 0xcc43798a7316a6) (w 0x48e13d832f084e 0x31446e80190f8e 0x1efc08488dd02f6 0x30c09141098f36)))) (q (q (q (w 0x48e06280cb084e 0x1f1a11ec0390cf5 0xea11fc7bf0246 0x1cc201dc6f31cce) (w 0x1bdc26284bd1b5a 0x18a418089e30b52 0x42411f879a8483 0x205c00c83ae8213)) (q (w 0x8fe06788dd101a 0x24411f812305f1 0x48e08483ab0212 0x1e9400180130f4d) (w 0x42608481230f52 0x8b419289410075 0x32c1a388dd0406 0x2504194803a8247))) (q (q (w 0x32c091830305fa 0x42436a84a70296 0x17247308b8c8077 0x641988427065e) (w 0x42613d80c511ba 0x86c213832f03cd 0x39045b241238662 0x115409141e794e6)) (q (w 0x195440641098212 0x1f1c10e81090122 0x1a8448784868213 0x52c06580c51282) (w 0xeea084c1090652 0x640628b8d041a 0x1bca091c27b11ba 0xcbc481833107b6))))) (q (q (q (q (w 0x81470a42038b92 0xec08487be840b 0x9942fa403b8f36 0xe54541855d17c2) (w 0x1a6439486fd084e 0x20c4166843e8213 0x2cc27687fb1012 0x640848a9a8437)) (q (w 0x111a084c0c50536 0x1b5c2a78603094a 0x1294573417f82fe 0x156c2fa860304ca) (w 0xdc5f083650aba 0x42402a8a570766 0xa6c00c80c502fe 0x1c4c318827d019e))) (q (q (w 0x13bc33a4037884e 0x131430541098b9e 0x13b4711821b1c5e 0x1c4c3188109006e) (w 0x108c1de4037884e 0xa6c00c86a51536 0x2eac01b417f818a 0x188c0e64037884e)) (q (w 0x1f0c3e087b70437 0x8742d68560843b 0x171c764829b0bfe 0xde21380371cc2) (w 0x7602e801d14ad 0x30c1728bab0e25 0xde01d8427006e 0x13bc39683cf0729)))) (q (q (q (w 0x3b6c5e18eed1546 0x1760a58427149e 0x8765d184e50b65 0xde3e3805d006d) (w 0x1761c780550765 0x263471b84e902fd 0x2eac389863104fa 0x109c02e85c91cc2)) (q (w 0x5fc172871282ff 0x109c2e48bab1cc2 0x24541e98aa282ff 0x52c2e48a4f1786) (w 0xec01b87c702fe 0x2f0a01bc79b0f7e 0xee0338a8903ce 0x19cc0628e61080d))) (q (q (w 0x122c06c82b5065e 0x147c01487bb0892 0x247c1c1842709ca 0xa6026803b04f6) (w 0x2f7425c8b1f1b39 0xd843e186210052 0x1ef42c0806714ae 0xa601b87c50b02)) (q (w 0x15c014832f0ad1 0x2af45e14029806e 0xa43db403b884e 0x13a42778aac8053) (w 0x2f0c47c8e41019e 0xd445a4405780ce 0x109c490417f8216 0x15e5ee84b900ae))))))) (q (q (q (q (q (q (w 0x15c0f3c0130f75 0x247c1c1817f09ca 0xdc3e280b30f7a 0x32c37840298052) (w 0x2f7425e8057831e 0x18a40338c0b14ae 0x15a0bfc91f0cc2 0x302c330817f09d2)) (q (w 0x247c014862900be 0x1f1c01b806714ae 0x33c3178aac8053 0x247c1c3898d17ba) (w 0x295c2e4891507a2 0xb94524405780ce 0x13a4431876504fa 0x245473083d100ae))) (q (q (w 0x109c1128a570b92 0x1f1c48f838700ce 0x277409a821e80af 0x15c3e38427123e) (w 0xa63df80370052 0x1c94350823d03a5 0x26d432786f70532 0x15e1268e4c806f)) (q (w 0x342014c0290f35 0x282c1ca82550b52 0x130c391872b0dee 0x2d945b184e909da) (w 0x109c5208bc30a56 0x140c8405f8c52 0x34601487c50012 0x39bc06f83611e75)))) (q (q (q (w 0x1fcc4b5861b01a6 0x14004866b103a 0x2f0c2728a410c86 0x34e47c84bd0972) (w 0x12f45e18a410369 0x126406987b711f2 0x34e014800501a2 0x28a06fc0050f79)) (q (w 0x52c213827b1976 0x19ac28f87b7136a 0x28e01480d101a6 0x2f7425e84c50381) (w 0x34406f80a30f6e 0x3b341c040a38052 0x2a43e180d38f72 0x1424c800901be))) (q (q (w 0x23e425c80a30052 0x1c5432940a981a2 0x714166831f05f6 0x1428f89390c3e) (w 0x12e40694135828a 0x243e1813517ba 0x109c01480050932 0x2a40a580a301a2)) (q (w 0x2a632f88308147 0x26d2069c1910f89 0x1f342b441359376 0x5cc3f9417f884e) (w 0x5cc3de417f82fe 0x34409a817f0556 0x11543358a5706c2 0xa400284990012))))) (q (q (q (q (w 0x281a051c0a300ce 0x16941b881bf022a 0x109c65383b309ce 0x1406887bd0716) (w 0x2df2014c0a30052 0x9ec071894107c6 0x3462218d468147 0x2fec23b841b0842)) (q (w 0x2514118834b0766 0x45607180c5022e 0x2c8a014c0290f7d 0x166a0b9c3850836) (w 0x281c5e5844312d2 0x38c1ec8bfb108a 0x309c422417f8716 0xa43cd418f8716))) (q (q (w 0x16bc3b985f48053 0x147c6de89b51976 0x1b440a7817d0fbe 0x109c13d804d03b2) (w 0x313c04788dc836b 0x1e4072858b08ea 0x21f413d804d0476 0x12f45014079884e)) (q (w 0x1a8c2d78706811f 0x70636687570d9e 0xedc0e2c3850d5d 0x70636787210382) (w 0x312a10fcd110f89 0x134440042259a22 0xe40288e44845b 0x4444a28d87086a)))) (q (q (q (w 0x14619880cb018a 0x1be43308c9f10fd 0x2174392830d0bce 0x2e5c47e8327065a) (w 0x18a44b483050d92 0x14619580508223 0x226c26a81cf0f85 0x36742468449095a)) (q (w 0xa5c19c41cf8052 0x19ec01c84c903a6 0x1c8c399869b0e8e 0x31403386f30dee) (w 0x19c6058969006e 0x73c3de41d3818a 0x34441018c4a839f 0x89211dc4550a36))) (q (q (w 0x8ec0f982050246 0x367422a85c90a36 0xa43de851b061e 0x18440a4123839e) (w 0xe3c460867a80c3 0x32c06281170d42 0xc9c37b8725019e 0x7ce116881e822f)) (q (w 0x81600f856f0ff9 0xeca091c1230f8d 0x13d406483f30786 0x16a43148e6b13ba) (w 0x31406785c914b6 0xea454181188193 0x1c4c5d58677071e 0x80c06485dd0602)))))) (q (q (q (q (q (w 0x33c06580c50222 0x33e314896913ba 0x18a44b4832d022d 0xe3c2cb4117819e) (w 0x1c4c5d586770856 0x31406485dd0602 0x33c08b82030196 0x1f1c4ee862912d2)) (q (w 0x73c01481230a36 0xe3c0d285868193 0x32606f80c8819f 0x2ce06480b30f89) (w 0xbe406fc05b1069 0x44c1c8411788d2 0x33344c186c70247 0x2cc1c585c913be))) (q (q (w 0x32c0648003022e 0x14602880a28167 0x1bc439a8a370761 0x6cc0708bde822f) (w 0x69631489691b12 0x6ce0018c0b022d 0x1cd437985af0879 0x25a402a8b5317be)) (q (w 0x2e040d940558c52 0x1440d280551816 0x1461ff86290006 0x25f413e873b0671) (w 0xc01b81b303a6 0x25a41ff80c50196 0x18a40338c0b00ae 0xb5c7298a0a806f)))) (q (q (q (w 0x302c01b85a9006a 0x32c028806700ae 0xd61ff8629018a 0x4441a2897d10b9) (w 0xc01a83050d92 0x45405140358c52 0xe1420d83b2806f 0x14600187d51b52)) (q (w 0x18b421085af042d 0x19c00181b3022e 0x127c16b405582e6 0x1445a987428147) (w 0xd94695862b0992 0xc5dd85a91366 0xd43e34111860a 0x32405980290a36))) (q (q (w 0xbd41e181b2806b 0x18a41ff89df10c2 0x19ea08ac38b0006 0x4543e3411788d6) (w 0x32c06280b3006a 0x23ac00440358192 0x3092059c0c9006a 0x13f43e141158d12)) (q (w 0x9bc1a641a58f6e 0x34012844b0fd6 0xa444ce85d91b8e 0x14b404d81cd0b46) (w 0x360dc861b0aa2 0x19ac28d80370349 0xde01b87b6804b 0x2ac3c181470f71))))) (q (q (q (q (w 0x19ac01b4147804a 0x4443e040378a36 0x11a43e187b9001a 0x940a380370012) (w 0xd4014851b018a 0x1e0a006c0b30192 0x9600687c3053e 0x18ac21886490c9d)) (q (w 0xbec5268055093a 0x32c33582dd06b2 0xde0b48689018a 0x10c427084d5130d) (w 0x943e1803708fe 0x24059800d0d12 0x9601480c9006a 0x11cc3018be90e6d))) (q (q (w 0x15431584430bba 0x383c6e48299052e 0x2b2406280cb00ce 0xd4335800d004a) (w 0x63a006c0b30192 0x15ec335822101b2 0x324059800d02fe 0xa401a86890a36)) (q (w 0x1e0c0b482730692 0x262401480350d12 0x96064800d0716 0x24a42e584571b51) (w 0x27644c18a070bba 0xde1c58003108a 0x48a02ac113022d 0x38408886c70196)))) (q (q (q (w 0xc05580370f72 0x146c012838b1a52 0x3405980c90052 0x26d40cf89f2804b) (w 0x228c4b485e50bd6 0x18546a3862b13ea 0x12cc0b98b230842 0x341c58d29004a)) (q (w 0x32401a866b0166 0x3a006c0290a36 0x343cd40258236 0x3946c4859e801b) (w 0x23742d78849088a 0xa6314827b1c3e 0xa201ac29900fd 0xa61ff8035149a))) (q (q (w 0x25a405b80570e25 0x54436440358c52 0x11d40688476806f 0x75422983a91e66) (w 0x2a1420d84210462 0x97c7858c130132 0x524214821c80ff 0x2de08387bc8167)) (q (w 0x1ff2062c10701a5 0x207a064c7f3000a 0x204a065c835000a 0x1440040d18026) (w 0x18c05940e19016 0x206400288288167 0x44e09887fa8223 0x416082828f057d)))))))) (q (q (q (q (q (q (w 0x104469883fb106d 0x19bc0bc85f70bf2 0x3a4c46e80e51976 0x325208bc30904f6) (w 0x29f400c80b98172 0x8aa091c27b1d26 0x21144ec89290ce2 0x3c5a098c0030716)) (q (w 0x2b0c48581478456 0x2bc001838b033a 0x8d41d641498262 0x77a0a8c41f098a) (w 0xc1400182d510c2 0x45c503866e82d3 0x20b208bc38b04f6 0x20620bcc8230ade))) (q (q (w 0x184407417f83e6 0x141028828831f 0x206a065c0cb02fe 0x1fc20cfc82f000a) (w 0x3ada0d2c8110b46 0x2417c41b38a2a 0x73e08380d3039b 0x5fc001805b00c1)) (q (w 0x32c070417f946a 0x74e00487c68197 0x1f820efc009102d 0x2d846584203898a) (w 0x29342bb8240840b 0x104a10bc62912d2 0x396425c816b0b4e 0x3b1a10ec9b504aa)))) (q (q (q (w 0x25a2110c4f317ce 0x233a112c7d70bf6 0xc216422d860a 0x34845a08a148463) (w 0x3ec1d042359822 0x16f4093406580ca 0x124407c815b1aee 0x1efc3e187bd001a)) (q (w 0x3ce079800c81f7 0x35a11dc1590019 0x80449340d785a2 0x5ac00c80730b8a) (w 0x190c1828b1511ba 0x8f600684930aaa 0x1fea022c4930089 0x7dc47b423f83ee))) (q (q (w 0x343df83051c3e 0x3ec3df805b047e 0x335a11fc32b001a 0x56c3dc889107be) (w 0x8fc00687bf0926 0x8fe07d8469035e 0x11a4089822d0fed 0xc0fb81de845b)) (q (w 0x3b240ed4241801a 0x1f2c25c8541082e 0x237441780190a16 0x124c18288cf0652) (w 0x56c00181df04f6 0x76e00680fb0f7e 0x342de80750ecd 0xc43098b5e8487))))) (q (q (q (q (w 0x66473382910072 0x3d44a283250652 0x34121812701b2 0x16f40f18de481eb) (w 0x106c39841e3801a 0xc465f83b30886 0x399c3a88a0d0072 0xc9419482e705ae)) (q (w 0x36442f89450022 0x37c407a81e3024e 0x56c0ed8835105a 0x904116827b08d2) (w 0x8fc0ef805b0926 0x3ec00687bf0006 0x202405588ce8023 0x59c0f04031900a))) (q (q (w 0x3424980308073 0x16c00887c70072 0x1efc001823f03be 0x7b2008c0fb001a) (w 0x1c2058dc71aae 0x188c0dc821b0b46 0x1e2a8809b05a2 0x13c3cb83611379)) (q (w 0x2c54093829511ae 0x1a018c15b10be 0x25c41a3400781ae 0xe6006814502ca) (w 0xa5402789bd0f11 0xe442f800d024e 0xc1458a88d706c2 0x16c2a8809b0226)))) (q (q (q (w 0x1c19e84930a5a 0x3ec23480110f7e 0x1efc008823d001a 0x11a419e80070062) (w 0x14b402d85510136 0x3ec3df84930022 0x4a40064007801a 0xe60ad800c8063)) (q (w 0x2244018c85f0061 0x124c00380390f72 0x4400687bf0a5a 0x102c032800c800f) (w 0x15543f381a50436 0x2419588168073 0x44003803900cb 0x2ae07d84690006))) (q (q (w 0x26f40be801b1c71 0x13c03b8c0b095e 0x205c3148469001a 0x310a027c0030012) (w 0xb6c027812501b2 0xcc422786e51212 0x22c432088910b76 0x205c01c80ab031e)) (q (w 0x155404d80070012 0x3400184690022 0xc2003c7c301f6 0xb44657401187be) (w 0x1edc0dc8031801a 0x3408785308073 0x340878a7d013e 0x67414d404f800e)))))) (q (q (q (q (w 0xe204fc00d021e 0x13c3e240ab8656 0x11542bd80b700b6 0x6fa01cc0ab0072) (w 0x3408781b503b2 0x39c04f404f800e 0x43c49f40ab84f6 0x9ec14d8019001a)) (q (w 0x1c026804e81af 0x39e01c87b8809f 0x115401c804f016d 0x1fba027c0c50af6) (w 0x13c43d895d195e 0x316006810f0072 0x3143db81fd0f8d 0x316234800d009e))) (q (q (w 0x38409e80f31041 0x3402780c50192 0x1a341ac404f8072 0x146c06b815905f6) (w 0x3444884ed0cd6 0x16c0038455018b 0x15ec01c804f0f72 0x13b421f87b681e7)) (q (w 0x21ec2bd8007009e 0x34087803901e6 0xe426b87bc8073 0xe600680e71122) (w 0x15ec0038091035e 0x80c2b340398072 0x13ac27386f90e62 0xc1406b832505ce)))) (q (q (q (w 0x43c19485311be2 0x11543dc827b001a 0x8ac2a683dc809f 0x1a5c1d68153079e) (w 0x3408784eb084e 0x109c34b40e78716 0x2024073808d01e7 0x34087804f0152)) (q (w 0x13e02d84550072 0x3408781170245 0x202046c0070f72 0xf1403b808906f6) (w 0x2c543cb804508c6 0x3b244168249082e 0xabc05c817b041a 0x237400c86b30b8e))) (w 0x3a4c1c5815b0ee2 0x9ec0468809106a 0x34249800700b6 0xcc04f0f7e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,712789),(2,2089175),(3,56081535901736),(4,2089172),(5,127008962437172),(6,1245237),(8,4564077015301018296108646035529768),(9,968390474627457077),(10,14942245535912384790553),(12,529902719198154462350342004776),(14,53328797179909),(15,139103321989175),(16,7969822192894410432658),(18,8523395679382683140228),(19,14228693133),(20,21104029986854781385151059102263484440),(21,8449626707038510841989),(24,100616454447144),(26,2576175530970819406794859062140969),(27,314474552452417172253373038608),(28,15502581800),(29,74356870952060640165101593),(30,574460400068223070638363279400),(31,9408879915218397200424),(32,127008694264021),(33,69521536662591673902243881),(36,118211795853465),(37,43435071709209),(38,794629),(40,37782658537656748597764104),(41,216195324518277127),(42,30226355602175408113639428),(43,3154452488),(45,16980287575),(46,56630217744391),(47,2576175535504770908743280382804000),(48,1013426472713093184),(50,116553870221367),(52,2662677),(53,12953264180),(54,80274080735272),(55,84121834545192),(56,101166076813364),(57,1062976521021718568),(58,84121834528808),(60,20937876474999546314319611120289390616),(61,1108003718115303476),(62,8449577163045234466868),(63,20937876472523665534745553622008143896),(65,572010484829167641),(67,344403809019161198058014748636113753407513),(69,56630687481875),(71,68725987041367),(72,968390474627194920),(73,8449577165794013757492),(74,348491517555118647518522273218116016619566),(75,66498778963805882869735494),(76,38084115089678477772029993),(77,128108608659496),(78,4686035995257477693486),(79,3099323249501260668934),(80,10805051408),(81,3726661187688292597764),(82,828731057691598900),(83,8154397735417671721012),(84,126458199507046),(85,3210111804183201357847),(88,8412152194057900466201),(89,9076766473640214732817),(90,1031446924644491461),(91,1032278),(93,69823915677937673894011027),(94,139652808810556),(95,6457081081462711713832),(96,609138438975003871652071530521),(97,5369208877),(98,5111645103362358936594945096982568),(100,100064014549046),(101,567521729212760128),(103,60480052076551),(104,8486470664381356843061),(105,14363041916),(107,3468379745208492286005),(109,30225174866423560580309015),(111,1144031411797196887),(112,105561572687936),(116,571990867366727629550089830422),(117,3172948079714691497988),(118,688378080897443154994013593618),(119,972878685320454184),(120,9076626847212118368308),(121,31133418915270407737245712),(126,609131789255712106652380577924),(128,100609676443681),(130,1108003718182658195),(131,1761406),(132,69827176439887),(134,968374534258720808),(136,123153758814294),(137,117659959001142),(138,140203706294465),(139,37782732284079753585336344),(141,1040453574143393927),(142,8449622218285310992597),(143,46734613094405),(144,1783494176009527342),(150,3320765255824458596401),(152,37782732342649640767160342),(153,9298023808193461969043),(154,7969952814323684827189),(155,2576175541549399997815824071360544),(156,68010194893609953062494260),(157,77077507502606249610125353),(159,311998672558313855190858825769),(161,1148539963052335144),(163,2089335806503861741633366340976691),(164,1393936787860652929460470565784345223610171398),(168,563003284903215164),(177,572013784034779153),(180,38388006922706447701123125),(182,314470018390293304536019042320),(185,47834057744409),(187,77379554490088415019925649),(188,8412584592953274302560),(191,1139528361791193152),(193,1040457420956401704),(194,95118829854760),(195,9335097462319832473640),(196,90718635196456),(197,125905154768936),(198,119989651124386389173518340),(199,954831297166606400),(200,16980295893),(201,125905155432500),(202,1139534413736378420),(203,1026915284114505769),(206,378322711275036678),(207,125352782102614),(211,123325376035417759622635615),(212,8412683688641710293088),(213,314474552489436779885076365356),(214,8486470664936548933672),(215,1753300),(216,100617059360808),(217,968387730076778641),(219,100616522227752),(220,127005875298344),(221,127004801294376),(222,20771256480105547841746350404725448729),(224,48020917240855987138622875717792825385),(225,12952436760),(226,97926681129459057500479564),(227,864792845494951977),(228,69823915430190760080146472),(230,14363033726),(231,1032316),(233,1736830),(238,563017030140862524),(239,14228111444),(242,6789194543930004275240),(243,118211727859765),(244,8560081975006121230376),(245,69822218280196380820168744),(247,8560118009300698333224),(248,101715093651496),(249,1013427572224737344),(250,29017724957491957525307436),(251,1013427026428895272),(252,990910679573184716),(257,1837537373954220110),(258,68725651185709),(259,33248411806716360908931088),(261,88255274414892394825711620),(263,68727664771117),(264,828731057691656244),(265,8486367034860347514944),(267,4686036000207494619177),(270,8449568160240133169205),(271,123709488275580),(272,69827377684559),(273,5903611202507966890092),(274,68723033874473),(275,824227455647981609),(276,1013430876934627473),(280,83571205922840),(282,534855081420057012384339238953),(283,240186664635974776323169419286),(284,56631358726151),(285,12953329717),(290,138554371514557),(293,100616321048628),(297,562985690569449504),(298,68723436593188),(300,123617277034373528068292625),(302,436884902009708561),(305,609136020865042665324292497545),(307,106114751782952),(309,572025879065796695),(310,106114751766568),(312,9445602255585867341876),(313,106114751537192),(314,1107991623487504436),(315,6752197450444522815529),(320,38083524748825525051768854),(321,3691298835),(322,4686036005705858367546),(323,12282388532),(324,12550823988),(325,12013690932),(329,70126147164364874680680500),(334,37782510923156366561714201),(335,126996344676369),(336,4649043430118823223321),(337,103366442500148),(338,101167016476724),(339,103366039732276),(340,103366442385460),(347,311998672373945497493923242009),(352,74357239914028594581651601),(353,1107986675685048372),(354,38388006958739093010702380),(355,106115288719412),(356,101717106917416),(357,101717107744820),(360,101717107744808),(361,106115287646248),(362,572025879065714767),(363,454915245249576964),(367,562980193548214313),(368,1026875694917255192),(371,222105711337516),(372,68010010318065780465770537),(373,59380405968901),(375,10805780496),(376,215419098289421144135301373970),(378,69827377602630),(391,69827310649391),(393,7969952775289411379241),(394,15638249513),(396,8560320698773867495464),(397,139101174472756),(400,391835709717291015),(410,572025879065714753),(411,215426957303318770511025160196),(413,103366375186484),(427,572013781216206870),(430,869298093181796392),(440,37783433332435240813781017),(457,463918594066161671),(461,9408852904618971553945),(466,423386199232225349),(478,224306412503116),(484,9445881518899704086700),(490,123708950888593),(500,16913375373),(513,106115557081140),(514,74356907868122318575288452),(516,1139516819603095592),(526,53332488675407),(530,563003284902903825),(538,1819524076835102773),(542,8523710511),(555,68727664648262),(567,12214853697),(568,56631359103055),(573,65289853135170858824146985),(595,1144037457097400375),(600,103914922811493),(601,463918594938707993),(602,631425590848654813878047637545),(617,7858736364898371633231),(619,968391030826533017),(625,869295343665209384),(635,866596112205286806849086701590),(639,9445746396066469290144),(648,140754603131099),(652,1148531715171598481),(660,53332153065504),(663,1031443076353794181),(667,8486502191785355509910),(669,1031442526463271045),(673,846777893941313576),(674,7969952790685661167656),(676,123153624596567),(684,9408668240540165390376),(687,15368265745),(689,68726859538480),(693,4686036001306335174700),(694,1031425482018947112),(695,139103321989303),(699,563005482315669545),(700,1148524020133732499),(704,2072663),(706,88859848194340626935234600),(709,47834259382294),(712,2555893127714692444202957944504361),(730,37782916742514940358017068),(733,572025875844210733),(734,84122438541352),(735,2576175533691123951939648359972910),(736,563005485335617581),(737,9076667382909312073768),(746,1044961018638082147),(750,68725852823612),(753,1842018980529963033),(756,9445746381770670088244),(771,124806919282838),(780,77379554494590914934702240),(794,1148555359436914863),(796,65289927183388373549121576),(816,69827377619015),(822,135802035404852),(827,6912786479),(829,11953940565910712549380),(832,1135032458745126981),(843,31133049948863736154619920),(845,218254266122244),(847,213858904293420),(852,463909248217456662),(854,2576175541549400078894363406999606),(857,495452589698629687),(860,3252501),(861,463918594066292761),(865,3252503),(869,1787976884513071108),(873,3318049),(877,3252517),(879,123709756711065),(883,3252519),(888,30226466282644251840389124),(889,217707194990636),(891,222105241501740),(892,224854020571180),(896,3350833),(899,216060075294796),(904,27203708975713413387976720),(914,3318085),(919,30830781623002576042795014),(920,222657145061452),(922,217709342736460),(924,216060880781411),(925,222108194734179),(928,247617327813474943094565208134),(932,16980386005),(933,1040455223477985412),(938,71939609662750368669941799),(940,1139534415212847257),(944,69218973125751846554542140),(951,454900949786730537),(956,1837537373954170912),(958,1819489987612565536),(962,17593863946245),(963,314474552415622775944287592494),(974,572025878931587117),(996,572025878663061551),(999,486440442641662031),(1000,2535568621801959056138523656634372),(1002,68726255362056),(1006,391843407506776071),(1010,8523409190181364228249),(1013,77077544414123640489361580),(1052,7248404528),(1058,56631157776406),(1061,972894630184984677),(1063,571990691472113708),(1064,563017030140936269),(1065,55529900974121),(1070,69827377725500),(1071,10268893316),(1072,69825901322327),(1073,3320765255823988736044),(1076,563010433339367465),(1080,1148541614803321025),(1081,436895898266837017),(1083,1148519072331612310),(1084,463926289976598566),(1086,68724845813801),(1087,69827377872990),(1088,1108009217821393049),(1089,314474552231123811110050258985),(1093,101167016550452),(1096,106115288473640),(1099,103366442246196),(1103,1148555906575171636),(1106,833250047327371304),(1114,123709488152729),(1117,1148557008301629628),(1118,9445881507353825247385),(1119,981903480318476494),(1122,30831113673404202118209561),(1126,311993534660586583251208470569),(1127,972894625889820732),(1130,2140029502323630850052),(1131,9298203974172413624516),(1132,139100905914420),(1133,117112082825309),(1134,32989040255012),(1139,68727664648261),(1141,14295203927),(1142,35735805804561),(1143,69827377856604),(1144,3099287214106366590982),(1145,218258762801158),(1146,1026926273861558336),(1153,60480052191239),(1158,38085258954455229361668140),(1160,103365100068916),(1161,68726725025851),(1162,7382859873),(1163,68726255263761),(1164,77380661434328480975609908),(1165,51682885623830),(1166,6510133256),(1167,53331011903513),(1169,6510133316),(1170,563009333827764284),(1174,55531042111558),(1178,68726725288027),(1180,105559626096665),(1184,30238717452295),(1186,30240126844950),(1191,124806919127092),(1197,9224480046622218576019),(1200,8302025743848871223449),(1206,1148553160883421371),(1209,67103426606785558450725006),(1210,1842040971433844782),(1215,26391030841369),(1219,1148541614803255489),(1222,69827176489054),(1223,8523368657784918974599),(1224,8302034750498168823961),(1234,38387490413869084560539692),(1235,6789226047682825166935),(1236,314466089934835922396606816260),(1238,69825901404198),(1239,314474552489441285133971152949),(1240,9445746394417134698656),(1241,68727664844860),(1242,68725651234869),(1244,68726255288356),(1251,56631627538470),(1254,1031444175731146949),(1256,9076811516241478590614),(1257,56631627538511),(1258,968380035038887988),(1259,56631157776422),(1260,56630687973398),(1261,222656809082886),(1267,106115556671540),(1269,69825901379671),(1271,7248150545),(1279,1044961022799487149),(1280,118210453495860),(1283,67625804152854),(1287,116556621946973),(1289,1153027619828146228),(1290,495452588557656105),(1292,69827377618992),(1293,83572548050968),(1294,1148524020133584948),(1297,84122438606985),(1299,1148519072331612313),(1303,139100905013300),(1304,6913040431),(1305,118211795779737),(1312,68725986926624),(1316,454896551270432809),(1321,8707908163813707497606),(1322,3136320334185749331972),(1323,6510116872),(1325,69827377873004),(1326,6936804489577739493428),(1333,4575067281746565644332),(1336,463924642386993193),(1338,572013784303329321),(1341,2361457992901419450412),(1343,37782916774043436552929324),(1344,495452590638030889),(1348,22542136057878),(1351,35738154770464),(1352,118207634522244),(1354,972895730905170073),(1355,463901000940683289),(1358,1040453574210543748),(1363,572010485097603104),(1365,463926291654434857),(1371,25389656068923175989297158),(1372,68726255534148),(1373,1044961022799544429),(1376,8302007727800624390277),(1379,1026926276545781801),(1384,69827377799228),(1389,59380406231045),(1390,378330957209452548),(1391,9335043396577402855492),(1396,4686036000206689501237),(1397,37782658488108904211660844),(1398,55529901105197),(1400,53332421566486),(1402,56631425687559),(1405,463924644199129120),(1410,59380540940356),(1411,58035007166108944424239156),(1413,55531578957860),(1416,118209782366374),(1418,1031448024223228109),(1419,959351393092788276),(1421,33551454981413505302192172),(1423,120960709206212),(1424,1153061707843379407),(1428,68726255132717),(1430,378340305340129286),(1432,53330877554705),(1434,2751774725),(1439,999917878962077719),(1443,972895729965531289),(1451,1026939476592181380),(1458,1783495277937418316),(1459,14967038156),(1462,68726255386672),(1473,1112492474402897972),(1475,68726255534157),(1483,563017030878896181),(1492,572024229395554372),(1493,8523481135),(1494,69825498677327),(1502,123709487784007),(1505,6510329888),(1512,56630687957060),(1513,972878685320454279),(1515,3320765255824458571820),(1516,67102983830884593691656326),(1518,6510329948),(1520,53327991848977),(1526,68725986664489),(1529,869298094659272849),(1530,4563607569),(1532,563000535318634528),(1539,549493036112338997),(1541,68727664648200),(1544,572013783833567273),(1547,9194487876),(1551,116010826104884),(1552,10805780576),(1553,69827377618952),(1558,9076770979996205965462),(1563,9076798002144061571207),(1565,37782953514402599168942084),(1567,69827377872997),(1575,38083524775852071021019158),(1581,140754602827983),(1582,968379483134885942),(1586,9076798003793396162695),(1587,60478508769321),(1588,562985691106394148),(1592,120960709206169),(1594,1108005919353659542),(1604,30829748465705265861550086),(1612,1040432681274720422),(1616,4685878361574743662636),(1623,101167352037529),(1636,1139534415213011097),(1646,56631157776439),(1650,572025879535558743),(1651,53330877685777),(1661,463924093771915289),(1672,139103322169557),(1673,3763586205429203845164),(1675,59928753053704),(1677,463926290647785513),(1680,463901001746030614),(1684,56630687506451),(1685,563009333223759925),(1689,60480052568151),(1706,101709120864280),(1718,37480759142159166646894668),(1721,999917878961823879),(1722,999917878961578119),(1732,69825095983126),(1733,1134986279256858705),(1735,17531416839961858464342022),(1737,1040432131183337622),(1738,53332153065540),(1740,999917878961954963),(1745,8191327264454791602311),(1747,968389931314897049),(1748,3542193746401240399948),(1750,69827176529999),(1755,17046183991),(1760,123709488038041),(1766,463926292795285545),(1775,51682885427219),(1799,26391030824985),(1806,563006585048571945),(1807,69827377856572),(1827,29017540436006924584230928),(1828,69824357720112),(1829,43985028849689),(1833,68726725271643),(1840,7382630445),(1842,391843405828792327),(1845,68727664918605),(1856,139103053717710),(1860,69825901346854),(1862,240189082819664412155060797484),(1865,56630687752199),(1867,13221568582),(1874,1736791),(1875,38085775490320789081276492),(1877,37936372719621),(1892,5369077797),(1901,572010484829003801),(1921,463922444504588329),(1926,59378997141545),(1935,1013429776953229516),(1936,12885942327),(1961,88859811120687052333850660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x248a022c0390f85 0x48462786cb0036 0x2ada027c33d04f6 0x3408780ab0116) (w 0x45c02780779d26 0x34087838b0cee 0x2352027c455008a 0x9b40ff804d05c6)) (q (w 0x313c1aa80e504ce 0x224419e827b05f6 0x19dc7498077001a 0x2061c5800d02b2) (w 0xd541398d8b0185 0x564040807705f6 0x16c22a8045009e 0x13e00680191122))) (q (q (w 0x59c008c4930021 0x224402780778f7e 0x6605b800d0032 0x13e1c58a071365) (w 0x2bd404f827d1b1d 0x34cc4e38233009e 0xc1422a854d0b82 0x19ec03480d4809f)) (q (w 0x60578001005e 0x52404f81470409 0xe2c09881510002 0x13c000c00d021e) (w 0x1ee4022830508aa 0x7dc3db402f8032 0x6401787bf001a 0x275c2728142805f)))) (q (q (q (w 0x20d400680310332 0x7dc3df403180b6 0x2a40188112809f 0xbe00c8039005e) (w 0x3200cc0190f6d 0xdec015403181ee 0x9b40c281ef0b42 0x3c01885590c0e)) (q (w 0xe427185790b7a 0x643e3800d1122 0xb1200cc0b7005e 0x339440387ef0b76) (w 0x16dc43088628057 0x2e5c193800105aa 0x21440158305008a 0x115401c84ed0f92))) (q (q (w 0x15aa000c0190c52 0x3408787ef022e 0x64000800702d2 0x44c19588088003) (w 0x602d80190002 0x161437288610e0d 0x21fc1c585d305ea 0xe427680c50ff2)) (q (w 0x16c00c845500ee 0x1e00680011122 0x1efa015c4ed19b9 0x44c0ac802b0022) (w 0x444880070152 0x600c8039001a 0x13c00682d1134d 0x340008019008a))))) (q (q (q (q (w 0x16043e240018f7a 0x600081ae800f 0x463db8f21020e 0x2da00cc21f0f7d) (w 0xbe234802b88de 0x224400084d70121 0x1f12018c00d0022 0x34022c7bf0eb2)) (q (w 0x1a624887be809f 0x344488b470001 0xc4000800d00d2 0x6b404840118022) (w 0x400680110072 0xe413185bc8063 0x3400880ff0c4a 0xc43df40398002))) (q (q (w 0xe4610863880ef 0x4006801100ee 0x3401880690062 0x3c843db40018002) (w 0xc600287c70023 0x22fa01cc48f03cd 0x1124034cc2d18ea 0xc4312800d01fe)) (q (w 0x32018c7bf03ce 0xc63df80310072 0x1de000800d05d2 0x10c3f28d9317b1) (w 0x40938da31446 0x124407c8d9902b6 0x3428289910c2e 0x2018c03100ee)))) (q (q (q (w 0x2092021c5c9046a 0x10c3e1407781a2 0x2140568a528087 0x3ac0a085a70a96) (w 0x139448a85830f1a 0x58c11c804d1022 0x43c0098e890b92 0x340ac80f908d2)) (q (w 0x68c68d8d210062 0x3424780450002 0x124403b40138062 0x2632022c00d091e) (w 0x1be43148435034e 0x4198832f05be 0x172406788f2809b 0xb7c379804d101e))) (q (q (w 0x123c0228013065e 0x3419880430922 0x1edc0838001062a 0x188407c80688027) (w 0x3424780130892 0x1161cb8a948087 0xc2026c04303cd 0xf12027c04d009e)) (q (w 0x3e43108c75008a 0x1343df4045801a 0x301c1978d12809b 0x2dc57483310c52) (w 0x2204022843b078e 0xb7c3dd804d0922 0x11a40068043009e 0x4c310857b0002)))))) (q (q (q (q (q (w 0xe409440138f6e 0xc407f8159059e 0x22043df8013001a 0x3400986251b4e) (w 0xc606980138062 0x3c7a01cc0130f79 0x22f427f84d518b6 0x345a021c68910e2)) (q (w 0x8dc0e58d2b079a 0x1be427589450406 0xca419280d7033a 0x34087830518d2) (w 0x413d87dd05be 0x115479080b70f72 0x12f414240458062 0x339442e8e1f064e))) (q (q (w 0xdb419b404d860a 0x29243b7860104fe 0x4006810f02ea 0x11602287b6809f) (w 0x3c01187610f81 0x2b46108bd3025e 0xc9446e816b05e2 0x4182847b0652)) (q (w 0x1ee400687bf0926 0xc400081c70072 0x26ba022c7b7008a 0xacc57884770cc2) (w 0x377c379869b166a 0xb7c19884ed065e 0x1a6000827b0fba 0xcf4006810f00f1)))) (q (q (q (w 0x115401c80690002 0x43c2b5802880d3 0x3400082df08aa 0x1f1a014c03900d2) (w 0x3424981670086 0x11403487bf0052 0x17a014c7b70062 0x9ac08488510e22)) (q (w 0x43c31487c909da 0x40478225001a 0x70423887068087 0x2f0c262814f0d9e) (w 0x4006810f17ba 0x7e2022c08f084e 0x4d425c83750452 0x17e0068493136a))) (q (q (w 0xa60148013035d 0xc4182825d0f05 0x13a034c0010f7e 0x13e18280390006) (w 0x109c4e6821d0131 0x187c28880f70a32 0xa4155804d0f8e 0x16c349822500d2)) (q (w 0x1efc5478145067a 0xc140008039001a 0xc402787c10062 0xdc02f807e809b) (w 0x2a3c563855f0f06 0xc4182804d0a36 0xaac006810f067a 0xc601c80010052))))) (q (q (q (q (w 0x16442fe84eb0f9d 0x15dc70e82550ac2 0x40ba82170b52 0x201bc4270072) (w 0x10c01c404d8abe 0x2fcc2c689fe8087 0x4ec34186350fd6 0x181c3088617051a)) (q (w 0x3dc657887709ca 0x10c3e3861f008a 0xc2aa804d0f06 0x8ec01482cf01a6) (w 0x4c3df80010072 0x10e01887b9001a 0x34c02180370f81 0xd201bc0130f7e))) (q (q (w 0x1f1c2af878300be 0x1ee4189839b0f82 0xc401b849301a6 0xa41558013001a) (w 0x600080390006 0x3669988611349 0xe400180010f75 0x151433680fc8003)) (q (w 0x1124247818b03e2 0x1fd2009c0010a76 0x1012014c803094e 0xc6310898f072e) (w 0x36427281450a6d 0x109c1ab85250a56 0xbc3f7880b100e 0x1463884b9091e)))) (q (q (q (w 0x1ac014800100d6 0x3a0401880131992 0x112429d87c518e2 0xa60008005091e) (w 0xa4017c62500f5 0x152014c0d30002 0x12cc1c581190036 0x9c41e4403580ce)) (q (w 0xa43cd40378a16 0xe6164856c8053 0x2da021c001054d 0x1f1402d80458656) (w 0xcc4213816c809b 0x2e0c05980870b92 0x146c3dc831b05a6 0x13e00084490316))) (q (q (w 0x40c584091005 0x15400f87b880ab 0x13401487c5009e 0x1363e2805b016e) (w 0x1edc01cc0010071 0x1f1402d87bd009a 0xd5c4d48c10809b 0xdec05a8024809f)) (q (w 0x46c54840258892 0x13a02ac5150366 0x295c00e891507a2 0x17e0338a970b92) (w 0x64c06c80e9054d 0x2c7c74080550366 0xe0c1b080010892 0x1e0c48f8a5702ba))))))) (q (q (q (q (q (q (w 0x17c3e186210166 0x112419587b9145e 0xea02ac00100ce 0x11243db814b0c4a) (w 0x24e401d405f80aa 0xee22487ef0c4a 0x43db807d13a9 0x15402f803b0636)) (q (w 0x1f1402d80b70002 0x34c00c804d0052 0x3c2558c648033 0x14ec3368071078a) (w 0x4c2478c710053 0x124014403b83e2 0x7c4009848f18e2 0x4e000818b0f36))) (q (q (w 0x124000818b0075 0x4e00987bc8053 0xbec19581c90425 0x62c00c81f10552) (w 0xcac3d1403b8002 0x4aa009c0130076 0x3c03781e5008e 0xa24191837b042a)) (q (w 0x307c152807108c6 0x190c0f884930552 0xee000818b0032 0x70c00987bf0f36) (w 0x2a7429b40138002 0x3e43c58b6702ae 0x12429d836119ce 0xcac400848f1466)))) (q (q (q (w 0xc44e640478026 0x11244c7800f0176 0xc629d8a33091e 0x47407c815b0a6d) (w 0x200c24780310dbe 0xc6023832b1002 0x218a023c661012d 0x12e425e804717da)) (q (w 0xcbc1988851013a 0x6431484ed0656 0x10bc3c540478002 0x142434785470abe) (w 0x2c541e2832b02b6 0x11c3df84930dbe 0x19ac00c86430062 0x70a009c79b0026))) (q (q (w 0x4e00980318002 0x26c03982450ae9 0x40c580190c86 0x7941338402808f) (w 0x30dc6ba8d731706 0x16437840498002 0x2f4434b81510766 0x1f0c213838b08e2)) (q (w 0x1ef422a8555011e 0xa401d87bf05f6 0xaa400c806b008e 0x40f8818b129e) (w 0x1566ca8bd6809b 0x1bc427584d30839 0x3c342d780551d56 0x97c213808f10fa))))) (q (q (q (q (w 0x13405b84550aaa 0x1ee202ac0190026 0x15402cc00100d6 0x17e4b983d480ab) (w 0x36446b8e97024d 0x56c53886a90a96 0x1a62bd838b062a 0x56c30c81770f31)) (q (w 0x64321868f0abe 0x124c58a86df00d6 0x22402f40718002 0x25b43c187bf02b6) (w 0x141c30d85d90abe 0x190c03487c300e2 0x1b7c2498b15078a 0x2dc02a87bf0032))) (q (q (w 0x4e3cd8013009a 0x29c43a085f711cd 0x109c1c58f0317a2 0x16bc39281c4809b) (w 0x319c78682e71636 0x9202ac32510fa 0x9602383191222 0x45988b2d17c1)) (q (w 0xcac197820700bf 0x109c5d585c900ba 0x154404d802480bb 0x62c22a805d0f86) (w 0x4c3de87bf0002 0x25d43be4025816e 0x11142c587790e62 0x4643c28e6515ba)))) (q (q (q (w 0x2bc40a583291482 0xdc202ec00101c6 0xfc3e1838b140e 0xb4c3c18a130d1a) (w 0x2bc402e8be10f72 0x38c00c864308aa 0x1efc0008013004a 0xfe02287b8804b)) (q (w 0x1a6000866d13a1 0x1a4081852f001d 0x112424685050092 0x62c01f82d30f7a) (w 0x1b4111403f8002 0x169c1f485c71222 0x26c03980c1008e 0x1f0c30d815f0aa2))) (q (q (w 0x23b432187c70f06 0xcac0c582a101c6 0x428d803f0032 0x7d46d4820e8093) (w 0x281c22b84430b96 0xe2c42289d90d66 0x1b4169878a80d3 0x8640dd81e9007a)) (q (w 0x17141498bf503f6 0xc641f0891106c2 0x154404d8073008e 0x40c580190c86) (w 0x115403487c2807b 0xfc0718049007a 0x4c00c80250a36 0x46415980da804b)))))) (q (q (q (q (q (w 0x2a2201ec00100ce 0xcac15b403f81c6 0x11401f814b0093 0xfe01280130032) (w 0x116246852f0e95 0x7654b801d009d 0x5ac52d85d50b05 0x13e0d18a970b92)) (q (w 0x9418a80190f86 0x404e40698026 0x80c19786f880db 0x308c213887d00da) (w 0x1efa038c06700ae 0x1ef400c8071008a 0x4c012803f00d2 0x109c4414045816e))) (q (q (w 0x157c08c8c0b1c8e 0x18a46c4822100ce 0x114071803f004a 0x23c2034c0190026) (w 0x16bc53f40718002 0x119c12686f10972 0x21f40de83610036 0x2bc42138a570932)) (q (w 0x11a408784550a36 0x5cc35d806701c6 0x1143df801b8002 0x640098025007e) (w 0xdc3c140738aaa 0x1ee43e3861b0d12 0x1aec03480730f86 0x19c08c81450abe)))) (q (q (q (w 0x9401f804501c6 0x17a2009c0010026 0x1e82012c0010d12 0x1bc2014c0390052) (w 0xecc5e88151002e 0x109c238808f0716 0x1efc17d80470ff2 0xec12582a9129e)) (q (w 0x11542aa806b114a 0x1e6c000818b0032 0xba00bc0290f7a 0xbe3cd80298002) (w 0xde00987bd0f6e 0x201a01dc0130f6d 0xb2c03589a704ee 0x289c3e3403f8002))) (q (q (w 0x2c00c82cb007e 0x1efc3cd8001050e 0xdc009803b002e 0x4e425a80bc806f) (w 0x190c19d849305f6 0xdc3cd803f8002 0x5c00c803b0016 0x2aea00bc0010026)) (q (w 0xc541b08a5b0a96 0x15ec25985c913d6 0x1ae436180ec806f 0xc9c08c86f3015e) (w 0x19c0808253065a 0x11e05b80458002 0xa1c3de80930f71 0x6422a80470002))))) (q (q (q (q (w 0x4c00b803b0072 0x40401a87c28027 0x33ec3e140358002 0xec00580390026) (w 0x1f1a023c001002e 0x1e0c01b82c7004a 0x2c3e187bf0f72 0xd402380010abe)) (q (w 0x4c2aa84550016 0x6400b803b0072 0x246db400b8002 0x2c3dd40138016) (w 0x4e00987b6802f 0x6659a828301d5 0x4e3cd801300b1 0x19201ac00b1d49))) (q (q (w 0x20c3fe40378006 0xac00480370fe2 0x213a015c0130016 0x283c314885d041e) (w 0x1f1c000800b0f8a 0x1ee201bc00b0012 0x40c58a2f06ba 0x109c22c8e4a8077)) (q (w 0x2a9c2f183bc808f 0x171c3aa820a80cb 0x746b686db0f86 0x13942748b650706) (w 0x2eb4439849b023e 0x19c2138bdd123a 0x190c28d85550f7a 0xec023810f0006)))) (q (q (q (w 0xac00b800b006e 0x243e380010026 0xaa2009c7b70016 0x4152401d8002) (w 0xde00082c28057 0xa2a01dc001058d 0x414340478002 0x1ce000828880d3)) (q (w 0xc6a03bc0010301 0x444540798002 0x1f600088d880f7 0x227a03fc0011231) (w 0x453540818002 0x21600089e68107 0x2c2043c00115b9 0x415140898002))) (q (q (w 0x2360008b168117 0x842048c001160d 0x453d40938002 0x2660008a7e812f) (w 0x225a04ec001109d 0x450e409f8002 0x2ae00081948153 0x92a056c00104e9)) (q (w 0x452e40af8002 0x2ce0008a008163 0x284a05ac0010595 0x405240b98002) (w 0x29e00080a6814b 0xc6205dc0011875 0x40c540bd8002 0x1ae000806a8183)))))))) (q (q (q (q (q (q (q (w 0xb4a061c00103e1 0x40c440c58002 0x3460008100819f 0x150a06ac0010591) (w 0x413b40d78002 0x39e00080f081cb 0x170a074c0010219 0x40c140eb8002)) (q (w 0x3c600082e081db 0xa7206dc00101b5 0x4c3df40018002 0x10e0b5804281eb) (w 0x1f1207bc00b035d 0x36c1ab40fb803e 0x30c6e040db8346 0x1ee207ec79b01ea))) (q (q (w 0x3fe19580f501f6 0x1b439f85dd0991 0x296c2d8869f013a 0x39ac43f832f0026) (w 0x40619885c90c52 0x16c437b890313b5 0xcc42e4832f14b6 0x3f419580ff0202)) (q (w 0x1cc04841018f86 0x57c0c380bf03fe 0x2fd419588090f16 0x9c1b080ed01fa) (w 0x15cc1f0837d0046 0x2f407a800b0182 0x8e08085510136 0x131c25f8dad1941)))) (q (q (q (w 0x2c19588ef0ffe 0x190c2e282010c52 0x2f42d383e10046 0x154404d80ed0ae6) (w 0x2852011c0c10202 0x9e40385c9177a 0x52039c41b1c91 0x1bda00ac6d302aa)) (q (w 0x462048c257049a 0x18bc0aa86030562 0x1a6c52a87350da2 0x1bdc764816f0842) (w 0x383c4bf81a10336 0x54033809100e6 0x9e035802680e7 0x2c3d2804f1025))) (q (q (w 0x240c00c404f862a 0x1eb40d185c906ae 0x5439d80728033 0x36c039c0c7065e) (w 0x9c2af804f0032 0xcac23480130aaa 0x6607a802301fe 0x24430182ad03a9)) (q (w 0x128436786d30e72 0x18a402b806d02aa 0x308c19785bf065e 0x19c01e80571816) (w 0x1ffc03587a50abe 0x18a4009800b0aaa 0x15ec01180ff0656 0x3e416040278032))))) (q (q (q (q (w 0x56c347878b1362 0x18843cd806b0922 0x157c039866b0c86 0x155400c857b004e) (w 0x3fc07a80230026 0x2dc009c0f70656 0x4c00581cd08d2 0x4e01c800b8f6e)) (q (w 0x663cd80290015 0x74410483270105 0xd1c1968b110332 0x2c06880690047) (w 0x9e083801304be 0x1dc12f805313b5 0x33437986f70db6 0x641298327065a))) (q (q (w 0x2c00b80d10aaa 0x9c23480b70026 0x1ee2009c0350f7a 0x4c3dc40178166) (w 0x2c05987bc8027 0xda005c0350026 0x1894017808901aa 0xaa009c00b0216)) (q (w 0x4c0084019819e 0x41400740118f7a 0x1a406a80e90032 0x443df40138c4a) (w 0x9e00587c08023 0x192017c20f0139 0xd627784c10a3e 0x3a01cc0b50f35)))) (q (q (q (w 0x3ac045403d81ae 0x13e06280690c4a 0x2843c1827306a9 0x31419e802d00be) (w 0x314042809f007a 0x2e2029c0110062 0xb402f87830d1a 0x27c01e402d818a)) (q (w 0xd845d48ca0807b 0x12f426288db0b6e 0xf417d864f1c3e 0x3143e087b7005a) (w 0x190c02784490c52 0x14c3dd800b0cd6 0xb63df80110062 0x44027c0890061))) (q (q (w 0xb63df802d0016 0x772029c0310021 0x1f1431484c3005e 0x2634084872e805f) (w 0x12e401a803315be 0x2c4213892d076a 0xbc03c802706d2 0x44062802d00a6)) (q (w 0xb405987b6805b 0x13a016c7bf0022 0xb400887bf0016 0xb600380118f7a) (w 0xc9c3ce88510019 0x1f0431484ed0a9a 0x6e464c400d8016 0x1edc3e18069005f)))))) (q (q (q (q (q (w 0x36006879b0186 0x1fbc4d381eb100d 0x13b40068d550f46 0x367908011005a) (w 0x343dc8edb0021 0xce4758010801b 0x4da01ac05b1011 0x18a442887c904a6)) (q (w 0x3443db404f89da 0x1ee4008832b009e 0x65a006c02d001a 0x185c5ab402d80f6) (w 0x2b4449a86ac809f 0x16a431484ed1b5a 0x3943fb4053804e 0x15e00588050f56))) (q (q (w 0x38c5f080b90f05 0x190c335868d018a 0x4400680330062 0x17f43ce81aa80bf) (w 0x13b423988ef1b5a 0xcbc00d85a90c52 0xc419e80e300be 0x14c008800d0066)) (q (w 0x4475280330022 0x374544400d8f7e 0x30c0ad80ee8023 0xa43db40338926) (w 0xa63cd87bd0656 0x1f12029c79b00b2 0x354045405f8e92 0x6c403e406580d2)))) (q (q (q (w 0x19603480651622 0x189406a8c5d006d 0x35401740378fde 0x124c077406d80d2) (w 0x5fc3e2407782b6 0x23203ec51b00f3 0xf4007807b0266 0x44038407b8032)) (q (w 0x1e6a008c3211912 0xb4015405980b2 0x1943e2402d8016 0x19412f802280cb) (w 0x8e23780d100d2 0x383a009c01308dd 0x20442da80cd0176 0x2c006851b0352))) (q (q (w 0x194575804480cb 0xd1c11382ff065a 0xa4009825f1432 0x8c23782ab01a2) (w 0x7c3fb40138f7a 0x146c416880502f2 0x4c3dc40238016 0x1fec06280aa8053)) (q (w 0x3ec01440458fde 0x340098045001a 0xaac0568036808b 0x15bc41840378c4a) (w 0x6640dc89ad0f72 0x7cc0118045006e 0x1eda01bc013001a 0x4c011803714ea))))) (q (q (q (q (w 0x305c0934045801a 0x3e445a88f50706 0x1244664806102b6 0x343e2801f0f46) (w 0x1040c740618016 0x1bda032c1f30a36 0x3428d8015061e 0x1a0414f8853065e)) (q (w 0xa400f883100ca 0x8c01b81f300c2 0x2c022800d0026 0x340f980170f6e) (w 0x30fc01340158026 0x1eea00fc0150b92 0x7c3e1800d0082 0xa401380c5014a))) (q (q (w 0x36c078401f802a 0x2042011c00b0026 0x1cc005800d0082 0x1fdc011882b053e) (w 0x4c006851b01e2 0x75a011c00b003e 0x19c04e817104ae 0x7c011805315a2)) (q (w 0x5a00ac7b7002a 0x4e3de80150026 0xe942fa4007800e 0x2c2c2fe8787067e) (w 0x16a421e89b90ac2 0x7200ac013000e 0x387c17d801502d6 0x35401385a911de)))) (q (q (q (w 0x7200ac46f000e 0x1b9c7a9816b0072 0xcb419a86f30022 0x89c1a382fb05fe) (w 0xaac068801504be 0x1c009800308de 0x25c4738aec8023 0x34001851b0b7e)) (q (w 0x16a4314843d1b5a 0x36241728013000e 0x16a470f801101c6 0x9c02c8013000e) (w 0x22a006c7b70022 0x4403487b90076 0x9c56882fb001a 0x3ac01e4007800e))) (q (q (w 0x4600380b6801b 0x30c04580d7009d 0x16c00840138016 0x1c0e740158f8a) (w 0x80c12c8862802f 0x2fe4746401d897a 0x2bec212801d0a4e 0x5342a683251462)) (q (w 0xcc3cd401d81e6 0x77c00b801d0f7e 0x1c01380110006 0x7e03b87be803b) (w 0x17200ec01d0f6d 0x1edc00382a10006 0xe0088017003a 0x76007808112b5))))))) (q (q (q (q (q (q (w 0x72011c0070f8d 0x6dc15e401d8c3e 0x8c30f801d803a 0x15ec2a9833d0032) (w 0x2c00180d500d2 0x72001c00703a6 0x187c06a80690032 0x3c023807a8033)) (q (w 0x30c03a806f10be 0x36404a891a801f 0x1314092824f025a 0x24c48982ef16da) (w 0x16a448b8427011e 0x1f0c3e0800f0d26 0x1f14001833d0a36 0x24061801100b6))) (q (q (w 0x30c00f800b0046 0x3e3cd80230012 0x1bcc21385d71cc1 0x1e14192818d0eda) (w 0x52c4a085290652 0x13da00ec00701c6 0xb5c222874d1ca6 0x25043c28087031a)) (q (w 0x7e00385a901c6 0x17e4315858b1b51 0x24944d9865306ca 0x1f042d4801f0682) (w 0x1154001801d01a6 0x38c0118009000a 0x1edc005800f0022 0x20cc00c8008801f)))) (q (q (q (w 0xbc00580070aa6 0x3540348003067a 0x3e3dc8003801e 0x761b682eb14ad) (w 0x99404c87010405 0x8bc59482d707f6 0x2f845b6801d0bda 0x1edc07187c10b52)) (q (w 0x4402d80310f8a 0x77c2138003001e 0x1f42007c0070016 0xe4c1c58b8706da) (w 0x15344e98d29160a 0x17fc627401d8b52 0x16a44928ab915da 0x106c462401f800e))) (q (q (w 0xa41b28ea68053 0x7400f836d05ae 0x212c009401d81c6 0x28c02840138926) (w 0x7e5fa806306da 0x16a4009801d0f45 0x20043f78805006a 0x3c0ef80031006)) (q (w 0x2c0038023000a 0x17b42e381148027 0x943c7842b003b 0x140cf88190b52) (w 0x72014c00b000e 0x1ac3d480251436 0x7606280270b52 0x7c59482510131))))) (q (q (q (q (w 0x1efc012878313de 0x31400180e30b52 0xa4013801d0f6e 0x1400980c500f2) (w 0xe00780230006 0x154c00c80a90019 0xc06a861f00da 0x1c005802303be)) (q (w 0xc22a80088007 0x14e459040038046 0xb44b080211582 0x2bc05a80e7007e) (w 0xc30f80690926 0x64400087c4801b 0xc00580050112 0x4440248548801f))) (q (q (w 0x3e0038003001e 0x1fd408980010191 0x1c0018005001e 0x22400080de801f) (w 0x20a40058003000e 0x2c04481108027 0x208a00cc0070006 0xaac0008227027e)) (q (w 0x640688a8f05ca 0x600580070006 0x67a00ec0490f6d 0x4a00fc0070016) (w 0x2db400f4013800e 0xc3df842704be 0x1fdc02680548043 0xc213825f16da)))) (q (q (q (w 0x1efc00a80210016 0xcf45b680568043 0xaac001842704be 0x8600a87bf0042) (w 0x540098001001d 0x600381df0042 0x124c46783071635 0x16a441c88691226)) (q (w 0x1e6c0018dcd04be 0x4401387b700be 0x3e00381df0002 0x244c025890d10d1) (w 0x7540b881a30336 0x19c12f80c903ae 0x7c00180070b52 0x146c00e4011802e))) (q (q (w 0x3c00b80110006 0x8c43d3400f8002 0x344445d807f016a 0x1e6a008c7c50d0a) (w 0x40118011001a 0x6003800f03be 0xd1c0eb82fb0085 0x1a412f800300ce)) (q (w 0x3c000800301a2 0x77a006c0590003 0x1c006801911d6 0x4600087b8801f) (w 0xec04584b10055 0x9c008801380d2 0x400d87f68023 0x2c001800d03be)))))) (q (q (q (q (w 0x1f544664015800e 0x247c1c580150b52 0x5cc033808f084e 0x560038003001a) (w 0x38c56d8ea705ad 0x1fd42d487d5002f 0x5cc00780151046 0x1c006801900ce)) (q (w 0x3c008800b0006 0x447580ca8017 0x1c005851b03be 0xe0c59f8280801f) (w 0x2a0455585cd10f2 0x141402088330346 0x77c0008821091a 0xc003801f0016))) (q (q (w 0x1e3c0538986802b 0x91c130841706b6 0x4542e385630bda 0x58400a80050d12) (w 0x38400f80c90b52 0xc007800b0002 0x5c3db4005800e 0x146c01385a90faa)) (q (w 0x340b980670016 0xc0038005001e 0x1600980268007 0x32a006c01100f9) (w 0x146c00080e1000a 0x16003800b0006 0x2c00184690019 0x622a80050002)))) (w 0x80090045 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h31 h36 h44 h52 h56 h58 h59 h60 h64 h78 h79 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4069,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨(R (R Z298 u69 69) u78 78),(R u57 Z1248 57),Z2217,(R Z3262 u95 95)⟩,⟨(R u79 Z550 79),Z1507,Z2413,Z3551⟩,⟨(R Z908 u17 17),(R (R Z1762 u97 97) u100 100),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3895⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4132,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),(R u56 (R u36 Z2023 36) 56),(R u121 Z3039 121)⟩,⟨Z398,(R Z1336 u122 122),(R u37 Z2281 37),Z3325⟩,⟨Z610,(R Z1547 u78 78),Z2444,Z3633⟩,⟨Z944,(R (R Z1813 u97 97) u100 100),(R (R (R Z2694 u100 100) u120 120) u124 124),Z3924⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1168 85),(R u57 Z2074 57),(R Z3155 u117 117)⟩,⟨(R u65 Z450 65),Z1391,Z2340,Z3424⟩,⟨(R (R u79 Z775 79) u95 95),(R u31 Z1609 31),Z2483,Z3743⟩,⟨Z982,(R u101 Z1891 101),(R (R Z2801 u117 117) u120 120),(R (R Z3953 u14 14) u78 78)⟩⟩,⟨⟨Z158,(R u56 Z1201 56),(R (R Z2166 u74 74) u122 122),(R Z3205 u122 122)⟩,⟨Z521,(R Z1446 u124 124),(R Z2379 u78 78),Z3496⟩,⟨(R u79 Z813 79),Z1712,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3811⟩,⟨Z1031,(R u101 Z1937 101),(R (R Z2855 u117 117) u120 120),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4077,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),(R u101 Z1995 101),(R u121 Z2937 121)⟩,⟨(R u79 Z335 79),(R u121 Z1268 121),Z2221,Z3300⟩,⟨(R u79 Z556 79),Z1518,(R u79 Z2417 79),Z3560⟩,⟨Z923,(R u36 Z1772 36),Z2623,Z3902⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,(R u36 Z2029 36),(R u57 Z3106 57)⟩,⟨Z404,(R (R Z1340 u74 74) u122 122),(R Z2299 u173 173),Z3351⟩,⟨(R Z614 u74 74),(R u31 Z1558 31),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩,⟨Z956,(R u36 Z1825 36),(R u56 Z2764 56),Z3931⟩⟩,⟨⟨(R u65 Z129 65),Z1187,(R u121 Z2093 121),Z3178⟩,⟨(R u10 Z469 10),Z1422,(R Z2351 u14 14),Z3430⟩,⟨Z795,Z1646,Z2487,Z3749⟩,⟨Z990,(R u37 Z1906 37),(R u56 Z2811 56),Z4017⟩⟩,⟨⟨Z162,Z1214,Z2170,(R Z3210 u122 122)⟩,⟨(R Z533 u15 15),(R u21 Z1456 21),Z2385,Z3503⟩,⟨Z823,(R u36 Z1726 36),Z2579,Z3818⟩,⟨Z1038,(R u101 Z1941 101),(R u56 Z2869 56),Z4043⟩⟩⟩,⟨⟨⟨⟨Z35,Z4116,Z35,Z35⟩,(R Z1102 u150 150),(R u101 Z1999 101),(R u121 Z2941 121)⟩,⟨Z345,(R u121 Z1280 121),Z2256,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u10 Z566 10),(R Z1525 u14 14),(R u79 Z2424 79),Z3606⟩,⟨Z928,Z1782,Z2639,Z3909⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4152,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u31 (R u21 Z1140 21) 31),Z2052,(R u57 Z3118 57)⟩,⟨(R u10 (R u1 Z411 1) 10),Z1355,(R u101 Z2317 101),Z3384⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u31 Z1571 31),Z2472,Z3661⟩,⟨Z967,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u56 Z2768 56),Z3939⟩⟩,⟨⟨(R u36 Z148 36),(R u56 Z1192 56),(R u121 Z2106 121),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u10 Z479 10),Z1428,Z2358,Z3471⟩,⟨(R (R Z799 u14 14) u15 15),Z1651,(R u121 Z2516 121),Z3755⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R u56 Z2815 56),Z4024⟩⟩,⟨⟨Z178,Z1222,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u31 Z3227 31)⟩,⟨Z541,(R u21 Z1464 21),Z2394,Z3519⟩,⟨Z896,Z1732,(R Z2588 u122 122),Z3823⟩,⟨(R u21 Z1044 21),(R u37 Z1960 37),(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4124,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1106 85),(R u36 Z2016 36),(R (R u121 Z2945 121) u122 122)⟩,⟨Z370,(R u10 Z1305 10),(R (R Z2274 u100 100) u124 124),Z3319⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1537,(R u79 Z2428 79),Z3611⟩,⟨Z936,Z1809,Z2644,Z3917⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1156 85),(R (R Z2063 u100 100) u120 120),(R u121 Z3137 121)⟩,⟨(R u65 Z443 65),Z1381,Z2329,Z3415⟩,⟨(R (R u79 Z771 79) u95 95),(R u31 (R Z1578 u15 15) 31),Z2477,Z3668⟩,⟨Z971,(R u37 Z1875 37),(R Z2778 u53 53),(R (R Z3946 u14 14) u78 78)⟩⟩,⟨⟨(R u36 Z154 36),Z1196,(R u10 Z2135 10),Z3193⟩,⟨Z512,Z1437,Z2369,Z3489⟩,⟨(R u79 Z809 79),(R Z1655 u95 95),Z2548,Z3767⟩,⟨Z1018,(R u101 Z1933 101),Z2849,Z4032⟩⟩,⟨⟨(R Z190 u100 100),Z1235,Z2203,Z3258⟩,⟨(R u79 Z545 79),(R Z1496 u95 95),(R Z2408 u15 15),Z3525⟩,⟨Z900,Z1757,(R Z2593 u122 122),Z3866⟩,⟨(R u85 Z1060 85),(R u37 Z1971 37),(R u57 Z2924 57),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4070,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1077 21),(R u101 Z1986 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1251 57),Z2218,(R Z3263 u95 95)⟩,⟨(R u79 Z551 79),Z1511,Z2414,Z3553⟩,⟨Z920,Z1765,(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z3896 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4133,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R u56 Z2025 56),(R u121 Z3040 121)⟩,⟨Z400,(R (R Z1337 u74 74) u122 122),(R u37 Z2284 37),Z3326⟩,⟨Z611,(R Z1550 u78 78),Z2450,Z3635⟩,⟨Z945,(R (R Z1814 u97 97) u100 100),(R (R (R Z2698 u100 100) u120 120) u124 124),Z3925⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1171 85),(R u57 Z2076 57),Z3158⟩,⟨(R Z455 u74 74),(R Z1392 u95 95),Z2341,Z3425⟩,⟨(R (R u79 Z776 79) u95 95),(R u31 Z1614 31),Z2484,Z3745⟩,⟨(R Z983 u81 81),(R u101 Z1895 101),(R (R Z2802 u117 117) u120 120),(R (R Z3954 u14 14) u78 78)⟩⟩,⟨⟨(R u36 Z159 36),(R u56 Z1202 56),(R (R Z2167 u74 74) u122 122),(R Z3206 u122 122)⟩,⟨Z522,Z1447,(R Z2381 u78 78),Z3498⟩,⟨Z820,(R u36 Z1723 36),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3814⟩,⟨Z1035,(R u101 Z1938 101),(R (R Z2856 u117 117) u120 120),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1082 21),(R u101 Z1996 101),(R u121 Z2938 121)⟩,⟨Z336,(R u121 Z1271 121),Z2222,Z3306⟩,⟨(R u79 Z557 79),(R Z1521 u14 14),(R u79 Z2418 79),Z3598⟩,⟨Z924,(R u36 Z1773 36),Z2626,Z3903⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4141,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1130 21),(R u56 (R u36 Z2030 36) 56),(R u57 Z3111 57)⟩,⟨Z405,Z1341,(R u101 Z2304 101),Z3352⟩,⟨(R Z615 u74 74),(R u31 Z1560 31),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩,⟨(R Z957 u17 17),(R u36 Z1831 36),(R u56 Z2765 56),Z3932⟩⟩,⟨⟨(R u65 Z130 65),Z1188,(R u121 Z2096 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z473 10),Z1423,(R Z2353 u14 14),Z3445⟩,⟨Z796,Z1647,Z2488,Z3752⟩,⟨Z992,(R u37 Z1907 37),(R u56 Z2812 56),Z4018⟩⟩,⟨⟨Z172,Z1216,Z2181,Z3211⟩,⟨(R Z534 u15 15),(R u31 (R u21 Z1458 21) 31),Z2387,Z3505⟩,⟨Z883,(R u36 Z1727 36),Z2580,Z3820⟩,⟨Z1039,Z1957,(R u56 Z2875 56),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4117,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨(R u79 Z346 79),(R Z1282 u81 81),Z2262,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u10 Z567 10),Z1527,Z2425,Z3608⟩,⟨Z929,Z1785,Z2641,Z3910⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4153,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),(R (R Z2058 u100 100) u120 120),(R u57 Z3124 57)⟩,⟨(R u10 (R u1 Z414 1) 10),(R u31 Z1358 31),(R u101 Z2320 101),Z3385⟩,⟨(R u79 Z656 79),(R u31 (R Z1574 u15 15) 31),Z2473,Z3663⟩,⟨Z968,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u56 Z2769 56),(R (R Z3943 u14 14) u78 78)⟩⟩,⟨⟨Z149,Z1193,(R Z2112 u97 97),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R u10 Z480 10) u14 14),Z1431,Z2361,Z3473⟩,⟨(R (R Z800 u14 14) u15 15),Z1652,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3756⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1913 37),Z2823,Z4025⟩⟩,⟨⟨Z179,Z1225,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u31 Z3231 31)⟩,⟨Z542,(R u85 Z1482 85),Z2399,Z3521⟩,⟨Z897,(R Z1737 u33 33),(R Z2589 u122 122),Z3824⟩,⟨(R u21 Z1046 21),(R u37 Z1961 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4125,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1107 85),(R u56 (R u36 Z2017 36) 56),(R u121 Z3036 121)⟩,⟨Z371,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2275 u100 100) u124 124),Z3321⟩,⟨Z596,Z1539,Z2435,Z3612⟩,⟨Z941,Z1810,Z2645,(R (R Z3918 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1158 85),Z2064,(R u121 Z3138 121)⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),Z2330,Z3417⟩,⟨(R u79 Z772 79),(R u31 (R Z1579 u15 15) 31),Z2478,Z3670⟩,⟨Z972,(R u37 Z1879 37),Z2796,(R (R Z3950 u14 14) u78 78)⟩⟩,⟨⟨Z155,(R u56 Z1197 56),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3199⟩,⟨Z515,(R Z1442 u124 124),Z2372,Z3491⟩,⟨(R u79 Z810 79),(R Z1656 u95 95),Z2551,Z3769⟩,⟨Z1019,(R u101 Z1934 101),Z2850,Z4033⟩⟩,⟨⟨(R Z191 u100 100),(R u57 Z1239 57),Z2205,(R Z3259 u95 95)⟩,⟨Z546,Z1500,Z2409,Z3545⟩,⟨Z901,Z1758,Z2594,Z3868⟩,⟨(R u85 Z1062 85),(R u37 Z1972 37),(R u57 Z2925 57),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4071,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1078 21),(R u101 Z1987 101),(R u121 Z2935 121)⟩,⟨(R u79 Z331 79),(R Z1256 u17 17),Z2219,Z3293⟩,⟨Z554,Z1513,(R u79 Z2415 79),Z3557⟩,⟨Z921,(R u36 Z1770 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3900⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),Z2026,(R u121 Z3041 121)⟩,⟨Z401,(R (R Z1338 u74 74) u122 122),(R u37 Z2287 37),Z3327⟩,⟨(R Z612 u74 74),(R u31 Z1554 31),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3639⟩,⟨Z946,(R u36 Z1819 36),(R (R (R Z2699 u100 100) u120 120) u124 124),Z3929⟩⟩,⟨⟨(R u65 Z127 65),(R Z1180 u95 95),(R u57 Z2080 57),Z3166⟩,⟨(R u10 Z462 10),(R Z1393 u95 95),Z2343,Z3427⟩,⟨Z777,Z1620,Z2485,Z3746⟩,⟨(R Z985 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2803 u117 117) u120 120),(R (R Z3959 u14 14) u78 78)⟩⟩,⟨⟨(R u36 Z160 36),Z1203,(R (R Z2168 u74 74) u122 122),(R Z3207 u122 122)⟩,⟨Z528,(R u31 (R u21 Z1449 21) 31),Z2382,Z3500⟩,⟨Z821,(R u36 Z1724 36),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3816⟩,⟨Z1036,(R u101 Z1939 101),(R u56 Z2862 56),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨(R u79 Z343 79),(R u121 Z1274 121),Z2250,(R (R Z3311 u120 120) u124 124)⟩,⟨Z558,(R Z1523 u14 14),Z2420,Z3601⟩,⟨Z925,(R u36 Z1774 36),Z2627,Z3907⟩⟩,⟨⟨⟨Z88,Z4146,Z88,Z88⟩,(R u31 (R u21 Z1131 21) 31),(R u56 Z2031 56),(R u57 Z3112 57)⟩,⟨Z406,(R u31 Z1352 31),(R u101 Z2310 101),Z3353⟩,⟨Z616,(R u31 Z1562 31),Z2462,Z3649⟩,⟨(R Z959 u17 17),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u56 Z2766 56),Z3933⟩⟩,⟨⟨Z139,(R u56 Z1189 56),(R u121 Z2100 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z474 10),Z1425,(R Z2354 u14 14),Z3469⟩,⟨Z797,Z1648,(R u57 Z2490 57),Z3753⟩,⟨Z995,(R u37 Z1908 37),(R u56 Z2813 56),Z4019⟩⟩,⟨⟨Z173,Z1219,Z2185,Z3225⟩,⟨(R Z538 u15 15),(R u31 (R u21 Z1461 21) 31),Z2388,Z3506⟩,⟨Z894,(R u36 Z1728 36),Z2583,Z3821⟩,⟨Z1040,Z1958,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4122,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1104 85),Z2009,(R u121 Z2943 121)⟩,⟨(R Z349 u69 69),Z1288,(R (R Z2270 u100 100) u124 124),Z3317⟩,⟨Z570,Z1530,(R u79 Z2426 79),Z3609⟩,⟨(R Z930 u81 81),(R Z1791 u33 33),Z2642,Z3911⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4167,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u31 (R u21 Z1143 21) 31),(R (R Z2060 u100 100) u120 120),(R Z3129 u53 53)⟩,⟨(R u10 (R u1 Z415 1) 10),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2322 101),Z3412⟩,⟨(R u79 Z657 79),(R u31 (R Z1576 u15 15) 31),Z2474,Z3665⟩,⟨Z969,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2770,(R (R Z3944 u14 14) u78 78)⟩⟩,⟨⟨(R u36 Z150 36),Z1194,Z2117,Z3188⟩,⟨(R (R u10 Z481 10) u14 14),Z1432,Z2366,Z3475⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1653 u95 95),Z2541,Z3757⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1914 37),Z2824,Z4026⟩⟩,⟨⟨Z181,(R Z1230 u120 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z543 79),(R u85 Z1490 85),(R Z2404 u15 15),Z3522⟩,⟨Z898,Z1755,(R Z2591 u122 122),Z3825⟩,⟨(R u21 Z1050 21),(R u37 Z1969 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4126,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),(R u56 Z2019 56),(R u121 Z3037 121)⟩,⟨(R Z376 u136 136),Z1319,Z2276,Z3322⟩,⟨Z600,Z1541,Z2437,Z3613⟩,⟨Z942,Z1811,Z2646,Z3922⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1159 85),(R u57 Z2067 57),(R u121 Z3143 121)⟩,⟨(R u65 Z447 65),(R Z1389 u95 95),Z2332,Z3418⟩,⟨(R (R u79 Z773 79) u95 95),Z1606,Z2480,Z3697⟩,⟨Z980,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2797,(R (R Z3951 u14 14) u78 78)⟩⟩,⟨⟨(R u36 Z156 36),Z1199,Z2154,Z3200⟩,⟨Z516,(R Z1444 u124 124),(R Z2377 u78 78),Z3493⟩,⟨(R u79 Z811 79),(R Z1657 u95 95),Z2560,Z3773⟩,⟨Z1024,(R u101 Z1935 101),Z2851,Z4034⟩⟩,⟨⟨Z285,(R u57 Z1242 57),Z2211,(R Z3260 u95 95)⟩,⟨Z547,Z1501,Z2411,Z3546⟩,⟨(R Z904 u17 17),(R (R Z1760 u97 97) u100 100),Z2610,Z3871⟩,⟨(R u85 Z1066 85),(R u37 Z1974 37),(R u57 Z2926 57),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4072,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1080 21),(R u101 Z1988 101),(R u121 Z2936 121)⟩,⟨(R u79 Z334 79),(R u121 Z1265 121),Z2220,Z3294⟩,⟨(R u79 Z555 79),Z1515,Z2416,Z3559⟩,⟨Z922,(R u36 Z1771 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3901⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4139,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,(R u56 (R u36 Z2028 36) 56),Z3105⟩,⟨Z403,(R (R Z1339 u74 74) u122 122),(R u37 Z2290 37),Z3328⟩,⟨(R Z613 u74 74),(R u31 Z1557 31),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3641⟩,⟨Z954,(R u36 Z1822 36),Z2753,Z3930⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R Z2086 u33 33),Z3167⟩,⟨(R u10 Z463 10),Z1421,Z2346,Z3428⟩,⟨Z794,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2486,Z3747⟩,⟨Z989,Z1905,Z2806,(R (R Z3960 u14 14) u78 78)⟩⟩,⟨⟨(R u36 Z161 36),Z1213,(R (R Z2169 u74 74) u122 122),(R Z3209 u122 122)⟩,⟨Z532,(R u21 Z1452 21),Z2383,Z3501⟩,⟨Z822,(R u36 Z1725 36),Z2577,Z3817⟩,⟨Z1037,(R u101 Z1940 101),(R u56 Z2863 56),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4115,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1085 21),(R u101 Z1998 101),(R u121 Z2940 121)⟩,⟨(R u79 Z344 79),(R u121 Z1277 121),Z2253,(R (R Z3312 u120 120) u124 124)⟩,⟨Z565,(R Z1524 u14 14),(R u79 Z2421 79),Z3604⟩,⟨Z927,(R u36 Z1775 36),Z2630,Z3908⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4147,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),Z2046,(R u57 Z3117 57)⟩,⟨(R u10 (R u1 Z408 1) 10),(R u31 Z1353 31),(R u101 Z2311 101),Z3357⟩,⟨(R Z617 u74 74),(R u31 Z1566 31),Z2467,Z3651⟩,⟨(R Z962 u17 17),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u56 Z2767 56),Z3938⟩⟩,⟨⟨Z141,(R u56 Z1191 56),(R u121 Z2102 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z475 10),Z1426,Z2356,Z3470⟩,⟨(R (R Z798 u14 14) u15 15),Z1650,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3754⟩,⟨Z1001,(R u37 Z1910 37),(R u56 Z2814 56),Z4023⟩⟩,⟨⟨Z175,Z1220,Z2188,(R u31 Z3226 31)⟩,⟨(R u79 Z539 79),(R u31 (R u21 Z1462 21) 31),Z2390,Z3517⟩,⟨Z895,Z1729,Z2586,Z3822⟩,⟨Z1041,(R u37 Z1959 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4123,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1105 85),Z2011,(R u121 Z2944 121)⟩,⟨Z353,(R u10 Z1296 10),(R (R Z2273 u100 100) u124 124),Z3318⟩,⟨(R u10 Z576 10),Z1533,(R u79 Z2427 79),Z3610⟩,⟨(R Z932 u81 81),Z1808,Z2643,Z3916⟩⟩,⟨⟨(R u1 Z103 1),(R u31 (R u21 Z1144 21) 31),(R (R Z2062 u100 100) u120 120),(R u121 Z3132 121)⟩,⟨(R u1 Z420 1),Z1375,Z2325,Z3413⟩,⟨(R (R Z669 u69 69) u78 78),(R u31 (R Z1577 u15 15) 31),Z2475,Z3666⟩,⟨Z970,(R u37 Z1873 37),Z2771,(R (R Z3945 u14 14) u78 78)⟩⟩,⟨⟨(R u36 Z151 36),(R u56 Z1195 56),(R u10 Z2124 10),Z3192⟩,⟨(R (R u10 Z484 10) u14 14),Z1434,Z2367,Z3488⟩,⟨(R u79 Z808 79),(R Z1654 u95 95),Z2547,Z3765⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R Z2832 u53 53),Z4027⟩⟩,⟨⟨Z184,(R Z1231 u120 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3245⟩,⟨(R u79 Z544 79),(R u85 Z1493 85),(R Z2406 u15 15),Z3524⟩,⟨Z899,Z1756,(R Z2592 u122 122),Z3854⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1970 37),(R u57 Z2923 57),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4131,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R u36 Z2022 36),(R u121 Z3038 121)⟩,⟨(R Z377 u136 136),Z1325,(R u37 Z2278 37),Z3323⟩,⟨Z609,Z1544,Z2439,Z3632⟩,⟨Z943,(R (R Z1812 u97 97) u100 100),Z2677,Z3923⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1167 85),(R u57 Z2070 57),(R u121 Z3144 121)⟩,⟨(R u65 Z449 65),(R Z1390 u95 95),Z2335,Z3420⟩,⟨(R (R u79 Z774 79) u95 95),(R u31 Z1608 31),Z2482,Z3742⟩,⟨Z981,(R u101 Z1889 101),Z2798,(R (R Z3952 u14 14) u78 78)⟩⟩,⟨⟨(R u36 Z157 36),(R u56 Z1200 56),(R Z2164 u122 122),Z3204⟩,⟨Z520,(R Z1445 u124 124),(R Z2378 u78 78),Z3495⟩,⟨(R u79 Z812 79),Z1658,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3774⟩,⟨Z1027,(R u101 Z1936 101),Z2852,Z4035⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R u57 Z1245 57),Z2214,(R Z3261 u95 95)⟩,⟨Z548,Z1504,(R u79 Z2412 79),Z3550⟩,⟨(R Z906 u17 17),(R (R Z1761 u97 97) u100 100),Z2613,Z3872⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1983 u167 167),(R u57 Z2927 57),Z4068⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
