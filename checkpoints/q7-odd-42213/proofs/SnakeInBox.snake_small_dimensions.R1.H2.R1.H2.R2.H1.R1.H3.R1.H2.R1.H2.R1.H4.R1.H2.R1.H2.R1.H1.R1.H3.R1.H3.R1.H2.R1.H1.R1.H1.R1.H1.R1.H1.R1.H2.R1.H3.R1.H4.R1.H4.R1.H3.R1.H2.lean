import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s2587750 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 6174572564) (lf 123159664394326) (lf 141838207991812)) (node (lf 1253401) (lf 1153045214564942040) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 132507192074449) (lf 1450033) (lf 1450033)) (node (lf 17114325167) (lf 17249067233) (lf 17114325167) (lf 17114325167))) (node (node (lf 4765048839) (lf 123709622509721) (lf 139653412798566) (lf 4765048839)) (node (lf 122058542596238) (lf 127008828350631) (lf 122058542596238) (lf 122058542596238)) (node (lf 417811) (lf 1728691) (lf 417811) (lf 417811)) (node (lf 126457663250566) (lf 3195163) (lf 126457663250566) (lf 126457663250566))) (node (node (lf 9731956871) (lf 15101305051) (lf 9731956871) (lf 9731956871)) (node (lf 1324114368224616454) (lf 16175145191) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1384601) (lf 16980599003) (lf 1384601) (lf 1384601)) (node (lf 14027448519) (lf 3219847) (lf 14027448519) (lf 14027448519))) (node (node (lf 12147925139) (lf 140202833862863) (lf 12147925139) (lf 12147925139)) (node (lf 11879686309) (lf 132507192058063) (lf 11879686309) (lf 11879686309)) (node (lf 16980091067) (lf 2089087) (lf 16980091067) (lf 16980091067)) (node (lf 123709085573265) (lf 138548666662936) (lf 123709085573265) (lf 123709085573265)))) (node (node (node (lf 9798992004) (lf 47834259308566) (lf 136353804124246) (lf 9798992004)) (node (lf 17593863929864) (lf 1892579) (lf 17593863929864) (lf 17593863929864)) (node (lf 132503030849705) (lf 9445818463007429755056) (lf 132503030849705) (lf 132503030849705)) (node (lf 140750240579760) (lf 141304224686305) (lf 140750240579760) (lf 140750240579760))) (node (node (lf 13356032135) (lf 136354006220952) (lf 2080894) (lf 13356032135)) (node (lf 1351717) (lf 8781695141208057757862) (lf 1351717) (lf 1351717)) (node (lf 102266662445202) (lf 2072821) (lf 102266662445202) (lf 102266662445202)) (node (lf 57179973926920) (lf 3326245) (lf 57179973926920) (lf 57179973926920))) (node (node (lf 936845489248256140) (lf 16980386013) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 95668787273862) (lf 132506789404841) (lf 95668787273862) (lf 95668787273862)) (node (lf 136351522816152) (lf 16846119099) (lf 136351522816152) (lf 136351522816152)) (node (lf 14966972615) (lf 123154966773776) (lf 14966972615) (lf 14966972615))) (node (node (lf 1237015) (lf 17114587355) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 132507191861423) (lf 15906349229) (lf 15906349229)) (node (lf 16980091053) (lf 9445881521099734106302) (lf 16980091053) (lf 16980091053)) (node (lf 1080987069898670224) (lf 1376296) (lf 1080987069898670224) (lf 1080987069898670224)))) (node (node (node (lf 9463472261) (lf 119311441649815) (lf 1835104) (lf 9463472261)) (node (lf 1532059) (lf 1099005867595432100) (lf 1532059) (lf 1532059)) (node (lf 132503030833321) (lf 2007267) (lf 132503030833321) (lf 132503030833321)) (node (lf 13691822212) (lf 17249018097) (lf 13691822212) (lf 13691822212))) (node (node (lf 1677860873) (lf 14967070875) (lf 139654620758136) (lf 1677860873)) (node (lf 11342749829) (lf 1908841) (lf 11342749829) (lf 11342749829)) (node (lf 12685058213) (lf 16712130791) (lf 12685058213) (lf 12685058213)) (node (lf 14027432133) (lf 3260721) (lf 14027432133) (lf 14027432133))) (node (node (lf 14161240211) (lf 69825498701911) (lf 14161240211) (lf 14161240211)) (node (lf 468400752277372936) (lf 16175177933) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 12550824091) (lf 1024060) (lf 12550824091) (lf 12550824091)) (node (lf 14966972559) (lf 92369177608216) (lf 14966972559) (lf 14966972559))) (node (node (lf 5838675991) (lf 17114587343) (lf 5838675991) (lf 5838675991)) (node (lf 11879702671) (lf 140203773255855) (lf 11879702671) (lf 11879702671)) (node (lf 16980091053) (lf 9408965512754617893054) (lf 16980091053) (lf 16980091053)) (node (lf 679955) (lf 117659824472116) (lf 679955) (lf 679955)))) (node (node (node (lf 13221666949) (lf 9076798002144061571222) (lf 1884262) (lf 13221666949)) (node (lf 120958896734348) (lf 6980165702) (lf 120958896734348) (lf 120958896734348)) (node (lf 16174686377) (lf 2056419) (lf 16174686377) (lf 16174686377)) (node (lf 127008023109831) (lf 3187075) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 9731940485) (lf 1810525) (lf 9731940485) (lf 9731940485)) (node (lf 12148056197) (lf 8121098345) (lf 12148056197) (lf 12148056197)) (node (lf 3355754518) (lf 16577781975) (lf 3355754518) (lf 3355754518)) (node (lf 15906480325) (lf 3277151) (lf 15906480325) (lf 15906480325))) (node (node (lf 3556941843) (lf 15101321435) (lf 3556941843) (lf 3556941843)) (node (lf 1433773) (lf 16980484269) (lf 1433773) (lf 1433773)) (node (lf 21206900788) (lf 9445872513900345131196) (lf 21206900788) (lf 21206900788)) (node (lf 7584096337) (lf 126454038577176) (lf 7584096337) (lf 7584096337))) (node (node (lf 118207768879239) (lf 53332690051105) (lf 118207768879239) (lf 118207768879239)) (node (lf 16040452263) (lf 7584153680) (lf 16040452263) (lf 16040452263)) (node (lf 1564847) (lf 141304358969585) (lf 1564847) (lf 1564847)) (node (lf 119861130453138) (lf 131953475846196) (lf 119861130453138) (lf 119861130453138))))) (node (node (node (node (lf 1106053) (lf 1761367) (lf 126458199326806) (lf 1106053)) (node (lf 17593863946260) (lf 1153045214564942032) (lf 17593863946260) (lf 17593863946260)) (node (lf 62125695639569) (lf 132507191877809) (lf 62125695639569) (lf 62125695639569)) (node (lf 1564849) (lf 141304224751857) (lf 1564849) (lf 1564849))) (node (node (lf 13355786375) (lf 136903762043033) (lf 1966192) (lf 13355786375)) (node (lf 999903581216882830) (lf 131407143297191) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 12550840499) (lf 9224480056518695862450) (lf 12550840499) (lf 12550840499)) (node (lf 5436399685) (lf 3293473) (lf 5436399685) (lf 5436399685))) (node (node (lf 11745239183) (lf 16980353243) (lf 11745239183) (lf 11745239183)) (node (lf 127005338443943) (lf 16712016103) (lf 127005338443943) (lf 127005338443943)) (node (lf 2039977) (lf 16980598971) (lf 2039977) (lf 2039977)) (node (lf 14966989007) (lf 83572547584016) (lf 14966989007) (lf 14966989007))) (node (node (lf 10268876933) (lf 15101321423) (lf 10268876933) (lf 10268876933)) (node (lf 15906250925) (lf 132507192058031) (lf 15906250925) (lf 15906250925)) (node (lf 1548469) (lf 1040478) (lf 1548469) (lf 1548469)) (node (lf 132506252353741) (lf 139648178307096) (lf 132506252353741) (lf 132506252353741)))) (node (node (node (lf 1089541) (lf 51682885550102) (lf 138552827412566) (lf 1089541)) (node (lf 972861642219094152) (lf 1099008067021586628) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11879702673) (lf 679987) (lf 11879702673) (lf 11879702673)) (node (lf 1613893) (lf 17249050865) (lf 1613893) (lf 1613893))) (node (node (lf 22541666164743) (lf 136354476007576) (lf 138554572243056) (lf 22541666164743)) (node (lf 160531382312964) (lf 9076843046387410583718) (lf 160531382312964) (lf 160531382312964)) (node (lf 1482805) (lf 16980549813) (lf 1482805) (lf 1482805)) (node (lf 1695949) (lf 3162407) (lf 1695949) (lf 1695949))) (node (node (lf 3025491222364862709779) (lf 16980353229) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1384489) (lf 16712081641) (lf 1384489) (lf 1384489)) (node (lf 12819341499) (lf 1144052860663316666) (lf 12819341499) (lf 12819341499)) (node (lf 16040714439) (lf 126453501706256) (lf 16040714439) (lf 16040714439))) (node (node (lf 1677910035) (lf 140202699579599) (lf 1677910035) (lf 1677910035)) (node (lf 15906218125) (lf 140203773452495) (lf 15906218125) (lf 15906218125)) (node (lf 2072765) (lf 9445881521099733975230) (lf 2072765) (lf 2072765)) (node (lf 1080987069898653840) (lf 131952670539816) (lf 1080987069898653840) (lf 1080987069898653840)))) (node (node (node (lf 13221568645) (lf 118211661586583) (lf 136354475212896) (lf 13221568645)) (node (lf 1794203) (lf 1099008066618687652) (lf 1794203) (lf 1794203)) (node (lf 11879686289) (lf 2056439) (lf 11879686289) (lf 11879686289)) (node (lf 1630279) (lf 17249018081) (lf 1630279) (lf 1630279))) (node (node (lf 2751602697) (lf 14698569883) (lf 139654889193596) (lf 2751602697)) (node (lf 99517413499013) (lf 8121032807) (lf 99517413499013) (lf 99517413499013)) (node (lf 9002857884217955877012) (lf 16712130775) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832771277) (lf 3309885) (lf 14832771277) (lf 14832771277))) (node (node (lf 7748434236364146507923) (lf 192420978090070) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11342766245) (lf 16175177901) (lf 11342766245) (lf 11342766245)) (node (lf 16845856923) (lf 8389361724) (lf 16845856923) (lf 16845856923)) (node (lf 16040714383) (lf 98966247473176) (lf 16040714383) (lf 16040714383))) (node (node (lf 5838659603) (lf 9371954918371161194702) (lf 5838659603) (lf 5838659603)) (node (lf 16040468655) (lf 1080995317645164718) (lf 16040468655) (lf 16040468655)) (node (lf 1564735) (lf 141304359002361) (lf 1564735) (lf 1564735)) (node (lf 5839151123) (lf 123157382692916) (lf 5839151123) (lf 5839151123)))) (node (node (node (lf 13221798021) (lf 9076798002144061472918) (lf 131956831289446) (lf 13221798021)) (node (lf 104463940632718) (lf 6980165670) (lf 104463940632718) (lf 104463940632718)) (node (lf 16174686353) (lf 2056403) (lf 16174686353) (lf 16174686353)) (node (lf 118211393151111) (lf 3293443) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 11611021453) (lf 8389402717) (lf 11611021453) (lf 11611021453)) (node (lf 810742502202318980) (lf 66528037642281) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1482921) (lf 2039929) (lf 1482921) (lf 1482921)) (node (lf 13758931085) (lf 3318163) (lf 13758931085) (lf 13758931085))) (node (node (lf 1677893637) (lf 123710025162959) (lf 1677893637) (lf 1677893637)) (node (lf 1532077) (lf 15906480301) (lf 1532077) (lf 1532077)) (node (lf 12685107381) (lf 9445872513900345000124) (lf 12685107381) (lf 12685107381)) (node (lf 7583965201) (lf 1245208) (lf 7583965201) (lf 7583965201))) (node (node (lf 14429642899) (lf 53332622934096) (lf 14429642899) (lf 14429642899)) (node (lf 16040583343) (lf 7584153648) (lf 16040583343) (lf 16040583343)) (node (lf 17114325167) (lf 17249067257) (lf 17114325167) (lf 17114325167)) (node (lf 6174687300) (lf 136351522422836) (lf 6174687300) (lf 6174687300))))) (node (node (node (node (lf 1204357) (lf 51682885648454) (lf 1753174) (lf 1204357)) (node (lf 13745371906056) (lf 1153045214564909264) (lf 13745371906056) (lf 13745371906056)) (node (lf 167129056083984) (lf 9445818464107210014896) (lf 167129056083984) (lf 167129056083984)) (node (lf 2105533) (lf 141304224751841) (lf 2105533) (lf 2105533))) (node (node (lf 13355835527) (lf 136904298930329) (lf 2031736) (lf 13355835527)) (node (lf 53328528744465) (lf 9076870068535266394310) (lf 53328528744465) (lf 53328528744465)) (node (lf 12148170899) (lf 16980582645) (lf 12148170899) (lf 12148170899)) (node (lf 4765294601) (lf 3178789) (lf 4765294601) (lf 4765294601))) (node (node (lf 11745222791) (lf 139103322218701) (lf 11745222791) (lf 11745222791)) (node (lf 127004935774343) (lf 15638257833) (lf 127004935774343) (lf 127004935774343)) (node (lf 2039961) (lf 17114816731) (lf 2039961) (lf 2039961)) (node (lf 16040730831) (lf 92368640737296) (lf 16040730831) (lf 16040730831))) (node (node (lf 12147925125) (lf 17114603743) (lf 12147925125) (lf 12147925125)) (node (lf 12684992677) (lf 140203907735759) (lf 12684992677) (lf 12684992677)) (node (lf 16980091061) (lf 1040446) (lf 16980091061) (lf 16980091061)) (node (lf 132506252353681) (lf 98967321215016) (lf 132506252353681) (lf 132506252353681)))) (node (node (node (lf 4630683653) (lf 119311441748167) (lf 139652339056726) (lf 4630683653)) (node (lf 2310171) (lf 1099008067021586596) (lf 2310171) (lf 2310171)) (node (lf 16174686383) (lf 671794) (lf 16174686383) (lf 16174686383)) (node (lf 565253) (lf 17249050849) (lf 565253) (lf 565253))) (node (node (lf 1677795335) (lf 14967087323) (lf 139654083887216) (lf 1677795335)) (node (lf 160532187619332) (lf 9076870068535266164902) (lf 160532187619332) (lf 160532187619332)) (node (lf 32988906012692) (lf 2007221) (lf 32988906012692) (lf 32988906012692)) (node (lf 1794255) (lf 3211559) (lf 1794255) (lf 1794255))) (node (node (lf 10403111059) (lf 1135030266232520908) (lf 10403111059) (lf 10403111059)) (node (lf 22542605918217) (lf 16175145129) (lf 22542605918217) (lf 22542605918217)) (node (lf 12685107379) (lf 2072701) (lf 12685107379) (lf 12685107379)) (node (lf 13893165199) (lf 1179664) (lf 13893165199) (lf 13893165199))) (node (node (lf 1677910023) (lf 14967038159) (lf 1677910023) (lf 1677910023)) (node (lf 8707709976289488437388) (lf 140203773452463) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12685058221) (lf 9445881521099197104318) (lf 12685058221) (lf 12685058221)) (node (lf 1728595) (lf 136350717116456) (lf 1728595) (lf 1728595)))) (node (node (node (lf 13221601413) (lf 9076798002144061571270) (lf 138553498501216) (lf 13221601413)) (node (lf 103364428988556) (lf 1099008067021340836) (lf 103364428988556) (lf 103364428988556)) (node (lf 16174686381) (lf 2023651) (lf 16174686381) (lf 16174686381)) (node (lf 6912925767) (lf 17248952545) (lf 6912925767) (lf 6912925767))) (node (node (lf 2751668233) (lf 16846119067) (lf 2751668233) (lf 2751668233)) (node (lf 12148121765) (lf 66527500754985) (lf 12148121765) (lf 12148121765)) (node (lf 4161159206) (lf 17114783975) (lf 4161159206) (lf 4161159206)) (node (lf 15906513101) (lf 3350935) (lf 15906513101) (lf 15906513101))) (node (node (lf 1220629) (lf 123710025195735) (lf 1220629) (lf 1220629)) (node (lf 11879653543) (lf 139104396091565) (lf 11879653543) (lf 11879653543)) (node (lf 9224227824150620029082) (lf 139105067180253) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8781650092566125265038) (lf 117657945423896) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 118207768879251) (lf 1843297) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 1144046262788145326) (lf 12819226791) (lf 12819226791)) (node (lf 1564859) (lf 141304359002353) (lf 1564859) (lf 1564859)) (node (lf 14698602707) (lf 126455917625396) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 7231862348606289805445) (lf 9076798001593970114710) (lf 136354877866086) (lf 7231862348606289805445)) (node (lf 122058542629014) (lf 57181517430822) (lf 122058542629014) (lf 122058542629014)) (node (lf 8855234388183685070992) (lf 2056371) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 127008023044231) (lf 3326211) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 11610988677) (lf 191323345518685) (lf 11610988677) (lf 11610988677)) (node (lf 1368103) (lf 7584161833) (lf 1368103) (lf 1368103)) (node (lf 1482905) (lf 9445854497302812360920) (lf 1482905) (lf 1482905)) (node (lf 15906611405) (lf 3285391) (lf 15906611405) (lf 15906611405))) (node (node (lf 3556974613) (lf 140202833862871) (lf 3556974613) (lf 3556974613)) (node (lf 1532079) (lf 1135039063399170220) (lf 1532079) (lf 1532079)) (node (lf 1548475) (lf 9445872513899808129212) (lf 1548475) (lf 1548475)) (node (lf 62128917192721) (lf 131951596797976) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 14429642887) (lf 53332622835744) (lf 14429642887) (lf 14429642887)) (node (lf 16040452239) (lf 62129386946608) (lf 16040452239) (lf 16040452239)) (node (lf 2089151) (lf 141304358904033) (lf 2089151) (lf 2089151)) (node (lf 6174687252) (lf 138550545711156) (lf 6174687252) (lf 6174687252))))) (node (node (node (node (lf 1204359) (lf 51682885648406) (lf 131955757547606) (lf 1204359)) (node (lf 17593863946248) (lf 1153045214430691536) (lf 17593863946248) (lf 17593863946248)) (node (lf 11879702697) (lf 9445818464106941382832) (lf 11879702697) (lf 11879702697)) (node (lf 2105521) (lf 17249050873) (lf 2105521) (lf 2105521))) (node (node (lf 13355901063) (lf 123159866687640) (lf 2064508) (lf 13355901063)) (node (lf 158336117121040) (lf 9076870068535266394278) (lf 158336117121040) (lf 158336117121040)) (node (lf 12550824083) (lf 2040053) (lf 12550824083) (lf 12550824083)) (node (lf 57179973926980) (lf 3309861) (lf 57179973926980) (lf 57179973926980))) (node (node (lf 13892968591) (lf 15101305037) (lf 13892968591) (lf 13892968591)) (node (lf 127005338427527) (lf 136905372803303) (lf 127005338427527) (lf 127005338427527)) (node (lf 16711491737) (lf 17114816699) (lf 16711491737) (lf 16711491737)) (node (lf 14027448463) (lf 117657408552976) (lf 14027448463) (lf 14027448463))) (node (node (lf 810731505810817156) (lf 140202699612375) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 15906218149) (lf 140203907735727) (lf 15906218149) (lf 15906218149)) (node (lf 1548461) (lf 9445881521099734106334) (lf 1548461) (lf 1548461)) (node (lf 1080978823360118928) (lf 126455112319016) (lf 1080978823360118928) (lf 1080978823360118928)))) (node (node (node (lf 4630814725) (lf 122610110881991) (lf 126458870415456) (lf 4630814725)) (node (lf 1269907) (lf 1062977070576468132) (lf 1269907) (lf 1269907)) (node (lf 11879686313) (lf 2056437) (lf 11879686313) (lf 11879686313)) (node (lf 13758931077) (lf 141303956250849) (lf 13758931077) (lf 13758931077))) (node (node (lf 1677795333) (lf 14967070931) (lf 138555109113976) (lf 1677795333)) (node (lf 11611218085) (lf 9076870067985174806694) (lf 11611218085) (lf 11611218085)) (node (lf 29140413874196) (lf 17114800375) (lf 29140413874196) (lf 29140413874196)) (node (lf 14631420108) (lf 3309863) (lf 14631420108) (lf 14631420108))) (node (node (lf 12013756563) (lf 1826911) (lf 12013756563) (lf 12013756563)) (node (lf 468396903785332744) (lf 16980517101) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 12819325107) (lf 1024092) (lf 12819325107) (lf 12819325107)) (node (lf 16040845519) (lf 139647641436176) (lf 16040845519) (lf 16040845519))) (node (node (lf 47830433718279) (lf 17114587351) (lf 47830433718279) (lf 47830433718279)) (node (lf 11879702695) (lf 131407143362735) (lf 11879702695) (lf 11879702695)) (node (lf 16980091061) (lf 9445881518900173848766) (lf 16980091061) (lf 16980091061)) (node (lf 712787) (lf 138549740404776) (lf 712787) (lf 712787)))) (node (node (node (lf 11074183301) (lf 8191327264458147414166) (lf 139653010145376) (lf 11074183301)) (node (lf 120956615032972) (lf 1892455) (lf 120956615032972) (lf 120956615032972)) (node (lf 11879653521) (lf 2023635) (lf 11879653521) (lf 11879653521)) (node (lf 5839052807) (lf 3162371) (lf 5839052807) (lf 5839052807))) (node (node (lf 84122371432581) (lf 9224371956933029675162) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611185285) (lf 7047274537) (lf 11611185285) (lf 11611185285)) (node (lf 4161159190) (lf 17114783959) (lf 4161159190) (lf 4161159190)) (node (lf 14832738501) (lf 3342685) (lf 14832738501) (lf 14832738501))) (node (node (lf 1677893651) (lf 140202833862875) (lf 1677893651) (lf 1677893651)) (node (lf 8560081976655523119240) (lf 16980484301) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1548349) (lf 9445872513900345131228) (lf 1548349) (lf 1548349)) (node (lf 1712209) (lf 123155503644696) (lf 1712209) (lf 1712209))) (node (node (lf 14429659287) (lf 53332690051153) (lf 14429659287) (lf 14429659287)) (node (lf 11745419407) (lf 1144045712428351662) (lf 11745419407) (lf 11745419407)) (node (lf 17114325179) (lf 17249067261) (lf 17114325179) (lf 17114325179)) (node (lf 14430134419) (lf 1474612) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 2617319431) (lf 136904298930391) (lf 138553901154406) (lf 2617319431)) (node (lf 122058542629006) (lf 128108608413863) (lf 122058542629006) (lf 122058542629006)) (node (lf 434227) (lf 1859795) (lf 434227) (lf 434227)) (node (lf 117661570228358) (lf 3350935) (lf 117661570228358) (lf 117661570228358))) (node (node (lf 918828891648401540) (lf 139103322218715) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6912548903) (lf 8121032745) (lf 6912548903) (lf 6912548903)) (node (lf 2039989) (lf 17114833147) (lf 2039989) (lf 2039989)) (node (lf 15906480269) (lf 3187075) (lf 15906480269) (lf 15906480269))) (node (node (lf 10268876947) (lf 15101321431) (lf 10268876947) (lf 10268876947)) (node (lf 12483674284) (lf 140203907735783) (lf 12483674284) (lf 12483674284)) (node (lf 139100906021045) (lf 9445872510601273245884) (lf 139100906021045) (lf 139100906021045)) (node (lf 132506252353743) (lf 136349643374616) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 963853893275631750) (lf 123709890961617) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8781505959783715618958) (lf 132507192107185) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 17114325179) (lf 17249067249) (lf 17114325179) (lf 17114325179)) (node (lf 5503483924) (lf 139650057355316) (lf 5503483924) (lf 5503483924))))))
set_option maxRecDepth 65536 in
private def p2587750 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81a041c05d0105 0x5ec06f420783de 0xc3c1ae417782ee 0x174096417b86be) (w 0x9ac10a435d823e 0x654105435f866e 0xa3c18882948417 0xc5c18d8366851f)) (q (w 0xc4608f8136852b 0x7f221ac33f06ad 0xc5c10d443783de 0xdcc21a4217842e) (w 0xff41ff821b864a 0xb3c1fe431787f6 0xe4c20a443587f2 0x5e406f4439870e))) (q (q (w 0xddc1ad417582ea 0xe1c219443b867e 0x5041f6443d86f6 0xcac21d443f828a) (w 0xe04140444182ca 0x10bc1bb84308887 0x50c1ef442f887a 0xd6221fc43f07a2)) (q (w 0xf041d04445867e 0xf0608780de8743 0x5ea223c11f025d 0x5941ad4449859e) (w 0xd0c06f444b8656 0x113e12f8216889b 0x7fa228c2cf0609 0x37409444538616)))) (q (q (q (w 0x11560a1813f0192 0x26c0e4823104e5 0xd2419142318142 0xd26065843e84e7) (w 0xf8c102c2510409 0x4d608f813488af 0xf0a22cc33f06cd 0x39c16e40338066)) (q (w 0x28a22dc28b0522 0xaf40d3445d811e 0x8160f78204834f 0x8ec22d818b03f5) (w 0x8141f1837907c2 0x8160c9832703de 0x6ac102837308ad 0x64c10181ef033e))) (q (q (w 0x816150829f0052 0xd040498243046d 0xf540cc81af03ea 0xb5c1454379840a) (w 0xb5c14644578316 0x64c0d383d101a6 0x115c19282a1053e 0xc94150829f06f2)) (q (w 0x69e1c183dd03b2 0x5c60b0817101bd 0xd2a1bcc39f0739 0x11541cec323046a) (w 0x27c050804d0426 0x3d41bd804d8052 0xa8419880dd01ee 0x32410281a707aa))))) (q (q (q (q (w 0x69e19381430052 0x69c12781d904f5 0xf820d3c39107ba 0x69e0d3823b070e) (w 0xcf2102c3410645 0x9d41988213844e 0xc9c10181a7053e 0x3dc07a80a0873f)) (q (w 0xa40a184578192 0xf5419e820f0422 0x69c14f8331073e 0xcec1a441a7864e) (w 0xe7e193833c8693 0xd9a22fc1570311 0xc3c19e4461841e 0x118e1b78369041e))) (q (q (w 0x118c07a81430191 0x5f41b744658052 0xa4232819f0392 0x1196198829f0546) (w 0x322233c1c9033d 0xdba06ac0ef01aa 0xd1c06f446788ce 0xaf40ec81a888d3)) (q (w 0x64c236c03508d7 0x11c608f813888df 0x37407b80f50099 0x9f2026c1430192) (w 0xc9c14541dd83ba 0x11d611d834e88e7 0x3be07a80ef0311 0x9ca23bc0910139)))) (q (q (q (w 0x30c06f427383ea 0x11ee02e844688f3 0x37a23ec11f0259 0xcf20adc16d02b6) (w 0x1186192833f08c2 0x11fe225831d0265 0x37c16dc2db0519 0xd141a380d3035e)) (q (w 0x83c07a83670192 0xc9c014833d08c6 0xa7c1988433087a 0x34e0cc82a10546) (w 0xd0400284550645 0xa4416b81af0322 0x11561938029051a 0x2a409f847b07fd))) (q (q (w 0xcf4230820d08aa 0xcc419380d3087a 0x66415082a3053e 0x4be02e812e81a7) (w 0xf12027c04f0251 0x115a018c0350062 0xe1c19e820f0422 0xc9414f80290662)) (q (w 0xb64146420d8286 0xe641cb8000878b 0xcf4107804c872f 0xa7c0148331064e) (w 0xe4406983610542 0x23c04e404d8856 0x50c23683ee81a7 0x11d4106804d0326)))))) (q (q (q (q (q (w 0x1c4104404d834e 0x7bc0d38193041b 0x10da0d3c04d0816 0x832150c23b00ba) (w 0x11d40d3439983de 0xffe0368086834f 0xda221bc387034d 0x10dc109443d867e)) (q (w 0xcc402681a7064a 0x4e2026c29f04ea 0x69e03882090616 0xaf401a810301a1) (w 0x10de0c9846a8427 0xc8a026c1450099 0x119a0a9c15302a2 0x8941cf445588c6))) (q (q (w 0x51c0644457882e 0xa422b845501ea 0x51e198839e81eb 0x51c10f83990819) (w 0x11941f184170326 0xa7c151804d01ea 0x6e414640f58662 0x1341c98416828f)) (q (w 0x76c17e429f81ea 0x3d41bd829e8547 0xa7e01a808481eb 0x6d618381b50609) (w 0xaaa1ccc199044d 0xe7e19882c30512 0x11560fa82550429 0x115e0ae816701bd)))) (q (q (q (w 0xbd2132c26506d5 0x97c14244618396 0x556048815488c7 0x2232c2cf06b1) (w 0x65414e437986f2 0xf0c08183dc853b 0x11ae234836888cf 0x11a2240c2890549)) (q (w 0x120e1b7836b05ce 0xdaa242c3190525 0x121e23480df02fe 0xdb61b6831306dd) (w 0xf12027c151009d 0xe6c00041518652 0xdbe1df83aa8003 0xe8a1cdc3bd0761))) (q (q (w 0xeec00043a38776 0xea61da83a88003 0x4b2151c2b90545 0x38c226412d88a6) (w 0xdaa071c17b06b6 0x42c06f43ab867e 0x48c0aa41138226 0x624089834302ab)) (q (w 0x7dc03d80528763 0x14e030808f024a 0xeaa030c00f0401 0x5f40c4412586ee) (w 0xeee01a8086876b 0x3b21dec351084d 0x5cc0c443bf837a 0xe9e00083a6878b))))) (q (q (q (q (w 0x113603d807d0011 0x622229c3770889 0xdfc1da448982ea 0x12361ba84588917) (w 0x11fa247c26f0865 0x10a223fc32b02ca 0x10b2220c4270882 0x10ca248c3770716)) (q (w 0x1246248842b06fe 0x222249c2df06d9 0xac1ff4495806a 0x120c08a818887ff) (w 0x6ba24bc37f02fa 0x120a24cc24b0486 0x11aa24dc37f02ee 0xdfc08a810d02ee))) (q (q (w 0x127608d818888d7 0x12224fc193042d 0xd0c1ac40498072 0x128e1b984448943) (w 0x129608a810d01bd 0x129e03481930439 0x322254c0930129 0x12ae15582a501f2)) (q (w 0x22256c0fb05e5 0x99c10a44af83ee 0xa9407a82a68963 0x68207ac32f06c2) (w 0x7e419144b38396 0xcd416f846a896b 0x10f61bb843c88d7 0x114a13dc24f04f5)))) (q (q (q (w 0xcae1958165059e 0xf9a08ec0f30239 0x2d414643e78566 0x134153445385a6) (w 0xa24146404d854a 0xb0c1448472896f 0xb0c144804c8973 0xcbc1d5404d8662)) (q (w 0x12f61bd836a8977 0xc8e19382890645 0xc3225fc3930501 0xca41ad44c1823e) (w 0x7960f282828987 0x1316167832906ad 0x5ea263c0e70175 0xe5414144c982d6))) (q (q (w 0xb94138836c8997 0xcfc0b48358899b 0x22a1acc2d90652 0x4603180990022) (w 0x12ea045c1e10509 0xb0c19e44bb86e6 0x8540138218899f 0x87c1c7833c89a3)) (q (w 0xb3c146438f8666 0xcc419384ce89a7 0x8ce11981f8899f 0xdaa098c1310519) (w 0x772256c367095a 0x66c10e41dd814a 0xc4c18d84d08337 0x128616784a089ab))))))) (q (q (q (q (q (q (w 0x8da232c32908c9 0x7d426844d78482 0xc8e198832289b3 0xc1226dc16f0891) (w 0x9f226ec309038a 0xba4182427d849e 0x137e0fa821885d3 0xd5a270c3890891)) (q (w 0xca419f82cf06ea 0xa66159829886eb 0x12ba0aac17f02a9 0xce410b8219033a) (w 0x138e07982f4895f 0xa921e0c1070781 0xce40cf44e5866a 0x81a273c2a70552))) (q (q (w 0x6c05d420780e2 0xa3423980e509d3 0xb3c22483570632 0xe2c0bd44eb8706) (w 0xae420d44ed82d6 0x52c06f44ef8566 0x3a61ad835701d2 0x52e19b81f50961)) (q (w 0xbce07e81d305e5 0x872258c1b90321 0xd8a278c3710636 0xad414d44f384a2) (w 0x13d6034821c856b 0x13de15481c109cd 0x122a27cc1cb033d 0xb7c07a44fb82ae)))) (q (q (q (w 0x13fe1c484c489fb 0x13f20e1c1c3050d 0xb2c19e44fd858e 0xc240e282f68a03) (w 0x92c1ab42f7860a 0x140e00d819086af 0x5ec146828b0496 0x92e23283190652)) (q (w 0xe760a9804f0739 0xd62251c3250945 0x46c245435986ee 0x12f619784bc8237) (w 0x13aa250c3290941 0x6ac0f444eb864e 0xc5415641e983d6 0xb2c27541eb8552))) (q (q (w 0xab60b583b08553 0xf9a1d8c24909b5 0xd401943e7857e 0x7961be81e48067) (w 0xdf61a082430895 0x92e1c182cf0495 0xa7a0dcc1b902f5 0x6dc281429f80e2)) (q (w 0x13ae114828089b7 0x872282c0710109 0xa02283c33703ea 0xdcc22c41c38386) (w 0xcdc12e821c8a13 0x78c12382828a17 0x9960be82648a1b 0x17e02f80630011))))) (q (q (q (q (w 0x18e00083af0181 0x14221d3c3a70155 0x8b40d743af865e 0x142605f829a845b) (w 0x6e2287c35902ed 0xb7c0f341b9836e 0xaaa0f3c1c10342 0x31619c80c5033a)) (q (w 0x4de08f8071026d 0xa9a281c5030519 0xa415245118582 0x67c1574513854e) (w 0x145602e8084855f 0x145e03880bf08e1 0x83228cc0190321 0xa2a106c1390616))) (q (q (w 0x10f2185c28d09d2 0x87c0cf443d866a 0xa7605f829c8a37 0x85228ec1ed03f9) (w 0x940d0446f88de 0x2fc01a80ce8a3f 0x148e1e283648a43 0x13261c682490991)) (q (w 0xac1048021019d 0xe241d8402180de 0x1be17c84228057 0xea41bc80ad0041) (w 0x8f40ac83508043 0x65c00083b3076e 0x16c02b80210412 0x108a010c1ef0256)))) (q (q (q (w 0xd3c17c84270056 0x840fd81a30822 0x1102010c1ef0412 0x108a015c2390476) (w 0xf3417c81630236 0x68c04380a50852 0x94401581fb006a 0xa7c03882090042)) (q (w 0x212010c1ef040e 0x7bc0ff8209034a 0x4740c4402b80e2 0xcac1ac82ad06da) (w 0x2b60be816306ee 0x120a010c02107d1 0x13aa067c49702ce 0x52208dc38d0492))) (q (q (w 0x86010833b0102 0xf6c08ec13d07ed 0x1302010c021027b 0x86010816783de) (w 0xb0416f828909c9 0x68e16784ec832f 0x1442025c0730095 0x1ce19a828905be)) (q (w 0x2ea0d2c2c10515 0xa240d241fb85b2 0x860658020834b 0xfda0ffc34f084d) (w 0xb9c22b420982ce 0xdfc08c836d0916 0xe400e423d82fa 0xf5c02e83f2803b)))))) (q (q (q (q (q (w 0xdb417980a0853f 0xf7402e83f8855b 0x42408880de85cf 0xcae072817a8213) (w 0x115c04883c10311 0xe2609d83f686f3 0x59c01083a987d2 0x59e05781508043)) (q (w 0x6ba1d8c2e3054d 0xa0428681df0482 0x11a40aa43b7850a 0xb34146415581be) (w 0xb6406f43c1859e 0xa3400c84b0879b 0x91c0d740198522 0x5f425e44418482))) (q (q (w 0x122e0f0803e8907 0xec224bc19108b5 0xc641a180df08f2 0x8fc12281ae8763) (w 0x12f601680848963 0xdc605082f306e1 0xa1a0bfc17f08ed 0x98c0d7844103c6)) (q (w 0xd720f1c3b704b2 0xde404f426382ae 0x47c054812e850f 0x5c408482e886f3) (w 0x42426e416182c2 0xb3416781610942 0x20410184ea8213 0x104c1248413049e)))) (q (q (q (w 0xbcc083828682c3 0xdb40b5823d0312 0x10c40be8125066a 0x12d211ec24f04a2) (w 0xa0a027c04f011e 0x10ea047c1c90382 0x73c1d541c982d6 0x12aa143c33f06d2)) (q (w 0x33404242e989f2 0x1c408f813908f6 0x5141ed40cd80ba 0x82609f820885e7) (w 0x8b2072c0e50175 0x5c4222843b037a 0xeac21e828705da 0x5de194835902ee))) (q (q (w 0x13a40c881690371 0xb04145828d0036 0x5a61448329059e 0xa420bbc33502ed) (w 0x6f6194828b03f6 0x2e40dcc1b90321 0x8b609d83ec83f7 0x11421acc1710311)) (q (w 0x12921b4c17105c6 0xca426943b78942 0x5c4176843c88a3 0xbb4153443d8a1e) (w 0xa2c0b281fa88ef 0xa241678169051a 0xac41f383eb0652 0x2c40dc828a82d3))))) (q (q (q (q (w 0xca414483c1059e 0x7ee0a083dc8373 0x6e40fd811906d1 0xae41f484230716) (w 0x106401082b1057e 0xa720fdc209084a 0xa760fd843f056e 0xa741b4c2b30041)) (q (w 0x9440b041fb83f6 0x58611e8160853b 0x2b211ec2d70889 0x81c0fd40ad849e) (w 0x81a14ec1fb053a 0x143c1d5416182c2 0x2ac23d43ab866a 0xf0626083f68157))) (q (q (w 0x10a21f3c05d0055 0xeae12784190756 0xac1038251053d 0x82414e402b8102) (w 0xc141718170853b 0xfd421a81190372 0xf9c158834d07f2 0xafc15c82b302d2)) (q (w 0x6e60fd829d0042 0x7ec0dc838d0055 0x94408d84128057 0x2041018207049e) (w 0x5a208dc1fb0412 0x8415c82bf0276 0xe2c09d83ea82d3 0x8415f82b902d2)))) (q (q (q (w 0x1072015c02b0236 0x46e1fd81770a2e 0x46e08d816107d9 0x5dc20e80ad0415) (w 0x8b408d80cb00e2 0xd3421784310236 0x2b601581fb0412 0x124415983ab040d)) (q (w 0xac05680210572 0x11da015c1fb069a 0x2b619a80df08f2 0x37a08dc24306b5) (w 0x384146416185aa 0xb2c12540e18616 0x5de16084b682d3 0xd5a0dcc3430799))) (q (q (w 0xc17441fb85ae 0xd6c0dc817a840f 0x6440de41b982e2 0x542105c0030413) (w 0x8ca0a8c2d90656 0x3f4157405180a2 0x141a022c047008a 0xe04132404784ce)) (q (w 0x7ee19481fa845b 0x552025c1210095 0xca40dc412182b6 0x11607b804482ab) (w 0x12a067c17d019d 0xdfc067404b83e6 0xaf415b841a819f 0x5ec1a1816081ef)))))))) (q (q (q (q (q (q (q (w 0x13a0b0c17106b6 0x24c04e404f8126 0xb0c17580f48373 0x122c14140f58512) (w 0x10f421d41f38132 0x62408580e28467 0xeb41d0808c81c7 0xbc03180c10096)) (q (w 0x47c09c8505005a 0xae417c402d80e2 0x18e11384ce8097 0xa1a046c32902ed) (w 0x5f4266410b8a1e 0x2fc0ca81a682ef 0xaa418c8130832b 0xb2c16784c50892))) (q (q (w 0x6f40d581908263 0x12ac07c800305ea 0xb0c198839f054a 0xd8c21441a78512) (w 0x92e08182fc837b 0x1be21181d900dd 0x1322128c1d905f1 0x1a40424265859e)) (q (w 0xb842404287843a 0xaa616182a4853b 0xa9c15280290191 0xb561a084c2855f) (w 0x21e04384a70351 0xfc20d4c3370459 0xb5c264422d8056 0xbf60e081ae85c3)))) (q (q (q (w 0x884124825f0501 0x96c0454305871a 0xbac0cc84e48117 0xa4400980d68657) (w 0xa2415440138162 0xa403942a98662 0xb241d84073832e 0x92e0ed824a86af)) (q (w 0x6ba1cfc2c30521 0x11ca1d0c26b04ce 0xb2c1938291098e 0x236167808c8523) (w 0x13c2142c2210509 0x28419b81cd03a6 0x1640f881fc83a7 0xe0412e828480b3))) (q (q (w 0x7f60d9828083e3 0x852047c08f033d 0x113a142c333043e 0x21d5c22100ee) (w 0xbd2000c05700b6 0x15e15582a501f2 0x134202dc26f0905 0x8ec21940f984aa)) (q (w 0xa760cc829c875b 0xa2a1d8c3910a01 0x21a145c2cb05a2 0x13dc1834087806a) (w 0x95612a84de879b 0xe7e1938289073d 0x6bc13582f1075d 0x128c0fd81710486))))) (q (q (q (q (w 0xcfc1b0833b062e 0x90e1fe822d06e6 0x12ec1d780fb090d 0xcbc16b82d90742) (w 0x90c1fe822d06e6 0xb6622684ae8487 0xff4178c16b02d1 0xfe421b81a6862f)) (q (w 0x5141e98035062e 0xff40a183e50486 0xfd415b82f8834f 0x7640d3814307ca) (w 0xff40b5816907f2 0x69e11683fc82d3 0xff4258825f097d 0x5a41f981a7043e))) (q (q (w 0x8b412481c2845b 0xfcc1c281a7043e 0x133a0b4c3fd02d2 0x73428f41a7843e) (w 0x73622b81888387 0x23a067c26f019d 0xa2415482a70052 0x352047c3310586)) (q (w 0xa615282a70052 0x82028c0510739 0xb040da422d857e 0x33e19b80ce836b) (w 0x4360868171076d 0x6820b8c3390539 0x85a0a5c14b09b2 0x8e41a7424385fa)))) (q (q (q (w 0x65c039819e853b 0x65e0d6824c80e7 0x7140e0829506bd 0x4361c5810c852b) (w 0x42e1bb83370215 0xb9413583370919 0x5c616081708553 0x31614482c50189)) (q (w 0x862172c3370935 0xd14256421984fa 0xbf61bf849284fb 0xdac07480fb08b1) (w 0x1f40cd40e9867e 0xc5e07d82f48337 0x59e14482c502cd 0x5600a81bb0321))) (q (q (w 0x114a018c0310109 0x7d41024085865a 0xd7e01583d4840b 0x2621b0c1b70505) (w 0xac20440e581ca 0x6fc0dd84b8873b 0x69426d808c8377 0x30409c43af859e)) (q (w 0x5de1bf81768183 0xec207cc1f501f1 0xc9c14543b1864e 0xa5613582948517) (w 0x74a098c3270261 0xc4c1ab41d384e2 0xd5e15b852084e3 0xd421dbc2410995)))))) (q (q (q (q (q (w 0x4ec1e0435182ae 0x8415f83e903de 0x9240b780988277 0xb3c242846482df) (w 0xe3a0f7c3290716 0x7f4231438f8596 0xac20141fd84be 0x6e613481b88783)) (q (w 0x11a21e9c14307dd 0x7f412143e585da 0x9540fec25f08c6 0xff408f813900d2) (w 0x102c199821f027e 0x10e40a283e1032a 0x90e1e980bf04ea 0x107c13a8439099d))) (q (q (w 0x4fc0b442438486 0x90c10f840b019a 0x5a60a283e107a6 0x8c2121c09309ad) (w 0x11407d819f004e 0x125a022c4610396 0x15c25581ab0006 0xdaa022c0450512)) (q (w 0x3fa07dc34504d2 0xb0406381eb004a 0x7ae193838e8397 0x1ca0cbc1ab032d) (w 0x5dc039423181ea 0x12e0ec804a80e7 0xe540ef82610505 0x95603684bc83bf)))) (q (q (q (w 0xbe213ec1ad04f9 0x56c1fb41d783ae 0x5960b283f682b7 0x98612b8261035d) (w 0x21614482c10109 0xe3e19a834506d5 0x9f21e9c13f07ed 0xb4c17b427d84ce)) (q (w 0x60e0c1817502f2 0x90a17bc2ff01c1 0x74404d424384b2 0x1c28d409b813a) (w 0x1c17482ae813b 0x5c05d806701b2 0x5e16182890662 0x7461c8837b05e9))) (q (q (w 0x81212cc387099d 0xebc26243eb8252 0x4c2138c16704e2 0xa41834131875e) (w 0xa3405c830a8053 0x6ac22d82dd0322 0xa9406c80c7033e 0x31e14482af054e)) (q (w 0x57411a82ed0695 0x25c04c804f08ae 0x57601380a0812f 0x6c40e8830905e9) (w 0x6c06c81910356 0xc9c23980e10616 0x4c6193813081c3 0xe3a0b4c1690829))))) (q (q (q (q (w 0x1a41dd419f84ae 0xa8421341d18432 0xa4424b42198056 0xa4600182358322) (w 0xfaa16ec1bb0129 0x82610481af000a 0xbd425581ab0415 0xb62105c28908c2)) (q (w 0x53c25d42d984de 0x8161928267040a 0x49e1a181270645 0x133a03cc0790011) (w 0xc1e0a283d70726 0xc1c111821f07ad 0xc1e0a283d68447 0x6ac0dd8441012d))) (q (q (w 0x1c0018067092e 0xb0c063813f05d2 0xcc411283270512 0x23a04bc349069a) (w 0xa24198802904fe 0x8d2014c4cf0586 0xc22b806705ba 0xa417482e3000e)) (q (w 0xd241c9834d00a2 0xb0c0a28289064e 0x25c09f82310662 0x88c1838393099e) (w 0xf5c0d3835e800f 0x1c0b48439028a 0x14617a82ae800f 0x12ba033c079095d)))) (q (q (q (w 0x82a033c06700ea 0xb0c19880f505de 0xf4415e825080eb 0x51400383dd0692) (w 0xb5c1a081ae80f3 0x10a422b8522812f 0x13417b84fd05c6 0x4fc1a483270512)) (q (w 0x1c03c82c70722 0x1e60a3839e800f 0x27a07ac37301d1 0x48204fc0430302) (w 0xee04f80950076 0xa240638207092d 0xb0c1448078812b 0xbac135845880f3))) (q (q (w 0x3a416b8260827f 0x3a61c283250436 0x15c0a6809d0251 0x8bc27f835b0646) (w 0x23c0e781af0682 0xe141618289064a 0xf4c095822701d2 0x27619880070102)) (q (w 0x144c01283170145 0x13c02b851b004e 0xc940d7834109fe 0x89c07482c30512) (w 0x1c04083d30256 0xd6a012c09d0662 0x1c1e9832504c6 0x37c177808e804f))))))) (q (q (q (q (q (q (w 0x54401280270686 0x89c1618289070a 0x4b2012c0070102 0x12e40bd818b02ae) (w 0xf4c02e802505ae 0x1c0408227070a 0xa2428184b8804b 0xde41e940278586)) (q (w 0x53c04d408f800e 0x7e403f83230252 0xe7c0c880050006 0x9c1aa804f011e) (w 0x9411f82450962 0x4ac1928331044e 0xa24003808107a6 0x83c22e8008800b))) (q (q (w 0x9c409840258422 0x92013c3250706 0xc5c02b80fd0026 0x11e406f84e709c6) (w 0xcc40b380c5015a 0x9c1618289064a 0x86c0284013800a 0x12e418581b701b2)) (q (w 0xcc4009820905ae 0x1419283d30256 0x4e01382c30512 0xb5c17a8205035d) (w 0x4ac198830b055e 0xb0c144832507a6 0x8da012c0dd01b6 0x54c02b820f0932)))) (q (q (q (w 0xc9419881f5040a 0x4c1a182c30512 0x49a027c005004e 0x1e4058800903ee) (w 0x94062804f035e 0x9c00283250026 0xa940a180748027 0x1c040821f0732)) (q (w 0x9c16182890662 0x1400983d30256 0x384146400584b2 0xa2419383d30256) (w 0x12a40d740138586 0x8d400184ab0332 0x641cf8079002a 0x11ec1ae80a902ae))) (q (q (w 0x1c002812b0662 0xb0c144832707a6 0xc07240198286 0x1e40dd82e9002e) (w 0x20404a80c7048e 0x141e9812b000e 0xb0c14483270032 0xa42001c3310286)) (q (w 0xa400982e905a2 0xb0c0a180030462 0xcc41c983270512 0x6400283d30256) (w 0x2041bd80628007 0x4e00c8003000e 0x1c04082270761 0x11419880190006))))) (q (q (q (q (w 0x1419880130286 0x1341618289064e 0xe00c80030802 0x1c00183e707a5) (w 0x1619984548007 0xc22003c16307ed 0x1294169828b0362 0xc641a3849b035e)) (q (w 0x9bc0bb817d01f6 0xb2c197839100b6 0x9bc03d80d28027 0xd741fb401782fa) (w 0x52a00cc15702c6 0x1212012c1ad04ce 0xe0414a4027861e 0x5b41fb402983e2))) (q (q (w 0x13605983f6808b 0xfda027c13307ed 0x1941fb4051865a 0x18e09183f680af) (w 0xfda032c15f07ed 0x2e41fb4075816a 0x1ee095814880f3 0xfda03fc12b0175)) (q (w 0x14c1fb408f8896 0x25623f83f680a7 0xa7a04dc37d07ed 0x4841fb409d8256) (w 0x2b609582e68147 0xfda058c16f07ed 0xec1fb4085810a 0x9611080248077)))) (q (q (q (w 0xa8a059c08100f5 0xcec03d40b58206 0x27c0ad40b98196 0x9040f2403b8076) (w 0x99c1b3409f84ae 0x13a05dc337068a 0x7bc0db831d0a32 0x5941c5844908ca)) (q (w 0xac21340c780a2 0x7c40d9844281a7 0x1dc10e40db84ba 0x9a40da81ae81c3) (w 0xdfc17e846b05be 0x13a072c17702fa 0x3d2022c045009a 0x15c04c40e9865e))) (q (q (w 0x61400840398072 0x97c03b80670502 0x1e404a40118442 0x1407c81a080cf) (w 0xc0d68333043e 0x13e03c804e800b 0xfa207ac02b0809 0xc1407a40f98282)) (q (w 0x3f619d807b01f7 0x42414181d707b9 0xd7c12d838d0492 0xf7207ec0fb01fa) (w 0xacc15c83d902e2 0x3f607d835f01fa 0x2fc0f5846701a1 0xcf4158800307b2)))))) (q (q (q (q (q (w 0x22c01983250666 0xf7c21f838d043e 0xe72019c0fd06be 0x3f40198305028a) (w 0x50c0ca83e88067 0x22e019839d080a 0x70411c851d0509 0x87c12d8463097e)) (q (w 0xcc1c680fd80ba 0x78412482828207 0x41c0bc80fe8213 0x7140b5815501de) (w 0xe341248283038e 0xcc07fc08100f6 0x22e045825b0206 0xe3400180fd0805))) (q (q (w 0xca07ec02b0066 0x3541ac40b38166 0xa94155817505de 0x2cc06282c502ce) (w 0x107414483390332 0xe3404580fd073a 0xcc19d80fe8117 0xce04580f504b6)) (q (w 0xb840d7823f05a9 0xcc045c38d02d6 0xf7412583c28067 0x31601983888167) (w 0x96c14181c1050d 0xb5c189831b035e 0x924264808f0136 0x3ec1ef8035071a)))) (q (q (q (w 0x3141f4803307a6 0x3ac033803e8137 0x2c412484c9037e 0xcc1c6809b00aa) (w 0xe3412d8108807f 0x25c0bd403f807e 0xe3401f84b1011e 0x7ca01fc03302ca)) (q (w 0x15404a80e700f2 0xcc124816502f6 0x22c12d81ab071a 0x2cc27a803080ab) (w 0x3ec14181e10382 0x924047831b0626 0xfa415f838d0066 0x22c12d803f018a))) (q (q (w 0x59412484e100aa 0xe5a018c0f50066 0x302019c06b00da 0xcc2388515003e) (w 0x47c05583a506de 0xce15d8020803f 0x83201fc14307d1 0xa941538193017a)) (q (w 0x454076405580e2 0xa6110802880cf 0x9f2027c057009d 0xcd409f406b866e) (w 0x1c619280e880db 0x72a03cc22101b5 0xcdc012408b85c6 0x23e08783e8804b))))) (q (q (q (q (w 0xfa204ac11107d1 0x45c1f44097820e 0x2ae08c83e88137 0xfa2058c2cd07d1) (w 0xb241f440b3858a 0x30e06183e88183 0xfa2057c0af07d1 0x32c06440c581ae)) (q (w 0x1fe065807e8193 0x31203dc0cb00f5 0x11204ac095015e 0x11618e830f00ae) (w 0x3161a0816b0235 0x28418d81c301c1 0x1dc19b826f06e2 0xdb41f2836a8197))) (q (q (w 0x35e046841481ab 0x111a04bc09701bd 0xe9a006c00f001a 0x12c41ba400f831a) (w 0x6c03f40db8552 0x1ac03c81ae8037 0x37c05782da80ff 0xc3c1a381af05da)) (q (w 0xa241b5838f06da 0x6bc0be819e81c3 0x1fa073c02900f2 0x940d7407f8052) (w 0x8c04a40258052 0x2ec02381e70602 0x8e12e809f076e 0xf32012c0790049)))) (q (q (q (w 0x30417180c30116 0xa605581cd0512 0xc6c26a84b30429 0x11e19b836b06da) (w 0x1e60e981b9035d 0x28418d81c30a15 0x1f419b825d06e2 0x6bc14e81de8117)) (q (w 0x27e0be80ca812b 0x80205dc06f0821 0x3602e801f001a 0x11a05dc4ef0175) (w 0x3e4115817d04de 0x11e05d837f0676 0x25a018c031084d 0xdac0c48347011e))) (q (q (w 0xf6c1ae815702fa 0x97419b83a90702 0x1fe023838100fe 0x1a405e80230129) (w 0x7340b98311026a 0x2ac1c083e10a1a 0x36c12e82e501b2 0x13ec1ae4023804a)) (q (w 0x11c03f80ab0046 0x4ec20240238752 0x32011c023004b 0x8f40d7400d8476) (w 0xddc085832900d6 0x2c16c404782ca 0x2cc011400b803e 0xca424c823280d7))))))))) (q (q (q (q (q (q (q (w 0x1ba036c37700da 0x1b4215407f8572 0x7a03fc02300fe 0xf74056812f00c2) (w 0x8ec08f829701f2 0x12e03f80230096 0x3e4115800b07ad 0x8c14b833b0096)) (q (w 0x77404d83c68017 0x5f4092824f076a 0xddc21e80f907aa 0x34c2138401080e) (w 0x12e0058023066a 0xf72006c00d07a9 0x8415080618572 0xb4200400d801a))) (q (q (w 0x3e400683d7013a 0x8c14b800b0096 0x382005c02301ca 0x974144832b02fa) (w 0x2c01283350702 0x152005c06b0046 0x2c1d4400d8512 0xcec04f807a8017)) (q (w 0x1b4011c0250016 0x72012c475084e 0x240c78037016e 0x10c02080df00be) (w 0x5c03c80b50792 0x5f403b817f0142 0x1ec137800b004a 0x5e211800b0676)))) (q (q (q (w 0x5c011838101cd 0x5c05c800a802f 0x2c0198404802f 0x101a011c017003b) (w 0x5c0118025845a 0x8e08e80178016 0x11ba016c017008d 0x1422019c4150456)) (q (w 0x107c00580378576 0x106036802d805a 0xcc16c8321009d 0x1441f083370456) (w 0x1041f0801904de 0x5c19d8023005a 0xce23a802d8016 0xcc0058037081d))) (q (q (w 0x61c1df81ae806f 0xf402b84a90132 0x10c0514041809a 0x44c1da80490082) (w 0x2440cb824d0366 0xf2401d80390126 0x8ac16c80b500ae 0x1c1a6800b0676)) (q (w 0xcc01b8023002e 0x352011c26f005a 0x114051402d82fa 0x22c1b680f30012) (w 0x14c0d4817d076a 0x97400b8381000e 0x18c13940338046 0x67403e850a806f))))) (q (q (q (q (w 0x6a418d80450012 0xcdc1c0802d00a6 0x5c011803304ba 0x424a40178846) (w 0x5c00e400187fe 0x5e0058017004a 0x5a00ec49f08d9 0x8b42024023819e)) (q (w 0x682005c00b0046 0xf6a011c1c302ba 0x2c214402581f2 0x64c14c801e805b) (w 0x20c034824f042e 0x6f402e8089005e 0x94040822b0016 0x80200fc2750676))) (q (q (w 0x6f2007c059001e 0x11ec12a800f04f2 0x9402e801f0016 0x19c00a828e803f) (w 0x109a012c2d3015e 0x8e411d806f0346 0x5ac1c583c4805f 0x1bc0ff8365021a)) (q (w 0xe82016c02f005a 0x1c41b9833f03f6 0x114400d8472805f 0xb2c16784c50632) (w 0xc941c1816101b2 0xce11c803f0037 0x104401cc23b084d 0xd8a019c0330077)))) (q (q (q (w 0xc6c0ec81d104f2 0xc9411c816b06b6 0x1062118333070e 0x9b4050821103a9) (w 0x6bc07880f303d2 0x5e416b818901c6 0x5ac062815502f6 0x1041c383250472)) (q (w 0x10441ed803f0066 0x10611d841e8067 0x10b2019c0330075 0xee19282390392) (w 0x5ac1e781130911 0x2fc21040438426 0x55406c80dd0086 0xec0018239005e))) (q (q (w 0xd3421782390036 0x7241f1401b807e 0x6e11c83250036 0xab2017c0cf0759) (w 0x4e4034848f02fa 0x2fc08f83ad0476 0xeb4017837b0082 0xcc00d803f0006)) (q (w 0xc6c011821c8037 0x16c137817d03a6 0x47c05f813900d2 0xfc001840f0666) (w 0x6e019801b082e 0x1092011c1790311 0x940ba401b8036 0xe4c10f8280804b)))))) (q (q (q (q (q (w 0x97c00d84250472 0x514212401b8036 0x664220401b8036 0x1092008c3ab0022) (w 0x3dc17c402f807e 0x1044211800303b2 0xce212802f043e 0x2fc09c80690039)) (q (w 0x76420c827b023e 0xbc1ed84230006 0x7601984250036 0x2fc09c806903f9) (w 0xc1c98419023e 0x740198411000a 0x10940a28425005e 0x7621282cb000b))) (q (q (w 0x2940ab849d0795 0xbc420f849506a6 0xe44001805d0306 0x2fc15b829a8067) (w 0x741ed80330077 0x1094002802f0036 0x6c0f584108037 0x140098005084a)) (q (w 0x10142128145084a 0x4e10c8416800b 0x1601780cd0009 0x1600282f30849) (w 0x1400f84f30809 0x6c009840c8037 0x4e2088005003e 0x4c030802d07ad)))) (q (q (q (w 0x4e00280b9000a 0x1200dc02d0009 0xf0420f401d8172 0x1400b8012805b) (w 0xe6c03d81048027 0xd8c0ed82530772 0xcec21482f905f6 0x1415c801304ea)) (q (w 0x4c00b80048027 0x5e1b480048027 0x1415c80210025 0x7c20140138846) (w 0x102a017c005081e 0x35c002801f011a 0x11ec054802f0026 0xce132841e805f))) (q (q (w 0x55c012c0250311 0x3041ca80ab06ba 0xbe01780130066 0x1042019c00b0841) (w 0x5cc014403f803e 0x80c0168137072a 0x4c01584f3082a 0xb7c0064029805e)) (q (w 0x3040148433066a 0xbc101802b005a 0x3a006c01d0026 0x17423d823b04aa) (w 0x21a007c00d0822 0x93c13c827703da 0xd3c1b1830d0672 0x1415f811f080a))))) (q (q (q (q (w 0x1044007800d0832 0xe5405583c4801f 0xa6009801906ca 0x1042007c01d001e) (w 0x117a015c00f09e6 0x5cc1de83950156 0x4c015834d026e 0x12006c00f001a)) (q (w 0x36007800d045a 0x3e002801f0809 0x105c1ca80190049 0x2c06080ab001e) (w 0xcc009801d000a 0x4a00cc005001a 0x64101841900e6 0x1012006c00d0852))) (q (q (w 0x62200cc005007e 0x6200ec0b10306 0xe5400e40198052 0x11f40ab800f082e) (w 0x1400580ab052e 0x34009801900ba 0xad2005c00d002e 0x4e002800f817e)) (q (w 0x2e1ed800b001a 0x2a006c0310821 0x4e009801781f2 0x106200cc01b0821) (w 0x4400c40138026 0x5c15f800b0026 0x140108405000a 0x1600b8005057e)))) (q (q (q (w 0x141d4400b806e 0x1403284a08023 0x5e00283d28027 0x37a00cc0050279) (w 0xe2c00980750046 0x4e0b280c7021a 0x7fc11c81a30071 0x1ba009c0050026)) (q (w 0x4c00884230576 0x4e00283d3084a 0x14a003c005000d 0x140ac401b800a) (w 0x7e0028050803b 0x322002c0050109 0x86153851301de 0xeda011c0130821))) (q (q (w 0x4c00640258606 0x3e0078010801b 0xb0414483510041 0xd840d240298672) (w 0x2c17f8303035e 0xb8c22b80df0312 0xce412f81750052 0x1064144800502e2)) (q (w 0x8c00f800f072a 0x6ba005c011001a 0x14340108189004a 0x97c0ba8395000e) (w 0x1416081710672 0x66c0d740058512 0x2418a831f0486 0x5401e8293004e))))))) (q (q (q (w 0x6240ba82d300ce 0xd5c06880a90202 0xadc05f8035003e 0xe54286801b000e) (w 0x8c00c801104be 0x7ac002841c800f 0x8c0058011000e 0x20411481e2800b)) (q (w 0x8c0028017072a 0x2002c4230032 0x72000c3a3014e 0x641de80010766) (w 0x4400982bb0496 0x6002800d069a 0x401d80170839 0xc21240058022))) (w 0x1000a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2587750 : (runProg 5 (evenMask 217) (s2587750,get4 s2587750 0) p2587750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h33 h36 h44 h53 h58 h59 h64 h78 h79 h92 h96 h100 h106 h114 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u22 := (R u53 (R u21 Z1048 21) 53)
  have u23 := (R u53 (R u21 Z1052 21) 53)
  have u29 := (R u53 (R u21 Z1057 21) 53)
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u53 (R u37 Z1876 37) 53)
  have u39 := (R u53 (R u37 Z1880 37) 53)
  have u45 := (R u53 (R u37 Z1885 37) 53)
  have u50 := (R u114 Z2541 114)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u53 (R u37 (R u21 Z2710 21) 37) 53)
  have u55 := (R u53 (R u37 (R u21 Z2716 21) 37) 53)
  have u49 := (R u53 (R u37 (R u21 Z2719 21) 37) 53)
  have u61 := (R u53 (R u37 (R u21 Z2720 21) 37) 53)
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
  have u17 := (R u53 Z4005 53)
  have u81 := (R u53 Z4007 53)
  have u97 := (R u53 Z4093 53)
  have u42 := (R (R u53 Z4118 53) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2587750 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z4124,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z565,(R Z2484 u80 80),Z565,Z565⟩,⟨Z1182,Z2891,Z1182,Z1182⟩,⟨(R u79 Z1599 79),(R u96 Z3300 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨(R u1 Z104 1),Z2256,Z4153,(R u1 Z104 1)⟩,⟨(R (R u79 Z775 79) u80 80),Z2636,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u121 Z2944 121),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R Z1814 u97 97) u100 100),Z3443,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z2359 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z959 u17 17) u23 23),(R u114 Z2674 114),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R u96 (R u92 Z1437 92) 96),(R u121 Z3137 121),(R u96 (R u92 Z1437 92) 96),(R u96 (R u92 Z1437 92) 96)⟩,⟨(R u101 Z1985 101),Z3868,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R u78 Z491 78),Z2416,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u85 Z1103 85),Z2838,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u78 Z1536 78),Z3211,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2046,Z3938,Z2046,Z2046⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4130,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u121 (R u114 Z2516 114) 121),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z1215,Z2911,Z1215,Z1215⟩,⟨(R u96 (R Z1656 u80 80) 96),Z3304,(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z2273 u100 100) u106 106),(R u53 Z4160 53),(R u65 Z130 65)⟩,⟨Z883,Z2643,Z883,Z883⟩,⟨(R (R Z1282 u81 81) u91 91),(R u121 (R u114 Z2977 114) 121),(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u164 164),Z3496,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R u36 Z1843 36) u44 44) u164 164)⟩⟩,⟨⟨(R Z403 u80 80),(R u78 Z2371 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R Z983 u81 81) u91 91),Z2680,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R u92 (R Z1444 u91 91) 92),(R u121 Z3150 121),(R u92 (R Z1444 u91 91) 92),(R u92 (R Z1444 u91 91) 92)⟩,⟨(R u101 Z1995 101),Z3909,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨Z512,(R u79 Z2424 79),Z512,Z512⟩,⟨(R u85 Z1111 85),Z2842,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u96 Z1541 96),Z3259,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2062 u100 100),(R u53 Z4028 53),(R Z2062 u100 100),(R Z2062 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2205,(R u53 Z4135 53),(R u65 Z62 65)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u114 Z2591 114),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1221,(R u121 Z2932 121),Z1221,Z1221⟩,⟨(R (R (R Z1760 u97 97) u100 100) u106 106),(R u96 Z3308 96),(R (R (R Z1760 u97 97) u100 100) u106 106),(R (R (R Z1760 u97 97) u100 100) u106 106)⟩⟩,⟨⟨(R u36 Z159 36),(R u101 Z2317 101),Z4166,(R u36 Z159 36)⟩,⟨(R u114 Z925 114),Z2647,(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R u92 Z1325 92),(R u121 Z3027 121),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u101 Z1932 101),Z3548,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R u65 Z450 65),Z2388,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u114 Z2791 114),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u85 Z1490 85),(R (R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64) u190 190),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u101 Z1999 101),Z3922,(R u101 Z1999 101),(R u101 Z1999 101)⟩⟩,⟨⟨(R u27 Z522 27),(R u79 Z2428 79),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1158 85),Z2852,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u78 Z1546 78),Z3263,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u57 (R u42 Z2074 42) 57),Z4040,(R u57 (R u42 Z2074 42) 57),(R u57 (R u42 Z2074 42) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2219,(R u53 Z4148 53),(R u65 Z70 65)⟩,⟨(R (R u78 Z723 78) u80 80),(R (R (R (R Z2615 u49 49) u55 55) u59 59) u179 179),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u96 Z1226 96),(R u121 Z2939 121),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1808,Z3318,Z1808,Z1808⟩⟩,⟨⟨(R u78 Z284 78),Z2329,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u114 Z929 114),(R u36 Z2664 36),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u121 Z3039 121),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1937 101),Z3754,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u42 Z469 42),(R u79 Z2412 79),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R u85 Z1060 85),(R u114 Z2797 114),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R (R (R Z1521 u14 14) u22 22) u29 29) u32 32),Z3206,(R (R (R (R Z1521 u14 14) u22 22) u29 29) u32 32),(R (R (R (R Z1521 u14 14) u22 22) u29 29) u32 32)⟩,⟨(R u36 Z2028 36),Z3933,(R u36 Z2028 36),(R u36 Z2028 36)⟩⟩,⟨⟨Z547,Z2439,Z547,Z547⟩,⟨(R u85 Z1168 85),(R (R (R (R Z2880 u54 54) u55 55) u64 64) u184 184),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z3295,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R (R Z2112 u97 97) u106 106),Z4046,(R (R Z2112 u97 97) u106 106),(R (R Z2112 u97 97) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2170,Z4126,(R u65 Z19 65)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z2485 u80 80),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z1201,Z2895,Z1201,Z1201⟩,⟨(R u96 (R u92 Z1637 92) 96),Z3301,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩⟩,⟨⟨(R u65 Z118 65),Z2259,(R u53 Z4154 53),(R u65 Z118 65)⟩,⟨(R u79 Z776 79),Z2639,(R u79 Z776 79),(R u79 Z776 79)⟩,⟨(R u121 Z1268 121),(R u121 Z2945 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z1819 36),Z3473,(R u36 Z1819 36),(R u36 Z1819 36)⟩⟩,⟨⟨(R u79 Z334 79),(R u78 Z2365 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z969,(R u114 Z2675 114),Z969,Z969⟩,⟨(R u96 (R u92 Z1438 92) 96),(R u121 Z3138 121),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R u101 Z1986 101),Z3895,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R u78 Z496 78),(R u79 Z2417 79),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u85 Z1106 85),Z2839,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2051,Z3939,Z2051,Z2051⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z2195 u44 44) u59 59) u171 171),Z4131,Z35⟩,⟨(R Z613 u80 80),(R u114 Z2588 114),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u96 Z1216 96),(R u57 Z2928 57),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1712,(R u96 Z3305 96),Z1712,Z1712⟩⟩,⟨⟨Z149,(R (R Z2275 u100 100) u106 106),Z4163,Z149⟩,⟨(R (R (R Z906 u17 17) u22 22) u50 50),Z2644,(R (R (R Z906 u17 17) u22 22) u50 50),(R (R (R Z906 u17 17) u22 22) u50 50)⟩,⟨Z1288,(R u121 Z2979 121),Z1288,Z1288⟩,⟨(R u101 Z1889 101),Z3498,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R Z429 u137 137),(R u78 Z2375 78),(R Z429 u137 137),(R Z429 u137 137)⟩,⟨Z989,(R u114 Z2684 114),Z989,Z989⟩,⟨(R u85 Z1475 85),(R Z3155 u117 117),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z1996 101),Z3911,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u27 Z515 27),Z2425,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u85 Z1112 85),Z2849,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z3260,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R Z2063 u100 100),Z4030,(R Z2063 u100 100),(R Z2063 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2211,Z4138,(R u65 Z65 65)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u114 Z2592 114),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u96 Z1222 96),(R u121 Z2935 121),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1765,(R u96 Z3309 96),Z1765,Z1765⟩⟩,⟨⟨(R u36 Z160 36),(R u101 Z2320 101),Z4167,(R u36 Z160 36)⟩,⟨Z926,(R u36 Z2655 36),Z926,Z926⟩,⟨Z1339,(R u121 Z3028 121),Z1339,Z1339⟩,⟨(R u101 Z1933 101),Z3603,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z455,(R (R (R Z2404 u15 15) u39 39) u45 45),Z455,Z455⟩,⟨(R u92 Z1017 92),(R u114 Z2792 114),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u85 Z1493 85),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2000 101),Z3923,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨(R u27 Z528 27),Z2429,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u85 Z1159 85),(R Z2855 u117 117),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1553,Z3291,Z1553,Z1553⟩,⟨(R u57 Z2080 57),Z4041,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2221,Z4150,(R u65 Z71 65)⟩,⟨(R (R u79 Z771 79) u80 80),(R (R (R (R Z2616 u49 49) u55 55) u59 59) u179 179),(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,⟨(R u96 Z1228 96),(R u121 Z2940 121),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1809,Z3325,Z1809,Z1809⟩⟩,⟨⟨(R u78 Z287 78),(R u42 Z2341 42),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z930 u81 81),Z2665,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 (R u92 Z1431 92) 96),Z3052,(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨(R u101 Z1938 101),Z3756,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u42 Z474 42),Z2413,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R u85 Z1062 85),(R u114 Z2798 114),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u96 Z1527 96),Z3207,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u36 Z2030 36),(R u53 Z3934 53),(R u36 Z2030 36),(R u36 Z2030 36)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u85 Z1170 85),(R (R (R (R Z2881 u54 54) u55 55) u64 64) u184 184),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u96 Z1588 96),(R u96 Z3297 96),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z4047,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u53 Z4127 53),(R u65 Z21 65)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z2486 u80 80),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1203 u22 22) u23 23) u32 32),Z2907,(R (R (R Z1203 u22 22) u23 23) u32 32),(R (R (R Z1203 u22 22) u23 23) u32 32)⟩,⟨(R u96 (R u92 Z1645 92) 96),Z3302,(R u96 (R u92 Z1645 92) 96),(R u96 (R u92 Z1645 92) 96)⟩⟩,⟨⟨(R u65 Z127 65),Z2268,(R u53 Z4156 53),(R u65 Z127 65)⟩,⟨Z795,Z2641,Z795,Z795⟩,⟨(R u121 Z1271 121),(R u121 Z2973 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z1822 36),Z3488,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩,⟨⟨(R u79 Z343 79),Z2369,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z972,(R u114 Z2677 114),Z972,Z972⟩,⟨(R u96 (R u92 Z1439 92) 96),(R u121 Z3143 121),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R u101 Z1987 101),Z3900,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨(R u78 Z502 78),(R u79 Z2418 79),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u85 Z1107 85),Z2840,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u96 Z1539 96),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2057,Z4017,Z2057,Z2057⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2198,Z4132,(R u1 Z44 1)⟩,⟨(R (R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29) u45 45),(R u114 Z2589 114),(R (R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29) u45 45),(R (R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29) u45 45)⟩,⟨(R u96 Z1217 96),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u42 (R u36 Z1727 36) 42),(R u96 Z3306 96),(R u42 (R u36 Z1727 36) 42),(R u42 (R u36 Z1727 36) 42)⟩⟩,⟨⟨(R u36 Z150 36),(R u101 Z2304 101),Z4164,(R u36 Z150 36)⟩,⟨(R (R (R Z908 u17 17) u22 22) u50 50),Z2645,(R (R (R Z908 u17 17) u22 22) u50 50),(R (R (R Z908 u17 17) u22 22) u50 50)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 (R u114 Z2981 114) 121),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u101 Z1895 101),Z3500,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2376 u106 106),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z992,(R u114 Z2686 114),Z992,Z992⟩,⟨(R u85 Z1478 85),Z3158,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨(R u101 Z1997 101),(R u53 Z3912 53),(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨(R u27 Z520 27),(R u79 Z2426 79),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1128,Z2850,Z1128,Z1128⟩,⟨(R u78 Z1543 78),Z3261,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2064,Z4031,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2217,Z4139,(R u65 Z68 65)⟩,⟨(R (R u78 Z718 78) u80 80),(R u114 Z2593 114),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R u96 Z1223 96),(R u121 Z2936 121),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u36 Z1773 36),(R u96 Z3310 96),(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩,⟨⟨(R u36 Z161 36),(R u101 Z2322 101),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u114 Z927 114),Z2656,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u121 Z3036 121),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1934 101),Z3613,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z459,Z2409,Z459,Z459⟩,⟨(R u92 Z1020 92),Z2794,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1496,Z3192,Z1496,Z1496⟩,⟨Z2009,Z3930,Z2009,Z2009⟩⟩,⟨⟨Z542,Z2435,Z542,Z542⟩,⟨(R u85 Z1166 85),(R Z2856 u117 117),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z3292,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u121 Z2102 121),Z4043,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨Z87,Z2222,Z4151,Z87⟩,⟨(R (R u79 Z773 79) u80 80),(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,⟨Z1231,(R u121 Z2941 121),Z1231,Z1231⟩,⟨Z1811,Z3327,Z1811,Z1811⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z2353 u14 14) u38 38) u45 45),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z936,(R u36 Z2666 36),Z936,Z936⟩,⟨(R u96 (R u92 Z1432 92) 96),Z3099,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨(R u101 Z1939 101),Z3823,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u42 Z475 42),Z2414,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u85 Z1066 85),(R Z2803 u117 117),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z3208,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2031,Z3936,Z2031,Z2031⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u85 Z1171 85),(R (R (R Z2885 u54 54) u64 64) u184 184),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z3298,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z4048,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4129,(R u65 Z25 65)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z2487 u80 80),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u96 Z1213 96),Z2910,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u96 (R u92 Z1650 92) 96),(R u96 Z3303 96),(R u96 (R u92 Z1650 92) 96),(R u96 (R u92 Z1650 92) 96)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z2271 u100 100) u106 106),(R u53 Z4158 53),(R u65 Z129 65)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z2642,(R (R (R Z801 u14 14) u15 15) u32 32),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u121 Z1280 121),(R u121 (R u114 Z2974 114) 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u164 164),Z3495,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R (R u36 Z1839 36) u44 44) u164 164)⟩⟩,⟨⟨(R u79 Z346 79),(R u78 Z2370 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z981,Z2678,Z981,Z981⟩,⟨(R u92 Z1440 92),(R u121 Z3144 121),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u101 Z1988 101),Z3908,(R u101 Z1988 101),(R u101 Z1988 101)⟩⟩,⟨⟨(R Z509 u106 106),Z2420,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u85 Z1109 85),Z2841,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z3258,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R Z2060 u100 100),Z4027,(R Z2060 u100 100),(R Z2060 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2201,Z4134,(R u1 Z45 1)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u114 Z2590 114),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u96 Z1219 96),(R u121 Z2931 121),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u114 Z1757 114),Z3307,(R u114 Z1757 114),(R u114 Z1757 114)⟩⟩,⟨⟨(R u36 Z156 36),(R u101 Z2313 101),Z4165,(R u36 Z156 36)⟩,⟨(R u114 Z922 114),Z2646,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z3026 121),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3505,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R u65 Z449 65),Z2382,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u114 Z2790 114),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u85 Z1484 85),(R (R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64) u190 190),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u101 Z1998 101),Z3917,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨Z521,(R u79 Z2427 79),Z521,Z521⟩,⟨(R u85 Z1156 85),Z2851,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u78 Z1545 78),Z3262,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u42 Z2067 42) 57),Z4032,(R u57 (R u42 Z2067 42) 57),(R u57 (R u42 Z2067 42) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2218,Z4140,(R u65 Z69 65)⟩,⟨(R (R u78 Z719 78) u80 80),Z2594,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u96 Z1225 96),(R u121 Z2937 121),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u36 Z1774 36),Z3317,(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩,⟨⟨Z178,Z2325,Z178,Z178⟩,⟨(R u114 Z928 114),(R u36 Z2657 36),(R u114 Z928 114),(R u114 Z928 114)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u121 Z3037 121),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1936 101),Z3749,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u42 Z463 42),Z2411,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1038,(R u114 Z2796 114),Z1038,Z1038⟩,⟨Z1500,Z3205,Z1500,Z1500⟩,⟨Z2011,Z3931,Z2011,Z2011⟩⟩,⟨⟨(R u79 Z545 79),Z2437,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u85 Z1167 85),(R Z2858 u117 117),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u96 Z1583 96),(R u96 Z3294 96),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 Z2106 121),(R u53 Z4044 53),(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2255,Z4152,(R u1 Z91 1)⟩,⟨(R (R u79 Z774 79) u80 80),Z2630,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u121 Z2942 121),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z1813 u97 97) u100 100),Z3328,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩⟩,⟨⟨(R Z296 u69 69),Z2358,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u27 Z945 27),(R u36 Z2667 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R u121 Z3132 121),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨(R u101 Z1941 101),Z3866,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u78 Z486 78),(R u79 Z2415 79),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2837,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1533,Z3210,Z1533,Z1533⟩,⟨Z2045,Z3937,Z2045,Z2045⟩⟩,⟨⟨(R Z562 u91 91),Z2472,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1180,Z2889,Z1180,Z1180⟩,⟨(R u79 Z1595 79),(R u96 Z3299 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z4049,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2587750 ok2587750)
