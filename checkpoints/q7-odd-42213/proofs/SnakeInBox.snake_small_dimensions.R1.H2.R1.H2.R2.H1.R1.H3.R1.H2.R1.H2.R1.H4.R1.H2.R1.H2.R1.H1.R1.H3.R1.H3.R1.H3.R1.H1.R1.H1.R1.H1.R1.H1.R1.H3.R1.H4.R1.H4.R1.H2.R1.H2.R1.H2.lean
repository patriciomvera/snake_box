import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s2508504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654620758136) (lf 57349) (lf 57349)) (lf 1450153) (lf 6241869907) (lf 9445881518900173848766)) (node (lf 13892968591) (lf 139100906021021) (lf 1153045214564909216) (lf 3342661)) (node (lf 103364630364300) (lf 5839052807) (lf 1925347) (lf 1376291)) (node (lf 6715398561535624495238) (lf 14966972559) (lf 2056403) (lf 15772074038))) (node (node (lf 4630585349) (lf 4094074931) (lf 53332555767837) (lf 17249050849)) (node (lf 237587) (lf 17114325179) (lf 486445941139210276) (lf 3211615)) (node (lf 2214830097) (lf 5436383241) (lf 9298226494919463764140) (lf 15302156388)) (node (lf 1925293) (lf 1728595) (lf 16712130791) (lf 16643981379))) (node (node (lf 13355786375) (lf 16577388711) (lf 12913153249393756520526) (lf 3227925)) (node (lf 3691175943) (lf 2105535) (lf 468430992672604198) (lf 3252619)) (node (lf 303139) (lf 1053962173398220994) (lf 140203773255855) (lf 1597608)) (node (lf 8707709976289488437388) (lf 1098997070630109380) (lf 8523833435) (lf 125358687682646))) (node (node (lf 86321394720901) (lf 12819341499) (lf 14967038159) (lf 3260715)) (node (lf 1269787) (lf 6778626117) (lf 15638257893) (lf 10940022812)) (node (lf 125905424130181) (lf 6376005711) (lf 1007699) (lf 123157382692916)) (node (lf 16040452239) (lf 9076798002144061571270) (lf 1153060609606975724) (lf 15772450916)))) (node (node (node (lf 1106053) (lf 3691421747) (lf 8255168603) (lf 141304359002337)) (node (lf 2951695242168969052168) (lf 12684992669) (lf 1859683) (lf 3244363)) (node (lf 12819112091) (lf 98531217821735768159698950) (lf 68726792429613) (lf 12214255651)) (node (lf 11342749833) (lf 6510223439) (lf 1728691) (lf 14227767363))) (node (node (lf 9463472261) (lf 12685058213) (lf 68725718556749) (lf 2105569)) (node (lf 237573) (lf 1564847) (lf 9003074085041039229124) (lf 3162467)) (node (lf 1297089471455658000) (lf 57179973926920) (lf 13503584176538450182222) (lf 1925155)) (node (lf 1053944579064430754) (lf 6107619411) (lf 17114783927) (lf 17046683715))) (node (node (lf 13355901063) (lf 16711606453) (lf 140202833862875) (lf 3211553)) (node (lf 47832446984199) (lf 1153025970829394080) (lf 131407143297191) (lf 10939924496)) (node (lf 1351843) (lf 7315529805) (lf 17248936145) (lf 15302197348)) (node (lf 4228243495) (lf 134154714497220) (lf 16980598971) (lf 136353804124246))) (node (node (lf 95118293049477) (lf 9224227824150620029082) (lf 1843297) (lf 3309875)) (node (lf 14698127515) (lf 55531042086981) (lf 136904835915945) (lf 10469531676)) (node (lf 8412490009117514285188) (lf 5302181903) (lf 679987) (lf 15772057652)) (node (lf 11879702697) (lf 9076798002144061472918) (lf 1139548161054703804) (lf 15435915366)))) (node (node (node (lf 1204359) (lf 92484965266054652776169490) (lf 16846119067) (lf 17249067233)) (node (lf 7674638256168252850316) (lf 139100905971869) (lf 8634112179769926238370) (lf 3178833)) (node (lf 12819062927) (lf 963883583311200390) (lf 16980484325) (lf 1597603)) (node (lf 8560081976655523119240) (lf 12396644407632502292496) (lf 16712114389) (lf 15033983072))) (node (node (lf 13221798021) (lf 30239992635415) (lf 1826911) (lf 3227907)) (node (lf 696325) (lf 140200551866551) (lf 9003074083391570215076) (lf 3178861)) (node (lf 1319057) (lf 745551) (lf 16040911055) (lf 16644333688)) (node (lf 3020201997) (lf 14698586323) (lf 9372063017957162926262) (lf 125358553464916))) (node (node (lf 73735) (lf 1482921) (lf 15101321431) (lf 3227941)) (node (lf 14429642887) (lf 680003) (lf 9076843046387410583718) (lf 13087408144)) (node (lf 1351717) (lf 14027432133) (lf 17248886993) (lf 16644374648)) (node (lf 7449600047) (lf 51682885648406) (lf 9372081034554964132026) (lf 126458870415456))) (node (node (lf 1216014781417381894) (lf 68723570810925) (lf 53332555735073) (lf 3162431)) (node (lf 981886983818403986) (lf 125908377182341) (lf 1117020816129425576) (lf 123155772080156)) (node (lf 56628540137479) (lf 14027448519) (lf 2007267) (lf 12214362166)) (node (lf 1450159) (lf 136904298930391) (lf 69827176546398) (lf 139653412798566)))) (node (node (node (lf 1597587) (lf 12282388627) (lf 53332555816989) (lf 141304224751841)) (node (lf 188435) (lf 69823216672815) (lf 59930162274341) (lf 3342675)) (node (lf 999903581619568782) (lf 7047012421) (lf 16980484269) (lf 14362632278)) (node (lf 10994736881380318609442) (lf 15101206733) (lf 16443547861) (lf 15436636262))) (node (node (lf 4764803079) (lf 30239925518358) (lf 69825498701911) (lf 3326211)) (node (lf 10182981059645553131524) (lf 17114325175) (lf 56631493189671) (lf 3244399)) (node (lf 123705863938193) (lf 1794253) (lf 16040714415) (lf 17046986878)) (node (lf 12684992677) (lf 14698569875) (lf 2056315) (lf 136353669906516))) (node (node (lf 92918464454789) (lf 1531963) (lf 140202699612375) (lf 3309863)) (node (lf 188425) (lf 1728707) (lf 66527500755045) (lf 136349106503696)) (node (lf 10773348923200854310916) (lf 15906480269) (lf 1153052362329948336) (lf 12080144436)) (node (lf 12819226791) (lf 122610110881991) (lf 68727664902236) (lf 138553498501216))) (node (node (lf 13892722831) (lf 12685107381) (lf 53332488618016) (lf 3326271)) (node (lf 103914386186381) (lf 1630279) (lf 876643) (lf 15771861020)) (node (lf 127005875314855) (lf 14966972615) (lf 2023651) (lf 123157516910646)) (node (lf 11879686313) (lf 136354476007638) (lf 9445881521099734106334) (lf 16913358972))))) (node (node (node (node (node (lf 155655) (lf 139654889193596) (lf 155655) (lf 155655)) (lf 11879653521) (lf 8255152219) (lf 9408965512754617893054)) (node (lf 927837190414786694) (lf 12685058221) (lf 1153045214564843680) (lf 3211591)) (node (lf 103364831715468) (lf 6912794631) (lf 2056427) (lf 1376419)) (node (lf 8486322024707295297670) (lf 16040714383) (lf 2056371) (lf 136351656640566))) (node (node (lf 303109) (lf 4094074917) (lf 68725987057741) (lf 17249018081)) (node (lf 434195) (lf 12819292335) (lf 125909316706469) (lf 3244383)) (node (lf 6509830173) (lf 57179973926980) (lf 1957999) (lf 15435874339)) (node (lf 1433763) (lf 5839167571) (lf 16712130775) (lf 16644595832))) (node (node (lf 11208351879) (lf 9076653868811560468630) (lf 12913288357932669026382) (lf 3277077)) (node (lf 5838659591) (lf 1548465) (lf 495453140528185382) (lf 3187075)) (node (lf 319523) (lf 1679437) (lf 9372022478413690945710) (lf 14228455508)) (node (lf 1433647) (lf 118761551708356) (lf 8523833403) (lf 126458199326806))) (node (node (lf 95117487743109) (lf 16845873339) (lf 17114587351) (lf 3309867)) (node (lf 1270064574820999186) (lf 6778691653) (lf 128108608659625) (lf 11275567132)) (node (lf 125906229502117) (lf 7449747535) (lf 1007667) (lf 125356405981236)) (node (lf 8781505959783715618958) (lf 8191327264458147414166) (lf 9445872513900345131196) (lf 136354743648356)))) (node (node (node (lf 1204357) (lf 3959857203) (lf 6376087579) (lf 17249067261)) (node (lf 2951695242168969035784) (lf 16980091053) (lf 6913040483) (lf 3260747)) (node (lf 14966595739) (lf 127008023109831) (lf 13429788191944845590604) (lf 12215148598)) (node (lf 128104447385737) (lf 6510223437) (lf 9224480056518695862450) (lf 14228676692))) (node (node (lf 13221568645) (lf 1098981675319574692) (lf 68725718556701) (lf 3162371)) (node (lf 434205) (lf 17114325167) (lf 9003074085041039229092) (lf 3228003)) (node (lf 10805813393) (lf 57179973910536) (lf 13503516619794991923246) (lf 1335403)) (node (lf 1417261) (lf 5839151123) (lf 16577781975) (lf 17047249022))) (node (node (lf 13356032135) (lf 1499305) (lf 15101321435) (lf 3293473)) (node (lf 12282159251) (lf 1597507) (lf 9076870068535266394310) (lf 11275468816)) (node (lf 1368227) (lf 6241755205) (lf 16040730801) (lf 15436415078)) (node (lf 3154436111) (lf 134154915848388) (lf 17114816731) (lf 138552827412566))) (node (node (lf 918828891648401540) (lf 1548349) (lf 53332690051153) (lf 3178813)) (node (lf 120407060603027) (lf 97926681115943859833552900) (lf 16712016101) (lf 13087506460)) (node (lf 8412526040113556504708) (lf 7449862223) (lf 67076786634802) (lf 136351522422836)) (node (lf 97318524493969) (lf 9076798001593970114710) (lf 1153060609204256956) (lf 15772467302)))) (node (node (node (lf 1335431) (lf 12282405043) (lf 1126021967331868826) (lf 2105599)) (node (lf 7674638256168252850312) (lf 139100905906333) (lf 1876069) (lf 3162451)) (node (lf 855771900466610318) (lf 1035941177349128326) (lf 15906676941) (lf 14227767331)) (node (lf 385069) (lf 15101206735) (lf 16980549861) (lf 15301640259))) (node (node (lf 882795696314450053) (lf 34638307581975) (lf 53332690034775) (lf 3252619)) (node (lf 696373) (lf 17114325179) (lf 9003074085041038983332) (lf 3244397)) (node (lf 15100813457) (lf 876635) (lf 16040911023) (lf 16912449571)) (node (lf 7315234853) (lf 14295916691) (lf 2039929) (lf 126458065109076))) (node (node (lf 73733) (lf 2039989) (lf 140202833862863) (lf 3326245)) (node (lf 14429905047) (lf 811075) (lf 9076870068535266164902) (lf 116557896908816)) (node (lf 55528894341157) (lf 15906513101) (lf 1153052362330144976) (lf 16912810108)) (node (lf 4058562945784431820814) (lf 47834259308566) (lf 2072701) (lf 15033262176))) (node (node (lf 9731956871) (lf 68723570810909) (lf 53332622934096) (lf 3211583)) (node (lf 1286173) (lf 954875284410613892) (lf 1925227) (lf 125354795368476)) (node (lf 10846928735012479320070) (lf 14966989007) (lf 2007251) (lf 13087719478)) (node (lf 11879702673) (lf 136904298930389) (lf 69827176546366) (lf 16643981419)))) (node (node (node (lf 873787397950718084) (lf 12550824083) (lf 68725718605909) (lf 17249050873)) (node (lf 679955) (lf 1432179320012849198) (lf 486445941139456068) (lf 3178845)) (node (lf 999903581619536014) (lf 4765294601) (lf 15906480301) (lf 15033172003)) (node (lf 1433773) (lf 14027432081) (lf 16443547829) (lf 1925187))) (node (node (lf 2617434119) (lf 34088551759894) (lf 69825498701903) (lf 3350935)) (node (lf 1237015) (lf 17114325167) (lf 61029808136231) (lf 3285391)) (node (lf 15100813469) (lf 1925325) (lf 140203773452495) (lf 12080971828)) (node (lf 11611185293) (lf 1744981) (lf 8523849851) (lf 138552693194836))) (node (node (lf 79174032212100) (lf 4228358203) (lf 14967070935) (lf 3162411)) (node (lf 2214780937) (lf 1859779) (lf 7047274597) (lf 138548129792016)) (node (lf 95119098552453) (lf 1062963875027648652) (lf 1153052362061512880) (lf 13087703092)) (node (lf 11745419407) (lf 122610110881943) (lf 68727664902204) (lf 139653010145376))) (node (node (lf 113811198713999) (lf 12685107357) (lf 123709622460577) (lf 3350935)) (node (lf 87971467575436) (lf 5839118407) (lf 1007723) (lf 136349911810076)) (node (lf 127004935774343) (lf 16040714439) (lf 2023635) (lf 125356540198966)) (node (lf 11879686289) (lf 136354476007636) (lf 9445881521099734106302) (lf 17046683755))))) (node (node (node (node (lf 286739) (lf 1450129) (lf 6241869851) (lf 141304359002361)) (node (lf 1187857) (lf 12685058205) (lf 9445746397715736690848) (lf 3162443)) (node (lf 10805797015) (lf 56630687948871) (lf 1941613) (lf 12080021539)) (node (lf 11342766245) (lf 8781650092566125265038) (lf 1859795) (lf 138550679928886))) (node (node (lf 565253) (lf 32988906012708) (lf 53332555702301) (lf 2105593)) (node (lf 696339) (lf 1564855) (lf 128108474179749) (lf 3293535)) (node (lf 53328528777233) (lf 43985163288584) (lf 69826438291535) (lf 15436374118)) (node (lf 1532079) (lf 6107603027) (lf 17114783975) (lf 16912449603))) (node (node (lf 13355835527) (lf 1499317) (lf 12913288357382577635406) (lf 3293461)) (node (lf 5838921751) (lf 1548449) (lf 128108608413863) (lf 3219847)) (node (lf 417827) (lf 5436448837) (lf 17248936173) (lf 14362673238)) (node (lf 4228259887) (lf 134154915848402) (lf 17114833147) (lf 14362173526))) (node (node (lf 95118293082253) (lf 12550824091) (lf 17114587343) (lf 3326251)) (node (lf 10537361555) (lf 5704818693) (lf 16712016103) (lf 98966515908636)) (node (lf 125906229436549) (lf 6375989319) (lf 811091) (lf 126455917625396)) (node (lf 1450033) (lf 9076798002144061571222) (lf 1153060609606975676) (lf 138553766936676)))) (node (node (node (lf 1335429) (lf 3959873587) (lf 4501428942933745877018) (lf 17249067257)) (node (lf 6493974569610265067656) (lf 16980091037) (lf 106993846205060452603936802) (lf 3293515)) (node (lf 12819112087) (lf 118211393151111) (lf 13429720636300764741676) (lf 548899)) (node (lf 15637815465) (lf 5436448785) (lf 16980582645) (lf 14362001475))) (node (node (lf 11074117765) (lf 1499191) (lf 105180088500219139439820828) (lf 3187075)) (node (lf 696349) (lf 2089151) (lf 8707908163813707907236) (lf 3309923)) (node (lf 1319069) (lf 647245) (lf 13503584176538449985582) (lf 1925283)) (node (lf 3288703013) (lf 102157552558725185994768402) (lf 16577781943) (lf 117661971955796))) (node (node (lf 7305658333200028598407) (lf 2039991) (lf 123710025162959) (lf 3178789)) (node (lf 14429642899) (lf 565315) (lf 9076870068535266394278) (lf 98965710602256)) (node (lf 1466531) (lf 7315497029) (lf 15906709713) (lf 1376363)) (node (lf 7449468967) (lf 1761367) (lf 17114816699) (lf 139652339056726))) (node (node (lf 918828892453707908) (lf 68723570860085) (lf 53332690051105) (lf 3309885)) (node (lf 14698111123) (lf 125908377247941) (lf 15638241449) (lf 116558702215196)) (node (lf 1368103) (lf 7449731087) (lf 2023669) (lf 138550545711156)) (node (lf 11879702697) (lf 123709622509781) (lf 2089087) (lf 136354877866086)))) (node (node (node (lf 1597575) (lf 12148170899) (lf 53332555817045) (lf 17249067233)) (node (lf 7674638256168252833928) (lf 1564735) (lf 59930162520133) (lf 3227987)) (node (lf 999887088542466190) (lf 1035945575395639430) (lf 15906676909) (lf 14228414548)) (node (lf 483373) (lf 123709085573265) (lf 16980549845) (lf 15302418532))) (node (node (lf 1105927) (lf 34088551858214) (lf 69825498701915) (lf 3260675)) (node (lf 3557007365) (lf 12819292335) (lf 1892455) (lf 3309933)) (node (lf 1843361) (lf 12175328519692063703106) (lf 17114718415) (lf 16912769148)) (node (lf 7315365933) (lf 14698602707) (lf 16712016089) (lf 14227955796))) (node (node (lf 139273) (lf 2039977) (lf 15101321423) (lf 3211559)) (node (lf 963870385950048390) (lf 1614019) (lf 9076870067985174806694) (lf 117657408552976)) (node (lf 55528894275589) (lf 15906480325) (lf 1153052362330144944) (lf 17047027838)) (node (lf 11879702695) (lf 51682885550102) (lf 68727732019293) (lf 15772418144))) (node (node (lf 96216999387271) (lf 68723570745373) (lf 53332622934048) (lf 3277119)) (node (lf 33537319477275) (lf 1026932878448541828) (lf 893035) (lf 126454307012636)) (node (lf 10847144907794593103878) (lf 16040730831) (lf 2007219) (lf 116560447045686)) (node (lf 11879686313) (lf 123159866687700) (lf 69827176415294) (lf 16644923512)))) (node (node (node (lf 1089541) (lf 6863008549520194945170) (lf 53332555767885) (lf 17249050849)) (node (lf 12013756563) (lf 1432213954964701230) (lf 486445941139456036) (lf 3277149)) (node (lf 999903581216882830) (lf 5436399625) (lf 139104127590605) (lf 15033720928)) (node (lf 1417379) (lf 15101206673) (lf 16443416757) (lf 1597547))) (node (node (lf 4764917767) (lf 12282388647) (lf 69825364451415) (lf 3244301)) (node (lf 3691175955) (lf 1564861) (lf 495453140528414790) (lf 3309935)) (node (lf 15100813457) (lf 1794255) (lf 140203773452463) (lf 12215189558)) (node (lf 15906349229) (lf 6241820741) (lf 8389615707) (lf 139652204838996))) (node (node (lf 92368171745412) (lf 4094124083) (lf 17114587355) (lf 3195179)) (node (lf 270345) (lf 1613893) (lf 8121032807) (lf 139647641436176)) (node (lf 125905692598437) (lf 1695823) (lf 1153051262549885104) (lf 116560312827956)) (node (lf 16040452263) (lf 119311441649815) (lf 68727664771132) (lf 126459138850916))) (node (node (lf 11745222791) (lf 16980091067) (lf 1153045214564909264) (lf 3178821)) (node (lf 103364831715482) (lf 6912860231) (lf 1941739) (lf 138548935098396)) (node (lf 127005875364007) (lf 13893165199) (lf 2023603) (lf 126456051843126)) (node (lf 1450157) (lf 1794139) (lf 9445881521099733975230) (lf 17047576702))))) (node (node (node (node (lf 9518817198302440767492) (lf 1466419) (lf 6376087635) (lf 17249067261)) (node (lf 1771031555610981269512) (lf 16980091061) (lf 1153045214162190496) (lf 3195211)) (node (lf 10805797007) (lf 56630687883271) (lf 68726792429645) (lf 12080930868)) (node (lf 92919941079177) (lf 1712209) (lf 1859763) (lf 139650191573046))) (node (node (lf 4630814725) (lf 12148170917) (lf 68725987057693) (lf 17249018081)) (node (lf 3557007379) (lf 17114325175) (lf 130307497435301) (lf 3318163)) (node (lf 6509830161) (lf 57179302821896) (lf 69826438291503) (lf 876579)) (node (lf 1925295) (lf 5704933395) (lf 17114783959) (lf 16913031292))) (node (node (lf 11208417415) (lf 12282405033) (lf 123710025195735) (lf 3244315)) (node (lf 47832446984211) (lf 2105533) (lf 127008828350631) (lf 85771570872336)) (node (lf 811043) (lf 6241787981) (lf 16040960209) (lf 15033761888)) (node (lf 7449485359) (lf 1098997070630109380) (lf 16980599003) (lf 15772336214))) (node (node (lf 112710479126669) (lf 16845856923) (lf 9371954918371161194702) (lf 3244337)) (node (lf 12550643867) (lf 6778560517) (lf 15638257833) (lf 100066027552796)) (node (lf 6641602578041397330052) (lf 7449731143) (lf 811059) (lf 12080472116)) (node (lf 167129056116752) (lf 9076770979996205891734) (lf 1153060609606910140) (lf 139653278580836)))) (node (node (node (lf 1597573) (lf 3691405331) (lf 14967070875) (lf 17249067257)) (node (lf 7674638247921714299016) (lf 139100905971885) (lf 15504023779) (lf 3342667)) (node (lf 14966595727) (lf 127008023044231) (lf 13429788191944845393964) (lf 1335363)) (node (lf 15637749897) (lf 6510223377) (lf 16712114405) (lf 14362894422))) (node (node (lf 13221601413) (lf 34638307680279) (lf 105181121517887267174711324) (lf 3195139)) (node (lf 434181) (lf 12819325111) (lf 9003056068993060733092) (lf 3342691)) (node (lf 15100813469) (lf 745549) (lf 17114718439) (lf 16643981347)) (node (lf 4094009381) (lf 14430150867) (lf 16577650871) (lf 123159530176596))) (node (node (lf 1122313) (lf 16711606441) (lf 140202833862871) (lf 3195173)) (node (lf 12282159239) (lf 581699) (lf 8781695141208057757862) (lf 100065222246416)) (node (lf 1859747) (lf 7315628109) (lf 15906513073) (lf 1925288)) (node (lf 4228243471) (lf 51682885648454) (lf 16846119099) (lf 125359358771296))) (node (node (lf 1171471) (lf 68723570860061) (lf 53332689952801) (lf 3326269)) (node (lf 14698373275) (lf 117111747289221) (lf 16712016041) (lf 117658213859356)) (node (lf 56628540203047) (lf 4058707078566841466894) (lf 2056437) (lf 139650057355316)) (node (lf 11879702673) (lf 136903762043093) (lf 69826438225983) (lf 138553901154406)))) (node (node (node (lf 1335443) (lf 12550856883) (lf 68725987057755) (lf 17249050873)) (node (lf 1204243) (lf 69823216705591) (lf 59930162520101) (lf 3277139)) (node (lf 999903581619568790) (lf 5436399685) (lf 16980484301) (lf 14362001443)) (node (lf 483375) (lf 14027448465) (lf 16980549813) (lf 15435874371))) (node (node (lf 2617319431) (lf 34088551858198) (lf 53332690001999) (lf 3293443)) (node (lf 5704687645) (lf 140200551833775) (lf 61029808365639) (lf 3211631)) (node (lf 10805813393) (lf 1695949) (lf 17114718383) (lf 17046683683)) (node (lf 15906250925) (lf 14430134419) (lf 9445854497302812360920) (lf 15772319828))) (node (node (lf 92918464454791) (lf 136351657132200) (lf 17114603743) (lf 3227943)) (node (lf 270359) (lf 1630403) (lf 1908841) (lf 15771762704)) (node (lf 10773132750418740527108) (lf 13758931085) (lf 1071986469257216176) (lf 100067638165556)) (node (lf 16040468655) (lf 119311441748167) (lf 68726792364093) (lf 136354475212896))) (node (node (lf 11745239183) (lf 11658617006051033448476) (lf 53332622835744) (lf 3309887)) (node (lf 4093911069) (lf 1026937276495052932) (lf 909419) (lf 10469859356)) (node (lf 127005338443943) (lf 14027448463) (lf 2056439) (lf 117659958689846)) (node (lf 97318390276241) (lf 136354006221012) (lf 69826371108926) (lf 16912449643)))) (node (node (node (lf 73733) (lf 1482805) (lf 68725987057749) (lf 2105597)) (node (lf 945853788618670227) (lf 1564859) (lf 468429893160960036) (lf 3293533)) (node (lf 1318945) (lf 7047012361) (lf 139104127590573) (lf 15301640227)) (node (lf 1532077) (lf 1008921229322190992) (lf 17114800375) (lf 1925315))) (node (node (lf 4765048839) (lf 12819292327) (lf 69825364418639) (lf 3244303)) (node (lf 5838659603) (lf 1564849) (lf 495453140528414758) (lf 3342703)) (node (lf 1335331) (lf 1925327) (lf 131407143362735) (lf 1376323)) (node (lf 15906218125) (lf 50583239802948) (lf 8389615675) (lf 123159664394326))) (node (node (lf 9887797121271134789636) (lf 4501284810151336230938) (lf 140202699579599) (lf 3244331)) (node (lf 2147663880) (lf 5704884293) (lf 8121032805) (lf 10469269532)) (node (lf 125906229469349) (lf 5436465223) (lf 1007715) (lf 117659824472116)) (node (lf 16040583343) (lf 135804250415255) (lf 68726725247036) (lf 15301697636))) (node (node (lf 13892706439) (lf 139100906021045) (lf 1013431976446263456) (lf 3227973)) (node (lf 846764701413228684) (lf 6912925767) (lf 1958123) (lf 139648446742556)) (node (lf 127005338427527) (lf 16040845519) (lf 2056419) (lf 12214689846)) (node (lf 11879653521) (lf 6376104027) (lf 9445881521099197104318) (lf 138555109113976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf3a402c2ff079d 0x17d2403c305086e 0xe8c1e848098b76 0x17642b083be9017) (w 0x203e15581a8901b 0x15842fa42a18542 0x204e1ab806a9023 0x179e2f5856f0bcd)) (q (w 0x12b625685710965 0x18ac316864d02b1 0x78404144b3800e 0x15f42c384cc8bd7) (w 0x205e2ca83c4902b 0x15406f48198762 0x20762b182369037 0x207e22a844b0681))) (q (q (w 0xf0a410c56907a1 0x8da1e1c3cb0ae6 0x17142f043cb8412 0x169c1f248238b2a) (w 0xf8c2bd83e8904b 0x76411f818287c7 0x1db4288876287d3 0x1eec28887b0904f)) (q (w 0x20ae09a87d89053 0x20b614f82a90351 0x1792417c48b0979 0x1f5a418c5c50c16) (w 0x1b143434833826a 0xa1c2cb8830906b 0x20e62c685b6906f 0x120241dc5910b6d)))) (q (q (q (w 0x118c412483d8c2a 0x1d7c3ae876f075e 0x20fe15685fc904b 0x17c2420c565093d) (w 0x11441f248438b76 0x211e2b085f0908b 0x16ec2f94849879e 0x21362e285e29097)) (q (w 0x8d20fac1f50351 0x179a0e5c1cf0396 0x16543ae41cf8a22 0x1a9c346484f8b2e) (w 0x21460cc83350cc6 0xa2c27f85370351 0xdb4424485384fa 0xa1c2f2436986d2))) (q (q (w 0x1992424c59706db 0x1792332c1990c76 0x6a242ac2910b2e 0x1e8c00d48578b92) (w 0x145c2f347a38e62 0x216e072809e90b3 0x179a158c2b10351 0x17042fa485d8a0a)) (q (w 0x21862e3841290bf 0x150a331c6630331 0x15d42f0486386f6 0xee4075841290cb) (w 0x6040d2821c8773 0x219e0a5825504a6 0x21a621382730bb9 0x1772435c1790e89))))) (q (q (q (q (w 0x103c233486d8b76 0x103e08d811306f2 0xf12233c5cf0b15 0x16441e2486f875e) (w 0x1ada439c3af10e3 0x21d62958335106a 0x12c16b886f0621 0x21e6104823490ef)) (q (w 0x18c243dc5c50bf1 0xa3c0d4487d8d82 0x21f4344427f84fe 0x89243ec335000e) (w 0x10e41e7487f8412 0x220e17183be9103 0x8d2442c0e90825 0xa4c0d448878ace))) (q (q (w 0x18ec31c42818502 0xefc2b2849a8c73 0x173c10b858a8c77 0x16ec2ec4889876a) (w 0x223616b83109117 0x95439e488f86f2 0x224e12a87449123 0x15541b8851b0681)) (q (w 0x60244ac2d70ab6 0x6dc2a9489784aa 0x15bc2db48998ab6 0x226e30085fb07b2) (w 0x22762c883ef0b6d 0x226c0ec823f112d 0x180211fc04b0296 0x8fc1888379055a)))) (q (q (q (w 0x24a11fc04b05ae 0x132411f489b8256 0x6a211fc5a1098a 0x52c44b489f8b9a) (w 0x5dc3a2486b90d6 0xf52435c04b10d6 0x10e439e8897818a 0x225a450c75505f2)) (q (w 0x93445048978872 0x82411c486b90d6 0x21ae12a886a9147 0x2274452c2550e85) (w 0x8fc26285a110d6 0x229e05686e490d7 0x18c63198631000d 0x1d52319c58f0951))) (q (q (w 0x22ae11f88a984aa 0x27a456c0b310d5 0x162c00d85d10822 0x69c0d2822702ca) (w 0x1744208811c844f 0x59c00588670b16 0x69c0ed81d9044e 0x52c0c0819b034a)) (q (w 0x1482433c58f0ba6 0x22be2aa855b06a6 0x9240c0819b03aa 0x174c0a5874f0e76) (w 0xce40cf85d09163 0xbcc2c5876902ce 0x219c018823d0492 0x176428284ab0952)))))) (q (q (q (q (q (w 0x219e2e9814b0b76 0x12bc28282dd1019 0x9240c082270956 0x174c0a588670ede) (w 0x45a113c41f0776 0xf74113486781ce 0x16dc1fa83d707b2 0x131c23485a105ae)) (q (w 0x95445688b10776 0x1314264823f10d6 0x12c458858f0096 0x22b412a84c9098a) (w 0x8fe1da8466844f 0x155a1ebc2e30ec5 0xd342ec43f58a0a 0x21ae1c3855688cf))) (q (q (w 0x3fa456c1770351 0x95439d48b181ce 0x197e32f81989167 0x6a2344c6890669) (w 0x15842ee427984f2 0x117444248b5877e 0x9543a948b78b96 0x229e05988a69173)) (q (w 0x9a204ec09d0439 0x22ee0d4826981ce 0x1cea45ec0550d95 0x95412988bf8166) (w 0x147e28f84aa9183 0x1a461c41d077d 0x45a315c62d0c56 0x48c23a462d81ca)))) (q (q (q (w 0x231e06283d2918b 0xf52464c2a70bf5 0x140c44f48cb8176 0x23362e285fa913f) (w 0x16dc1f788a10e89 0x7643a188cd0b1a 0x168412a824d0302 0x1324262804b0296)) (q (w 0xb7419244c59182 0x31411c44c98792 0x926124873c9143 0x8e2262c61b0989) (w 0x31430dc3d30ad2 0x234617884ae919f 0x21c2469c8c11149 0x234c438c3af07de))) (q (q (w 0x1f2c44b878491ab 0x2366025888c91af 0x224a46dc0e501f9 0x237617c88d5112e) (w 0x39c2e8809d0b15 0xcf41be8379023a 0xa5443486e711b2 0xf5440483a10176)) (q (w 0x1e043bb84391102 0x235446b85bb11ba 0x52c2d082f90bda 0x164412984c5098e) (w 0x19404844c791a6 0x23641f7887691af 0x131c307878690ef 0x21de2c8887691bb))))) (q (q (q (q (w 0x21dc18588cf0f99 0x183c469816d05f2 0x40a263c4c711ba 0x934263487780d2) (w 0x237e152811a91bb 0x1d52470c0bb0235 0x1cea471c7450872 0x180a46ec25311ba)) (q (w 0x233c3ab48e58566 0x23740bc84c70ebe 0xc2c12982f902da 0x93e1278752898f) (w 0x1f2c0b688cf0f09 0xc2c2638227049e 0xc42113c4c505f2 0x21ba127c2d7113a))) (q (q (w 0x164416b831107de 0x89e02588d3044e 0x3f2188c6170ab5 0xebc1f244c581d2) (w 0x99c132858a898f 0xcd441a86a084cf 0x2392467c445106b 0x76c04148dd8b9a)) (q (w 0x9e6141827891cb 0x22ac11386270fb5 0x12bc1aa84aa8c4f 0x22ac307862691cf) (w 0x156c1a985548c1f 0xf4c2b284bc8c4f 0x23a603b80929157 0xf82475c44d07c1)))) (q (q (q (w 0x6a2476c3b5088e 0x17f2477c27b0512 0x149c42848f188ae 0x159426048f38a4a) (w 0x23de24784cc91eb 0x207e3ad8769103d 0x78a47cc4510909 0x23d41e948fb80ee)) (q (w 0x23fe17f83d491fb 0x3f2263c3ed098d 0x14442f1490181ce 0x241617f83d29207) (w 0x133231cc639000d 0x16ac26849078b4a 0x46a484c48f09c2 0x1cc049490b80ee))) (q (q (w 0xac615b82b0921b 0x12fa15bc5050ab1 0x122c260490f8916 0x244e44f85fa9223) (w 0x2456145827d0351 0x227a48bc48f0995 0x246630085fd0a6e 0x169429788dd101e)) (q (w 0x6a415985fc901f 0x15dc30042b3913e 0x6ec0b445ff8bfe 0xe0c2f54169805a) (w 0x17ae01788128707 0x5a2021c04311c9 0x53410e41698292 0x174628185d0843b))))))) (q (q (q (q (q (q (w 0xc4a2a1c4ff0a85 0xb6c248431385ae 0xbce16a82f28923 0xbda17ac2d505e9) (w 0x52c0c042f785aa 0x60e0a581828303 0x148218ac2d70629 0x5240b3452189fa)) (q (w 0x5ae0a4816a82cf 0x218a1f4c14b07d1 0x168c44e460189fe 0x276132809c9027) (w 0x143a132c4f50a15 0x13d4286450b89ea 0x5ce0a181728a1b 0x8420bac14302e9))) (q (q (w 0xb441d64211828a 0xbae16682ea875b 0x55a184c2cf0611 0x13dc29641578282) (w 0x14a627b85288a1f 0x1232295c4f70a55 0x5040ac448d89f2 0x147e2c9851e82b3)) (q (w 0x2252296c59911a1 0x10fc1b441a18342 0x218e27b88f286d3 0x1a259c1410965) (w 0x18bc00346378c6e 0x1e31a80068c5f 0x66231ac65b0331 0x19840cc465b8cba)))) (q (q (q (w 0x84633482108333 0xcd232ec6850669 0x1a2c19a46618d0e 0x1a1634683348cd3) (w 0xeb219ac68f0669 0x1a5c1d646878d2a 0x1a3634c83ac8d17 0x12321d6c6930759)) (q (w 0x1abc246468f8d56 0x1a56356848c8d27 0x19c2246c6a90919 0x1b0c31a46718d86) (w 0x1976361865c8c6b 0x12321d6c6c30759 0x1b14327448d8d86 0x18be362862e8c9f))) (q (q (w 0x198232dc6c50cb5 0x1b0432046618d8a 0x194636086508c83 0x19fa32bc6c10cad) (w 0x1b04343467f8d82 0x1a3e360868e8d0f 0x662003c6bb000d 0x1aec33441998d76)) (q (w 0x191635386448cd3 0x1a7a325c6a70c95 0x1a9c35246978d4e 0x18de35386368d33) (w 0x19e2342c6a70d09 0x19ec32946798cf6 0x19be33d866e8ca7 0x6a33dc79f0035))))) (q (q (q (q (w 0xb5400d42d985b2 0x1a7e3ce801a85ab 0x6a165c2cb0035 0xb6c00d42d785ae) (w 0x1a963a0801a85b7 0x6a353c7950035 0x1e9c00d46a98f16 0x1ab63d5801a8d57)) (q (w 0x6a357c78f0035 0x1e6400d46bb8ee6 0x1b0e3c8801a8d83 0x6a362c75b0035) (w 0x1bac00d46d18da2 0x6600c83408037 0xd02375c7110681 0x541a0400f801e))) (q (q (w 0xd0639686ea802b 0x124233dc72d0cf5 0x53404e4491829e 0x1a7e395869e813b) (w 0xb6a165c70f0595 0x51c34942db829e 0x1a560a386948d27 0x1a3a246c1470919)) (q (w 0x1c0c352468f828e 0x1a9e39086a68d4b 0x1aaa354c7150d51 0x1ce435646ab8e6a) (w 0x1abe38c86ae8d5b 0x1b0235dc70b0d75 0x1c7436146c18e4a 0x1b1638386c48d87)))) (q (q (q (w 0x6a364c6c90da1 0x643d1401b8dc2 0x1b463fa800f002a 0x5e4375c5ad09a1) (w 0x144c1cc85528e23 0x1cb617f87648e57 0x1d06273852f0aa9 0xf541d583010c61)) (q (w 0x137c3f3475b87a2 0x1e2e26f877a8ee7 0x1d8a3c7c4df0f61 0x137c3f2479189be) (w 0x14540bb889e8f2b 0x14bc3a085fb099a 0x1e66276848f0b4a 0x1e761d383a510f9))) (q (q (w 0x179c2f281b710ad 0x1e7e2e285fc836f 0x1e9e0fd81ef0351 0x2423d5c0bd0c61) (w 0x10d442f4857870e 0x116c1da888490bf 0x33404f487d8b8e 0x39410a8895876e)) (q (w 0x1fd43d386d8842b 0x35c11b489d8e62 0x2396107823691a3 0x12542b548f3817a) (w 0x247620a83be9237 0x105448fc43508e9 0x248e2d3879e9243 0x1792492c569046d)))))) (q (q (q (q (q (w 0x1cc08d49278b92 0x118c15689229253 0x1c32149238c16 0x106620c891e8c87) (w 0x1b42036c35700d9 0x25248fc46108b6 0x54356492b80c2 0x1e7a496c7fd001e)) (q (w 0xab4164492f8c16 0x24ce032808c9263 0x127438f493580e6 0x1eaa49bc141028e) (w 0x176c3fb47ab8182 0x9da49cc4f509f6 0x66433a466b8cd6 0xb2233ac25b053a))) (q (q (w 0xbc17a493b852a 0x40c1e4893d86ae 0x8342b5493f8b3a 0x250e2df85dc9283) (w 0x3443d1426f84de 0x148c2ac4945819a 0x25260968930928f 0x13d432e86b10a15)) (q (w 0x253617c83289297 0x1a42498c6131261 0xae43cf46918cba 0x254627c849c929f) (w 0x254e28382e90c75 0x2e24aac1311261 0x4b449846438c86 0x256601e84c092af)))) (q (q (q (w 0x12f24adc48b0939 0x25624aec36506d6 0x14bc2ad49598076 0x2586245849a92bf) (w 0x1e124b1c3890d11 0xd3c25049658c3e 0x28421749678696 0x19a4318869d014a)) (q (w 0x187c3d249698d12 0x8ac2c185e492d7 0x13ec27b85f092db 0x187c309880292df) (w 0x25ce1a7849a92e3 0x17fa4b6c59712d9 0x122c4ac49758a5e 0x25e61d783c892ef))) (q (q (w 0x10ec23b83630be1 0x254627a895092f7 0x125e2ea84970ad5 0xb524bec0990c85) (w 0xe3c195497f8062 0x6400a86a69303 0xd141df4983801e 0x261e16e8978930b)) (q (w 0x17d24c4c1311219 0x5244bf498b852a 0x263630985fc92ff 0x263e1a283490c75) (w 0x1b724c8c6b90a55 0xab44c64993840a 0x13d427c849a931b 0x265e2e185f2932b))))) (q (q (q (q (w 0x21324ccc53510f5 0x165c147899b8a32 0x1e41cb8090933b 0x14c41858384933f) (w 0x26862308079072e 0x20361a283491019 0x4b448c81fd0591 0x14324d1c613055a)) (q (w 0x6d44d2c6850d6a 0x26a635f852a934f 0x26ae03285190381 0x13324d6c2a10bf5) (w 0x26724d7c53302fa 0x54357499d8c0e 0x26c63e38019001e 0xefa4d9c57f0c05))) (q (q (w 0x17242f449b5874a 0x184c1508918936f 0x7c415089129373 0x17fa489c61303fa) (w 0xb9c19349bb855a 0x251e2828946937b 0x26fe10281310591 0x6a24e0c5230be1)) (q (w 0x172426884cb03ba 0x179c2f285190afe 0x178e2e485e29387 0xc9a4e2c53309a5) (w 0x544bf49c785ba 0x272e00782f49393 0x27362fc857f0995 0x273e21d84350d09)))) (q (q (q (w 0x274621d84350d11 0x24b248ec3a51239 0x1ef2496c7fd0032 0x118c3d449d388c6) (w 0x180e1bd860293ab 0x6a24ebc41f08e9 0x11da4ecc1fd03e2 0xbe41f549db871e)) (q (w 0x16f42ec49dd8176 0x2786218847693bf 0xb62248c5010921 0x19c08149e3876e) (w 0x279e28b882293cb 0x27a60f980770121 0x27ae29b82bb0bf5 0x5a60b485890455))) (q (q (w 0x11da4c0c0551301 0x194c0ab49ed86ca 0x27be02880de8ca7 0x27c617085070935) (w 0xc224f9c35505e9 0x11da184c32300a2 0xbf419149f592ba 0xc924fcc38913ef)) (q (w 0xc2419549fb85f2 0x27f60b882388613 0x198c32f86370f56 0xd8c1af84bc93ff) (w 0x2424fac9f51403 0x1332014c0930052 0x167c2f684cb0c1e 0x280e1bd83128c1f)))))))) (q (q (q (q (q (q (q (w 0x23324edc12713b5 0x18742f04a058b52 0x282628885e0940f 0xa82505c3711119) (w 0x14bc4894a0d8a2a 0xb8c19349138b4a 0x2846282849a941f 0x44a509c60b1199)) (q (w 0x107c3a94a1580ee 0xf941bc8312942f 0x28662d183b707ce 0x1d2a50dc2fd0979) (w 0xa343714a1d89ba 0x23d647a8804943f 0x288628a81630955 0x89e26582270999))) (q (q (w 0x1a92511c48f0955 0x20c2512c0cb019e 0x30c31c4a27851a 0x1a2419a875b017e) (w 0xda61b4836e9453 0xdbe20b843308e9 0x28ae0a181450469 0x28b616882cf118d)) (q (w 0x28be29182951095 0x1cfa518c2510e7d 0x8242b54a3384aa 0x17fa51ac2d305a2) (w 0x2ac3744a378a6e 0x1e944b585e5051a 0x1ea42d3883e92d7 0x57c115483f8b76)))) (q (q (q (w 0x28ee099847e9473 0x187451ec39d0905 0x169429785f8947f 0xb4416783d29483) (w 0x291622985fe9487 0x120a523c28d0bcd 0xa342f24a498c52 0x293625383c89497)) (q (w 0x17fa527c4570bfd 0x17a2528c53508ca 0x8044ab4a538b2a 0x294c3d285bb0f52) (w 0xb3424d85050b72 0xb44169856b0f26 0x184c2d389ac94ab 0x1e942dd87a90a6e))) (q (q (w 0x2954146828911de 0x16e439f80ab0dd2 0x1e343c484df0ad6 0x1e6c3878a2d0166) (w 0x1dc410482d305a2 0x1ba63c98a310eb2 0x174c2b585b912d5 0x166410482d305a2)) (q (w 0x20fa387c0b30f12 0x1ea42dc861313aa 0xb4c168856b0b76 0x1c3c3d28a2d0f1a) (w 0x28c43ac82090dd2 0x28cc3d046e98ee2 0xe5424246e98dd2 0x168c1f783e4872b))))) (q (q (q (q (w 0x168427285b6890b 0x1dc609d84828e1f 0x20fe1f0804907c9 0x25ae2d183af07de) (w 0x26b602782030321 0x16da4eac0d107d5 0x16de2d183f10c46 0x12aa518c5110955)) (q (w 0xd542f042298452 0x10440784a3385ea 0x14d42ff4a558b92 0x28262c98a0894af) (w 0x29662bb8581107d 0x3f22a5c54b0591 0x120a52dc13b050a 0x8042ae4a5d88ae))) (q (q (w 0x178e28885e294bf 0x2182530c48f095d 0x18841b64861888e 0xb34167832686db) (w 0x240e2c9890294c7 0x104a513c595144d 0x17fa532c4490b96 0x1782533c37306ea)) (q (w 0xd441a983c10b02 0xb3c1e74a698b2a 0x19c04a4a6b85a2 0x73a537c39b14db) (w 0xa444814a718522 0xdd42aa49038b8a 0x29d618983e094e7 0x8e253bc1810999)))) (q (q (q (w 0xed41f24a798176 0x29f62d7824294f7 0x171428886070bc1 0x7342874a7f8b26) (w 0x2a0e2ca83c09503 0x2662411c6091045 0x6ec0b3445388a6 0x2a1626e84bc9333)) (q (w 0x2a1e374824b0e7d 0x1aa2544c8210471 0x1edc00a800f0032 0xf9418789e29517) (w 0x7d24f1c5ab07c6 0x7b42aa41f583d2 0x2a362f382810a66 0x132a547c3a307a5))) (q (q (w 0x16ac4464a918b4a 0xcd2549c4cd099e 0x134a54ac34f07fe 0x214254bc52f0b4a) (w 0x20ea54cc2970532 0xc40b3483b87e6 0x12ac31981b902cf 0x14440e785e10afe)) (q (w 0x7340b946338c2e 0x11da54dc4bd0982 0x179a06dc32901b6 0x26da54ec28d0c3e) (w 0x22d24dbc1a90502 0xed443048b5883e 0xac61588a0490c3 0x20860628821046d)))))) (q (q (q (q (q (w 0x17840de82610351 0x18e454a42618bca 0x8942ee85db0046 0x2a7e2dd8868940b) (w 0xfaa550c2710bb9 0x2a8e041830b0702 0x642552c31708e5 0x2a9e02c815b03ee)) (q (w 0x9c411281b30bbd 0x8e401f83d29553 0x10c41e84aab8192 0x23de0be88f6955b) (w 0x1c02423c84707a1 0x58c28f4aaf84a2 0x14bc2d288cc8a3f 0x2ace1a683229563))) (q (q (w 0xbca55ac6690d15 0x10e42f84ab786aa 0x16942fe4ab98b76 0x27160bb89c49577) (w 0x2af626783711525 0x2afe266837b1119 0x92c38047118e22 0x1e6450687409583)) (q (w 0x2b0445087088f33 0x1e62450c1450286 0x1c0438f89130c26 0x4fc26e84df0e46) (w 0x14bc30747998e52 0x2abc05987048c1f 0x2b0e2c083c8941b 0x121a562c5371229)))) (q (q (q (w 0xd1c217437386e6 0x23de2d688f6958f 0x1c02307c4e50c1d 0xdd42a14ac984aa) (w 0xbca565c5550aba 0xe642ae4acd8062 0xfb41e24acf8a2e 0x2162568c3af0b2a)) (q (w 0x166449e4ad3851a 0x24f61e281030786 0x4b4164890103e9 0x2b043848a2b052a) (w 0x1b7c380822504d6 0x1ca409f81450156 0x4fe55787050282 0x1c2656487990e5d))) (q (q (w 0x162a394c61f027d 0x99c04e80e90ba2 0x92c04ec12d01fa 0x123c2cc87090e52) (w 0x137c391871f0b56 0xebc112826b09ba 0x228438b80b30e26 0x1cbc38080ab0dbe)) (q (w 0x1c140a081451592 0x123c04e4267955e 0xebc55785990496 0x27645087170b56) (w 0x1421a868713a1 0x1c2645087270e1a 0x17c4239852310d5 0x27c428285d70e12))))) (q (q (q (q (w 0x139c04e871f126e 0x2ac36f822504d6 0x804133871b0282 0x1c5c059871307da) (w 0x1ccc2dd856b1142 0x1c143808147028a 0x2a9204ec737155e 0x256c24f87090bae)) (q (w 0x1cbe0a3814113e2 0x1c2406e834d0655 0x155c1c3847308f2 0x1c262dd85d90a0a) (w 0x1c2421184171569 0x148c397871f09da 0x1c8c26084bf06ce 0x16ec100856b013a))) (q (q (w 0x51c00281430e66 0x51411287270e1a 0x1c4c1f6871b0282 0x2abc38287010166) (w 0x1cdc13388a10e2e 0x1609f86130e52 0x1c1204ec5990789 0x24f209fcaaf0156)) (q (w 0xebc096822504d6 0x283409f87130dbe 0x228438b8141028a 0x165578705000a) (w 0x1a3a09fc2d30d29 0xb4c349414185a6 0x516169848c8287 0x2ac20a3c3af0909)))) (q (q (q (w 0x187c56942678c0e 0x12162ce897885a7 0x25da246c4d91221 0x8144aa468f89b2) (w 0x89e2d082268d27 0xdb22f1c5930bc5 0x181c481436d8b2e 0x1b7e27a8a948d2b)) (q (w 0x256a380c4e71389 0x4450c470589b2 0x18ce2c786328e13 0x2a32386c5ab1545) (w 0x15e4269471389ce 0x10a44a944cf899e 0x1c5e1a3898e89a7 0x2032319c4eb0c65))) (q (q (w 0x107419a471b8852 0x1604526471f882a 0xa442f285e712da 0x1c9e00c89c88e47) (w 0x16041e4803113e5 0xa4442a896d0bce 0x50c2b547298b2a 0xbfc063822f0c72)) (q (w 0xf3c1e888090602 0xb94002822d0dd2 0xe8c1df83a305c6 0x1cbe3088a3c8287) (w 0xca2399c3550bcd 0x2fc1e94737870e 0x203617f87998756 0x8dc0b7825b13fd))))))) (q (q (q (q (q (q (w 0x120242ac0050472 0x16a44a7486b87ee 0x96c12e82349143 0x71444384be9207) (w 0xbfc25e41c7838e 0x2aea488c48b110f 0x260a49bc5c50c16 0x16a42c5493d8fc2)) (q (w 0xa3c2f3494f8b8a 0x2fc1e8428f8a32 0x1984350844292a7 0x31c10782388887) (w 0x10a423383be92ab 0xe3c092847892b7 0xdcc2404125884e 0x25b61cc848286e7))) (q (q (w 0x25de200840708e5 0x23c24c1c3ed1505 0x101c34548f1855a 0x114406689e2931f) (w 0x17c24e2c0170016 0x17ca4e4c5c1087a 0x16141e449e3903a 0xd1c23a4a0d8ae2)) (q (w 0x185c41c4a1988ee 0x1443148398b46 0x18ae002862a90c7 0x18ba003c005000d) (w 0x143ce462f800a 0x18e600286388f3b 0x18da318c0050c61 0x143314637800a)))) (q (q (q (w 0x199600286648cc7 0x18d232fc0050cbd 0x1432d4635800a 0x66600281988cb7) (w 0x21423adc0050eb5 0x144b44851800a 0x190e002864292d3 0x19d24bec00512f9)) (q (w 0x143d54675800a 0x27fe00289fe8f57 0x2a62514c0051451 0x145024a2b800a) (w 0x18dc32c8174800b 0x19a6334869c940b 0x18dc331469d958e 0x29361c786da947b))) (q (q (w 0xb22541c6390669 0xa6443c4a8d826e 0x42c0814a9582de 0x2b1450941018202) (w 0x21962c188648217 0x2a6605980ab0dd9 0x2a8e0df81bd0205 0x10b2456c14b1159)) (q (w 0x1014552c65d0d36 0x89401184b2880b 0x10fc17d83ce8967 0x2ac60a98224955f) (w 0x16ac0bd830f09a1 0x10dc21986889577 0x2b1616f8a829583 0x2b1e10480c5046d))))) (q (q (q (q (w 0x2232564c2010e9d 0x13842664ad38082 0x133402584ca95ab 0x275618789d495af) (w 0x29d256cc21d0b15 0x25ae2d1896b075e 0xc8a56dc0ab0df1 0x16bc2c54add85fe)) (q (w 0x84c2808503075e 0x4f424342138b3a 0x2b862d285fa95bf 0x2a22571c2f9099d) (w 0x1f1c21c8ae5818a 0x133c265816d0b56 0x46a573c50109fe 0xbe44654ae9826a))) (q (q (w 0x16b426a88cb8486 0x12ac0b384a895d7 0x2bbe06383d095db 0x29da509c5a51425) (w 0x24944634a77861e 0xebc4c14925818a 0x6bc0da849c9307 0x2bc62cc84aa835f)) (q (w 0x23f247ac2ff11e9 0x197a47ec3070192 0x1d3a579c1570ca2 0x12c1894af589da) (w 0x2be612a874e95ef 0x218a57dc5bb0bb5 0x15944434afd882e 0x1141894887900a)))) (q (q (q (w 0x184c3a0874e95ff 0x2b6a3a0cac909fa 0x232256dc5e7051a 0x232627f85030b52) (w 0x1f1c580c0c511fd 0x17ec2ff85a70862 0x1fac27f8503055a 0x184c46487810e82)) (q (w 0x11441f683e28a07 0x1d0605d80c50f8e 0x1d3a464c295158d 0x13f427f855509ce) (w 0x13f456d4b039592 0xca402987aa95b7 0x204411b84bb13a2 0x1e6c27988791096))) (q (q (w 0x28c4ff4b058412 0x9ac5588b07815e 0x2c1414a82970592 0x27c454a856b0262) (w 0x82456d87f90b76 0x1f8424582510ed2 0xe1c3cd84f309da 0x140c3fe84d7073e)) (q (w 0xcfc2aa87eb0faa 0x2b2427e84ff0ab2 0x1e0219dc74f0676 0x2b6e3a7839f8496) (w 0x9443a7433b8676 0x1c4c785f09613 0x16ec05184bb0ad6 0x260c3a087f90472)))))) (q (q (q (q (q (w 0x122c17182e70f6e 0xb7418182f90f36 0x1d0610482ff0f8e 0x1d044c1caf50fc1) (w 0xca41958b090ed2 0x155426b85030ffa 0x1b5c02a87eb070e 0x13f427f8559073a)) (q (w 0xb8c4c147419592 0xbfc3e382130f6e 0x155426b83290656 0xe7436b8055070e) (w 0x2b2427e84ff0ab2 0xfb41d783c68427 0x2cc3db43c78b32 0x92c27883c70f6f))) (q (q (w 0xcac17f82dd0f8e 0x1e0410987690652 0xe7436b80550e82 0xe1c58187eb0676) (w 0x13fc2aa855909ae 0x84e57c8ac909fa 0x13f425485990f6d 0xb743f0833b8a02)) (q (w 0x364194832509be 0x2aec549816d0472 0x13fc12887690412 0x1fd41c38501067e) (w 0x16ac53b82f915f2 0x2b9c17c88970f8e 0x2b242ab8501034e 0x1ff411684fd09fe)))) (q (q (q (w 0x10e458041a78a06 0xf1e1388ab0867f 0xf1c42888631435 0x27c44bb8b05052e) (w 0x1e6c279848b0ad6 0x13742dd8a950412 0x2152280caf90fea 0x8943a0c0a304e2)) (q (w 0x8e40b6819102a2 0xcac027805301b2 0x14043f0833b05ba 0x9443b4820909ba) (w 0x155c1c3879b09e6 0x1ff427e84ff1592 0x1fd40d387eb0a06 0x1f5456d874f15f2))) (q (q (w 0x69e30f87f90c52 0x202414b80af13fd 0x33407281170862 0x184039867b012e) (w 0x63c16080950126 0xe3c1e3812d0dae 0x14041048a950f8e 0x2a7c37c839f067e)) (q (w 0x1ff4564879b09e6 0x9443b442c18fd6 0x139c27687e10582 0x140c30f87f90aa2) (w 0x2a0a160c6290faa 0x82c112433b8146 0x69c160874e873f 0x10ec29285f0834f))))) (q (q (q (q (w 0x69e0d382128583 0x11fa109c02512f9 0x26d21e3c45107da 0xf3a23fc2e30836) (w 0x13ce17f83a9087a 0x216a1c8c6910721 0xecc065c2190196 0xcac1a584788767)) (q (w 0x25cc23c44fd8716 0x202a27fc38b05c2 0x30c31c4501818a 0x9b42ed40bf817e) (w 0x109c46245038b7e 0x19ee18086308aa3 0x186a348c41d08f1 0x1b5e0628039006e))) (q (q (w 0x195237cc3f9102d 0x46a3a7c1750cb6 0xe8c4ad47698086 0x1e6e3108a468f03) (w 0x12fa3dbc16d0475 0x32431847c78abe 0x1f860b888fc8fab 0x12fe0e481d1097d)) (q (w 0xf4a3f5c2e31081 0x1fd605f8639060e 0xba61748973077d 0x210a201c4030ad5) (w 0x10fc1e787f986ce 0x1cbe22b872e8ffb 0x1772420c2b904cd 0x11fc19a48558b7a)))) (q (q (q (w 0x14242ed447f8c72 0x23f6122873c90b7 0x198c0d5889f1175 0x75c291890f02de) (w 0xab430a82c90bfe 0x1d5409d8207041a 0x102421e87470ad6 0xba419a86370866)) (q (w 0x1cfc24587f5060e 0x231c1b287030e9a 0x31440584310746 0x188443541d7834e) (w 0x24da45dc13b05d3 0x1d1c4718937855a 0x25ce21883cd1176 0x216a4c1c5a51345))) (q (q (w 0x216e21e8a2b035e 0x8ec42d89830ea9 0x2aac01f85630ace 0x231c1b2870308fe) (w 0x25cc3a984310746 0x2c405281d70e96 0x1cfc3a680ad0dc6 0x16cc1dd80c51016)) (q (w 0x1d2c4b9875309a6 0x294371828503ae 0x31440580ad0162 0x75e1dd85b311fa) (w 0x29c223fc5bf0bb5 0x1bdc44587f70c42 0xcd427a87df0fa6 0x31447e44d3887a))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c4c2847890b7 0xcd4180863892e7 0x25ce4b983349307 0x18e4269883d0ea9) (w 0x16cc1de830107ee 0x2c439f83cd0776 0xf4c1b28431014a 0x75c42d880b0746)) (q (w 0x2b437187470276 0x3940b286a489a7 0xd455582070456 0xffc52d83350c72) (w 0x1d3439f84d3077e 0xf4c1b280a50162 0x1cf442d880b0746 0x2b43718285048a))) (q (q (w 0x1d1c0eb87490b36 0x1d4a4c2c2df09a7 0x26141df842905d2 0x16cc3a3813b09a6) (w 0x10c41d183cd0776 0x2b4371885b1016 0x134e33d8ac085d3 0x19b413b81930539)) (q (w 0x2aac31786370ce6 0x177c2b185bf103a 0xd3434a87530f02 0x10e4269841d077e) (w 0x91439e82e911c6 0x1b8c42d880b07a6 0x1d2405680b1014a 0x87c0eb873f0e9a)))) (q (q (q (w 0x24620ebc3a3079a 0xcd214ec9a30512 0x10f421f85bb0f02 0x75e0eb88be85d3) (w 0xd3627d84f90ad5 0x132269c5c10669 0x96c2fa404d80e6 0x123c548466d8b86)) (q (w 0x20a34ac4e10a5e 0xe4c1ce8399002a 0x20e0d384830236 0x1b9a09fc685027d) (w 0x106c344481d851a 0x9b41cf44298852 0x216e14682c8873f 0x8bc11881d30cbd))) (q (q (w 0xb44cc48bf841a 0x16a4153892e930b 0x26662978ae0925f 0x1694247852f15a9) (w 0x1dbc45087569347 0x26d62bf84a89143 0x22863b7860b1141 0x23924f8c4e10951)) (q (w 0x123c4f848e5818e 0x1d94413859313e3 0x69c1504a1b8ec6 0x6a60d381a88543) (w 0x22ba416c1a71059 0x69c14048af834e 0x9e60d382788503 0x203a477c1a711dd))))) (q (q (q (q (w 0x69c48a480f834e 0x9fe0d3827e922b 0x3a159c1a70565 0x69c0db400f834e) (w 0x1e9e0d387a6836f 0x6200ac1a70029 0x69c4e14019834e 0x26e60d389b89387)) (q (w 0x27624e5c1a71395 0x69c48949d9834e 0x9860d382609227 0x7d2158c1a70561) (w 0x69c38941f5834e 0x26de0d389b68e27 0x22b2393c1a70e4d 0x69c08548ad834e))) (q (q (w 0x1dbc49b87648217 0x1ce44d18724834f 0x250249bc14b0e42 0x3c36249418b7e) (w 0x19ae31a866a94b7 0x1db2221ca2b0885 0x6435d48a19142 0x643554a71801e)) (q (w 0x6400a86c094ef 0x4b43634a95801e 0x148c2ad4ab18262 0x2b6e2738a969593) (w 0x1dba573c24b0ead 0x8245554af58166 0x2c0e12881d695f3 0x2c1609681350de1)))) (q (q (q (w 0x17fc4ab853711dd 0x2c2615686130402 0x10c445380b30e0e 0x5452d4b0b83ae) (w 0x2c2c57a4a5b8032 0x14542554af59606 0x12b2581c4ed02ba 0x2c2e276815d0a2a)) (q (w 0xeec3b088bb114d 0x3c00c86a4961b 0xace4f582b2961f 0x2a6a4f5c2bb146d) (w 0x158c1124b1192b2 0x29862718a608ac7 0x29de007801514ed 0x1db224cc4990965))) (q (q (w 0x158c2ee4b138166 0x32418083d28ac7 0x2c56245849e87a7 0x2c5e00b800d0d75) (w 0x3940d480690d75 0x2c5c08180fd01ce 0x2c5e29185fe80d3 0x29862cd815f14c1)) (q (w 0x1cea58cc0770119 0x2c763ab8b1b8496 0xabe15a82af0351 0x1e1a58fc48b1535) (w 0x2c8e3aa8b218496 0x2b9a592c24b0ea9 0x2ca60eb8b2784a2 0x2bd657a85010166)))))) (q (q (q (q (q (w 0x6a58fc655163d 0x2cae0078019002a 0x1032594c5011651 0x16f42b5440d8b7a) (w 0x10a621483be965b 0x139c29781f90aa9 0x2c3e00a8b0e965f 0x6a2538c01514e1)) (q (w 0x7240ba4b319202 0x23964aa88e51667 0x286405f835f0669 0x35c05884771242) (w 0x202c167c2cf0872 0xe8c57a88810872 0x2c41e986389243 0x28b417483d3814a))) (q (q (w 0x2bd40eb83a3164e 0x255609a877885d3 0xba41288b0d0ed9 0x75c2d983cd0862) (w 0x15520ebcb291242 0xba63b1882709da 0x18e2490c2e51589 0x2482562c0a50162)) (q (w 0xd1c19142cd859a 0x6ee0dd816a868f 0x133a0ebc0b303ad 0x6cc11249218a8e) (w 0x18741c9848295eb 0xabc43381a8961b 0x14442c989b490cf 0xa6a4daca0909da)))) (q (q (q (w 0x1a22339c65b0ce6 0x27641644b298cae 0x1f7c2cd8a38966b 0x176413583bd132a) (w 0x1d343b384f50bb6 0xe8c27d856b040e 0x1f7a51cc1d709f2 0x2cde0a8815f12a2)) (q (w 0x2b411582910ded 0x81c51c87f70b2e 0x13e41d184fb0ad6 0x75c3a68767166e) (w 0x824125877e840f 0x1d3427c83a30ad6 0x75e0eb84fb040e 0x1342103c2090699))) (q (q (w 0xf3a274c4e9157e 0xb3e1d1880b059e 0x74427dc1b50cd5 0x2afe02a86d89473) (w 0x1b4259bc5330999 0x11545864b3988aa 0x2cf629c85589677 0x24d259fc1270db1)) (q (w 0x1874504493580ae 0x144427684aa9683 0x2ade55b84aa9687 0x24d25a2cac50669) (w 0x240b5493583ee 0x2d2614686e4968f 0x6360c7818d0125 0xbca5a5c0dd0655))))) (q (q (q (q (w 0x14644164b4d82c2 0xa2429b88ae969f 0x1541944b5191de 0x6a44568b3696a7) (w 0x2d5e29184ce96ab 0x12ba54dc6571535 0x2a6a5acc56d0af2 0x72433a4a9b8abe)) (q (w 0x2d76125878296b7 0x121a5afc2b50485 0x3a407d4b618732 0x2d961388b5a96c7) (w 0x13a25b3c6571581 0x5c451e44e98b42 0x2d5e17c8b56947b 0x2da60fb81eb0351))) (q (q (w 0x169429e82bb1199 0x7a60f481b68577 0x161c10b8b370351 0x23362d682af0486) (w 0x10c41e683bb10d5 0xca25b5c7d7026a 0xa044e14b6d871e 0x119453847018e02)) (q (w 0xa042f24b6f88ba 0x2dce0a48b4296e3 0x120a5bac38b0655 0x22325bbc37906e2) (w 0x14f42fd4b79808a 0x1bd437089150542 0x17ee2e2828b051a 0x6de16481ef036d)))) (q (q (q (w 0x1cf25bdc82d0591 0x14641504b7d849a 0x2e0613481a896ff 0x21361338b7f1099) (w 0x59c179828b0e65 0x138425484ab0062 0x59e24785930a22 0x594399c73305e5)) (q (w 0x2dfe128875082cb 0x28c25c1c9150591 0x14f45094a318b26 0x14f629e84cc9427) (w 0x12ac254828702c9 0x164c247851102ce 0x59626b8a1d0e92 0x14440b087330951))) (q (q (w 0x59e2c9848f1686 0x284a399c43916d5 0x284e48a828b0542 0x1ccc460850116b9) (w 0x20b459a47339182 0x7a60f482c896bb 0x1d425b5c24b0e15 0x2452399c8c10e66)) (q (w 0x8040b385550a66 0x1c1c3c88765104e 0x59405984d70ba6 0x75c0b3c4df09ba) (w 0x1cce30f83bb0e66 0x1cca2f1c5e313b1 0x2e16460875104a2 0x137c1dd825102c9))))))) (q (q (q (q (q (q (w 0x1ccc5c2861f03ae 0x2dfc059876a8e67 0x25c40b34b7f9182 0x2dfc0eb85d30e66) (w 0x25c40b282510776 0x1ccc5bf81d709be 0x14f20b2c5d30776 0x59e2d281a9115a)) (q (w 0x6a229ec5170ab9 0x89c29985310682 0x14642bf85c70b92 0x14c449642278a2e) (w 0x14640d447338a5e 0x17244d785e716ff 0x23a25c2c5e50afe 0x14dc15848e983e6))) (q (q (w 0x17a2158c2810526 0x5b45ab4b878b8e 0x2e2e2e38b0e9713 0x2bb2511c4e11445) (w 0x2d7a5c6c5e10afe 0x1b25afc5ad02fa 0x1824229406d805e 0x18262cd872288a7)) (q (w 0x2b3a391c61511e1 0x4cc39748f18c3a 0xf1e09783c68e5f 0x2dca567c5931685) (w 0x16b44d74b43829e 0xb46168879c935f 0x286a3cec3ef12d5 0x182c2fd496b8ba6)))) (q (q (q (w 0x89e27282268bf7 0x50a158c6070561 0x5bc0e341438b76 0xa76156829c838f) (w 0x265a472c00311c9 0x184c5a84997852e 0x1c0627387009437 0x2d0a304c6090e51)) (q (w 0x136c48847298b26 0x24d609589349223 0x286a14ec6130539 0x10c44104a1b851a) (w 0x17141338a41052a 0xe2c4a54b438c0a 0x179c2e48b7e96a3 0x2dfe1408b738bca))) (q (q (w 0x179442c85c714e1 0x15dc2c1824294e3 0x2ce62258b38971f 0x242e157890b10cd) (w 0x1b8a5c8c0e9022d 0x7644d14b93815a 0x7ce0f98092972b 0x2e5e0978b390905)) (q (w 0x1d22387c6170e1d 0xd441794b9989be 0x288c0dc8aec9737 0x6840b34b9d891e) (w 0x3bc209416783ea 0x1f9c26c87f0973f 0x1f7626e87dc9743 0x148c12182950bed))))) (q (q (q (q (w 0x2ec26884cf0b0e 0x16b444083d105f2 0x14443894ba38872 0x1d92394c61d0e52) (w 0x13743be4ba589ba 0x9fc49381a8974f 0x1364392427f8b2e 0x137c3ee49278e42)) (q (w 0x1ce429789068fbb 0x1c82483c14b029e 0x185c3a8472189be 0x2eae06183d09753) (w 0x69e2188439034d 0x156a5d6ca131061 0x21043de4baf8a66 0x2ece0f882c89763))) (q (q (w 0x1f6a5dac28d16fe 0x40a5dbc61d0c0e 0x89c2f24bb980c2 0x5e42d68710844f) (w 0x123c0b0852c8e23 0x133c40a88ca9777 0x20442f882950a46 0x16b421c8ba30ac2)) (q (w 0x2e8e1a882f49197 0x278c2918ae31249 0x1ede06287b7018a 0x1dba4f1c3ab1409) (w 0x2e244234ae3975a 0x2ef644b8a891713 0x2a241e8829913c5 0x31411686e91042)))) (q (q (q (w 0x10e40628bbc93c7 0x2efe01f83d4977b 0x2dc2064c0c90472 0xbe41934bc18b2a) (w 0x5dc5bf86e69787 0x133a5e2c14b02f2 0x153c2a3819115a6 0x2b4e2738483161a)) (q (w 0x272c00981f511e1 0x13441e48531111a 0x16042e485c7099a 0x139c2ca85770afe) (w 0x2b4c5a3888c978f 0x139c2418921161a 0x156c0678a0a9243 0xa4c0f68533119a))) (q (q (w 0x139c5c2870116fe 0x33e0bc85ad0b2a 0x160c2dc89c115d5 0x262e2dc898b0afe) (w 0xf224e0c0ab0dc5 0x16542c085c71396 0x21942a688149417 0x5400c82d490cb)) (q (w 0x2b4e17882ed0682 0x272c00c82d90791 0x272e1a08015001e 0x232a575c17d16fd) (w 0x52c5754b4782f2 0x2e161fc83c495d7 0xcac19482e11305 0x298c06c8a4285c3)))))) (q (q (q (q (q (w 0x1d6c1b389909307 0x17a23adc3d5108e 0x2cdc26682810a8a 0x264637c85810b0a) (w 0x1ca42f28bc5178d 0x92c3738779103a 0x2c32521c595079a 0x205c21883f9025e)) (q (w 0x179450585811316 0xa3457582d3039e 0x290c2ca83cd0dc6 0x2ac52182570156) (w 0x17942c086f89317 0x92c2ca881d1487 0x290a531c469079a 0x16541e689c1051a))) (q (q (w 0x2ac4c58a6308d2 0x290e12587429317 0x5944c58a638eea 0x17ac15781b69317) (w 0xabe14681031546 0x17ae3bc824b0e8d 0x2ac373824b0dc5 0x19f633e82ea95d7)) (q (w 0x40c03080e50d51 0x187c4c54bc581fa 0x2f2612587509317 0xd141934bcb8f06) (w 0x262e4c58b1c979b 0x1e6c2f282af1585 0xabe14686210276 0x211c1e881d11021)))) (q (q (q (w 0xec4442475b8eb6 0x13225e7c5c7163b 0x22ec37644c98b2a 0x188424183870992) (w 0x132437c87ae8993 0x225c1ea811f0862 0xdc01f83a101be 0x5941e68a0515f2)) (q (w 0x31411c822d0dd2 0x132656382990412 0x22ee05180af0156 0x2a244f1803f112d) (w 0x22ea5e8c439018a 0x278a5e9c98b096a 0x278e0628a89177e 0x1ca42f28177178d))) (q (q (w 0x1ca630f828d16fe 0x22b45038b411241 0x296c145827d0b8e 0xa5409a8b3b03d2) (w 0xf344f187b70862 0x187c4278707096a 0x139c10088f102ca 0x248405486e49243)) (q (w 0x139c5de87610e52 0x213c383875d079a 0x262c5e9873b02ca 0x93a4c5c2551243) (w 0x28341b882f50012 0x2cdc28b85110622 0xd0416b41ed83da 0x262c5be8920849f))))) (q (q (q (q (w 0x262e12a87468623 0x1c4c380817703d9 0x2dfc29984e50b42 0x282a0f6c58d0c2e) (w 0x17944e1855b06e2 0x18cc169828d03e2 0x1c745bf853303da 0x139430b85a10de2)) (q (w 0x7b62c6870f07e6 0x16341468227148d 0x7b412a86e30c2e 0x24820f6c0ab1242) (w 0x7b60b281ed114a 0x89e2c683f30e1d 0x1d842728bbd0621 0x24840b2875d044e))) (q (q (w 0x1b845d641ed83da 0x171415d8bc0844f 0x145c2248b2a8623 0x16944118a4108a6) (w 0x2edc37f86f10b8a 0xabc39482568e03 0x1c042ca83cd0e72 0x272a157c1ed0156)) (q (w 0x114c53f85170892 0x17142d288231482 0x7b42ca8bb7055e 0x1c7418887da855f) (w 0x2edc0558701055e 0xac442c42af83da 0x11244108a8b0eea 0x290422982950862)))) (q (q (q (w 0x1ebc2e285a504ce 0xabc38a87bd0dda 0x2ac0f68165176e 0xac60e48a04855f) (w 0x33a229c3a10df1 0x165427381791322 0x1d5442087390b5a 0xabc23480ab0dfe)) (q (w 0x33e0f68841079a 0x2be237cc35f12d1 0x281423483cd08a6 0x82456382390392) (w 0x7b425a8787018a 0x1ba415780a3015e 0xab413340cf819e 0x2ec43ba40cf819e))) (q (q (w 0x290414a84311042 0x1ef42e2860704ce 0x33e0f68165019e 0x89a133c1ed1152) (w 0x13a438142278156 0xc44009814b029e 0x18142c683cd044e 0x2dc2113c0cf04ce)) (q (w 0x171438a858d0576 0x89c3de86ed0c0a 0x33c05581ed02ca 0x213c0f68ae2819f) (w 0x33e06781650e0e 0x7b621e83a907a1 0x258a113c3ab15dd 0x99e50c84770832)))))))) (q (q (q (q (q (q (q (w 0x26a2157c399161d 0x14645ae42bb8cca 0xc462f285e70b92 0x253a229c5931445) (w 0x284c42644e98762 0x24441ae850e8b93 0x18dc35e88191656 0x279c2f680af0146)) (q (w 0x12fc3f0822d0dd2 0x1bcc26c848b158e 0x2ac37a8a2714fe 0x214c2ff4605944e) (w 0x1654587845d1062 0x1c061568a5113ce 0x2dba389c38715b9 0x245408589eb0b52))) (q (q (w 0x279c2ca8831055a 0x1c2c27483408e53 0x2944394814d029e 0x18144f38595055a) (w 0x53c44784d489d3 0x29042e480130296 0xf342d2852f0b8a 0x2e7226ac4e90b2a)) (q (w 0xc42274c51109c2 0x1bfa2e4c595025a 0x1ca614686058156 0x1ce439485c90c09) (w 0x1c0638187008c0b 0x27ac22e80ab1655 0x20c41568a51122a 0x1f864f38a270b2a)))) (q (q (q (w 0x1f84370c0ab0dc1 0x11744f547e1944e 0x9f43838a5b0352 0xab452882870516) (w 0x21062ca89e71062 0x42e14582a10215 0x8741e4800b13e5 0xa343818310909b)) (q (w 0xc462ca89c1025a 0x2b4a429c5951495 0x216650489b50b8e 0x2c0438184310565) (w 0xace4ce859f0b8a 0x9241598b430e95 0xa8c5da42b38eaa 0x2ac371813b16fe))) (q (q (w 0x2296381859504ae 0xdcc40c83991395 0xb162ca82c5090e 0x9f448a89d91679) (w 0x121e2248a4084fb 0x2c3c490c1351675 0x179c28b88490b8e 0x24545b9494f850e)) (q (w 0x214c05586f092c7 0x16541e68b850b02 0xa342e449918ec2 0x264612889908b93) (w 0x29124cec2ad14a1 0x5dc26742ab8556 0x22342c585b109ce 0x2c0048489043a))))) (q (q (q (q (w 0xf2416e82f50936 0x171c1d88a070a0a 0x2e0d285950672 0x156210ec5951395) (w 0x2c10e85170732 0x21342c5400b8402 0x16542e383b1140e 0xa5c4ff84c8909b)) (q (w 0x265456380a30156 0x5540a983c905ba 0x281c1358581044a 0x213410e85170bce) (w 0x2c29984910b62 0x70c0d283cd0412 0x1ba42f6859512c6 0x48440d400b845a))) (q (q (w 0x634478881e8243 0x1b341ce8a3f00ee 0xaa45da86e50242 0x258c10080c5026a) (w 0x2ac379421d8b2a 0x2c09a82a9176a 0x2e2ca8963043a 0x1654055881d14e1)) (q (w 0x92c0058757044b 0x13264aa8b3a8017 0x4d4164828d0dc1 0xaaa2d8cac7052a) (w 0x2ac37342ab8a82 0x1b86128876e8a83 0x7a4055813b0dfd 0xe84556879e909b)))) (q (q (q (w 0x2b1c14a83c90af6 0x2c5a3cfc0c50b2a 0x31449288ab052a 0x18cc2bf822892ab) (w 0x13ac2888a09039e 0x17942c088168453 0x9fa162c595058a 0x10c41ea428f851e)) (q (w 0x198a319c0c512aa 0x8cc4084955852e 0x238c47a88ff100a 0x13643a383cd0eaa) (w 0x26a610f80ce932b 0x26564ca89b58e96 0x195406d838b0cc1 0x244458883a90a4a))) (q (q (w 0x238c17f88ff100a 0xf3439f874d0eaa 0x1d1c4da848b09b2 0x24463a48701132a) (w 0x2f424cac1cd10a1 0x1824371833f0152 0x1c0448887550e76 0x1c0647e873a8c13)) (q (w 0x18263a389110c12 0x10961c5842508f1 0x9f23cfc2dd0f3d 0xb7456984d70e26) (w 0x13a41e48b8d0e96 0x16042e3828b050e 0x14442ca8a09039e 0x13a6304827d8e06)))))) (q (q (q (q (q (w 0x15fc145828715d9 0x18262888a09039e 0xa342fd85a50de9 0x1c4e1438b488bf7) (w 0x5a649f81690205 0x1fea217c669085d 0x744295466992de 0x158440888fd8be2)) (q (w 0x244630f84e89023 0x2c441ea493f88d2 0x26d640282ff0aca 0xcd23f0c61f0fc1) (w 0xb0434449c18716 0x26d42b083a90cae 0x297a32bc96f100a 0x31c3ea49b58c3e))) (q (q (w 0xc8c01082ea818f 0x25c426a40218652 0x16cc1fc85ed0ba6 0x18e226ac469079a) (w 0xf523eac0af0146 0x1d9a4e1c477063a 0x2b044e149e784a2 0x7c0508631084a)) (q (w 0x203412881a69387 0x279c4e18643044e 0x59406f801f0dae 0x69e062822d0dd2) (w 0x1954330802516e9 0xbec502817500a6 0xfc11686e905fe 0xb240ff86c682eb)))) (q (q (q (w 0x1c4c156860b144e 0x69c08f8123024e 0x1be20d3c93f09aa 0x11dc23a8a190752) (w 0x135633483d507a2 0x7d414a89710591 0x3f43b780e7158e 0x1bfc1468251025a)) (q (w 0x10e43fd87391386 0x37c36b801f09aa 0x1ba449f85d3018a 0x181207ec1a7045a) (w 0xea40ba41f592e2 0x89c1ea83d10392 0x69c41086691512 0x187c0db4175818a))) (q (q (w 0x1b841468ac7052a 0x10e439c86ff0dba 0x47c091812702ea 0x69c49f859501fa) (w 0x5d650c865681fb 0x3f449f87e115cd 0x174c32b81f4834f 0x69c50c8a6b01fa)) (q (w 0x1d6407e8174836f 0x5d60d381b70ede 0x1df40d3c24b127d 0x5d60ba80cf01fa) (w 0x174c45087e11641 0x10e421880fd127e 0x2040f1417582ea 0x9440ba40818a72))))) (q (q (q (q (w 0x25940f44175927e 0x236c35d8935105a 0x1b9c40e86cf1772 0x24fc2ca85d30e16) (w 0x49c091811f01fa 0x210207ec1a702ea 0x137407e41758fc2 0x5d63058174834f)) (q (w 0x1fc20dbc0ab0de9 0x69c3be87651176 0x5d606785b302ea 0x69e1a983510951) (w 0x5d60ba8251127d 0x33a0f4c7dd01f9 0xb6c25441f584a2 0x64569800f002a))) (q (q (w 0x155440c8a6906ea 0x1654100861f136a 0x135c2d983f90a22 0x24fc23483cd03d2) (w 0x91c06740fd81fa 0x3f649f817501fa 0x95a0bac4dd0fe1 0x14e450541e98b66)) (q (w 0x160440b847b0ab6 0x2c3a1a9c1f111e2 0x77c2ad847b8726 0x171c47883530592) (w 0xa3c143884903e2 0x1c0c30f84e903d2 0x187413e85b309e2 0x229439d41e99222)))) (q (q (q (w 0x914488861d0b66 0x4cc24141e983d2 0xa3e05f868084fb 0x26421a9c3b1116d) (w 0x3f430f81e90b66 0x14143cf896089ab 0x1ca442644e99046 0x2b1c14a84e90e72)) (q (w 0xaac11244e98b2a 0x16545b5824b12c6 0x202112c4e91642 0xa544b1800b02da) (w 0x31456385b10472 0x8042d985950412 0x92c2644081843e 0x87c07e85b30016))) (q (q (w 0x2e0408b6b0102 0xbfc12586330ef5 0x2e00582250fce 0x872040c72d0c65) (w 0x94438340fd84a2 0x1f740f4800b01fa 0x7a43ee800b164e 0x26f2005c61f09aa)) (q (w 0xc1c1ea40fd80a6 0xeac4a9421d8186 0xaae5398858844b 0x144430f8201136a) (w 0x17bc455430789da 0x1326062892511fe 0x2e0f483070015 0x17ea183c4311009))))))) (q (q (q (q (q (q (w 0x20dc41887650156 0x22ea26ac00b0b2a 0x92c3be44e98b66 0x9443b244e989d2) (w 0x7a426a87f109d2 0x7d4488400b8016 0x236426641e98016 0x33c00541f58996)) (q (w 0x7a430e894e8017 0x94400541e98016 0x7a63a8800b83d2 0xc4639d861f0621) (w 0xb1226ac6190ea1 0xb16005875107e6 0x1d1c15988970491 0x2ea418881e905fe))) (q (q (w 0xb14124c74b0016 0x926005824909aa 0x9240f48253019d 0x170c14b85f4819f) (w 0x132c0d081a883d3 0x15fc2e585cd135e 0x184c297891315c2 0x4e42414249854e)) (q (w 0xace20f85dc8273 0xb163bf824b0e99 0xc461d783ed07c1 0x1dc226ac531122d) (w 0x15cc1f044e98c52 0x13e427b8a8489e3 0x16c6057863089f3 0x1334265804b0301)))) (q (q (q (w 0x15dc2be82688bdf 0x182e40c87b88bf7 0xb8c26d848b1421 0x16ac3f185e10fda) (w 0x41453d8b410ada 0x182c0b287c910c2 0x2582305c4810b8e 0x1f0c3e082e309b6)) (q (w 0x1c3c5a0854d1072 0x171c2c685e10a0a 0x20e440c87ac8c33 0x16342f086190a9a) (w 0xbfc19446198b8e 0x15441487b309b6 0x174c40c870f0da6 0x18640b2858d070e))) (q (q (w 0x171c305858d0bc2 0x182e240813308fa 0x2a419482fb05c1 0x1543d8878f0142) (w 0x1bb436987891682 0xff40b2800b0f6a 0xf8a30cc3870b8e 0x1e3c4308105129a)) (q (w 0x2d0436987ad00aa 0x18641c385c71032 0x120409781330c16 0x2b4377465788fa) (w 0x78c00981a88cd3 0xf8c2d58af70626 0x151c334833d14f6 0x41408481070a9e))))) (q (q (q (q (w 0x4bc305861901de 0x11f424081330cae 0x171c2f085e5037a 0x41c4308668820f) (w 0x195c097860b0c32 0x41e23e84810266 0x104c08283e50cd1 0x195c083856d0ae6)) (q (w 0x4bc099860b0c32 0x41e240847d0b8e 0xca2084c83f0625 0x21aa099c0df13ba) (w 0x2f3c2d9812f10fa 0x17961258744837b 0x182e37780ab0ebd 0x16cc4354619837a))) (q (q (w 0xdb409a86190016 0x2d7c57b46198b8e 0x2124055875c8caf 0x1be62d387228cd3) (w 0x18641f686690dd9 0x6f608385c7037a 0xa2e28c828b0bcd 0x186443080ef0352)) (q (w 0x52c1528a7c8cd3 0x18640698669029a 0xfac32b82428c33 0x15cc2b682b501a6) (w 0x76c57446578aea 0x21aa334c2b50486 0x104c32b8669020a 0xcf42b685730aea)))) (q (q (q (w 0x6f41dd85b30b8e 0x34c1fb41058c32 0x2cda32bc3bb0b66 0x1d141f583130a9a) (w 0x120c08d823d00fa 0x161c2c481350496 0xad40b2833d0cd2 0x186408286570bc2)) (q (w 0x4162e38107037a 0x59408285af0bc9 0x53c2c54105837a 0x12c121423d829a) (w 0x1dc3d38b82856b 0xe0c4328a7c8b0f 0x11418985870086 0xa94069811b07d6))) (q (q (w 0xed42d7833d01de 0x111c310848310c2 0xe0c08287308707 0x1884223810707e2) (w 0x5943af4105826a 0x2c3a141078eba 0x1b4a1f8c1650707 0x594354458780aa)) (q (w 0x3400987190016 0xfc43a24589802e 0x41608285e48c33 0xfc232bc24d1791) (w 0x41608286570496 0xfc6521800b0cad 0x1d1232bc44d1619 0x92c1f8874315a2)))))) (q (q (q (q (q (w 0x19a61bd81e287e3 0x1d12387c2e312c1 0x92c1f8871382ca 0x91445383f08e53) (w 0x195c0598a5a8ee3 0x1e6c09d810306b2 0x4141228771051a 0x1cea082c72907e2)) (q (w 0x1d0a1f8c24b048a 0x5418946578e26 0x11341ca471386e2 0x13c62b684f0872b) (w 0x2a42394c3dd0629 0xf3a29dc53b0616 0x37a3b8c84316ae 0x12c4d1479b803e))) (q (q (w 0xe4260479f8d2a 0xde34780df006e 0xb9c190897d01bd 0x137c2458037093e) (w 0x1ddc0b287748d1f 0x1f8e22581bc8fc3 0x20160b2800b0f5d 0x41e3af800b020d)) (q (w 0x8f2229c51108a5 0xf3a11ec3af0b2a 0xd1a40cc3a907fe 0x171411e43478696) (w 0x208e41a8440847b 0x20a60a7814915e1 0x27da119c23311fd 0x169c11e48359402)))) (q (q (q (w 0x164c28884b0847b 0x214241bc14f0292 0xc0c261483986ca 0xdc4189484182e2) (w 0x53c0a488e69093 0x3412586a4829f 0xf52426c013002e 0x954381486185f6)) (q (w 0x37423c48658e62 0x228620b89de90d7 0x23e2263c44f098d 0x22961f08849026a) (w 0x18dc1d4843d1755 0x2cc05580a3085a 0x223234bc697015e 0x4d452e48b796ee))) (q (q (w 0x169c45248bb8c2a 0x242a452c615089e 0x2cc35448d981a6 0x23e62cc83c891cf) (w 0xf22488c2d905aa 0x2a4248bc2d905aa 0x15fc2e585cd02ce 0x1844520852f09ce)) (q (w 0x84e10980de82cf 0x1736314839d15bd 0x13842478b5909a1 0x18be051862e926b) (w 0x89e4728b67044d 0x11e23f5c7eb077d 0x1352472c38b0846 0xddc04644d58616))))) (q (q (q (q (w 0x20021bbc137012a 0x344356493f9152 0x5843aa494d819a 0x123c55d8754929f) (w 0x1ab24a9c4d702ea 0x254e4a9875502c2 0x25963b7815f0ea9 0x155a4c8c2030ea9)) (q (w 0x1b741cb89939326 0x26f60558964935f 0x21be3de859910dd 0x2a0a4dec9bd0dfd) (w 0xe241c583fd012e 0x1c9c356805100a6 0xc2c18783270646 0x1fec2d583eb05f2))) (q (q (w 0x270e01882dd0f52 0x264c30081e11135 0x13c1c387550406 0x1b7417c83270646) (w 0x1d020f0c7db1302 0x1dbc104887f01b2 0x1fec029875502be 0x1d063f881510f52)) (q (w 0x1acc344850d1141 0x28c05782710c62 0xe2c181896510fe 0x1d0419583270712) (w 0x7841f585af0f0e 0x1ea43fd8803137a 0x129c16e849302a2 0x1f6c17689c30fe2)))) (q (q (q (w 0x1ef41d7886f07da 0x57c43f876e83c3 0x17a43c3826b0eaa 0xbe41f585770b5e) (w 0xb742cc8151064e 0x7843de83af094e 0x7ac33483ea8e83 0x26dc2bb8ad300f6)) (q (w 0x294c14a816d170e 0x9ac1e582390dfe 0x82443f80d90156 0x1ee2cc83af0e72) (w 0x70c0b983fd1651 0xdec30084c30e4e 0xe2c10185570a46 0xbe419183870712))) (q (q (w 0x1fec3c385af07d6 0x1d543f882dd0f52 0x57c0ae876f00f6 0x7843a080510eaa) (w 0x260436e84a702a2 0x1f6c17689c305ba 0x1ef41d7886f07da 0x5ce1bf89ae80f7)) (q (w 0x129c0b9845b0e4d 0x1ec3ed82dd1302 0x21bc3de82ed07da 0x1ccc10d823e80f7) (w 0x16ac48484cb115a 0x27e2c1809e82e7 0xc2c39383b901d6 0x2ac37f817307b2)))))))))) (q (q (q (q (q (w 0x1d540af815d0ede 0xbb403d817512a6 0x24fc2cc83af0946 0x37a03dc7bd10de) (w 0x16c2075c0510076 0x1ec4bc41738146 0x25e203dc7bd0b32 0x1ef42cc807b094a)) (q (w 0x1ec4a7894c80f7 0x16ac18588ea80f7 0xebc2b6884483c3 0x1bfa0f5c3af078a) (w 0x10c40dc81010aa2 0xd5c1f2816b1006 0xbd42b6859d0b2a 0xebc0f587db078a))) (q (q (w 0x2e8458a41b98062 0x25340dc41eb8fe2 0x4c404a41b98062 0xbe4193804f1322) (w 0x25210dc9810dba 0x1342087c08f021e 0x80c087818b030e 0x1fc42d5821b07d6)) (q (w 0x2604244848b0dba 0xb741d78151093e 0xd5c1a8894d0fb6 0x6e41f6877305ea) (w 0x1f9a0c3c0310fce 0x61c3aa418b83d6 0x61e3de893f00f6 0x142a0dcc7bd0786)))) (q (q (q (w 0x278409941eb882e 0x11d210dc31b062e 0x11d211fc98f0802 0x8c426041eb83d6) (w 0x15ac190831701be 0x7ac36f840908f2 0x1c31c8689047e 0x1b820f5c9f50c62)) (q (w 0xb9c0f582318146 0x1c1401b818b09fe 0x1ea43fd84b50916 0xfb43ed83cd02a2) (w 0x1d543b987e70372 0x1e1c3de893f00f6 0x1b8201bc6b5164a 0x2cb20c5c2390412))) (q (q (w 0x175423c41eb847e 0x1a2434583890ad6 0x8bc003850b03d6 0x2ccc0c580bd0f56) (w 0x1ad432c87a90ff6 0x14406080de8317 0x200c2eb887e847f 0x25e42ce85950ede)) (q (w 0x127424f832108f2 0x7241188a048637 0xc6c2b3848b0472 0x8fc3d4879b01be) (w 0x25401681ba8463 0x61454985490377 0x2aec16489a10312 0x21c27382010dba))))) (q (q (w 0x72c0e2863d00be 0x9ac33a87ab025a 0x2ac43f80af0dfe 0x36427e86e1043e) (w 0x1fec244848b0fe2 0x8c411782950f52 0x17e0a887e70ee6 0xb9c31b80370315)) (q (w 0x17c24e849f09fe 0x5443d48231017a 0x8fc1f687db079a 0x1dcc0dc8b250f0e) (w 0x1f9c3de8755030e 0x2fc93f00f6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,170161456337575601869779096912309474443270),(3,1805979735667294212),(5,139102516093015),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,97926828761958442332684358),(20,7674638256168252850309),(27,8194722418401082621795164102164512),(33,113260906021007),(38,7305658333200229924999),(47,628938525807770510027812864032),(52,56826228920444708117856310),(54,108313439338637),(61,9371977431967694045268),(64,5192928277474739096609399801045044),(65,633893310382804281550519402646),(78,125908578640082),(79,1130518965526904979),(95,1842020080779714564),(99,14647106643980540108804),(100,423386197420032007),(101,115461003124883),(103,1139536064345866327),(109,3837359668177857462295),(117,2617507847),(126,57181383213061),(128,122608164249740),(130,16980385975),(131,1139528365549494324),(132,609136020754362200886062203079),(133,1148557009710719138),(135,8228184702363708260488),(144,1946337297),(146,68725986533393),(153,609133602644441471966393925640),(156,9445746397715199402129),(159,262474119626695511910847709250),(160,218259904036963),(161,38388006882171852031696951),(162,213861857525859),(163,1121518367436087446),(167,1099005867796832419),(171,1315079681447600132),(172,1315106069726666756),(178,16979255381),(179,9408879932815751585954),(180,604183655802143359661023428765),(181,1026919682631049348),(185,218257487732742),(186,1144040757646008425),(192,819750800968704134),(193,1035927981531652230),(195,9371914371677306208340),(198,8597119579990615269518),(204,1806001728584532012),(208,77380034150470326601253037),(211,9003056068993060839629),(212,102266259734690),(215,468429893160902701),(219,126454307012661),(220,9371918885172538228820),(221,564563528698373956861389054088),(222,77380587521269540861190228),(227,468430989786751023),(229,30239925592079),(231,140754468774076),(235,66527433515093),(240,8523409190731657134287),(244,69825297080375),(245,66463935333111817612748312224079282194),(246,69825095983126),(249,7674633752568625479816),(250,74357719601440902302318798),(259,58829375463477),(264,14905230450026009223186),(265,207994783005536661040665788422),(266,118209647976595),(269,609131486839312320218847027232),(270,56631157776391),(274,6308945939),(275,262474119515960996575675080723),(276,9445872513350589259944),(281,3800452665382124576807),(286,1148557007630540963),(287,3691249671),(292,9408947490659056935074),(295,65894058146399393546289284),(304,77380587633871624294744226),(306,1639378441399468108),(307,980486898419940586668159139869),(308,9224227824150620029085),(311,68725651234845),(316,103915996954786),(318,1153045214564843665),(319,9445872475962495828130),(320,1139514621251829917),(325,17181941933),(327,1463717712080592900),(334,1148553159809187997),(336,140200551743650),(341,5192923327529889708904344509087913),(343,1013429776953229480),(344,30830043654138991824912388),(345,563017030140862524),(346,74356280566225577106915463),(347,1153052360450637933),(349,33551602663459632861003820),(352,572024229798355023),(354,876598),(357,80273342496835),(358,32039855016569794759639046),(359,4685950429615350276181),(360,32039670540121858879045636),(361,16980222109),(362,887298196832829572),(363,896305396087570564),(364,950348591616016516),(365,124804368744580),(368,144297005587169337887797071298041693143044),(372,633897237842002364171157274676),(373,11953940565911115702276),(377,116561924366468),(378,125358017388676),(379,125358554259588),(387,122602459422802),(388,98531291680774055686422596),(392,9076811516241478590662),(393,126457663250566),(394,126458200121478),(397,23203736112690071126848645236041387942512460824585),(410,15053020595190753755202),(413,262470492037476332792855969796),(415,572013784035156023),(416,119860593524899),(419,57180846399558),(422,7181320242),(425,140202431127709),(436,38387453479846891496267846),(438,139104999973045),(439,563003285842878496),(441,1153045214162182304),(443,7637744766371566289032),(449,1139503072822354004),(456,262472305868950137102397882384),(458,77379554463065167384281233),(463,68723436593188),(470,14351972260597132320786),(473,117110270566547),(481,14497259716),(483,1013428127954239645),(485,34088551882774),(489,15089828512196742103095),(491,1026919676791791668),(497,999917878962077846),(500,126456656355462),(504,1499188),(506,1071984268623085677),(513,441403896880578610),(514,2150173130585244568318257590927387),(518,4612109407376003186714),(519,628941247698974383220416757902),(524,572010485097168925),(530,53331481591837),(532,980486293956976729561779175490),(535,2515281262251981731506388558430236),(545,17614218290707897049534109230584750124),(553,139103724937380),(563,563017029805252677),(573,1013429776953213096),(575,68726724984891),(578,118211795779765),(579,9445881521098727366875),(582,544992186539229222),(584,15436906723),(587,37782953708079925550268453),(588,18112131092258351762118115267283402758),(598,1062977070777794724),(601,247607957346947703477347958790),(607,468430992672546863),(610,120409141018781),(611,9408947486809692741782),(612,4685941425714160517175),(615,1071984270166769830),(617,123315119627687931564097602),(618,9076843046387612049615),(628,123709957996701),(632,1103503968993730758),(633,69825901322327),(636,66527634972742),(637,32947139568993738032529436),(638,468427692728123400),(639,3837377684776531107872),(640,51682885673015),(641,68726724976693),(645,1639378441399271468),(646,1639370194458083372),(647,1648386740299874350),(655,9335097462319832539309),(656,1135037413527748780),(660,1648386740300070990),(661,1648378493358686254),(662,8560320698775009263749),(669,9408884439714182652111),(670,9445872504002324308144),(672,100066027552821),(673,1144045712428351662),(677,9445809440961949302944),(680,68725987065885),(689,563000534983155748),(707,116557896908809),(708,139102583545977),(731,1121530463204942039),(740,1153060607123275933),(742,15101264017),(744,1144052860663316666),(753,9445872502351714459810),(754,14362796118),(755,140754468831420),(757,15033172022),(759,609138438975003871658447847592),(765,1112493574183149725),(767,1153061708313116862),(769,77078245480477032680317118),(770,9445877019147158667317),(772,9445872510601004884136),(773,117659825045590),(775,140204444541154),(780,139102583586937),(781,391851654179504150),(787,1153052362061488304),(789,1751936540138848260),(790,8191210140627708854419),(791,1769950940997140484),(792,1787965337157812228),(793,77380660763244850986926135),(794,1751958533056086060),(795,1823994134176776196),(796,1842008532686258180),(797,3984965149814021595204),(800,3252501),(801,25389877416327517323706372),(802,3318037),(805,3318049),(807,3219749),(808,3252517),(809,1842000837849948164),(811,139102583947432),(813,1769972931565568044),(814,14352044320389790793794),(815,1783483730447679532),(816,14499618272979467206722),(817,1819512527466643500),(818,1842030525603495980),(821,32038784983802034472189980),(822,69825297096763),(823,3350845),(824,3187007),(825,3910993502292410744876),(828,3350847),(829,14647106646730057334788),(830,14315123807345938309124),(831,3252549),(834,14942340130748496445506),(835,14647120165776485146642),(836,14610298737421724516418),(837,14757800630218742456338),(838,15052948535398095282194),(839,20106662774525307066252277201986912284),(840,436895898468458528),(841,17114300561),(842,140203236565190),(843,1002769818758124531896023531573),(844,3318111),(846,20605184100368234344513846969725632540),(847,80273342496875),(850,92368775725188),(851,1026900988382969956),(852,954843394345042004),(853,1134987379439861884),(854,1143994578694602878),(855,963850593599782998),(861,819735405523927094),(864,1035908187637710950),(865,1008886589873487968),(866,810728206269186100),(868,657604719426961424),(872,1117012568181407864),(875,47832446869511),(880,139649319157812),(884,1491011),(885,8560329705973257527462),(892,140204511600855),(896,11274731572),(898,544994935452770340),(900,9187514495383337353363),(902,571993285661066193087746924678),(903,486445941273698389),(904,70126220951341721758015622),(905,1035947775090065607),(907,468429892288651341),(909,68725181653069),(911,123314344747336099095494722),(912,125355265302633),(913,140204511772897),(916,1035947224662728838),(917,9445804950009323200717),(918,1035926876180766772),(919,17114603665),(923,114905944997896),(935,32040297616812779986280454),(941,38387158331941711203450884),(948,67102983902946036691419280),(952,574473999819390250738065793106),(953,1144039658134380649),(960,563017029469773901),(965,1026920778719633462),(967,1026937271394050132),(968,1026919679208005684),(970,1135032458745421929),(972,5839044627),(973,2147663877),(974,9187514498681872752846),(975,140203236565127),(977,1116972980930379896),(979,102266460979345),(981,1787965339640979460),(987,8560329651539981877303),(995,554003234286264358),(1002,224854557499398),(1006,126459139006569),(1008,1139528367697477686),(1009,9445872500154771120212),(1013,3837377681477190844452),(1018,123616465476733269268643844),(1020,572025878461669447),(1022,572025877991931983),(1026,1139533859148005463),(1027,463924093772251215),(1028,69827377741886),(1029,51682885672982),(1030,6912925715),(1031,9445881510652762488994),(1032,13503588675189469765710),(1033,1153058409375523029),(1034,1071984270166614182),(1035,139102718173394),(1036,51133398310982),(1037,2147663889),(1038,1139514621787815964),(1039,1013432525396541492),(1040,51682885484599),(1041,262472306053458114634320543810),(1042,65288635762665729982890036),(1043,1067452076055625780),(1044,1062977070777933987),(1045,138549270642784),(1046,12819202210),(1047,495453140528439366),(1048,140204713083068),(1049,136350247354464),(1050,468430992672677956),(1051,139103590449315),(1052,2150170653798176453410861072367660),(1053,9445854497302006997205),(1054,1148541614937538720),(1055,9076798002144061571207),(1056,495453140528062471),(1057,69827377872990),(1059,572017632124526614),(1060,126457864577158),(1061,69827377872958),(1062,1499299),(1063,139104663273524),(1064,262470492037476332793191841836),(1065,1153060609606721693),(1066,68725651497020),(1067,6493974569610265067601),(1068,9445872502353392418985),(1069,9445872480910432272541),(1070,140754468438125),(1071,69825498669118),(1072,51682885623830),(1073,314470321470415540720478142508),(1074,1335416),(1075,549700692219197857197966205078),(1076,563017030140600349),(1077,53332488617993),(1078,69827377725500),(1080,16711868629),(1081,136903694934229),(1082,274854729019115366590001463342),(1083,846771848440160389),(1084,34088551882790),(1085,9445881522749001547998),(1086,139102919516317),(1087,32989040255012),(1088,572010484829143110),(1089,55531511914578),(1090,1126021967331868829),(1091,495453140528382039),(1092,74357940935341591244529847),(1093,69827377856604),(1094,117661570228358),(1095,122609909424262),(1096,16711598134),(1097,16711860310),(1098,118209446625427),(1099,572010484829044791),(1100,1153052362061512877),(1101,7674638254518985408648),(1102,1116994974048518160),(1103,1148555905367113890),(1105,30240126844950),(1106,77077507516135194125549702),(1107,12080873557),(1108,17047691390),(1109,4058752127208035762198),(1111,77380550686333686760472748),(1112,846779545021554828),(1113,16711581748),(1114,563003285440069692),(1115,9445746393316548935814),(1116,16913473660),(1117,17114603728),(1118,11275468809),(1119,8032106581893267862889342724923406),(1120,2039893),(1121,436895898602676292),(1122,53332622934045),(1123,47834259308599),(1124,105009199374389),(1125,70126220757660545743331415),(1126,70126220757663846895992982),(1127,311992929939422362203222278210),(1128,34088551858209),(1129,2040020),(1130,2040023),(1131,62870636653085369849487502),(1132,549710363957796167558135783569),(1133,103364831715475),(1134,1148553160883421371),(1135,999899733328838798),(1136,999903581619470359),(1137,1144031964371361887),(1138,68725986926624),(1139,954843394345041973),(1140,936844940499099784),(1142,9076811514592278274246),(1143,103915527094429),(1144,1139538264174731440),(1145,4161200147),(1146,468430992404308006),(1147,8781695141208258961583),(1148,125908377288900),(1149,8781505959783715618961),(1150,110621398517228527652814911),(1151,56631157776406),(1152,103366643679389),(1153,33539064520742),(1154,56630687973398),(1155,127558852305022),(1156,1040457422433992870),(1157,549700692145365843807141281937),(1158,7674638256168252801159),(1159,495453140528439334),(1160,8449568141549845397636),(1161,140203236139170),(1162,139100905914530),(1163,9002970463761131946116),(1164,77380661402821425928437922),(1165,4501496501875354673202),(1166,53332421550148),(1167,1117015317564457080),(1168,16980385999),(1169,17114833111),(1170,47833453936695),(1171,1035953269560516713),(1172,8191210140627239051399),(1173,62870636594536924620849285),(1174,1144034165945630846),(1175,140204712902839),(1176,140200350449824),(1177,53199119357155448965939336),(1178,8523427195233286537380),(1179,89618654216292),(1180,16912310332),(1181,1153024870512328767),(1182,1026940575633997924),(1183,17046683768),(1184,563003834994483255),(1185,68725651243067),(1186,1117010915222388856),(1187,1153035865628205165),(1188,1153061704957296797),(1189,37480722203628425615786028),(1192,58830852235300),(1194,122106193731488467680346156),(1195,140200350449821),(1196,468430992672219143),(1197,563017029335531597),(1198,468430992672809039),(1199,9445881511203122577584),(1200,486445941273698372),(1201,1153060609203749026),(1203,468429892825489444),(1204,2515281262251981704483690610999300),(1205,9334935305786890158132),(1206,1153045214564819104),(1207,8523702366),(1208,17248010364),(1209,8275485590897981956027835883208736),(1210,1153061707843354814),(1211,53332421533776),(1212,134154848739524),(1213,572024229395554336),(1214,25389877416327517659250692),(1215,108312969494662),(1216,57181114761233),(1217,6980034627),(1218,98967322140813),(1219,134154848739397),(1220,936845489248206983),(1221,16711942240),(1222,140204511772894),(1223,14757823148216879308818),(1226,2251609936497372893390938084573223),(1227,69826370822199),(1228,1153061709118496958),(1229,9445881522748866920621),(1230,17181958351),(1231,932341890627543180),(1232,127008023109777),(1233,140203236565158),(1234,269902968788186869195566759980),(1235,269902968788186869195566759997),(1236,139103723774005),(1237,76471494859125663271723153),(1238,8560050449808729710601),(1240,981902380337037398),(1241,9408947493957323702462),(1242,1139540463667773609),(1244,1148553159809269922),(1245,140754603065566),(1247,140750240579729),(1248,123314344747334449559617602),(1250,1040455223477985427),(1251,108308875231240),(1252,69826371084375),(1253,9003038048546364965068),(1254,633902378211985201893505482950),(1255,122408425186410819356295234),(1256,119688342092277903713206338),(1257,1004420928631717972),(1258,9076838537839242788999),(1259,563003286044188704),(1260,12483698850),(1261,6510329873),(1265,4685932413567103328260),(1266,923341288442667153),(1268,936844940499099788),(1269,140754602934447),(1270,436893149622231072),(1271,2147663879),(1272,1099008066954502340),(1274,3837386691975785865248),(1276,468430992605569092),(1277,109406776229896),(1278,463901001544548359),(1279,17614360195764928077450771906454241284),(1281,131407076188294),(1282,30830043577577798159613956),(1284,140754468946149),(1287,468429892288561160),(1288,1067410293070250052),(1290,7010550965915685666961),(1291,1134999471584419925),(1292,53332622811168),(1293,77077581316607441821253789),(1294,126455112474729),(1295,139100905865244),(1296,9003056068993060610221),(1297,1099008066954502308),(1298,100616589467780),(1299,140204712829085),(1300,262471701406067351385574752260),(1301,2576128490155799620174094440783916),(1302,5839020087),(1303,131404458352765),(1304,1139538264443338916),(1305,77380587633871626777960580),(1306,67074706038837),(1307,1153061707239112879),(1308,274855635860932423614562992156),(1309,1013431976446263441),(1310,17614360195764928077432756408097587204),(1312,1153061709118496990),(1315,140754468831389),(1316,123709957996704),(1318,1134986279256858705),(1319,1153061708313141438),(1322,1139548704904274066),(1323,1153061707239252158),(1324,1130525566757953671),(1325,981897982156111924),(1328,1040457421158785193),(1329,14227767350),(1330,1148541614736162970),(1331,1153061706366836926),(1334,62871706577752443885592712),(1335,7563957791726800871560),(1338,609136020754362200886062203014),(1339,1135026966690889852),(1340,83016819294246),(1344,1648386740299874343),(1347,67),(1348,423386197419933718),(1349,981901280825409620),(1350,9445588753034396278929),(1351,47834460635158),(1354,1035947774888738918),(1355,1148545463832068262),(1356,14228357173),(1357,119990425964225068932710406),(1358,16980476061),(1359,572025878662783005),(1360,563017029805056045),(1361,130303739035805),(1362,2150173130585465956269840052797468),(1363,8560068465856640852101),(1364,563000534513369133),(1365,391858251249369095),(1367,69824827506767),(1368,10804756496),(1369,490949539357368390),(1370,2150158273189152981948456065581074),(1371,604184865318429938479120285828),(1372,572025879535558743),(1373,8560329705974398263431),(1374,71939646596776409890603142),(1375,136349106503689),(1376,119687567288493311217205314),(1377,138005085593796),(1378,224855832674310),(1379,47832917008437),(1380,1153049061915754607),(1381,77380624464302782478155950),(1382,116561924366501),(1383,1139536614974103716),(1384,139103322169557),(1385,1031444175731146949),(1386,9076870067985376362662),(1387,9076870068535266394247),(1388,5071211541165059883753948109504658),(1389,1148544911861424294),(1392,9445881521099197178046),(1394,51682885427238),(1397,10469425205),(1401,32038674276312695781498884),(1402,490925348289396781),(1404,391858251249393671),(1405,69827377856572),(1406,21104030009139818081447655068085469228),(1407,126457663250575),(1409,1099004218327802025),(1410,10805313564),(1411,2150190453584585946956089465880620),(1412,1148539962112884893),(1413,125907236135081),(1415,119860593524904),(1417,138550545711189),(1418,468430992873914404),(1420,6494042131851214160008),(1421,12282396724),(1422,1126021967331893405),(1423,118478567708927282362368006),(1425,17046683702),(1426,17047150718),(1431,9445881513402145546409),(1432,6936759492618826809501),(1433,1324114369768120326),(1434,9445588753035067408544),(1435,9076843046387410395302),(1436,1117016417612955768),(1439,1116971880478941217),(1440,139105000005857),(1442,32039855016569795229794310),(1443,70126220757662195010773079),(1445,57179973910561),(1446,8449563661043385049253),(1447,139104127279266),(1448,307042076550432525621565866028),(1449,57179973926929),(1450,609136625549358421578226147490),(1453,4649056922774018555943),(1456,1153045214162165920),(1457,120407261945996),(1458,38085775481295445602770983),(1460,837766848812695697),(1462,468427692258238472),(1468,117661570228367),(1469,9445579739237803376800),(1470,16711483446),(1472,619027450555899340452879679645),(1476,574473998380395573308752715798),(1477,1139548708260118696),(1479,1130507972356915350),(1480,8191340761509778399382),(1481,11275567189),(1482,1148544913941979311),(1483,77380403053821106177941624),(1484,125355600846953),(1485,116562259910788),(1487,1126021967331868859),(1489,125358352932996),(1490,1035926878462746676),(1491,1035927977974374454),(1495,9445777927860393476271),(1497,1153025970829385888),(1500,846764701413154949),(1501,8560329707623531487365),(1502,8560329651540653170743),(1505,109408386842632),(1506,64080005136009322824777812),(1509,16643981366),(1510,468418896635412488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508504,get4 s2508504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a428588bf03d5 0xe3c344807103ce 0x1acc333863f0712 0x36419440718d72) (w 0x127424f821b00e2 0xebc1e681510ff6 0x1c3d583ed0fb6 0x18dc01b87f10b56)) (q (w 0x1e1c11f805f11e6 0x1ef43b981b9164a 0x1ea449f807b0fce 0x62412881ba80e3) (w 0xe1c1c786dd0262 0x134417c80d90652 0x8d40b684e70402 0x1f6c03885670912))) (q (q (w 0xdc3f885ab07da 0x8fc02f88f30c6e 0x1dcc0dc8b250f0e 0x24fc03d87bd0eaa) (w 0x111450c40378f52 0x1a8c01b832d065e 0x1f6c1e687a90f56 0x1e1c3de81b907da)) (q (w 0x2bc3704037964a 0xc6a01bc755006e 0xdc11b80df0ace 0xfb43ed815100be) (w 0x61c3b987e70372 0x1e1c3de893f00f6 0xb40814037964a 0x4b443f816b04d6)))) (q (q (q (w 0x54437f86e104a2 0x2ac370402d8356 0x1ec3aa8037005a 0x2d6a01bcb250f0e) (w 0x35c11b8239005a 0x48c370820910fe 0x1f6c0a887fb006e 0x1ec3aa81b907da)) (q (w 0xb659287870f7a 0x21fa01bc48f0dd5 0x1fec563823916ca 0x2c4018209018a) (w 0x156a02fc76f02a2 0x94402f4071957a 0x1e1c01687cd0f7a 0xb63aa893f164a))) (q (q (w 0x27c202fc34505d5 0x1ee2c98453169a 0x11e2043c07503e5 0x157205ec41f0e36) (w 0x1a4a0b5c51309da 0xe5c52d418584d6 0x27a20c3c55b0c4e 0x14e452d80670736)) (q (w 0x154195418b8256 0x61e0c581868373 0x296a0c5c39b0a79 0x12020ddc3930732) (w 0x2ec41241c588a2 0x7ae181832683cf 0xb220f9c8b30ed5 0x118c14e421b91de))))) (q (q (q (q (w 0xa5c14c866a845f 0xa2429988ae8463 0x3a408c42e791de 0x23bc0c380770637) (w 0x1c1c1028131137e 0x61c09386cc830f 0x296a0c3c1230dca 0xe6c52d432d81d2)) (q (w 0xd1621c8808865f 0xdfe0f889150bc5 0x27c21dcc5ab09a9 0x104a1eccad30a26) (w 0x2b4c22d80ed013e 0xee41d788f9075e 0x2aec5dd86c5019a 0x2e94247873b09ae))) (q (q (w 0x16bc1f5409f8f22 0x144318440981a6 0x4cc222c0530827 0x144403d873a893b) (w 0x45a251cba50f22 0x2232252c0d3025a 0x1d5a253c6950f3e 0xbe45a944d5854a)) (q (w 0x14a63098a408a17 0x296a29ec95913f9 0x1b122a4c45b08c2 0x187c1bf4567819a) (w 0x16c6491876e86ff 0x2e022eac2051519 0x14642b78575105a 0xa0430f8a9d12c6)))) (q (q (q (w 0x146616f88c28503 0x1b921dcc4e10771 0xe242398421153a 0x174c3ac894b0876) (w 0x23f42fa45758a0a 0x17c41b383228bc7 0x1c7a300c43b0712 0x2c42af86010ca6)) (q (w 0x1d642ba849b0942 0x1d8c26f891d0ece 0x10741eb88b30ed6 0xcac23585f08943) (w 0x25a435b80510a56 0x2c42af86010cc2 0x1d9c3ac870f0936 0x1dac3b184df123a))) (q (q (w 0x10741eb85d31166 0x18f609588d88aeb 0x18fe21d838908e5 0x96c2ec8a391085) (w 0x19662dd880910da 0xfe2333c0591255 0x19a623481f30b66 0x19ae05882d1077d)) (q (w 0x11a42d9809f07f5 0x2ad233ac1f30cd2 0x150a04dc4070136 0x101e2ab855d0c26) (w 0xe1c1c789890d99 0x1b7e2d389b88d47 0x1cc09b80d10235 0x37c14a80550d9a)))))) (q (q (q (q (q (w 0x1b94321897d11e6 0x1d643518479084e 0x1b32351c431006a 0xc9c4c082f9009a) (w 0x1e6c02980250176 0x4dc48640538d46 0x1b341c384270dca 0x14c4ed847708ea)) (q (w 0x11a42d983fb0776 0x7cc33a86690402 0x4dc036897880a7 0x66c03a8087011e) (w 0x187c23b838712c6 0x42c4cd406d8b2a 0x1d630f85a70dbe 0x1cc08d82a912c5))) (q (q (w 0xfec2ca80d10262 0x7cc2d987070c3e 0x1d5a043c43108d2 0x1db4029c24b00a6) (w 0x21e3348057010e 0x2602029c05700a5 0x15401a87590426 0x1b341fd83bb024a)) (q (w 0x11a40f985b300a6 0x216451940538cea 0x4744bc853914aa 0x172403e82a903c6) (w 0x276c218896301a2 0x80400480110e0e 0x1b203ec5950c3e 0x1f43668057010e)))) (q (q (q (w 0xfec33482010e0e 0x16cc23480530eda 0xab4494405383e6 0x49c366846301a2) (w 0x213c4b1406d823e 0x1084213876d0c3e 0x2f0c1f3407d8e0e 0xf141e1856d05ba)) (q (w 0x14243b14087875e 0xf9e227883c811f 0x1cea1fdc0d10acd 0x13c08785678406) (w 0x260436683fb010e 0xb741a8835705de 0x152404f87610786 0x21e459876b08a2))) (q (q (w 0xbc09885670129 0x260417a86cd0056 0xbe4191838705ba 0xb741e2859909e2) (w 0x21c3b0809f075e 0x1962087c8b30ed6 0x26522b3c4750246 0x212c11b823b041a)) (q (w 0x19a62b384351456 0x17ca087c10f0785 0x28ec3664675897e 0xc9c1918055070e) (w 0xf0c27882dd05f2 0x27c1d7810f078a 0x43e04388b30ed6 0xf941e182ef07f5))))) (q (q (q (q (w 0x43c1e280870ada 0x19b414d4087875e 0x16ec2fa884303a2 0x2d82087c6850cee) (w 0x109c2b346778c52 0x1a8e4428a5a8d0b 0xca370c62908f9 0x1944cf403382b6)) (q (w 0x46c07389d9105a 0x1e409583df022a 0x139c55388cc822b 0x104c344415b82f2) (w 0x48c050841901be 0xe2c1c486670dca 0x743b38759070e 0x11dc24e89d08827))) (q (q (w 0x127609180a1084a 0x1845b1837714b5 0x4c4209849d0dca 0xebc3b3875903fe) (w 0xfec02c83df0176 0x1dac1f68761013e 0x206a1efc08707de 0xf7c39d4413824e)) (q (w 0x1d8405d84130d9a 0xcb21efc08707da 0xcb608d811700f2 0x20b403282890205) (w 0x47c09186e5065a 0x23cc26a449d8e0e 0x190c372832d052a 0x37c02883bb0eb2)))) (q (q (q (w 0x104c366849d0f36 0x21c1f6876107be 0x104c36686e50256 0x135604383ed0ec2) (w 0x18c4375c9d104cd 0x14426a80a1084a 0x1b3424e879b01be 0x1d843b387590826)) (q (w 0x13561ef808707da 0x3b610c80ed1129 0x3b4362815b0e75 0x12343b2830b14b6) (w 0xca4193840900be 0xd4075803d0eae 0x274433f86310f56 0xeec38387670eb2))) (q (q (w 0x13f404c83df075e 0x1d8426a80d701b2 0xfbc3b5809f07da 0x271c4bc40ed810e) (w 0x1db43188595007a 0x1d9c3ac868504ce 0x1dac1f68761013e 0x2db20adc08707de)) (q (w 0x3b431886cd007a 0x1d64054815b13a2 0x36427e80990ece 0xfb43b084d501ae) (w 0x21c1f7876b013e 0xca401e821281db 0x1a2210cc38f1302 0xcb41c4829510be))))))) (q (q (q (q (q (q (w 0x2e419486410256 0x1d9c3ac8001007a 0xcb6372809901b2 0xfac2bb81150d45) (w 0xcb4109832705f2 0x3b437282190d9a 0x135406c80d709fa 0xeec383875907be)) (q (w 0xfb43b0809f075e 0x3b604383ef0ed6 0x1d94176868f0ec5 0xfac2b685ab12f2) (w 0x8c195832705f2 0xeec3ac897d0426 0xfbc3b5809f075e 0x36405d80ed010e))) (q (q (w 0x2a8c1ad411581ae 0x4ac31e838705ba 0xf43ab8329064e 0x1c1c06c81150182) (w 0x21c1f7876b013e 0x45607686e500ce 0xa5c2cc808f0cc5 0x20242ed875712f2)) (q (w 0x70c31e82ef0b76 0x23bc14486c50eda 0x40c072826b051a 0x190408f89d101f6) (w 0x14405c80df0c8a 0x1d6401a80030002 0xd0c1dd87070ece 0x19c04383ed0ec2)))) (q (q (q (w 0x608a80ed0dca 0x1e9c03b839b0121 0x3ec08180e711de 0x19c38380df023e) (w 0x1b1401981a88007 0x2341a8807300ee 0x3ec0738b69012a 0x25c03387070256)) (q (w 0x7c321873b0067 0x4540008003009e 0x3b41dd87590dca 0x222c108891a8003) (w 0x25e2001c5bb04de 0xbac001876d0b2a 0xca4193846b05ba 0x56c3d5803d139e))) (q (q (w 0x1a1c318805101be 0x2a420c86eb0cfe 0x1d6400081230142 0x27c1dd83cd0ece) (w 0xfbc3b583ed0ec2 0x60768343010e 0x4cc2b689871301 0x1b340938055071e)) (q (w 0x1d8404f83af0002 0x21c1f7876b07da 0x202403e869c8003 0x1d6414a82a310be) (w 0x27a447740038ece 0x1c1c0338101011f 0x63c0c540978262 0x1db4474861f04ae))))) (q (q (q (q (w 0x4c4102842700fa 0x286039809080fb 0x1f405cc0970dc9 0x17840ee8b8e80fb) (w 0x187c28b89630ab2 0x1a1405c40ed8b2a 0x81400180ed0eda 0xeec383876700fa)) (q (w 0x10c41ed89db0d9a 0x42a4834307de 0xfb43b08389070e 0xb4c3724003810e) (w 0x11d42b381230eda 0xfb43b087670006 0x42a48431010e 0x25e1cd80968007))) (q (q (w 0x7bc3d388ef1161 0x48c04b86e48173 0x1b342a4800308ee 0x1d84000843113b6) (w 0x1cea000c08707da 0x1dc362808d00b2 0x40c07d88ef01ca 0xfb41f340038e0e)) (q (w 0xa043c0010ede 0x1dbc03687070172 0x47c04387610002 0x1841fd849c8007) (w 0x1d84231800300ce 0x43b7811f010e 0x49c36681230dca 0xe08f80870ec2)))) (q (q (q (w 0x1db42ca810b1061 0x1dbc2d38707084e 0x142a043c6e50002 0x11f409e86cd070e) (w 0x113c30a83110902 0x43b785a707da 0x25e204bc1f3013e 0x263204fc59905e2)) (q (w 0x3b6000876f0b4e 0x296c156861314ad 0x3b4000876f0b96 0x14e029873a81db) (w 0x12c0294047808e 0xebc41f804707d6 0x11e000876f0b4e 0x184c4dc851b165d))) (q (q (w 0x1dbc2d387070e76 0x184c4ba404b8002 0xcdc025831280a7 0x190c01986cc8097) (w 0x1e6c209804f0e76 0x1d643ab823f01be 0xfac20480bb01e6 0xeec07680470096)) (q (w 0x1dbc00185a7075e 0x118c04b87610002 0x1dbc04b8761010e 0x77c43d40338002) (w 0x181c2e285fd04c2 0xd5c17940478b2a 0x2bc317404b805e 0x90c0218112810f)))))) (q (q (q (q (q (w 0x1bba021c21701ce 0x48436640978156 0xde430140ed8156 0x151c23e4101911a) (w 0x166c510410b8a8a 0x56e56984a8822b 0x7763a281d70e85 0x1f220adc59902b5)) (q (w 0x18ea0efc7b902ca 0x106c20641f385c6 0x96c27d4211874a 0x15842ec85dd0427) (w 0x208457283d10392 0xc744354217818a 0x90e12887428433 0x24da130c13d0729))) (q (q (w 0xa8e26f826f89ba 0xbae2468a81105d 0x131a09cc39d0271 0x2ccc11c42ef8b4e) (w 0xd2455942f1846e 0x210a18ec3471116 0xd6e404832d83a2 0x2eea1cac6131339)) (q (w 0x12439443a589c6 0xf7e30f896287b7 0x1722114c58f0451 0x137c507440d8c3e) (w 0x9262d48248891b 0x84a24ec2a50949 0x13dc15d421389ea 0x1296095890a8577)))) (q (q (q (w 0x1ea263c61f0c11 0xb8c3f5407b8a22 0x2e609b80b889ab 0xc5227dc12b1789) (w 0x25bc0874315914a 0x142e26e87ee821f 0x11a43148b050905 0x3c16b86948a37)) (q (w 0x15164968019002a 0x155c26681d50bdd 0x18442e5848683ab 0x151e1288b12890f) (w 0x24f2214c6310851 0xe4c1cc854509be 0x135c29784871132 0x6760ce86110bda))) (q (q (w 0x60c1f482410bf9 0xac2e584490322 0xe641798009001e 0x2c2c0ae855d0726) (w 0x28743ee81f90a2a 0x184426b819b033a 0x2e645ca889e8057 0x14bc0b38a410bfe)) (q (w 0x60e30885ed0546 0x17fa0cdc4dd1529 0x18442f682a30542 0x75c1dd802b08ae) (w 0x17b415182a0833b 0x7e60eb83bb0056 0x14dc0d480ef14c9 0x60c0ce85350336))))) (q (q (q (q (w 0xac0fc89190af6 0x17b415184570776 0x11f2015c61103ae 0xe641e685b307ee) (w 0xeec22b802b0c22 0xd3409f856a8057 0x29840af8ab681df 0x2d1209fc48f0b36)) (q (w 0x1e043b88aaf087a 0x1dbc3b687590b76 0x5ec09f80b30ece 0x135c1d181650776) (w 0xd4004802b03ae 0x4fe3a68b448013 0x4fc20d843d0285 0x1ff42dd8781006a))) (q (q (w 0x5943a98a2d0746 0x2cc380413f8012 0x243aa8009027e 0x92c5cc40098056) (w 0x83c0588630827f 0x1a24077813f0f16 0x12d426f87df0f26 0x1ff42dd8781006a)) (q (w 0x135c1d18771087a 0x2e640bd81650f2a 0x240eb802b0ee6 0xcd421e85e28013) (w 0x50e562813f8d7e 0x1ff426f87df0f26 0x1e542dd87810746 0x12d40eb877302ca)))) (q (q (q (w 0x30c54741838056 0x60e0c1819b8602 0x6763a687110efd 0x1c0438886e90285) (w 0x135c1e6819d0166 0x1ff40eb848f096a 0x50e2dd87810746 0x37c08f86290901)) (q (w 0x314280831f0862 0x75c1d18143118e 0xfdc0cd81830012 0x50e2d983cd0776) (w 0xc6405880a50851 0x1c443c388c705f6 0x50c3fd87a90eaa 0x75c26b83a3079a))) (q (q (w 0x60c24780090056 0x134c09f40098336 0x242a38752814b 0xf4c052400982ca) (w 0x1fa42dd87810f2e 0x59428583a30ffa 0x75c26e800902ea 0x2cc5d2402b8056)) (q (w 0x28740158ba7048e 0x21fa004c1d70012 0xae1388afb0366 0x4fe2de83ff0bb9) (w 0x8da0a1c38b0d21 0x216a0bac25d04b6 0x19407f41838c42 0x66e154882d11de)))))))) (q (q (q (q (q (q (q (w 0x6762d3844f107d 0x1eca0fcc4eb0b6d 0x1fe2120c1650016 0xd84421424786ca) (w 0x187c155425d86c6 0x1f7426b8511136a 0x1d4a150ca1d0402 0x74426142a38706)) (q (w 0x17c19342ab8392 0x112c240405f8652 0x42608484f08633 0x22ca1a6c4ef0b6d) (w 0x49c36d438384a6 0xfa625d884687a7 0x1ffa1fbc8ff0eb5 0xb3a20dc8b90012))) (q (q (w 0x106c3ec84390fee 0xd7c20a8968859f 0x11dc4058475007a 0x1e943fb83cf1432) (w 0x2c420d87d90746 0x37c18f8a8e807b 0x10cc4b981d7017e 0x1fdc058803d086e)) (q (w 0x106c3ec83a30f4a 0x117453b403d8ffe 0x23bc29b89eb0c4e 0x1cd44df8205072a) (w 0x49c36d84d7055a 0x1f6401e81230dfa 0x184c3ff81d70836 0xf41678802807b)))) (q (q (q (w 0x2fe1258752807b 0xb3e2e5845d0bf9 0xf63a982550079 0x5fc267804503c5) (w 0x184c4af417f89c2 0x7cc5a88478863f 0xe8e26c896086bf 0x6fe0df83590a41)) (q (w 0x19d21acc43906b5 0x21521e7c48b10c6 0xe3c36688cf030a 0xf343ac87670716) (w 0x11d41b080010ede 0xe019800308f2 0x1dbc383846300e9 0x1db41dd884f0002))) (q (q (w 0x2f3419440038006 0x1adc35c8661088a 0x12d439640338a1e 0x616183848280eb) (w 0x4220fcc58f03f1 0xe2423b41098ae6 0x222c10985dc860f 0x166451142138b76)) (q (w 0xef61de865886c3 0xaea1c8c25d0721 0x105631f886d0cda 0x108c23983490bb1) (w 0x106e30f8b348693 0x1d6434487ab0cd1 0x159c21a8b1b0eae 0x159c21d80b10ece))))) (q (q (q (q (w 0x10a63ae841f0ece 0x48c2b4823111a1 0x1d5c3b380bd12b6 0x8c60da85bb1636) (w 0x1d5a219c24710e9 0x84221ecb1b177a 0xa64109885101ea 0x210c404847306c6)) (q (w 0x1d9c23a834903d2 0x107c44581b50eb2 0x2c6c3ab85bb0566 0x28ac07b80bc81eb) (w 0x1d643b382990426 0xacc20f888b036a 0x10d458d87570b76 0x10a207ac0f50876))) (q (q (w 0x1774000888b036a 0x222c3ae82310b76 0x1d8400085bb0bba 0x15a4468835e8423) (w 0x1e4426a88830366 0x2c6c3ab87590ec6 0xba2118c8b30ed6 0x17cc291861f0402)) (q (w 0x124c3b6873b0ac2 0x18fc42f82110462 0xba63b080010eba 0x146432e86b104c9) (w 0x1d9c118849305d2 0x217c31f875d0eb2 0x8c610887610002 0x26604c89590599)))) (q (q (q (w 0x8dc0b8820f0599 0x137424480990476 0x13b42c9896b0952 0xefc3b1882705ba) (w 0x2c6c3ab87671106 0x22cc3b5875d0e76 0x7c16840998eda 0x83e19183270716)) (q (w 0xbe425d89090ec9 0xd0c43a426582da 0x1d643b384a309ba 0x1d8a168c8b30ed6) (w 0xb440f9820f04ca 0x17cc0e6803b059a 0x15841d38235046e 0x1d743b380990ad2))) (q (q (w 0x1d84000885f0c7e 0x8443b68b1b0eae 0x10c40c3403b8462 0x26d41c3847908e6) (w 0x1d843b1882709da 0x26639d876d0c3e 0x135405881b315e5 0xa543b3809903e6)) (q (w 0x2c6c3ab8299052e 0x262058c76101ea 0xa5407a80b109be 0x43ae87610076) (w 0xcba01dc8b30ed6 0x2a743b64099872e 0x1d7420f84210dca 0x2c600087610076)))))) (q (q (q (q (q (w 0x14442ba81930941 0x2c420f876d0a0a 0x43b0803b0eba 0x2c611988f48077) (w 0x1cec3b284e70879 0x2c6c3ab88090162 0x1d7c21c81070eda 0x22cc3b587610076)) (q (w 0x135c21e8ba48163 0x1d8401d875f0162 0x218201dc8b30ed6 0x2c6c3ab8437018a) (w 0x8643cc40b18ec2 0x37c36b879b0c72 0x2c2437240f5818a 0x1d9c07a89c0830f))) (q (q (w 0x1d841b780b10eb2 0x41c3b68b1b0eae 0x2c6459876b079a 0x2c42378123042d) (w 0x2c6c3ab87610ece 0x1dac1e681070eda 0x48c0c340b19166 0x2c423984790862)) (q (w 0xec3b7873b0e0e 0x1f452d40b18ec2 0x1b341ca8b090132 0x2c6c4598707024e) (w 0x1dbc1a9873b0ec2 0x1d43cc407d8076 0x1e6c36b8643044e 0x1d74372807d01be)))) (q (q (q (w 0x2c420f8423084e 0x1d5c3ac8767018a 0xf34083876d1636 0x1d63b088b30ed6) (w 0x18e41d58905044d 0x18b4362407d818e 0x1d7c01d85b08133 0xfec04c40b180ea)) (q (w 0x1b9415681ff0cce 0x48c03683870d9a 0x118c239811f024e 0x2c43b6841f13ae) (w 0x1cec3b080030eba 0x1d43af803b0ede 0x1d74056818680db 0x1cec3b087070006))) (q (q (w 0x1d43af803b0ede 0xc7a001c06d0862 0x20201dc20109ce 0x1d5c459876b174a) (w 0x1be2036c7651636 0x1d600181bb0b96 0x4ec09e80ed0dc9 0xf341f683e703ce)) (q (w 0x2061dd876f0006 0x121c0dd803b04ad 0x22cc001862900da 0x1dbc58d80810ebe) (w 0x1b609a84828077 0x243af844f00ea 0x18a43b7803b0eba 0xee459876b0006))))) (q (q (q (q (w 0x1144001862900d9 0xea4219406d8006 0x210c47f835b0686 0x10c440f83d107aa) (w 0x3143b681350906 0x1d9c036875f020e 0x1d5c00186290eb2 0x22cc3b5803b1636)) (q (w 0x1d640f800280db 0x6f42e38b4107ad 0xc31488b30ed6 0x48422083bc8103) (w 0x1a2433087ab0d42 0x1d9c00482df05ca 0x1d5c00184690eb2 0x266459876b1636))) (q (q (w 0x1b941e4856f1109 0xec43af80c50242 0x91c04c875d0002 0xca416e80810eda) (w 0xff402a80750656 0xe741cc81bb0d9a 0x1d5c001806d070e 0x5aa036c03b1636)) (q (w 0x80440f80758732 0xc31487910e76 0x20603688b30ed6 0x1ac0908b630dc9) (w 0x120c1ce81bb0d9a 0x16641d28b03026a 0x1d7c00480c50eba 0x123c0408b1b0eae)))) (q (q (q (w 0x1cec1008075174a 0x22cc3b5806d0f22 0x2d5204cc0030c52 0x123c2b785cf1606) (w 0x20444288a68163 0xec00083b50eba 0x1d41dc8a5b0162 0x16ac00186290402)) (q (w 0x2e943c8873b0132 0x1b426b88b30ed6 0xdf457f40018e0e 0x1e7c44780528007) (w 0x13842f7403b8d2a 0x1b62d2852f091e 0x25a03ac2790001 0x2d3c2f34081851a))) (q (q (w 0x20410082c90e32 0x94400040998e8a 0x31e14380008163 0xd2c23340818102) (w 0x9e4477860a81db 0xdf45bc40f58e32 0x5ae27e86ea820f 0x45624784e10229)) (q (w 0x97a0c3c53311f5 0x64e2e1820d052e 0x6ee47780b91631 0x4ac07c8a1511dd) (w 0x17cc1b589a481f3 0xaa447741bd9012 0x1f2c01e87ba83cf 0xaa428a8aca841b))))))) (q (q (q (q (q (q (w 0xb9a107c2bf105a 0x204c3a242118586 0x2cc3a142178e86 0x89e22588848433) (w 0xac40483491455 0x71c0e942318b76 0xa640e5852702de 0x72e1368942838f)) (q (w 0xf2c11c81c91479 0xe0408941d38412 0x17ec0214233822e 0x8de14689be8087) (w 0x1384288837f0ab9 0x23bc48042398c3e 0x7c609681f113b2 0x2bf2120c2410f85))) (q (q (w 0x2bc19d42518846 0xb3605184b284cb 0x2b82168c24d1121 0xb96307852f0afe) (w 0xb9e298830b099d 0x462174c3b30d49 0x21845144119825e 0xcbe1718742863f)) (q (w 0x71219dc8710e89 0x2ac1c1435f826a 0x28ac3d583ca86df 0xe0610c838286ff) (w 0x224a1d2c16d152d 0x197433e43ab91aa 0x9c457a85da8763 0xb442728bbc877b)))) (q (q (q (w 0x20ec46943bf8756 0xefc4c585a10c46 0xb921dfc4e51152 0xb441c1860d1192) (w 0x2db2168c3ab077e 0x2e7a172c6cb117a 0x1d0a1c1c3b508b6 0x1e7414e83ab9726)) (q (w 0xb443818463072a 0xa1400043bf8b46 0xf9e059800087af 0x1c0c1ea84310539) (w 0xb443a582ff0b3e 0x1b8a1fdc745018a 0xefc5be83fb06de 0x1b2c09286e286df))) (q (q (w 0x1c0c4ec820504f6 0x94c434800084f7 0x1d1c1b787550b76 0x16341e243bf8dc6) (w 0x33c3a283ef075e 0x33e1c084930ea6 0x1d4c06782290e91 0xcfc10b40cf8c4a)) (q (w 0x13ac126873d1182 0x1894168874b0e92 0x8a63a3836f0eaa 0x22bc10b85231571) (w 0x21cc3a242178ba6 0xa2410b85b5067e 0x124c3a5862504f6 0x1cf41dd82d10452))))) (q (q (q (q (w 0xdbc3aa8747049a 0xcea10bc0cf077e 0x9ee3aa8295068a 0x9ec2ea84130d95) (w 0xdbc3a386250176 0x9ee10b80cf077e 0xe3c093806f0111 0x39c36588bd0226)) (q (w 0x7944ec8205057e 0x2b62037c12d0e06 0x51c22d87090ba2 0x1d142d183af07de) (w 0xb2414a829f068a 0x4b410b827b00de 0x174c312824d04a6 0xefc3a3836f0eaa))) (q (q (w 0x8a42498491019e 0x1be1c0859105a2 0x2c3a044c8bd0655 0x4d418c867706e6) (w 0x23043a183f3019f 0x179a037c06f0c4a 0x26ea073c421143e 0x248c3a941478862)) (q (w 0x12cc283868883cb 0x29c05a8aab0c62 0x17742ef85610b7a 0x29e10482731552) (w 0x29c2ee8561100d 0x1b2a053c42704e6 0x28dc13c89bf024a 0x184c15687030862)))) (q (q (q (w 0x2b415180a70002 0x1cfc3a6806f0ea2 0x1bc3a882a30aa2 0x51c2a840a7815a) (w 0x184c053874b0a5e 0x1d443a280ad0546 0xa0c34940a780de 0x10c41c786df0d96)) (q (w 0x2ac2a884790002 0x7940918703084e 0x195a053c755014e 0xa72056ca271246) (w 0x169c37180b58e06 0x4dc1028a6c824b 0x4962318124828f 0x4920f2c28507cd))) (q (q (w 0x8ca092c755014e 0x2764498421781ca 0x15dc2be88ef04d2 0x10c4309829d13d6) (w 0x1d5409682ad0e06 0xada114c0a70dc6 0x9ac47785df0a6e 0x1b2c3098693040a)) (q (w 0x8a42398387071e 0x1b8c05687530e06 0x95a114c755014e 0x1b2a119c22d050a) (w 0x8cc349824d93b6 0x1d54053806f0dc6 0x37c36b807c8467 0x2b0419a80c50f36)))))) (q (q (q (q (q (w 0x108c119843708da 0x4943a28229082e 0x29c37180ad0ea6 0x1f63aa874d0e7e) (w 0x109c37185a90169 0x2872053c92f0ea6 0x29a056c4d70492 0x1862053c73d0862)) (q (w 0x2d603787511246 0x2ec512801d063d 0x2c3a00ec74d0e7e 0x1dc23280910736) (w 0x23bc07c84a503de 0x1cf415387030512 0x1b8c3498353025a 0x7420f8743084e))) (q (q (w 0x2d43a984170846 0x29c126873d014e 0x741178744803b 0x2d43a984270dc6) (w 0x7639e85a90e06 0x1cf42d48703045d 0x29e05583f08123 0x24639e80910dc6)) (q (w 0x75a05ac0a70e79 0x1d1439e8703015a 0x246048806f0ea2 0x1b2c2ea8067011d) (w 0x11d42398127070e 0xa741ca8431161e 0x23e09687030c26 0x23a092c3f90785)))) (q (q (q (w 0x1b8c048874306a6 0x16a4153801d016a 0x763aa807d0e7a 0x1d2c24182ff0e6d) (w 0x4d422b82ad00a6 0xfb43a287550c2a 0x14e00e88bd0e8e 0x268c03681d90075)) (q (w 0xee50e8b99015a 0x14a036c56f1585 0x1c0c1f6803b0e5e 0x743a3806f0ea2) (w 0x1d1c30a80cf0eaa 0x2c3a01dc755003a 0xab41ca82cf12da 0x113c2d38615026a))) (q (q (w 0xec3a180090e8a 0x743a3806f0ea2 0x334352401d8eaa 0x145c43e8b0e8077) (w 0x187c21080e70dc6 0xd24336885080a7 0x1cfc3a288e306b2 0x17740da85ed0e9a)) (q (w 0x1f600e85bb0bb2 0x23e4048a2b021d 0x13145b1828900d5 0x1eaa035c339025a) (w 0x27ba048c4130152 0x2b605489690f56 0x2d650e83b91731 0xdf4172813111bd))))) (q (q (q (q (w 0x1184069840905f2 0xa402e40cf875e 0xdc409880298126 0x1761028003061a) (w 0x24c22d839b0e25 0x10402481310236 0xb94102805d0626 0xa8a087c2f90006)) (q (w 0x1d1447181d70aa2 0x2b454d41ef8bda 0x99c2a885f50712 0x109420c847708ea) (w 0x111439b40ad8246 0x1cf409888f30126 0x10405689d1054a 0x17414a8313006a))) (q (q (w 0x48c0f78425021e 0x1d2c3a6873f0dc6 0x7417282050006 0x176037875105f2) (w 0x235c04680411091 0xa2046c00300ca 0x44a014c0031092 0xe6c389882d01d2)) (q (w 0xa402080490126 0x81402e8137011a 0xbe4381800305ca 0xacc4d3888a8053) (w 0x10d42dd841f063a 0x164c26340418876 0x1384020875300bb 0x743a6873f0e92)))) (q (q (q (w 0xe2c235866a8083 0xb8c246832300a2 0x743a6843b0082 0x25a2020c06f0ea2) (w 0xe241c5866b083e 0x123448e832300a2 0x285a046c2e301fa 0x148c1fa405380a6)) (q (w 0x8e43a988431116 0x13840298473070e 0x814020808d0e92 0x1cfc0eb87450616) (w 0xa417287030e9a 0x1bc3a882f9003a 0x123c1fe815a8083 0x1cfc3a489a509c2))) (q (q (w 0x1052029c5050e9a 0x10d442f884303a2 0xecc5dc86a4811b 0x405586e3015b) (w 0x1cfc515873d048a 0x43e098801d0e9a 0x9dc43c80ad0e79 0x8ea056c26b0dc6)) (q (w 0x4122873d0f56 0x65c0e680ad0156 0xc3c087884b10ea 0x1a2413582e50262) (w 0x12d404683350cde 0x14c07e873f0e9a 0xc74445886d036a 0x7402087430c7e))))))))) (q (q (q (q (q (q (q (q (w 0x1f4185802905f2 0xa431f84b5011a 0x74445886d036a 0xa1c0be825680a7) (w 0x1f603b841b03c6 0xf7c0d282a90a66 0x14c3a98595040a 0xa417287030262)) (q (w 0x1043a1806f05f2 0x4c4154807c80a7 0xf7c29981a5040a 0x165403782e50e06) (w 0xbe401487430ea6 0x97406d40418082 0x2ae41ac83d510ea 0x1d3439f874511c6))) (q (q (w 0x1adc2f1407d8bda 0x2361c4846b0cc2 0x2b65dc88db0d49 0x79c030803b01f1) (w 0x4dc38180ad0376 0xc3c0468329009e 0x109c20b86e300fa 0x14c1a380410b76)) (q (w 0x7401484b505ca 0xa617c874d0e7e 0xee3a582d10ea1 0x2e4a020c2d31725) (w 0x11341c9805389d2 0x3f622d8b0e80fb 0x11d2087c461161d 0x20342224113882e)))) (q (q (q (w 0x1c0c477810282b7 0x5f603389e900ce 0x2e420cbc59907b1 0x4ec05d82a50896) (w 0x146c4b6847a834b 0x78e09d80f30c52 0x1cfc0f1843107ed 0x187c14541ef803a)) (q (w 0xbfc26e84c88453 0x235c088819a8467 0x2088c82d03f6 0x8ac000419b8486) (w 0x8ae2cb800083f7 0x211cc59d0001 0x57c00042438b36 0x58e0b1800082bf))) (q (q (w 0x2122c21f04ad 0x854000424d8522 0x94e2428000842b 0x212bc36d0001) (w 0x9fc00042678a3e 0x5a60b4800084d3 0x210fc21f1309 0xb443d94001822a)) (q (w 0x2cc3d641158f72 0x20241b5882284ef 0x2c213cc5bb0be6 0x2bea13bc74504ee) (w 0x9ee13582c3056e 0x198c1fe86990881 0x141c9826d1362 0x10c41b5896d0906))))) (q (q (q (q (w 0x16ec4258809039a 0x26441687cb0356 0xf2c11a87cd0182 0x11a414a82ad11e6) (w 0x18a43c687190f8a 0x17943bb80b10412 0x202429280048133 0x2c22002c5bb1096)) (q (w 0x281400287cd08ae 0x1f141e582350182 0x8c104878d0e32 0x9ac051809710fe) (w 0x2043e580f50386 0xb242f287770162 0x1d1410086290132 0x18a422b8a36800b))) (q (q (w 0x139c1b082108183 0xa5c28289ff0f86 0x3043e6802b15f6 0x28c07a81c3000a) (w 0x1f2c0a88023012e 0xb24135808110fe 0x1e3438c87c50132 0x824100862904ee)) (q (w 0x17943bb87450162 0x5943e14005826a 0x18a41304081822a 0x2a245c483d48133) (w 0x456515884a8183 0x169c2e584590bf1 0x1ef44e9829c846b 0x286434442618e2a)))) (q (q (q (w 0x9de05780d70c62 0x201400581050fc1 0x92c151427f879a 0xf213fc27f0f0a) (w 0x2fc3c2403d82ca 0x1b6444e8932817f 0x74443c4283833e 0x4b404b4285839a)) (q (w 0xa1c07a82c8850f 0x80430980b1055a 0x11744d842878a6e 0x156c313828994ce) (w 0xe6c144428b8bfe 0x63c47480f48513 0x3d6100811f0592 0xbac06f87ab0d71))) (q (q (w 0x9c4fa83170642 0x137c24583a30e0a 0x14143bb85ed0f1a 0x276c36a82890ab2) (w 0x9e2ff843108ee 0x3d401384ed0f81 0xa2c27387c30512 0x17fc21889db0daa)) (q (w 0xa1c00287bf055a 0x17943a286130402 0x9c44987c8804f 0x3d602482b4804f) (w 0x211c12384bb10e9 0x105c572889712de 0xd1444582990846 0x31421c822d0dd2)))))) (q (q (q (q (q (w 0x2744057837e850f 0xa2611686e90876 0x2b9444b83e913c5 0xa2e0578439018a) (w 0xa8a148c5791365 0x314380429d807a 0xa7e36580ab0242 0xe7413dc27b0591)) (q (w 0xa5414f8205027a 0x18a442188090a46 0xa742a88747003a 0x16b424781f4827b) (w 0x4f437141f59732 0x2d40cb8b0e8547 0x2e6205aca1d1732 0x2761f683af013a))) (q (q (w 0xc9c19180550721 0x1d4c18e83c305ba 0x23b43aa881705f2 0x1cfc3a683fd090e) (w 0xfb42d5809d08d2 0xfb437042a7875e 0x2c3c22882b58732 0xfb41d781e1054e)) (q (w 0x48404c86ca83c3 0xf1c371409987da 0x26605d83930132 0x114404c82b5161d) (w 0xf142b681088133 0x78404c833d088e 0x28ea04cc3ed075e 0xc9c19188bd070e)))) (q (q (q (w 0xbe42b683c105ba 0xfb41d783e307ca 0x2662288099013a 0x5a40f8800116f5) (w 0x611c8629026a 0x212c11d81cd0575 0x9d421f89bf052a 0x437182a3053e)) (q (w 0x16cc3818629048a 0xa74062817504d6 0x1d1439e82330e96 0x7ba000c01d0132) (w 0x10c4ec409d815e 0x78c2ea82c908aa 0x131404e80bb0c52 0x2643a2870307e2))) (q (q (w 0xfc2021c2a5026a 0x402186e304e6 0x9ac04c8745053a 0xf44062829a8003) (w 0x21d405283a90cf2 0xa7400e88430087 0xbfc17d874d0e7e 0xa7c1ce8a48813b)) (q (w 0x296218813f154a 0x17741a78135013a 0x740008afb0b76 0x1cfc1dd8469053a) (w 0x2643a282fb0e9a 0x4fc0538aa4813b 0xd3c234873f0e9a 0x29e00e85bb0bba))))) (q (q (q (q (w 0x178c1f886970d79 0x29c00e84690e7e 0x17741a782970e7a 0x740008afb0b76) (w 0xbfc17d83bb053a 0xd6a053c0990e8a 0xbec053809d014a 0x16ec2ee834f026a)) (q (w 0xa7400e800115f6 0xeec23480990e8a 0xa7a04ec74d0e7e 0x10fc2418aa5073a) (w 0xeec39f874d0862 0x296314801d08d2 0x10b414d86710d35 0xd6c1ea813d018a))) (q (q (w 0x2bec1a78135014a 0x27440c83bb08d2 0x742dd80010bba 0x29e04c8745053a) (w 0x6941ae82af0ab1 0x148c39e8aa513b2 0xf54151813d04b2 0x294053884303d2)) (q (w 0x1c0c04e88190c52 0x17741a781350a0a 0x740008afb0b76 0x11a404c8745053a) (w 0x2763a6873f0776 0x274404813f0149 0x2bec2ee834f026a 0xa7400e85bb0002)))) (q (q (q (w 0x1772000c0990e8a 0x105c021821304da 0x1cfc3a682ff10ea 0xd2440483591572) (w 0x91c21c85510b76 0x10e0008747053a 0x36c3a584d703e9 0x9dc1ae83890582)) (q (w 0x1cf41d480c307e2 0x10c44b888107aa 0x16ec21c8523044a 0xf3439f874d1572) (w 0x10e0008747053a 0x7ea04cc0390c71 0x10c00e409d82c6 0x2961cd817c8087))) (q (q (w 0x11400180650e19 0xfac433811b0206 0x16bc0698431025a 0x28ac0e8873d1086) (w 0x108c39f874d052a 0x1c0c0e188ef082e 0x1cf40148408808b 0x6f4218828909be)) (q (w 0xcd433280451012 0x1cfc2dd897b0846 0xba2053c74d082e 0x1d2431c809f006a) (w 0x142439e80af0146 0x105c19a80a70056 0xebc57d85dd0846 0x2a7c37180430e8a))))))) (q (q (q (q (q (q (w 0x16ec4bd874d0e7e 0x27e00e80010e8e 0x102407784df0051 0x26c293873d0442) (w 0x20242f984310512 0x1d1439f874d008a 0x11613885bb12f6 0x1d2c05289a1161d)) (q (w 0x137c1e786cb098a 0x11e4286838f025a 0x214435880451116 0xeec39f874d0cba) (w 0x25ec0218745075e 0x9ac00087470b76 0x10d4089404584e2 0x29c4728044814f))) (q (q (w 0x7454f86e3013e 0x3fa022c0010e8e 0x2d41b080e9043e 0x27e0218745143a) (w 0x27c01484090489 0x222c28285070e92 0x16cc1a484230862 0x16ec0218745075e)) (q (w 0x47c00e8a9f0dc6 0x217a04fc0010e8e 0x269431a89cf065a 0x143431f86b10d6a) (w 0x3f408d40a78bae 0x344039829506ba 0x11b40568809011e 0x1d1c39f874d082e)))) (q (q (q (w 0x47c02187450002 0x33c58740ad84d6 0x1d3404783fd048a 0x10c3a285b30e7e) (w 0x43a3863f04e2 0x34e14285f2811f 0x1024428873d1456 0x18fc0478431086a)) (q (w 0x1cfc3a680a5015a 0x16ec0218745075e 0x9c409386cb023e 0x23e00087470052) (w 0x29405380ad1115 0x9c404f808f09be 0x7454f86e304d6 0x1b2c08f874d0e7e))) (q (q (w 0x43a38045024e 0x27e22d810e811f 0x1e41cb80290709 0x43a38b0f016a) (w 0xa60218745013e 0x3a4056c49d0489 0x148c052809f0052 0x23c2ee846d1086)) (q (w 0x11408f81270d96 0x16ec02187450b66 0x1d1c00e8a9f0dc6 0x33c39e40298002) (w 0x3a40c98b0f016a 0x29404f80ad01c2 0x1d1400087470b66 0x276c365812d0086))))) (q (q (q (q (w 0x741368a9f0dc6 0x562022c0010e8e 0x274404d8651092e 0x108c05780450876) (w 0x11fc105839f0bba 0x1d34014819504da 0x43a383bb0e7e 0xa600e85bb0086)) (q (w 0x23cc11f80a90c61 0x27440da873d1456 0x222c2ee863f07e2 0x48c2a88419084a) (w 0x16ec39f874d084e 0x2744164045803a 0x1fc1f5811b0afa 0x1a9404f80d1061a))) (q (q (w 0x5a4017835715a6 0x854262810304a6 0x11437183d7025a 0xebc00087470e06) (w 0xa411c80430e8a 0x1d4c381840c8053 0x8a441640438052 0x1d4c0638703137e)) (q (w 0x2440b540458052 0x1cf402286cb117a 0x2e6430f80ab07e2 0xa43a9873f0e9a) (w 0x1d1c02186e30246 0x73a000c01d0002 0xa43a980c70c3e 0x10c37180010156)))) (q (q (q (w 0xa603787508003 0x2cc12b40018002 0x9f2021c0010e86 0x1f45c54045873a) (w 0x43a18b410082 0x77403e87428083 0x1f6000806f0ea2 0x14e00080530e85)) (q (w 0xca416f83031689 0x2c3c45e83fd0656 0x1d341c38399073a 0x1fe00087430e7e) (w 0x1f403f845100a5 0x1043a988430a4a 0x425a8a1d03ba 0x29a020c06f0ea2))) (q (q (w 0x222c1a4825b036a 0x16ec40482b3083e 0x39c46286e280ff 0x1d4c288861f153a) (w 0x1d34020874700fe 0x124c00087430e7e 0x14745874041803a 0x2462f6801c811f)) (q (w 0x1d0c04dc0b307e1 0x138402e409d8002 0x7204fc0410e96 0x124c39f874d00fe) (w 0x1d1203fc0010e86 0x43a1800908a2 0x13341ee8768814b 0x210c14a85230996)))))) (q (q (q (q (q (w 0x1204241839d1012 0x16ac247801d0c52 0x243a283b9014a 0x27c3a9807f0e8e) (w 0x1d44000874309c2 0x106020874b05a2 0x121c308872b161d 0x1d141dc84e10a5e)) (q (w 0x1d4400087430012 0x4ec5c940a585a2 0x1d4c03f87470082 0x1060008743013e) (w 0x47c2b48a790235 0x240c42880bd0a32 0x23dc15481db0e7a 0x6d439f874d0386))) (q (q (w 0x107c44585bb0566 0x5b40008743003a 0x27424784cd0bde 0x2c3c26286e280ff) (w 0x2f408f83b901ee 0x148c4258a2b0686 0x6d404e873d00fe 0x10ec44582b304d6)) (q (w 0x107c00e85bb086a 0x10c439f874d0ea6 0x43a185ab0082 0x22240d4405d80ba) (w 0x1fe2d5848f11ee 0x46204ec583044d 0x76c04e858b0822 0x1b8c03f818103b2)))) (q (q (q (w 0x2c3c44583b50856 0x145428987530eaa 0x1c0c2828511014a 0x43a180410862) (w 0xc2c56b805d0e8e 0x16ac24784cd0996 0x2e6c04d81d480ff 0x1fc25484ab0062)) (q (w 0x16ac24780010e86 0x1fe00082188063 0x23a018c0310486 0x9a42f385c70a7e) (w 0x99c06386210086 0x1743a3848f0e06 0x120a021c07f0062 0x14cc31480750a96))) (q (q (w 0x1c0c4258295026a 0x1743a380410862 0x1d4c03f80310a46 0xc22018c01d0086) (w 0x138401840438d06 0xb7c1c583228063 0x1b8c05b80c680bb 0x1d0c30f8a9d039e)) (q (w 0x208a03ac5110002 0xca4195836505be 0xe7458788bd07fa 0x1f402983870732) (w 0x104218873f0e9a 0x1bc3a884dd079a 0x43a180310e96 0x2d2c0a1405388d2))))) (q (q (q (q (w 0x6d44d282df0716 0x10ec20f82b31116 0x23e2dd84dd086a 0x1d4c04780530e8d) (w 0x1d34037875100ea 0x124c00087430e7e 0x74018874b0082 0x1d1c21c801c8063)) (q (w 0xc43a280410012 0xeaa00ec0010e86 0x7401440318002 0xa63308042803b) (w 0xcd401182230ca5 0x141c28484d5123a 0x222c436863f1732 0x1d4c037841f0ea2))) (q (q (w 0x1d24197873f0e9a 0x1060008743003a 0x193419580390c55 0x252c0ab871700ba) (w 0x17a201cc023074e 0x10e2dc855f1422 0x1a0c2af808d0611 0x252c330870f0936)) (q (w 0xe44414053883a 0xe648e863b0c7e 0xe402980430c01 0xe6115891d0ba6) (w 0xa6300808d0051 0x126c0f9855f083a 0xe2021c91d0e1e 0x157c01440398366)))) (q (q (q (w 0x127c58a84d512ce 0x1fc12680430072 0x1cfc3a68b99123a 0x743a4832f079a) (w 0x1d5402080010e86 0x217438740298122 0x185c0008743049a 0x743a484db0082)) (q (w 0xa43a882d10e96 0xa603f80910eaa 0x1d245cc84db0075 0x11444b64039803a) (w 0xa43a3813b0c52 0x4e41c380888077 0x1f4587844709d2 0x743a48001065e))) (q (q (w 0xa43a380390c52 0x2e640ee40298076 0x74014806f0ea2 0x1bea000c0310002) (w 0x7605580970016 0x2014c8ff0f91 0x2cc3dc403184aa 0xee05586fa8073)) (q (w 0x1e3c3d988f100f5 0x137426b80b30402 0x103400e40418002 0x412a81df0e62) (w 0x20b40c1803a803b 0x912021c2290e62 0x8b441980430402 0xd34000404388d2)))))))) (q (q (q (q (q (w 0x7600e80430b1a 0x2a2a021c2d31531 0x188402180b30fc6 0x12021c01d1242) (w 0x10c005805395a2 0x2c4000401d803a 0x34a02ec01d0087 0x10fc1b4406f8532)) (q (w 0x203ac25d0a4a 0x2c0c000407b82ba 0x203ec48f0b32 0xc744e7407f89da) (w 0x23e0bc80008113 0x24622781670001 0xcac191801f0131 0xa640158954803f))) (q (q (w 0x1ef40b287cc8133 0x1dd400487768137 0x4143bb409d8ef2 0x139c000409f80ba) (w 0x29e0bd8000814b 0x2054c15f0001 0x92c00040ad82ee 0x244c1b8855a816b)) (q (w 0x184c34a852f094e 0x15fc29440b789c2 0x186a05ec45f0a76 0x132c26682f902da) (w 0xbe41d240c7818a 0xa4414a89250476 0x169429780c5018e 0x34e0fe81c0819f)))) (q (q (q (w 0x10a06dc36b0575 0x11341a040e18166 0xe1c0dc40e7888e 0x18a42e6847d0d92) (w 0xb7407382f307da 0x18a42a940e985aa 0xcdc28983510a86 0x137416a81a301d2)) (q (w 0x3a60fc87a30d82 0x1aa4077c0b30485 0xb54176814f01ef 0xfb418a831081fb) (w 0x113c07e82f3075e 0x42c26640fd8b4e 0x12ac0a580e90b56 0xfb4073897f05b6))) (q (q (w 0x39e16a814f05e6 0xb540a589a301f9 0x39c2cc80f681d3 0x17435d40e781d2) (w 0x1fc07340e9820a 0xfb4314835e81cf 0x39e07382f701ef 0x150c00084ef0aa5)) (q (w 0xb540d182d10c46 0x18a409a808281fb 0x1edc06082950862 0x8cc06a872509ce) (w 0x1abc35d81a3018a 0xcdc07e87a30002 0x39c1aa83510672 0xb5442685ed05aa))))) (q (q (q (q (w 0x20c45d87388107 0x642041c2d506a2 0x402d820109da 0x25fc45d839d05ea) (w 0x35604182d50296 0x16c07ec1910001 0x52c4bf88290a9e 0xe7404182f505aa)) (q (w 0x3fe04182f500fe 0x26406f864b0251 0x31405580851096 0x1aec027805b0a46) (w 0x92c05881910ab6 0x25fc34f80010402 0x18a423482d50296 0x1abc07486ab00fe))) (q (q (w 0x3fc06a86ad01ce 0xbca041c08305ea 0x1cc4275858f029e 0x1abc04186a90012) (w 0x20c17b82d501ce 0x44d683268013 0x13444c082f90d92 0x52c4bf82dd05b6)) (q (w 0x20e00486c305aa 0x1c8435785ab014a 0x63c0a340d585aa 0x39e05880ab0036) (w 0x39a07fc13f0225 0x260436482f51746 0x400486c305ba 0xcdc3648203080e)))) (q (q (q (w 0x68c17a8ba31302 0x2584282800105aa 0x1b0416e80090d86 0xb5439080d50d4e) (w 0x1cc443882f681ab 0x35616a86af01aa 0x1c443568bbd0d75 0xbfc3928adb09ce)) (q (w 0x4c404a804f064e 0x80416a814b05b6 0x1b241ab8ba30002 0x2436182dd1302) (w 0xf3417a8337111a 0x136c36040e781aa 0x135c35389070213 0x1a9c16881088217))) (q (q (w 0x2d1c385410981ce 0x1e8c4938001177a 0x39c26b810b0212 0x2436182d501aa) (w 0xc94123885081ab 0x64435d804f00de 0x804125850304e2 0x105c57d808d0086)) (q (w 0x1374000888b0846 0x52c16e82cb0d3e 0x1aac2dd80090d86 0x141416d897f1462) (w 0x135c06a82d51052 0x46c2d510ca 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,168),(1,15436669071),(2,15101247574),(3,1805979735667294212),(4,1013418227852689540),(5,139102516093015),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,139103320858677),(15,15089905070640688807954),(16,97926828761958442332684358),(19,17114513494),(20,9150548896857805537302),(21,572025875844210733),(22,139649050722388),(24,249),(25,20937592543553154054227870507455594514),(27,8560329707622524969126),(28,136353669906485),(29,136349911810101),(30,8322211925),(32,9335065927769545056309),(33,52),(34,140752589668497),(35,9408979023552426188962),(37,14228693133),(38,7305658333200229924999),(41,139103322153046),(46,16980385847),(47,97926828761958441661038596),(52,56826228920444708117856310),(53,120407060512900),(54,16846069956),(55,572024226576769071),(56,633897239760711477156027613318),(58,4686036001306335371334),(61,15369347237),(62,127008962683053),(63,1908965),(64,9335088446873300566118),(65,609136625549227795196249407592),(67,216058464477190),(68,8214690364031748049416943219294274),(70,64382568569243266851004521),(71,15503646887),(72,1148544913673740450),(75,117658213859381),(76,122106193817080500637327413),(77,1144053407936053374),(78,7896161326732369723446),(79,139103322161238),(80,7674638256168252833927),(82,1908967),(83,15503515783),(84,15369281588),(86,15503581351),(88,1384500),(90,183),(91,1148544913942167714),(92,797226205023707276),(94,1148545463832207567),(95,16912449590),(96,70126220505419381507285014),(99,74357719601440902301278263),(100,423386197420032007),(101,115461003124883),(103,9408884439713913167927),(105,1062952877763625100),(106,1026929026734801028),(109,4095636603756207259692),(112,85),(116,1139534410581852292),(117,2617507847),(118,68727664648261),(119,16443547733),(122,9076694405056833142919),(123,15101255893),(124,57430950030624209373372557),(126,1044931881714614408),(127,563003285842657312),(128,77078245480472634096861318),(130,16980385975),(131,14362927247),(136,7674705811263181791377),(138,21104030006664844438919634463823945772),(146,1117015867253235908),(153,609133602644441471966393925640),(156,1153045214564425873),(160,218259904036963),(162,213861857525859),(163,936861432972189832),(172,1315106069726666756),(173,1787985682753929225),(185,218257487732742),(191,71939609694261269792940167),(194,77379554427006126815633490),(195,8523251542751781896337),(197,9445872504002122743953),(198,8597119579990615269518),(201,571990141984759834),(203,8523427206229543993549),(204,1806001728584532012),(205,14227767348),(206,9408852906269715611783),(208,77380034150470326601253037),(211,9003056068993060839629),(212,102266259734690),(215,468429893160902701),(219,126454307012661),(221,57127722442533372173582472),(223,138554371768461),(226,1153045214162247840),(227,4685941425712012869679),(229,68725651234869),(231,140754468774076),(233,17614360195764928077464281604348329988),(235,66527433515093),(242,12684861525),(243,105016045355165),(244,69825297080375),(245,468430990658830343),(246,69825095983126),(253,1098981675118133300),(259,58829375463477),(262,138552828133500),(263,77380624446287284390060194),(264,633901471001080129458523095197),(267,7637807818416422305939),(269,77378263010813479612579997),(270,56631157776391),(276,2072749),(279,1148553159339425949),(280,21104029996758604189170456233704349749),(281,572023680042459191),(282,1153061708313092311),(283,1153060605579731089),(286,1148557007630540963),(287,3691249671),(288,1139537163924217958),(289,16443547700),(292,1148545463831945378),(295,65894058146399393546289284),(296,2576175538225075449395465035399212),(302,69827377635407),(304,9076766474743753719892),(306,32039854985043497655377926),(311,734156016614973540),(315,17614238570641620622588729482253844486),(316,2576175536713659888931101622157374),(317,633897238875083086544382189693),(319,4575337518617277923382),(320,139099899183261),(321,614070551430912195864778702864),(322,61026586763311),(323,4686036004055785594935),(325,572010484828921909),(327,1463717712080592900),(336,1139537163857109097),(341,468430990793498671),(344,30830043654138991824912388),(352,572024229798355023),(354,876598),(357,80273342496835),(358,30225580730828577084637190),(359,1153061708849963198),(361,16980222109),(362,887298196832829572),(363,896305396087570564),(364,950348591616016516),(365,124804368744580),(368,144297005587169337887797071298041693143044),(371,1044962121573064870),(375,1148541614467752086),(376,10847144912743133528070),(387,53332622827552),(392,9076811516241478590662),(393,126457663250566),(397,8191340761509778399374),(398,572025879132741702),(410,15053020595190753755202),(416,119860593524899),(425,140202431127709),(431,140752589619415),(432,1062976521022120100),(443,7637744766371566289032),(449,137453652074683),(458,2089167),(463,68723436593188),(470,14351972260597132320786),(472,2150183033198864486649485104529412),(476,127008962699471),(478,563017027187785773),(481,14497259716),(485,34088551882774),(489,1134986279256858657),(491,12684861492),(493,126458401448087),(495,139104596902050),(513,441403896880578610),(514,2150173130585244568318257590927387),(518,139102516428957),(519,628941247698974383220416757902),(521,6509740049),(535,2515281262251981731506388558430236),(545,17614218290707897049534109230584750124),(546,218257487446025),(553,139103724937380),(579,140203236532443),(587,37782953708079925550268453),(588,18112131092258351762118115267283402758),(595,1148544913942167758),(598,1062977070777794724),(607,468430992672546863),(610,120409141018781),(615,1071984270166769830),(628,123709957996701),(633,69825901322327),(636,66527634972742),(637,7822266250304190201940),(638,468427692728123400),(639,3837377684776531107872),(641,68726724976693),(645,1135033558257049705),(646,1639370194458083372),(661,1648378493358686254),(662,8560320698775009263749),(670,3837386691972967055367),(672,100066027552821),(673,1144045712428351662),(689,563000534983155748),(707,116557896908809),(708,139102583545977),(746,1153025970829238417),(753,13503588686185123004494),(757,15033172022),(767,1153061708313116862),(768,4686022491057880162372),(770,9445877019147158667317),(787,1153052362061488304),(792,1787965337157812228),(793,77380660763244850986926135),(795,1823994134176776196),(796,1842008532686258180),(799,69825498677327),(805,3318049),(807,3219749),(813,1769972931565568044),(815,1783483730447679532),(817,1819512527466643500),(818,1842030525603495980),(825,3910993502292410744876),(829,14647106646730057334788),(835,14647120165776485146642),(836,14610298737421724516418),(837,14757800630218742456338),(838,15052948535398095282194),(842,140203236565190),(847,80273342496875),(851,1026900988382969956),(852,954843394345042004),(853,1134987379439861884),(854,1143994578694602878),(855,963850593599782998),(861,819735405523927094),(864,1035908187637710950),(865,1008886589873487968),(868,657604719426961424),(872,1117012568181407864),(875,47832446869511),(884,1491011),(912,125355265302633),(913,140204511772897),(919,17114603665),(935,32040297616812779986280454),(941,38387158331941711203450884),(953,1144039658134380649),(965,1026920778719633462),(967,1026937271394050132),(970,1135032458745421929),(977,1116972980930379896),(981,1787965339640979460),(995,554003234286264358),(1002,224854557499398),(1018,123616465476733269268643844),(1028,69827377741886),(1030,6912925715),(1031,9445881510652762488994),(1032,13503588675189469765710),(1034,1071984270166614182),(1038,1139514621787815964),(1044,1062977070777933987),(1045,138549270642784),(1046,12819202210),(1047,495453140528439366),(1049,136350247354464),(1050,468430992672677956),(1051,139103590449315),(1052,2150170653798176453410861072367660),(1056,495453140528062471),(1057,69827377872990),(1061,69827377872958),(1064,262470492037476332793191841836),(1065,1153060609606721693),(1067,6493974569610265067601),(1073,314470321470415540720478142508),(1074,1335416),(1076,563017030140600349),(1078,69827377725500),(1080,16711868629),(1083,846771848440160389),(1086,139102919516317),(1087,32989040255012),(1091,495453140528382039),(1093,69827377856604),(1094,117661570228358),(1101,7674638254518985408648),(1105,30240126844950),(1109,4058752127208035762198),(1114,563003285440069692),(1115,9445746393316548935814),(1117,17114603728),(1123,47834259308599),(1125,70126220757660545743331415),(1126,70126220757663846895992982),(1133,103364831715475),(1134,1148553160883421371),(1136,999903581619470359),(1138,68725986926624),(1139,954843394345041973),(1143,103915527094429),(1144,1139538264174731440),(1151,56631157776406),(1154,56630687973398),(1155,127558852305022),(1159,495453140528439334),(1160,8449568141549845397636),(1161,140203236139170),(1162,139100905914530),(1163,9002970463761131946116),(1167,1117015317564457080),(1169,17114833111),(1176,140200350449824),(1178,8523427195233286537380),(1180,16912310332),(1181,1153024870512328767),(1184,563003834994483255),(1186,1117010915222388856),(1187,1153035865628205165),(1188,1153061704957296797),(1192,58830852235300),(1195,140200350449821),(1196,468430992672219143),(1198,468430992672809039),(1206,1153045214564819104),(1207,8523702366),(1208,17248010364),(1211,53332421533776),(1212,134154848739524),(1213,572024229395554336),(1215,108312969494662),(1216,57181114761233),(1217,6980034627),(1222,140204511772894),(1223,14757823148216879308818),(1227,69826370822199),(1228,1153061709118496958),(1231,932341890627543180),(1232,127008023109777),(1234,269902968788186869195566759980),(1236,139103723774005),(1237,76471494859125663271723153),(1244,1148553159809269922),(1250,1040455223477985427),(1252,69826371084375),(1253,9003038048546364965068),(1254,633902378211985201893505482950),(1255,122408425186410819356295234),(1256,119688342092277903713206338),(1258,9076838537839242788999),(1260,12483698850),(1261,6510329873),(1266,923341288442667153),(1269,140754602934447),(1270,436893149622231072),(1274,3837386691975785865248),(1276,468430992605569092),(1277,109406776229896),(1279,17614360195764928077450771906454241284),(1281,131407076188294),(1282,30830043577577798159613956),(1284,140754468946149),(1293,77077581316607441821253789),(1303,131404458352765),(1304,1139538264443338916),(1306,67074706038837),(1312,1153061709118496990),(1315,140754468831389),(1318,1134986279256858705),(1319,1153061708313141438),(1324,1130525566757953671),(1329,14227767350),(1335,7563957791726800871560),(1338,609136020754362200886062203014),(1347,67),(1355,1148545463832068262),(1356,14228357173),(1359,572025878662783005),(1360,563017029805056045),(1362,2150173130585465956269840052797468),(1364,563000534513369133),(1368,10804756496),(1370,2150158273189152981948456065581074),(1372,572025879535558743),(1375,136349106503689),(1379,47832917008437),(1380,1153049061915754607),(1382,116561924366501),(1383,1139536614974103716),(1384,139103322169557),(1386,9076870067985376362662),(1397,10469425205),(1404,391858251249393671),(1405,69827377856572),(1410,10805313564),(1411,2150190453584585946956089465880620),(1422,1126021967331893405),(1423,118478567708927282362368006),(1425,17046683702),(1432,6936759492618826809501),(1435,9076843046387410395302),(1436,1117016417612955768),(1439,1116971880478941217),(1445,57179973910561),(1453,4649056922774018555943),(1457,120407261945996),(1483,77380403053821106177941624),(1495,9445777927860393476271),(1497,1153025970829385888),(1500,846764701413154949),(1509,16643981366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508504 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x222c28280ef0955 0x1b0c04686a9083e 0x135c51886ab0012 0x23616d897f01aa) (w 0x23406a849304dd 0x23616a886505aa 0x2cc45a826b03f5 0x2b3c00040e7829a)) (q (w 0x25fc16d81098e6a 0x39a085c2d501aa 0xb74354810b01de 0x35400486c312fe) (w 0xa1c35740e785aa 0x14142d685ab0d76 0x13841b089070106 0xb54073808d12fe))) (q (q (w 0x20e00486c301aa 0x2bc22281eb0c71 0xcd434481fb0146 0x2bec211841704d6) (w 0x3be2dd82c11116 0x9ac30982ad0ba9 0x11c44ac80de8217 0x1a2400f8639088a)) (q (w 0x20d42118417066a 0x42c2ed855f0bbe 0x28c05580af0036 0x3bc39c89810d92) (w 0x166404186c10a0a 0x1b0c04680d501ce 0xb744bf814d0012 0x7e16a869f0596)))) (q (q (q (w 0x177c21383d70035 0x141400f81fb04d6 0x3540738599029a 0x25fc16a80090d86) (w 0x2403f88288013 0x42416a80d501ce 0x35416a897f05b6 0x7e055801a8013)) (q (w 0xa542f983971591 0x21f42ea85b90682 0x62c00f828d10a6 0x2c42c4861f00b6) (w 0x5240a582010322 0x10ba02dc2550f46 0x13fc4fa8479086a 0x49c055838f13b6))) (q (q (w 0x1e40c640838916 0x4dc2e3854d0682 0x187c1698853148e 0x1b0404186c9003e) (w 0x1e8c390805b09ce 0xb2c34f80b104aa 0x1b0c00488370d4e 0x438a86ab01d2)) (q (w 0x248c357401f81c2 0x1aac00f8739007a 0x8f42c48864807b 0x7c39c803d0e2a) (w 0x165448b801f8d56 0x7a01ec8e70d56 0x173c1c1401f802e 0x206120808080b7))))) (q (q (q (q (w 0x51a041c337032d 0xa4c4d5408d8736 0x356299817e8163 0x3e2073c4f51349) (w 0x4c40dd40e983ce 0x1d6182807481df 0x207cc2c70421 0x7fc000410983ee)) (q (w 0x43e10080008217 0x2089c4e30001 0x15c000405980b2 0x4660c7800080af) (w 0x2090c1610001 0x13dc01940018312 0xf601e80428067 0x2cc12180a9095d))) (q (q (w 0x1aea054c2db0012 0x24443544123816a 0x12ba054c07f0152 0x132a09ec07f0b32) (w 0xb6c297890705ae 0xc43d1413f8d5a 0x2cc43886a88287 0x1a243d58122828f)) (q (w 0xca2091c69f0596 0x3fc091838913da 0x137c06f84fd0446 0x5540a387a3007a) (w 0x1ab42b6898c829b 0x10c421d897900da 0x3fc344838908ee 0xb2c0518223088a)))) (q (q (q (w 0x2cc35480090d3e 0x255c356414f807a 0x5360a7814c82ab 0x11144e8898d0d59) (w 0x25e4036856d0266 0xb2c23b84310146 0x1aa41d780090d3e 0x1e8c26f88e50166)) (q (w 0x37a0a3c03d028e 0x2bc05184450246 0xb2c20b81238d12 0xe2401e88e50d3e) (w 0x10d40aa414f828e 0x1a7c165812282ab 0x11d42b1826b02aa 0x5340a38389029e))) (q (q (w 0xf4055801b11ca 0x5240544123821e 0x48c054c6a7027a 0x2cc35482db0012) (w 0xb6c00480a88247 0x210a054c0b30d52 0x1334436852308da 0xf405285ab027e)) (q (w 0x1004345413d85b6 0x16fc4a080070bba 0x1b0424581d302e2 0xb2c43f8153027a) (w 0x2bc05983cd0d3e 0x1aec451816d0146 0x2a409180d7016a 0x93c2684007807a)))))) (q (q (q (q (q (w 0x1b0405285ab05ce 0x9b426289e503a6 0x5b4003826b04e2 0x35c05a86bb1146) (w 0x49c36480af0146 0x1a7c1658123023e 0xf4055801b05b6 0x2a600483c2800f)) (q (w 0x1aa400380f70d85 0x2b1c35d40078166 0x1c3578295054a 0x9ac08782c881ef) (w 0x2bec4a388428247 0x1754356843104d6 0xe74102872f008a 0x9ea022c629007a))) (q (q (w 0x1ab421888430a46 0x18a401e88bb0906 0x1ab429589c8807b 0x21c39181c30d6e) (w 0xc042b688ef05c2 0x272c1a082ff05f6 0xe1c1c983990652 0x15408782c9007a)) (q (w 0x3dc02286c900d6 0x1a7c16586a709be 0x28c05780070d5e 0x4ec314800900da) (w 0xfcc3d180ab0036 0x614360403d8152 0x12bc25889350a9a 0xe8416c81490296)))) (q (q (q (w 0x22dc01e85990792 0xb6c00486290276 0x2ac00d80070d5e 0x16cc00481248037) (w 0x239c0a1801b000e 0x1b2004c043000f 0x2bc502401b805e 0x1eea017c03f05fe)) (q (w 0x16404a403d8166 0x12b2022c0630212 0x2f2a031c51305da 0x2e4050406d818a) (w 0x231c25c88a2812b 0x202050c565018a 0x2061e689a90016 0x562054c4170461))) (q (q (w 0x193c32d839f0046 0x123c090852c8173 0x44c01b40f78226 0x12fc41c4037811e) (w 0x218c2f9882f1086 0x872084c5bb0916 0x8bc37841138872 0x4862d3871d0156)) (q (w 0x10a092c5a7045d 0x4c00f41218242 0x2b459b401f801a 0x64004413d814a) (w 0x2b32007c00f002a 0x27642548a3111e2 0x73c50482630afe 0x164c28885d3003e))))) (q (q (q (q (w 0x4143be401580fe 0x17408287748033 0x113c0ce8a74803f 0xc442ff837b0b4e) (w 0x4fe22783af07da 0x1dd20a1c13b12d9 0x4ec10d41478166 0x52e1f6835e8293)) (q (w 0x1c20a6c3ed0389 0x29429980ad01aa 0x1c60878149091e 0x3563ba81d70eed) (w 0x160452c8a0307c1 0x53e2d385fd0bfe 0x3a0aac4010805 0x4c004415780f2))) (q (q (w 0x53a006c017001a 0x1df2009c2ad08c6 0x9843764017816a 0x3842d385ed0156) (w 0x18cc531414f8086 0x1eb417f84dd0c26 0x10c0a780b30f66 0x8d405e800e829f)) (q (w 0x273205ec52f0c26 0x189c05e415d8b4a 0x43c309852f014a 0x15c068804c817b) (w 0x2d6a026c30f014e 0x158423685dd1542 0x1b5c57c80c901be 0x28c45181c9140a)))) (q (q (q (w 0x2f40a7415f815e 0x294006824882c3 0x3241584163829e 0x10c405780a31146) (w 0x82406780c5158e 0x5843d681630eea 0x2940708789096a 0x27640d040c9829e)) (q (w 0x115c46e880f02ba 0x121c052852f0b4a 0x3240cd40cf8c22 0xae43c240c981c2) (w 0x11e2d3804681c3 0x16407d80e5000d 0x42c537806700ae 0x53e05586fc800f))) (q (q (w 0x3c20aec445064d 0xf6c189811d0022 0xe6c02240038006 0x104c00486c71562) (w 0xfac05d80d1019a 0x16e40a788690006 0x4c16785fd001e 0xebc1568395024a)) (q (w 0x67c30980c9008e 0x48400685a71372 0x463d588a28007 0xe02180bd0005) (w 0x4e0ca80e70a05 0x242022c10d027d 0xbbc0a68045001a 0x3242d380030c22))))))) (q (q (q (q (q (q (w 0x23c54b400388c6 0x11e05987bc808b 0x226a048c1570125 0x161c03c83970216) (w 0xd0c27e800f009e 0x3cc3dd842f10fa 0x5ca049c7890f6a 0x2d43ba80bd847e)) (q (w 0x1e243da88e513a2 0x34605980030f7a 0x2460958a6f0121 0x1eac1db80cb0ee9) (w 0x16406f80af0012 0x42c048804f00ae 0xe3c1c586d313a2 0x24c43e8479070e))) (q (q (w 0x10ec21a80d10f76 0x2cc3de87890f6a 0x187c11b40938006 0x32c05487ba8197) (w 0x4dc05a81110eea 0x11d41c383890da6 0x1e24049847713b6 0xc05987bd0f6a)) (q (w 0x3a049ca99001a 0x42c5378091072e 0xa6414285f68123 0x1eec14684fa8153) (w 0x21f402b809081a3 0xbc2068c7bb01a2 0x9419487ab00a2 0x197c30083670caa)))) (q (q (q (w 0x210c12882310cb6 0x3442dd84170056 0x11c423681e90152 0xc3de87890f6a) (w 0x1b4c05a87750412 0x20b2012c11f024e 0x32c04880010162 0x2a6006810b10fa)) (q (w 0x2144058c0ed1695 0x16ec0e5802b00de 0x11bc21a80a90f76 0x2d43ba87890f6a) (w 0x18fc08f81270da6 0x32e00187bd004a 0xff42ab81190121 0x210c11885050a46))) (q (q (w 0xe1c05487bb1116 0x9431f80cb08e6 0x1b4c08580b50eea 0x1ef43da8789024e) (w 0x24c08f80030166 0x12c25640259532 0x12e28a807b01a6 0x23bc025812d1661)) (q (w 0x1ecc2d5848f027a 0x164c1ef407b801a 0x1ec3768a9f0f76 0x1ecc2d5848f027a) (w 0x2cc3de878f09ba 0x34001802509ae 0x1ee0958090804b 0x15fc29c81a7001d))))) (q (q (q (q (w 0x2824288855d0aaa 0x11b411f87d48127 0x10ec21a8423066a 0xbf418182648153) (w 0x4b415482c88197 0x34e006840c81a3 0xea049c5c70125 0xc401c803101a6)) (q (w 0xa34068828081cf 0x187c068c10f001a 0x236c0f3811681e3 0x1e8405440f381ca) (w 0x3ca054cbcb0fe6 0x3ce006812d019a 0x16ac4ea80f70011 0x21dc416410d875e))) (q (q (w 0x3409680f90592 0xc1c05e86888223 0x18402c80ee817b 0x3be006812d1772) (w 0x39446d80e901f5 0xc6a072c00d025a 0x234048882d123e 0x2403980570506)) (q (w 0x1b64077894501ca 0x1fcc09680bd024e 0x1f5c5e5800d0f42 0x1bec20b84230152) (w 0x2463eb87ff084e 0x4b41cd80670129 0x39c0484067801a 0x23455f40918062)))) (q (q (q (w 0x49437d408d809e 0x1f5c07387ff084e 0x3401880911002 0x17408287828123) (w 0x10ac0a587b8812b 0x18a404a87ff0df6 0x53401c40958122 0x18a404a80a98276)) (q (w 0xdda048c0310122 0x46c4a2806100b2 0x186085812d00f2 0x251404ac0e50011) (w 0xc6c03980bd81de 0x4b448f8061001e 0x19e03380bc80c3 0x9c432f406180c2))) (q (q (w 0xe2c4e8407384da 0x8fc318847508f2 0x20043d087f30122 0x1b42048c00d024a) (w 0x20b42628065133e 0x1b64033806103ce 0x2bc0518091024e 0xec096810f0fae)) (q (w 0x6a2030cbcb001a 0x344164065801a 0x24600688ee80cf 0x244a05ec00d1229) (w 0x3446640e7801a 0x42e0068a1a81f7 0x83a08bc00d07bd 0x340744119801a)))))) (q (q (q (q (q (w 0x3e600680f881d3 0x2da08dc00d03cd 0x3403840b7801a 0x476006814880e3) (w 0x19a006c00d019d 0x2a401d404b8096 0x18601880610c52 0x2a6247808f15a9)) (q (w 0x1f243f684390051 0xe4c5cb40cf80c2 0x10c40144121866e 0x2c72014c06109d2) (w 0x1b440358b630036 0x48401483991672 0xe74014401b8c52 0x20cc3f6803b0036))) (q (q (w 0x6e40080cf0fae 0x1f5c06f8007167d 0x2440468537149e 0x4b41a989570da2) (w 0x184c08780ab0df6 0x6e00d82ad072a 0xa621c80a50181 0x39c4a480a50215)) (q (w 0xa44008613016e 0x1f243c180ab0df6 0xa600d80b500c2 0x29408780f70221) (w 0x4e403586d08077 0x23631481210286 0x3e42ae81bf0205 0x2ce422580830732)))) (q (q (q (w 0x2ac37d803b011a 0x18a403087c91352 0x1f5c41980a5021e 0x1b401c801b0052) (w 0x47200dc0610f92 0x21fa014c629175e 0x23c465403982a6 0x3d42bf810080c3)) (q (w 0xae454b84cd102a 0x23c07d406d811e 0x306083840e811b 0x8a408b80671765) (w 0x6e018801a819f 0x13c02a807b0db5 0x13e0498a088063 0x42049c1cd0981))) (q (q (w 0x8b4374865f0e9e 0x191a073c23f0023 0x10d41e580e30f56 0x170c0f4829704be) (w 0x21fc011822d0dd2 0x8e10480a30156 0x5142b589770759 0x4ca071c1590c9a)) (q (w 0x40e4ed80fb8862 0x41e18180510651 0x824062815f158d 0x48612087ee8223) (w 0x2e37e800b0ddd 0x7e059801f0f75 0x17602e81050f0d 0xec4344867b064d))))) (q (q (q (q (w 0x364147805e820b 0x202406d884a81b3 0xe3419240db8ce6 0x192c076c0ed0252) (w 0x72c5548108824b 0x1fd455281050ad2 0xcd405780ab02b6 0x1d4279831d0d12)) (q (w 0x6c40682ff09ba 0x2ac06986f480eb 0x34c36341058fde 0x33a084c6db0156) (w 0x33e30f85950262 0x40e093838f0205 0x25c37883af0b56 0x3ea04bc0550156))) (q (q (w 0xf4c4ed83af0b56 0x2143ec87cb149a 0x21604b80d300aa 0x2f415e80ad030d) (w 0x3ca04bc10f019e 0x3bc007800908b6 0x26840268131000e 0x42404b87cb0dfa)) (q (w 0x21608280ab010a 0x6c3e880250f85 0x1ebc01287ac815b 0x21405ec0b30036) (w 0x18a40a58004810b 0x1fba07dc085019f 0x3ec00f4105803a 0xc3e14085810a)))) (q (q (q (w 0x9c3e640fb8fe2 0x1f6c01287cc804f 0x1e1a095c01b0192 0x1bda098c7770006) (w 0x1f4c01280d30156 0x6c15080ac8267 0x4dc0828018826f 0x27ea00cc01b0a16)) (q (w 0x10c44e883eb0696 0x276c23c80bb0f56 0x154093838f0826 0x41406986f0820b) (w 0xebc2d580970212 0x1e2c40e81ce812f 0x187c05780ab012e 0x21437480190036))) (q (q (w 0x16c041800e812f 0x123c03e813d00ca 0x25c3ca805b8772 0x21400c85ab0036) (w 0x34c3774065816a 0x2f403287cb0156 0x11444e2810c80cb 0x14c3e5879507da)) (q (w 0x187400a40838036 0xf4020801a802b 0x21400c80650106 0x1dcc01684528033) (w 0x129c1bc8694805b 0x171430387c11482 0x1f2a016c02d0006 0x1f6a020c8030006)))))))) (q (q (q (q (q (q (q (w 0xeec064809b004a 0x6c26f8041005a 0xc00a8772805b 0xb4020809f00a6) (w 0x45a00ac01b01f6 0x16ac2478593027a 0x1fa43e287f70fbe 0x21426f80150032)) (q (w 0x1843c240158036 0x6c1e681210516 0xa54038800a8033 0x48456380ab0c52) (w 0xb61e6820d0036 0x14c444680490119 0x1e142d680a9006e 0x1f64106807d005a))) (q (q (w 0xf3409080a50032 0x3e4164402d8036 0xa54005810f006f 0x2b1c05586291056) (w 0x643ec820d0f0a 0x6c1e68121014a 0x54040802d016a 0x25c44cc400b8036)) (q (w 0x2b1c06382950afe 0x48429785a5014a 0x40200cc01b079a 0x20542bf80e101ea) (w 0x1e140478045099a 0x200c2d2852f0032 0x6c1e68121014a 0x6c00a80810016)))) (q (q (q (w 0x56057875a8017 0x178c29584350229 0x662dd88e512f6 0x2bc051847101c5) (w 0x8242dd887f10da 0xcc4408402d8056 0x28c022c687131e 0x1cc0cc81410ad6)) (q (w 0x1adc00c802d04da 0x1bc01582090172 0x21c35b402d8b76 0x1bc0158019047e) (w 0x9742f140198b76 0xfc18e8329139e 0x199400886bf01ba 0xf2c45182970132))) (q (q (w 0x6600c80d7015e 0xac037802d09be 0x1f44056877d0776 0x1ba400d85bb0fd2) (w 0x275407980088093 0x16ac1d780f70862 0x1f143ef896f0dee 0xb61dd80ab005a)) (q (w 0x174c49c822312a1 0x137c00c801b09be 0x6c037802b005a 0x12437480bd0b76) (w 0xb62d5805a8033 0x7a428383ff04f1 0x14e28181cb052e 0x178a02dc0af01cd))))) (q (q (q (q (w 0x974445833507fe 0xc741948327092a 0x114451803f0ad6 0x2bc05180d70022) (w 0x192402d812900aa 0x196c0cc865f0d7e 0x1f3c26f80530cca 0x82402483bb005a)) (q (w 0x16ec03786e90056 0x6405587bf0fa6 0x4600580bd0036 0x28c00ccab5092d) (w 0xe7c28181cb01fe 0x16ec4bd826d0416 0x9c42848afa807f 0x1860778008808b))) (q (q (w 0x19635c89d10bc5 0x194318803500d1 0x70c04880af0146 0x23944bd803f01b6) (w 0xb1409683bb0b76 0x1ba4016877b008a 0xd600d8777004a 0xfe00480cd01c9)) (q (w 0x49c367804d01de 0x1ddc2a08779006a 0x2d400580490022 0x53405987b28023) (w 0x1f0c37a812f0c52 0x2c140a640358156 0x19623486290093 0x1ec4038811b0095)))) (q (q (q (w 0x2a640598629014a 0xda025c011006a 0xf2c314810f052a 0x2bc54c87ab023e) (w 0x124c029865f00b6 0xac23485d30096 0xd405285bb00de 0x2ac032800b0022)) (q (w 0x2c1449d40358022 0x7944258629021e 0xd43da84f70dee 0x2c055800500ca) (w 0x51a01ac01108d2 0xa2025c6290296 0xa6314855b145e 0x1ba401a804b0eed))) (q (q (w 0x3b2008c0b50022 0x10fc221864b00a2 0x26431b80eb005e 0x28c0f688a3002a) (w 0x2b1c03787d3015e 0xa2c055802b018a 0x3bc04a40358b76 0x2ec06084cf014e)) (q (w 0x5429186cf052a 0x2ae409689db1012 0x15043bc80a50872 0x17b400580350efa) (w 0xd63748011079a 0x16ec04c81250885 0x18a4091404b8056 0x3ac08f804b1272)))))) (q (q (q (q (q (w 0x2814017843f00a2 0x7b44518015052a 0x2b1c03780af0146 0x16ec2e980ab018a) (w 0x1ac007401588d2 0xec1ce83930732 0x174c05586e70052 0x2740878629014a)) (q (w 0xd423480150efa 0xf3400d800b0dd2 0x182008c0b50022 0x1bfc36e804d11b6) (w 0x5608789310f9a 0x52014c0550205 0xb43b9802901f2 0x16ac1d786ff025a))) (q (q (w 0x174c01280a50006 0x5600d80ab004e 0x18a409d814d008d 0x2ac37f80150fb6) (w 0x2c00d80270006 0x5600d801101f6 0x1fec3d481111645 0x1bfc03880368053)) (q (w 0x1e1c56380ab052a 0x1f6c31480b5026a 0x1fc4052810f0052 0x44400b40298ba6) (w 0x5e3f487970fa2 0x31c2b885850789 0x1694052801b0192 0x42c4ab402d8a5e)))) (q (q (q (w 0x2942a0810f016e 0x1694297802d00da 0x16cc1fc8017014a 0xf34008800b0036) (w 0x4740db4017802a 0x18444f5810f055a 0xa400b800d08ae 0x2e00a80110016)) (q (w 0x15741ba804f0a85 0x165403f85110aaa 0x27440aa8474801b 0x28c3ea8631066a) (w 0x1ba405789f509fe 0x824245853d045a 0xe2008c01b09ba 0xa5c16489ff04d6))) (q (q (w 0x28c06b83cb052a 0x1bcc008811f015e 0x12d437e861f001a 0x82426e81c70bda) (w 0x6c055822d0dd2 0xe3c045400d821e 0x215c23b401580aa 0x13f405d89d101d2)) (q (w 0x24403b812d01be 0xc422d831a802f 0x5436d8077002e 0x8b4374823f0c62) (w 0x5e048812d021e 0x3f402b8059007d 0xf4c06b88a302da 0x5440d681b1002e))))) (q (q (q (q (w 0x9ac011887f13fe 0x17b425a81190592 0x2c10484dd038e 0x4b4087822d0dd2) (w 0x1fc00d802501a6 0x2382014c0a3015e 0x3c06f807908c2 0x5426286db0062)) (q (w 0x6c40318067002e 0xb340a881ab035a 0x8b437484dd10fe 0x124c01280d3025a) (w 0x6c104823f00fe 0x55425b85f0802b 0x274406584750b82 0x131401884fd00be))) (q (q (w 0x18c4340801504d6 0x82426e823f0faa 0x4b41dd822d0dd2 0x124c00d802501a6) (w 0x85a00ac0a3015e 0x1314004800f019a 0x3f4163805700b2 0x403d4009825a)) (q (w 0x54443f826b098a 0x228c14a816d0012 0xf4c06b80070796 0x2c03f8029002a) (w 0x94069812d021e 0x6bc43f40018036 0xf2c14b89ff02a6 0x4405780a301ae)))) (q (q (q (w 0x82426e81c70916 0x1e11686e90036 0x9406980010fc9 0x94003800d0036) (w 0x1bba000c01b0016 0x2ac00087cb01e2 0x2ac06886f08003 0x600087d90c3e)) (q (w 0x1e01280b501a9 0x2bac00380d3017d 0x400d800b09ba 0x1fda000c0010bd6) (w 0x6c00087c50266 0x74067803c8003 0x2fc568801e800f 0x60008005000e))) (q (q (w 0x4aa003c0b50261 0x25c4001805d0c0a 0x6c0008041004e 0x2613680228003) (w 0x71c006c209160d 0x28d4015820909ba 0x2600d80090b76 0x28c3ea80b30d19)) (q (w 0xccc27b82071082 0x16ec51a84dd0012 0x149420240098036 0x72c4cb8193069e) (w 0x2cc006826d0a06 0x2ac51a80090fa6 0x137410481c70056 0x222004c5bb0036))))))) (q (q (q (q (q (w 0x19cc31b88090606 0x2392006c4dd0cc6 0x32a007c38b0162 0x212c42182ab086a) (w 0x13742dd800f0a4e 0x6400940118036 0xe7c28181cb082e 0xec40ae40138416)) (q (w 0x2a8420b80cb0d12 0x2bc05982c1008a 0x13742dd800f0146 0x44009800d0036) (w 0x2bc05982c1058a 0x13742dd800f0146 0x40048a870036 0x2c00485eb0016))) (q (q (w 0x102c13c40098002 0xa5c0c981e9069e 0x27fc13685030396 0x2cc05780a30f6a) (w 0x2ac51a8b05029a 0x137410481c70056 0x18a423485bb0036 0x2ac0248a62801b)) (q (w 0x14314800d0166 0x4005800908d2 0x143420b85d8800b 0x243c47286b30196) (w 0x35c3d587c70986 0x27fc0e9816f050a 0x28c057801b09ba 0x41c24c40098412)))) (q (q (q (w 0xd3c009838913f2 0x9b41cf85030396 0x2cc00d84dd0012 0x82004c2090146) (w 0x12f4340833506c6 0x54c29e80cb0faa 0x21fc2af85bd0846 0x2413883bd1552)) (q (w 0x824059801b09ba 0x18a409d814c8013 0x1f6c0048006801b 0x2ac3de86ff001a) (w 0xc3d487fb0166 0x2c0008005004e 0x149413b40018036 0x10e4089888711fe))) (q (q (w 0xbfc27c880d09ba 0x6a001c01b09e6 0x75c001807504fe 0x8cc17f84f909ba) (w 0x257401940038036 0x23fc45582ab0752 0x31456380a1118e 0x6c40682ff09ba)) (q (w 0xdac0498032800b 0x241445585650752 0x203417f84dd11fe 0x21c58f40078036) (w 0x1400380c301b2 0x75c17f8003015e 0x44c1801b09ba 0x10c00d800b09ba))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h10 h12 h20 h28 h32 h36 h44 h58 h59 h64 h79 h92 h96 h100 h110 h120 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2508504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4166,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u120 (R u96 Z1226 96) 120),(R u37 Z2281 37),Z3262⟩,⟨(R u79 Z346 79),Z1536,(R Z2484 u110 110),Z3641⟩,⟨(R (R Z722 u74 74) u110 110),(R u36 Z1774 36),(R u101 (R u85 Z2745 85) 101),(R Z3981 u20 20)⟩,⟨Z983,(R u101 Z1999 101),(R u121 Z2940 121),Z4060⟩⟩,⟨⟨(R u1 Z39 1),(R u10 Z1294 10),Z2342,(R u96 Z3306 96)⟩,⟨(R u12 (R u10 Z460 10) 12),(R u96 Z1583 96),(R (R Z2567 u58 58) u178 178),Z3752⟩,⟨(R u12 Z788 12),(R u36 Z1831 36),Z2804,Z4002⟩,⟨(R u85 Z1064 85),Z2064,(R u121 Z3027 121),Z4097⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1376 92),(R Z2404 u15 15),Z3415⟩,⟨(R u12 Z520 12),(R u96 (R u92 Z1639 92) 96),(R (R Z2618 u59 59) u179 179),Z3854⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),Z2852,(R Z4021 u20 20)⟩,⟨Z1128,(R Z2164 u110 110),(R u57 Z3117 57),Z4125⟩⟩,⟨⟨Z284,(R u85 Z1475 85),(R u79 Z2426 79),Z3522⟩,⟨Z618,(R u36 Z1724 36),(R u120 Z2674 120),Z3942⟩,⟨Z925,(R u37 Z1960 37),(R u57 Z2924 57),Z4041⟩,⟨(R u85 Z1171 85),Z2217,(R Z3205 u110 110),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1239 57),(R u37 Z2290 37),Z3293⟩,⟨(R Z378 u136 136),(R u96 Z1540 96),Z2488,Z3665⟩,⟨(R u79 Z753 79),Z1791,Z2771,Z3985⟩,⟨(R u92 Z1029 92),(R u36 Z2016 36),(R u121 Z2944 121),Z4081⟩⟩,⟨⟨(R u65 Z62 65),(R u92 Z1325 92),Z2346,(R u120 (R u96 Z3310 96) 120)⟩,⟨(R u12 (R u10 Z470 10) 12),(R u96 (R u79 Z1587 79) 96),Z2588,Z3765⟩,⟨(R (R Z801 u15 15) u32 32),(R (R (R u36 Z1843 36) u44 44) u164 164),(R Z2827 u56 56),Z4006⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2076 57),(R u121 Z3038 121),Z4101⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1424 92),Z2411,Z3470⟩,⟨Z532,(R u96 Z1656 96),Z2639,Z3899⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1908 37),(R u120 Z2893 120),(R Z4026 u20 20)⟩,⟨(R u21 Z1140 21),(R (R Z2168 u74 74) u110 110),(R u121 Z3138 121),Z4130⟩⟩,⟨⟨Z290,Z1496,Z2435,Z3560⟩,⟨(R u79 Z648 79),Z1729,Z2682,Z3947⟩,⟨Z932,(R u37 Z1971 37),(R u57 Z2928 57),Z4045⟩,⟨(R u96 Z1213 96),Z2221,(R Z3209 u110 110),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1256,(R u101 Z2322 101),(R u120 Z3298 120)⟩,⟨Z403,Z1545,Z2537,Z3689⟩,⟨(R u79 Z764 79),(R Z1813 u100 100),(R u120 Z2790 120),Z3992⟩,⟨Z1038,(R Z2035 u56 56),(R u121 Z2975 121),Z4086⟩⟩,⟨⟨(R u65 Z71 65),Z1355,Z2382,Z3321⟩,⟨(R u12 (R u10 Z474 10) 12),Z1592,Z2592,Z3810⟩,⟨(R u96 (R u79 Z811 79) 96),(R u37 Z1879 37),(R u120 Z2838 120),Z4012⟩,⟨(R u21 Z1082 21),(R u121 Z2096 121),Z3050,Z4116⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u96 (R u92 Z1431 92) 96),(R u79 Z2415 79),Z3491⟩,⟨(R u79 Z556 79),(R u37 (R u1 Z1677 1) 37),Z2644,Z3905⟩,⟨Z883,(R u101 Z1932 101),(R u120 Z2902 120),(R Z4031 u20 20)⟩,⟨(R u21 Z1144 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3155,Z4134⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1518,Z2450,Z3606⟩,⟨(R Z669 u69 69),Z1758,(R Z2697 u100 100),Z3952⟩,⟨Z956,(R u101 Z1985 101),(R u121 Z2932 121),Z4051⟩,⟨(R u120 (R u96 Z1217 96) 120),Z2255,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1277 121),Z2333,Z3302⟩,⟨(R u10 (R u1 Z408 1) 10),Z1571,Z2560,Z3706⟩,⟨(R u79 Z774 79),(R u36 Z1821 36),(R u120 Z2794 120),Z3998⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2051 120),(R u121 Z2980 121),Z4090⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2388,Z3327⟩,⟨(R u10 Z484 10),(R u79 Z1598 79),Z2610,Z3821⟩,⟨Z818,(R u101 Z1891 101),(R u120 Z2842 120),Z4016⟩,⟨(R u85 Z1107 85),(R u121 Z2109 121),Z3105,Z4121⟩⟩,⟨⟨Z179,Z1447,Z2420,Z3505⟩,⟨(R u12 (R u10 Z567 10) 12),(R u101 (R u65 Z1703 65) 101),Z2649,Z3915⟩,⟨(R Z906 u20 20),(R u101 Z1941 101),(R u120 Z2909 120),Z4036⟩,⟨(R u85 Z1166 85),Z2201,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4139⟩⟩,⟨⟨(R u79 Z335 79),(R u96 Z1527 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3612⟩,⟨Z705,Z1765,(R u37 (R u21 Z2719 21) 37),Z3956⟩,⟨Z971,(R u101 Z1995 101),(R u121 Z2936 121),Z4056⟩,⟨(R u120 Z1221 120),(R (R Z2274 u76 76) u100 100),Z3258,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4167,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u120 Z1227 120),(R u37 Z2284 37),Z3263⟩,⟨(R Z349 u69 69),(R u96 Z1537 96),(R Z2485 u110 110),Z3644⟩,⟨(R (R Z723 u74 74) u110 110),(R u36 Z1775 36),(R u101 (R u85 Z2746 85) 101),(R Z3982 u20 20)⟩,⟨Z988,(R u101 Z2000 101),(R u121 Z2941 121),Z4062⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),(R u10 Z1305 10),Z2343,(R u120 Z3307 120)⟩,⟨(R u12 (R u10 Z462 10) 12),(R u96 Z1584 96),Z2577,Z3753⟩,⟨(R u12 Z790 12),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2806,Z4003⟩,⟨(R u85 Z1065 85),(R u57 Z2067 57),(R u121 Z3028 121),Z4098⟩⟩,⟨⟨(R u65 Z126 65),Z1393,(R Z2406 u15 15),Z3417⟩,⟨(R u12 Z521 12),(R u96 (R u92 Z1643 92) 96),(R (R Z2619 u59 59) u179 179),Z3866⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,Z2858,(R Z4023 u20 20)⟩,⟨Z1129,(R (R Z2165 u74 74) u110 110),(R u57 Z3118 57),Z4126⟩⟩,⟨⟨Z285,(R u85 Z1482 85),(R u79 Z2427 79),Z3524⟩,⟨(R (R Z640 u5 5) u15 15),(R u36 Z1726 36),Z2677,(R Z3943 u20 20)⟩,⟨Z927,(R u37 Z1961 37),(R u57 Z2925 57),Z4042⟩,⟨Z1180,Z2218,Z3206,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1242 57),(R u37 Z2291 37),(R u96 Z3294 96)⟩,⟨(R Z379 u136 136),(R u96 Z1541 96),(R u57 Z2490 57),Z3666⟩,⟨(R u79 Z754 79),Z1808,(R Z2774 u56 56),Z3986⟩,⟨Z1031,(R u36 Z2022 36),(R u121 Z2945 121),Z4082⟩⟩,⟨⟨(R u65 Z65 65),(R Z1339 u74 74),Z2348,Z3317⟩,⟨(R u12 (R u10 Z471 10) 12),(R u96 Z1588 96),Z2589,Z3769⟩,⟨(R u79 Z805 79),(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z2829 u56 56),Z4007⟩,⟨Z1076,(R u57 Z2080 57),(R u121 Z3039 121),Z4102⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u92 Z1425 92) 96),(R u79 Z2412 79),Z3473⟩,⟨(R u79 Z550 79),Z1659,Z2641,(R Z3900 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),(R u120 Z2895 120),(R Z4027 u20 20)⟩,⟨(R u21 Z1141 21),(R (R Z2169 u74 74) u110 110),(R u121 Z3143 121),Z4131⟩⟩,⟨⟨(R Z296 u69 69),Z1500,Z2437,Z3598⟩,⟨Z651,Z1737,(R u120 Z2684 120),Z3948⟩,⟨Z934,(R u37 Z1972 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4047⟩,⟨Z1214,Z2222,(R Z3210 u110 110),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1265 121),(R Z2325 u110 110),(R u120 (R u96 Z3299 96) 120)⟩,⟨Z404,Z1546,Z2541,Z3697⟩,⟨(R u79 Z771 79),(R Z1814 u100 100),(R u120 Z2791 120),Z3995⟩,⟨(R u21 Z1044 21),(R u120 Z2045 120),(R u121 Z2977 121),Z4087⟩⟩,⟨⟨(R Z87 u74 74),Z1358,Z2383,Z3322⟩,⟨(R u12 (R u10 Z475 10) 12),(R u79 Z1595 79),Z2593,Z3813⟩,⟨(R u79 Z812 79),(R u37 Z1885 37),(R u120 Z2839 120),Z4013⟩,⟨(R u21 Z1083 21),(R u121 Z2100 121),Z3052,Z4117⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u96 (R u92 Z1433 92) 96),Z2416,Z3496⟩,⟨(R u79 Z557 79),(R u37 (R u1 Z1678 1) 37),Z2645,Z3907⟩,⟨Z901,(R u101 Z1934 101),(R u120 Z2906 120),(R Z4032 u20 20)⟩,⟨(R Z1154 u151 151),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3158,Z4135⟩⟩,⟨⟨(R u79 Z331 79),Z1519,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3608⟩,⟨Z671,(R Z1760 u100 100),Z2700,Z3953⟩,⟨(R Z957 u20 20),(R u101 Z1986 101),(R u121 Z2933 121),Z4052⟩,⟨(R u120 Z1218 120),Z2261,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4156⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1280 121),Z2335,(R u96 Z3303 96)⟩,⟨(R u10 (R u1 Z415 1) 10),(R (R Z1574 u15 15) u32 32),(R (R Z2562 u58 58) u178 178),Z3742⟩,⟨(R u79 Z775 79),(R u36 Z1822 36),(R u120 Z2795 120),Z3999⟩,⟨(R u85 Z1060 85),(R u120 Z2053 120),(R u121 Z2981 121),Z4092⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2390,Z3328⟩,⟨Z512,(R u79 Z1599 79),Z2613,Z3823⟩,⟨(R u96 Z819 96),(R u101 Z1892 101),Z2849,(R Z4017 u20 20)⟩,⟨(R u85 Z1108 85),Z2117,(R u57 Z3106 57),Z4122⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u21 Z1449 21),(R u79 Z2421 79),Z3517⟩,⟨(R u12 Z570 12),(R u101 (R u65 Z1704 65) 101),(R u36 Z2650 36),Z3916⟩,⟨Z921,(R Z1957 u110 110),(R u120 Z2910 120),Z4037⟩,⟨(R u85 Z1167 85),Z2203,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4140⟩⟩,⟨⟨Z336,(R u96 Z1529 96),Z2479,Z3613⟩,⟨(R (R Z719 u74 74) u110 110),(R u36 Z1770 36),(R u37 (R u21 Z2720 21) 37),Z3958⟩,⟨Z972,(R u101 Z1996 101),(R u121 Z2937 121),Z4057⟩,⟨(R u96 Z1222 96),(R (R Z2275 u76 76) u100 100),Z3259,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 (R u96 Z1228 96) 120),(R u37 Z2285 37),Z3291⟩,⟨Z353,(R u96 Z1538 96),Z2486,Z3661⟩,⟨(R u79 Z751 79),Z1782,Z2753,Z3983⟩,⟨(R u92 Z1017 92),Z2009,(R u121 Z2942 121),Z4063⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2344,(R u120 (R u96 Z3308 96) 120)⟩,⟨(R u12 (R u10 Z463 10) 12),(R u96 (R u79 Z1585 79) 96),Z2583,Z3755⟩,⟨Z792,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2823,Z4004⟩,⟨(R u85 Z1066 85),(R u57 Z2070 57),(R u121 Z3036 121),Z4099⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u92 Z1421 92) 96),(R Z2408 u15 15),Z3418⟩,⟨(R u12 Z522 12),(R u96 (R u92 Z1644 92) 96),Z2630,Z3868⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),(R u120 Z2887 120),(R Z4024 u20 20)⟩,⟨(R u21 Z1131 21),(R (R Z2166 u74 74) u110 110),(R u121 Z3132 121),Z4127⟩⟩,⟨⟨Z287,(R u85 Z1490 85),(R u79 Z2428 79),Z3525⟩,⟨(R u79 Z645 79),(R u36 Z1727 36),(R u120 Z2678 120),Z3944⟩,⟨Z929,(R u37 Z1969 37),(R u57 Z2926 57),Z4043⟩,⟨Z1182,Z2219,(R Z3207 u110 110),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1248 57),(R Z2299 u173 173),(R u120 Z3295 120)⟩,⟨Z400,(R u96 Z1542 96),Z2511,Z3668⟩,⟨(R u79 Z756 79),Z1809,(R Z2776 u56 56),Z3989⟩,⟨(R u92 Z1033 92),(R u36 Z2024 36),(R u121 Z2973 121),Z4083⟩⟩,⟨⟨(R u65 Z67 65),Z1341,Z2351,Z3318⟩,⟨(R u12 (R u10 Z472 10) 12),(R u96 (R u79 Z1589 79) 96),Z2590,Z3773⟩,⟨(R u96 (R u79 Z806 79) 96),(R u37 Z1873 37),(R Z2830 u56 56),Z4008⟩,⟨(R u21 Z1077 21),Z2086,(R u121 Z3040 121),Z4114⟩⟩,⟨⟨Z139,(R u96 (R u92 Z1427 92) 96),Z2413,Z3488⟩,⟨(R u79 Z551 79),(R u37 (R u1 Z1666 1) 37),Z2642,Z3901⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),(R u120 Z2897 120),(R Z4028 u20 20)⟩,⟨(R u21 Z1142 21),Z2170,(R u121 Z3144 121),Z4132⟩⟩,⟨⟨(R Z298 u69 69),Z1507,Z2439,Z3603⟩,⟨(R u79 Z657 79),Z1755,(R u120 Z2686 120),Z3950⟩,⟨Z936,(R u37 Z1974 37),(R u121 Z2930 121),Z4048⟩,⟨(R u120 Z1215 120),Z2250,Z3211,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1271 121),Z2330,(R u96 Z3300 96)⟩,⟨Z405,Z1553,Z2547,Z3701⟩,⟨(R u79 Z772 79),(R Z1815 u100 100),(R u120 Z2792 120),Z3996⟩,⟨(R u21 Z1046 21),Z2046,(R u121 Z2978 121),Z4088⟩⟩,⟨⟨Z88,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2385,Z3323⟩,⟨(R u10 Z476 10),(R u79 Z1596 79),Z2594,Z3816⟩,⟨(R u96 (R u79 Z813 79) 96),(R u37 (R Z1888 u5 5) 37),(R u120 Z2840 120),Z4014⟩,⟨(R u21 Z1085 21),(R u121 Z2102 121),(R u92 Z3098 92),Z4118⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u96 (R u92 Z1438 92) 96),(R u79 Z2417 79),Z3500⟩,⟨(R Z562 u76 76),(R u101 (R u65 Z1692 65) 101),Z2646,Z3908⟩,⟨Z903,(R u101 Z1937 101),(R u120 Z2907 120),(R Z4033 u20 20)⟩,⟨(R u85 Z1156 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3166,Z4136⟩⟩,⟨⟨Z332,Z1520,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3610⟩,⟨Z674,(R Z1761 u100 100),(R u37 (R u21 Z2710 21) 37),Z3954⟩,⟨(R Z959 u20 20),(R u101 Z1987 101),(R u121 Z2934 121),Z4054⟩,⟨(R u96 Z1219 96),(R (R Z2271 u76 76) u100 100),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4157⟩⟩⟩,⟨⟨⟨Z35,Z1282,Z2340,(R u120 Z3304 120)⟩,⟨(R u65 Z449 65),(R (R Z1577 u15 15) u32 32),(R (R Z2563 u58 58) u178 178),Z3746⟩,⟨(R u79 Z776 79),(R u36 Z1825 36),Z2796,Z4000⟩,⟨(R u85 Z1061 85),(R u120 Z2057 120),(R u121 Z2982 121),Z4093⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1369 92),Z2394,Z3375⟩,⟨(R u12 Z515 12),(R u96 (R u92 Z1633 92) 96),(R (R Z2615 u59 59) u179 179),Z3824⟩,⟨(R u96 Z823 96),(R u101 Z1895 101),Z2850,(R Z4018 u20 20)⟩,⟨(R u85 Z1111 85),(R u10 Z2135 10),(R u57 Z3111 57),Z4123⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u21 Z1452 21),(R u79 Z2424 79),Z3519⟩,⟨(R u12 (R u10 Z576 10) 12),Z1712,(R u36 Z2655 36),Z3917⟩,⟨Z922,Z1958,(R u120 Z2911 120),Z4039⟩,⟨(R u85 Z1168 85),Z2205,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4141⟩⟩,⟨⟨(R u79 Z343 79),(R u96 Z1530 96),(R Z2482 u110 110),Z3632⟩,⟨(R (R Z720 u74 74) u110 110),(R u36 Z1771 36),(R u101 (R u85 Z2736 85) 101),Z3959⟩,⟨Z980,(R u101 Z1997 101),(R u121 Z2938 121),Z4058⟩,⟨(R u120 (R u96 Z1223 96) 120),Z2276,Z3260,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1235,(R u37 Z2287 37),(R u120 Z3292 120)⟩,⟨(R Z374 u136 136),(R u96 Z1539 96),(R Z2487 u110 110),Z3663⟩,⟨(R u79 Z752 79),Z1785,Z2770,Z3984⟩,⟨Z1018,Z2011,(R u121 Z2943 121),Z4064⟩⟩,⟨⟨(R u1 Z45 1),(R u92 Z1316 92),Z2345,(R u96 Z3309 96)⟩,⟨(R u10 Z465 10),(R u96 Z1586 96),Z2586,Z3756⟩,⟨(R u12 Z795 12),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2824,Z4005⟩,⟨(R u85 Z1068 85),(R u57 Z2074 57),(R u121 Z3037 121),Z4100⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1422 92),Z2409,Z3445⟩,⟨Z528,(R u96 (R u92 Z1645 92) 96),Z2636,Z3896⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),(R u120 Z2888 120),(R Z4025 u20 20)⟩,⟨(R u21 Z1133 21),(R Z2167 u74 74),(R u121 Z3137 121),Z4128⟩⟩,⟨⟨Z288,(R u85 Z1493 85),Z2429,Z3547⟩,⟨(R u79 Z647 79),(R u36 Z1728 36),(R u120 Z2680 120),Z3945⟩,⟨Z930,(R u37 Z1970 37),(R u57 Z2927 57),Z4044⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z2220,(R Z3208 u110 110),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1251 57),(R u101 Z2317 101),(R u96 Z3297 96)⟩,⟨Z402,Z1544,(R u121 Z2516 121),Z3670⟩,⟨(R u79 Z759 79),Z1811,(R Z2777 u56 56),Z3991⟩,⟨(R u92 Z1035 92),(R u36 Z2029 36),(R u121 Z2974 121),Z4084⟩⟩,⟨⟨(R u65 Z68 65),Z1353,Z2354,Z3319⟩,⟨(R u12 (R u10 Z473 10) 12),(R u79 Z1591 79),Z2591,Z3774⟩,⟨(R u79 Z807 79),(R u37 Z1875 37),(R u120 Z2837 120),Z4011⟩,⟨(R u21 Z1081 21),(R u121 Z2093 121),(R u121 Z3041 121),Z4115⟩⟩,⟨⟨Z141,(R u92 Z1429 92),Z2414,Z3489⟩,⟨(R u79 Z555 79),(R u37 (R u1 Z1672 1) 37),Z2643,Z3902⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1913 37),(R u120 Z2901 120),(R Z4029 u20 20)⟩,⟨(R u21 Z1143 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3150 121),Z4133⟩⟩,⟨⟨Z300,Z1510,Z2444,Z3604⟩,⟨(R u79 Z660 79),Z1756,(R u120 Z2691 120),Z3951⟩,⟨Z954,(R Z1983 u167 167),(R u121 Z2931 121),Z4049⟩,⟨(R u96 Z1216 96),Z2252,Z3231,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1274 121),Z2332,(R u120 Z3301 120)⟩,⟨Z406,Z1566,Z2548,Z3703⟩,⟨(R u79 Z773 79),(R u36 Z1819 36),(R u120 Z2793 120),Z3997⟩,⟨(R u21 Z1050 21),(R u120 Z2047 120),(R u121 Z2979 121),Z4089⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2387,Z3325⟩,⟨(R u10 Z478 10),Z1597,Z2606,Z3820⟩,⟨(R u96 Z817 96),(R u101 Z1889 101),(R u120 Z2841 120),Z4015⟩,⟨(R u85 Z1106 85),(R u121 Z2106 121),Z3099,Z4119⟩⟩,⟨⟨Z173,(R u92 (R Z1444 u76 76) 92),(R u79 Z2418 79),Z3501⟩,⟨(R u12 (R u10 Z566 10) 12),(R u101 (R u65 Z1698 65) 101),Z2647,Z3913⟩,⟨(R Z904 u20 20),(R u101 Z1938 101),(R u120 Z2908 120),Z4034⟩,⟨(R u85 Z1159 85),Z2198,Z3178,Z4138⟩⟩,⟨⟨(R u79 Z334 79),(R Z1521 u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3611⟩,⟨(R u10 Z683 10),(R Z1762 u100 100),(R u37 (R u21 Z2716 21) 37),Z3955⟩,⟨Z969,(R u101 Z1988 101),(R u121 Z2935 121),Z4055⟩,⟨Z1220,(R (R Z2273 u76 76) u100 100),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4158⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1288,Z2341,(R u120 (R u96 Z3305 96) 120)⟩,⟨(R Z455 u74 74),(R u96 (R u79 Z1582 79) 96),(R (R Z2565 u58 58) u178 178),Z3747⟩,⟨Z777,(R u36 Z1828 36),Z2797,Z4001⟩,⟨(R u85 Z1062 85),(R Z2059 u100 100),(R u121 Z3026 121),Z4094⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1372 92),Z2399,Z3385⟩,⟨(R u12 Z516 12),(R u96 (R u92 Z1637 92) 96),(R (R Z2616 u59 59) u179 179),Z3825⟩,⟨Z830,(R u101 Z1896 101),Z2851,(R Z4020 u20 20)⟩,⟨(R u85 Z1112 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3112 57),Z4124⟩⟩,⟨⟨(R Z272 u5 5),(R Z1470 u157 157),Z2425,Z3521⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u36 Z1723 36),(R u36 Z2661 36),Z3941⟩,⟨Z924,(R u37 Z1959 37),(R u57 Z2923 57),Z4040⟩,⟨(R u85 Z1170 85),Z2206,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4142⟩⟩,⟨⟨(R u79 Z344 79),Z1533,(R Z2483 u110 110),Z3635⟩,⟨(R Z721 u110 110),(R u36 Z1773 36),(R u101 (R u85 Z2742 85) 101),Z3960⟩,⟨Z981,(R u101 Z1998 101),(R u121 Z2939 121),Z4059⟩,⟨(R u96 Z1225 96),(R u37 Z2278 37),Z3261,Z4165⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
