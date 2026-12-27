import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2687960 : Store4 := (node (node (node (node (node (lf 141841429446660) (lf 68723570860085) (lf 15638249640) (lf 98965710602256)) (node (lf 696341) (lf 1026937276964839618) (lf 3080313) (lf 15771959336)) (node (lf 6912598055) (lf 6510223437) (lf 3375401) (lf 15301804132)) (node (lf 11879702671) (lf 139103322218709) (lf 3375457) (lf 11879702671))) (node (node (lf 4630683653) (lf 139101174472877) (lf 8389500973) (lf 1294403)) (node (lf 120407194820755) (lf 180325276237832) (lf 1711436586065559612) (lf 13087801408)) (node (lf 101716168319113) (lf 1744981) (lf 3424565) (lf 101716168319113)) (node (lf 4362477609) (lf 193520556818524) (lf 3539301) (lf 4362477609))) (node (node (lf 1122313) (lf 175926223028272) (lf 7449927727) (lf 12886237248)) (node (lf 1335331) (lf 7315529805) (lf 210014908956734) (lf 15301640259)) (node (lf 1532067) (lf 118761685926086) (lf 3178821) (lf 1532067)) (node (lf 12550824083) (lf 1859683) (lf 3539313) (lf 12550824083))) (node (node (lf 113811198713999) (lf 1614019) (lf 811091) (lf 1335403)) (node (lf 55528894275589) (lf 6375989319) (lf 3547567) (lf 15034138720)) (node (lf 12684992653) (lf 68725718605909) (lf 3342667) (lf 12684992653)) (node (lf 106115288703145) (lf 1062975421309026468) (lf 3416479) (lf 106115288703145)))) (node (node (node (lf 1597573) (lf 4362575917) (lf 909419) (lf 14362476560)) (node (lf 5704687637) (lf 6912860231) (lf 8389615675) (lf 12080144436)) (node (lf 127004935774343) (lf 6510223377) (lf 3522857) (lf 15436021862)) (node (lf 16040452263) (lf 6510338139) (lf 3490145) (lf 16040452263))) (node (node (lf 13221568645) (lf 4362592315) (lf 139104127590605) (lf 15033679968)) (node (lf 6241624085) (lf 1679555) (lf 139105067180221) (lf 125357211287616)) (node (lf 6789194545579406164104) (lf 1531274456545771540) (lf 3408183) (lf 6789194545579406164104)) (node (lf 106114751783081) (lf 141302345490593) (lf 3506535) (lf 106114751783081))) (node (node (lf 139273) (lf 106115557171377) (lf 7449976913) (lf 14227767331)) (node (lf 811043) (lf 14027432133) (lf 17248813248) (lf 983107)) (node (lf 3288703013) (lf 14564376788) (lf 3342663) (lf 3288703013)) (node (lf 1387141674136125460) (lf 1876069) (lf 3252619) (lf 1387141674136125460))) (node (node (lf 10035389090457605750792) (lf 1613893) (lf 2056419) (lf 16912449571)) (node (lf 99517413531813) (lf 14966989007) (lf 3408153) (lf 1925334)) (node (lf 1433647) (lf 68725987057749) (lf 3391829) (lf 1433647)) (node (lf 4094124083) (lf 56631493189671) (lf 3539325) (lf 4094124083)))) (node (node (node (lf 1335443) (lf 68723570810925) (lf 1958123) (lf 15771762704)) (node (lf 98966046916740) (lf 127007486173319) (lf 16980599003) (lf 123157382692916)) (node (lf 26940786663433) (lf 114912791199888) (lf 3260715) (lf 16912449643)) (node (lf 1450033) (lf 123710025195679) (lf 3195235) (lf 1450033))) (node (node (lf 13221798021) (lf 516155) (lf 1135037413930401964) (lf 1925278)) (node (lf 855771900802187406) (lf 1794255) (lf 1139548160517701820) (lf 12885884992)) (node (lf 8560118009301034107016) (lf 119311307415701) (lf 3350935) (lf 8560118009301034107016)) (node (lf 106114751766673) (lf 141302345474257) (lf 3342701) (lf 106114751766673))) (node (node (lf 79174032212100) (lf 9445602264933595545760) (lf 202317522370640) (lf 15033172003)) (node (lf 1859747) (lf 15906480325) (lf 3227907) (lf 14363033684)) (node (lf 3020201997) (lf 6376087635) (lf 3457353) (lf 3020201997)) (node (lf 846777897163571348) (lf 1603340847750594596) (lf 3449251) (lf 846777897163571348))) (node (node (lf 7674638256168252850316) (lf 5704818693) (lf 1859763) (lf 11274838056)) (node (lf 125905424130181) (lf 16040714383) (lf 3522841) (lf 126458870415456)) (node (lf 4228243495) (lf 68725718556749) (lf 3539285) (lf 4228243495)) (node (lf 12550824091) (lf 1612349146650951718) (lf 3441023) (lf 12550824091)))) (node (node (node (lf 1409359877) (lf 139101174472891) (lf 8389501029) (lf 1335454)) (node (lf 172041) (lf 4765294601) (lf 2072701) (lf 15772057652)) (node (lf 1333091880732508168) (lf 14430150867) (lf 3506479) (lf 1333091880732508168)) (node (lf 35737416605737) (lf 122610245099679) (lf 3391845) (lf 35737416605737))) (node (node (lf 13355786375) (lf 105565935583406) (lf 7449927727) (lf 11275624488)) (node (lf 106113677910161) (lf 1053962173398220994) (lf 8255168575) (lf 1753155)) (node (lf 1417379) (lf 990909030104334484) (lf 3473729) (lf 1417379)) (node (lf 3959857203) (lf 9445746397716005191840) (lf 3441009) (lf 3959857203))) (node (node (lf 1171471) (lf 565315) (lf 202317387923504) (lf 15435874339)) (node (lf 29139809902597) (lf 1695823) (lf 3350935) (lf 14227955796)) (node (lf 11879686285) (lf 9224371956933029675162) (lf 3195211) (lf 11879686285)) (node (lf 516147) (lf 130307766132901) (lf 3187075) (lf 516147))) (node (node (lf 945853788618653843) (lf 55531042021381) (lf 3080313) (lf 123156577386536)) (node (lf 1368103) (lf 663631) (lf 3309861) (lf 138553498501216)) (node (lf 7449600047) (lf 123709890978005) (lf 3277151) (lf 7449600047)) (node (lf 35738222026805) (lf 1071984270166769830) (lf 10604380176) (lf 35738222026805))))) (node (node (node (node (lf 1106053) (lf 8389107771) (lf 15638233256) (lf 105562780467216)) (node (lf 3556941829) (lf 954875284410613892) (lf 2056315) (lf 11275272232)) (node (lf 10847144907794660253730) (lf 794705) (lf 3408169) (lf 138553766936676)) (node (lf 16040468655) (lf 139103322218701) (lf 3408225) (lf 16040468655))) (node (node (lf 4630814725) (lf 139100905971885) (lf 68726792429645) (lf 1597598)) (node (lf 119857371898002) (lf 180325276221448) (lf 14020088513050138345532) (lf 116561118134336)) (node (lf 128105521160357) (lf 51132995625029) (lf 3506485) (lf 128105521160357)) (node (lf 3288670225) (lf 193520556818512) (lf 3359079) (lf 3288670225))) (node (node (lf 2751537157) (lf 175926223011888) (lf 131407143362735) (lf 548899)) (node (lf 303139) (lf 6241755205) (lf 210014103650366) (lf 15302418532)) (node (lf 1925307) (lf 122060287959238) (lf 3227973) (lf 1925307)) (node (lf 1482805) (lf 6913040483) (lf 3359091) (lf 1482805))) (node (node (lf 96217938911367) (lf 1630403) (lf 811059) (lf 1925283)) (node (lf 88253503491431971867082756) (lf 7449731143) (lf 3383707) (lf 15302574180)) (node (lf 15906349229) (lf 6241869909) (lf 3227987) (lf 15906349229)) (node (lf 12416614568) (lf 1062977070777794724) (lf 3441021) (lf 12416614568)))) (node (node (node (lf 1204359) (lf 68723839311917) (lf 876643) (lf 123154966773776)) (node (lf 46732801122309) (lf 1468229558850871362) (lf 1007707) (lf 13087703092)) (node (lf 783718705347707014) (lf 123709085573265) (lf 3162411) (lf 138553901154406)) (node (lf 16040583343) (lf 6510338127) (lf 3514795) (lf 16040583343))) (node (node (lf 10000375941) (lf 4362592303) (lf 139104127590573) (lf 15302115428)) (node (lf 1279055281267048460) (lf 1794253) (lf 1153060609606910172) (lf 126456722931776)) (node (lf 8560081976655523119240) (lf 1531270608053633044) (lf 3424567) (lf 8560081976655523119240)) (node (lf 97318524493969) (lf 123709890961617) (lf 3539303) (lf 97318524493969))) (node (node (lf 2751602697) (lf 141300197695665) (lf 7449976881) (lf 14228414548)) (node (lf 1351843) (lf 14832771277) (lf 3162371) (lf 1597560)) (node (lf 4094042157) (lf 15034163412) (lf 3375433) (lf 4094042157)) (node (lf 1387137825643986964) (lf 55531981545509) (lf 3375481) (lf 1387137825643986964))) (node (node (lf 6493974569610265067656) (lf 5704884293) (lf 2056403) (lf 16912769148)) (node (lf 125905692598437) (lf 16040730831) (lf 3424537) (lf 1753208)) (node (lf 3288719399) (lf 6510321749) (lf 3424597) (lf 3288719399)) (node (lf 8254890043) (lf 61029808136231) (lf 3359103) (lf 8254890043)))) (node (node (node (lf 1597587) (lf 8389107765) (lf 1925347) (lf 9664659472)) (node (lf 116558232961156) (lf 127008023044231) (lf 16980598971) (lf 125356405981236)) (node (lf 26940786647049) (lf 1728595) (lf 3309867) (lf 16913358972)) (node (lf 35737416622121) (lf 123710025162959) (lf 3228003) (lf 35737416622121))) (node (node (lf 7231862348606289805445) (lf 516143) (lf 1957999) (lf 1294456)) (node (lf 999887088878043278) (lf 1925327) (lf 1153060608667254972) (lf 138551351017536)) (node (lf 483373) (lf 990910679573217476) (lf 3375425) (lf 483373)) (node (lf 106114751733905) (lf 141302345441441) (lf 3285391) (lf 106114751733905))) (node (node (lf 92368171745412) (lf 9445602264933595480224) (lf 202317522370608) (lf 15033720928)) (node (lf 1351717) (lf 13758931085) (lf 3252619) (lf 123159530176596)) (node (lf 7315234853) (lf 8255168603) (lf 3490121) (lf 7315234853)) (node (lf 846776247694688404) (lf 1603336999258325028) (lf 3473785) (lf 846776247694688404))) (node (node (lf 7674638256168252850312) (lf 6778560517) (lf 1728691) (lf 13087604776)) (node (lf 125906229502117) (lf 8781650092566125265038) (lf 3522845) (lf 15033262176)) (node (lf 3154436111) (lf 6241820749) (lf 3391835) (lf 3154436111)) (node (lf 16845856923) (lf 1071984270166999238) (lf 3473791) (lf 16845856923)))) (node (node (node (lf 2483101701) (lf 139100906021045) (lf 7315693645) (lf 11275583528)) (node (lf 18790645768) (lf 5436383241) (lf 68726792364093) (lf 12080578612)) (node (lf 1333091880732491784) (lf 14295916691) (lf 3178801) (lf 1333091880732491784)) (node (lf 3288703017) (lf 122609976598687) (lf 3424613) (lf 3288703017))) (node (node (lf 13355835527) (lf 1581121) (lf 909391) (lf 12080021539)) (node (lf 123705863954577) (lf 1679437) (lf 7449862207) (lf 1753283)) (node (lf 1532077) (lf 990910679573102740) (lf 3506497) (lf 1532077)) (node (lf 483379) (lf 9445746397716005126304) (lf 3457393) (lf 483379))) (node (node (lf 87420906365063) (lf 581699) (lf 1007715) (lf 15436374118)) (node (lf 55528894308389) (lf 5436465223) (lf 3416479) (lf 15772319828)) (node (lf 15906250925) (lf 1810525) (lf 3244363) (lf 15906250925)) (node (lf 417831) (lf 1062977070778040516) (lf 3219847) (lf 417831))) (node (node (lf 1220629) (lf 97926681115943859833552900) (lf 3080313) (lf 125355600674856)) (node (lf 3154452519) (lf 6510223439) (lf 3211559) (lf 126459138850916)) (node (lf 91277957943850287122137102) (lf 139103322218715) (lf 3293535) (lf 91277957943850287122137102)) (node (lf 4362575931) (lf 1071983720075411622) (lf 9663963152) (lf 4362575931))))) (node (node (node (node (lf 1204357) (lf 35738221977645) (lf 1925227) (lf 13087408144)) (node (lf 5704425477) (lf 1026932878448541828) (lf 1024123) (lf 138549740404776)) (node (lf 96218610196615) (lf 6510223377) (lf 3424553) (lf 15435915366)) (node (lf 12819226791) (lf 139103053717709) (lf 3440993) (lf 12819226791))) (node (node (lf 9463472261) (lf 1564735) (lf 68726792429613) (lf 14228373588)) (node (lf 119859250946194) (lf 12175328519692063703106) (lf 1711436585126035516) (lf 14362869824)) (node (lf 128105521225897) (lf 46734814781461) (lf 3522869) (lf 128105521225897)) (node (lf 4362477585) (lf 193520556802128) (lf 3424615) (lf 4362477585))) (node (node (lf 73733) (lf 106115691421881) (lf 131407344877742) (lf 1335363)) (node (lf 319523) (lf 7315497029) (lf 141304224555201) (lf 15436636262)) (node (lf 1053944579064430754) (lf 122060220809414) (lf 3211591) (lf 1053944579064430754)) (node (lf 33538661720085) (lf 106993846205060452603936802) (lf 3391859) (lf 33538661720085))) (node (node (lf 113811198828687) (lf 1728707) (lf 679987) (lf 983075)) (node (lf 88255274378863047984037892) (lf 7449862223) (lf 3457297) (lf 15436791910)) (node (lf 15906218125) (lf 8389369947) (lf 3277139) (lf 15906218125)) (node (lf 1531963) (lf 1892455) (lf 3473789) (lf 1531963)))) (node (node (node (lf 1335431) (lf 8389140541) (lf 1007723) (lf 125353990062096)) (node (lf 117110136283283) (lf 127008023109831) (lf 1007675) (lf 116560312827956)) (node (lf 1384489) (lf 123709085556881) (lf 3195179) (lf 983147)) (node (lf 16040452239) (lf 1576312652513886286) (lf 3539297) (lf 16040452239))) (node (node (lf 13221601413) (lf 532543) (lf 139104127393965) (lf 15436333158)) (node (lf 1279072873453092876) (lf 1925325) (lf 1153060609606910140) (lf 12885778496)) (node (lf 8560118005452542083208) (lf 1531274456545656852) (lf 3506487) (lf 8560118005452542083208)) (node (lf 106114751783057) (lf 141302345474265) (lf 3244397) (lf 106114751783057))) (node (node (lf 335881) (lf 7121298999747529801888) (lf 7449747505) (lf 1753123)) (node (lf 1368227) (lf 15906513101) (lf 3187075) (lf 16912449603)) (node (lf 7315267629) (lf 1794139) (lf 3408201) (lf 7315267629)) (node (lf 1387141674136010772) (lf 59930162274341) (lf 3408249) (lf 1387141674136010772))) (node (node (lf 7674566190327676371080) (lf 6778626117) (lf 2056371) (lf 98967321215016)) (node (lf 99517145063557) (lf 16040714439) (lf 3473689) (lf 16913186940)) (node (lf 4228259887) (lf 6510321741) (lf 3473749) (lf 4228259887)) (node (lf 4228341811) (lf 1612349146651181126) (lf 3383707) (lf 4228341811)))) (node (node (node (lf 873787397950718084) (lf 8389107757) (lf 2056427) (lf 138548129792016)) (node (lf 116560313360530) (lf 1035941177349128326) (lf 16846119099) (lf 126455917625396)) (node (lf 1333091880732508196) (lf 6107603027) (lf 3326251) (lf 16912449656)) (node (lf 3288719401) (lf 123710025162911) (lf 3309923) (lf 3288719401))) (node (node (lf 9597689991) (lf 106115691405471) (lf 909415) (lf 16912728188)) (node (lf 999903581619609754) (lf 1794243) (lf 8255299679) (lf 14227767363)) (node (lf 10994736881380318609442) (lf 990910679573217428) (lf 3408193) (lf 10994736881380318609442)) (node (lf 1466419) (lf 9445746397716005191888) (lf 3375473) (lf 1466419))) (node (node (lf 1155085) (lf 9445602264933327044768) (lf 1657385143260282928) (lf 15301640227)) (node (lf 29140078370853) (lf 14832738445) (lf 3293443) (lf 125358553464916)) (node (lf 7315365933) (lf 104576584825608357357961242) (lf 3539273) (lf 7315365933)) (node (lf 846777897163456660) (lf 1603340847750348836) (lf 3506553) (lf 846777897163456660))) (node (node (lf 7674638256168252833928) (lf 55531042086981) (lf 137454121795762) (lf 116559507521576)) (node (lf 125906229436549) (lf 1712209) (lf 3178789) (lf 15772418144)) (node (lf 7449468967) (lf 8389369941) (lf 3211615) (lf 7449468967)) (node (lf 9224227824150620029082) (lf 1071984270166999206) (lf 3506559) (lf 9224227824150620029082)))) (node (node (node (lf 4630585349) (lf 106115557138605) (lf 7315693613) (lf 12080889908)) (node (lf 1269787) (lf 180325276237892) (lf 1711436586065690716) (lf 138550545711156)) (node (lf 101716705222823) (lf 14698602707) (lf 3211569) (lf 101716705222823)) (node (lf 4362477613) (lf 1843297) (lf 3457381) (lf 4362477613))) (node (node (lf 13356032135) (lf 1441187619047702576) (lf 909359) (lf 12080930868)) (node (lf 123708011454623) (lf 5436448837) (lf 210014909087838) (lf 15033172035)) (node (lf 1433763) (lf 999917878962176198) (lf 3522881) (lf 1433763)) (node (lf 12550840499) (lf 9445746397715736690848) (lf 3482023) (lf 12550840499))) (node (node (lf 96217938927759) (lf 680003) (lf 1007699) (lf 876579)) (node (lf 55528088969221) (lf 6376005711) (lf 3449251) (lf 14228062292)) (node (lf 11611185293) (lf 53332555817045) (lf 3260747) (lf 11611185293)) (node (lf 516135) (lf 1062977070778040484) (lf 3375485) (lf 516135))) (node (node (lf 172037) (lf 125908377247941) (lf 3080313) (lf 126455112319016)) (node (lf 56628003282983) (lf 6510223437) (lf 3309863) (lf 15301697636)) (node (lf 11879702695) (lf 139103053766869) (lf 3318163) (lf 11879702695)) (node (lf 68723839311931) (lf 128108608659625) (lf 10939924496) (lf 68723839311931))))) (node (node (node (node (lf 1335429) (lf 4362575925) (lf 893035) (lf 116557896908816)) (node (lf 5704687637) (lf 1630279) (lf 8389615707) (lf 105565196386356)) (node (lf 127005338443943) (lf 663569) (lf 3457321) (lf 15772467302)) (node (lf 11745419407) (lf 1826911) (lf 3473761) (lf 11745419407))) (node (node (lf 10000343173) (lf 4362592315) (lf 110016824868412175078228012) (lf 1753246)) (node (lf 4093861909) (lf 1695949) (lf 139105067180253) (lf 123158187999296)) (node (lf 128105521160329) (lf 1531274456545771588) (lf 3359031) (lf 128105521160329)) (node (lf 91880723694654925561987088) (lf 123710025212121) (lf 3457383) (lf 91880723694654925561987088))) (node (node (lf 2751602697) (lf 106115691389105) (lf 131407344681134) (lf 1597603)) (node (lf 417827) (lf 7315628109) (lf 17249042656) (lf 1925187)) (node (lf 1417261) (lf 123709622509781) (lf 3227975) (lf 1417261)) (node (lf 1387141674136125476) (lf 15504023779) (lf 3539315) (lf 1387141674136125476))) (node (node (lf 1187857) (lf 1859779) (lf 1666398938913718322) (lf 1335416)) (node (lf 88255274414894044026257412) (lf 14027448519) (lf 3375385) (lf 1753195)) (node (lf 8707709976289488437388) (lf 53332555767885) (lf 3375445) (lf 8707709976289488437388)) (node (lf 4228358203) (lf 61029808365607) (lf 3506557) (lf 4228358203)))) (node (node (node (lf 1597575) (lf 4094074925) (lf 1941739) (lf 9664552976)) (node (lf 117110136283269) (lf 118211393151111) (lf 8255135803) (lf 14362771508)) (node (lf 26940786663461) (lf 123159329751244) (lf 3244331) (lf 1925240)) (node (lf 8781505959783715618958) (lf 123710025195735) (lf 3162467) (lf 8781505959783715618958))) (node (node (lf 13221666949) (lf 4362592303) (lf 1067481769849749676) (lf 1294443)) (node (lf 122606352326799) (lf 1695939) (lf 1153060609606779068) (lf 15772155968)) (node (lf 8560118009301034123400) (lf 121510599237781) (lf 3522871) (lf 8560118009301034123400)) (node (lf 106114751766697) (lf 123709890961569) (lf 3309933) (lf 106114751766697))) (node (node (lf 92918464454791) (lf 9445602264933595545776) (lf 7315529777) (lf 1753251)) (node (lf 1466531) (lf 14832738501) (lf 3195139) (lf 16913031292)) (node (lf 4094009381) (lf 6376104027) (lf 3424585) (lf 4094009381)) (node (lf 846777897163571364) (lf 1603340847750594628) (lf 3424633) (lf 846777897163571364))) (node (node (lf 7674638247921714299016) (lf 6778691653) (lf 1859795) (lf 105564391079976)) (node (lf 125906229469349) (lf 13893165199) (lf 3490073) (lf 125359358771296)) (node (lf 7449485359) (lf 8389402717) (lf 3490133) (lf 7449485359)) (node (lf 12819325083) (lf 1612349146651181094) (lf 3408255) (lf 12819325083)))) (node (node (node (lf 1089541) (lf 106115557187765) (lf 1941613) (lf 1294371)) (node (lf 116560313360516) (lf 5436399685) (lf 1135045110511911098) (lf 12080472116)) (node (lf 1333088032240467976) (lf 1522266157712302146) (lf 3457327) (lf 1333088032240467976)) (node (lf 4362477615) (lf 123710025097375) (lf 3375461) (lf 4362477615))) (node (node (lf 11208302727) (lf 106115691307167) (lf 7449927759) (lf 11274616867)) (node (lf 999903581619609742) (lf 1925339) (lf 8255299647) (lf 14228676692)) (node (lf 1433773) (lf 972894631594852500) (lf 3440961) (lf 1433773)) (node (lf 434227) (lf 8302034753247350751392) (lf 3408241) (lf 434227))) (node (node (lf 112161729912964) (lf 9445602263833815416992) (lf 202317522141232) (lf 15302156388)) (node (lf 55528357437477) (lf 15906480269) (lf 3326211) (lf 126458065109076)) (node (lf 11879686309) (lf 16846119067) (lf 3162443) (lf 11879686309)) (node (lf 4228276263) (lf 130307766132933) (lf 3539321) (lf 4228276263))) (node (node (lf 10403094675) (lf 46734412128261) (lf 3080313) (lf 14362673192)) (node (lf 8412490009117514285188) (lf 6510223439) (lf 3227941) (lf 15033368672)) (node (lf 4228243471) (lf 8389369933) (lf 3244383) (lf 4228243471)) (node (lf 1548349) (lf 1044962122311188646) (lf 3539327) (lf 1548349)))) (node (node (node (lf 2483200005) (lf 139101174472885) (lf 8389501005) (lf 12886196288)) (node (lf 102815008776339) (lf 180324605132808) (lf 1711436586065690684) (lf 12885450816)) (node (lf 128104984289447) (lf 14430134419) (lf 3391797) (lf 128104984289447)) (node (lf 3288702993) (lf 1585320401457348688) (lf 3506533) (lf 3288702993))) (node (node (lf 891803995215036551) (lf 175926223028284) (lf 7449927759) (lf 12885426211)) (node (lf 123708011454609) (lf 6241787981) (lf 210014909087806) (lf 15033983072)) (node (lf 1925295) (lf 122060287959250) (lf 3547567) (lf 1925295)) (node (lf 12148170899) (lf 9445746396616225063072) (lf 3506545) (lf 12148170899))) (node (node (lf 113810124972175) (lf 811075) (lf 1007667) (lf 1925155)) (node (lf 55528894341157) (lf 7449747535) (lf 3514795) (lf 138552693194836)) (node (lf 15906218149) (lf 6510321755) (lf 3293515) (lf 15906218149)) (node (lf 170428463464486) (lf 1044961022799544484) (lf 3391869) (lf 170428463464486))) (node (node (lf 434197) (lf 125908377182341) (lf 3080313) (lf 11275165736)) (node (lf 6912548903) (lf 663629) (lf 3326247) (lf 15772450916)) (node (lf 12819243183) (lf 123709890928845) (lf 3342687) (lf 12819243183)) (node (lf 4094124085) (lf 15638249700) (lf 92368640737296) (lf 4094124085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5e27585d10b09 0xc9a38cc4850981 0x130238dc49d08ba 0x17842cc471d88ba) (w 0x722390c5b70e3f 0x1c960db8723810e 0x177a393c5ed0a4d 0x10c00047298bc2)) (q (w 0x8cc07d81de8e57 0x13d428780e5026a 0x132c26884cd09a6 0x11c41fa472d8002) (w 0x1cc621a84be8e5f 0x1cce255846b0669 0x16da39ac5ed0bd5 0x1cde228849d0e52))) (q (q (w 0x81c39cc07f0391 0x1acc05e86348e77 0x8dc0a2473d8df2 0xf0c1f6473f846a) (w 0x17ac2f685ca8e83 0x173c23e474388f6 0x1d1e2c2874589ba 0x1bdc31980bd0d61)) (q (w 0x1d2e2f085348e93 0x1d362f585ed0b01 0x170c233474f8746 0x17ac26045c389c6) (w 0x14823a8c53309c6 0x11841e947538ba2 0x1d5e2f085688eab 0x14ec2c4c58b0b11)))) (q (q (q (w 0x1d6e3a5851e8eb3 0x15aa3aec4850979 0x160c1d2475f8ba2 0x11f23b0c56909b6) (w 0x15a43b1c4db0b9a 0x12fa3b3c32b0ecb 0x1bfc0a24769890a 0x1dae06580e901de)) (q (w 0x12143b6c22d0981 0x1dc62f685328edf 0x9043a2c7450a6d 0x1dd639385328ee7) (w 0x147a3bbc1af0289 0x1de60e587638ec6 0x6c00c877b836e 0x5dc0b981de8efb))) (q (q (w 0x5de116824082e7 0x6dc0e5477f8e8a 0xd6c20b84b08f03 0x1e162f685b48f07) (w 0xe8a3c3c46d0959 0x15f42af47478e8e 0x1e2609a82a50a26 0x1e2e04681bf03a1)) (q (w 0x14523c6c21f095d 0x173228ac13509b2 0x5123c7c51f0bc2 0x10d426147918926) (w 0x1e562f0851e8f27 0x1b2e33386cb0029 0x1e5e2b7858b0a45 0x1e662ce85bd0ad9))))) (q (q (q (q (w 0x17aa3cdc3d30656 0x1d8419647718ee2 0x1e762c5856e8ec3 0x173a3cfc4170965) (w 0x1e8e29b87a18ba2 0x168a3d2c7570b99 0x122c26045a38bda 0x1e9e22f84c08bdb)) (q (w 0xcaa1acc49106b1 0x144c09a47a988ca 0x1e163c285ea8a27 0x188e30c86230029) (w 0x178a3bac775047d 0x17442f147538ea6 0x1d4e3a984a08f57 0x12823d6c22d047d))) (q (q (w 0x121424f47af890a 0x1ece11681de8f63 0x77a3dac4e30a4e 0x177a3bac22d0eea) (w 0x174429b474b8e96 0x1ed429947b78a0a 0x125423a47b582ee 0x1ee6134829c892b)) (q (w 0x16143ddc5d10a9d 0x17c42e8852a8f7b 0x1724268452b83be 0x1f06000850f0f7f) (w 0xf6c1ef815f0861 0x56c0af81308f87 0x88c0a2415f8862 0x14162e885048f8b)))) (q (q (q (w 0xd6c19c47c78b72 0x86e10d87c48f93 0xa9400087bf0ab5 0x71e0db81c68f7f) (w 0x1f162b485e10a99 0x77a3e5c36b0749 0x6dc0ef47cd88c6 0x135e26c84d68f9f)) (q (w 0xc9c26cc461079d 0x166626d85690b32 0x1f3a3e8c4850939 0x118419547d3845a) (w 0x1f5e24884748fab 0x1f661b580890651 0x1aa23acc759047d 0x1d6c11f47db84de))) (q (q (w 0xc0c1d2475b8392 0x1f7e0d082408fbb 0x1f860be811d0215 0x127a3f1c74b093d) (w 0x162c2a947e58842 0x1fa6225849e8fcf 0x26c278c4e109e1 0x1fb602682a08fd7)) (q (w 0xe8a3f7c30308b1 0x9bc19647f18612 0x1d7c2f147f38102 0x1fde20c849c8feb) (w 0x15bc250845d0651 0x148c26e84df0bc6 0x134400044df8a42 0x7dc392452189a6)))))) (q (q (q (q (q (w 0x13742b583288adf 0x12840e485e308ca 0x3e408b44df89be 0x6140be82528ad7) (w 0x1fe6137829e830b 0x12523efc22d0fbd 0x13414f4495863a 0x1ff613786928ff7)) (q (w 0xcb23ffc2c50939 0x1384284480180f6 0x14ba401c1190a13 0x20160ef852f89c2) (w 0x112c1268225097d 0x16141d248078322 0xa842a7c54f09ba 0xc0c15048098606))) (q (q (w 0x1e02406c04d1017 0x1384292480f810e 0x14962b8880f09c3 0x26a3e0c7c10269) (w 0xc0c14e48118102 0x143e28781349027 0x2056194845d0939 0xa9240bc45b079d)) (q (w 0x85c0a2455b8ab6 0x1d2e3a584a49033 0x177c193845d0941 0x16ea2b4c4db0ad2) (w 0x206e2c385bb8b7a 0x13a240ec3a508b2 0x153228fc51f0bc2 0x1ea40e5481f8e3e)))) (q (q (q (w 0x208e04381ca9043 0x13b42a8c5bd0aa1 0x161418187ca904b 0x20404d84eb09ba) (w 0x1f2e412809a89bb 0x17ac3d9845f0ed9 0x17fa271c4e30a4e 0x202a293c04d0092)) (q (w 0xe922f5c04d0f96 0x1caa3e5c09b0e2e 0xf72268c4d309a2 0xdac1d044d38856) (w 0x202e3ab84e88e57 0x132e26684cb0001 0xca2266c36b0659 0x16f4283482586d6))) (q (q (w 0x1eba413c4ed0a0f 0x1eb429a84db0bbe 0x13ae2e884ea89b7 0x3343f045df8a6e) (w 0x20a603f809a8fc3 0x42a415c0450135 0x20b601e810b819a 0x20be03d835b0669)) (q (w 0xf7a418c319067d 0xdbc26d483384fe 0xdbc24e4835841a 0x20e6041809a906f) (w 0x1fc41dc04d0135 0x1fae3f5858c907b 0x105c251c4850945 0x210603b80b2907f))))) (q (q (q (q (w 0x7c60f981f108e9 0x7ce2108211093d 0x2062421c1f10149 0x1e142294819843a) (w 0x11741954785897a 0xf7c16883dc908b 0x212617383b6908f 0xf723e3c7c70231)) (q (w 0xc6419b484b882e 0x84c1ba84de909b 0x72c23183d089bf 0x2146413809a909f) (w 0x462429c04d0232 0x6b440c4855809a 0x73a42bc25504a2 0x56c256846d02ae))) (q (q (w 0x216618382a082af 0xca242dc4350979 0x17442f8485d86ea 0x21861c9833c90bf) (w 0xcf2426c3471099 0xcaa431c31d071e 0x2062432c26f0eaa 0x16a2433c21f0e26)) (q (w 0x9a41f048698b16 0x21a6434855290d7 0x111a436c0d303a9 0x11043c442ed85da) (w 0xdd43d7486f887e 0x16e2438c2030f5f 0x169422985b98ba2 0xf0c21a841907de)))) (q (q (q (w 0x21d621a83ec90e7 0xfb243bc43508a5 0x17442cd487988b6 0x1e663cc83ce8b37) (w 0x169a42fc85f0b49 0xe541de45a78b7a 0x21f620c849e90f7 0x167243fc28707f5)) (q (w 0x5f412a459d8b7a 0x220610e88190e7e 0x94412b81b10e7d 0x6b402e818e9107) (w 0x87440c88810e7e 0x11b40e848819106 0x12843d585ce910b 0x221e24287ab88ee))) (q (q (w 0x1d0c38c488986ea 0x22361a388309117 0xca2436c07b10d9 0xfda3d2c4770f4a) (w 0x175423b488f8072 0x73a2a9c5530b16 0xc1c151489188e2 0x225616683be9127)) (q (w 0x244bc2d700ad 0x3fc38444d789ae 0x226e02582a29133 0x11da44ec3c307dd) (w 0x16e42e7489f8b96 0x14f629f853c8b73 0x173e20b84830961 0x952450c1a30c0d))))))) (q (q (q (q (q (q (w 0x24a12ac0bd0e7e 0x130a451c00b0006 0x17442d248a590be 0x17461c083348b4b) (w 0x229e11082190289 0xf82454c20d0e15 0x9bc38148ab88d2 0x125e20a8496915b)) (q (w 0xa52222c4110889 0x984140429584c6 0xa0e13082828503 0x111a142c2610509) (w 0x103c21744478822 0x10c62078430885f 0xbb207bc0cb01ed 0x101c21342ed8822))) (q (q (w 0x40e0628102884f 0x9ea18bc25d062d 0x96c145427b84b2 0x38e06180e28517) (w 0x3921e2c40b0789 0x30c07340e58186 0x55e111815681cf 0x137a0afc40f02bd)) (q (w 0x2e444142238112 0x21be204886e89bf 0x1cb2440c0b91101 0x1354000472d8186) (w 0x6267800089ab 0x4d2267c50b0269 0x144409a450b8a1a 0x143628b817a826b)))) (q (q (q (w 0xa920bdc51902f5 0x156415245118aae 0x14662ae82a48a2f 0xa922abc55f0549) (w 0x158c18b42a58ac2 0xc5e2b283168ab3 0xf121aac57306a9 0x16441e2455d8b26)) (q (w 0x15862ca83c48abf 0x119a1e2c58f0789 0x171c23345638b8a 0xd562f0835488cf) (w 0x13922b1c5e10ac5 0x16f428644e58b7a 0x13be2c584ee8a1b 0x133a279c53f09e5))) (q (q (w 0x176428844cf8bb2 0xf162ec83c48a23 0x142a000c5db0001 0x176c28b450b8bb6) (w 0x14fe2ed855e8a2f 0x150a27bc5c909ed 0x17242a345438b92 0x15662e485588a8f)) (q (w 0x4d22aec5c90ab9 0x16cc28c41358b66 0x157e2be857a8a33 0x155a26ac57d09a9) (w 0x14c427f45578afa 0xabe157801489ff 0x52132c2650029 0x98c00a426184c2))))) (q (q (q (q (w 0x99e133801484c7 0x52154c2a90029 0x19cc00a42b5856a 0x159636180148a63) (w 0x522b9c6b70029 0x1b3c00a457b8d42 0x162e35d80148afb 0x522c7c6c50029)) (q (w 0x1a2c00a45918d7e 0x5630280148b27 0xae2009c0130571 0x2415c45958c8e) (w 0x3e00782b88013 0x99a15cc6630b29 0x3242b0426781a2 0xf1606483c48ac3))) (q (q (w 0x157229fc0c90a7d 0x18e4298455d8192 0x159632b85648a63 0x15ea2b9c64b0ae5) (w 0x19ac2be457b8c82 0x162e327858a8afb 0x16422c7c65b0b1d 0x18f42c945918ca6)) (q (w 0x562fe80148b27 0xf822cac0db109d 0x1d1412145b3882e 0x17160dc87c08b7b) (w 0x2400780130d95 0x58c25745c78e1e 0xb4423585c9885e 0xe0439983350676)))) (q (q (q (w 0x11e43c781c88677 0x8fa2edc1b70bb3 0x1a522f0c47b0f46 0x6943b945fd886a) (w 0x17262e484aa8c0b 0xc1c23b85b908b1 0xfec21984be8b73 0x2032323c4690906)) (q (w 0x16ec3f7464f850e 0x19ce18a87be8cc7 0x1d82345c3030545 0xcb2350c36b0102) (w 0x20435bc09b1016 0x153c15146bb86d6 0x12bc0ad87908a9f 0x14f43ef46bf8966))) (q (q (w 0x512361c4810bae 0xfba0d8c1b1035a 0x1b161e1843501fe 0x12fc21984030e5d) (w 0x74c36b850f091a 0x3fc0ee80fb0a42 0x34c06b80dd01f2 0x1ec026811b0232)) (q (w 0x1ad432486d5021a 0x1cd42eb85090db2 0x1b3e36e84810b96 0x8c408a80d70a25) (w 0x17b206bc23303ba 0xc0415245ed8712 0x106c152472f85f6 0x1cbc1d184590716)))))) (q (q (q (q (q (w 0x135c26a80d70bda 0x1b54367809b0086 0x13c436c86b50c92 0x172c39a85d70a12) (w 0x174c2dd85d50b12 0x12f206bc6dd0902 0x106c22846cf8916 0x1d1623583408e67)) (q (w 0x113439783890d9d 0x12ec39982a48d9f 0x1b3c1d1838b0712 0x1452399c2310a2a) (w 0x113439784bf091a 0x1f404d47618bda 0x77c08885210f1f 0x155c2ad85130376))) (q (q (w 0xe941d1838b06da 0x66c39985ed0ec2 0x1b5406b8791832a 0x14bc36c86b50c92) (w 0x172c39a85d709e2 0x174c2dd85d50b12 0x116206bc6dd0902 0x4623c1c3a50f06)) (q (w 0x100c1fa47a383ba 0x3e408783d10782 0x6ec3e047ef821a 0x202e08b81df01ba) (w 0x1fbe219844b0fdd 0x213e36a80ff0dae 0x118c405811307a1 0x1b54225884f03be)))) (q (q (q (w 0x65436c86b50c92 0x684121480b8336 0x7dc10f86a3109f 0x12042eb853d01ae) (w 0x102422940d78dba 0x30c08a4883880e 0xc7c03c4115818a 0x1e8e28487a280f3)) (q (w 0x964457c0810655 0x16bc21348b184ba 0xc5419445af8aae 0x26c04284d69167) (w 0x22de02184d6916b 0xe2c15248b5916a 0x1cbc1d283a306ce 0x135a45dc8b51173))) (q (q (w 0x22f645b811b01ba 0x120445fc5070ba5 0x230602687a28903 0xd74461c3890741) (w 0x231e24984ae918b 0x230a45cc8c51171 0xb4c02b48c386be 0x54c45b811a9193)) (q (w 0xb9415288bd0b5e 0xe941d1835f06da 0x1264181845908ae 0x16242e985bb0a12) (w 0x45423f85d70baa 0x14242e985bb1106 0x227245bc47f0bae 0x134428748cb886a))))) (q (q (q (q (w 0x96c40644d18f46 0x11fc2ea87e7116e 0x22de026811a8f47 0xfca45ec5091179) (w 0x22f42aa864f0806 0x230c3c182a508d2 0x1b243868665021a 0x10cc38084590836)) (q (w 0x115c21a87090876 0x134611884d08f07 0x17b445ec8bd0549 0x16342c0873509a2) (w 0x106c21e843b0f06 0x199422c8457083a 0x134638086c90e1a 0xe8c1b6838b1179))) (q (q (w 0x16fc2c488c3074a 0x199418184d10b82 0x134638086c90e1a 0x1e0e1cd83990b8d) (w 0x1162268c7a309a1 0xa8c08d87a3879a 0x1f9c45ec04d0606 0x174c2dd86a9119b)) (q (w 0x14f412185d50a12 0x87c0fb847f0bae 0x22f438048cf89a2 0x14e428287bb0b76) (w 0x233c35882430a6e 0x134626881f7043e 0x10ec22885cf0979 0x233e22f81de8b9f)))) (q (q (q (w 0x2346026826f0545 0x1142469c35b0651 0xc041d248d5882e 0xc8c2b148d786d6) (w 0x19540ef83d30972 0x31406380c30192 0x173438f85d70a5e 0x101c204845091b3)) (q (w 0xe8c46c88bb11b7 0x16ec2eb84f1074a 0x17542c488c50ba6 0xf4432a48d988fe) (w 0x158a46ec0c30192 0x44c04d81d9064a 0x1bf425f83d1079e 0x237445d840d0816))) (q (q (w 0x231446c844d089e 0x173438f85d709e2 0x17542c485cb0e6a 0x1d5c458811388fe) (w 0x35c268847f0b9a 0x9a403d87c881af 0xc0c151809b074a 0x8c428a4325809a)) (q (w 0xc92367c6cf0ec2 0x17543f385890632 0xc9623f85d709e2 0x175c278852f0f21) (w 0x17542c485cb0e6a 0x193423f85d30b76 0xc9437186e70d72 0x1c2206bc0d709a2)))))))) (q (q (q (q (q (q (q (w 0x77c36284bf0fde 0x1c7c39385a30e6a 0x139c24681bb0462 0x22e445d851509d2) (w 0x19940cd8195118a 0x1e4638086c90e1a 0x14840ef82310a1d 0x26c13c84650222)) (q (w 0xdac04086a10652 0x13c43ab87350d9e 0x16342c185810a5e 0x19940cd81950f22) (w 0x1e4638086c90e1a 0x1f2604d807d09ad 0x1544362828b1019 0x1f2427384ed0b46))) (q (q (w 0x156c1528547009a 0xe941d1836d0716 0x230c364870d0cca 0x77c08887c88fdf) (w 0x14bc27881bb0462 0x1b3c39785f70a2a 0x230c3f7819b032a 0x446364870d0cca)) (q (w 0xce41a283850f05 0xa8c04d826900f6 0x193c3198319009a 0x13c439a87bb0d9e) (w 0x6542c685810b0a 0x1b2438686650336 0x1b7438086eb0222 0x35e06b84d10f22)))) (q (q (q (w 0x1b34268c419079d 0x161612c825f0d82 0x1ccc3b0880b08a1 0x1b5432486d90832) (w 0x142429781130dbe 0x16242e587350bae 0x16142e985bb0baa 0x65423f85cd0e3e)) (q (w 0x121443e41138336 0x7ac28a872e8c93 0x129424e83a5090e 0x44e06b811283d7) (w 0x162427888b51171 0x173438f85850baa 0x220c2eb8509022a 0x35c23f85d30b76))) (q (q (w 0x22f436a44a58226 0x1f9c2eb8509094a 0x174c2dd81130baa 0x894129411388fe) (w 0x193e206849c894b 0x113c1d241eb83d6 0x44a0f5c36f03d6 0x23342ea4113864a)) (q (w 0x174c2dd85d70a12 0x1224250432588fe 0x1f42367c2030d83 0x66c0f5472f8842) (w 0x1bb4192864d032a 0x16242c281130dc6 0x17342ea871f0e52 0x1f42089c0d708fe))))) (q (q (q (q (w 0x4442c181eb8e52 0x35c38a87010832 0x10643e841118226 0x1c541b78110864b) (w 0x2072088c11301ae 0x1c5438084190606 0xdbc08880d70226 0x35e06b81130e2a)) (q (w 0x4460b6816f097d 0x44e12e8259064d 0x19360b6816f0985 0x442399c07b0135) (w 0x1d860b6816b119e 0x86a3c8c40b07a1 0x1f2606684110312 0x45a327c4070c9d))) (q (q (w 0x16623f7c0c50186 0x1b02211c42304ea 0x21404d459983fa 0x16742e946c18086) (w 0xcb413a86729017 0xfb2089c1130652 0x175a13ac2e105ca 0xf0c1e7481d89e2)) (q (w 0x22c610d81d29107 0xf5245ac2f70ab5 0x45a45cc2c3058e 0x11b425748bb83ba) (w 0x231610f88bd83a6 0x233620684090979 0x13023f7c04d0fdd 0x236611488cf891a)))) (q (q (q (w 0xce246fc2c7079d 0x105c25548e18632 0x1e46203879091c7 0x1096212814b093d) (w 0x127a472c229047d 0xc41304817902e 0x23a603d81d291cf 0x46a475c01f022d)) (q (w 0x46a476c0dd0086 0x46a45fc47f117e 0x34c413c09b104e 0x23c63f385d491df) (w 0x219e10f866b10cd 0xf3a473c0cb11cd 0x12fa479c4070816 0x169c2e948f5891a))) (q (q (w 0x1c6a47bc47d0b4f 0x239247cc2bd0582 0x66428948e583fa 0x3c2c548fb8326) (w 0x23f637480130012 0x1ef61d187bd0545 0x1ede12087b70231 0x8fa47fc34b067d)) (q (w 0xdac36e49018a7a 0x1d463a8823e9207 0x9a4278873311c1 0x1cce1d187bd0b1a) (w 0x20423dec315064d 0xe942c6881189e2 0x22661fd8898920b 0x15aa483c273053d)))))) (q (q (q (q (q (w 0x3fc08b456b81a6 0x242e1b787149213 0xcdc16780090509 0x14bc2d5490d866a) (w 0x1f8c11f45ab83be 0xe2c1c485568fc7 0xe2c1c4855a921f 0xc3e173830e9223)) (q (w 0x220442b818b1031 0x73a0c5c0b909be 0xa2a40cc0cf0196 0xa1c1a248578a8a) (w 0x26c38b83a29103 0xd1423783f69227 0x18940c58606922b 0x90a48bc64b0db6))) (q (q (w 0x1d2e10584210e96 0x98c06787d70571 0x624085426784ce 0x1eda48cc3f707e6) (w 0x114a48dc22d01fe 0x24761e8889d021e 0xc7c132491f8b76 0x248e02e80709243)) (q (w 0x24761e184351239 0x2172492c2eb088d 0x13dc07149278102 0x24ae16882849253) (w 0xfb2496c28b0539 0x1c2497c2df05b6 0x38a498c073004a 0x214196493382a6)))) (q (q (q (w 0x11743d5493584f2 0x24e62c485d4926f 0x1c4039802500ad 0x10d42428736804b) (w 0x10d424287848e6f 0xac16a80568f0b 0xae036807302b2 0xf3a02bc037111d)) (q (w 0xc0c3a3406d882e 0x10dc14483ec82b3 0x115c40d83a485ab 0x223e21584b08e8f) (w 0x134249dc43b0979 0x6c412644d18786 0x124449493d8172 0x25061c084b2927f))) (q (q (w 0xcaa42fc85f097d 0xf0c1e8494389b2 0x12143a184be928b 0xd3c1a88328928f) (w 0x31406381de9293 0x161440584769297 0x97404387668b0b 0x1d5c457480b84b2)) (q (w 0x97423d88af8b9a 0x1214366494d84b2 0x172a4a8c4c5129f 0x11d24a9c47b0e4e) (w 0x6dc0e44955878e 0xccc017833492af 0x8341ba84da92b3 0x7440df88e692b7))))) (q (q (q (q (w 0xa7a4aec33903aa 0x13324afc25904b6 0x96c40944cd8102 0x1fa425f496184b2) (w 0x1e5c0e447e9847a 0x1a223cbc0890fb2 0x227a3ecc6b51016 0xd1c35c480b8b86)) (q (w 0x1ce60fb8738913f 0x1f9c4b04963895e 0x258635e847b0baa 0x259629e82070f59) (w 0x11ec2eb853d0f59 0x12bc4b4c1f712cf 0xcac04c829e92d7 0x97412d83470d6a))) (q (q (w 0x1f9c2e6875704b2 0x2da4b6c47b0baa 0xe4c424496f80ca 0x11ec478829e9093) (w 0x974044832a91e3 0x7840ea408984b2 0x154c4af497181de 0xe5c4b74553809a)) (q (w 0x1d9e3b386b492bf 0x259a4b7c07f0bb1 0x25b419f4973841a 0x175a4bac6b9072a) (w 0x1ae24b2c47b12ca 0xc2c1de49778632 0x25e627085a0877b 0x25ee19a82cf066d)))) (q (q (q (w 0xd0a4bec53d0481 0x1c84228497f851e 0x96c43a4721879e 0xe1c1da425b84be) (w 0x2c048487585ea 0xa3c1a249818006 0x9740db880a851f 0x6d423a480b84be)) (q (w 0x2616235833e9307 0x251a44ac8950965 0x25b41a44987886a 0x22ba44fc89f0d92) (w 0xf7a457c25904ba 0xe3c1ac496d878e 0x1ad44bb85d09313 0x1a7a4a6c89f129a))) (q (q (w 0x221c0fb820d12e2 0x25c618c833506b6 0x19c44b888af0d69 0x11f42a985850d72) (w 0x161644f894d0d9a 0x188244fc4c50f19 0x1d9c35c831912ea 0x96412e858500f6)) (q (w 0x1b32310c7d90b0b 0x120c0db848512c6 0x1a7a3b3c5d709c2 0x1d9c405469f8e76) (w 0x254434f476788f6 0x138440581b70ece 0x1614344847b0bae 0x1a7c1c0894e8d3f))))))) (q (q (q (q (q (q (w 0x161434486211016 0x188623584aa8b0b 0x1a7e16482cd0666 0x115a3b3c20b0fc9) (w 0x58c21847d9860e 0x202e18e833e8fcb 0x1b22457c4850445 0x68422b45858b0a)) (q (w 0x253e43483ec929b 0x25ba4a8c74f0985 0xe1c1d14963836e 0x1b242c2896092e3) (w 0x25861c083328b0b 0x15ca4bac09f03e9 0x1b6c00780090026 0xcfc14989208ae7))) (q (q (w 0x6f40e749218686 0x6a43bb497781de 0xb1c1a782a48eef 0x8c411987889317) (w 0xdec18e8988931b 0x7be0f780a49313 0x1fba2e2c5c50391 0xfba240c6370902)) (q (w 0x10d42d3c4790b4e 0x11ec40e809a931f 0x26464a987b2903b 0x1eca4c9c0c7018a) (w 0x12b24cac0c7018a 0x18fa4cbc383085e 0x31426286651322 0x7841284991818e)))) (q (q (q (w 0x1fbc05e82250c6e 0x14bc28486171296 0x87c4c8847d0bae 0x264633289930c7e) (w 0x252a4ccc0f309a5 0x19924cdc22512a6 0x267639385cb08fe 0x18fc33281e10901)) (q (w 0x314063899d0f66 0x3144c786648903 0xb1414e40c58192 0xc5e28c8316931f) (w 0xe8c39588c3057e 0x194432e86430742 0x12ec25b85631322 0x324063843b1296))) (q (q (w 0x14bc2ea85890b9a 0x12de33284770bae 0x6cc22b83090bf5 0x1fc42fd45198322) (w 0x45431b499d8172 0x199208ac1910a32 0xc5c2b145199336 0xe9425c836b058e)) (q (w 0xe2c184894b08a2 0x2e44ce85fb0712 0x185c08a8519049a 0x265431f821f096e) (w 0x14bc28485890b76 0x175c2e685d50ba6 0x31c240866508ee 0x194432e86430192))))) (q (q (q (q (w 0x22941f740c99322 0xc5e1688282822b 0xe92240c38710b5 0x264c33244b786de) (w 0xa449e80508973 0x57c09d821d00ae 0xf741ef82d10862 0x3041e383fd01de)) (q (w 0x252c11286170cbe 0x1fbc31b81e10a5e 0x32423e85d70a12 0x14625c863f0cca) (w 0x14432a841911b9 0x19a423e85cd0e3e 0x25da028c6650192 0x1962060c1e1042e))) (q (q (w 0x158a028c051018a 0x59421740c5862a 0x31c3bc40c985ae 0x30e028863b0186) (w 0x30a063c2e9077d 0x254c3e740c380fe 0x57e01882828277 0x174210bc3831129)) (q (w 0x94210ec319068e 0x30c33242d783ee 0x1582028c0510c76 0x97c2ae40c384be) (w 0xf1612f83c485d3 0x1a7a12fc25f0a7d 0x101c4c542cb8596 0x108e1b884228973)))) (q (q (q (w 0x1d2a28cc4070b5d 0x1404b453f833a 0xdc447c4095812a 0xd741b382a4812f) (w 0x14403e84d486bb 0x158607081ca8abb 0xf4a2d7c2d10965 0x77a2fdc1cb12f2)) (q (w 0xfba30bc1e703d2 0x5bc0b686378f9a 0x18ee23087a482df 0x18fe23b89390749) (w 0x1184136841b079d 0x19460a480e68c87 0x3c00480130029 0x31c1dc46558c22))) (q (q (w 0xcb41388672818f 0x14424d841f0652 0x5ac0ba84568cb3 0x197622e893a82d7) (w 0x165232fc34712c1 0x175c2e684e10e3e 0x14622cac08708fa 0x14662288457029a)) (q (w 0x1e22332c74f10b5 0xf4c1e882c5083a 0x2ec05942c580a2 0x9de13b832a8cd3) (w 0x12aa0dcc1b90e45 0xe8234fc5c90856 0x21ba391c3a3057e 0x144265474b80a2)))))) (q (q (q (q (q (w 0x602880008997 0x135a339c0510ce5 0x14429044d780a2 0x135602884d48a43) (w 0x1452289c0510a25 0x144287451580a2 0x133e02884ce8a1f 0x4d2285c0510a15)) (q (w 0x144089413580a2 0x1d3e02887888227 0x1efa3bcc05111f5 0x1443e0478980a2) (w 0x1efe028898c8f4b 0x40a028c0510b89 0x17da2e2c4d509fa 0x135427c47c19202))) (q (q (w 0x1fbe18184568f9b 0x4c004800f0b21 0x89c3bc45918dea 0x16ba113c23f0486) (w 0x36c0e542cf859e 0x248414a83428b5f 0x58c0ad82528ef3 0x251c0ba87ce82b7)) (q (w 0xdc41b087bf0e9e 0x1142437c2110402 0x10ec25e889585ba 0x174c2dd85cb0e6a) (w 0x42414983f6914b 0x23e6135878891bb 0xfea43fc0f910fd 0x105425648fb8216)))) (q (q (q (w 0x57c1ee4901881e 0x3e41fd415f87b6 0x1fb443f88549277 0xfd24a5c4130822) (w 0xc0c1cf495381f2 0x17542c4833f070e 0x84c2ed439f88f2 0xfd401e83f292ef)) (q (w 0x262e149834492f3 0x1cc24c6c4350fdd 0x264e39a8991890a 0xa8c4cac0d310d5) (w 0x175428487e70236 0x104c207847d0bae 0x267607f81189337 0x267e23e85d70a12))) (q (q (w 0x1a024d0c8550d01 0x10843a749a3809a 0x6444d1899e934b 0x24024cfc70f0d02) (w 0x268e09f871310ce 0x11e42e985bb0fb1 0x19540c8870f086a 0xab415b82b30366)) (q (w 0x6cc30842ad933e 0x1fb415086810092 0x1a044a988548567 0xacc18386110366) (w 0x175c2ea85090fce 0x1c1c209819108fa 0xa1c3878411055a 0xab4383841307e6))))) (q (q (q (q (w 0x47c4d042b78822 0x104c0c883fb01f2 0x1c1c23e85d70a12 0x1c3c15b8411055a) (w 0xab616b8724823f 0x13408d8995053d 0x18440d986810806 0x47c14382b3060e)) (q (w 0x1424209840f0322 0x11f42ea87e70bae 0x1efa08fc70f056e 0x1344cd42b3883e) (w 0x103c20a84aa856f 0x7dc3d7886685af 0x1ebe19486da8cab 0x1f6635781910efd))) (q (q (w 0x1e223fdc26f0ff5 0x1dfc387495385ba 0x1cd43d381de932b 0x266e2eb85cb0a5e) (w 0x197a08fc11f0fb1 0xc644ac465f8632 0x71419647d98702 0x268600f80e2933f)) (q (w 0x143a4d3c04d1339 0xd8424e49a989ee 0x25f42e049ab890e 0x47c387497d8fde) (w 0xf601e8294823f 0x1a820e2c1c50485 0x1fc3ad49ad84de 0x26be1ad87dc8eb7)))) (q (q (q (w 0x16944a2810f07dd 0x166c48f49b18e3e 0x17742f185e50b46 0x264c2cb491f8786) (w 0x26ce13885209327 0x130a111c2230d31 0xc0c35049b5845a 0x6d40ef46a184de)) (q (w 0x107420d874e936f 0x1fae3f587dc9373 0x25ba01dc03b0529 0xcaa4ddc70f03ee) (w 0x26ec48049bd84de 0x27060228520937f 0x24ce1e98933079d 0x270e1c5843f0979))) (q (q (w 0xeda4e2c2870fd9 0x1ef24e3c395068e 0x9e41e949c986c2 0x20442eb40dd81ba) (w 0xe921e9c04d08fe 0x204617e82a30586 0x26524e5c22911e9 0x1eba4cac6810342)) (q (w 0x1fc255835b0702 0x1a6448089bb08ca 0x105424c84c51346 0xadc38747af881e) (w 0x27360408948856f 0x12724e7c2e10fd9 0x274e20f89d186e2 0x115a053c0a70651))))))))) (q (q (q (q (q (q (q (q (w 0x275e16e89d58876 0x106422482b70dfd 0x10141b2874e856f 0x79c15f82150d8e) (w 0xadc24e849f08b2 0x222c25e843d0876 0x16ec2e587350e52 0x1ebc38984850ba6)) (q (w 0x11fc2e687570d5e 0x251a4ecc6810e1e 0x1ebc38982b71182 0x175c2e687570d5e) (w 0x1a0423f86f5132a 0x8543a748c18e1e 0xd3c21e82bf0406 0x127424f845308b2))) (q (q (w 0x10144ec89d71182 0x174c2dd87290d8e 0x1abc3d78713090a 0x11fc2e68757132a) (w 0xe32460c70f0dea 0xd3c4ecc5170aea 0x107c3638405110e 0x1214460844b097a)) (q (w 0x265435787af0e26 0x1cd437a85cd0eae 0x276e387847f0b96 0x157404d804309a9) (w 0x10144ed81e70a26 0x66c0ca84f10d8e 0x1c4c460844b128e 0x1d5c4ca86af0f5e)))) (q (q (q (w 0x1bd423f85d70b9a 0x12f44e7870f0d02 0x172c39a844b089e 0x1c4c24285d50fce) (w 0x17343ab86af0f5e 0x230438786f508fe 0x12724e7c681132a 0x1c4c242872906ca)) (q (w 0x17343ab86af0f5e 0xa8a4edc70f08fe 0xddc2ab49dd809a 0x222c0f3851313b6) (w 0x66c0ca86c7080a 0x1ca424f849d114a 0x1abc3d78713090a 0x1c3c23f85cd0eae))) (q (q (w 0x80c3a749db8d02 0x27724efc6c7080a 0xd3c4ef82c3057e 0x229424e849f13b6) (w 0x23040ca819b139e 0x1abc3d78713090a 0x1d5c39487e7132a 0x1a0423f85cd0baa)) (q (w 0x4623d7c6f50e1e 0x26ec34c417182e2 0x12f4264886708be 0xd6c22482d70962) (w 0x4fc20a83a10746 0xe86389839d081e 0x115c21a894b0e0d 0x17543f385d70a12))))) (q (q (q (q (w 0x1c3c23f85d30b76 0x7b44dd48c18606 0x1d3c43388f50d32 0xe941ad82c70962) (w 0x66c225844f0d5e 0xe2c46081a1032a 0x4fc20a83a10712 0x1cd4363840f080a)) (q (w 0x11fc2ea85890b96 0x1c4c38786810f5e 0x35c2ca869883db 0x11fc33185d28743) (w 0x12343a745958e1e 0xbec22684bd0916 0xe8c36384050602 0x17542c485cb0e6a))) (q (q (w 0x66c0ca870f08fe 0xf241d042fb8b2a 0x15ac1f043a18e1e 0x2774143826907f6) (w 0x10d4383804d0fda 0x104c207841108a2 0x17543f385d70a12 0x1c3c23f85d30b76)) (q (w 0x15ae11888f48823 0x1044180844d0e9e 0xe241c583a10dfe 0x16540ca819b05f6) (w 0x172c39a86c7080a 0x26ea17dc70f08fe 0x35c25886991306 0x10541d2841106b6)))) (q (q (q (w 0x17542c48413081e 0xc64181870f08fe 0x7b417d86db0dd2 0x7b634087af0e26) (w 0x1cd425e844b056d 0x1214387847f0b96 0x16ec15b87ee85f7 0xade387847f0ba6)) (q (w 0x112c3a78231128d 0xe241c582b7032a 0x1014210841f05f6 0x121441b870f0d8e) (w 0x11fc2e6872903da 0x7b638786810f5e 0xade243834f0939 0x1d3c2448201093d))) (q (q (w 0xb5e1c082d68403 0x18c40fb80bd04a5 0x175c27082fb8e4a 0xb5c34c86db08f6) (w 0x8b435784c51346 0x1c4c387811f044a 0x10463b9870e8743 0x7241ad81f70965)) (q (w 0x1cd438e87a70652 0x17342e584e10eae 0x1b6c043847b0bae 0x13144d182d70d32) (w 0x103c1d084110d5e 0xe8638986f50e1e 0x142c27d81031335 0x1cd426188d9086a)))))) (q (q (q (q (q (w 0x434202847b0b96 0x65c0ce870f03da 0x89417d4411845a 0x131416b86db023e) (w 0x12260a5874e85f7 0x12340e4843b0586 0x130c19583290916 0xbec38e84c10f4e)) (q (w 0x13843ab87350c9a 0x11ec2eb85cd0b96 0xb5c34c86db010e 0x104435784c51346) (w 0x1c3c36384050742 0x216a17dc7130dea 0x222c17d43a1890a 0x10843df44118e1e))) (q (q (w 0x221c24f837106c2 0x121438786c7080a 0xc5420f82a48b2b 0x844194849d0a2a) (w 0x78434c808710de 0x10142ca81f7049a 0x8940f6811f0d8e 0x1ca43ab85d70a5e)) (q (w 0x1214387847b0b9a 0x1b6a2cac2310466 0x2f42ca864d911a 0x10ec1ca822d0d5e) (w 0x1bd424284bd0c62 0x11ec2e587350dd2 0xf8217dc70f05f6 0x10422cac6ff0ed6)))) (q (q (q (w 0xbee387815905f6 0x115c208c14d08a1 0x1a060cb85128cc7 0x268c34c81b7137d) (w 0x2b402a80748dff 0x2404258835b0762 0x27408f840f082a 0x7dc30880bb016a)) (q (w 0x8b411c823f0c0a 0xe1c0a1813f0476 0x104279853d05f6 0x13c404086310136) (w 0x15638784770bae 0x15435784c50dfd 0x1aba02ac6f50e26 0x12c426281f712ce))) (q (q (w 0x15436d838105ae 0x1c4c387840f082a 0x132425640558dea 0x8ec1ce840f082a) (w 0x2b6116823f03ee 0x101411cc5211221 0xb5e00d82fb0d8e 0x1abc43389af0961)) (q (w 0x103c09f8415015a 0x17542c485d70a7a 0x154389870f08fe 0x1dec18082d6815b) (w 0xd6c03f83a50136 0x1a640db89bb0962 0x17542788589015a 0x105402a847f0bae))))) (q (q (q (q (w 0x156389870f081e 0x1ef420c82690b29 0x50c09f834f056e 0xbec0f68413081e) (w 0x142c27d40ad80aa 0x127415f84508287 0x16ec2e68729083e 0x4fc32a42d78ba6)) (q (w 0x15d44e98516827f 0x89425f843b071a 0x1014056813f049a 0x78417d811f0d8e) (w 0x47e02a848503da 0x1d3a09fc2e10539 0x1dcc0cb844b13a2 0x1d9c3638405015a))) (q (q (w 0x10ec32680550e1e 0xe1c472822d097e 0x2b602a848505f6 0x1bd408f80bd0c61) (w 0x4fe16e813e823f 0x47c32641ed84d2 0x1ca439a80ad0d5e 0x17342e5853d0eae)) (q (w 0xbec1c384790bae 0x2b637486f50e1e 0x72208fc1430205 0x50e02a84a1105e) (w 0x15424280ad0445 0x6dc10981428447 0x88c36d83470632 0x175c2e684e10e52)))) (q (q (q (w 0x1c3c02a848508f2 0x2b434c86e90dea 0x50e1b787dc815b 0x88e23f85d50b12) (w 0x1563878055015a 0x2b611782290a25 0xfba17dc8790e61 0x10d442d830188b6)) (q (w 0x101613787548763 0xd12207c4730689 0x22c29044138072 0xb84171875c882b) (w 0x181624387aa8b2b 0x170a023c0470235 0x8b425f461183d2 0x45c32881188c63))) (q (q (w 0x175c278883a8c9b 0x21c4de465188fa 0x87c26282568cab 0x1abe00c88ea8d33) (w 0x1b1e00c801f0235 0xb8e16d82e308a1 0x233a36dc43d0985 0x10ac1f046e98462)) (q (w 0x1bfe02d803e8deb 0x1c1e24681e70981 0x143a387c0c30b85 0x156a389c19b032a) (w 0x1aca3aac37106c2 0x15434386411162 0x1dae07f83f08ecf 0x12d625a84350e1d))))))) (q (q (q (q (q (q (w 0x1cfa0a2c0550289 0x1543e1470f80aa 0x137e02a84de8e7f 0x229a12ac05504a9) (w 0x15410d477380aa 0x2602a80088437 0x6c235fc0550d7d 0x15400741b180aa)) (q (w 0x4e02a8012801f 0x62a3d7c0551219 0x15449e418b80aa 0x15602a87768f7b) (w 0x39a3bbc4f70e25 0x64412647c382a6 0x20de0048592905f 0x15f2327c3750c9d))) (q (q (w 0x4d42bc457d8026 0x4c0078836826b 0x2400985308af3 0x3042498996906f) (w 0x6a40ab80550d7e 0x25b2060c21f0d32 0x3c2be486f87fa 0x814289457d8012)) (q (w 0x21c348487983f2 0xf5620c83d4914f 0xcaa035c05d00d5 0x16c30048b18586) (w 0xd5624383549183 0x15f6185830d0af9 0x115a41bc00f106d 0x9c414f48cf8872)))) (q (q (q (w 0x30626280c091b3 0x221610f88850f19 0x952472c1af0e1d 0x956110821900aa) (w 0x23e2060c8190181 0x13fc08148eb84e2 0x23e604284d689ff 0x114a480c43d097d)) (q (w 0x53c072490d887a 0xafe15f829c927b 0x115a4a5c2ed07e9 0x3ac269496d9036) (w 0x260e16683ba89a7 0x24321aec4ff06b9 0x52422944ff8222 0x58c1688430932b))) (q (q (w 0xf740178316932f 0x4041f7431787be 0x107c4d244398872 0x1e663cc83269337) (w 0x1ca4d1c16b0b89 0x9024d2c127024a 0xa0c39f49af832e 0x1e6613787988e7f)) (q (w 0x15e24ddc0490541 0x1c3a4dfc37b0706 0x273e25682510856 0xfe24e8c1971219) (w 0x217c44e49d38866 0xdc41b0874e90bf 0xf2e1e5832a913b 0x1c92184c3090749))))) (q (q (q (q (w 0xa1c4e949db8a3e 0x3964d480e493a7 0x277e1bd83830b8d 0x2786228881b0745) (w 0x95412b88e504a1 0x5fc35f4255817a 0x224e025889282ff 0x1a6412881570e1d)) (q (w 0x1a662dd87ee82af 0x23aa472c70f04a5 0x13840e6425984b2 0x278e05e861a91d7) (w 0xec24f2c77304a5 0xfda1d8c5a30e6a 0x24f4392494b9296 0x147c0e6493d901e))) (q (q (w 0x8fc3b887a68a3f 0x274a3b8c22d0eea 0x13448947a781f2 0x12ac16685c893a7) (w 0x274e18189d293cf 0x232243cc19710f1 0xd1c3ec48c9805a 0x19ce12e86728fb3)) (q (w 0x266a060c1e10181 0x101c4dc499b880e 0x5be080816e9373 0x302162c7910589) (w 0x131412a40c1843e 0x1966203865884ab 0x20123c8c3d90965 0x1e4c08a85f708c6)))) (q (q (q (w 0xb9c1f94115886a 0x27a612c832a900b 0x1d3a4f5c15508a5 0xc2c1dd49ed8916) (w 0x27c6164828293df 0x86e10d88c70289 0x1722463c469095d 0x25b41d145c98922)) (q (w 0x94c0d686be92db 0x8fc43c824093e7 0x27d602f80b690f3 0x9f41f049f7872e) (w 0x52422c49f98852 0x5fc12b49fb82a6 0xe142e3417f84a2 0x674056425186fa))) (q (q (w 0x8243408240815b 0x824289425783f6 0x2b4121468183f6 0x83c28940ad847e) (w 0xb24142420f83fe 0x27f618585728593 0x8140e681490485 0x3c009826093ff)) (q (w 0x280613f827d0572 0x46a2a0c54104f5 0x71629e8509038a 0x1f72501c0a10b25) (w 0x22d249cc4771272 0x1c8e39183a31186 0x22d611980fb0f9d 0xa441fd82f1007d)))))) (q (q (q (q (q (w 0xa4626a820e807f 0x12d2178c4c502fd 0xa144b04a0589aa 0x21ae20b886a940f) (w 0xce2504c0490c25 0x2400782650122 0x10a450082b90026 0x147e28f809a9417)) (q (w 0x11f42eb84f11079 0x28362358332907b 0x73a507c07f12ad 0x32c067821f03c2) (w 0xe044ac8a069423 0x11ac4b04a0788d6 0x285603785fe9427 0xe044f382cb140d))) (q (q (w 0x12bc1eb8a128597 0x25821ebc3811282 0xe045008a0b0c42 0x258603d86508c43) (w 0xe92113c681044d 0x9024f3c2fd06da 0x89c0c9c22b0326 0x1c40b08024844f)) (q (w 0x173438f891c82c3 0x174c2dd85cb0b46 0x56e0ad842e923b 0xf6a471c48311c5) (w 0x28342574a0b882e 0x12960c884a4941b 0x21da1d8c0ff0761 0x172c39a885b11c6)))) (q (q (q (w 0x1e3a471c5d30b76 0x664121478f8086 0xf1c20041998412 0x105c06983e107c6) (w 0x226c22c811b04d2 0x26ba025c1a30096 0x2b4340811b8456 0x2b2121c5570457)) (q (w 0x279c12140ad8d02 0x196032818e8487 0x19ba44dc023079d 0x23dc3b549af93c6) (w 0x23de20b88768ed7 0x16ec471887508ad 0x21d623f84350ba6 0x21da471ca110c79))) (q (q (w 0x11448349e38292 0x11e0d18046920f 0x20ae2ae882b09a9 0x28443204a138456) (w 0x285e267851a9423 0x8fa50cc2290e9d 0xb3c2174a1b8d02 0x287618188da885f)) (q (w 0x9bc2fd84650f35 0x10242d3479b81b6 0x9bc47945a78816 0x28861898344943f) (w 0x1e92511c0830a41 0xde41db4a2581f6 0xe6c14a4a278722 0x217a1a0c33f0682))))) (q (q (q (q (w 0xfca42fc2330202 0xc42416c3f5105a 0x2ec1da82ab0562 0x20721dcc37b0772) (w 0x202c3134a298092 0x220415043b98772 0x176a515c5d50fce 0x1fc2578a2d83ee)) (q (w 0x28be1bd84910d1e 0x1a94248837b12d5 0x12441bd8a2f113e 0x7340a880aa945f) (w 0x11427084f300a2 0x1fc23e881d0bae 0x12bc0fb877302d2 0x25ac351878d0d1a))) (q (q (w 0x27435a864b0db2 0x12445178989068e 0x1a4a04ec3b906f6 0x11d2055c7fd1286) (w 0x20720a8c0cf01a2 0x88425944f38a4e 0x25ae02486068a4f 0xd1c3ec80910ba1)) (q (w 0x1c7c4414a2f8632 0x28ce4b5881c9463 0x136251ac26f1105 0x1c7c259832b082e) (w 0x27dc30044d98eae 0xef61c983bc946f 0x130a1dcc38f0771 0xcb251cc38b0876)))) (q (q (q (w 0x13c4042809b003a 0x28ee2c187570b1a 0x1ca507c213141d 0x26c42f84073817e) (w 0xe8421a87850bde 0x25d23c2c4190786 0x1d8210cc4930432 0xc1c02547438e86)) (q (w 0x2761c8809c8097 0xe4628a85b1084d 0x19b22d8c3070c15 0x25d634687fd13ba) (w 0x1e6e3cd84611379 0xafa4d8c4350b1d 0x1ca43d842bf8586 0xa7251ec4770b9a))) (q (q (w 0xae2497c92f0512 0x266c2284a3f863a 0x24de49b83289483 0x10c406880cb108d) (w 0x155c340484787ba 0xe2c1b686610c8a 0xd3c29e8241032e 0x11fc0ac89390bae)) (q (w 0x28fc13345e18bc2 0x1c00883fb051a 0x99e06880cd001a 0x178611685e10ccd) (w 0x3440658139108d 0xa1c3dc83e0908f 0x69a51fc4290f73 0x5643334a17942e)))))))) (q (q (q (q (q (q (q (w 0x10641b787d09487 0x3400380110aca 0x1b2c23b85cd0e52 0x19ac00680070022) (w 0x8cc2dd8a40948b 0x11dc4a385d30462 0x442c784350d96 0x19ac322800d000e)) (q (w 0x10c43dc83fa9483 0xac415587e7088e 0x54423b84970baa 0x162c18c8a410d96) (w 0x4e452283890716 0x32c00680070022 0x50409e80d1019a 0xd120a0ca430606))) (q (q (w 0xe1c09e826705da 0x50406880cb13f2 0x1c521858b0632 0x1f72176c00d0022) (w 0x16ec28c8451058e 0x11fc2ea85d30b12 0x50424c83030c8a 0x290c1c583890792)) (q (w 0x44176858f086a 0xbb6333800d000e 0x10e4228856b1371 0x174c2d187350b76) (w 0x10d436584790b96 0xc0c322858f0786 0xbb42b2838b0712 0x3400380111486)))) (q (q (q (w 0x8c411989b88f73 0x1f3a520c4bf08a2 0x238c27e8a458206 0xaec201890f021a) (w 0x10f425d826707ea 0x1cd42dd8a410866 0x175c2e585d30a5e 0x191406880cd08f2)) (q (w 0xe2c1c483030cc2 0x120c1f282ed0aca 0x162c18c87b902a2 0x1c52185e10c82) (w 0x199c0a0800d0022 0xbb6043879a8283 0x1c32589ad0ac9 0x504181800d0022))) (q (q (w 0xfec51f82668acb 0x146421984350cb6 0x17542e987e70b76 0x162c1c586cb08fa) (w 0xd3c1b383690cd6 0x32c00680070022 0xc0c32280d1019a 0xf240a0864b1486)) (q (w 0x506181863f0aca 0x1596135841f0e35 0x1c00881410d95 0x7ac2e64141801a) (w 0x1ca440a41eb88fe 0x178623d85cd0eae 0xbb606d852505d9 0x1d1421483830955))))) (q (q (q (q (w 0x341c982950572 0x2f443d42b98772 0xcee048833a8957 0xe044a0842f1419) (w 0xd1c1c08874885f 0x16f40fb81d30126 0x50432980cb019e 0x4400386cb0b16)) (q (w 0xc2c1da4525801a 0x10bc1dc8a010572 0x24c1a383810cbe 0x33c008813903a6) (w 0x1b2a15cc0cb000e 0x25a415c474592ce 0xf9429281a5002a 0x1b2c2c581410ca6))) (q (q (w 0x560038011001a 0x3400880070e89 0x280414683f68573 0x197c21783b907ae) (w 0x7dc0e98093068e 0x4e400a865b0572 0x34406680cb019e 0x1c2c581410ca6)) (q (w 0x74a00ac00d0022 0x2844433853112c2 0x32c06780150c82 0x1c3658499027a) (w 0x8fa00ac00d0022 0x11411684d504ae 0x175c29e84f10136 0x1b2c330864508f6)))) (q (q (q (w 0x1ec0068011000e 0x15ec06580cf03a6 0x194c00a84c5019b 0x1c008800d0282) (w 0x54262857b12d2 0x3436581410ca6 0x24da00ac0070022 0x7dc36580810eca)) (q (w 0x44006864b06ea 0x4e600a866b000e 0x211c1fe86510a61 0x1734394887d0cae) (w 0xd6c19a807b08ee 0xd1c0fb866b110e 0x1b2c00a81410ca6 0x120c0068011000e))) (q (q (w 0x54609c831902a2 0xd944cd81ed0665 0x127c119823106b6 0x12144c883a10f56) (w 0xc641a381f70c8a 0x172c39a85cd0e52 0x163c23c85d50fce 0x19ac0a0865302a2)) (q (w 0x1c36580150272 0x1b2a00ac00d0022 0x3400880070ca2 0x32c06788e88273) (w 0x78409c8530819f 0x162c00a80cf1032 0x3340068011000e 0x44006858b002a)))))) (q (q (q (q (q (w 0x8b43f44015800e 0x138450740cd890a 0x164c067c4790bae 0x4400386cb002a) (w 0xd1c19d4139801a 0xd6c3cf83ce82a3 0x26f40fb832d08c2 0x192c392808704de)) (q (w 0x1c2c983c902a2 0xa0a0a8c011001a 0x7b625983e10706 0xcb401181ff0e59) (w 0x14bc330864506b6 0x21c0db85cd0eae 0x1384392880f029e 0x26c212bc4790bae))) (q (q (w 0xbd4492845104ce 0x105c21482570776 0x192c39281f703da 0x16ec09e80d10196) (w 0x195c30c83950ba6 0x17343ab871f02a2 0x162c23c85d709c2 0x4400386cb0b26)) (q (w 0x5043298015001a 0x4e433584c5145e 0x5043298619017a 0x44003858b002a) (w 0x25942bd40cb801a 0x1c36580150b26 0x1e065800d0022 0x562006c3610941)))) (q (q (q (w 0x98c1a28011870e 0xf3a00ac00704ca 0xdc42b240cb852e 0x4e602481a681a3) (w 0x4f617f82f913b1 0x12e20a0c08509a9 0x5463f883090716 0x98c2c883950689)) (q (w 0xaa415a82af04ca 0xcda0f6c623000e 0x6242234257868e 0x7b20c4c3f707e6) (w 0x69a00ac6cb002a 0x142c28a851d02a2 0x5463f78451029a 0x23f20f6c3470665))) (q (q (w 0xad415482af002a 0x13fc3a74015800e 0xddc1b28203042a 0xe4c19f426390fa) (w 0x275c21d875c84cb 0x117422d879884cf 0x1f4445282628553 0x17343948419090a)) (q (w 0x174c2dd85cb0e6a 0xaa6154849c84c7 0x1d5c38f8405064d 0x2b641580ac855f) (w 0x242215ac1a112f9 0x13451542b9809a 0xcee1468860866f 0x1be03780af00e9))))) (q (q (q (q (w 0xa6414b89711455 0x2322057c5d50b12 0xe3c405429982ba 0x10161cc8a0087af) (w 0xc6e18d808d0669 0x1d6a217c21f0fc9 0x13fe11684b9836e 0x18fa292c3950ef1)) (q (w 0x15e204bc369012e 0x1372298c30d0616 0x16fc46a44dd809a 0x14bc2d286368acb) (w 0x162e1ca861c8af7 0x251201dc2ef0075 0x52620e88770292 0x168c2cd80cb0e81))) (q (q (w 0x32e1e185dd0bc6 0xfc2177c0450545 0x17c22c7c80d10d2 0x15ee25f85f70af6) (w 0x11622cdc30308a1 0xd5c24b46198336 0x1a2a0f8c1f108ea 0x17543f3880d015e)) (q (w 0xd0a057c04d08ee 0x1f9c4dd435785ce 0x1cd417d44758baa 0x15e217dc4350b46) (w 0x58224bc3990736 0x5860d680b900ba 0x118419e828707d9 0xff446e41ad8626)))) (q (q (q (w 0x28c42db433d878e 0x1e604f80788c47 0x1a4434d835b1271 0x28da04fc319066a) (w 0x89412b8269127e 0xcec34a80bd1322 0x17543f385cb0e6a 0xc642e8869d08ee)) (q (w 0x834343861d0d36 0x1a6c2e8869d110e 0xd6c1bc85790632 0x25ec18c8335013e) (w 0xe7c348409f8632 0x1a6c18c835b06fe 0x2c008877884af 0x18f434889590122))) (q (q (w 0xa9c04f869b0632 0x149430e401184ae 0x18f401780910016 0x95c04f8333054e) (w 0x1e22005c3190022 0x125c30e4011808a 0x11e2005c00b1062 0x2704488402f84c6)) (q (w 0x279c04d83a30123 0x175c27886970d12 0x1a6c23f85d50b12 0x27e00583470d22) (w 0x1a2446180110135 0x16242eb84f10d2e 0xbf434d847f0baa 0xd1c348809f05ee))))))) (q (q (q (q (q (q (w 0x244439140118016 0x1a5c3448238813f 0x1f9c2c480991022 0x1a44008847f0baa) (w 0x95e005869b068e 0x1a5c34485210e45 0x95c00583470d22 0x11fc2ea858900fa)) (q (w 0x27a005c69b0022 0x95e03e80118a42 0xbf638f8729102d 0xe7e21a862308a5) (w 0x125e1e383fd09a5 0x134e01682d30505 0x1d5c13784191285 0x20c00045258e3e))) (q (q (w 0x188e3be88388107 0xfe41fd83c70805 0x1134143811901f2 0x13408689dd053e) (w 0x464219893a87f3 0x1a8a31ec1a1129a 0x58c0e9463f841a 0x1d3a0b1c0f307ba)) (q (w 0x20cc1304641812e 0x3d400a464587be 0x13447846458c8a 0x195e1ba87d08ca7) (w 0x12c218ec31d0fad 0x3cc37a465b870a 0x12b41d684b08cc3 0xc541b08354875b)))) (q (q (q (w 0xde41bf883686ab 0xef605f83bc8cd7 0x2f410f84c502ad 0x149e216852682af) (w 0x18f237ac0450f99 0xa1c1f58695078e 0x434150894d12ea 0x18f60d08855009a)) (q (w 0x10cc1fc83eb0d29 0x1a4c06985b28e47 0x123c308823c8b67 0x144426783150452) (w 0x1a5c07384f5078a 0x53c42742298d12 0x16cc22981750452 0x14f42e58695078e))) (q (q (w 0x22dc42a85d30b76 0x1a4c0d085d70a12 0x9c413582690ff2 0x1f9c15082f9053e) (w 0x8a6026847f0baa 0xf9420088f707c5 0xa7c34982690452 0x1f9c026810d0ff2)) (q (w 0x34c2e985bb0baa 0x11fc2eb8509116e 0xa5c39142298342 0x18f21e2c45308b2) (w 0xc54195448f8892 0x15142a4851711f2 0x16cc4ce828a8b67 0x115c17f82f9052e))))) (q (q (q (q (w 0x215411483c5091e 0x14243ab87e70b76 0x175c2e685d50ba6 0x1a2434b81a108fe) (w 0x263a114c04d0642 0x1ca415f87d10582 0x11dc2ea87e70b9a 0x1e60e08078852f)) (q (w 0x86215fc0bb13ed 0x101c1c84219846a 0xabe13782ae8583 0x144a025c10d0095) (w 0x17321c8c5571202 0x2400a43c58ad2 0x1ec40a981c68013 0x1ca42eb84e10422))) (q (q (w 0xda43d5448f8b9a 0x121c1a784a08ad3 0x8b43e086308b67 0x18f616084508c23) (w 0x1c8e1858393076d 0xb7e16f82dd0eb9 0x18d2247c48f08f5 0x12e23a0c6ed072a)) (q (w 0x1c2a25cc22d040e 0x24bc3394745934e 0x1d063a0833e8eb7 0x15ea0d2c1a502ed) (w 0x1e6607f8765886a 0x1e6e3ab871f10c9 0x1cfa3cfc2f70745 0x62448c82a70006)))) (q (q (q (w 0xc5412c473f878e 0x89a3dcc32d0652 0x13c43c7853d09aa 0x90a113c47f0bae) (w 0x1cd42c485ed1472 0x175c2e585d50a7a 0x90e2c2822d08fe 0xcb44de82c70ce5)) (q (w 0x2c34642c784de 0xf2404080aa8bdb 0x11f42e6871f0eae 0x20416340ab8d36) (w 0xbe4055844f11da 0x175c284869711a2 0x17543f385cd0eae 0x1a3c2f6869b08fa))) (q (q (w 0x148408d850e8157 0x163429e853f1476 0x1f742c187290b32 0x1d540a789288237) (w 0x21f41ea8085114a 0x12142928419064a 0x1ca438f86890d2e 0x9bc34d847d0b9a)) (q (w 0x152416d828a8a7f 0x26447c829f0546 0x1bd4230893285b7 0x166604d89bd008a) (w 0x22fa0b3c4d302cd 0x18622f6c01d0046 0x25c3df46198842 0x1a4449c869a812f)))))) (q (q (q (q (q (w 0x1a44005868d06d6 0xa1c51046918d1e 0x5960b288968deb 0x8b425f82db1089) (w 0x17343ab87b88f1f 0x114a3e0c08108fa 0x109a24fc49f0296 0x10ec2288457029a)) (q (w 0x148412c85ad05f2 0xca4161827106c6 0xfba213c9bd0656 0x288421345ad83ba) (w 0x1a5c040861d072a 0x17343ab86910d12 0x1a3423e85d30b76 0x109e34d868f0016))) (q (q (w 0x114422b814d142d 0xff429f86928faf 0x112c4d547e9821a 0x19b41fc885504b2) (w 0xfcc1fd80f90fd2 0x10cc34b834508de 0x1ca42eb85090876 0x11e42ea87e70b9a)) (q (w 0x2c346869b084e 0xfe634786910b16 0x23ea055c0ab0a7d 0x180402f805d088e) (w 0x175c284804b016e 0x174c2dd85d50fce 0x4341e3869b08f2 0x14fc02588c08a7f)))) (q (q (q (w 0x175c2848225016e 0x174c2dd85d50fce 0x1d741c380ab0d26 0x2f423c85cb0e6a) (w 0x251c30e86910d0e 0x14fe213869b07f2 0xb642c5c9cd13b1 0x14fc33683fd0312)) (q (w 0x1a5c0558693078e 0x121416b839d0d12 0x1d7434885cd0eae 0x109c23c85cb0e6a) (w 0x1a3a055c69b07f2 0x2ac1fcc68d0016 0x16540ee83f08157 0x1d741fc89cd13b2))) (q (q (w 0x172c3ab85a30e6a 0x11e44a382d70b9a 0x1a5c05586950bfa 0x1a6c348839d0d12) (w 0x109c4b98427090a 0x26415040ab8d36 0x27644d589490892 0x1a441ce86890d2e)) (q (w 0x173439487570876 0x222c23c85d50fce 0x2c346869b052e 0x109e34780ab050e) (w 0xc541aa80a7110d 0x1a5c210899b113a 0x1d5c21d843d0d12 0x195c34d84790b9a))))) (q (q (q (q (w 0x1a6c23c85cd0e52 0x109c25d823107f2 0xd563ab89cc814f 0x172c39a83f90eba) (w 0x29c34d84790b9a 0x1474026813887f3 0x275c15084210a16 0xfe44ec82df114a)) (q (w 0x1cd43f385bb0eba 0x174c11682310466 0x251c16b85cb0baa 0x1a5c24280a708f2) (w 0x1a6c348839d0d12 0x2622053c0ab050e 0x21bc29880f11406 0x9a43fe866d0c02))) (q (q (w 0xa8414e87ed0092 0xe5405e83bb05ea 0xa344df8293050e 0x11f42ea87e70156) (w 0x1a6c347800b0d1a 0x29c34e8691098a 0x2844c441398c3a 0x3c421485930af2)) (q (w 0xf1c1fe83df07b6 0xa3434882690ffa 0x8a433680ab0526 0x1a3409c86870c3a) (w 0x29c34e868f0016 0x19cc19542298d36 0x10ec17f804507f3 0x1e3c14e829f05b6)))) (q (q (q (w 0x1a5c09c86870452 0xf9405582870d12 0x172c39a85cd0eae 0x1a3423e85d50fce) (w 0x4e634d868f0016 0x116c0a68631142d 0x15ac22b845102d6 0x1cd42dd83f107da)) (q (w 0x172c2e9876b0b46 0xa1c34b806708fa 0x1a6c09c85fd0d2a 0x11d2033c0ab05ea) (w 0xa1c033860105ea 0x19e34d847f0156 0x13141dd808111a5 0x2c34680a70d3a))) (q (q (w 0xe1c30e868f017a 0x1184318885b0d0e 0x168c39a83ed08b6 0x11fc2e685cb0eae) (w 0x4e434a85fd00ce 0x1a6c34880ab050e 0xdec1c188fc8017 0x29e10f800a80cf)) (w 0x2232055c2c30ffd 0x9940074139872a 0xd1c3a0421f87ae 0x2298632)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26374324228),(3,163),(4,981897982155833478),(5,1474612),(6,14020088513048997437500),(7,119860593524871),(8,12986985262783440371716),(9,119860593524883),(10,9798992004),(18,62871669684270893737582734),(21,66800826099900788803485832),(23,563016480989159490),(29,15436669071),(30,126457663250599),(31,8523413689380193239175),(35,162730472669201),(37,13578280981671096688657),(40,6247244621162532862840330510303236),(42,869296994543542434),(43,1044962122310688903),(50,71938724074897649618436255),(51,1139534415615672526),(53,53199193144132843315757192),(54,1603411766250586180),(55,67405289081771194986889352),(57,68009752068149049088393352),(60,968376734893375635),(65,216058464477205),(68,186922681524277),(72,3911146645022183014409),(74,14228553877),(75,4237604392511472741376057127935633982719778860),(78,77380587521267887567216724),(79,14611406631727425749058),(83,139101174472756),(85,1711436586065436741),(86,11807177273348322762798),(87,968389376726540329),(96,9335065917328211648672),(97,222108194734179),(98,15385134050510482612274),(99,9445746396616225054880),(100,15906668685),(101,14056914439506230026321),(102,14095024016102747807804),(103,8389599285),(104,1711554783766814797),(107,125356473065513),(110,13134536697925339521029),(113,10773132750418941878276),(114,262473513614020486333089488900),(115,10773348927599370608644),(123,1026915284316102788),(129,1324114368627277863),(133,95668787273862),(136,210014908588079),(137,841831266974935055394060533764),(138,56631157571622),(141,37782843009600535229120577),(143,32040297616812779986288679),(154,1580821747216007212),(156,123709488275615),(157,66524614664230),(158,3911142141423495290946),(159,180326282944580),(160,222656809418773),(161,23623344225),(162,102266259734690),(164,1657520382855127085),(168,500954132370763483525910338882006084337704),(171,76472859994754359898685599),(172,8120967262),(173,77379997238960083688734880),(175,8707908163813708038348),(176,62871669760841434258464913),(177,70126147164347284642439316),(178,15905955972),(179,71334445664062866655125668),(181,202315508604967),(183,1612459097813557295),(184,10920756244804012417032),(185,170427658133519),(187,21475369008),(189,129359121261711106125381646),(191,633901772789642016570379354272),(194,9445602263833211363488),(196,1044962122311254214),(197,77378373727310567179542673),(201,175926222905385),(204,175926222889001),(210,21475368977),(214,108207052182773762571952211),(216,869296994543485073),(220,1387155418501308469),(226,130868618288730361684992008),(227,169328817643556),(245,68727597793372),(246,8302025743299115630788),(247,119859586490514),(248,1135031365005623451),(249,1711436586065240109),(256,517249969098023311461261407400700556984364),(263,1819512527668027438),(267,77380587521266241387331744),(268,9334921798841399500947),(269,77380587498728999716487330),(270,1139534415213011092),(271,8302007728900404772999),(273,8389599329),(275,544993833457819689),(276,1135030815585640572),(277,222122824515649),(284,3911146645022183014404),(289,66527567814721),(296,1139532216055480440),(298,76472859994754359093379231),(299,12986985262783440371733),(300,477431044229414981),(301,24025817155),(303,216060880781411),(304,887298196832829572),(305,1697925786109780034),(307,1720577376184295472),(314,1612345298024915023),(315,12544168821175965876229),(317,11953940565911115702276),(320,125358554316997),(321,116561924366468),(322,125358017388676),(325,179227241070663),(327,999917328870793351),(328,3911007014740493189124),(330,126457663250566),(331,68727597539398),(332,13221798029),(338,15053020595190753755202),(340,14020088505353087189077),(342,762648442573548583151936905269),(343,1878056576125411364),(345,309517956961044677848063270956),(346,495449289687285801),(347,1711436585126060123),(348,162734633459748),(351,1013423728363823249),(352,37480722248663321169739820),(354,7220787912409933663549492291813412),(355,841832173853807739499683414020),(356,125358352932996),(357,77380587534781988810170577),(359,1153060606586691772),(362,196819494387791),(363,1697925787183595597),(367,210015110176847),(369,202317387915335),(372,218259904036963),(374,55531041890345),(375,180325276221445),(376,626465670073192432516761665696),(381,227056063922238),(382,15385147566807593812028),(384,1612356293946564646),(388,193520556802065),(391,123159329734855),(395,8560320698774942154901),(397,990910679572979859),(398,1139534965237276850),(402,208915598712924),(411,13909844948905871671337),(413,8523409190731657134287),(414,1040457422433755271),(416,8486475169637499920518),(426,229254550478933),(427,999917878962168015),(428,9335052421375286984858),(430,17614339990118186069326309215617482791),(456,63473111515171870472424841486503723052),(463,486445391383396400),(464,210015110357086),(470,9335178530961349091516),(472,227056064118825),(476,9445872500154771898583),(478,77379554463065167384551569),(482,13909408032113662918716),(485,102762421355449467036540948),(489,8120868905),(490,1603350193599184932),(491,123709756735703),(508,841831266384576189692098281476),(514,69219231389185426411004063),(519,122060220711091),(520,1657385141380980781),(521,999917328870219911),(522,1787975785739886613),(529,1878069770868924493),(530,14020088513049668231213),(535,1067465274826399925),(536,138554371571884),(540,196819494387759),(546,16040902830),(547,16040706222),(563,1945622115810689074),(576,210021687181415),(580,2150158270771006118243477641109550),(583,68727597342765),(586,1017933926738911410),(587,1139537714687090857),(591,114861530230045052840542253),(593,1711436585126035516),(594,9445602263832203878449),(597,77379554463065167451660447),(602,124836496344376560201646130),(603,193522435891280),(604,532533),(613,26105888772),(614,186923486978116),(615,1751958533056086060),(616,1603350193733673028),(617,14228693133),(618,27179630596),(619,27448066052),(620,8458398706495536186236740628414484),(621,68725651284028),(622,6510256169),(623,77378373745326614956466321),(624,3547445),(625,227055459901478),(626,3481873),(629,3449113),(631,3514649),(632,3547417),(633,92368641400852),(635,3252517),(639,4362567733),(642,3449129),(643,3481897),(644,3547433),(645,1769972931565568044),(646,128452426897000134244352014),(647,1783483730447679532),(648,14352044320389790793794),(649,1819512527466643500),(650,1842030525603495980),(651,14499618272979467206722),(652,7464233776522707283905759834374210),(655,270245117116448776),(656,26642759684),(658,1878069770868924436),(659,9445872497405053116589),(661,210560637878310),(663,3547447),(670,3547457),(672,14315123807345938309124),(673,3252549),(675,3252551),(679,436899746759081992),(680,3481929),(681,8120721449),(683,14942340130748496445506),(684,218259098599507),(685,14610298737421724516418),(686,27179630613),(687,3318111),(688,11363649242107861958661),(689,1878068121400131634),(690,235311394046032),(692,4612235524108890841148),(693,25636487227),(695,169337474949173),(697,981901280825409620),(701,549499634591449126),(702,9298172442926566744188),(706,67),(708,3514721),(709,841831266790481125455847587906),(711,4058747620308732420134),(712,1008926177124515936),(714,210015110160455),(716,59157542524970948425174553170742149140),(717,202317522370657),(718,3481957),(721,3383655),(722,3449191),(723,66527634972710),(725,197366498344998),(726,1612349146651181119),(727,11363649242107862130708),(728,123154966773841),(729,1711436584253612092),(732,66527701630993),(733,3481969),(734,66524816048176),(737,1860053722890649650),(738,3763433053903607095300),(739,119860593524856),(740,9445872501804106473676),(743,945897420524478472482460401743),(744,9335065929974743187604),(748,544968543817842708),(749,66524480446484),(751,2629913),(752,4612231013362102345748),(757,53331011903508),(758,544973491284549637),(765,30528992813381748808515604),(770,563016480049553468),(776,67077591801916),(779,170428396429350),(780,1657393387718156329),(784,5192923325414011220623765154676916),(785,153939748495365),(792,210014909087809),(795,13209264933140576059430),(797,544989986912116756),(798,7464233776522707238867563194990636),(799,954868682508107837),(800,34714455183453984697352659992048713586440092893228),(801,195719848419405),(802,574473397570477072627467960454),(803,14094443002827449352254),(804,208915598712892),(806,732948758531360015135107252228),(807,208915598762069),(808,8120508436),(809,66525151658025),(810,1531279404348096565),(812,841837009667694601015505952788),(813,9335178530960543686844),(814,210013029818447),(815,1139534415213011140),(816,9335083949869669720237),(817,202317522141229),(818,549495785898360912),(820,8302034719708084838542),(821,8302030245798761267240),(825,3911092595229719101444),(832,1819512527936528430),(837,180326417072136),(844,233653603672112),(847,9445872513898734256301),(848,6778789973),(855,1333088032240345093),(859,414377899525832712),(861,53332018757640),(863,77380587498732848208527522),(864,153937332477957),(865,8120705065),(866,196819494412329),(867,1333091880732368901),(869,80273342496888),(871,208915598639163),(877,210013029646383),(884,25636356155),(890,122060219768903),(895,7305658338148032249991),(899,210013029638203),(903,869299742987010207),(905,1783483730447704105),(907,2892057),(908,210015110283326),(909,114860497212369227316109380),(910,210013029818430),(911,3416421),(912,4058770140507771895876),(913,68010194893611054184792209),(914,169330495422517),(915,3383607),(916,3416445),(917,193520556818517),(918,6287809450645927053861654672744452),(919,208915598639149),(920,210014909030462),(921,66498853138076352968785928),(922,3383679),(923,563009333962178640),(924,169337474687026),(925,169329153187890),(926,1134995625105686592),(927,76170886965429261471105192),(929,170432422879279),(930,10921607525194311008297),(931,495449291499372592),(932,88518739886144),(933,33551491928950896100589612),(934,3137889),(935,262470492037476332793191841836),(936,549490835948290108),(937,1391681012522254396),(938,119688268305299409180672066),(939,3416405),(940,194068164886588),(941,59489605704199404844644805676062244868),(942,210015110414430),(943,3449173),(944,210027525054511),(945,2531449),(946,67077122015270),(947,475422778704764485921533329460),(948,210015110414398),(949,544996034964144169),(950,210014908956737),(951,210015110283329),(952,51681409073190),(953,1139516821281816738),(954,35738154844198),(955,1319612968828543017),(956,67103352950438942177542276),(957,66524010545172),(958,66524010323973),(959,8120705072),(960,169328347742228),(961,1004420928095117432),(962,563006585048907817),(963,1153060608666992819),(964,3911115110478942584836),(965,959370087072440467),(966,9445872513898734166197),(968,77380587557302186238509221),(969,210013633888318),(970,3416373),(971,3579051201351983210546),(972,67077122015273),(973,1878056575655247892),(974,3514709),(975,193520556818511),(976,3449209),(977,13577258545797690425381),(978,3911007013090755969028),(979,1044962114592628775),(980,1531270607113969684),(981,563017031751532604),(982,21475369020),(983,68916815471344631917691028),(984,208915598770236),(985,170428664791078),(986,35737483739174),(987,2398355979150169522184),(988,12544263402266236141588),(989,3449161),(990,477902286077402023408285507729),(991,32039854985043497655459884),(992,544993835202814030),(993,10773389486384832880644),(994,2793801),(995,1661854653530554376),(996,1139542110049312935),(997,436899746758688776),(998,19663437828),(999,170428463489062),(1000,208915598770268),(1001,170428664815654),(1002,1531278304836354068),(1003,7464199112991943486774798014808080),(1004,1139534415213011077),(1005,1026926273861558336),(1006,23623114844),(1007,21475369001),(1008,101716705206406),(1009,4612235516959917588540),(1010,138554371571901),(1011,3514697),(1013,53332488126472),(1014,180325276237865),(1015,202317522280496),(1017,186923755470933),(1018,3121493),(1019,1711436586065633372),(1021,1477236208819552297),(1024,1531305793096949828),(1025,1950085029682266120),(1026,8781695141208057848015),(1027,945844527621631457895956455473),(1028,53332488536072),(1031,169330495365156),(1032,1585447395251560456),(1033,180326417088580),(1037,3023201),(1038,8120336392),(1039,2924873),(1040,102770058244436240212721684),(1041,1387155418031472676),(1042,1531277205324840980),(1043,216195324518236168),(1044,18790916104),(1045,27181383746),(1046,8781695141208057561256),(1047,7121298999747529670705),(1049,8560320698775009263749),(1050,8389402689),(1051,981897982156013608),(1053,18790817812),(1054,8120606761),(1055,1711498158918041660),(1056,8191075032088595030158),(1057,1017933376647291026),(1060,68010194893611054185111712),(1061,1044961022799282285),(1062,1013428127954141332),(1064,19931496456),(1065,26391030841364),(1066,162730942472230),(1067,215511124787271),(1068,180324604715016),(1069,210014909030494),(1070,1531292598487629844),(1071,549499634591768623),(1073,1013430327178879174),(1077,1031448570488528965),(1078,846777897162416149),(1080,208915598581819),(1081,563006585048530982),(1083,202317388111920),(1084,14906410421716555120693),(1087,1071983720074371111),(1088,122060220809287),(1089,1603340847884836932),(1090,77380587498735597457416340),(1092,68727597604924),(1093,68727597678654),(1094,123709958054101),(1095,9335178527112722612397),(1096,1022420481855627428),(1097,180324470693905),(1098,1657385143260405839),(1100,71939425087195746350211111),(1101,13134568224772870938629),(1102,2535563671855448907461402672087084),(1103,9335178524913699397813),(1104,954842291477291049),(1105,14228299911),(1106,207266130001999),(1107,1008905279020638229),(1108,1135033556780195901),(1109,1130533264211607716),(1110,1135032458745126981),(1111,8389304373),(1112,12544204851622588293140),(1113,1531274456948449300),(1114,170427859460137),(1115,162730942472228),(1116,1603336998922854436),(1117,1333100127069700104),(1118,77380587498732848476881044),(1121,23623114843),(1122,77380587498735597255950484),(1123,1153060608063275196),(1125,196819494412326),(1126,25636462686),(1127,1657381293090275375),(1131,193520556744781),(1132,1477227411719389189),(1133,24696938576),(1135,13134536697925876686916),(1136,990910129817288852),(1138,633883637721679606424112726175),(1139,108312969494662),(1141,1950091627557322772),(1142,1333121018260430853),(1143,743120329546825736),(1145,195720251220036),(1146,210014103388219),(1148,224855832674325),(1150,119861130412236),(1151,1008928376751816914),(1152,210014908694575),(1153,116556286402653),(1154,436899747094724616),(1155,180326685523973),(1157,138546518958173),(1158,202317387661359),(1159,14942340134597927993410),(1160,14610298741271156064322),(1161,436900846270316552),(1162,8560329703775375245478),(1163,77379074744119415330734096),(1165,463906498968625160),(1166,1697916440059617321),(1167,14056914439506230026281),(1168,8523395679932774629508),(1169,62870636662092569238446220),(1171,186925366026322),(1173,130307430326404),(1174,12102532341912451006532),(1176,7674638256168252850309),(1177,881501563282706316697627066372),(1178,1531279404817883141),(1182,93098061459272188368846852),(1183,22012264465),(1184,9445872506202488479932),(1187,68727597809726),(1188,1531276106215890964),(1189,1044962122310992038),(1191,1481744757457436742),(1192,495449291633590334),(1193,32040039506530179729604612),(1194,1126026915805282482),(1195,169328817643540),(1196,990910679573217413),(1197,8389304385),(1198,544758000333941088814342766726),(1199,8301967182757513920671),(1201,8120664117),(1205,116557896908809),(1206,495449291633590320),(1207,66524480446514),(1209,8389599297),(1211,68727597342740),(1212,1071984270166999175),(1215,999917878962151559),(1216,12080816263),(1217,77379997225459182223335584),(1218,138003609223383),(1219,68727597752382),(1221,1040453574143393927),(1222,202317052518448),(1224,210015110357054),(1225,196271215009854),(1226,1657385143259996197),(1227,138554371514557),(1228,9335097462319832539309),(1229,37782953658532082238308398),(1231,102762089250996398223433765),(1232,10773132750418941878293),(1233,111224938900661177579528196),(1234,70427603671345663134802062),(1236,1319612968828518444),(1237,1711436585126027349),(1239,1013402285940146216),(1241,218258762932290),(1242,210014103650369),(1243,170436315299878),(1244,32946955232168386186657838),(1246,1531279404348096532),(1248,26642759689),(1249,1720442134777831503),(1250,180333262274601),(1251,68010194889106355112902815),(1252,1531292598890307652),(1253,210014103412795),(1255,42540427933786269572692149901135708319),(1256,202317387800623),(1257,53332622516244),(1258,202315508867120),(1259,202316515500080),(1260,32040076422541273222185026),(1261,154487088447541),(1262,180325276221481),(1263,1139534415615606904),(1264,495455339148984400),(1265,1657384043412824101),(1266,633901771793504319193440600224),(1267,23623114829),(1268,102762605782357807486058516),(1269,1657385140105904173),(1270,304565289076457720656460890156),(1271,77379554490089513927573649),(1272,116562259910788),(1273,5192923322692747408753945948192913),(1274,8191286718314249969809),(1276,9335083949870810767524),(1277,202315508588581),(1278,68010121088617062100770900),(1279,11807303351597028188180),(1280,1031444175731146949),(1282,1022572023830995114817191559172),(1283,76473819383094722090934476),(1284,9664659465),(1285,1044961022799544429),(1286,77380587498748243787415740),(1287,20670554165),(1289,1441305819500527681),(1290,515036255277526834930159779856),(1292,2150158270771006118245676999884844),(1293,14906410421716555120686),(1294,24696938593),(1295,195720251220053),(1297,218257487732757),(1298,32038969451238373185609732),(1299,68010158000121807321170079),(1300,8120336401),(1302,103911969431572),(1305,954842293960605716),(1306,1603340847884836949),(1310,68727597793340),(1314,93702598165050352665477160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687960,get4 s2687960 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687960 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9c2c48811013d 0x1f4290847f0baa 0x1b34388809f8ca2 0x13404f4265809a) (w 0xb6e3b18724813f 0x1c6425f82e50721 0x109e0cb874e8723 0x1efa23ac7590fb9)) (q (w 0x16ba28ec71d0cba 0x5bc286453180fe 0x8cc0b984410202 0x14363b0850c82df) (w 0xc5400e82bd12a5 0x133439583a50136 0x13c41b58081104a 0x16242e687570bae))) (q (q (w 0x28f200ec47b0baa 0x54c0e642bd8426 0xcb20e6c2110f62 0x1fd415442118f8a) (w 0x13a41ad84d88553 0x14521d2c09b0d6e 0xaa43f944cd8416 0xd12154c41906ea)) (q (w 0x2a26cc28d0736 0x2340e940d781ae 0x7cc1004515837e 0x806000885683e7) (w 0xbf2252c4a508b1 0xefa17ec41904de 0x19d2165c3810596 0x3c00443bf84de)))) (q (q (q (w 0xb8c14e40098026 0x3e2db854d05f2 0x2542009c3690235 0x24442ad811b8876) (w 0x14fe24589d885c7 0x16622a6c49111f9 0x7dc43645798102 0x1c7c17e852507aa)) (q (w 0x161400942fd84de 0x161441586808027 0x149621d899a87ab 0x164e2c286c10a41) (w 0x222ccc0bd0c4d 0x252a1bec37d070a 0xf9407c811f02d2 0x16be2c287a4870b))) (q (q (w 0x1b8a288c5110a81 0xcca2a0c62b072a 0xaac2e445fd9402 0x172616a87b88557) (w 0x180634189870cf9 0x118c23083cb1045 0x17343ab85d709c2 0x26541e843cb810e)) (q (w 0x1f43c44463883a 0x18744e0881c8c3b 0x19fc33889e71222 0x1a0c23b85d50b12) (w 0xc0c1d183890716 0x195e23d86828c3b 0x115a0dfc1bf0015 0x27fa336c43d0222))))) (q (q (q (q (w 0xc344fe468180fe 0x2ac17f82a28d0f 0x3a6074800a8157 0x2a0e7c1cf0015) (w 0x74c00541d183a2 0x7560ea800a83a7 0x2a046c08d0015 0x784005408f811e)) (q (w 0x3b6076800a83c3 0x2a0dec1bd0015 0x3cc00540ef81de 0x3d607a800a81e7) (w 0x2a0f1c1c303c5 0x231400546899122 0x1a3e45e800a8d1b 0x2a348c7c90015))) (q (q (w 0x62c0054693922e 0x1a564ae800a8317 0x2a34bc78d0015 0x70c04a469b913e) (w 0x1a760e188a6812b 0x2a060c0c10015 0x266400546b7910a 0x86e10d800a8e57)) (q (w 0x2a310c1c30c41 0x10bc005431b8636 0x1d063c5800a885f 0x2a0abc1570015) (w 0x58c00546458c8a 0x70e0e1898082c7 0x2a330c6610015 0xbf400545158a2a)))) (q (q (q (w 0x5dc3a18a1a8017 0x1ea42b042fd845a 0x1534257474384f2 0x1b9c3e0454d818e) (w 0x19c16c835b0da2 0x5740df81d280cf 0x91c38781ef00e2 0x57615f805f0cd2)) (q (w 0x29c1a482170a99 0x13142a641ef898a 0x118432a454d80ce 0x1d5c371826f079e) (w 0x1b4423d85cd0e3e 0x1314259841703de 0xd242a6466980ce 0xd2421486688693))) (q (q (w 0x15bc03384c50966 0x175c270806703de 0x19e2cc86d108f6 0x1b4403388af0dd9) (w 0xd26232892683df 0x9a4077868907c1 0xcb40fb86e3082e 0xdd444482630fa2)) (q (w 0x1ca43ab86b90dce 0x27621f0c47b0b9a 0x12fc38c854d85ca 0x2041f0456f890a) (w 0x19c37681ef03c2 0x1cd413341ef8da2 0x99e2e985bb0b96 0x1b4403383750dd9)))))) (q (q (q (q (q (w 0x19a618a892687c3 0x135402180231175 0x142435c8081065a 0x7bc33b87570bae) (w 0x55437382310a26 0x12141f084a10fa2 0x173439480670dda 0x10e11986d108f6)) (q (w 0x1d6616f85950541 0x1ae437386690721 0x19a639a8155090a 0x10ec36386731409) (w 0x10ec33481e90cb2 0x10c25f87190896 0x12843e88325083e 0x1ae4373848507c2))) (q (q (w 0x175c28480670dda 0x1cd42e687290eae 0x19dc368847b0b96 0x25244ec404383de) (w 0x175c284804a80cf 0x174c2dd85d50fce 0x21fc15041e988ee 0x22940f941ef8232)) (q (w 0x12142e687291356 0xf86024882883e7 0x1c4a20fc8b50f49 0x8c420f46698a42) (w 0x35606c80d50f9e 0xd6c228881b0fb9 0xb1c1e7441f882e 0x4040cb87b4858f)))) (q (q (q (w 0x79c08884888d8f 0x28f44528453056e 0x174c2dd85cd0e52 0x172c39a875d128e) (w 0x446242847905ae 0x131410b80c70011 0xd1c18c85fc83cf 0xb5e0fe84cc842f)) (q (w 0x106421089a90f85 0x133620c81108913 0x8fa268c99309a1 0x175c29e823b0c7e) (w 0xe322fec22d08f6 0x13041a885590aee 0x1e922acc7350b86 0x176c3bd814f0c46))) (q (q (w 0x13c422084090b0a 0x1fc246847b0bae 0xe342af820e891b 0x156426082db062a) (w 0x1f3c1f3848d0b86 0x175c2e5852f0e6a 0x10fc20481b708f6 0xe5430f43e78882)) (q (w 0x6844c6443f911a 0x1cc447a89ec891b 0x67417c82ff0e6a 0xe7c3908597032e) (w 0x10d41e1826f146a 0x3fc116857a873f 0x64c0cc8a188ab3 0x5e409d4193847e))))) (q (q (q (q (w 0x19cc32a417582ea 0x1ae4373809e82f3 0x157e0ca88ce8333 0x18fe394883f07c5) (w 0xeda32ac195041d 0xa742ff82f50176 0xa1c1998269127e 0xd1c18c83950686)) (q (w 0x17543f3861b0cd6 0xafc30d433388fe 0x17fc1dbc601044a 0x1a144268269127e) (w 0x11fc2ea87e70ba2 0xc641a383330676 0x17c013802a8c03 0x1ec1db84f2804f))) (q (q (w 0xccc18c83470676 0x2ec30d402b8c02 0x9a449f85ff0e46 0xac342865f0702) (w 0x11fc2ea87e70666 0x1872015c677068e 0x19e423d85d50b12 0xc0c4a8402b8056)) (q (w 0xede1ca861a8667 0x195a015c02b0d05 0xe84279c5f10f42 0x12bc0fb82da8c03) (w 0x19d434184c50d36 0x10d42cd461d8056 0x7dc3cb80a68cd7 0x19e433584170962)))) (q (q (q (w 0x117c241845d0c3a 0x174c39a85bb10b6 0x19d434184790b96 0x10d44da466b8056) (w 0x114c0aa823c8e47 0xf5411f419d833a 0x45408084f10cfe 0x1c8c2fb853d045a)) (q (w 0x1804342866b0cde 0x8f62148836822b 0xf563a7889d0c09 0x22cc29241b98372) (w 0x7cc0dc87070936 0x3440e6843d0876 0x1d5c2eb84e10eba 0x172c39a85cd0e52))) (q (q (w 0x1b6a0dcc08708ee 0x26bc17841cd845e 0x7dc10386850cde 0x19fc0f182db0372) (w 0xac33a86710c72 0xbd425241b98d06 0x12cc1dd84c1082e 0x7ce30e84c50906)) (q (w 0x7aa117c49b0f81 0x1d7421d822f06ea 0x19bc4d781f30d0a 0xe542e985bb0cfe) (w 0x11dc2e587350c36 0x7dc01586770cea 0x964042832a845f 0x1c74245843b0b8a))))))) (q (q (q (q (q (q (w 0x8b43b684e30986 0x1d5c338867f039a 0x11dc2e587350b9a 0x736341802b0cea) (w 0x130434284830c39 0x187434242db8e32 0x7ca24dc483090a 0x10841ea41f3814e)) (q (w 0x1a1406883d58f62 0x126c25e843b03e6 0x26bc11782db0466 0xe540dc81cd0cde) (w 0x19c433f86e90c36 0x173439487570cee 0x174c2dd85cb0e6a 0x1a0c015867508ee))) (q (q (w 0x56433c4115822a 0x251a08ac683022a 0x185c32041b9845a 0x554338867f02d2) (w 0xda40f584850ad2 0x1ca43ab85d70a5e 0x19d4341847b0b9a 0xfd441680f90056)) (q (w 0x25c4a341cd878e 0x1d5c39481cd0866 0x7ac2b485cd02aa 0x121423d83890716) (w 0x19c433f868506d2 0xac33a8683022a 0x105c15d815e812f 0xc0c2dd84510a32)))) (q (q (q (w 0x11ec1c4838b0ba6 0x1a0c08a83c90ce2 0x25c21984990056 0x9a44094155878e) (w 0xf1c1f9828707b6 0x55423d85d50fce 0x12ec0ef415f8d06 0x20dc18e859b036a)) (q (w 0x16ec0af84170852 0x11ec2eb85d30a5e 0xfcc1fa828d01f2 0xf1c08a809702aa) (w 0x1ecc33740978d06 0xc7424881b50c3a 0x5561e38429106e 0xa5c08889ab0a99))) (q (q (w 0x19c433f81550d0a 0x14bc20b8679022a 0x11dc2e687290bae 0x3e4341802b0cea) (w 0x57e17c845082ab 0xa1c1fa809702a9 0x5561e383f3051a 0xa7c18380411429)) (q (w 0x11f42ea87e7053a 0x1a0c085817d030e 0xfcc14383f512f2 0x9a4269803113e2) (w 0xac0aa83db07ba 0x34c4104031878e 0x21c1ed83dd04d2 0x105c09e84508217))))) (q (q (q (q (w 0x19fc04389490216 0x1d5c2eb84e10ce2 0x11ec2e985bb0b9a 0xf1c08a802b0cea) (w 0xc421980970d06 0x1ecc0ce83848217 0x19fc116863108be 0x175c297853d078e)) (q (w 0x1cd42b585d30b76 0x4f6341847b0b96 0x12cc24884430479 0x29c262861d0436) (w 0x18e4395813d0cde 0x10cc04b8679078e 0x1cfa085c10b0062 0x63405b413d851a))) (q (q (w 0x251c30d8225088e 0x4f434186850866 0xe1c0dc89af0056 0x25c33c8683022a) (w 0x42c34280310866 0x25e41582fc8063 0x14bc29e86710cfe 0x1a0c23f85d709e2)) (q (w 0xd2209ec66f0217 0x1a0c23f85cd0eae 0x145a0aac02b0cea 0x40c27d825f018a) (w 0xb940aa80c583be 0x34424289471202 0x4541e486710cfe 0x1d5c2eb852f07ca)))) (q (q (q (w 0x172c39a85cd0e52 0x1a0c015867508fe 0x74c26287908207 0x25241c4807b0cf2) (w 0x29c08a802b0cea 0x2484262834a82ab 0x74c1ec80f50966 0x1ec4f4417d814e)) (q (w 0x12fc172815502fa 0x19fc0da845f08ca 0x1d5c08a83870c72 0x11fc2e587350b9a) (w 0x1a0c01586750062 0x5560818685027a 0xe2c0b5835d0f71 0xa3441b41878606))) (q (q (w 0x187425986470852 0x1ec0c38679098a 0x18e433f831d02fa 0xf9408a83870ce2) (w 0x1cd42e68757078e 0x29c2e985bb0b96 0x3e40818685027a 0x175c297815503be)) (q (w 0xac33a803108fe 0x1a6c47f40318d06 0xac018846d08e6 0x1a1409e8115070e) (w 0x21c0c340318206 0xaec06241558f9e 0x240414682e5106e 0x126c2488647097e)))))) (q (q (q (q (q (w 0x3e40aa86790c3a 0x1a1401881b70f9e 0xf24338867f0206 0x175c29783e5022a) (w 0x172c39a85cd0eae 0x19d423f85d30b76 0xc609e86830056 0x19d426281e30559)) (q (w 0x9c409f40c58056 0x176c3bd86590e5a 0x1d5c2eb852f082a 0x11fc2ea87e70b9a) (w 0x123c287848f036e 0x19fc06286850222 0x11fc2eb84e10ce2 0x316341802b0cea))) (q (q (w 0x26cc09f89c90f7d 0x34408884210a1e 0x1d5c338867f0d0a 0x17543f385cd0e52) (w 0x1a0c015867508fe 0x8c411981150976 0x60435f41038062 0x40c26280a704a6)) (q (w 0x18e44d780b7018a 0x4f411d83870792 0x8cc08a84bb044a 0x316018861b0462) (w 0x142c13585451259 0x1fbc4cd814d0a32 0xc0c1c4838b0b36 0x8cc11880c50cf2)))) (q (q (q (w 0x1f9c2dd80310976 0x1a0c23f85d50ba6 0x19d4338867f07ca 0xc608a83c90056) (w 0xd9c13581410659 0x266c0a685190a26 0x1d5c2dd859b0fde 0x19fc32b85cd0ba6)) (q (w 0xc0c33e84350ce2 0xe241c5802b0cea 0x11440a6850a818b 0xe3417f857508ae) (w 0x10d4338867f13b2 0x40e23b85d30b76 0x11dc08a83550b99 0x4f601586750d06))) (q (q (w 0xf2408a80c50206 0x316018867d0d06 0x9a41e08a0b08a1 0x31409f827505f2) (w 0x174c2d187e70b76 0x100423b85cb0baa 0x19f421a81150d06 0x13cc47a40c58062)) (q (w 0x40e118867d086a 0x556336816b0601 0x174c2d187350b76 0xc0c341847b0b96) (w 0x5520bec67d086a 0x172c39a85a3086a 0x27620aac5d30b76 0x55416e82ff027a))))) (q (q (q (q (w 0x19c433f868308ee 0x40c062817d0cfa 0x275a018c1150062 0x19da062c2dd0822) (w 0x270415040318062 0x8cc2ca82df0a1e 0xc5413583910f7e 0x1cd43f3885d065a)) (q (w 0x175410a82030eae 0x11ec3d585cd0b96 0xd6c338867f090a 0xac33a86830062) (w 0x40e01586750102 0xac33a867f0f81 0xdec41b82d9022b 0x1a0c08186850706))) (q (q (w 0x72018c03106b6 0xc433c86710cfe 0xc601586750d06 0x6b2081c80103a5) (w 0x4f621a845d0902 0x12c2045c08b0e85 0x1b6241845b00da 0x5f63ab899f055d)) (q (w 0xd6c05f83b70775 0x19e408a85ff098a 0xbd418182f9060e 0x11e413186850cee) (w 0x19fc33880310cf6 0x42e341810b0cde 0xdcc339813f0cb9 0x2043f98045137a)))) (q (q (q (w 0x1d5c01586750cfe 0xa8c2e587350b9a 0x11e42ea87e70216 0xefc34180310cf6) (w 0xae01580310cf6 0xdec3dc82d90011 0xaa018c35b0706 0xc84021410b8ca2)) (q (w 0x2f41c98626822b 0x6062628381018e 0xed417383430b31 0x13141c080c70302) (w 0x31c1a38598818f 0x31c1a386ea8303 0x18241cb89ee830f 0x175c27883e10c4e))) (q (q (w 0xe04262818708f6 0x31e0c080c7068e 0x6061c983570955 0x12bc1f4848308cd) (w 0xa8449f81f70646 0x154439287b90062 0x13b427887950eae 0xc1c04381b709d2)) (q (w 0x13143098a091052 0x31c36e870d05b2 0x4840b283e2830f 0x1cc4d2893109a6) (w 0xc2c02f81b300e2 0x18cc3a4818700e7 0x78c063823b073a 0x13a43ab80308243)))))))) (q (q (q (q (q (q (q (w 0x61e043870d07c2 0x53c16183630f7d 0x203c3dc81df127e 0x1d5c39385510e4a) (w 0x13a427384ed0f2a 0x21c0db858507c2 0x1c3416c8121031b 0xe743a480730c26)) (q (w 0x78c36e86330476 0x5843b94121818e 0x634309830b09be 0x18cc12a802b01fe) (w 0x48436e86670e1a 0x31c16c82a7098a 0x1c3c4af41218e02 0x11ac4e782210ee6))) (q (q (w 0x78c1c984c5068a 0x110c3f089e482c3 0x125c1f983f70e1e 0x58412a833d07fa) (w 0xf1c14686330e92 0x1bac33387010e12 0x131411d839d0242 0x49408e89148243)) (q (w 0x4961468914823b 0x22c19586430ce5 0x14a43ca87570e3e 0x9bc043870d05b2) (w 0x32404a80328117 0xc7c1d6803f0d96 0x49c091846b08de 0x3e40928343068a)))) (q (q (q (w 0x1dcc129822503be 0xf2414081b7098a 0xe743a4808b054e 0x954146811d0476) (w 0xbb401586670c66 0x31c37586dd0726 0x8dc03240338242 0x4740198443020e)) (q (w 0x9543758393051a 0xbb401586670c66 0xce09080c70dba 0x1314129895f0ee5) (w 0x184c0c384b2807f 0xfc0d9824902b6 0x1d241e482a7098a 0x18cc12a823b073a))) (q (q (w 0x1b74176802b0cce 0x184a032c121018e 0xeac0c382f300be 0xa8c40f8882812b) (w 0xeec25982f5082e 0x11140958041012a 0x34c1e484c507fe 0x9bc04383c30bf6)) (q (w 0x91c12280330e12 0xbb4015866704aa 0x6dc0ef80f9046e 0x18cc03282250686) (w 0x8ec1ce87490116 0x1bac1c981210dba 0x253c14f4095818e 0x10d409582870082))))) (q (q (q (q (w 0x77c07c83ff012a 0x34c0328225048e 0xcc38483c30bf6 0x6dc31982550116) (w 0x9bc04386670792 0x31c36e82ed0056 0x158414840338242 0x161436c807f12de)) (q (w 0x14bc063816f09c2 0x172c2d185d30bae 0x1960db803308fa 0x6cc4b588590c0d) (w 0x130c1a9838c8117 0x17142bb8175097e 0xfc112813b0a42 0xe742c289070116))) (q (q (w 0x172c39a864b05b2 0xcc23e85d50fce 0x1894032810d017a 0x1584000408b818e) (w 0x161414585450106 0xb64032808b036e 0xcc23e85d709c2 0x194298802a80cb)) (q (w 0x11f42eb84e1036e 0x1cc0f140658066 0x1ce05e84c509be 0x7dc039896b1051) (w 0x13c403f864b0bb2 0x1b54312847d0bae 0xcc06381b700ca 0xc41f0860e80cb)))) (q (q (q (w 0x15401f4031810e 0x78c21584930e1e 0xc417884b3095e 0x7dc278875700e6) (w 0x11f42ec85d70b9a 0xcc06381b7098a 0xd12018c065010e 0x7dc257803f88d6)) (q (w 0x21c1dd82e70bb2 0xd6c3e040738726 0x6dc018862f00e6 0x454262800705b2) (w 0x17e2018c03300ca 0x2fc05e80739452 0x19404380330062 0x1d5c38f82c68063))) (q (q (w 0x1dec2e683cb01c2 0x18bc315826f08fa 0x237c0bc4083810e 0xf2c070817d11e6) (w 0x173438f875704de 0x43c13885c48117 0x4ec49f843d07ce 0x894306845108b2)) (q (w 0x56c17a830b082e 0x1ee41ad83bb0966 0x1f9c2dd808b0dfa 0x17542e981f70eae) (w 0x11f42ec877b0b9a 0x6dc262839d0b0a 0x2f41c98087054e 0x45416c80310106)))))) (q (q (q (q (q (w 0xf82018c03300ca 0x1892019c1f713b6 0xf3a032c573013a 0x1c7c315826f0796) (w 0x287c37e40838b9a 0x2451682ce8117 0xd1c2e883b900f6 0xc4262865f0632)) (q (w 0x15429388e4812b 0x27424981e311fa 0x1ce431384af02fe 0x11e42eb859909c2) (w 0xc40db84c5012a 0x1561c08321000e 0x2f431940958dd6 0xee431082cb018f))) (q (q (w 0x131402a8095068e 0x17405b40558062 0x12bc34f87730e1e 0x277c1dd83110922) (w 0x241ca84c5018e 0x17600386330062 0xb3430980330965 0x1b741dd805d061a)) (q (w 0x31c319839513be 0xce02a8031098a 0x1bf40ff86230e59 0x14bc0db85850852) (w 0xf3c407814f09e2 0xcb41ad84b3082e 0x138439281f7098a 0x21c19584610bae)))) (q (q (q (w 0x11f42e6871f0eae 0x25624884ae80bb 0xcb41ad805d0012 0x17343ab8031098a) (w 0x21c270872503ee 0x176019847d0bae 0x1314004837b0129 0x138439281f70062)) (q (w 0x256019847d0bae 0x150431580bd0775 0xe0c2598429059a 0x1c940fb84c5012a) (w 0xcc23e85d709c2 0xe0c4c184b2812b 0x241bd82aa818f 0x131405e8395018e))) (q (q (w 0x11f41e4808281c3 0x20c1e6805c8107 0x7dc04a83c901c2 0x1384018880f0e4a) (w 0x176019847d0bae 0xe5406381f712c5 0x1740328625017a 0x15401884c50066)) (q (w 0xce08a86ea8063 0x15401886d10062 0x11c3d186d48063 0x22840258893060e) (w 0x8d405240478c0e 0xafc0ae88410166 0x16ec023868700be 0x17542e985090fce))))) (q (q (q (q (w 0xac2b9847f0bae 0xe5404e80c1018e 0x1b7431280bd02ae 0x29c262864b0da2) (w 0xbac40240478062 0xe5c48e83bb0dca 0x100c47e86eb08f2 0x231c21585270dc6)) (q (w 0x3040158941082e 0x29c05e81e7068e 0xc41c086970922 0x16e43044055898a) (w 0x94c4f981910dd6 0x79c1a380550e1e 0x29c4a08417000e 0x13141c086970922))) (q (q (w 0x11c3138031017a 0xc6c10f826080ab 0x197c3ec8347059e 0x1a5c235800700aa) (w 0x29c26280470702 0x9bc1d240478062 0x20403940558e02 0x2fc05e805d8c66)) (q (w 0xc4053804703ce 0x2202fc4c50772 0x17c1c183b90302 0x241de805d098a) (w 0x13141dc805f0706 0x1cc319405d808e 0x2f41d786b700f6 0x131406081e1017e)))) (q (q (q (w 0x15202fc05d0062 0x29c26280558102 0x2262032c02b009a 0xeec42982eb05ce) (w 0x86c1c981a3030a 0x124421584290012 0x131434b84b3118e 0x199c02f802b014e)) (q (w 0x10cc17940738062 0x68c034845500b2 0xfc2568417060e 0x216201fc613009a) (w 0xeac4ef803f050e 0x15442dd8073074e 0x131404d84ed09ca 0xac026805d014e))) (q (q (w 0x11c02f861300ca 0x1d2402380810062 0x51201fc23b073a 0x96153802500c2) (w 0x3cc02cc1670cc1 0x11a424981b1004a 0x18ca012c0a7095a 0x28a030c6670e1e)) (q (w 0xac403b8093004e 0x9c47781d2804f 0x6440d881bd03ea 0x129c215806104a6) (w 0xc2c1dd8081004a 0xc8405384c50726 0xac0268667008e 0xc402f803f017e))))))) (q (q (q (q (q (q (w 0x12442148008804b 0x944ef86970966 0x15401880a7098a 0xc405384c5009a) (w 0x9602f802b008e 0x9402f80810215 0x960238033008e 0x14f429784f1012d)) (q (w 0x1bac013c4770bae 0x942c286e70d4a 0x1141b9875a8063 0x1e7404d87f3137a) (w 0x167c27885a30fce 0x9bc1e185a10b2e 0xb3c50340338102 0xfe1c08a0d095e))) (q (q (w 0x32023c585044d 0x6426b400d890e 0x6dc39d40198546 0x13843e6893c80ab) (w 0x1c6a02fc47b0bae 0xae2030c7570e52 0x42032c04d10a2 0x162404d89e7008a)) (q (w 0xc0c4b6401189de 0x13b2034c4350342 0x214c04d83eb0d32 0x1ce0d0804d0bd6) (w 0xaa03bc3c508f5 0x29c0e840838262 0x256077802a8127 0xaa04bc9770df1)))) (q (q (q (w 0xe642c8409d825a 0x8cc48040a38736 0x1a040b68050814b 0x175c29e84e1047e) (w 0x1fc103847b0b7a 0x1d5c31d85c880a3 0x11dc2e585a30b9a 0x30645584b08167)) (q (w 0x1fc23d80110ba9 0x3860e08218818f 0x28a077c39b12fd 0x110442f40a3872a) (w 0x42e003864481e7 0x109a087c4070911 0x97428e4115829a 0x4860d7802a823b))) (q (q (w 0xaa074c0e90055 0x6cc01541238352 0x49e1fe802a824b 0xaa096c1e10055) (w 0x13c01541318356 0x3b6076802a809f 0xaa082c1050055 0x4240154107820e)) (q (w 0x3ae075802a8213 0xaa078c0f10055 0x4bc01541298252 0xae095802a825f) (w 0x100a07bc10d01ed 0x434200412b821a 0x14e0868052829b 0x43602680871039))))) (q (q (q (q (w 0x23aa0abc09507bd 0x14440e85d70036 0x14603f820708f6 0x184a0adc31903d9) (w 0x56c375415d860e 0x57a0b0c37f04fa 0x4c4491415f886e 0x1d401a807082cf)) (q (w 0x9341d9824e806b 0xf1c078883280e3 0x28c31440f1824e 0x1cd409e85c282db) (w 0xec05b41798b46 0x843c0403b8686 0x3a4041417d8046 0xde0828037028a))) (q (q (w 0x175c29780ff0c6d 0x1a8a0bfc5cb0b46 0x3ac1ee4181804a 0x135443c40eb8856) (w 0x4bc04a83fe830b 0x16140c241878252 0x5f43be868a830b 0x9a42388102831b)) (q (w 0x40e20b83e307ba 0x1dc2e682690c7d 0xf04425407788f6 0x40e0fb81028353) (w 0x268a0d5c14f0945 0x13842c2818d0606 0x16ec2ea87e70bae 0x1820d6c47b0ba6)))) (q (q (q (w 0x752030c41704d2 0xf7c18b82d1085e 0xf1c093809507ba 0x13c37f41af825a) (w 0x18f2027c2930212 0x21ac4d541b38e96 0x6e639487571392 0x22dc2d7810f0355)) (q (w 0x7060de84948357 0x1fb422b812b0f4d 0x68c18381e910aa 0x17543f385d70a12) (w 0x68e23c85d30b76 0x19320e6c2f90c31 0x1abc265809909ea 0xf401c81868133))) (q (q (w 0x6b409d4039852a 0x1340e28650807b 0x61e50088e08277 0xe8c17b829b07f1) (w 0x24450f805e835b 0x17343ab80890e3e 0x11fc2ea858911ae 0x226043881d008a)) (q (w 0x235c04488cd0359 0x1143ab87350b12 0x20742e685cb0baa 0x31a044c07f08fe) (w 0x22604486d90d6a 0x24620684090c61 0x130a063c82f08ad 0x31a0bac23302ea)))))) (q (q (q (q (q (w 0xf2063c2250976 0x1cd42b58231086a 0x46a0d6c4770b96 0x198c0d9411b8716) (w 0x74623684b0838b 0x184c50483050e65 0x4429d41e1809e 0x49c1ee41e38f5a)) (q (w 0x7a61cd840483cf 0x7b612085df1075 0x1f5a035c13100d5 0x1952098c2a10092) (w 0x274c413851f121e 0x24b20f9c07f009a 0x151c07f855104f6 0x36406a84ed0a86))) (q (q (w 0x26c296838b1222 0xc0c00889d303e6 0x1b2438683c9009a 0x7ca06ac07f0642) (w 0x1c0406d86c90e1a 0x35637b836d01aa 0x13f421a84bb1489 0x3661c5890f0a32)) (q (w 0xe2c06c843d0a31 0x8cc21d87d681b3 0x12429082e30ab6 0x36448986e9008a) (w 0x14b42df85f50606 0x1264364870d0022 0xdb437b83c900fe 0x12625c86f706be)))) (q (q (q (w 0x1d840b9816b02f5 0x14b43a787bf087a 0x173a06cc5f50b7e 0x7dc0ff80d90716) (w 0x148c0e581c901be 0xc0c00885bf0bea 0x1c0403f86c90e1a 0xd7c1b6835b036e)) (q (w 0x240c37b80d50092 0x12637b890b0dee 0xc644c580f10029 0x1de43a4884881ab) (w 0x256419a81c30686 0xd1c18c839d06b6 0x9438a83750dba 0x1c02484b90d62))) (q (q (w 0xe3c1c9821681b3 0x3641ca863281b7 0x9c417740498092 0x37e144838c81b3) (w 0x5ee283855103dd 0x8cc0b9816b0a19 0x13540e4820f087a 0x148c278809b008a)) (q (w 0x161c29685bf0bea 0xc0c3ee80110b1a 0x1fc364870d0092 0x1aea04dc6f7036e) (w 0x255a0b5c271008a 0x8b40c241738ea6 0x1242428172830b 0x9438a821300fe))))) (q (q (q (q (w 0x84406c40498136 0x124358409b84e2 0x51600381448093 0x6c20b9c0070e1d) (w 0x1c3de41b1800e 0x7ce00389208387 0xda0c5c0070315 0x12e40244007800e)) (q (w 0x3fc3e387ee806f 0x10cc0bd4049886a 0x7d62b5851282f7 0x157c0ca80fd0f8d) (w 0xc94065873681fb 0x22065c4350832 0x5842e3420786fe 0xde01b86ea82c3))) (q (q (w 0x5120f3c3c703cd 0x94358420f8242 0x48421842118e2a 0xc22041c08307ba) (w 0x8cc07242138b12 0x85e4b1803681cb 0xf40c681ad01c9 0x17543f385d709c2)) (q (w 0x16ec50e803708f6 0x53c01b847b0ba6 0x175c27081b70396 0xf603f803708f6) (w 0x3962c28a1d0f49 0x25c0b380eb0289 0xd1403c8165061e 0x7cc30583310172)))) (q (q (q (w 0x9a40f4893f01aa 0xc641ee83df05a2 0x6dc0e586e101a6 0x49c2ea87e709c2) (w 0x18a437883c701e2 0x1fc01b847b0bae 0xf601e86a70dde 0x175403cc5850021)) (q (w 0x287403f803708f6 0xdc23d85d30b76 0x243420d89d8812f 0x5d43b0835313ae) (w 0x16140ff85af014a 0x174c2dd85cb0e6a 0xdc23d85d70a5e 0x6dc0e58561029e))) (q (q (w 0xdc23d85d709c2 0x25c379807f02cb 0xda01ec217007a 0x47203fc03d0112) (w 0xcac17f8387062a 0x5c0be80d903e6 0x594370814f00be 0x1bc437987251046)) (q (w 0x6dc03f86d30d3a 0x1d5c2eb84e10b0a 0x1f9c2e587350b9a 0xf41a5847b0baa) (w 0x1d8408f403d806e 0x14f43e9809102ee 0x172c39a85d70a5e 0x8140fc803708f6))))))))) (q (q (q (q (q (q (q (q (w 0x278a01ec03d09fe 0x72400f87a502a6 0x7e2c281b7038e 0x114c16085610a41) (w 0xf843eb81a705fe 0x16ec27084f10b0a 0x5bc267851b0a1e 0x175c29785a3036e)) (q (w 0x1cd421a856b0ba6 0x283c01b847b0b96 0xdc23d85d709c2 0x5bc2c2850f1446) (w 0x174c2eb852f036e 0x1cd421a856b0b46 0x1fe01b847b0b96 0x1fa044c14b13d5))) (q (q (w 0x15ac00f808900aa 0x25c379843502de 0x175c270852f036e 0x16ec2e587350b46) (w 0xdc01e847b0ba6 0x10ec1c584bc807b 0x114011868a80ab 0x28742a9809e8047)) (q (w 0x11623e85d30b76 0xf404bc83d006d 0x47e1c3898a807b 0x52e0ca81711201) (w 0x15220a7c39b051d 0x8a200cc92d0032 0x81a0a9c34700ba 0x2fc31a89c7144e)))) (q (q (q (w 0x1c2c30a833b017f 0x59e18c834700ba 0x10fc01b86230309 0x11dc2eb84f10a7a) (w 0x54e01e8153006e 0x21c02f81650e49 0x13841ce818100bf 0x21e01b84770bae)) (q (w 0x188c043805f0dbd 0x175c27084f1073a 0x54c01e803708ee 0x17e2c2803700a2) (w 0x1a9435c8051006d 0xf402f86ed004a 0x18c401286ac80bf 0x21e20684090e22))) (q (q (w 0x1761a3805d087d 0xf402e810d0301 0x943524153806e 0x21c02f815302cb) (w 0xf423b85cb0e6a 0x68409d4153806e 0x17c2eb81530277 0x11dc2e58735010e)) (q (w 0x218a0a9c037007a 0xbd42be87ed050e 0x1f9c1a3816702e3 0x68c30a84770baa) (w 0x59e01b870b0dda 0x59c36f810d006d 0x1cd4043805f0d66 0xdc01e84770b96))))) (q (q (q (q (w 0x21c02f813b02a6 0x172c39a85d7007a 0xda02fc03708ee 0x1fa02fc05f019e) (w 0x7a028c03700a2 0x138402881330112 0x11dc2e985bb0bae 0x1e4a00fc435006e)) (q (w 0x29417c82ff0a7e 0x172c39a81550466 0x11dc1ce801f00a3 0x168c12d803d006e) (w 0x17c01b84770b96 0x17e0c086de803f 0x18c417d848b01bd 0x1fe21a8735045a))) (q (q (w 0x7a044c1650dd9 0xaf4043401f812e 0x1cd401e801f080e 0x7e01b84770b96) (w 0x5201bc123041d 0x1e7c2ab403d9316 0x25e4f388c3121e 0x1b4a067c0890dc1)) (q (w 0xe6c4fa40df80be 0x21e04386f2821b 0x542021c0430d49 0xd842b741338ad6) (w 0x1cd43ac413b86e2 0x5462ea87e70b96 0x54e0a2801f0381 0x59638886cd004d)))) (q (q (q (w 0x230c4f381550389 0x16ec2ea85890606 0xea0b3c4350ba6 0xe541a3814702e6) (w 0x5f6415851282eb 0x1be439e805102ea 0x10d42b5863502ce 0x1c4436683c907ca)) (q (w 0x172c39a85d709e2 0x59435986ed08ee 0x1d0402b801480a3 0x55c16887e50106) (w 0xf1c09381e701e2 0x20e00f812d012a 0x1acc04180510e15 0x8c072405182ca))) (q (q (w 0x1d1437c82b90336 0xa1c1198343068e 0x15ac3b5817f070e 0x14241f284350762) (w 0x1f9c2e587350bae 0x11fc2e985bb0baa 0xcec0b880be8047 0x185413286f9068e)) (q (w 0x16ec011870b0096 0x17542e985090fce 0x594359847f0bae 0x8e02886ed0632) (w 0x1cd421a81550265 0x16ec2ea85890b96 0x2552028c3030ba6 0x2fe0df85150952)))))) (q (q (q (q (q (w 0x172c39a8091004d 0x2fa072c58508fe 0x144400c40bf803e 0x230c0ac807d0716) (w 0xc0c4f3807900a2 0x16243f385850642 0x1e200cc47f0baa 0x29c09681d500f6)) (q (w 0xf2450e801880a3 0x6623f85d30b76 0xe433081230289 0xcfc14783450662) (w 0x27e418c86290146 0x540e781bd0d12 0x145409681d5011e 0x3c600f8095014e))) (q (q (w 0x49c08480570139 0x23c00a80f100af 0x4b428a868903aa 0x7c04a86a7014e) (w 0x394011801900ba 0x17635c80268033 0x1743528051019d 0x25401184770baa)) (q (w 0x6600f80190dce 0xc6413f81e90079 0xcc40f4833e807b 0xcbc07740518632) (w 0x234047801506fa 0xe64421405d803e 0x4341be409d8162 0x16c04e40b191c2)))) (q (q (q (w 0x1160228018813b 0x172c39a8087008d 0x10fc353404788fe 0x2dc02d810a81df) (w 0xe1c11283c10a2a 0x5340bf83ef01a6 0x10d407f82b90762 0x168c2eb850907ca)) (q (w 0x16e00f847f0b96 0x9a40f488810ca5 0x2744c540b78632 0xc64046808f002a) (w 0x19840b980b1003e 0x16c37883c7016e 0x12c30586290172 0x11c0778025014e))) (q (q (w 0x1f9c2eb85090046 0x11fc2e985bb0baa 0x8e00f80450032 0x11406786c30031) (w 0xe1c20940198046 0x48c08289e10252 0x223c0e88145082e 0x29c0e781bd08da)) (q (w 0x1c52011c01f012a 0xdb43c440458032 0x7dc0f1847500fa 0x1a3c20f8786808f) (w 0x12e00f830303a6 0x17400885650181 0xc0c025807b00a2 0x10d41998389008e))))) (q (q (q (q (w 0x18cc08d870d0e12 0xe742648303045a 0x11404a85850d62 0xf2008c01f0032) (w 0x49c0f38157017e 0xc643198011078e 0x7c00c8045012a 0x8c02e86328023)) (q (w 0xc0c18c8709086a 0x4b40ea808f0d96 0x7c04a80a70a2a 0x75404786cb00ae) (w 0x29c09685150d12 0x25402280190022 0x9f410f4011803e 0xd1c32f808d0d96))) (q (q (w 0x4437b821d0fb2 0x7c02283190032 0x2a429e81928023 0xe243a385c106da) (w 0x1a421a848d0716 0x8e18181a100e6 0x5dc15a817b0a71 0x8c38483c7045a)) (q (w 0x68402686c90e1a 0x4400c83030d62 0xd1c06d833e8047 0x6401186f70702) (w 0x246a011c0450632 0x7d2023c04d0342 0x194280855d0e6a 0x1e0c1a2404b8572)))) (q (q (q (w 0x14618c847113f2 0xe241b685bf0a31 0x1ec4e987eb00f2 0x12c069805103a6) (w 0x163c31982870512 0xf2402480ff0336 0x10d4364870d014e 0x1c24026830301fa)) (q (w 0x4401180250dee 0x12600f8019008a 0xf2025c251030d 0x23841cc83590142) (w 0xc6426c82510096 0x274c08f86ca807b 0xf403d808d011e 0x9437b86330632))) (q (q (w 0x8c0088049003e 0x1baa008c019008a 0xf7a008c0110032 0x126409381e7132e) (w 0x6600f80950022 0x28a2011c2230021 0x62c289860b0aba 0x18a43538421025a)) (q (w 0x8b411882330222 0x1bcc2c28987086a 0x5b406a403d803e 0x640ab82d10a2a) (w 0x1bc41e3812703ce 0x4404a8023007a 0x50c3704019803e 0x162424c84c70032))))))) (q (q (q (q (q (q (w 0x66008847b0baa 0xadc20b81e71151 0xb5c21d857f071a 0x1dbc31889871202) (w 0x1214048822d019a 0x1ca400880950932 0x14f42e6839d003e 0x11dc2e587350bae)) (q (w 0x444210817c8047 0x8c42eb84f10b0a 0x16b201ec4770466 0x261c21a803d0816) (w 0x11dc2e585a30022 0x12621f86a4808b 0x20c37281390c59 0x4424c80450092))) (q (q (w 0x4200cc0190046 0x8e00c86f7106a 0x264422883890565 0x121421a86651386) (w 0x16ec39780458b0a 0x16042c387290e6a 0x1c241b784b70b06 0xc0c01186b10106)) (q (w 0x1c3400884990dee 0x4e431940238032 0x1d241ca803a8097 0xee1ce82250c66) (w 0x64375804b0045 0x8e41584b48033 0x34c08881a907dd 0x3fc15c84350b4e)))) (q (q (q (w 0x168c2eb85090b0a 0xada025c47d0b96 0xe1c4ec83370892 0x7744a387190812) (w 0x14242c286510132 0x5442e587350bae 0x173439484850156 0x13423e85d50fce)) (q (w 0xf2418c80af003e 0xd4401140518022 0x76c4a387190ade 0x1614328809903ba) (w 0x1cd42eb850909e2 0x1ca424280ab0b96 0x11f42ea87e70b9a 0x2772011c01f009a))) (q (q (w 0x112422581ab0bda 0x16cc15b834f0406 0x16144a387190ade 0x1cd42eb85090296) (w 0x1ca424280ab0b96 0x11f42ea87e70b9a 0x8a02bc01f009a 0xf2402886e70332)) (q (w 0x1932028c0190022 0x842ae850909f2 0x1f743e5854f0b1a 0x16141e480ff0606) (w 0x441b78019009a 0x1541004021803e 0x1fac2c0807d0e6a 0x161424287dd1012))))) (q (q (q (q (w 0x441b78019009a 0x4543f140218042 0x6ec1728377069e 0x156426d87710f6e) (w 0x1614106822d0eea 0x1d9202ac48501fe 0x1c3424280550076 0x3fc1f28347009a)) (q (w 0x8437b80190022 0x582008c0510dd6 0x44384833b07ae 0xc6401086f7068e) (w 0x112008c0510dd6 0x184c0cf87350b76 0x62c3a385810b0e 0xdbc31983030286))) (q (q (w 0x1c3424c86f7098e 0x1f4200cc01f086a 0x8600f80770206 0x172c39a80910039) (w 0x1b64121404588f6 0x1162c280450022 0x84a028c6d9013d 0x11ec34985d506de)) (q (w 0x4b41ce86df098e 0x70c5194055803e 0x75403d801102e6 0x4b404a81cf037a) (w 0x48402c405b803e 0x29c344805b0856 0x189404a812d00aa 0x1a8c028801f0022)))) (q (q (q (w 0x1162c28011008a 0x72028c9fb0e9d 0x11ec2e985bb143a 0x1ee2022c585008a) (w 0x1841ee405591f2 0x14f4115405987be 0x5ac3ee858d09aa 0x1b742c286b106d6)) (q (w 0x16e022870d0022 0x11cc31988a30681 0x4b40d781d5039e 0xe741a5805b014e) (w 0x11400886eb0e2a 0x1b7426e801f012a 0x1c2202dc0450022 0xe7409681af0032))) (q (q (w 0x1b7438680130d62 0x2412009c01f0022 0xda41818013009a 0x11402d80110dba) (w 0x74c29489b68027 0x4418b801f00b2 0x11600f81ce8033 0x75202cc01f03a5)) (q (w 0x7c046405b803e 0x18600f808e80bb 0x38a032c01f037d 0x7c0de4069803e) (w 0x1de00f80e680e7 0x29a03ec01f01e9 0x7c3444083803e 0x23e00f868c811b)))))) (q (q (q (q (q (w 0x35a04ec01f0d21 0x7c34a409f803e 0x29e00f86968143 0x1d9a057c01f0c99) (w 0x7c21740b1803e 0x2fe00f8740816f 0x58a066c01f1265 0x7c33040cf803e)) (q (w 0x35e00f851481ab 0x2a06dc01f0315 0x7c087400b803e 0x39e00f815681c7) (w 0x4b204ac01f0129 0x7c04940ef803e 0x3b600f80ec8127 0x15e2074c01f01d1))) (q (q (w 0x7c4d040f1803e 0x1e00f800681eb 0xe207ec01f035d 0x7c04c4039803e) (w 0x2664588328803f 0x82081c585004d 0x1ca439a84090276 0x17342e589470eae)) (q (w 0x161400885fd08f6 0x1b72010c22d0026 0x270446c410992b6 0x144c287828909aa) (w 0x10242b7410b913a 0x9430f410d928e 0x1bcc081410f8c6a 0x4c37b81158026)))) (q (q (q (w 0x70c2d884508237 0x3540608173082e 0xcac194826906b6 0x168c39a85bb027a) (w 0x172c2e986290eae 0xd2c21a84770b9a 0x1cc07e86f10dee 0x23402d804500f6)) (q (w 0x46c353808301de 0x4c00886d3012a 0x118404c89d88183 0x1dac1f7894905c2) (w 0x7c2d184350762 0xf4c369401f81fe 0x4c37c80c10022 0x261a04cc0130dee))) (q (q (w 0x1bc421a80c1807a 0x4408a86a701fa 0x1bdc00980990de6 0x1f40f940d58026) (w 0x13042b783870372 0x1bcc00886d30b0a 0x1f600983c7090a 0x2041ba86590bc1)) (q (w 0x46e118811587aa 0x3440a5815100fa 0x7c378834b009a 0x14243ab87290e6a) (w 0x11ec2eb85cd0b96 0x1b4c37985850792 0x26424280110026 0x9c43d2407d81aa))))) (q (q (q (q (w 0x1d5c394832d0e5e 0x1f437b409986ea 0x1f600986e10026 0x9da06ac0c50365) (w 0x15d42bf800111f2 0xfb417089d9071a 0x1e4c22d845d0916 0x168c2e68757097e)) (q (w 0x10d423f85cb0e6a 0x10d40ee8300823f 0x19c17c80d48243 0x2044a480b306e6) (w 0x17343ab812110b6 0x15ac2e985bb0b46 0x21c08f8233086a 0x37c23f85cb0e6a))) (q (q (w 0x4400985850792 0x1b6401e40b381ca 0x172c39a8991086a 0x26201ec01108fe) (w 0x144c23f85cd0282 0x396403826681ab 0x15ac088842101a9 0x1cd44c88233086a)) (q (w 0xf4327847f0b96 0x173439485850166 0x1c14081403d88fe 0x7dc04640b3807a) (w 0x36394800d0372 0xf5206ac7050add 0x8c421d87bf042a 0xb7c09841118466)))) (q (q (q (w 0x4443ae89d90b2a 0x3406a82310466 0x94077870b01a2 0x1b5c38280b30d56) (w 0x1cd43f385bb007a 0x17542e987570e52 0x4423f85cd0b96 0x25403e80130b0a)) (q (w 0x14cc27380ac807b 0xdcc4ec828905f6 0x1c3404083290d8e 0x122c22e845f0f26) (w 0x94358822d0e62 0x4436e87090e2a 0x1614009807d007a 0x5bc0ce81348167))) (q (q (w 0x14bc2d1807f0b76 0x15c42b3856d0a7a 0x1cc43c9845f0166 0x10d438680130ad6) (w 0x94358822d0e12 0x1fe01e807d0e2a 0x17dc29e84f11425 0x1c5401286b100fe)) (q (w 0x1f401e870d0b0a 0xa741e0886a80ff 0xbe414482d502be 0x16ec2f885a50f76) (w 0x4408440b38be6 0x31c092815c81ab 0x179c25081f7049a 0x12142b6879d0b76)))))))) (q (q (q (q (q (w 0x4c2063c22501de 0x16a42d187e70b6a 0x19c17c828905aa 0x2174196846104d6) (w 0x1d240408375018e 0x15ac25f83a10466 0x10d438680130b0a 0x1fc06a86b1090a)) (q (w 0xf438480110dba 0x22744cd849e818f 0xa941ba80548213 0x1d5c394800d01a2) (w 0x3bc06385ef0166 0x1c2403f80d50d62 0x4401e86dd0e1a 0x162006c0950b0a))) (q (q (w 0x276201ec14500e6 0x2427182ff069a 0xa1c14680f9053a 0x10cc21d83f307ea) (w 0x6742b587a48013 0x14f411689d10012 0x1f9c2e587350bae 0x262e985bb0baa)) (q (w 0x1ac0a280730161 0x1acc30180bb01d6 0x21c49f8009021e 0x172c2ea87350fce) (w 0xc5c009858508ee 0x134c134841701fa 0xb441418029002e 0x1f4008809507ba)))) (q (q (q (w 0x341e3812701ce 0x41c0a985c68013 0x1561f983f5051a 0xf604e81070079) (w 0xf44a581830055 0x2438a80eb00aa 0xb441418029062e 0x39c008809507ba)) (q (w 0x2600683c7024e 0x14bc45287bf03bd 0x1a8c1b883610bae 0x840f5847b0d5a) (w 0x8624285850022 0xdc41b085f70add 0x8b43d980190a5e 0x8436e870d0d62))) (q (q (w 0x33c4a581b501f2 0x10c43f28137028e 0x105c16880090932 0xc5c07e83dd01ce) (w 0x25400683c7024e 0x2600985850022 0x16ac180400d8d86 0x7b200cc57b08be)) (q (w 0x68400686dd0102 0x360048011045a 0x22010c2f913a9 0x3400880df07a6) (w 0x1f400682110026 0x3fc2d3801e8057 0x4402586d6803f 0x46c02b403d829a))))) (q (q (q (q (w 0x134382814b02a2 0xf2401e80d1003e 0x142424280130b0a 0x173439487570bae) (w 0xac23e85cb0e6a 0x112c0f7401f8012 0x43421982b70892 0x175c28489471116)) (q (w 0x1f9c05585cb0e6a 0x173439484850baa 0x1b64011403d88fa 0xac00980110792) (w 0x34408a404b8012 0x52c2e687570e52 0x121428485cb0e6a 0x11f402681510bae))) (q (q (w 0x13401e82310c9e 0x1ca400f83c70096 0x4c2c2847d0b9a 0x26200fc02b0012) (w 0x34c15c85030102 0x16201ec70d0b0a 0xc5c16880b7081e 0xa1c01e83df07ba)) (q (w 0x168c1f783f10782 0xcb201ec0ff0022 0x1dc13880850216 0x21540cd871309ee) (w 0x14042a585670572 0x18cc0a68395007a 0x16141e4870d0d62 0x10d407f80110dba)))) (q (q (q (w 0x1c243cc82330462 0xac242800d003e 0x289201ec00900fa 0x127439784490136) (w 0x1c342c2808106ea 0xa7c135858a8097 0x16142f1875f0f76 0x156026870d0026)) (q (w 0x154025c8710095 0x10cc21d83fb050e 0x1b7424287690e32 0xf41e3802b0022) (w 0x2407c8735003e 0x113406c405783ba 0x15b4284855110aa 0x166138832b0ae2))) (q (q (w 0x144c3aa84210939 0x162035c4d50a42 0xa2c02a4059810a 0x164000806b0a8a) (w 0x77c21d84650376 0x16143b487191202 0xf9401584850012 0x7c36e803d0e1a)) (w 0x15c39a87270022 0xab 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26374324228),(3,70124560555203011753861160),(4,15369691176),(5,1878102208072687701),(6,15369691201),(7,228705666981956),(8,1876181),(9,1876065),(10,9798992004),(12,60480052248614),(14,544993835538358338),(15,15369691257),(16,24696709168),(17,4612231012263127679017),(18,16980385985),(19,66527567560769),(21,15369691260),(23,563016480989159490),(24,16980386006),(25,1607843348000579669),(26,7674638256168252833927),(27,106115355779112),(28,8486430124843388502056),(29,69521536635570071909433407),(30,15436914903),(31,77380587534781988810170556),(33,1013427578130604096),(34,103366442500260),(35,6912745513),(36,123709353885760),(37,940872213290298013054058962983),(39,8523364123394603802664),(40,61146637964377505696435190605015269413),(41,75325540171817),(42,227064520826942),(43,227064520826919),(44,4095560035414575464453),(45,103366442385556),(46,14295408787),(47,1013426472713093184),(48,14295408773),(50,1466515),(51,6896281737547621379734303440125972),(52,1315075283132653572),(53,63140865403073369677884213107578224644),(54,107603732989098573951705156),(55,67405289081771194986889352),(56,68010084109550075327742128),(57,1532083),(60,235852358492180),(62,1876192),(65,16980123837),(67,210015043280992),(68,123709420437568),(69,195728371441749),(70,124807187726500),(71,9445872497404247572628),(72,25636462657),(73,1139516820946305172),(75,1824151370245873730),(79,15301615657),(80,66498779337639293067886726),(81,1004420928095117408),(82,25636585519),(83,1153060609606779073),(85,14021002745424701399048),(86,11807177273348322762798),(87,89471284000404110582022148),(95,117110606332051),(96,563016481257635943),(97,222108194734179),(98,1657385142387859501),(100,15906668685),(101,68726389776476),(102,107605171299158485924904964),(107,117110606168211),(108,180325611864069),(109,1153027619828261009),(110,13134536697925339521029),(112,1139516821147476115),(113,4612176942675695804420),(114,63478283745051991077707752717553606735),(116,11611185192),(118,11074052136),(119,12953526312),(120,881516076996489590781547921448),(121,67077122334767),(122,1315075283132653589),(123,1026915284114505769),(129,8121040961),(130,96218475716648),(132,34714767393886930360728036848781325863624875917358),(134,945823973410437948069703598142),(135,123705662341184),(137,841831266974935055394060533764),(142,115456326906328561176117292),(145,106114751782952),(146,106114751537192),(149,15638233129),(151,8560118009300832550952),(159,180326282944580),(162,12483674284),(164,1657520382855127085),(167,968389382498410631),(173,1013430876867567812),(185,106115691282591),(187,21475369008),(188,124829560836991301821677618),(196,1044962122311254214),(209,127001713516561),(210,21475368977),(216,106115355779217),(225,58337681405932864185557137),(230,1657393387651047465),(232,1139540462862303411),(240,38385921040780847256871361837594820648),(245,68727597793372),(248,1135031365005623451),(249,1040453574210543748),(264,123703380607040),(265,235851754471441),(270,1139534415213011092),(277,222122824515649),(284,3911146645022183014404),(289,66527567814721),(299,12986985262783440371733),(300,477431044229414981),(305,1697925786109780034),(322,125358017388676),(332,13221798029),(340,8389435477),(347,1711436585126060123),(354,7220787912409933663549492291813412),(356,125358352932996),(362,196819494387791),(372,218259904036963),(402,208915598712924),(413,8523409190731657134287),(446,139103053717710),(463,267427088820346116531546497086),(529,1878069770868924493),(530,14020088513049668231213),(540,196819494387759),(561,13578406980197492211757),(614,4612231014462553628738),(615,1751958533056086060),(616,563006585048694846),(618,27179630596),(620,1040449725517127839),(621,68725651284028),(629,3449113),(632,3547417),(635,3252517),(642,3449129),(644,3547433),(649,1819512527466643500),(661,210560637878310),(678,33551602636447383093346370),(680,3481929),(685,14610298737421724516418),(689,1878068121400131634),(693,25636487227),(706,67),(708,3514721),(713,218271849291817),(718,3481957),(721,3383655),(733,3481969),(737,1860053722890649650),(776,67077591801916),(804,208915598712892),(809,66525151658025),(812,841837009667694601015505952788),(813,9335178530960543686844),(814,210013029818447),(815,1139534415213011140),(817,202317522141229),(818,549495785898360912),(820,3911007013090957271044),(825,3911092595229719101444),(848,6778789973),(864,153937332477957),(866,196819494412329),(871,208915598639163),(884,25636356155),(890,122060219768903),(905,1783483730447704105),(907,2892057),(911,3416421),(912,4058770140507771895876),(916,3416445),(920,210014909030462),(922,3383679),(932,88518739886144),(934,3137889),(935,262470492037476332793191841836),(936,549490835948290108),(939,3416405),(948,210015110414398),(955,1319612968828543017),(959,8120705072),(962,563006585048907817),(972,67077122015273),(973,1878056575655247892),(978,3911007013090755969028),(983,68916815471344631917691028),(989,3449161),(991,32039854985043497655459884),(1002,1531278304836354068),(1004,1139534415213011077),(1005,1026926273861558336),(1007,21475369001),(1011,3514697),(1017,186923755470933),(1019,1711436586065633372),(1021,1477236208819552297),(1025,1950085029682266120),(1038,8120336392),(1045,27181383746),(1066,162730942472230),(1067,215511124787271),(1081,563006585048530982),(1083,202317388111920),(1092,68727597604924),(1093,68727597678654),(1098,1657385143260405839),(1101,13134568224772870938629),(1110,1135032458745126981),(1116,1603336998922854436),(1125,196819494412326),(1133,24696938576),(1139,108312969494662),(1142,1333121018260430853),(1145,195720251220036),(1167,14056914439506230026281),(1171,186925366026322),(1173,130307430326404),(1178,1531279404817883141),(1187,68727597809726),(1196,990910679573217413),(1209,8389599297),(1218,138003609223383),(1219,68727597752382),(1221,1040453574143393927),(1237,1711436585126027349),(1244,32946955232168386186657838),(1246,1531279404348096532),(1250,180333262274601),(1251,68010194889106355112902815),(1252,1531292598890307652),(1253,210014103412795),(1259,202316515500080),(1260,32040076422541273222185026),(1262,180325276221481),(1264,495455339148984400),(1267,23623114829),(1294,24696938593),(1298,32038969451238373185609732),(1300,8120336401),(1306,1603340847884836949),(1310,68727597793340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687960 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x262c0f880650029 0x16418980b500cb 0x16140354059802e 0x1ddc05740778e1a) (w 0x17a4284885500ff 0xf2421d805900ee 0xf1c01584850932 0x13400886dd0e1a)) (q (w 0x3400987490012 0x7c01e8633072a 0x8c4112805700fa 0x200a02cc0550466) (w 0xcac17485710e26 0xc4c03240958b86 0x21405a81d9012a 0x12641e4801704e2))) (q (q (w 0x1b7438683c707ca 0x1d24004804d0022 0x18cc1ca800d0026 0x15c03e801f007a) (w 0x121402a8231044a 0x38c228400d8056 0x1f9c28485bf022e 0xbe417082a10aaa)) (q (w 0x4436e800d00ee 0x15c00f8009009a 0x12f402a82330462 0xac242873500b2) (w 0x13dc36080ae801b 0x13c428488550e26 0x154118800d0bd2 0x1b7438683c900ae)))) (q (q (q (w 0x2400f804d0022 0x272417c8108801b 0x9c404280d9065a 0x28940e6806a8027) (w 0xcaa00bc0fb0026 0x9c4042829f0dea 0xd1417c89c480ab 0x30c2b183130ce6)) (q (w 0x1da42f7805509aa 0x6ec118804d090a 0x16141e4804b002e 0x18cc1ca870d07ca) (w 0x152c05585b50ace 0x1b74242800d0bba 0x134015801100fa 0x5e004801f007a))) (q (q (w 0x11344d5825913b9 0x1fa01ec43b0896 0x21540ca804d0026 0x8c4295856a8027) (w 0x215401e80130376 0x152c2b385b5002e 0x1c3400685dd0a02 0xac242801f0dba)) (q (w 0x161400883c90012 0x1b9c01380428013 0x44004807d0b0a 0x90a004c0090dd6) (w 0x11ec2e587350122 0x1e44f38256801b 0x4e29d80118b12 0x11ec2ea86ad0021))))) (q (q (q (q (w 0x1740308014802f 0x2b438b8096803f 0x4c0bb81970456 0x362c2800d0e1a) (w 0x3437b86f3004d 0x5c353400d8b0a 0x362c2800d0d62 0x1ba2003c007025d)) (q (w 0x16a009c3a30e9a 0x5e00a806101da 0x174c2dd8a1d0021 0x9e2c2847f0baa) (w 0x20ac2b586630a25 0x182c0c783070866 0x5a4091810500c6 0x3a40b981450386))) (q (q (w 0x1af4049805b00e6 0x172c39a84f10de6 0x18a404185d30b76 0xae077847b0bae) (w 0x9341ff8235000d 0x10405c8125009e 0x3bc514881d0c16 0x20c015807b0012)) (q (w 0x20c05f80170c52 0x2fc00b400781de 0xae13186f8802f 0x1af4379847b000e) (w 0x3401386ef0da6 0xb4c01a40078012 0x2400182850592 0x2404f8006804f)))) (q (q (q (w 0xd4125808c807b 0x32421682cd01ee 0x11a405c80a70cb6 0x624305837d0146) (w 0x68c26c898b0526 0xc09586c50de2 0x11e42e585a30632 0xe00480830dde)) (q (w 0xa4047824b00e9 0x5600a88e7005a 0xd140d8829900dd 0x1407080d700a6) (w 0x194c17a8287002a 0xce4050826913ba 0x1605c80830632 0x7c00284d906f9))) (q (q (w 0x1b1437881a30c16 0x172c2d183190006 0x1bbc23c85d50fce 0x1af4314802b0012) (w 0x11e400686d30de6 0x24003803d0dde 0x1c7c045801c8007 0xc2c2847b0b9a)) (q (w 0x8cc3d240058012 0x85449a8315021a 0x22241ba89270d9e 0x1af437786f90846) (w 0x173439487570de6 0x1423d85cb0e6a 0x742003c0090006 0x118402283cf082e)))))) (q (q (q (q (q (w 0x1e6c4de835b01a6 0x20c040826f0fe6 0x17343ab871f000e 0x1bbc077800308f6) (w 0x16004800d000a 0x275a003c009013d 0x10ec2b584c30cd2 0xd8c2c9855a802b)) (q (w 0x116c06e401d86e6 0x173438f8015097e 0x174c2dd85cb0e6a 0x37200ac43b08f2) (w 0x1e92014c2790faa 0x19744de402b818a 0x15ac00a82330056 0x172c39a801d0876))) (q (q (w 0x175c27885d30b76 0x17343ab871f0052 0x15ac015401588f2 0x117432e843b014a) (w 0xa400a83290226 0x1d5c37986bd0102 0x172c39a85cd0e3e 0x1bbc23c85d30b76)) (q (w 0x240018005000e 0x1b9c35c80108007 0xc23d85d50dc2 0x184c10985e68007) (w 0x18cc1b780db0fee 0x1c542428701098e 0x27c00480ef0dee 0x2400680030dee)))) (q (q (q (w 0xc640a7837c800b 0x10f421d8050800f 0x9b420b89e107a2 0x116c245806d0962) (w 0x16ec2c1871f0906 0x5618183a30b0e 0x5433281e10e11 0x1c0438686c90026)) (q (w 0x2400b80070606 0x9b413982388027 0x120c25884170e42 0x5621a83c30606) (w 0xdc0a780390689 0x262c07789b903ca 0x114400885be803b 0x10d400a80f3003a))) (q (q (w 0xe241c5898b0e12 0xc0c0038013070e 0x1c343648319002e 0x2407780830e02) (w 0x1c35086dc800f 0x1bac37b87010c66 0x24001800d000a 0x2400186f7013e)) (q (w 0x1635682628007 0x21c081400788fe 0xe7423c85cb0e6a 0x9bc078400d8006) (w 0x4e2c2882a8023 0x1eba00ac0490d45 0xcec00f895906f2 0xc641ca898b03e6))))) (q (q (q (q (w 0x215a00bc009068e 0x23b408c800101fe 0xd942a640018b0a 0x136c308875106ee) (w 0xc1ce820d045a 0x76364870d090a 0xa619380a90655 0x9c25883a91309)) (q (w 0xd1c00f892b007e 0x8741c087d90cbe 0x154406c401f8012 0x2b422780cd09da) (w 0x1b74137839f0066 0x133c0c8801f09ea 0x8240fd817703ee 0x16140d28613047e))) (q (q (w 0xf0c00187150e1a 0x10d400c81010e02 0x1e9200fc009045a 0x118c16289b91136) (w 0xb5439889cb0916 0x168c39a871f0b76 0x7c29985350a72 0x10d41e180190202)) (q (w 0x8b438687010b0a 0x154409f40198012 0xd8c276811d13b2 0x1fcc078802906e6) (w 0x9bc1048003073a 0x139c3ab871f0e6a 0x5dc0cb80ad09d2 0x18cc00b86dd047e)))) (q (q (q (w 0xc38687010b0a 0x3400c8709045a 0x5c319401f8012 0x4436e40278006) (w 0x1d5c38f84eb004e 0x1c2400f85350a6e 0x3438085850032 0x43fd40118012)) (q (w 0x16ec01380210dba 0x14dc29c87bb0a0a 0x11c384804d0fbe 0x3438080110342) (w 0x744b980018012 0xc437640018002 0x2072006c0010006 0x13d4034801b01ea))) (q (q (w 0x1d3c38f84cf1172 0x10ec2e681fd0416 0x11e451e834f087a 0x1bac445894703d6) (w 0x106411686e70d72 0x2400086e3001a 0x6843bf86ea801b 0x1aa2000c001001a)) (q (w 0x360048703004a 0xf0c21c80130a25 0xc000800d0292 0x1c7c2eb84f10ad6) (w 0x21c2e985bb0b9a 0x172c2d1839d0e6a 0x4621a800308f2 0x107408e813f00cd))))))) (q (q (q (q (q (w 0xdcc4de8461079e 0x4e3f9808106c6 0x400680150fb6 0xc1ce80870b0a) (w 0x22b400940158012 0x1c2c087801700be 0x16140448015004a 0x173438f87570022)) (q (w 0x1cd404385d50fce 0x400684790b96 0x8440048003073a 0x1332006c0030002) (w 0x2421a86a90d5a 0x10d437e80c08023 0x5e2009c00d0012 0x7dc0c8807103ae))) (q (q (w 0xf0c32488cb10ee 0x4407780130832 0x174c39485a30b76 0x89423c85cd0b96) (w 0x12140008003130e 0x1aa2008c00d0b0a 0x342c28001000e 0x5c31540078012)) (q (w 0x4e00486fb0006 0x7ac0fb80e50cb1 0x2f41ba80811112 0x17343ab80ef0c56) (w 0xc23d85cb0e6a 0x3424280130daa 0x1c00885850012 0x342c2802f000f)))) (q (q (q (w 0x1b64134815a8023 0xd6c001801111e6 0x173438f841903d6 0xdd4006800708f2) (w 0x34003841903d6 0x1bf41ce8022800f 0x1c0048003001a 0x16140008004800f)) (q (w 0x98a002c00d08fa 0x1c006847d0b0a 0x271c04586d88023 0x236c17a862f017a) (w 0xc941ad80050022 0x1c7c39485bb000e 0xc23e85cd0ba6 0x1c02002c009001a))) (q (q (w 0x435840078012 0x9a401d84d08023 0xd1c065835b02b6 0xe001800707ca) (w 0x17bc2f2856b0211 0xd842ce800f0b6e 0x32c51a826f0016 0x10d407980030dba)) (q (w 0x40038419090a 0x1b72000c70d01de 0xe38480270552 0x1c2c280110002) (w 0x1efa000c00d000a 0x10942da8377112a 0x21cc15b85a3064a 0x3fc3c286c5123e))))) (q (w 0x106424284350f32 0x1c000870d0006 0x60068585000a 0x1b8c37386b9005d) (w 0x1bac004800d0002 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h14 h16 h27 h28 h36 h44 h52 h56 h58 h59 h63 h64 h122 h123 h124
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687960 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z1507,(R (R (R Z2698 u100 100) u120 120) u124 124),Z3901⟩,⟨(R u14 (R u12 Z472 12) 14),(R Z1759 u100 100),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4029⟩,⟨(R u27 Z954 27),(R u56 Z2025 56),Z3508,(R Z4145 u124 124)⟩,⟨(R u85 Z1158 85),Z2367,Z3758,(R u85 Z1158 85)⟩⟩,⟨⟨(R u1 Z44 1),Z1541,(R u56 Z2768 56),(R Z3967 u15 15)⟩,⟨Z657,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z3181 u58 58) u64 64),Z4066⟩,⟨Z1029,Z2117,Z3566,Z1029⟩,⟨(R u56 Z1200 56),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3783,(R u56 Z1200 56)⟩⟩,⟨⟨Z141,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u63 Z2824 63),Z3988⟩,⟨Z830,(R u37 Z1908 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4087⟩,⟨(R u85 Z1069 85),(R (R Z2220 u75 75) u123 123),Z3632,(R u85 Z1069 85)⟩,⟨(R u121 Z1280 121),Z2488,Z3832,(R u121 Z1280 121)⟩⟩,⟨⟨Z336,(R u101 (R u65 Z1692 65) 101),(R u57 Z2926 57),Z4007⟩,⟨Z903,(R u37 Z1969 37),Z3339,(R Z4124 u43 43)⟩,⟨(R u85 Z1110 85),Z2335,Z3670,(R u85 Z1110 85)⟩,⟨Z1431,(R Z2592 u122 122),Z3875,Z1431⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u14 Z1514 14),(R u37 (R u21 Z2716 21) 37),(R Z3908 u43 43)⟩,⟨(R u14 Z478 14),(R u36 Z1771 36),(R u57 Z3112 57),Z4036⟩,⟨Z972,(R u56 Z2031 56),Z3515,(R Z4151 u124 124)⟩,⟨(R u85 Z1168 85),(R u63 Z2385 63),Z3762,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u63 Z1557 63),Z2796,(R Z3972 u15 15)⟩,⟨(R u14 Z690 14),(R u101 Z1890 101),Z3193,Z4071⟩,⟨Z1036,(R (R Z2140 u44 44) u58 58),Z3574,Z1036⟩,⟨Z1213,Z2471,Z3791,Z1213⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1643,(R u56 Z2862 56),Z3995⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1932 101),(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z4097 u124 124)⟩,⟨(R u21 Z1077 21),(R (R (R Z2273 u76 76) u100 100) u124 124),Z3651,(R u21 Z1077 21)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2541,Z3854,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R Z378 u16 16),Z1712,(R u121 Z2939 121),Z4013⟩,⟨Z920,(R u101 Z1986 101),Z3433,(R Z4128 u43 43)⟩,⟨Z1129,Z2341,Z3708,Z1129⟩,⟨(R u21 Z1452 21),Z2610,Z3879,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1518,(R u101 (R u85 Z2742 85) 101),Z3913⟩,⟨(R (R Z506 u76 76) u78 78),Z1810,(R u121 Z3137 121),Z4041⟩,⟨Z995,(R (R Z2060 u100 100) u120 120),Z3522,Z4158⟩,⟨Z1182,Z2412,Z3767,Z1182⟩⟩,⟨⟨(R u65 Z71 65),(R u63 (R u27 Z1566 27) 63),(R Z2803 u120 120),(R Z3976 u15 15)⟩,⟨(R Z771 u75 75),(R u101 Z1895 101),(R Z3209 u122 122),(R Z4076 u124 124)⟩,⟨Z1041,Z2158,Z3613,Z1041⟩,⟨Z1222,Z2475,Z3817,Z1222⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1655,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3999⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),Z3321,(R Z4114 u43 43)⟩,⟨(R u21 Z1082 21),(R u37 Z2287 37),Z3656,(R u21 Z1082 21)⟩,⟨(R Z1337 u122 122),(R (R Z2563 u52 52) u58 58),Z3861,(R Z1337 u122 122)⟩⟩,⟨⟨Z403,(R u36 Z1727 36),(R u121 Z2943 121),Z4020⟩,⟨Z925,(R u101 Z2000 101),Z3439,Z4134⟩,⟨(R u21 Z1140 21),Z2346,Z3715,(R u21 Z1140 21)⟩,⟨(R u85 Z1490 85),(R (R Z2619 u52 52) u59 59),Z3883,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1530,(R u56 Z2764 56),(R Z3962 u15 15)⟩,⟨(R u12 (R u11 Z567 11) 12),(R u36 Z1822 36),Z3158,Z4045⟩,⟨(R (R Z1014 u28 28) u52 52),(R u121 Z2093 121),Z3542,(R (R Z1014 u28 28) u52 52)⟩,⟨Z1193,Z2421,Z3776,Z1193⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1601 u91 91) u127 127),(R u56 Z2813 56),Z3982⟩,⟨Z811,(R u101 (R Z1904 u69 69) 101),(R u63 Z3227 63),(R Z4083 u43 43)⟩,⟨(R u85 Z1061 85),(R Z2168 u122 122),Z3617,(R u85 Z1061 85)⟩,⟨(R u57 Z1242 57),Z2484,Z3828,(R u57 Z1242 57)⟩⟩,⟨⟨Z300,(R u37 (R u1 Z1666 1) 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4003⟩,⟨Z897,Z1958,Z3328,Z4118⟩,⟨(R u85 Z1105 85),Z2325,Z3663,(R u85 Z1105 85)⟩,⟨(R u27 (R u11 Z1353 11) 27),Z2580,Z3866,(R u27 (R u11 Z1353 11) 27)⟩⟩,⟨⟨(R Z455 u75 75),Z1732,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4025⟩,⟨Z936,(R u56 (R u36 Z2017 36) 56),Z3495,Z4139⟩,⟨(R u21 Z1144 21),Z2356,Z3754,(R u21 Z1144 21)⟩,⟨Z1501,(R Z2645 u123 123),(R Z3897 u15 15),Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u14 Z1510 14),(R (R (R Z2699 u100 100) u120 120) u124 124),Z3903⟩,⟨(R u12 Z473 12),(R Z1760 u100 100),Z3105,(R Z4031 u124 124)⟩,⟨(R Z959 u3 3),(R u56 (R u36 Z2028 36) 56),Z3509,Z4146⟩,⟨(R u85 Z1159 85),Z2369,Z3759,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z45 1),Z1544,Z2770,(R Z3968 u15 15)⟩,⟨(R (R Z666 u69 69) u78 78),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z3182 u64 64),Z4068⟩,⟨Z1030,Z2122,Z3569,Z1030⟩,⟨(R u56 Z1201 56),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3784,(R u56 Z1201 56)⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2851,Z3989⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1910 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4088⟩,⟨(R u85 Z1073 85),(R (R Z2221 u75 75) u123 123),Z3635,(R u85 Z1073 85)⟩,⟨Z1288,(R u57 Z2490 57),Z3833,Z1288⟩⟩,⟨⟨Z343,(R u101 (R u65 Z1698 65) 101),(R u57 Z2927 57),Z4008⟩,⟨Z904,(R u37 Z1970 37),Z3341,(R Z4125 u43 43)⟩,⟨(R u85 Z1111 85),(R u14 Z2336 14),Z3701,(R u85 Z1111 85)⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),(R Z2593 u122 122),Z3876,(R (R (R Z1444 u76 76) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1515,(R u37 (R u21 Z2719 21) 37),Z3909⟩,⟨Z479,(R (R Z1791 u3 3) u43 43),(R u63 (R u57 Z3117 57) 63),Z4037⟩,⟨(R Z983 u91 91),Z2046,Z3517,Z4152⟩,⟨(R u85 Z1170 85),(R u63 Z2390 63),Z3763,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u27 Z1558 27),Z2797,(R Z3973 u15 15)⟩,⟨(R (R u14 Z692 14) u16 16),(R u101 Z1891 101),(R Z3205 u122 122),Z4072⟩,⟨Z1038,(R (R Z2141 u44 44) u58 58),Z3575,Z1038⟩,⟨Z1214,Z2472,Z3792,Z1214⟩⟩,⟨⟨(R u36 Z160 36),Z1650,(R u56 Z2863 56),Z3996⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1933 101),Z3317,(R Z4098 u124 124)⟩,⟨(R u21 Z1078 21),(R (R (R Z2275 u76 76) u100 100) u124 124),Z3652,(R u21 Z1078 21)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2551,Z3858,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z400,(R u36 Z1723 36),(R u121 Z2940 121),Z4014⟩,⟨Z922,(R u101 Z1987 101),Z3434,(R (R Z4130 u43 43) u124 124)⟩,⟨(R u21 Z1130 21),(R u14 Z2342 14),Z3710,(R u21 Z1130 21)⟩,⟨(R u21 Z1456 21),Z2613,Z3880,(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u14 Z1519 14),(R u101 (R u85 Z2745 85) 101),(R Z3915 u124 124)⟩,⟨(R (R Z507 u76 76) u78 78),Z1811,(R u121 Z3138 121),Z4042⟩,⟨Z1001,Z2064,Z3524,Z4159⟩,⟨Z1187,Z2413,Z3769,Z1187⟩⟩,⟨⟨Z87,(R u63 (R u27 Z1571 27) 63),Z2806,(R (R Z3978 u15 15) u124 124)⟩,⟨(R Z772 u75 75),(R u101 Z1896 101),(R Z3210 u122 122),Z4077⟩,⟨(R u21 Z1046 21),(R Z2164 u122 122),Z3614,(R u21 Z1046 21)⟩,⟨Z1225,Z2480,Z3823,Z1225⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1656,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4000⟩,⟨Z883,(R u101 Z1938 101),Z3322,Z4115⟩,⟨(R u21 Z1083 21),(R u37 Z2290 37),Z3658,(R u21 Z1083 21)⟩,⟨(R Z1339 u122 122),(R (R Z2565 u52 52) u58 58),Z3862,(R Z1339 u122 122)⟩⟩,⟨⟨Z404,(R u36 Z1728 36),(R u121 Z2944 121),Z4021⟩,⟨Z927,Z2009,Z3458,Z4135⟩,⟨(R u21 Z1141 21),(R u14 Z2347 14),Z3735,(R u21 Z1141 21)⟩,⟨(R u85 Z1493 85),(R Z2641 u123 123),Z3884,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1533,(R u56 Z2765 56),(R Z3963 u15 15)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u36 Z1831 36),Z3178,(R Z4047 u124 124)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u121 Z2100 121),Z3545,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u56 Z1195 56),Z2426,Z3778,(R u56 Z1195 56)⟩⟩,⟨⟨(R u65 Z127 65),Z1606,(R u63 (R u56 Z2814 56) 63),Z3983⟩,⟨Z812,Z1905,(R u63 Z3231 63),(R Z4084 u43 43)⟩,⟨(R u85 Z1062 85),(R Z2169 u122 122),Z3618,(R u85 Z1062 85)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2485,Z3829,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z331,(R u37 (R u1 Z1672 1) 37),(R u57 Z2923 57),Z4004⟩,⟨Z898,(R u37 Z1959 37),Z3331,Z4119⟩,⟨(R u85 Z1106 85),Z2329,Z3665,(R u85 Z1106 85)⟩,⟨(R u27 (R u11 Z1355 11) 27),(R Z2588 u122 122),Z3868,(R u27 (R u11 Z1355 11) 27)⟩⟩,⟨⟨Z459,Z1737,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4026⟩,⟨(R u27 Z941 27),(R u56 Z2019 56),Z3500,Z4141⟩,⟨Z1154,Z2358,Z3755,Z1154⟩,⟨(R u14 Z1503 14),(R Z2646 u123 123),Z3898,(R u14 Z1503 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1511,Z2700,Z3905⟩,⟨(R u12 Z474 12),(R Z1761 u100 100),(R u63 (R u57 Z3106 57) 63),Z4032⟩,⟨Z968,(R u36 Z2029 36),Z3510,Z4148⟩,⟨(R u85 Z1166 85),Z2372,Z3760,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z62 65),Z1553,Z2771,(R Z3970 u15 15)⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R Z1888 u5 5) 37),(R (R Z3184 u58 58) u64 64),(R Z4069 u43 43)⟩,⟨Z1033,Z2126,Z3570,Z1033⟩,⟨(R u56 Z1202 56),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3787,(R u56 Z1202 56)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1633,(R (R Z2854 u120 120) u127 127),Z3991⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1911 37),Z3306,Z4090⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2222 u75 75) u123 123),Z3644,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1305,Z2511,Z3835,Z1305⟩⟩,⟨⟨Z346,(R u101 (R u65 Z1703 65) 101),(R u57 Z2928 57),(R Z4011 u124 124)⟩,⟨Z906,(R u37 Z1972 37),Z3395,(R Z4126 u43 43)⟩,⟨(R u85 Z1112 85),(R u14 Z2339 14),Z3703,(R u85 Z1112 85)⟩,⟨Z1447,Z2594,Z3877,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u14 Z1516 14),(R u37 (R u21 Z2720 21) 37),Z3910⟩,⟨Z495,Z1808,(R u63 (R u57 Z3118 57) 63),Z4039⟩,⟨Z989,Z2052,Z3519,(R Z4156 u124 124)⟩,⟨(R u85 Z1171 85),(R (R Z2404 u15 15) u43 43),Z3764,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u63 (R u27 Z1560 27) 63),Z2799,(R Z3974 u15 15)⟩,⟨(R (R u14 Z693 14) u16 16),(R u101 Z1892 101),(R Z3206 u122 122),Z4073⟩,⟨Z1039,(R (R Z2143 u44 44) u58 58),Z3578,Z1039⟩,⟨Z1216,Z2473,Z3813,Z1216⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1653,(R u56 Z2869 56),(R Z3997 u43 43)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),Z3318,Z4099⟩,⟨(R u21 Z1080 21),Z2276,Z3653,(R u21 Z1080 21)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2560,Z3859,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z401,(R u36 Z1724 36),(R u121 Z2941 121),Z4017⟩,⟨Z923,(R u101 Z1996 101),Z3436,(R Z4131 u43 43)⟩,⟨(R u21 Z1131 21),(R u14 Z2344 14),Z3712,(R u21 Z1131 21)⟩,⟨(R u21 Z1458 21),(R (R Z2615 u52 52) u59 59),Z3881,(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u14 Z1520 14),(R u101 (R u85 Z2746 85) 101),Z3916⟩,⟨(R (R Z508 u76 76) u78 78),(R Z1814 u100 100),(R u121 Z3150 121),Z4043⟩,⟨(R (R Z1011 u28 28) u52 52),(R u57 Z2070 57),Z3525,(R Z4165 u124 124)⟩,⟨(R u56 Z1189 56),Z2415,Z3773,(R u56 Z1189 56)⟩⟩,⟨⟨(R u65 Z115 65),Z1582,(R u63 (R u56 Z2811 56) 63),(R Z3979 u15 15)⟩,⟨(R Z773 u75 75),(R u101 Z1898 101),(R u63 Z3225 63),Z4081⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2166 u122 122),Z3615,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1235,Z2482,Z3826,Z1235⟩⟩,⟨⟨Z247,Z1657,(R u56 (R Z2882 u52 52) 56),Z4001⟩,⟨Z894,(R u101 Z1940 101),Z3325,Z4116⟩,⟨(R u21 Z1085 21),Z2299,Z3660,(R u21 Z1085 21)⟩,⟨(R Z1340 u122 122),(R (R Z2567 u52 52) u58 58),Z3863,(R Z1340 u122 122)⟩⟩,⟨⟨Z405,Z1729,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4023⟩,⟨Z929,Z2011,Z3488,Z4136⟩,⟨(R u21 Z1142 21),(R u14 Z2348 14),Z3752,(R u21 Z1142 21)⟩,⟨Z1496,(R Z2642 u123 123),Z3885,Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1537,(R u56 Z2766 56),(R Z3964 u15 15)⟩,⟨Z618,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z3179 u58 58) u64 64),Z4048⟩,⟨Z1020,(R u121 Z2102 121),Z3546,Z1020⟩,⟨(R u56 Z1197 56),Z2435,Z3780,(R u56 Z1197 56)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1628 u28 28) u64 64),(R u63 (R u56 Z2815 56) 63),Z3984⟩,⟨Z813,(R u37 Z1906 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4085⟩,⟨(R u85 Z1065 85),(R Z2217 u123 123),Z3619,(R u85 Z1065 85)⟩,⟨(R u121 Z1268 121),Z2486,Z3830,(R u121 Z1268 121)⟩⟩,⟨⟨Z334,(R u37 (R u1 Z1677 1) 37),(R u57 Z2924 57),Z4005⟩,⟨Z899,(R u37 Z1960 37),Z3333,(R Z4121 u124 124)⟩,⟨(R u85 Z1108 85),Z2330,Z3666,(R u85 Z1108 85)⟩,⟨(R u27 (R u11 Z1358 11) 27),(R Z2589 u122 122),Z3873,(R u27 (R u11 Z1358 11) 27)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z1755,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4027⟩,⟨Z943,(R u36 Z2022 36),Z3505,Z4142⟩,⟨(R u85 Z1156 85),Z2361,Z3756,(R u85 Z1156 85)⟩,⟨Z1504,Z2677,Z3899,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u14 Z1512 14),(R u37 (R u21 Z2710 21) 37),Z3907⟩,⟨(R u12 Z475 12),Z1765,(R u57 Z3111 57),Z4035⟩,⟨Z969,(R u56 (R u36 Z2030 36) 56),Z3512,Z4149⟩,⟨(R u85 Z1167 85),Z2382,Z3761,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u27 Z1554 27),Z2778,(R (R Z3971 u15 15) u43 43)⟩,⟨(R u14 Z677 14),(R u101 Z1889 101),Z3192,Z4070⟩,⟨Z1035,(R (R Z2138 u44 44) u58 58),Z3572,Z1035⟩,⟨Z1203,Z2462,Z3789,Z1203⟩⟩,⟨⟨(R u12 Z158 12),Z1637,(R (R Z2856 u120 120) u127 127),Z3992⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1913 37),(R (R (R Z3311 u120 120) u124 124) u127 127),Z4092⟩,⟨Z1076,Z2250,Z3645,Z1076⟩,⟨(R (R Z1310 u28 28) u58 58),(R u121 Z2516 121),Z3841,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z353,(R u101 (R u65 Z1704 65) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4012 u124 124)⟩,⟨Z908,(R u101 Z1985 101),Z3432,(R Z4127 u43 43)⟩,⟨Z1128,Z2340,Z3707,Z1128⟩,⟨(R u21 Z1449 21),Z2607,Z3878,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u14 Z1517 14),(R u101 (R u85 Z2736 85) 101),Z3912⟩,⟨Z505,Z1809,(R u57 Z3124 57),(R Z4040 u43 43)⟩,⟨Z990,(R (R Z2058 u100 100) u120 120),Z3521,(R Z4157 u124 124)⟩,⟨Z1180,Z2409,Z3765,Z1180⟩⟩,⟨⟨(R u65 Z70 65),(R u63 Z1562 63),(R Z2802 u120 120),(R Z3975 u15 15)⟩,⟨Z759,(R u101 Z1894 101),(R Z3207 u122 122),Z4074⟩,⟨Z1040,Z2156,Z3579,Z1040⟩,⟨Z1219,Z2474,Z3816,Z1219⟩⟩,⟨⟨Z173,Z1654,(R u56 Z2875 56),(R Z3998 u43 43)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1936 101),Z3319,Z4100⟩,⟨(R u21 Z1081 21),(R u37 Z2278 37),Z3654,(R u21 Z1081 21)⟩,⟨(R Z1336 u122 122),(R (R Z2562 u52 52) u58 58),Z3860,(R Z1336 u122 122)⟩⟩,⟨⟨Z402,(R u36 Z1726 36),(R u121 Z2942 121),Z4019⟩,⟨Z924,(R u101 Z1997 101),Z3437,Z4133⟩,⟨(R u21 Z1133 21),(R u14 Z2345 14),Z3713,(R u21 Z1133 21)⟩,⟨(R u85 Z1487 85),(R (R Z2616 u52 52) u59 59),Z3882,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨Z35,Z1527,Z2753,(R Z3961 u15 15)⟩,⟨(R (R Z511 u76 76) u78 78),(R u36 Z1819 36),(R Z3155 u127 127),Z4044⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2086 u9 9) u43 43),Z3540,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u56 Z1191 56),Z2417,Z3775,(R u56 Z1191 56)⟩⟩,⟨⟨(R u65 Z117 65),Z1587,(R u56 Z2812 56),Z3981⟩,⟨(R Z775 u75 75),(R u101 Z1901 101),(R u63 Z3226 63),Z4082⟩,⟨(R u85 Z1060 85),(R Z2167 u122 122),Z3616,(R u85 Z1060 85)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2483,Z3827,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1658,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4002⟩,⟨Z896,(R u101 Z1941 101),Z3327,Z4117⟩,⟨(R u85 Z1103 85),(R u101 Z2322 101),Z3661,(R u85 Z1103 85)⟩,⟨(R u27 Z1352 27),Z2579,Z3864,(R u27 Z1352 27)⟩⟩,⟨⟨(R u65 Z437 65),Z1730,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4024 u43 43)⟩,⟨Z932,(R u36 Z2016 36),Z3491,(R Z4138 u124 124)⟩,⟨(R u21 Z1143 21),(R u14 Z2349 14),Z3753,(R u21 Z1143 21)⟩,⟨Z1500,(R Z2644 u123 123),Z3886,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1539,(R u56 Z2767 56),(R Z3966 u15 15)⟩,⟨Z656,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z3180 u58 58) u64 64),Z4065⟩,⟨Z1022,(R u121 Z2106 121),Z3564,Z1022⟩,⟨(R u56 Z1198 56),(R (R Z2456 u44 44) u64 64),Z3782,(R u56 Z1198 56)⟩⟩,⟨⟨(R Z139 u75 75),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u63 Z2823 63),Z3987⟩,⟨Z823,(R u37 Z1907 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4086⟩,⟨(R u85 Z1068 85),(R (R Z2219 u75 75) u123 123),Z3620,(R u85 Z1068 85)⟩,⟨(R u121 Z1271 121),Z2487,Z3831,(R u121 Z1271 121)⟩⟩,⟨⟨Z335,(R u37 (R u1 Z1678 1) 37),(R u57 Z2925 57),Z4006⟩,⟨Z901,(R u37 Z1961 37),Z3337,Z4122⟩,⟨(R u85 Z1109 85),(R u14 Z2333 14),Z3668,(R u85 Z1109 85)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2591 u122 122),Z3874,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z1758,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4028⟩,⟨(R u27 Z945 27),(R u56 (R u36 Z2023 36) 56),Z3506,Z4143⟩,⟨(R u85 Z1157 85),Z2366,Z3757,(R u85 Z1157 85)⟩,⟨(R u14 Z1506 14),(R (R (R Z2694 u100 100) u120 120) u124 124),Z3900,(R u14 Z1506 14)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
