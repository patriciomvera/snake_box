import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650057355316) (lf 57349) (lf 57349)) (lf 4094009381) (lf 6107603027) (lf 3260675)) (node (node (lf 95117487743109) (lf 139654620758136) (lf 95117487743109) (lf 95117487743109)) (lf 1387137825643986964) (lf 14295867549) (lf 3391803)) (node (lf 12282159239) (lf 103916332548268) (lf 131407143297191) (lf 3457383)) (node (lf 125906229502117) (lf 1035941177349128326) (lf 811091) (lf 12080873524))) (node (node (node (lf 4630585349) (lf 15301640259) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 1531270608053633044) (lf 3375385)) (node (lf 114908697043081) (lf 1396149973036711974) (lf 2089183) (lf 3342663)) (node (lf 981886983818403986) (lf 17114325175) (lf 876643) (lf 3539313)) (node (lf 88859811120685952352403462) (lf 1794253) (lf 3080313) (lf 12080930868))) (node (node (node (lf 1105927) (lf 126458065109076) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 122610110881991) (lf 3309863)) (node (lf 12013723795) (lf 828762948696850582) (lf 6913040483) (lf 3277139)) (node (lf 122058542629014) (lf 1859779) (lf 130307497500845) (lf 3391869)) (node (lf 1333091880732491784) (lf 15906480325) (lf 17114816699) (lf 1335403))) (node (node (node (lf 13356032135) (lf 15301738596) (lf 13356032135) (lf 13356032135)) (lf 3959857203) (lf 8255168603) (lf 3309873)) (node (lf 117110136348821) (lf 12819325107) (lf 1062975421309026468) (lf 3293535)) (node (lf 29139809902597) (lf 954875284410613892) (lf 140203773255855) (lf 11275468840)) (node (lf 483375) (lf 16040730831) (lf 141304358985951) (lf 11275165736)))) (node (node (node (node (lf 1204357) (lf 117659958689846) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 6107586579) (lf 3416479)) (node (lf 95118293049477) (lf 103916265447573) (lf 69825364418639) (lf 3375425)) (node (lf 963870385950048390) (lf 8523341883) (lf 1071984270166769830) (lf 3244397)) (node (lf 8412490009117514285188) (lf 5436383241) (lf 2056419) (lf 14228357204))) (node (node (node (lf 78582687194285503361908741) (lf 876611) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449600047) (lf 117112149942421) (lf 3522841)) (node (lf 936845489248256140) (lf 11437260579116744491030) (lf 140202699579599) (lf 3457353)) (node (lf 12684861595) (lf 516157) (lf 1925347) (lf 3539315)) (node (lf 127005875314855) (lf 1925327) (lf 140754200363224) (lf 1597475))) (node (node (node (lf 2617434119) (lf 136353669906516) (lf 2617434119) (lf 2617434119)) (lf 3288703017) (lf 999917878962176198) (lf 3424553)) (node (lf 7748434236364146507923) (lf 136901614297269) (lf 1876069) (lf 3473749)) (node (lf 1335331) (lf 5167947781) (lf 69826572574823) (lf 3506557)) (node (lf 101716168335497) (lf 15906480269) (lf 25502367852) (lf 16643981347))) (node (node (node (lf 73735) (lf 15772467302) (lf 73735) (lf 73735)) (lf 92484965266054652776169490) (lf 1794259) (lf 3391797)) (node (lf 954862087049461892) (lf 16845856923) (lf 56631493189671) (lf 3162467)) (node (lf 55528894275589) (lf 6912860231) (lf 62129856946257) (lf 1597584)) (node (lf 1532077) (lf 13893165199) (lf 1153061709118554334) (lf 139649252048936)))) (node (node (node (node (lf 1335431) (lf 15772074038) (lf 1335431) (lf 1335431)) (lf 11611185293) (lf 14295916691) (lf 3522821)) (node (lf 113809185431687) (lf 846777897163571348) (lf 14967070935) (lf 3506497)) (node (lf 172041) (lf 69823216705591) (lf 136904835915945) (lf 3211631)) (node (lf 30239321546759) (lf 180325276237832) (lf 1859763) (lf 1278059))) (node (node (node (lf 13221568645) (lf 917571) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 52232641470535) (lf 3326235)) (node (lf 3422724115) (lf 105015777091735) (lf 2105567) (lf 3195211)) (node (lf 12684861581) (lf 1597507) (lf 62129722662989) (lf 3424633)) (node (lf 127005875298439) (lf 1679437) (lf 2056315) (lf 14228414548))) (node (node (node (lf 10134560903) (lf 14362173526) (lf 10134560903) (lf 10134560903)) (lf 11216124826914795126824) (lf 999917328870719638) (lf 3162411)) (node (lf 3556941829) (lf 136351858475176) (lf 1603340847750594628) (lf 3408215)) (node (lf 811043) (lf 55531042086981) (lf 69826572574767) (lf 3408255)) (node (lf 6789194545579406164104) (lf 7449747535) (lf 2089087) (lf 98967321215016))) (node (node (node (lf 2751537157) (lf 917611) (lf 2751537157) (lf 2751537157)) (lf 12550856883) (lf 14698569883) (lf 3522869)) (node (lf 3691175943) (lf 499771) (lf 1612345298024710182) (lf 3391845)) (node (lf 88255274414894044026257412) (lf 56630687948871) (lf 1657386792662171728) (lf 15436218470)) (node (lf 1925295) (lf 1712209) (lf 1148555359906676926) (lf 116560312827956)))) (node (node (node (node (lf 873787397950718084) (lf 14227767363) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218125) (lf 8043744303020015894674) (lf 3293453)) (node (lf 11745222791) (lf 1499191) (lf 17114587351) (lf 3227973)) (node (lf 10537361555) (lf 140200551866551) (lf 136355080077480) (lf 3408241)) (node (lf 56628540203047) (lf 876635) (lf 3080313) (lf 17046929534))) (node (node (node (lf 11074183301) (lf 17046683715) (lf 11074183301) (lf 11074183301)) (lf 12819226767) (lf 1540278906820018198) (lf 3326245)) (node (lf 10134659219) (lf 100617327796375) (lf 2105553) (lf 3359055)) (node (lf 12819062927) (lf 811075) (lf 62129722466349) (lf 3539321)) (node (lf 26940786663461) (lf 14027432133) (lf 8523833435) (lf 15302156388))) (node (node (node (lf 11208351879) (lf 139652339056726) (lf 11208351879) (lf 11208351879)) (lf 97318457376912) (lf 16711885013) (lf 3309867)) (node (lf 10182981059645083369476) (lf 4094124059) (lf 128108474179749) (lf 3539287)) (node (lf 1859747) (lf 125908377247941) (lf 110621361574202983892762670) (lf 3539327)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 1720444884832075838) (lf 116559507521576))) (node (node (node (lf 79174032212100) (lf 17046683755) (lf 79174032212100) (lf 79174032212100)) (lf 1482805) (lf 14698586269) (lf 3473719)) (node (lf 47832446984199) (lf 499757) (lf 131407277777063) (lf 3539301)) (node (lf 99517145063557) (lf 118211393151111) (lf 1657386792527724592) (lf 17046831230)) (node (lf 1417261) (lf 14027448465) (lf 3187075) (lf 12080472116))))) (node (node (node (node (node (lf 155655) (lf 12214362166) (lf 155655) (lf 155655)) (lf 7315234853) (lf 5704933395) (lf 3293443)) (node (lf 95118293082253) (lf 1387141674136010772) (lf 119860996178076) (lf 3440955)) (node (lf 14429642887) (lf 103916332482716) (lf 1071984270166999238) (lf 3506535)) (node (lf 125905692565637) (lf 5436399685) (lf 811059) (lf 12215091254))) (node (node (node (lf 2483200005) (lf 15302418532) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 186922681532436) (lf 3408153)) (node (lf 792713258540826760) (lf 1396149973036711958) (lf 140202699612375) (lf 3375433)) (node (lf 103914386186389) (lf 17114325167) (lf 1007723) (lf 3359091)) (node (lf 100617059377319) (lf 1925325) (lf 141303956185273) (lf 12214255651))) (node (node (node (lf 1543577607) (lf 14227955796) (lf 1543577607) (lf 1543577607)) (lf 3288719401) (lf 119311441649815) (lf 3326247)) (node (lf 14161207443) (lf 855785096552431766) (lf 106993846205060452603936802) (lf 3375445)) (node (lf 122058542629006) (lf 1613893) (lf 130307833233612) (lf 3416479)) (node (lf 101716168335525) (lf 13758931085) (lf 16846119099) (lf 1925283))) (node (node (node (lf 7305658333200028598407) (lf 136354743648356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3557187603) (lf 6376087579) (lf 3227955)) (node (lf 117110136283269) (lf 12819325083) (lf 1062977070777794724) (lf 3318163)) (node (lf 55528894308389) (lf 1026932878448541828) (lf 1144045712696983726) (lf 12080775220)) (node (lf 10994736881380318609442) (lf 14027448463) (lf 141304358887647) (lf 15771959336)))) (node (node (node (node (lf 1335429) (lf 125356540198966) (lf 1335429) (lf 1335429)) (lf 11879686285) (lf 102157552558725185994768402) (lf 3449251)) (node (lf 918828892453707908) (lf 101716973625493) (lf 1576312102422495310) (lf 3408193)) (node (lf 188437) (lf 4228309039) (lf 1071983720075411622) (lf 3309933)) (node (lf 1368103) (lf 180325276237892) (lf 2056403) (lf 14362574934))) (node (node (node (lf 9463472261) (lf 1925187) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 14295802005) (lf 3162395)) (node (lf 936845489248256136) (lf 105015777091763) (lf 14967038159) (lf 3490121)) (node (lf 103914386137229) (lf 516145) (lf 2056427) (lf 3252619)) (node (lf 127004935774343) (lf 1794243) (lf 140754200363192) (lf 1335363))) (node (node (node (lf 4764917767) (lf 139652204838996) (lf 4764917767) (lf 4764917767)) (lf 62125695672361) (lf 999917878962176150) (lf 3457321)) (node (lf 1220629) (lf 136901614297257) (lf 59930162520133) (lf 3490133)) (node (lf 303139) (lf 6778691653) (lf 62129856897103) (lf 3539325)) (node (lf 128105521160359) (lf 1695823) (lf 208915397443644) (lf 16644333688))) (node (node (node (lf 2751537159) (lf 15435956326) (lf 2751537159) (lf 2751537159)) (lf 12282405043) (lf 2056411) (lf 3424565)) (node (lf 1237015) (lf 9224227824150620029082) (lf 61029808136231) (lf 3309923)) (node (lf 88253503491431971867082756) (lf 6912925767) (lf 62129856946225) (lf 14228258900)) (node (lf 1925293) (lf 16040845519) (lf 1153061709118554302) (lf 100067638165556)))) (node (node (node (node (lf 1597575) (lf 12214730806) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 14698602707) (lf 3547567)) (node (lf 11745239183) (lf 828761849185206420) (lf 17114587355) (lf 3522881)) (node (lf 153933104447496) (lf 69823216672815) (lf 136904835899561) (lf 3285391)) (node (lf 56628540153895) (lf 180325276221448) (lf 1728691) (lf 1925276))) (node (node (node (lf 10000375941) (lf 1597552) (lf 10000375941) (lf 10000375941)) (lf 12819226791) (lf 52232641372183) (lf 3178789)) (node (lf 1812127763) (lf 101717107859607) (lf 17248805081) (lf 3244363)) (node (lf 846763051944411276) (lf 565315) (lf 62129722662957) (lf 3449251)) (node (lf 6715398561535624495238) (lf 5436448837) (lf 1040507) (lf 14362001443))) (node (node (node (lf 11208302727) (lf 15772336214) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 14564384981) (lf 3195179)) (node (lf 5704425477) (lf 136351858458792) (lf 1603340847750594596) (lf 3424599)) (node (lf 1351843) (lf 46734412128261) (lf 69826438291535) (lf 3441023)) (node (lf 8560118009301034123428) (lf 6375989319) (lf 69827243532351) (lf 100066832859176))) (node (node (node (lf 335881) (lf 1925232) (lf 335881) (lf 335881)) (lf 12282388627) (lf 16846119067) (lf 3359031)) (node (lf 5838659591) (lf 4094124085) (lf 1612349146650951718) (lf 3424613)) (node (lf 99517413531813) (lf 56630687883271) (lf 1657386792662171696) (lf 1179755)) (node (lf 1532067) (lf 7583965263) (lf 17249067257) (lf 117659824472116)))) (node (node (node (node (lf 1089541) (lf 14228676692) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 1744981) (lf 3358995)) (node (lf 13892706439) (lf 34638307680295) (lf 1827031) (lf 3293509)) (node (lf 12550643867) (lf 17114325179) (lf 1925227) (lf 3441009)) (node (lf 56628540137479) (lf 12175328519692063703106) (lf 3080313) (lf 11274616867))) (node (node (node (lf 13221666949) (lf 17047249022) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 1540282755446259734) (lf 3162407)) (node (lf 10403094675) (lf 105015642742935) (lf 17248755921) (lf 3178833)) (node (lf 12819030159) (lf 1614019) (lf 7315693645) (lf 3187075)) (node (lf 1333091880732508196) (lf 1712333) (lf 8523833403) (lf 15435874339))) (node (node (node (lf 13355835527) (lf 126459138850916) (lf 13355835527) (lf 13355835527)) (lf 97318323159184) (lf 136354006221012) (lf 3326251)) (node (lf 99516339626131) (lf 94905178124558541550665754) (lf 1062977070778040516) (lf 3391835)) (node (lf 1351717) (lf 117111747289221) (lf 140203773452495) (lf 1278096)) (node (lf 8560118009301034107016) (lf 7449731087) (lf 1720444884831944766) (lf 117659019165736))) (node (node (node (lf 92368171745412) (lf 17047576702) (lf 92368171745412) (lf 92368171745412)) (lf 33538661720085) (lf 1745101) (lf 3506487)) (node (lf 12282159251) (lf 4094074925) (lf 128108608413863) (lf 3359079)) (node (lf 125906229469349) (lf 127007486173319) (lf 1007715) (lf 1277987)) (node (lf 3288703013) (lf 14027432081) (lf 3195139) (lf 15772057652))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087719478) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 6107619411) (lf 3326211)) (node (lf 112710479126669) (lf 101716973740197) (lf 1826911) (lf 3277119)) (node (lf 14429905047) (lf 1564735) (lf 1071984270166999206) (lf 3539303)) (node (lf 125906229436549) (lf 4765294601) (lf 679987) (lf 1278019))) (node (node (node (lf 4630683653) (lf 15435874371) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 14295916741) (lf 3473689)) (node (lf 936828446616682632) (lf 1396146124410372118) (lf 14967070935) (lf 3408201)) (node (lf 10537361557) (lf 1144019321196298414) (lf 1941739) (lf 3391859)) (node (lf 127005338443943) (lf 1695939) (lf 141303956054201) (lf 12215148598))) (node (node (node (lf 2617319431) (lf 15772319828) (lf 2617319431) (lf 2617319431)) (lf 62125695688745) (lf 118211661586583) (lf 3375401)) (node (lf 12013756563) (lf 855784546461073558) (lf 15504023779) (lf 3391829)) (node (lf 122058542596238) (lf 5704884293) (lf 130307833036972) (lf 3441021)) (node (lf 128104447402149) (lf 1941709) (lf 1144052309766652090) (lf 917539))) (node (node (node (lf 1122313) (lf 139653278580836) (lf 1122313) (lf 1122313)) (lf 3959873587) (lf 12765696389844703002650) (lf 3309875)) (node (lf 810733704834072708) (lf 16845889723) (lf 1892455) (lf 3342687)) (node (lf 55528088969221) (lf 1630279) (lf 1076488969238724782) (lf 12214992950)) (node (lf 1433773) (lf 14966972615) (lf 141304358887615) (lf 11275206696)))) (node (node (node (node (lf 1597573) (lf 126456051843126) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 14430150867) (lf 3482023)) (node (lf 9731956871) (lf 103915996881045) (lf 1576329145188302926) (lf 3440961)) (node (lf 1543675913) (lf 8523341879) (lf 136904835916005) (lf 3342701)) (node (lf 30239724216359) (lf 1477224662940811272) (lf 2056371) (lf 15302099044))) (node (node (node (lf 10000343173) (lf 1597547) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 972894631594852500) (lf 3277083)) (node (lf 936845489248239752) (lf 101717107957927) (lf 17114587351) (lf 3539273)) (node (lf 10537312397) (lf 499761) (lf 1941613) (lf 3375481)) (node (lf 127005875364007) (lf 1925339) (lf 140754200232120) (lf 1597603))) (node (node (node (lf 4765048839) (lf 125358687682646) (lf 4765048839) (lf 4765048839)) (lf 7583703085) (lf 972895731106496662) (lf 3506473)) (node (lf 3556941843) (lf 136901614280873) (lf 55531981545509) (lf 3539285)) (node (lf 319523) (lf 5704818693) (lf 62129856897071) (lf 3359103)) (node (lf 128105521225897) (lf 5436465223) (lf 25502367804) (lf 17046683683))) (node (node (node (lf 2751537157) (lf 136354877866086) (lf 2751537157) (lf 2751537157)) (lf 12550840499) (lf 1794203) (lf 3473717)) (node (lf 3691175955) (lf 1548349) (lf 1612349146651181126) (lf 3342691)) (node (lf 88255274414894044227608610) (lf 5839052807) (lf 62129856716849) (lf 14362476630)) (node (lf 1433763) (lf 16040714383) (lf 1153061709118423230) (lf 12080144436)))) (node (node (node (node (lf 1335443) (lf 136351656640566) (lf 1335443) (lf 1335443)) (lf 12684992653) (lf 14430134419) (lf 3383707)) (node (lf 13892722831) (lf 846776247694688404) (lf 1827035) (lf 3547567)) (node (lf 155037179535378) (lf 11732696719070832541742) (lf 128108541542568) (lf 3342703)) (node (lf 56627600613383) (lf 745549) (lf 137454121795762) (lf 1278064))) (node (node (node (lf 11074117765) (lf 16643981379) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 1540282755446358086) (lf 3227941)) (node (lf 3422740499) (lf 105015642841255) (lf 1777873) (lf 3293515)) (node (lf 10403111055) (lf 581699) (lf 7584194637) (lf 3473785)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 1007707) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 14362214486) (lf 13355786375) (lf 13355786375)) (lf 97318390276241) (lf 136903762043093) (lf 3244331)) (node (lf 5704687637) (lf 4228358203) (lf 1603336999258325028) (lf 3473751)) (node (lf 1368227) (lf 55531042021381) (lf 69826438291503) (lf 3473791)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 69826438225983) (lf 11274838056))) (node (node (node (lf 92918464454791) (lf 16643981419) (lf 92918464454791) (lf 92918464454791)) (lf 12550824083) (lf 1794261) (lf 3408183)) (node (lf 5838921751) (lf 4094074925) (lf 131407277777123) (lf 3457381)) (node (lf 95119098552453) (lf 98531217821735768159698950) (lf 13577312605488510795824) (lf 1179760)) (node (lf 1925307) (lf 7583965261) (lf 17249059064) (lf 125356405981236)))) (node (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 186922681647172) (lf 3277077)) (node (lf 13892968591) (lf 30239992635415) (lf 17114587343) (lf 3342661)) (node (lf 14698127515) (lf 12819292335) (lf 893035) (lf 3457393)) (node (lf 88858040197222780681601030) (lf 1695949) (lf 3080313) (lf 11275624488))) (node (node (node (lf 13221798021) (lf 117661971955796) (lf 13221798021) (lf 13221798021)) (lf 16040452239) (lf 122610110882003) (lf 3211559)) (node (lf 14161191059) (lf 855785096552530086) (lf 140752388292816) (lf 3211601)) (node (lf 14966841495) (lf 1630403) (lf 7315693613) (lf 3219847)) (node (lf 1333088032240467976) (lf 15906513101) (lf 8255135803) (lf 15436374118))) (node (node (node (lf 11208417415) (lf 15301697636) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 1794139) (lf 3178801)) (node (lf 117110136283283) (lf 12819341499) (lf 1062977070778040484) (lf 3211615)) (node (lf 29140078370853) (lf 125907840311429) (lf 140203773452463) (lf 1179683)) (node (lf 385069) (lf 100949364644900102929432590) (lf 1720444884026638398) (lf 125355600674856))) (node (node (node (lf 147339658756109) (lf 16643981424) (lf 147339658756109) (lf 147339658756109)) (lf 1387141674136125476) (lf 1745053) (lf 3522871)) (node (lf 14429642899) (lf 103916399665309) (lf 131407143526599) (lf 3408231)) (node (lf 125905424130181) (lf 127008023044231) (lf 1007699) (lf 1335452)) (node (lf 4094042157) (lf 1728595) (lf 3227907) (lf 12080513076))))) (node (node (node (node (node (lf 1106053) (lf 116560447045686) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 5839151123) (lf 3350935)) (node (lf 112711552868493) (lf 103916265447589) (lf 69825364451415) (lf 3350935)) (node (lf 118209782145159) (lf 4228341815) (lf 1044962122311188646) (lf 3178861)) (node (lf 6641602578041397330052) (lf 5436399625) (lf 1666398938913718322) (lf 1597596))) (node (node (node (lf 4630814725) (lf 15436636262) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 14295916693) (lf 3490073)) (node (lf 7674638247921714299016) (lf 1396149973036613654) (lf 17114587355) (lf 3424585)) (node (lf 10537361549) (lf 4228358193) (lf 1958123) (lf 3424627)) (node (lf 100616656707719) (lf 1794255) (lf 136904835801273) (lf 548899))) (node (node (node (lf 4764803079) (lf 14227996756) (lf 4764803079) (lf 4764803079)) (lf 7583703087) (lf 122609976533143) (lf 3408169)) (node (lf 14161240211) (lf 101717107974313) (lf 8634112179769926238370) (lf 3424597)) (node (lf 999903581216882830) (lf 6778626117) (lf 1957999) (lf 3473789)) (node (lf 101716705222823) (lf 1679501) (lf 8255283261) (lf 1335408))) (node (node (node (lf 2751537159) (lf 15435915366) (lf 2751537159) (lf 2751537159)) (lf 3691405331) (lf 1827035) (lf 3375413)) (node (lf 954848892909928580) (lf 12550824091) (lf 61029808365607) (lf 3514795)) (node (lf 55528894341157) (lf 5839118407) (lf 1144045712696787118) (lf 1179715)) (node (lf 1417379) (lf 16040714439) (lf 140204578824383) (lf 136350717116456)))) (node (node (node (node (lf 1204359) (lf 12214689846) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 14698586323) (lf 3514795)) (node (lf 96216999387271) (lf 846777897163571364) (lf 1576329145188270158) (lf 3473729)) (node (lf 188425) (lf 8523341871) (lf 128108608659625) (lf 3162479)) (node (lf 56628003282983) (lf 180324605132808) (lf 1859795) (lf 15436316774))) (node (node (node (lf 11074084997) (lf 1925315) (lf 11074084997) (lf 11074084997)) (lf 11879702671) (lf 1761367) (lf 3293467)) (node (lf 1543675923) (lf 105015777091751) (lf 17114587343) (lf 3162443)) (node (lf 12684861589) (lf 175926021685296) (lf 7584194661) (lf 3408249)) (node (lf 127005338427527) (lf 1053962173398220994) (lf 136904768684216) (lf 14227767331))) (node (node (node (lf 9597689991) (lf 126458199326806) (lf 9597689991) (lf 9597689991)) (lf 7583703081) (lf 999917878962077846) (lf 3522857)) (node (lf 5704425491) (lf 101717040857256) (lf 59930162274341) (lf 3359063)) (node (lf 417827) (lf 6778560517) (lf 69826572574799) (lf 3383707)) (node (lf 128105521160329) (lf 6376005711) (lf 25502253116) (lf 17046986878))) (node (node (node (lf 73733) (lf 139653412798566) (lf 73733) (lf 73733)) (lf 12148170899) (lf 16846151899) (lf 3506485)) (node (lf 5838659603) (lf 4094124085) (lf 1612349146651181094) (lf 3375461)) (node (lf 88255274378863047984037892) (lf 6912794631) (lf 62129722499121) (lf 15302000740)) (node (lf 1532079) (lf 8781650092566125265038) (lf 1153061708313116862) (lf 13087703092)))) (node (node (node (node (lf 1597587) (lf 139650191573046) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 14698569875) (lf 3178765)) (node (lf 113811198713999) (lf 846777897163456660) (lf 14967038159) (lf 3178821)) (node (lf 155037179789339) (lf 12819325111) (lf 136355080093864) (lf 3375473)) (node (lf 30239724199943) (lf 745551) (lf 2039929) (lf 16644276344))) (node (node (node (lf 13221601413) (lf 16644595832) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 1540282755446358038) (lf 3309861)) (node (lf 82814444134824463330082835) (lf 105015642841239) (lf 2105561) (lf 3342667)) (node (lf 12819062935) (lf 680003) (lf 7584194605) (lf 3506553)) (node (lf 1384489) (lf 7315497029) (lf 1007675) (lf 15301640227))) (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (lf 97318457409704) (lf 16711885015) (lf 3260715)) (node (lf 46732801122309) (lf 4094124083) (lf 1603340847750348836) (lf 3490135)) (node (lf 1466531) (lf 97926681115943859833552900) (lf 110620845065368920025317422) (lf 3506559)) (node (lf 8560118005452542083208) (lf 5302181903) (lf 1720444884832075870) (lf 13087604776))) (node (node (node (lf 92918464454789) (lf 16644923512) (lf 92918464454789) (lf 92918464454789)) (lf 6863008549520194945170) (lf 1794205) (lf 3424567)) (node (lf 47832446984211) (lf 499765) (lf 131407277777095) (lf 3506533)) (node (lf 125905692598437) (lf 127008023109831) (lf 1657386792661942320) (lf 16644178040)) (node (lf 1053944579064430754) (lf 1513271052884099148) (lf 3162371) (lf 126455917625396)))) (node (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 186922681647124) (lf 3326229)) (node (lf 927837190414786694) (lf 34638307581975) (lf 1827023) (lf 3211591)) (node (lf 102814874558611) (lf 140200551833775) (lf 909419) (lf 3482023)) (node (lf 88859811084653856798556166) (lf 1679555) (lf 3080313) (lf 12080021539))) (node (node (node (lf 7231862348606289805445) (lf 125358553464916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8781505959783715618958) (lf 119311441748119) (lf 3227943)) (node (lf 10403111059) (lf 855785096552530070) (lf 1859683) (lf 3342673)) (node (lf 122056126677134) (lf 1728707) (lf 110016382146554406048989228) (lf 3375485)) (node (lf 1333091880732508168) (lf 1679557) (lf 17114816731) (lf 1925155))) (node (node (node (lf 13355901063) (lf 15772450916) (lf 13355901063) (lf 13355901063)) (lf 3691421747) (lf 6376087635) (lf 3244337)) (node (lf 99516339626117) (lf 16845873339) (lf 1044961022799544484) (lf 3277151)) (node (lf 55528357437477) (lf 125908377182341) (lf 131407143362735) (lf 1335440)) (node (lf 483373) (lf 14027448519) (lf 141304358985967) (lf 126455112319016))) (node (node (node (lf 86321394720901) (lf 17046683760) (lf 86321394720901) (lf 86321394720901)) (lf 1387141674136125460) (lf 1679517) (lf 3359035)) (node (lf 118209782145171) (lf 103915996946589) (lf 127008828350631) (lf 3424615)) (node (lf 99517413499013) (lf 963883583311200390) (lf 1007667) (lf 11275567144)) (node (lf 7315267629) (lf 5839167571) (lf 3252619) (lf 136351522422836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa5a441c36b0869 0x221606f817f05fe 0xa5a443c26b057d 0x176a444c0df02f2) (w 0xffc21b488b8b66 0x83c1088132911b 0x17242be841c911f 0x18343a286c91123)) (q (w 0x135c37986f50c16 0xfba306c52f0696 0x8c424f814500be 0x1d0c3784893845a) (w 0x9fa44bc719112b 0x112244cc25f01aa 0x1d3c367489b8952 0xa9244fc6a3113b))) (q (q (w 0x19ca450c4f10b06 0x1d0c3a048a38e9e 0xc4c0c682a0914b 0x18cc32a816f03c6) (w 0x17dc2fe85f90bfe 0x8f404f48a7800a 0x22ae2c885049153 0x17a2456c5490bb1)) (q (w 0x15fc15148af8b16 0x183c3a9867b0bb6 0x22c636986d70c16 0x22ce24f8495075d) (w 0xa8a45ac585086d 0xffc20f48b784be 0x22ee3a7874c9173 0x36c09948bd8e7e)))) (q (q (q (w 0x229438c48bf8232 0x230e2b885c91183 0x1cb2462c4c109d9 0x231e2ce874d0e9e) (w 0x2326367874f0d85 0x1ac2465c7430d15 0x1c8c2c348cd8e7a 0x1ccc33547238c2a)) (q (w 0x1c0438f86d4919f 0x234e451866691a3 0xafa46ac3210585 0x1d0c36248d78642) (w 0x182c398859c91b3 0x232e465866891b7 0x112a46ec7330d8d 0x15f42eb48df8936))) (q (q (w 0x7da471c43511c3 0x54c0b9817b10be 0x239e18685da91cb 0x1a22474c1ab00c5) (w 0x1d3c39f48eb8e9e 0x23be0b981f691db 0x1c5a478c25f0501 0x23d637d88f38e9e)) (q (w 0x1ad247bc8970af1 0x78c1cd86590dc6 0x23ee0d382c091f3 0x238a47ec26f0521) (w 0xa5a1ebc3d707b6 0x181c32d43db82e6 0x1d0c397465b83c6 0x23fe2ce88e38cd2))))) (q (q (q (q (w 0x81c0fb490191e2 0x24163a186689207 0x20de3e588370031 0xa0436586e70cdd) (w 0x1c7c36449078842 0x135421089098dea 0x243618c81f69217 0x1b2a475c8eb0e99)) (q (w 0xb342d5490f8dce 0x244e39987309223 0x1cba48ac59b0d1a 0x126c227491791b2) (w 0x246e3a786fa9233 0x164c160491d8dde 0x24862c28420923f 0x1d3232cc65903c5))) (q (q (w 0x248e2bb88f391e6 0xeba492c8f30bb1 0x12f41f28467077e 0x233e467874488cf) (w 0x1ccc3a2492784fe 0x24ae46785cc9253 0x11ac2ca492d8506 0x11bc2f085c4925f)) (q (w 0x1cfa2f0c1f103de 0xc3415049319146 0x19a43a186469267 0x93c13e81bb126b) (w 0xf042a2493782c6 0x24ee2e185949273 0x1c4249ec6130e95 0x155c388c39b119a)))) (q (q (q (w 0x1b4e39986d2927f 0x250e21a89418ea6 0x172a4a2c7330d4d 0x19da49ec67d127a) (w 0x17f233bc7530e66 0x1432a89478e56 0x137c10985449293 0x84c0ed494b89b6)) (q (w 0x19224a6c545041a 0x251c359494f8e66 0x17324a3c39b000a 0xa4a4a8c6090e82) (w 0xd7c4a548ef91de 0x255612f827c92a7 0xa4a4abc57b09a5 0x1d0c352495984d6))) (q (q (w 0x160c150495b8d8a 0x257e12f82a092bb 0xc924b0c16309a9 0x258e0a2813f05c6) (w 0x322302c6070c09 0x83449c460784de 0x5ec26e81db09be 0x16141504939859a)) (q (w 0x259e2c084d092cb 0x182436286f1083a 0xc5c10781f68de3 0x9ac44382930522) (w 0x25ae138859492d3 0x1b5a4b6c89d0e7d 0x25c633d896f8dce 0x6447ec0db11f9)))))) (q (q (q (q (q (w 0x58c0dd49739112 0x25de13881f692eb 0x257a4bcc5b30b91 0x1cfc2e6497b861a) (w 0x25fe17b889892fb 0x1b2c30789818cde 0x261617b827e9307 0x261e405852f1025)) (q (w 0xa9a4c4c3ff0869 0xc842f5498b81ea 0x17bc22085a8931b 0x263e1f2837e8883) (w 0x71e11581c70365 0x7da4c8c98f0bdd 0x93c0df49938b82 0x265e4b882a4932b))) (q (q (w 0x172a4ccc6130d59 0x267617b899b8a6e 0x19344cfc6e70d55 0x268e2b585ca9343) (w 0x112a314c6130c51 0x1cc1c849a5894a 0x26a61a58422934f 0x1d124d5c34b0839)) (q (w 0x172421189ad91ba 0x137426f852d0686 0x17342be841e935f 0x182c30787450d96) (w 0x12307c66b0cde 0x107a2fec5ff0bfa 0x1d142c2860b0d8e 0x17fe30785cd04fe)))) (q (q (q (w 0x1b141408585083d 0xbdc2ff460b8cd2 0x1b1e08d81408bff 0x24ea4d8c2ed0b99) (w 0x1cc1c7493b8826 0x26d61a587f49367 0x1c522ffc0d50bfd 0xd2c40549b78cb6)) (q (w 0x26ee1db85c89373 0x5540d68977057d 0x26fe06a87ea937b 0xa3a4e0c0cb0845) (w 0x184c32749c384d6 0x19f6309867c938b 0x23c24e3c1a503ed 0x184c33849c981aa))) (q (q (w 0x19c64a481e28c27 0x270a4a4c52d0b91 0xb244ac49cb8302 0x182e06a860a939b) (w 0x56c4e7c34309bd 0x1b14305842313a3 0x183c13f460b81aa 0x17fc17b80d50afe)) (q (w 0x78a4e9c7d10c1f 0x26b420f46558caa 0x15f42e449d58b92 0x15ec26849d7883e) (w 0x1ace359839a93b3 0x276e17f82fd03ed 0x14ac2c682df11dd 0x10742be85cc91df))))) (q (q (q (q (w 0x277630486c50e82 0x188a38ec71f0e39 0x1a924efc6690e86 0x93c4ba49e1912a) (w 0x279644a864693c7 0x1ea4f3c0390521 0x83c14849e9805e 0x27b606a828093d7)) (q (w 0x1e02354c71f0d51 0x31413b49ef81aa 0x9de4ad8420818b 0x1d34499857f11cd) (w 0x270a30ac6150ce6 0x46c17549f18592 0x27d6039876093e7 0x10824fbc2c9110d))) (q (q (w 0x27ee26f89f98686 0x24cc4fec57f0bb5 0x280646c862293ff 0x17de2fc85f70009) (w 0x25ca2fcc0730379 0x30c2ca4973859a 0x281644e86669407 0x10e2503c71f0c95)) (q (w 0x3d412f8997932e 0x282e19085f09413 0x264a506c61313d9 0x26c414849938a56) (w 0x52c0a789ec941f 0x284608e83ae93db 0xa9a0e3c155038d 0xcf41bf4a13860a)))) (q (q (q (w 0x155c18489b6942b 0x26de2eb85db0452 0xa9250bc9df0501 0x16141524a1984be) (w 0xd7c26f4a1b8872 0x19cc3678a1a943b 0x85c16f8302943f 0x6944ed89729443)) (q (w 0x1d042e4497382aa 0xbdc2e54a238c12 0x289e0b181bc944b 0x1732514c0830151) (w 0x1d0413f8a2b8afe 0x18aa304c6090cd2 0x137c432462b8e76 0x28b607581448e83))) (q (q (w 0x28be20882730b29 0x1cc4d989a1144d 0x28ce18d85f09463 0xeba51ac57f04fd) (w 0x1d3c3224a378826 0x4fa339c6731473 0x14bc2e440bb8176 0x28f6206844a9477)) (q (w 0xba617482e70b29 0x111e19e8447131d 0x23361cd88cd0db9 0x17040d983190be1) (w 0x28ca18cc15503de 0x8d404f498f8b82 0x25c64b88438813f 0x1c7c3a342a98552))))))) (q (q (q (q (q (q (w 0x278c2bf864b0b96 0x192e29782f7126e 0x106249bc20f0605 0x23cc2b949e38186) (w 0x16cc4734a338bae 0x11062208990947f 0xcf40aa81b30466 0xffc504499180c2)) (q (w 0x1dac2ff87629413 0xdfc1ef83e90156 0x16c42d4833d08b2 0x234c13f45ff80c2) (w 0x290e25085e89483 0x264448881c90bfe 0x18428084fb038e 0x249e49385ca8bff))) (q (q (w 0x17fc4c8c4570b51 0xabc22045ff89f6 0x13ec030833d0bfe 0x110627d85ab0a02) (w 0x116442c8a091095 0xd942d485ff88ae 0x21fc32289949413 0x216407a8a1f0e9e)) (q (w 0x1fa42d4807308ae 0xd9450488011222 0x13ec220818b102e 0x282616485aa9223) (w 0x29250fc34b1461 0x182a518c031006e 0x93c0df86470e86 0x1cc50f886510fe)))) (q (q (q (w 0x20042d484591096 0x24440d487e91412 0x13ec1b2818b0882 0xe744a5444189fe) (w 0x115c1c7837f0686 0x2842305c33d06ca 0x22cc0a2814107d2 0xacc23f8911867a)) (q (w 0x1e6430585af059e 0x1a34355832f060a 0x192432687330dce 0x21ec0308073037e) (w 0x219412782f704f2 0x62c43f87e90c96 0x2192324c4ff09f6 0x192e296852f09ba))) (q (q (w 0x212c508c47d0f31 0x205c17b8899143f 0x112a522c6490352 0x21644598377146e) (w 0x19d415280eb01ea 0x62c52286690e86 0x205c12f887b067a 0x1d02459c6490352)) (q (w 0x35421083430696 0x126c225840d1096 0x172c2be82a501d6 0x1b9c33a87450d96) (w 0xdfc32587430e66 0x70c334866b0cde 0x22cc2d78a45073a 0x6a440b825f0bfe))))) (q (q (q (q (w 0xcf41b2818b0c92 0x21fc27f84fb00c2 0xf0426e437f85ee 0xe3a324c4df0bff) (w 0x1cc1a581bf1342 0x212a334c3650c97 0x62c3cc866908fa 0x16bc16687e9049e)) (q (w 0x21fc1bf880109f6 0x2a4042894a8cd3 0xe3c1f883430ef2 0x193437386ab0722) (w 0x93c43d8073037e 0x21941b2879910fe 0x6cc3f482350cd2 0x16bc16481c7059a))) (q (q (w 0x13fc03081550316 0x19a627d837f1002 0x219432789990c15 0x93c039864b037e) (w 0x212c43f887b06ca 0x25cc3cc460b88b2 0x2004334860b0fd2 0x18419e818b06fe)) (q (w 0xdfe43d84ff09f6 0x173c27fc9ad0839 0x1034216460b8696 0x11042f9837e8c97) (w 0x11063a786ee86ff 0xa04327c58309a5 0x19ae03981be8cd3 0x1652355c9250ae5)))) (q (q (q (w 0xeb4294882f13c6 0x160427646cb8a56 0x11642d647418872 0x22ce22b85ac905f) (w 0x50a492c59109c1 0x15242eb4973813a 0x1d36220874c9333 0x1d4a491c9230bad)) (q (w 0x131428349a18e66 0x7da51bc50d13c7 0x256c1c94a458aba 0x292649486f2948f) (w 0xc0a525c4d70b96 0xe406f89c305ba 0x293e24b8448949b 0x279e13589e713e1))) (q (q (w 0x294620984910891 0x107a529ca390d9d 0x17b252ac88d1192 0xd0c2704a578942) (w 0x23b647686fa94b3 0x130429784ef0b96 0x2976468843894b7 0x6241474a5f89e6)) (q (w 0x1bf2530c1e904da 0x23b42764a638e86 0x17c03082c091db 0x299e0ad829694cb) (w 0xe3a534c3e70acd 0x155447c49e193c2 0x16042784a6b8aa6 0x15cc47a84ec94db)))))) (q (q (q (q (q (w 0x29be44f838e91eb 0x16ba538c4c50a09 0x1ccc38d4a7388ae 0x29de37f857314eb) (w 0x247c15f82330369 0x1c5c2bb4a798b26 0x11b6236812094f7 0x296a53bca7709dd)) (q (w 0x10e253ec5b30a92 0xffc1b588b91192 0x15242978a7694ff 0x225c2b94a818982) (w 0x1b9c38184f09507 0x13b236bc6d70b06 0x1b5c1544a858af6 0x1ccc37942a98872))) (q (q (w 0x1bce48484d08daf 0x248a4d0c9a10dfd 0x1c7c38049238b66 0x1b1653186c48e03) (w 0x298e1ff89b50841 0x1bea543c49b0979 0x14bc2e546fb9472 0x2a261b2850a9473)) (q (w 0x2a2e1a5852f1495 0x2a360c580eb0581 0x16ba37ac71f0de9 0xb7449b471f8a1a) (w 0x1a9a49bc2930522 0xd9428346a794ea 0x6b415e4a8f8316 0x24a649487309523)))) (q (q (q (w 0x16cc549c5990b9a 0x29b65368438952b 0x13c254bc89d0e59 0x2a5c21b4a9986ca) (w 0x222a54dc3ff0b32 0x114c51e4a9d918e 0xb40178296947b 0x299e0658a66953f)) (q (w 0x245e2cc8917083d 0x8cc15d805d0365 0x211c2a488409543 0x21041ff884e9547) (w 0x2a9e1b58854954b 0x10e426a84410d9d 0x1106260836b0696 0x141a367c22d1205))) (q (q (w 0x23042bc490380aa 0x26b42e44aa98b92 0x16441474aab883a 0x2abe2c88292955b) (w 0x2aa2302c6050009 0x12642274aa98b66 0x2ace10684e09563 0xb0255ac0530581)) (q (w 0xdac2794ab78362 0x2aee04981449573 0xc0a486c31f1219 0x6141494abd83de) (w 0x2b061f884bc957f 0xb02561c2370579 0x2b1613588870466 0xa4a563c4c109dd))))) (q (q (q (q (w 0x29d439849eb93d6 0x29d624c844a8e63 0x2b260c583050585 0x17c2565c5490ae5) (w 0x93c3ba4acd8a8e 0x1a4e34a8692959f 0xc7416182350289 0x2b4e486888695a3)) (q (w 0x2b561b584c109e1 0x25a256bc20704ad 0x16cc2e64969958a 0x15241b58a5e95b3) (w 0x14c02c80a295b7 0x2b7e10880a695bb 0x3c570c00701cd 0x2b9602e82bc95c7))) (q (q (w 0x1bfa573c9a10bb9 0x131428146ff8e66 0x29561ff8a5495d3 0x1762545c5b31515) (w 0xc142f64aeb8b66 0x2bb62bf85b10546 0x17b2577c58909c1 0x2bc64c981f70636)) (q (w 0xd601a82110311 0x27a454c3ed1151 0x554550409f80b2 0xd60a980349543) (w 0x15922e2c52b0b89 0x149c2b145658a4e 0xe0619e83808ac7 0x1062263c341098d)))) (q (q (q (w 0xcec1b04419867e 0xd8e19d836286c3 0x6d20d9c1550365 0x149c2b341b582aa) (w 0x150e29285428acf 0x6222a2c5250a89 0x54c0c3418982a6 0x31617380c4830f)) (q (w 0x29a2173c1530d9d 0x147429f46cf8a4e 0x6760a6819c8a7f 0x67a0d0c14d0341) (w 0x53c134419f829a 0x102e19b840a84d3 0xdd21abc33306ad 0x52c0b54375866a))) (q (q (w 0x156628f855882d7 0x130a2abc51f0aad 0x52c0b744c38a42 0x5c60a5817082df) (w 0x279a0b6c14b02d9 0xcec23349e78592 0x2536292894c88cf 0xf5a530c1f314c1)) (q (w 0x147c53543d78912 0x224e117889294d3 0x12453c14b114d 0x17ec00246038c06) (w 0x1630080048bf7 0x2da014c6110051 0x19440f140b78c36 0x184632981e28c03)))))))) (q (q (q (q (q (q (q (w 0x9a20f1c65703c5 0x1994134461b8cc6 0x194633f82da84d3 0xb6a329c68105b5) (w 0x1abc1cd42db8d06 0x198e358839a8caf 0xe6a332c6b50735 0x1ae41ee439b8d6e)) (q (w 0x102e360840a87bb 0x130a232c6db08c9 0x1bac261467f8dda 0x130e37484c28d03) (w 0x161a341c7250b0d 0x1ca42c346af8e4e 0x2de3a780b68b0f 0xf72328c74f0ca1))) (q (q (w 0x1d0c32943dd8e9e 0x11963a184648ca7 0x1aba341c7430d05 0x1b9c31346af8e66) (w 0xa634a80288c4f 0x1c3a31dc73b0c75 0x1cec30046958e76 0x195e39d86568c03)) (q (w 0x17ea261c73b0985 0x1cf430845fb8e7a 0x198e39e86628c23 0x18fa31ac72b0c69) (w 0x1cac34c463f8e56 0x186e395861a8d33 0x78a002c7130009 0x1b8c30c41e38e26)))) (q (q (q (w 0x18be371862e8c33 0x1b8234dc6e30d35 0x1b8c30146b18dc6 0x199637186648c07) (w 0x18c231cc6870c71 0x1a1c32146318d0e 0x187e343861e8c87 0x621d2c3a50031)) (q (w 0xcec00c433f867e 0x1a1e3d480188677 0x6235ac82d0031 0xcf400c43318662) (w 0xd061a08018867b 0x621cfc39f0031 0x1f5c00c43ab8756 0x1ae641180188d6f))) (q (q (w 0x62360c81b0031 0x20cc00c46db9076 0x1b8e40f80188dc3 0x62373c8050031) (w 0x1fbc00c46e9904e 0x1bb63b480188dd7 0xeba00cc7870031 0x1eb41d74017802e)) (q (w 0x3600683ae8e1f 0x1c3a009c013075d 0x56426343af8f86 0x3160ab80c4898f) (w 0x1ad2343c1490d0d 0x1eac19846b58f82 0xd060ac83408663 0x1a0233fc1510cfd))))) (q (q (q (q (w 0x544261468182a2 0x1ade3ce86b68987 0x1b0235cc7b90d71 0x1f3c36d46c18f62) (w 0x1b863e386e08db7 0x1b9a371c7b50dc5 0x1ef437446e78f4a 0x1bae3d086ea8dd3)) (q (w 0x62376c75f0dd9 0x26f416140198efa 0x1c4e28989388e1f 0x19c2334c1630cd1) (w 0x584392c26304c2 0x622393c28304fe 0x1ca614989eb005e 0x340098017106d))) (q (q (w 0x2254269472b90ee 0x1b5c327827c8e67 0x172c3a587450c26 0x141a327c1630a5e) (w 0x19f4151473b8352 0xaf23a1c7590e7b 0x1274009474f926e 0xc0c148475f8926)) (q (w 0x1da62c685c113d6 0x1e1e2cd88e304fd 0x9bc14947a984be 0xdac3fb47ad82f6) (w 0x101c1b685fc8f87 0x1fda3ebc4370876 0x21923f7c7fd0a92 0x5e414948058696)))) (q (q (q (w 0x207e17b87809037 0x208e48f81a7067d 0x1412413c8b11119 0x1bd4269482d8352) (w 0x193c13e857b0cda 0x193c2bf852f02c6 0x20ce2dd88e68c9f 0x2b241dc25d0545)) (q (w 0x8e405148e387e2 0xe41474239845a 0x26f6530826d1273 0x2294269857b0b91) (w 0x10044a34a61912a 0x56c26a49478806 0x10740658581052e 0x29ae46c88950846))) (q (q (w 0x241446c892104fd 0x2bce22a85ac9243 0x2bd60c781950ce1 0xa4257bc18b0375) (w 0x17f24dec26d137a 0x36c3604af981da 0x2ce059811495f7 0x2b1a57ec58b0899)) (q (w 0x9b44f94aff8326 0x2c0e13286709603 0x2c1628e851f0ae5 0x2c1e0a6814b0375) (w 0x9bc20a80fd0191 0xa8a584c0db0232 0x20ec14a4b0b8216 0x2c3e065810b161b)))))) (q (q (q (q (q (w 0x3b4588c2670545 0x2c5650387349627 0x1cc42d04b178b42 0x236406584208e63) (w 0x2c6e2c282a29633 0x17c258ec5470aed 0x2340a24b1f895a 0x1876002861c9643)) (q (w 0x112a591c2070311 0x64c2784b25820a 0x2ca62a484ec964f 0x1fc0564b2b8982) (w 0x2cbe2bf82a0965b 0x2cc6039834b0725 0x1b6a599c1910549 0x2cd643d800d0026))) (q (q (w 0x28a590c1031641 0x1eda59bc08d0106 0x2ce60a5815109a6 0x44a57cc0f115f1) (w 0x14bc2684b3b81b2 0xccc19c8821167b 0x147429185ca967f 0x2d0e2d98a389683)) (q (w 0x42c20f4b45907e 0x2d2629185c8968f 0x18da5a5c5b70b99 0x6fa5a6c1710c06) (w 0x40c41b4b4f831a 0x88c2ec4b5181fa 0xccc20e4b538442 0x9ac1684b55866e)))) (q (q (q (w 0x2d6614b8b57852a 0x88410f8b2f16a5 0x1976300865c96b7 0x1aea5aec02509ad) (w 0x14842694b5f8cae 0x2d2628e8b4896c3 0x2d8e0a6814b0379 0x2d9629d83510de1)) (q (w 0x2d8a5b3c2f11695 0x27642e44b6980e6 0x3625b5c53b0766 0x12c27840d98c3a) (w 0x2db637a87348c3b 0x2dbe1e983d909d9 0x197a30ec0490c39 0x160c151465f8bfa))) (q (q (w 0x2dce26084d096e3 0x175a5aec16516b9 0x176a5bac5230a3e 0x13425bbc3090b76) (w 0x14745b04b798b06 0x2dee4ec85ca96c3 0xa525bec03d0675 0x8c0de4b7f8196)) (q (w 0x5c00986b89703 0x1b40e04b83801a 0x267c39b4b8582ca 0x2e262d08393170f) (w 0x2df258bcb170381 0x4141624b7d82a6 0xd94242844e9717 0x147429084d0971b))))) (q (q (q (q (w 0x2e462dd85d8971f 0x2e4e2cf87010e69 0x2e561d983b51121 0x11425cbc7150aad) (w 0xbe43384aa19542 0x90c12486588ce3 0x3400986e28487 0xc525ccc853002e)) (q (w 0x16242f843158d0a 0x2e6e4528ad88d0b 0x6fa5cec4010839 0xd3c1c74b9f8df6) (w 0x2e8e4f281bc9743 0x113a5d2ca4909a1 0x2a25d3c0eb06ca 0xb7c4de4ba980fe))) (q (q (w 0x10b41df8362937b 0x2eb600480dd1757 0x292a5d7c343071d 0x292e0af82f90a7a) (w 0xefc5d8c00d06c5 0x19f43824bb3885a 0x2d8c4f284d4976b 0x2cd25dbc14b02a2)) (q (w 0x26ca59ac87b002e 0x27fa5dcc6c90d52 0x41446b49ff9176 0x17c25dec26b1777) (w 0x54c1474bbf87ce 0x16341494bc182ae 0x3ac1b284509787 0x2f1e2c98290978b)))) (q (q (q (w 0x2f2607080e30031 0x4ca5e5c89509a1 0x1b825e6c295006a 0x2f3e43980170026) (w 0x2f4634488a30545 0x2f225e9c0dd0679 0x11e41d74bc981ba 0x6ca5eac019067a)) (q (w 0x2f5e2838503046e 0xa42263c529098d 0x8ec2b249399272 0x2f6e06f829497b3) (w 0x15ca5eec46b0b89 0x1c742698ac70372 0x2f8620a833e97bf 0x175a41dc67d1075))) (q (q (w 0x2c742f74be38b66 0x2f9604980a8963b 0xa425f3c31d1521 0x28a5f4c0e113b6) (w 0x49c0524beb811a 0x2fbe1f0856697db 0xa525f8c6a106e9 0x14ec2684bf381c2)) (q (w 0x2d5440c4bf5868e 0xe2c034837497ef 0x243c20e4bf98726 0x19741284bfb8dee) (w 0xc2c0cc82a08cbb 0x2be40cd82a497fb 0x2ffe32c86550c06 0x2a2600c15b0525))))))) (q (q (q (q (q (q (w 0xaf2015c0ab0056 0x128c2244c038346 0x301e101816a980b 0x108a604c72f0b39) (w 0x15f45494c0b81a6 0x303e1bf8504981b 0xe02608c5d10a06 0x305627b8c1387ce)) (q (w 0x11d405c800d0679 0x305e02f842d08f6 0x1062223c05f088d 0x3ac1614c198186) (w 0x15242d988c29837 0x15242d98a329187 0x30762f985ac9467 0xcc1e3812d0115))) (q (q (w 0xce05280ab0416 0xf1e29785b30d55 0x15c2355c3ff122d 0x30542f44c1f8e3a) (w 0x308e1a5838e9843 0x240a612c52d09c5 0x2e942e7490380a6 0x1592613c2f70a5e)) (q (w 0x13b2614c3e709ee 0x1772615c54b06d2 0x27ac0c44c2d8a92 0x14bc55441898526) (w 0x30c63968598985f 0x30ce28684c509b5 0x1ada561c23b1585 0x1ada61ac0fb0202)))) (q (q (q (w 0x6c451b4c3781b6 0x9ac57289f69873 0x30ee02e81b495cb 0xf7261ec50d0b55) (w 0x22742a7836707ae 0x234427643d79176 0x2cf261fc43b07bb 0x23442784b3d8982)) (q (w 0x23ce47985709883 0x17bc2f68ac31325 0xd2c4854c43921a 0x246c3a04c458982) (w 0x1a8c1c84741913a 0x31264d085d8988f 0x272a625c6f30841 0xffc56d49cb85fe))) (q (q (w 0x313606f8abe95b7 0x2462627c1010581 0x9ac5328457020e 0x31464b384209233) (w 0x30da629c4c109a5 0x231c2ec4c3781be 0x66458148c78b66 0x2c0e15382a31626)) (q (w 0xa8262ac45f083d 0x10e262bc14d029e 0x2a5c2ce4c5981ea 0x2db65b6859898b7) (w 0x31762a3830515d5 0x317e2ce88a30e59 0x13142ca4c618546 0x319612f827e98c7))))) (q (q (q (q (w 0x1072633c2f70c9d 0x9bc5be4c6991b2 0xe3a635c2970522 0x1762636c333066a) (w 0x1cfc19789a39346 0x1a0c391868b0ea2 0xce419b825f05ee 0x1072637c30d0b66)) (q (w 0x249414a4c7191ba 0x31ce4d88294924b 0x31d62ce8bcb0e5d 0x167262dcc5b0871) (w 0xcd421c4c77970e 0x2e1c1c74c79866e 0x12742f74b878b3a 0x5c006833098f7))) (q (q (w 0x1674634872e98fb 0x1cc63b8c6c98ff 0x31de25085ee98db 0xa8a640c89d18b1) (w 0x114c2164c83860a 0x2e4e5c984ec990b 0x112a643c3f90979 0x2f2c3684c8988aa)) (q (w 0x322e3a684d09797 0x10b246fc45711bd 0x1bd426a4c8d877e 0xddc44d4c8f8cda) (w 0x324e2548c889923 0x13b264ac54709d9 0xcd42a488ad1342 0x267c4d94c978672)))) (q (q (q (w 0x23645fb4c998e06 0x116440e8c590da2 0x326e19b833508ae 0x16a264ec30d0bb1) (w 0x1d1c2e44c9f8a1a 0x20842978b3f0dea 0x32862f985a8967f 0x112a5cfc073173d)) (q (w 0x12b4651c44900be 0x40c1bc844e994b 0x103422a8ca2994f 0x6bc1f585669953) (w 0x1142655c5070a06 0x32ac2274cad8206 0x141c02e84571562 0xd8426f4cab86fa))) (q (q (w 0x32c61fc8766995f 0x225e26888970ae1 0x3162659c5b3167d 0x1cc44fc38f113e) (w 0xcdc19a82cd0faa 0x1c7c59f4cb58666 0xc341514cb5996a 0xa9265cc25f196f)) (q (w 0x2f642f64cbb81ea 0x19f44994cbd8bd2 0x3182660c705197f 0x9742ca4c618afe) (w 0x331644980aa9987 0x31e2663c58b1945 0x2fda54bc59d152e 0x167439788d908fa)))))) (q (q (q (q (q (w 0x4c63e4bf78f0a 0x8642a24c799056 0x332626284de98fb 0x31e2665c30d065d) (w 0x20c2666c49f092a 0x333e2f9883918de 0x7024cdc2f91335 0x11fc3c24cd182e2)) (q (w 0x335607a8cb899a7 0x12f266bc4a10979 0x1512666ccd3199a 0x325c4184cd9842e) (w 0x143459f4c978b66 0x20c42d98cb4967f 0x1fb41868c97104a 0x200c2f98839199e))) (q (q (w 0x32d65fb8835199a 0x31e466dc4770f09 0x20746558bd706ee 0xb3465984c5196a) (w 0x325c4128b3f0b5e 0x20c43f685b3061a 0x33342f98ccf1072 0x2fdc41a880319a6)) (q (w 0x20e62098ca2904b 0x209466d8cb118f1 0x31e628885ae967f 0x1d9a64bc9450d19) (w 0x1d9e4128b3f07f6 0x20d43b38c9b1005 0x93c2bb476797ee 0x209617b85ce9007)))) (q (q (q (w 0xa8a59fc2f704f9 0x28040894bf781d6 0x20a43d3865c9937 0x1e9e1c084488cbb) (w 0x2692414c1ab03ad 0x104c22549a58826 0x32ce0d481d69963 0x164c65ac3210589)) (q (w 0x333e0308380999b 0x17a2669c1a90581 0xcd45944cdb8932 0xb1c1484b298672) (w 0xb1c0bd895899bb 0x338645a82a499bf 0x4c00680170d81 0xc6c5804ce3908a))) (q (q (w 0x112c1be8be09603 0x2344744be1889e 0x8c42b348e986fa 0x316e1ff8c5a99cb) (w 0x61a673c4590b51 0x89c0ce4ce9807a 0x1cea675c4ed09e2 0x14bc63a4ced898a)) (q (w 0x33be29a85c898eb 0x33c620880dd0c0d 0x48205dc0b90175 0x22d415142e385c6) (w 0x33ce44e88a301ea 0x2f3e439800d179d 0x74267ac67d0d99 0x9fa67bc039005a))))) (q (q (q (q (w 0x104c60247258e4a 0x5d412a81d4980b 0x15042704cf980ee 0x2f3c0c1835d19f7) (w 0x2f3e3e385bf1326 0x5ba676c50f19d9 0x180c31a80f91666 0x1592599c6590caa)) (q (w 0x10e267ec23d07da 0x19f444e82a5009a 0x33fe07c87390e5a 0x34064998673160d) (w 0x19f43e685b30b0d 0x53407a82a50be6 0x340e1ff8151029e 0x2cfa682c34b09a9))) (q (q (w 0x340259fc14b029e 0x29f43e24d01849e 0xffc2204d078f9a 0x2d8e5038b628883) (w 0x1dea684c1010d0d 0x15243dd4d0b81b6 0x40406f86869a1b 0x33da687c0b90ef6)) (q (w 0x17cc6834d118412 0x1bec2774d07829a 0x337c3cd824f0cd6 0x53468385490f6e) (w 0x9ac14882ed02a2 0x1f142f987cd0592 0xffc34186469a0f 0x93c3d787b30cd6)))) (q (q (q (w 0x1c7c3cd845908ae 0x5440a7814d19be 0x17cc3e685b30f8a 0x341e1648d070f76) (w 0x14bc51c8a491671 0x1f142d98d070f6e 0xa4417685f30f9a 0x2eda683c2c904d6)) (q (w 0x1e6c3db80730696 0x13c25dbc5110a1a 0x2edc3dd836b14ba 0x20bc3d987af07fe) (w 0x5346838a091166 0x3ac68782c902a2 0x5244ed877a94bb 0xb245628bb78f7e))) (q (q (w 0x84456e4d0794ba 0x36c0fb82e70d0e 0x5243bd875d062e 0x279c14782c10f7e) (w 0x2b141358d070522 0x1d7652e89f70592 0x5440a6836b09e1 0x2b7629784d294bb)) (q (w 0x14bc58389e51671 0x14343cd87b7049e 0x15242774b078a22 0x1e6c28787c50f76) (w 0x27140a8814d16d2 0x341e396891b0e72 0x23ea40dc0e31035 0x14bc3e248fb820e))))))))) (q (q (q (q (q (q (q (q (w 0x225459cc7b71672 0x1f242cc872f1a0e 0x243415e4d078eba 0x52414989eb038a) (w 0x343e163826b0f7e 0x37434381a7189d 0x1f3413582c71a1e 0x27145b44d139a0e)) (q (w 0x1e6c68ac59b0e72 0x1d743e48d131a2f 0x343c68b4d138f5e 0x1f243d78d1301c6) (w 0x343e68387cd0eba 0x1d743e482c71a2d 0x5440a58d049a27 0x29745dd87b29a33))) (q (q (w 0x34643db850f0f76 0x1cbc39688951236 0x341c3e6826b0b42 0x343c3ae87c91a26) (w 0x341e3ae87c91a2e 0x1d763ae8d150f91 0x24e2687c91b14b9 0x76c18b81f70412)) (q (w 0x342c3438179005a 0xb045628887034e 0x341c13587bf0292 0xb40eb4d0b858e) (w 0x341c15d8d0902f2 0x1dea683c0b9058e 0xaf402e868701be 0x9ac68580b91a0e)))) (q (q (q (w 0x3ec6844687858e 0x2edc0d1831d0586 0x9ac148829302f2 0x29c2343c687058e) (w 0x29743dd477b835a 0x2386470843694e3 0x1a1e343875d0f35 0x1d763e28d010f99)) (q (w 0xd825dbc18506c1 0x2d8c33c4d01801a 0x6dc1684b6380e6 0x53c0a689329a0f) (w 0x23a603a88e89a13 0x13ba685c3b70715 0x252426e4ae795ce 0x2c1e58387c49a27))) (q (q (w 0x2c1c2d485f30eb9 0x1a1c3d1814f029a 0x1d7622b82cd0f36 0x3ac3e683651561) (w 0x246c152893309e2 0x5440a7814d1146 0x345432285f89a2b 0x53422b875d0f76)) (q (w 0x1e6c34387a30296 0x19dc2ec475d859a 0x16cc4998677861a 0x1a1c3d1814f029a) (w 0x345e1e083609a2b 0x162c2284d1b8062 0x347e1b28d1d8be2 0x1d74690c4571839))))) (q (q (q (q (w 0x2c1c68687c49a47 0x1f3468a84570b5e 0x26623aec75d1a46 0x1b4462c47c5890a) (w 0x53465d4d0d8d06 0x1a1c3d18d15829e 0x29c2691c75d0f66 0x17cc2d54a71960e)) (q (w 0x116468187ae960f 0x1c0453885ab0b5e 0x1a1c3d18d230cf2 0x2da2538c75d0f66) (w 0x2d8c1524d03940e 0x29c4166879b01ea 0x1a1c3d1814f029a 0x191a3aec75d0f66))) (q (q (w 0x317c68a47338e66 0x1a1c3d1875d0f92 0x13c42a38d1e94e3 0x12b40a8814d09de) (w 0x13741e08d0096c7 0x1edc287817b09be 0xddc62fc7af1a32 0x16fc225845108a6)) (q (w 0x34063df85890b16 0xf040fb8cf906c1 0x5ec26f82e909ba 0x1ebc4548d190f6e) (w 0x13dc28081450282 0x114422984fd06fa 0x5263df81490896 0x163c206841318bd)))) (q (q (q (w 0x15740a4855b0f7e 0x1eec2568d010be2 0x1ecc5b4879b16c6 0x3ac62b830514e2) (w 0x1f340a7814d054a 0x1a1c3d1867d1a12 0x1cbc44a872d1236 0x1f242ce8739138a)) (q (w 0xf9c50a41498eba 0x2cfa343c50509fb 0x1d760a4879f120a 0x2ce23dbc5470ae1) (w 0x2cfc3cf47bf8a26 0x1a1c39d48a98292 0x1d743238b6894e3 0x16743e482cb0f36))) (q (q (w 0x1e8a59cc75d0e5e 0x53c0a68b391976 0x302259cc75d0cea 0x11642d74b3f8eba) (w 0x2cfc3e487af1672 0x2ce65b4879a8f5f 0x1ebc52e87bb0a22 0x1f243ae86fd0c8e)) (q (w 0x2cfc3e4475d967e 0x1bbc68787ba8f5f 0x16ba3ddc7bf0a22 0x234c68a4a5d8596) (w 0x5243cf814b1392 0xb2c583414b8eba 0x19b45038b390f76 0x199c45447bb9152)))))) (q (q (q (q (q (w 0x16cc3dd87cc91a7 0x5440a788d30e46 0x52c3d1875d07fe 0x1f2447f89ec8297) (w 0x5243cf875d0296 0x53e681866c8297 0x1a0a0a8c8ff04f9 0x32c216475d8b72)) (q (w 0x17cc3e647bb8686 0x281c336827c8f93 0x1e8c4bd87c88f9b 0x1e7c0a685a914ba) (w 0x1e6c33388a30292 0x52c3d98457029e 0x1bd40a7879b0f7e 0xd820a4c8a90cda))) (q (q (w 0x5243d7414b807a 0x4742e285948293 0x1a02062c2e9018a 0xce433f414d8672) (w 0x130e19c84c2829f 0x2b921e4c3c918f9 0x1034644467f8592 0x1e6e2068c928d03)) (q (w 0x2f3a3cfc10311d1 0x12241eb47a38b12 0x9640f2825a87af 0x96e2088bac84b3) (w 0x24621ebc3f307ad 0x13044b047af8592 0x1efe0b482808f67 0x2aaa3e4ca470839)))) (q (q (q (w 0x13362bd8581099a 0x2b52454c2cb0b55 0xb242d648d38d8a 0x228c44e8ce091d3) (w 0x101c077843891ff 0xa024b0c36b1233 0x144c0e949ed991e 0x2aae07a8a7e948f)) (q (w 0x524128865d0cbd 0x197e4ae84ee8cbb 0xd8a110c2230442 0x13b226cc03d09b2) (w 0x2b96260895d86d6 0x2e0a59cc0f50225 0x160448b4b3f90be 0x198c36e848c96c7))) (q (q (w 0x2e0e1b5843896d3 0x16041a3853109a1 0x2f3e0718bd2975b 0xa925e9c41308a1) (w 0x1072604c0f704ce 0x315e45288d91376 0x10742e680250ce1 0x52445288d9083e)) (q (w 0x317e11385588ce3 0x2d3263ec1fb02e1 0x7ec06980d5019e 0x1cc0df81bd0226) (w 0x15742f841fb8292 0x255e4ab8a38969b 0x149c5224c898a5e 0xd344a34a458a16))))) (q (q (q (q (w 0x52429a841f0846 0x324e24c8450991f 0x32ee10f82270aed 0x102a334c8950cd1) (w 0x9ac66e440b88be 0x338617c85cc99bb 0xcba4b9c32312e5 0x2f46186825f17a2)) (q (w 0x340602e8061089d 0x340e0288055089d 0x2424d80fd17c1 0x121c2eb4d09802a) (w 0x31842ec4d0f8b72 0x121c24488f89a2b 0x1a4c1974d198292 0xfe40064d1f8e96))) (q (q (w 0x1bc43974d2387f6 0x5244db4d258b3a 0x29a60a48a68936f 0x2bd2393c1490e4d) (w 0x5242fb4af58292 0x160a480048bef 0x251a2fdc1490bf5 0x52430249478292)) (q (w 0x17f60a485fc8c0b 0x1962301c1490c05 0x52432d46598292 0x19560a486548cb7) (w 0x1842300c1490c01 0x5240f146118292 0x1f5e0a487d683c7 0x90a47cc14911f1)))) (q (q (q (w 0x52406c42438292 0x2be60a48af881b3 0x2c0a5ffc14917fd 0x5243924b038292) (w 0x5260a48b328e4b 0x216a599c51314b9 0x1342693c5110a26 0x21aa694c8f9068e)) (q (w 0x67a695c54f0aa6 0x1962696c6030c82 0xdbc2784d2f8c06 0x34ce45582c09a63) (w 0x13140d4850f0a09 0x5bc30186369a6b 0x195431f819c9a6f 0x34e624485dc833b))) (q (q (w 0x13ba69dc6050735 0x246c1528d3d8b06 0x1ce4396867d1a7f 0x105407f844a9a83) (w 0x35160b182809a87 0x351e0ec802f03a5 0x271a6a4c0d50f11 0x352e28489c782aa)) (q (w 0x113a4f0c9e109a1 0x34da6a6cbe10702 0x34de13e827f0046 0x15c26a7c18309c5) (w 0x22ec2a785d7079e 0x354639a871d0e5a 0xc526a9c3670869 0xb1c4e1431583c6))))))) (q (q (q (q (q (q (w 0x6ac1be85069aab 0xafc0d189769aaf 0x17c24bbc2cb0586 0xd1469d4d59921a) (w 0x206e163881a9ab7 0x6ec6aec94f0ea5 0x16cc2a481930bb2 0x2a260c58a889abf)) (q (w 0x358612f80f50545 0x13726b1c1a90a15 0x14941d184db0296 0x62c285414b8a52) (w 0x269c544866a9acb 0x28526b3c5290a4e 0x58c0e04d6980aa 0x141403085029ad7))) (q (q (w 0x35be29485271adb 0x6fa656c37d1959 0x257a58ac59f162a 0x16cc4564d718326) (w 0x35d62a483c69ae7 0x7041c9815b14b1 0x1ce439b89c5133e 0x35de29485250b3e)) (q (w 0x44a6bcc0d50225 0x35f639c8d7b8c52 0x217c27285170295 0x360629b88f89aff) (w 0x2e7e2a48b9f09e5 0x21ea6c1c58312b9 0x64c0df4d858bd6 0xaf461d82be9b0f)))) (q (q (q (w 0x1acc02685fc9877 0x27144a28d669b13 0x362e2bc87210e36 0x23fa6c6c3650a11) (w 0xec1b04d8f81ea 0x14941d1829709c2 0x14bc2b94d918a52 0x137467484da9b27)) (q (w 0x14a429281eb19d3 0x365e07b84369b2b 0x258a6ccc05d0365 0x19aa6cdc05f00b6) (w 0x365442f4d9d938a 0x149c2958a429b3f 0x217c47284dc9b43 0x14a429281f503e2))) (q (q (w 0x14a4293882c9b47 0x1cb433e89fe905b 0x2c6c62c49ff8e72 0x1ce433e80f51637) (w 0x21ea6d2c72d113a 0x14ac182830d0be2 0x115c50a4da78a4e 0x36ae48f844a9b53)) (q (w 0x358e29485271ac5 0x36b6456857b12b9 0x36be1868b1f10f5 0x2c7e293852b163d) (w 0x17c26d8c08d0701 0x149c2958db38942 0xb1c13582bc9b6b 0x36e6011816a9b6f))))) (q (q (q (q (w 0x36ba6ddc3290545 0x36be293852b060a 0x36f6100820509a5 0x336e293852b19b5) (w 0x149c29585f31485 0x9ac36582c09487 0x36fe08282c28d97 0x113a465c8cb065d)) (q (w 0x3e45364dc1820a 0x18d432a4a6d86e6 0x37162da85c89b87 0x36d26e3c0e10f25) (w 0xc8452b4db5860a 0xc346df88109b93 0xffc4d54dbf860a 0x41448f84509b97))) (q (q (w 0x373e03981c09b9b 0x22745c14dd182b6 0x306a6e9c5a10e5a 0x196c38a4c1b860a) (w 0x375e21886829bab 0x13726ecc54d11f1 0x2b1a6edc5290a4a 0x376c42f89750df6)) (q (w 0x6d42a48007030e 0x1fec0f881eb10d2 0x16a20f5c18b0fc6 0x7ac0d885031b52) (w 0x14ac15785eb10f6 0x93c50485290752 0x149c43982cb0fc6 0x25d61c1857683d7)))) (q (q (q (w 0x246c39087b31656 0x191c32289c5112a 0x373c4398549049e 0x1ece0b18873049e) (w 0x14ac3d9898d10f5 0xb2c3f18a090ff6 0x14a40f5850510d2 0x28241658d9f0a4e)) (q (w 0x14146b781b283d7 0x26364c888528f67 0x14a40f885270f65 0xc141868d848f67) (w 0x21124c8c5270a56 0xbdc408889919ce 0x36160f582cd0ff6 0x199c4518d611319))) (q (q (w 0x264416687fb1b0a 0x376a4c6c1eb1022 0x2a046af885f02b6 0x21a40c98da110f6) (w 0x26343f187b3049e 0x7ac40888731322 0x26362d985ca83d7 0x312a0f5c1eb0b55)) (q (w 0x264606a834b07fe 0x34da625c24f0fc5 0x35c413f82a3015e 0x266c51c819b04be) (w 0x19f42d982f712f6 0x1d4445287590c26 0x312a057c30d1ae6 0x312e51c832f1b46)))))) (q (q (q (q (q (w 0x1414408818b12f5 0x20b62948527105a 0x140a0f5c5f303d5 0xea42938d6f1b52) (w 0x2474268497b8a52 0x21a42a484c115ca 0x214c297834b12f6 0x1164422845710e6)) (q (w 0x24762d781eb10f6 0x247442f84590295 0x93c6ba414b8b5e 0x1ecc3f1830d10d2) (w 0x52c16482cd1022 0x247643981eb10f6 0x20b44bdc0af10d1 0x1d2c165867d1022))) (q (q (w 0xbdc3278a390fc6 0x52c415891d0ff6 0x21cc0f5887b0b66 0x21a41278d5e905b) (w 0x20443d987e3061a 0x21ec0a582c9059a 0x376c0ad887303d6 0x25ea3d9c82d10be)) (q (w 0xb2c0e188110a0a 0x376c3d987fb1b2a 0x21ec439882d10be 0x14a4293814b03d6) (w 0x1b5c5ef414b9056 0x1cfc3a287471236 0x3d456d41eb8982 0x3c20c47b38326)))) (q (q (q (w 0x9ac3658595036a 0x14a41d681f10a56 0xeb60a5850d0a26 0x28e42b983271159) (w 0x1c0445287170eaa 0x152429786fd1236 0x35449046cb8b66 0x35cc1a58c8a905b)) (q (w 0x62c5798dbf108a 0x1b2c5728ac710a6 0x14bc6d0887b0a92 0x144c42f84c110e6) (w 0x17cc0a5851110d2 0xe0c2b8491d8fc6 0x1d5444a871d09a2 0x62c6df8d730ea2))) (q (q (w 0x2cac5728ac710a6 0x21ec2a4852f0d96 0x217c43984c1123a 0x1f8c288851310d2) (w 0x974150491d8296 0x14542978d8a92f7 0x23e256dc1b70992 0x1d0a299c5330a62)) (q (w 0x3d451f88b1116a 0x13342684743861a 0x1d141a5860d0dae 0x14bc23e85c9108a) (w 0x21ec3c988730b66 0x26aa266c85f1486 0x22d62e488b1935a 0x214c24d81051b55))))) (q (q (q (q (w 0x13841a1838f06d6 0x62c0c9815b1022 0x27144a2866b0382 0x14a429287590ea6) (w 0x33bc68c49ad80e6 0x3ac3a0873f1336 0xdac5cf818b0586 0x1524127882b0a36)) (q (w 0x21ec2d9887310d2 0x52c266850d1486 0x2c944294af3923a 0x204461d859315e6) (w 0xc34184830f090a 0x26b44568999060a 0x93c0db81f10b66 0x290c43d891d10e6))) (q (q (w 0x52c266850d10d2 0x250e4a18998935b 0x20441d6860f0ff5 0x115c42288530f66) (w 0x143443489ad08b2 0x2474439814b099a 0x2caa1d6ca4310f6 0x1bfc4ae44cd8d96)) (q (w 0x26644a187530b02 0x21ea3d9c36b0a92 0x2bc3fd491d9486 0xb2c16688691022) (w 0xeb40a5882b0a22 0x2b024d6c873123a 0x168c3a18adb090a 0xb24408824f0b4e)))) (q (q (q (w 0x143442f8c670ff6 0x21cc4d687e30296 0x28e2521c3ad123a 0xfc45544ac19a3e) (w 0x14bc5218853150e 0x169c2d1850d10be 0x93c48e814b075a 0x52e43989ad0fc6)) (q (w 0x64c6b98d5d0cd5 0xcba521c24f061a 0x2112554cd7311d6 0xb243fd847d0c1e) (w 0x52c4348a431022 0x247443989ad0fc6 0xe020a5c793075a 0x24760a283ad80b6))) (q (q (w 0x26b6260816315b9 0x138256dc34b0841 0x301c2684add82b6 0xd2c4904af389aa) (w 0xbdc54a4b2581aa 0x2f7e1a58b9c973f 0x702603c6010e0d 0xfda124c15f0492)) (q (w 0x322e1e68b5f96be 0x13526aec0cf0225 0x2e426afc16506aa 0x16cc51d4d6f8612) (w 0x361639788a51ae3 0x267c39c89c51acd 0x21cc2d0824f0e6e 0x231a6b3c14b10ee)))))))) (q (q (q (q (q (q (q (w 0x17241948d8b8ad2 0x1cbc4528d6715b2 0x52c43b85a10b66 0x11f46bf4d6790e6) (w 0x1e4c6c28d6710d2 0x1f8c0a588770b42 0x1cc6bb4d6790e6 0x33426bbc14b10ee)) (q (w 0x18cc012811101aa 0x23e43008b9d18aa 0xe4a668c82b0a36 0x8940df4d7f80e6) (w 0x19540c885fc9b2b 0x368612785789b3f 0x36ca6edc24f065d 0x3d44088ddd8642))) (q (q (w 0x377e293852b111a 0xc841688dd11b21 0xcbc17682f70ff6 0x377c4298b1f060a) (w 0x1a4c20d8d6710f6 0x1cb444e8739138a 0x52c43b87e30b42 0x364643987e3049e)) (q (w 0xa9a6efc36b18b1 0x204407a8cd11976 0x14bc6b3887b0642 0x271433e85350a6e) (w 0x15dc1ec872f11b2 0xcbc17887350e3a 0x168439c8693060a 0x52c43b87e310e6)))) (q (q (q (w 0x21ec293852b0be2 0x20426f0c4851ace 0x33441908111169e 0xc1419782f10d56) (w 0x14ac6f083cf0be2 0x14bc6b3887b0a4e 0x271434985350a6e 0x168439788d90e72)) (q (w 0x52c43b88730fc6 0x14bc42f8d91090a 0x6346684b4f90e6 0x20446bb83cf0cd6) (w 0xc1419782f10642 0x21ec5a78853163e 0x1a4c29a85371ace 0x1cbc46c8739138a))) (q (q (w 0x52c43b87e30b42 0x21cc297885f1b22 0x2d3e43987e3049e 0x33460708dd116b1) (w 0xbb417b87930ff6 0x21ec3f18db5065e 0x2d3c422814b1ace 0x168439c89c50d26)) (q (w 0x1f8c127814b10ee 0x36d443d4b4f90e6 0x23e26dacd671aef 0x6fc4088bdf031a) (w 0x217c2f880730642 0x149c2958d91172a 0x23644e2882b0a36 0x15cc1e8872f114a))))) (q (q (q (q (w 0x2d3c39a871d0af2 0x21cc2d087390942 0x21ec3f1814b10ee 0x33443f14d919ace) (w 0x36444224cd18296 0xbe43c987fb19a2 0xcbc17682f105ee 0x1ce44e286931b6a)) (q (w 0x93c0a588770b42 0x21126c8c8730fc6 0x1b746688663172a 0xbdc3c9848d0ff6) (w 0x20ac28d832f05da 0x1ce44e286931ace 0x1cbc4528dc511b2 0x1c742b983d90af2))) (q (q (w 0x21cc5a785a10e6a 0x36d46c8814b10ee 0x1f8e3f18873049e 0x2a6c5a7c10b0d55) (w 0x3bc079860499a3 0x16dc17985ca9acf 0x36d618285ee9b23 0x10d443483651ac5)) (q (w 0x21cc2dc84051332 0x374645d889d0fc6 0x13ba6f0c5510ca9 0x23842bd80f3033a) (w 0x23e26f1c5491332 0x217c21a83d7175a 0x21a46b18d3506ca 0x149c1848dd11bc6)))) (q (q (q (w 0x6dc439882b0a36 0x246c44e872f112a 0x1f8c2ce872d1176 0x374614c814b10ee) (w 0x23e26f1c2c7110d 0x266c6e841fd83fa 0x1d0c2d9830f1022 0x21cc2ce872f114a)) (q (w 0x35de6bb814b10ee 0x3746293852b1bb9 0x222c679887b1022 0x167439688bb1aee) (w 0x28526bbc14b10ee 0x16cc4cc4ddd80be 0xbdc16387fa9bcb 0x34d442f8a391b7e))) (q (q (w 0x22ec4cc88690352 0x1664397872d114a 0x21dc43987e30a4e 0x2c7c43d85b30296) (w 0x36fe6bb8853060a 0x21dc54e8dd110f5 0x214a6dfcdbf0296 0x36fc4088d771b5e)) (q (w 0x217c2878c4a9bcf 0x1f8c44c8a390ff6 0x28ec4394c4b90e6 0x217c2878da29bd3) (w 0x312c17b87fb1bd2 0x1ce430986930fc6 0x21dc2ce872f114a 0xd2c63a4c4b8296)))))) (q (q (q (q (q (w 0x1414287885f1b47 0x15fc2bd82a10316 0x19f429485271896 0x21dc439859d0e72) (w 0xa8a293c7e30296 0x103451e80eb1986 0x2ac2295c5290a56 0x4cc1c084b7026e)) (q (w 0xd8401b803b000e 0x2c7c66d83a90746 0xea62608da28747 0x312e42f88e509c1) (w 0x1fec3c983a30752 0x14942e682ed05ee 0x1cbc45287e30a52 0x14ac422852710d2))) (q (q (w 0x167439c867d0932 0x7d40a5887710e6 0xcba1d1c81103e2 0x1382661c2f9049a) (w 0x272442f87fb02f6 0x10841a1802706aa 0x16dc5fe8bff01a6 0x149428d857f0afa)) (q (w 0x19f43f1882b0a52 0x1cbc46c87390c26 0xe8c0a588770b3a 0x149c4348cc306ab) (w 0x21ec24c852b108a 0x19f445d8b131116 0x167439c872d0d26 0x20446bb885310e6)))) (q (q (q (w 0x379c0a588771b7e 0x336e1b685fc97ff 0x11e02380451435 0x358c4344d7781ea) (w 0x316c302836506e6 0x20ac08580cf01a6 0x1aac0a588770fc6 0x12242438c570736)) (q (w 0x146c6e8887b0b66 0x16843978bff1056 0x214c1ff814b10ee 0x315c6c482a698b7) (w 0x146c2d9830d090e 0xf4c07a83ff1056 0x358e06980cf17fe 0x3626415851b16d1))) (q (q (w 0x2e7429783431895 0x14940fa81f11b8a 0x149643987e30a52 0x315c2fd857f19fd) (w 0x358c2468d890dba 0x1ce433e872f1056 0x1cb444e8c5907a6 0x34c0678bff07fe)) (q (w 0x1cbc46c88a50a4a 0x1aac0a588770b42 0x21dc4298c5b1022 0x3222292c7fb0296) (w 0xa4c176885f02b6 0xb1c1358cdd19be 0x229444a88730fc6 0x20ae308863c8a53))))) (q (q (q (q (w 0x13442fc19f04ca 0x231c15382a30aa2 0xc344cd8da51ae6 0x1f8c0db851b0b66) (w 0x19f40a5887710e6 0x22ec39788a50e72 0xcac2bb451b8e5a 0xf3c1e983d91b4a)) (q (w 0x173a625c7350e3a 0x14d439788a50652 0x14a66e3852898b7 0xbb419488e51619) (w 0x16d46e285cd0a5e 0x21cc3f181f503e2 0x316c63085c883e3 0x3840f88d890a6a))) (q (q (w 0x2ffc28d8c4b0f26 0x3d445287390cfa 0x168439785291022 0x7c60a5887710e6) (w 0x21120fac4851b4d 0x214c29287fb03e2 0x374454a887a83e3 0x7c417b814b10ee)) (q (w 0x20440fa8d608a37 0x1ce433e8bff0a36 0x52c43b88530b42 0x229467741f183e2) (w 0x152446341f58e5e 0x21ec43483050a37 0x4146e88cd31bc6 0x52c43b82c704d6)))) (q (q (q (w 0x2112292c7e310e6 0x2ffc242852b0a4e 0xd5442245279b5e 0x21a46b9887b0a56) (w 0x22ec6618b130a4e 0x1ce439686930cfa 0x14944088daf0b36 0x21dc4398bff090a)) (q (w 0x2b621aac1f10296 0xd543fd852585ee 0x21dc2cd872f114a 0x20ac0cf45278296) (w 0x14ae0828a3c8a53 0x1ea40858c610745 0xc1417b8dd11022 0x1fec293887b163e))) (q (q (w 0x52c43b81f106aa 0xc3c18486588297 0xd5654288ac83e3 0x13ca1d1c3ff18ad) (w 0x62c15345278316 0x1f8e48a832e8f27 0x257a3fdc57b09dd 0x29b2408c32f0372)) (q (w 0xd34211482b8336 0x19940af8658908b 0x19c079811290a7 0x21ce02681be90d3) (w 0x21de1ec83cf0aed 0x21ee06f80db0d71 0x10e2472cdc516d1 0x24566b3860506e6))))))) (q (q (q (q (q (q (w 0x51402c82350369 0x1072536ccb50642 0x42c54b4a8586a2 0x29b62508a6c961b) (w 0x2b6a58fc3d517c5 0x19c4394bff87fe 0x21ce6b386050872 0x2a4a625cb670ca9)) (q (w 0x23646e54c5b8b6a 0x358e2cf8c898e5e 0x312e0ef81e11895 0x36263028bdf0735) (w 0x2b6a29ec53d0b95 0xcac0df4da391b2 0x369e0c88067054e 0x6f40e0821f0341))) (q (q (w 0x10e402681bc9b5f 0x172a033c0f300ce 0x7740d04dbf8b6e 0x36bc63e8171037e) (w 0x18f431b836b03bb 0x34c08685fb0c06 0x27146b182790d56 0x3cc07780f50e72)) (q (w 0xffc21a83351536 0x371e2cf872d113a 0x21cc3028c7d00cd 0xb5c39148738c72) (w 0x18f431b81dc9ba3 0xdac1b685fb0c06 0xd141cd41dd80e6 0x2a5c0ee84389bcf)))) (q (q (q (w 0x1cb444e80d3019e 0xffc2cf8739138a 0x345428f8de683bb 0x2a5c45d8487061a) (w 0x1cb444e843907a6 0x7026f3c3ff0b3e 0x97413282431802 0xdb40a786030e46)) (q (w 0xe64230807306d6 0xa641688de7091a 0xf4c065859703ba 0x21cc3728dc70872) (w 0x34c0678b4f152e 0x2714396889d0d56 0x107413c8d630e72 0xffc2cf872f11b2))) (q (q (w 0x6f463e81be8733 0x10e41c28112952f 0x9a2600c3ff0842 0xe6c23087231896) (w 0x180c30285fd029a 0x1f541ff836b06da 0x19c2625c3d30fc2 0x99414889db043a)) (q (w 0xe6c230872304ba 0xdb43018605029a 0x312c14c82d106d6 0x1f5413c83ff0b2e) (w 0xf4c452879d0fc2 0x13ac1534c4b8296 0xd146254c7d9a2a 0xffc44e8439111a))))) (q (q (q (q (w 0x34c065872f1ac6 0x2d3c355877f019e 0x10741cc859f0e5a 0xffc2cf872f11b2) (w 0x2d3e46b88008733 0x312e28e85231449 0x772134c60304d1 0x77606a810b1ac6)) (q (w 0x12242d983a30735 0x7743554dc7890e 0x19c40c681fa83bb 0x12342308b6706da) (w 0x77407a8c5907a6 0x1cbc45286291b8e 0x358c43986e50ff2 0x227406a87ed19a2))) (q (q (w 0x167c39c89c50e5a 0xffc35580cf0732 0xffc069841e83bb 0x7742cf872f11b2) (w 0x7ee1b3839a83bb 0x23643e880d5083d 0xe642cf83ff0e5e 0xbe429e439983ba)) (q (w 0x6e60dc8ac68a7b 0x36fa439c2650cb1 0xd9c69d4d6385e2 0x93c5824d3b869a) (w 0x37a60c788f89bcf 0x2e026f5c1b10a0d 0x8c0e04b81803a 0x14843914ded803a)))) (q (q (q (w 0xf542b84def8a46 0xbd41414df1879a 0x5744534df382ba 0x18a453c16304be) (w 0xb542ed4df5811a 0x89c2ba4df78b76 0x19522bac245037e 0x17226fcc24b048a)) (q (w 0x10c1c84dfb8afe 0xd141b68d3a9bfb 0x55c0aa82bc9a77 0xdb4035838e9bff) (w 0x380e6f388709c03 0xe4a588c0f71621 0x14b456e401d803a 0x38161e7838a95bb))) (q (q (w 0x119a0fbc14b03ed 0x52c4a944678296 0x1c3e0a5870e92a7 0x1c4a4b4c14b12d1) (w 0x52c4ed47138296 0x252e0a5894a93b7 0xb9a488c14b1221 0x52c48642e78296)) (q (w 0x2bc60a58af0921b 0x32569c14b15a5 0x52c009400d8296 0x5e0a580168027) (w 0x2eca3afc14b0ebd 0x52c5d84bb38296 0x2fa60a58be89763 0x310a60bc14b182d)))))) (q (q (q (q (q (w 0x52c6914c438296 0x25de0a589769a47 0x352a6acc14b1ab1 0x52c4e34d4b8296) (w 0x271e13287228297 0x5c2703c29b0e45 0x16dc4e34e098406 0x382e00686ea938f)) (q (w 0x772706c30b0cb1 0x23644d541dd836e 0x38461c385789c1f 0x1b9a5c7c34b171d) (w 0x17a2709c00d002e 0xd9421c4e158b12 0x245e06a89169c2f 0x381267fc25f19fd))) (q (q (w 0x23245c14e0587a6 0x44469d83909193 0x382a70cc333019e 0x386e00b8e0b8026) (w 0x38760ab81530525 0x387e00680170d6d 0x33aa710c32303ed 0x1fc01f4ceb8c3a)) (q (w 0x389641287ea9c47 0xe8c2e7832918c1 0x236420e83b7114a 0x15fc13e4e2787fe) (w 0x38ae16383989c53 0x53a716c76716d1 0xc2c26584e90cb6 0x2c45888c090d06)))) (q (q (q (w 0x389e07a8e268997 0xf3c21c810d0721 0x22747168e2f87a6 0x166439b899f0e5a) (w 0x2492716c6ab07fe 0xbb4644880b02f6 0x38b46e28c5b0a5a 0xd0c45286ab0196)) (q (w 0x166439788d9083a 0x3162492c39907fe 0x1664396889d07a6 0x25d429f4c8987fe) (w 0x19c438482271b12 0xcb4153804d0bfa 0x3d421c84cb0652 0x11846e28c5b19c2))) (q (q (w 0x2494265cc8916d2 0x227439c867d0ece 0x9439a871d0e5a 0x1aac1ff88d9083a) (w 0x166439788a516ce 0x1cbc46c841d068a 0x3322338c3ff0b32 0x143c40647098a1e)) (q (w 0xf4c1ec84e309da 0x56c2678b691016 0x316c2bf857b04fa 0x389417b852d0b9a) (w 0x1d9c0ee87d30fd6 0x246c45287390c26 0x236420e83430e5a 0xffc33885990e5e))))) (q (q (q (q (w 0x107401284ca924b 0x2d9c1ff88d9083e 0x19f43b38925114a 0x1c74396889d0e72) (w 0x132e2cc872f0e6a 0x132c1db8e271c49 0x1cbc46c841d114a 0x132e1ff86710b32)) (q (w 0x1cb444e8e2f16d1 0x23645aa8737133e 0x1aac1ff85990e5e 0x151c2b888608ce3) (w 0xbb414b81731ab2 0x387443285cf0b62 0xd441d983b70746 0x12141cc8cdf0ce2))) (q (q (w 0x1c7445286ab0196 0x1cbc46c841d0e6a 0x132c71583ff0b32 0xedc2308a0e876f) (w 0x32c265826b1c56 0x166439788a50d56 0x107426489b4876f 0x3541ff88d90ce3)) (q (w 0xedc35585990e5e 0x33b45c187f6924b 0x1fd41ff83650866 0x25d4085843892eb) (w 0x132c1cc80d5124a 0xffc2cc872d113a 0x10e21ccc3b70d56 0x13521dbc0f906da)))) (q (q (q (w 0x3543fe44cb8982 0x249606a87f48d57 0x17ba4bac3231699 0x307c39a4b4d8a8e) (w 0x14bc26b4b558b32 0x32260bd8708983f 0xc7c48689db07b5 0x389604980a287b7)) (q (w 0x389e1b28ced0f85 0x3552715c63302dd 0xc5c0fb4e2d82f6 0x5cc6aa4e2f863a) (w 0x5c00980189c63 0xe646684e33801a 0x11962da84648733 0x1baa668c32313b5))) (q (q (w 0x59c13e4e3584e6 0x4c70f42f585ea 0x384e0098e129c3f 0x334a71bc54d0aed) (w 0x8940cf4e3984d6 0x38f66048b111c77 0x50271fc1a90579 0x356a720c14300ae)) (q (w 0xfd400e4d5b869a 0x1c541a985570842 0x18f432186630bf6 0xf542758227033e) (w 0x3dc2ee89ff0b72 0x23640ee830d11ce 0x1cdc4cf88bb0e5e 0x22741ff84350096)))))))))) (q (q (q (q (q (w 0xe6454d85990e5a 0x33c0698604803b 0x77611d814481ef 0xffc0678d3b0839) (w 0x121c2cc872f11b2 0x10e46008399066a 0x236439c862907fe 0x1664396889d0e5e)) (q (w 0x27fe6ad842086a7 0x1084721c3331ab5 0x3bc079810b1c8b 0x1cbc46c83ff06a6) (w 0xe6424484870b32 0x391e2a885d886a7 0x1cbc46c83ff0839 0x53c3ae4e498b32))) (q (q (w 0xd2c69d8d6704d2 0xdac72480ef069a 0xcd445d8b770e5e 0x22741ff84350096) (w 0xd4c54d85990e5a 0x5ec66442698732 0xcd400e82688733 0x22741ff8353086a)) (q (w 0x34d200ec5990e5a 0x9f2134cced0d9e 0x15ac19743538406 0x172c4ce81f10bb2) (w 0x7da3aec5b305ee 0x15ca54dce2f0d8e 0xffc48b4cc98aa2 0x8040b7401d803a)))) (q (q (q (w 0x6a4277886682df 0x245e290851f0316 0x1cbc452851d0b91 0x7600e85230b3e) (w 0x1d3a66ec9db19b9 0x27343e5474f84d6 0x300a724c1530f42 0xa444f589db1c5e)) (q (w 0x3ec41b4c0384d6 0x23743384e4b8202 0x2b6452387450fea 0x22409982ed0412) (w 0xaf47178137111e 0x19c608080fb0dd6 0x223e5c188d115a9 0x1fdc71387ef14bd))) (q (q (w 0x393e44787f49c9b 0x6a4728c7f71c9a 0xffc07586710316 0x394e00e87ff1c92) (w 0x356c1c78dc70d49 0x3956079810d1ace 0x121c1ff836b1ca2 0x34c06787ed0912)) (q (w 0xb040c58e578fee 0x39246018e5319a6 0x141a72cc01d0196 0x396e28886878d0e) (w 0x144c0be89cf071d 0x130430287f500d2 0x1b543418dc70d52 0x1fdc3e18b830da2))))) (q (q (q (w 0x16cc1ff842f1cb6 0x1bac3f6801d0ffe 0x14124e7c0eb0202 0x144472ec5070d9e) (w 0x1d5c27385d89cbf 0x2e0c368896f0d06 0x3954730c7f71ca2 0xb0c1828e5f0f86)) (q (w 0x12141ff89cf15a2 0x16cc24484870ba2 0x1ffc06980cf0fda 0x6a472b49cf803a) (w 0x164413989cf0316 0x39246018e5904ba 0x1ba24e7c01d0196 0x62c0d486b9111e))) (q (q (w 0x5e4075810101f6 0x1e5c4e689690e9e 0x39244e789ef19be 0x273e1ff801d0196) (w 0x297a568c0fb0031 0x3ac0c587f70f86 0x2c1c5a782bd0a22 0x17b42f7858d0a8e)) (w 0x1ffc40085f30642 0x52fce491806 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,85771705958532),(14,8120885333),(20,130868728892618215167950853),(21,936845489248256133),(25,936830645841281160),(26,125355601207437),(35,103374594950219899986845703),(51,103374078441400680801665031),(79,113260906021007),(87,4685981958109397442613),(89,155037179535383),(91,124824616366432827151122451),(93,122055791108238),(98,76775128419706258697986203),(108,25389877416323669033009156),(123,1842018981268070406),(164,28317776298909169624835092882556359134184931999748),(165,1040433780048076967),(166,222108194734179),(167,224307217989731),(168,544968543817842724),(181,10773132750418941878276),(182,10773348927599370633253),(183,10773348932546904498180),(184,10773348927599370608644),(195,810742502202318980),(196,68915560935102388437680260),(206,262460819745340580137078677510),(207,10847144907794660253702),(208,10847144912193109417990),(217,819750800968704134),(218,1035923583082487942),(220,108202919603131817482592293),(227,833265998501306502),(238,1076482368477511822),(241,1806001728584532012),(245,115154353777909426801123369),(248,1819524075560099884),(250,207266130042957),(251,102266259734690),(253,123314344715807602564980802),(254,2150158270771006118243477641109550),(272,108210298300736012535848998),(284,860283745827127432),(289,1819512527466668073),(292,1333121018059104264),(300,11879645328),(301,1026939476591943827),(308,9371986446864738533545),(315,1481731012152557588),(340,255041945254946268964603609110),(365,126941712344346214680379418),(369,981889732597473426),(371,105015844151461),(372,124258908332187),(378,1387164214124494893),(394,38085074311363111413989420),(396,77077802650513628523192454),(408,80273342496835),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(425,11363685274753373192237),(426,945894393560868001294238400574),(427,11953940565911115702276),(432,116561924366468),(433,125358017388676),(442,12027736550504854511622),(447,1121523314164293758),(448,126457663250566),(460,8560329707622390735017),(461,15053020595190753755202),(463,923326993851793540),(465,1878068120661958733),(466,932334193106534532),(468,544997684231839829),(469,986377388634980484),(470,126457663250575),(471,119860593524899),(475,1540278906819895303),(483,4685981961960037007408),(484,1941645),(491,1860056472676393039),(493,5172487397643522999219932435292308),(494,1544795152240623686),(517,14757823148216879308818),(524,981902380739747986),(544,3800484190580992409622),(547,14966907031),(562,1878052727767580698),(563,1153040265822920901),(566,102265051635858),(609,213861857525859),(611,15436906723),(613,1603338098971279396),(614,572019281996062790),(620,128106796458149),(638,131406002446470),(639,209462670016580),(653,572023680713678910),(658,25502408757),(659,1612380483202375750),(660,262474118076930293647676858374),(661,122060220833975),(665,2292182188181463838263381710028846),(670,208915397386285),(671,13429734148748914294828),(673,15906668748),(674,15906472108),(683,13503521126143398363182),(684,13503584176538181550126),(689,139654017630382),(690,131407076245678),(691,139654017433774),(698,911213333594141958286417928200),(707,1945622115810689074),(738,139654822838458),(752,141304090321071),(763,1751936540138848260),(764,162730472685604),(765,1769950938648330244),(766,1787965337157812228),(767,8560320698774472663204),(768,1751958533056086060),(769,1823994134176776196),(770,1842008532686258180),(771,7748447747163028619411),(772,229252201357332),(773,486444290798141500),(774,62129185660964),(775,696373),(776,1769972931565568044),(777,3547445),(778,1860056471401062438),(780,3318029),(781,14646976032994075500562),(782,1612345298024325127),(783,3350805),(787,3514649),(788,3547417),(789,3186971),(791,3318043),(792,3350811),(794,3252517),(796,3350821),(797,3186983),(799,3252519),(801,3350823),(804,1044961022799618212),(805,972895731307806868),(807,508962287257034793),(808,124826092160020613624643610),(809,126035017979635242799349786),(810,1783483730447679532),(811,14352044320389790793794),(812,1819512527466643500),(813,1842030525603495980),(814,2271773491464582780508344156209156),(815,108210298332287599078989862),(817,14499618272979467206722),(818,14942340130748496445506),(820,126041880375618785197236244),(821,162730942472230),(824,1526503260566607258976230211220088539865575488541497638964),(825,2548009),(827,1400689311288770615),(830,3547447),(831,1121500773102297223),(832,1121518367436087446),(833,1878068121400131634),(834,1148548762098712766),(835,8560329705974331129990),(841,3547457),(842,3187055),(844,3252549),(845,3318085),(851,3023177),(852,3481929),(853,98963563388949),(855,1896082519909613618),(856,3318111),(857,14610298737421724516418),(858,80273342496875),(859,756685010740740136),(860,1026900988382969956),(864,954843394345042004),(866,2941269),(867,999903583431532694),(869,1616862092798517349),(871,139654017376430),(873,3449175),(875,3449189),(877,1143994578694602878),(880,80273342496880),(881,963850593599782998),(883,819735405523927094),(884,1035908187637710950),(885,810728206269186100),(886,80274013601924),(888,1878060425020088388),(889,1535786853340037188),(890,3481957),(893,2941225),(895,3449191),(896,3481959),(900,1040457421158686884),(903,8523251547150365327510),(904,13540387581146570522690),(905,9187509997278986576008),(910,3481969),(911,1121523316177961144),(913,1860053722890649650),(914,51177427936563469212387987540404125700),(915,51177427936563469212387987541813526534),(916,68915560935102388437680265),(917,1117012568181407864),(920,3022969),(921,1337628469735735332),(925,8560329705973257527465),(926,1950092727203282966),(928,15237506057473788264470),(929,69825297309751),(934,3137893),(935,6789226077373867458708),(942,1000371018179327176931267133493),(943,140202699489415),(947,1491011),(948,9408969982265559056532),(957,8781695141208258961583),(963,544968543817842708),(969,1396207697866973206),(973,9408960992110882447510),(975,1040449722765156487),(977,77078282297395188125966448),(979,69521425955105635693084806),(980,544968543952085012),(982,8449437547607555735699),(983,1121514516997644423),(985,4686022496006085263447),(987,1657456062096048208),(989,972894631593811989),(991,11363649242107861958661),(993,1035926876180766772),(994,14094316844858177626215),(996,382851053672497160),(998,1337602078235050020),(1003,119998505593084561080893444),(1009,66524614721584),(1015,1035926878865449012),(1021,1612356293946564646),(1025,1657386792661942313),(1026,1144039658134085701),(1032,792375319181330021054232731685),(1037,7859137233649826865285),(1039,12080873533),(1041,522466313918402277334697787524),(1042,25502253109),(1043,38386863152510234679238678),(1044,70126220762165797121491079),(1045,13209409044479287418887),(1046,1878047778421571637),(1047,140754200207544),(1049,1720444882952609847),(1051,1116972980930379896),(1052,999919528296767623),(1053,1950157049103310870),(1058,186922681139205),(1065,17614319690372888063741565640026431525),(1071,2150187974379703077300932383662086),(1076,1261055727171174407),(1081,14905446623357811671084),(1083,1657386791655301168),(1085,8412530535465772695652),(1089,1540287703718486098),(1090,828761848849604741),(1091,855785096552554646),(1092,6936804533563372576901),(1093,210015244501054),(1094,1540282755446382614),(1095,3800484190580791099414),(1096,1711554782625964100),(1097,936862533826240647),(1098,3416421),(1099,34156213174253781957345348),(1100,1387155418501275701),(1101,9408812373322977894598),(1102,3383639),(1103,3210102802482377187336),(1104,108210298300744259275636758),(1105,3383607),(1106,3416445),(1107,3456788386828252150479121295447848218536230916),(1108,1153058409375260841),(1109,1071984270166614182),(1110,14093884496544566927422),(1111,1153061708313116883),(1112,209463743782994),(1113,140754200223928),(1114,549498534945792082),(1115,1396149973036736534),(1116,186922815889428),(1117,3383679),(1118,3137917),(1119,846776246285262988),(1120,3121521),(1121,572019282331623504),(1122,1612349146651205702),(1123,69827109437502),(1124,1535784103621312534),(1125,169878707732528),(1126,12950091770787864870978),(1127,3121461),(1128,2941271),(1129,1535784104560877606),(1130,1148519072331514006),(1131,1148519072331612310),(1132,3416405),(1133,3448953),(1134,3449173),(1135,136903627784342),(1136,115465033918161135642271766),(1137,792713258406576209),(1138,940872515005181023456139509826),(1139,1720444884831944759),(1140,1153058408301519029),(1141,3137857),(1142,1715931938080702534),(1143,621503028255454755554388623508),(1144,1387138925356941332),(1145,1724940787072729168),(1146,34156213174254881468891184),(1147,1607847196626649136),(1148,262470492037476332793191841836),(1149,7932928714643804070023),(1150,846777897163399315),(1151,15237433991081509568534),(1152,544965795038658580),(1153,1044962122310688903),(1154,3416373),(1155,25692699239112873404039188),(1156,2924885),(1157,30528992889958886600376340),(1158,1148522920622260386),(1159,3514709),(1160,918843738142515350),(1161,3449209),(1162,1012738319093439253098075930628),(1163,1612389283255345259),(1164,188022327394323),(1165,3383655),(1166,8486502186286723874966),(1167,950360688727212182),(1168,15384967400829514850324),(1169,4685981961959567392816),(1170,1026919677798555669),(1171,4501491975733792620564),(1172,3121529),(1173,20737638460),(1174,549472143445098516),(1175,124259512500402),(1176,3121463),(1177,1396185707164614694),(1178,2531625),(1179,7047484998006233858196),(1180,846777897163571333),(1181,1017933926738911410),(1182,170982246285372),(1183,2271904730338006202848682145497134),(1184,3137879),(1185,314473646385412919117069566022),(1186,3449161),(1187,262468981064678267941168398340),(1188,25503309946),(1189,1044961022799610052),(1190,8744801638214412869768),(1191,3449129),(1192,27985395772),(1193,8560320698775009591429),(1194,1387141674270367780),(1195,114861087454136391097090084),(1196,828762948898160788),(1197,2793801),(1198,1612349146651181143),(1199,1396149973036736550),(1200,188023401275411),(1201,9371945888628964769934),(1202,1396161518378606630),(1203,1603340847750471748),(1204,6789226077373598974100),(1205,1126024165750956215),(1206,3121495),(1207,3514711),(1208,1400667318371532822),(1209,1148539964663128218),(1210,1148555359436914863),(1211,75262642858011976906588310),(1212,25502408812),(1213,1396214294936739878),(1214,27649851452),(1215,169330495381557),(1216,235301193048117),(1217,187472437239861),(1218,169328347856916),(1219,125356540272694),(1220,1540282755446382662),(1221,1396163717401862182),(1222,208915732987964),(1223,140203706269883),(1224,3984951637365536497717),(1225,1148555905367113890),(1226,1333127614860410888),(1227,26297162157928486757777430),(1228,14093884496544566927454),(1229,208915397484589),(1230,1711434936193818669),(1231,3514697),(1232,3137895),(1233,945901042652916415797861515313),(1234,120411020517526),(1235,180325276237865),(1236,186923755413524),(1237,186923755413586),(1238,13134590743870720876585),(1239,70126147164337935034785812),(1240,25502916730),(1241,180324605132841),(1242,1026919676791791668),(1243,7748194942241286634894017040072748),(1244,1026920776303419446),(1245,208915397189701),(1246,9261292448533922095272),(1247,819754093932625941),(1248,186926976639044),(1249,846777897297813668),(1250,3547433),(1251,1860040527677186103),(1252,1387155418165714980),(1253,8449437548707872874653),(1254,1121496924677243028),(1255,30575956002472653916844075551119802389),(1256,1044961022798503973),(1257,98967321485352),(1258,549498533872025620),(1259,1711554782625964052),(1260,1603349094557589572),(1261,851279847053607069),(1262,229253879201852),(1263,2531609),(1264,3984951637364395507720),(1265,1044962122512515238),(1266,2924841),(1267,1121499673590669445),(1268,92370050818182),(1269,828761849185280148),(1270,30528992813381748808515604),(1271,98966516178965),(1272,1121499673590669476),(1273,9224227824150620029085),(1274,11275468809),(1275,1121500773102297238),(1276,1531332180906229780),(1277,841869352861222924863956205588),(1278,1720444882952634419),(1279,56494339979131811446129343966883233798),(1280,2793753),(1281,1126024163603177619),(1282,2810165),(1283,3481897),(1284,1153058409375260853),(1285,1148555359906676919),(1286,1950105371452784676),(1287,14020354257868444303482),(1288,17047396478),(1289,1396220891536605206),(1290,117661570228358),(1291,1265540635704983572),(1292,1396146124611698710),(1293,103374594950228148538884118),(1294,8560320698775009263749),(1295,17046683732),(1296,138004615635100),(1297,27985395820),(1298,208915397443637),(1299,10920927384338228887560),(1300,7674638263315883761806),(1301,25501859891),(1302,122058542530583),(1303,1126024165952250003),(1304,936857034120347781),(1305,4685981960860659859504),(1306,1387176309222187028),(1307,1121523316177813670),(1308,1711434936194211900),(1309,208915397484645),(1310,122060220833942),(1311,210015244501047),(1312,1400652473018236948),(1313,572019281995685929),(1314,631419243840446821342454792354),(1315,75264081708555524902273188),(1316,3121509),(1317,549494684440174633),(1318,57732997112675917362274437),(1319,972895731106570438),(1320,120411020517574),(1321,2810153),(1322,423386199433068564),(1323,140754603163838),(1324,1062975421308764229),(1325,36876406957859438825275430),(1326,1121523865061089449),(1327,302201317781795837277886808716602229014580),(1328,229255422976036),(1329,102767107193236858792738836),(1330,896317493198864519),(1331,846777897162416149),(1332,314470321470415540720478142508),(1333,126037453499358650271703108),(1334,9408875406123427233942),(1335,188570942341128),(1336,574474002033391384641664237702),(1337,136904768676024),(1338,1148536666665402518),(1339,34156213174254881468710950),(1340,569516195697485668369336287366),(1341,1855545176266244144),(1342,4685981958111746293798),(1343,463918596079403028),(1344,4685981958111746195494),(1345,1607847196761096240),(1346,1531279404348096589),(1347,140751985631440),(1348,1071983720074371111),(1349,4685981957011160924196),(1350,828762948695810071),(1351,1044962122310148135),(1352,8523251547150365376687),(1353,8188272700),(1354,8523817020),(1355,732948758531360015135107252228),(1356,1612398074918617126),(1357,67102135280663800927461526),(1358,69827109306430),(1359,846777897163235461),(1360,67103316034428400521511079),(1361,1035944471051493460),(1362,1035945576267300947),(1363,117655261208647),(1364,4685981958109129048112),(1365,463918596079673364),(1366,1022420481855627428),(1367,1022418282630906004),(1368,1148536666665304214),(1369,8449626707038779580580),(1370,6789226075723526119559),(1371,8523224525002509566087),(1372,1612349146651090982),(1373,999903582626168977),(1374,103915594285212),(1375,8449437547608159715461),(1376,4501514516272521904176),(1377,1076461478293684399),(1378,828762948898250902),(1379,1612349146651205670),(1380,828762946816958503),(1381,13577375657532561612848),(1382,1148555358832672879),(1383,9664077865),(1384,824244503850303620),(1385,77075810226509984157679766),(1386,1612345298226176038),(1387,97318457376933),(1388,25502408764),(1389,1531279404348096532),(1390,1031448572636012581),(1391,62870636653088117823225992),(1392,954848892909928583),(1393,116558702747783),(1394,1612349146651205719),(1395,38387453520385336395939878),(1396,1071984270167023814),(1397,210015244632126),(1398,93701196901639459355156502),(1399,1130533264211607716),(1400,9445881505701738938530),(1401,881501563282706316697627066372),(1402,2150190453584585897409895756611588),(1403,1333157302144147492),(1404,1787965339640979460),(1405,64079746868077093224218708),(1406,1130522268155822230),(1407,13208364209366676987945),(1408,9408965480865357799581),(1409,51509735027119074808543427315323944964),(1410,202317723689008),(1411,140204444549304),(1412,118209647976595),(1413,1396149973036711957),(1414,66526292500501),(1415,93698687811147172499873813),(1416,1396163717401862163),(1417,170428463505427),(1418,544961945942671368),(1419,544961945942654984),(1420,1878082963934691396),(1421,103374594950228149008785430),(1422,911201249575334599763272794160),(1423,1720444882952773703),(1424,999917327528108167),(1425,1026918033095172228),(1426,1878056575655444533),(1427,13208332681418425950249),(1428,1612358493171146819),(1429,13208440776058035019846),(1430,7674638254518985359493),(1431,1396183508611162150),(1432,1477236208819634217),(1433,1121522215793647785),(1434,1144034165945630846),(1435,6494033123002691944583),(1436,1261055728110698504),(1437,693329840980653567016228159492),(1438,1603343596663906372),(1439,1026940575633997924),(1440,25502244924),(1441,1711437684973281340),(1442,114856365533520330727522364),(1443,186922681647127),(1444,3113067),(1445,25501859899),(1446,1153061707239112815),(1448,1117010915222388856),(1449,1720444884831576111),(1450,544997684701659216),(1451,74960337625144171764678804),(1452,9150431836806961201300),(1453,14094708658021262041135),(1454,13134568224769045602309),(1455,33853834064321745236099138),(1456,195720251220004),(1457,66527097954324),(1458,229254953082957),(1459,3113019),(1460,38085074455495893286748226),(1461,1711563578249191501),(1462,2924665),(1463,1612345298024915023),(1464,1396170314471628822),(1465,1603340847884836932),(1466,210015244607582),(1467,210015244501051),(1468,1603340847750348851),(1469,14021128836867009577020),(1470,108312969494662),(1471,846776247694688277),(1472,1333088032240345093),(1473,1540287703248683030),(1474,1333121018260430853),(1475,66525151657992),(1476,66525822746632),(1477,968378385771675814),(1478,972895727079120967),(1479,195720251220053),(1480,1720444884026376251),(1481,544996034964373574),(1482,1711554781082427469),(1483,15053047628335000698926),(1484,981902380337037398),(1485,27985436732),(1486,186923084324932),(1487,8523817013),(1488,1477236207812411397),(1489,1607807609510068232),(1490,1715930838434857028),(1491,999917878961037335),(1492,7674638254518985408645),(1493,8412688192243149996164),(1494,1603343596529541197),(1495,180333127974920),(1496,1026940575633998021),(1497,68916815471344631917691028),(1498,2941239),(1499,8449563661043385147557),(1500,187471430713385),(1501,1148536114828992690),(1502,1148536114828992693),(1503,9408965499558397796542),(1504,103366442524835),(1505,1130504673687797908),(1506,999917328869679127),(1507,950362887817699476),(1508,117110136283270),(1509,1544794052594778180),(1510,564557484106178380711255556244),(1511,7859209291242790887558),(1512,4685743240939995267094),(1513,999919528229519510),(1514,64382900871881107077906564),(1515,70126220951332925597876358),(1516,131407076245695),(1517,6936791021114887479429),(1518,17047707834),(1519,186923755462741),(1520,69823657410009289765077124),(1521,210015244632158),(1522,936845491261546636),(1523,1040432681274720431),(1524,64382089111547529435299997),(1525,792713258406576263),(1526,7674552685026553741448),(1527,139654017458350),(1528,15053002578593220976646),(1529,7859159751647963676829),(1530,195719848542285),(1531,1396198901773951026),(1532,99143944944950097314693188),(1533,196268530483268),(1534,1396172513025081391),(1535,1531279404482338836),(1536,103375702624076647056457748),(1537,55617340025848371891904660),(1538,1148538315999994054),(1539,1643872141999194156),(1540,1396163716931960851),(1541,186922681532421),(1542,8120852540),(1543,75264413966151874183225470),(1544,9408961004756541432034),(1545,131407076188294),(1546,131407277514886),(1547,534854480019739119655786397847),(1548,981902380739747991),(1549,828762947890700311),(1550,140204444418232),(1551,1603343596529418276),(1552,77380661420841873899577478),(1553,1477236208819552264),(1554,1044961020786016365),(1555,508962289807294517),(1556,131407277514926),(1557,1612350795918622799),(1558,14093884491596093440062),(1559,572019281861673008),(1560,3375225),(1561,1121526065091354820),(1562,824251100920053800),(1563,6678478045741919027240),(1564,9187519006128649724039),(1565,69520245219352135872135336),(1566,1153058409308528824),(1567,33249260510085932839911446),(1568,1544791303614152742),(1569,633902377326298265033976938658),(1570,3800484189481279455252),(1571,226504764604424),(1572,1616862093402554430),(1573,25502244917),(1574,8449437547608159789189),(1575,828762948696850567),(1576,107606942218116409841975316),(1577,1603340847884836900),(1578,1531276106215890964),(1579,1878068120527716429),(1580,1540278906820018231),(1581,8120918076),(1582,210022761488511),(1583,13503584176538181550119),(1584,554009278781251606),(1585,1126026915805282482),(1586,1387141674270367764),(1587,62129185398825),(1588,229253879316548),(1589,7268863942938726662278),(1590,8120721449),(1591,572019279579766837),(1592,231452902572100),(1593,14020340745419355226234),(1594,544997684097597508),(1595,140754603065534),(1596,1121523315305283753),(1597,1153061708312993982),(1598,7748648029807154386458399899836438),(1599,66526158405700),(1600,1860034480363323447),(1601,1396220891536703510),(1602,968391031967482004),(1603,1153043564894740625),(1604,1040457421158785193),(1605,33853834064321745101840450),(1606,972894631594926228),(1607,6896299072637586117175317784330246),(1608,9408879927867479834831),(1609,1148536116573946006),(1610,1612420065151172678),(1611,2695489),(1612,197367035363369),(1613,187468209094664),(1614,1720444884832075831),(1615,1153058409308528856),(1616,140204444549336),(1617,999917878962176135),(1618,1148536666665402503),(1619,999917878962151559),(1620,1121518367436087431),(1621,9187523510829668032647),(1622,1040453574143393927),(1623,70126147164364328817426564),(1624,999919528296767638),(1625,70126220762173494038659208),(1626,1148518522240155798),(1627,1396185707164614678),(1628,1396185707164639254),(1629,1657386790648406055),(1630,9445881521098660233422),(1631,1950128461331185702),(1632,1616862088905768998),(1633,175929444253741),(1634,62871780360216891752513671),(1635,1130525566757953671),(1636,13577375657532561162287),(1637,1441221703773904944),(1638,1148533915738488982),(1639,126457663250599),(1640,9408699769036695945373),(1641,8523224525002509721750),(1642,1396185709312139317),(1643,140754602885328),(1644,15906472125),(1645,14647106646730057334788),(1646,55315034752443222368428180),(1647,1031424932129874068),(1648,25502367789),(1649,981901280825409620),(1650,139654017433777),(1651,140754200363221),(1652,71335183677961894102401192),(1653,886453927976544622506294968343),(1654,1040457421293019305),(1655,208915397484621),(1656,959366236768223379),(1657,1860038328989499447),(1658,2793783),(1659,6789194545579406041221),(1660,8560068465856640852101),(1661,8449626711987856973988),(1662,16040902799),(1663,13909236889828251312135),(1664,999917878961823879),(1665,999917878961578119),(1666,1603336999258464292),(1667,136351858475049),(1668,127008090284179),(1669,1477240606530576454),(1670,36875853451942889156698162),(1671,1720444884026613847),(1672,57128534157826009028796549),(1673,14020570457042058510458),(1674,115457101791187840623108118),(1675,130306356584580),(1676,2576128491667288936085707345477676),(1677,130306356584585),(1678,77077802650529023699435670),(1679,209461126332464),(1680,140204444410040),(1681,119860794368133),(1682,544994935318421572),(1683,1121524411662123108),(1684,484580037223544979833145699940831188074540),(1685,126452360929359),(1686,252559716987521837668862312452),(1687,262463237744553761983627837444),(1688,1612345298024448007),(1689,71939646596753318401589398),(1690,1071983720276615337),(1691,51177306242105847302383458256748167174),(1692,14093884489945752133694),(1693,262470492369558261266127536146),(1694,1612349146650796070),(1695,124833028351988749761298454),(1696,13909340484164552802326),(1697,999917878961954963),(1698,11363649242107862130708),(1699,8560118009301034123397),(1700,116558701961237),(1701,71939646596761015184359593),(1702,549710667369995814319500083332),(1703,8707908163811694452869),(1704,13909417055807471452239),(1705,1540282755446358095),(1706,846777347407683748),(1707,8560329705974398263431),(1708,77078245444448234050519202),(1709,262470492295739758674184388614),(1710,1261054626384470024),(1711,13134536697925339521029),(1712,1396163717401862197),(1713,25502253115),(1714,1071983720075411495),(1715,1842020080779714564),(1716,117661570228361),(1717,10920927384338698674184),(1718,1071984270166999175),(1719,210015244632123),(1720,208915733028965),(1721,1720444884228038718),(1722,4685981958111746310192),(1723,12618969110134265028615),(1724,1261054628464869384),(1725,238045743972360),(1726,207259418394632),(1727,180325276221481),(1728,2292182188181057955849465059819566),(1729,1612349146651090995),(1730,207266465587301),(1731,10920936392637465042952),(1732,56494340006366492162824750225598496772),(1733,4686017992406860439614),(1734,1071984270166507591),(1735,1860038328989442086),(1736,208914457518133),(1737,1657386792662114352),(1738,10920756244804012417032),(1739,12617996332616565317651),(1740,819750800968704151),(1741,9371945897975350673543),(1742,238047488974886),(1743,17613609726801645310645872814238875652),(1744,1657386792527724585),(1745,1878056575655624724),(1746,1697904892972613687),(1747,11438314421428945076231),(1748,1121515618052923526),(1749,67103352950426848959185046),(1750,945894393560868001294238539838),(1751,732949363068065805943653335046),(1752,1035941177348726927),(1753,140204511707326),(1754,1153061708313116735),(1755,855784546662424742),(1756,10773132750418941878293),(1757,1396149423280898070),(1758,1603336999258267693),(1759,208914457526331),(1760,999917878962077879),(1761,1319612968828518444),(1762,25502253147),(1763,1032565307883558269957058502722),(1764,140754603163831),(1765,186923755429973),(1766,8191322751510926254246),(1767,162730942472228),(1768,15237560097920202022971),(1769,544992185599803414),(1770,1652879341253935148),(1771,126035018141784072717393970),(1772,18777597050402363529304283675741339692),(1773,1441214007326769193),(1774,117661570228375),(1775,1540287703248683063),(1776,119688342123810798424244268),(1777,855784546662424726),(1778,1720444884228038750),(1779,202317723689001),(1780,17614360255192095367082413534394785831),(1781,8560329705973257527431),(1782,1333091880732368901),(1783,227056332455986),(1784,1657386792527716423),(1785,1387137825308483604),(1786,7305658333200229924999),(1787,1720444882952626235),(1788,14610330271413866733609),(1789,25502253107),(1790,1477224662940442631),(1791,104465954168995),(1792,1477228511097069575),(1793,24696938537),(1794,180326282944580),(1795,124826092322162295106363431),(1796,10773389486384832880644),(1797,8043708269822869651508),(1798,14905446627756328017964),(1799,229254953082962),(1800,13577312604386515877897),(1801,981897982156128310),(1802,1153061708313157854),(1803,1540340479806816278),(1804,812120705626235041176869183509),(1805,981897982156111924),(1806,101167217795220),(1807,981897982156013608),(1808,1148522920823586978),(1809,59243416400319521383055493),(1810,792729751416569992),(1811,69217755492009345446109236),(1812,1387176309222187044),(1813,14315123785353289572356),(1814,1031427681043259561),(1815,105015642783906),(1816,846777347407716521),(1817,119860593524892),(1818,6752319077325906935860),(1819,13577312601638340788271),(1820,8523224525002711048342),(1821,10847144917140509089798),(1822,767611684168205080125381959686),(1823,8523251547150365376681),(1824,122058542628999),(1825,32039855016569794759639046),(1826,6896281735733863701920082846433286),(1827,14093884496544566591535),(1828,824248351939559476),(1829,1116993323036344440),(1830,313097830430769396567366678366693854855190),(1831,564555063376437201102078001174),(1832,38219017005483295546152505349635358742),(1833,2051917674868644048517787597429130720891805748),(1837,75264155684703894810968198),(1838,9371990951566763212966),(1839,76775977064533430365397158),(1840,2564834814434665735089132490292141666756608022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6c15e81a319b9 0x27821edc26b1102 0x12fc1b280650a5e 0x14146a581d910fe) (w 0x2194220886f0a22 0x3ac18f822d100a 0x68c5628ac3057a 0x27ac0ad89db05fa)) (q (w 0x337c1ed89cd0522 0x2e0a1edc01d04d6 0x1fdc3e188c511a2 0x13045e58b8291a3) (w 0x1fd44da8b4f8a5e 0x144428987fd0fee 0x1ffc1ff80eb160e 0x144c5834bcb803a))) (q (q (w 0xffc00e8a5e99bb 0x352e28985ae94bf 0x17c420c83a70ac9 0x121452f4e558b2a) (w 0x131c5018e549caf 0x35643a78ac30352 0x1e643b48ad3121a 0x106c1358cdf13d6)) (q (w 0x27bc24280cb085e 0x32c72489cf1cae 0x392460149cf803a 0x300e00e80cb1407) (w 0x280a72ac01d0f2e 0x19fc5684a03803a 0x9ac4e68179126e 0x746018e4912d2)))) (q (q (q (w 0x3942601ce550196 0x1a0c72d87f709ce 0x2f8c12e85910572 0x25bc3ab81011ca6) (w 0x10bc075888d0da2 0x16cc00e87ff07fe 0x3944079860289cf 0x7e40c581a90cb2)) (q (w 0xc3c18489770586 0x1fd272ac7ed060a 0x3cc71383671b12 0xe8c369888d086a) (w 0x222c3a8875311b2 0x139c06780d31caa 0x32c72483ff0b66 0x300c3ff87ed139e))) (q (q (w 0x139e60189ef003a 0x131c2ca80c3067d 0x19fc15e81a9139f 0x1e643b48ad3121a) (w 0x1e5c4e689eb02f2 0x741358cdf07b6 0x128452f4c038196 0x139c60188010196)) (q (w 0x27bc00e80cb1c92 0x32c72484e71806 0x276c71844e7803a 0xb0c52fc31d1c5e) (w 0x37c41b81a71c96 0x743e58a0301b6 0x300c00e87969807 0x68c52f82bc9807))))) (q (q (q (q (w 0x1ae26c4c26b13b6 0xd0c1a5852d09c2 0x236445284210b96 0x1ef41ff8b830da2) (w 0x442e885b31cbe 0x36240f6815902aa 0x36c07582ed051a 0x3114374428d81be)) (q (w 0x38bc35c82bd0352 0x9ac0ad83ff0202 0x27c47168bc102e6 0x280c06d80df051a) (w 0x297a146cc0309ce 0xa344fb82c102aa 0xf6a146cc0304d6 0x264a1edc01d1c92))) (q (q (w 0xcfc15e85950346 0x40471786db0682 0x9ac6c489f102e6 0x37fa3dec0df01b6) (w 0x1ef63de87cf0642 0x1b6c4f8817315a5 0xb040aa81a713b6 0x36c06f87bd158a)) (q (w 0x300c135828d07b6 0x9ac4f58e2e851b 0x6a447789ce87b7 0x19fc15e87bd8346) (w 0x2734148817907b6 0xf6e601826b19be 0x23be15d8d111c5d 0x1e3c075888f0f19)))) (q (q (q (w 0x1e542a48a76939f 0x137c2968241097e 0x273c28984e303b6 0x62c0d483ff0f1e) (w 0xb401d88ef057a 0x2e407389e702f2 0x300c135841b07b6 0x39c70e41db851a)) (q (w 0x106c0ed80150016 0x268427941db851a 0xdac3ca85491ae6 0x3bc4ff43db8f1e) (w 0x122427986fd11b2 0xf6a4d0c0f3090e 0x27dc16083050316 0x300c13581db1c72))) (q (q (w 0x311443741db851a 0x337c3de874e87b7 0x27340bc826b0522 0x76428883da8e9f) (w 0xb7448682e710ca 0x1d3c33f81a700a2 0x273414889eb02b6 0x741ff8e4919be)) (q (w 0x23bc07341d984d6 0x5cc48643db8172 0xf6c4f389f10db6 0xf6e05c826b057a) (w 0x1e3c4478cdd0f19 0x62c075879907fe 0x139c0ec83db0352 0x106c601828d03b6)))))) (q (q (q (q (q (w 0x1d3e05c8ae087b7 0x1d3c1ed800b01cd 0x139c20d81d90172 0x7660ed828d1806) (w 0x7644fb83210f31 0x766601828d03b6 0x1f0c29784c113c1 0x14443fe87f7136a)) (q (w 0xffc44741db80ca 0xaec3d08670851b 0x1fd215bc3ff056e 0x291c0e881d303b6) (w 0x24340edc20f0412 0x1ffc15d82b71002 0xade0ec87a1003a 0x1b0c289817d13f5))) (q (q (w 0x1f0c46887410fea 0x1fdc00e87ff07fe 0x8c46a343db8fde 0x1bac1ed85111156) (w 0x1e8427381f70202 0x3ac00e81d90ffe 0x19c613882730b22 0x14443fa87ef11a1)) (q (w 0x83c10481d3148e 0x1ffc1ff82bd0ce2 0xadc0ec80eb003a 0x83c15c8e52841f) (w 0x76c180420f83b2 0x743ff82bd04e2 0x108466e89b483b7 0xade44686d111b2)))) (q (q (q (w 0xffc1078e571002 0x740ec87ff09ce 0x23bc074420f81d6 0xc063d0841b0172) (w 0x1d3e1048cf701d1 0x106c18082bd0ce2 0xc060ec820f0172 0x1fdc1468e4d0fe9)) (q (w 0xffc180818b0352 0x2432146c1d901d6 0x1e8420d81db0e9e 0x144c72741db8172) (w 0x6a43fb8b070603 0xa3440081db0316 0x743ff83ff041e 0x4ca0edc0eb03b2))) (q (q (w 0x38bc09b86eb0112 0x7643d0810101f6 0x396c1ed408983b6 0x1ffc21781010dd6) (w 0x9cc2c880eb003a 0x139c04482bd03b7 0xffc15b408983b2 0x224107ce571002)) (q (w 0x740ec87ff09ce 0x394c107408981d6 0x1ffc27380890572 0x226075801d03b2) (w 0x75c2888a7f0fed 0x38bc0748175005a 0x3ac3d081db057a 0x106c00e87ff0172))))) (q (q (q (q (w 0x76e12a876281d3 0x76427380e90111 0x2245e588008113 0xffc728408983b2) (w 0x3a4583880081d3 0x62c0d487f70602 0x1ffc1ff80eb0112 0x3982044c01d03b2)) (q (w 0xb0412e83ff0b66 0x224161830503b2 0x1cec11d86ce841f 0x164416185111156) (w 0x23644ff428d8582 0x1ecc3a884870912 0x10407787fd1ae6 0xc143f684e707fe))) (q (q (w 0xa3410787f70586 0x7643ff80890ba2 0x1d4215bc5b3003a 0x359c6b987b31b8e) (w 0xadc375801b0ffa 0xc1416082730fda 0xa3410787f70586 0x7643ff80890ba2)) (q (w 0x2002107c5b3003a 0x2240ec820f11aa 0x1fd44698a628113 0x6a40c580e8841f) (w 0x1fbc4d087b281d3 0x139c1ff87c30ffa 0x6a43fb818b0fda 0x2240ec80e90b66)))) (q (q (q (w 0x1ffc66e820e81d3 0x3a440087f7003a 0x139c044818b0352 0x1b14595408983b2) (w 0x764044878081d3 0x76628885aa8113 0x22416582c70ffd 0x230451c4089803a)) (q (w 0xade0288108841f 0x25bc21083b701ed 0x19d433d88d91b8e 0x32c485430187fe) (w 0xf6e147829102b6 0x182a273c4770e55 0x182e176887d0a5e 0x1082338c01d07fe))) (q (q (w 0x75c06580651936 0x19c41ed46c5852e 0xc04151825d0b06 0xffc1a580f50e86) (w 0x7440a8767061a 0xfec39543db8112 0x904708467187f2 0x1c740e8811318b2)) (q (w 0x1740288629113a 0x42436686c30d92 0xa5c06580b90842 0x14bc305860d02b6) (w 0x10bc40a83ff10fa 0x1d3e00e834b01d6 0x1ef60fb89931601 0x2dc23a7c0890e9d))))))) (q (q (q (q (q (q (w 0x1bd40a284d1060a 0x1b34364808d0cfa 0x32c06d8421106e 0x56c3058889052e) (w 0x21f4297860d0eee 0x3d41a583ff0942 0x20543a7801d1102 0xf6e00e83db0112)) (q (w 0x1e5a305cc4118b1 0x26aa1edc01d07b6 0x7423a7c3ff1192 0x8dc1188145056e) (w 0x16344ba85f119fa 0xc8c0bd87ad0526 0x48c7208836856f 0x128415b80db01be))) (q (q (w 0x48e3e589db0646 0x189c15bc96f1801 0x1eb633a867b11b2 0x4bc3a5883b0525) (w 0xbb4440830d15b2 0x5ec21781230f2e 0x2da2091c8150f2e 0x173c43b85b50a6a)) (q (w 0xc3419583290b9a 0x243c151871d0e92 0x295420f87ad0d92 0xa5c14780cb04ba) (w 0x1d9c1ff887d0246 0x74431817b102a 0x22400e881501ea 0x1d459b412387b6)))) (q (q (q (w 0xf5c1b38c46825f 0x20ee3d682a287b7 0x1732447c22d0289 0x276451d48b19162) (w 0x14442ae8c109193 0x1ef64ed87bc91a3 0x243c37a87491191 0x234e4d5852f0d92)) (q (w 0x23be39f88bb1ae5 0x137c4d0cd1709b9 0xdac0748420939f 0xffc40689b91026) (w 0x349c414885a81d3 0x13565fd84d49053 0x204a4ecc5470a09 0x20341b5880d099a))) (q (q (w 0x3d439e874a93f7 0x21ac2d98a39061a 0x13042d98d0c8e7b 0xbb412e873d06d6) (w 0xa8a39ec2970526 0x1b2418086f516f2 0xc3407a84210e86 0xffc435834b0a5e)) (q (w 0x108464086c293ff 0x27fc1ff834b06d6 0xffc39e89fa93ff 0x32c4ff80e88e7b) (w 0x3a604487670e7a 0x1d5c430830d1ae5 0x216c1b58c5912de 0x2241ff80e91016))))) (q (q (q (q (w 0x69412981d281d3 0x397c0d586e68e7b 0xa5c556888901b6 0x1d943c1873d13b6) (w 0x1e9628885d10f4a 0x3d43a183010545 0x383c33a4889861a 0xffc07a830d0546)) (q (w 0x75a4fdc29304ba 0x44c15380650316 0x18a433e830d01ea 0xffc1a584210d9a) (w 0x27ec06581230a22 0x48c07480890f4a 0xa8c4a886748f4b 0xa5c14982ed04ba))) (q (q (w 0x14224fdc0f50b66 0x74c02a89db0462 0x9740c58829051e 0x1e3415182a710f6) (w 0xc344fd80cb0f5a 0x1e9440587b901ea 0x22407484e50a22 0x43421040e98246)) (q (w 0x1bdc44e890f1706 0xdac26889e10dde 0x14444c3880d0982 0xffc4dc8817160e) (w 0x21bc07a8b4e8def 0x1e961ff880510fe 0x20a652b8cd10f1d 0x1b6452b867d1905)))) (q (q (q (w 0xdac1ff80f518b2 0xa4c12e858d1052 0x36ea414ce1d052e 0x3d42688b7b0b06) (w 0x1d246ef886b0a5e 0x243c33e889d0dea 0x108436686c30d92 0xd2c1ff88290196)) (q (w 0x1e9637b87a50be6 0x20a63e789db0f31 0x62c2108cf50549 0xa3c36280cb04ba) (w 0x1de439e8829052e 0x1444583880501ea 0x1b161ff86f70f4a 0x1634151830514ad))) (q (q (w 0x2aaa37bc29304ba 0x1b6433e86f70196 0x2c1c07a8d271706 0x1b1440588650be6) (w 0x48c04483ff01d2 0x1b16306881281d3 0xffc444858309a9 0x3dc1cd44d58696)) (q (w 0x2243b384d48def 0x1104306886a8e7b 0x183443f444181ea 0x1cf42208511160e) (w 0x56c04486c50246 0x19d4151444181d2 0x2e0c4a088ac8c1b 0xdb40348a6e8d8b)))))) (q (q (q (q (q (w 0x276c10e8d2d076e 0xa9c151825d0522 0x1cf607a83ff0602 0xa9c5b381971a31) (w 0x1a4c33e88a51986 0x356c62c86d90da2 0x1b1439e83451a76 0xc343a18489090e)) (q (w 0x32c06780d30f1a 0x16cc07a81b707fe 0x1bc2a88d2c832f 0x22ec08983b70bb2) (w 0x1b343618629113a 0x35ec36c473d81ea 0x34ec6ad8c5900d2 0xa9c589873d0842))) (q (q (w 0x1d0c3d68489090e 0x3d40db83ff061a 0x65e0cb8aab0b66 0xaa4661819b1605) (w 0x163450747a581ea 0xc142508a5715da 0xdac06580d30f4a 0x229436c867d0d26)) (q (w 0xffc07a8b830da2 0xcac2508b1c9053 0xd341c487a5060a 0x1c7441484210226) (w 0x1a4c33e862911b2 0x2e0c36c86d10daa 0x17cc5838d2706d6 0x218407a819710ca)))) (q (q (q (w 0x1d9c1ff84411016 0x3a40a981230112 0xa9c2bf873c81d3 0x3d41868b130546) (w 0x1d3a0cbc6cd0cfa 0x346c26e444181ea 0x144c26283990e26 0xf042a2471382f6)) (q (w 0x13743d2c2170e7b 0x144c557829709be 0xec68b482982f6 0x1ba243dc4df09ba) (w 0x12242438d5b0082 0x2c4c2108c4d01b6 0x65c3c787430f5a 0x21bc43580f5061a))) (q (q (w 0x32c3b383ff101a 0x10844b08d5a832f 0x1b9c46c896f0082 0x313406d86fd0e06) (w 0x1e0c4ae8489090e 0x204c2d985490f66 0x32c3b383ff102e 0x75c03281129113)) (q (w 0x18a438084f10316 0x3d462c86d90daa 0xffc0cb836b1112 0x12fc065817b036e) (w 0x3374414887b0b22 0x106c389817b0a26 0x3a6091808901d2 0x48e1b9819b0551))))) (q (q (q (q (w 0x22ec151857f0bb1 0xc3c44541978cfa 0x9b40b981f68553 0x1c4e4ed8291052e) (w 0x3162097c255025d 0x4640a1482986ca 0x27ee29a8d809113 0x14443fe8b4f0fed)) (q (w 0x1d0c18082a693ff 0x62c501c0f5061a 0x29bc5c141d783ae 0x5a507c7f70f86) (w 0x1352523c47708fe 0x20043b381d702b6 0x1fac07a89ff160e 0xffc00e87ff0112))) (q (q (w 0x12dc63c41d781d2 0x75c0328a0f03b2 0x26d404487eb01ea 0x3a400e87ff0fea) (w 0x18146e341d787fe 0x2e0c091806f0da2 0x3d41ff87f7141e 0xc343a183011622)) (q (w 0x17c02d81dc8603 0x28dc72f8e5b0a0a 0x280c0c58301098a 0x12142898767085e) (w 0x200404487eb0e86 0x3a400e87ff19ba 0x356c33e8b1283bb 0xffc5c181230db2)))) (q (q (q (w 0x159c281412381ea 0x135672d8a15034a 0x356c07b87ad1c79 0x252c1ce84d50082) (w 0x18fc09187f7098a 0xd0c1a286b30736 0x1d0c244848703ba 0x1d9c0db842f061a)) (q (w 0x2243f580f50a26 0x743ff8cdd1002 0x1072074c0e903ae 0x32ec69641d78de6) (w 0x13561a588d283bb 0xf442b946f387fe 0x1bcc43e49ff8af2 0x3a4166801d10c6))) (q (q (w 0x2c0c0ee82a6941f 0x1b24034867d0e3a 0x33c20e87c90d9a 0xd0c2a281f901a6) (w 0x12f41cc84dd07e2 0x17d4436850f098a 0xffc2e885b30d8a 0x21f40bd80f5036e)) (q (w 0x11844d841dd803a 0x19f43a48b69161e 0x1f24366890f07ea 0x2aa1ccc111083a) (w 0xa52230c1cf039a 0x16442a286c585fe 0xd0c23084df09c6 0x1ddc1fc80950732)))))))) (q (q (q (q (q (q (q (w 0xf2c065887d02f6 0x11fc39581dd059a 0x7424283ff08ee 0x13144d741dd859a) (w 0xa8c436857f0a1e 0x3d40ee87ad14fe 0x116c00e879702f6 0x77620d82cd085e)) (q (w 0x49c08480750149 0x2540a28143017e 0x11dc23f872b07f2 0x1e5c21784850eee) (w 0x1d9c0ee8305003a 0x2fe00e82cd102a 0x77612e857f18e5 0x16d470c83f313f5))) (q (q (w 0xc2c19485cd0b9e 0x2d9c43e81dd0546 0x236445286a9083a 0x1b4436a80cb0cfa) (w 0x2fc4468a550db2 0x5ec07a876707fe 0x2fe00e82cd102a 0x283a0eec5610be1)) (q (w 0x2fe0748089017e 0xffc1a588d30ff9 0x20a21ccc0bf0fea 0x252a230ca37113a) (w 0x62c230472b86c2 0x107450183010d86 0xc0600e87ff07fe 0x275472d804101ed)))) (q (q (q (w 0x30cc26f852d0386 0x48c1cd87f7098a 0x16cc1808343068a 0xe64289876707fe) (w 0x209c24384890ffe 0x2fc04487eb01ea 0x3a6217801d01d2 0x62c1b28a370f85)) (q (w 0x19f444e82a718b2 0x48e07a86cd0d86 0x1f0c2a383dd1705 0x12fc26285e90fee) (w 0x11fc4a543018b12 0xffc091841d0686 0x27bc25083010a26 0x20042f980f507fe))) (q (q (w 0x48c20f801d0ffe 0x743ff83ff01d2 0xe6405f80890fd6 0xedc6708d2e81d3) (w 0x1b0c487889d0e92 0x10741a1894a8247 0x33c069847f0246 0xc1c3b383ff13de)) (q (w 0x144c2d885890616 0xc142f98a570732 0x1fac074830d1002 0x2fc00e87ff0112) (w 0x5dc4688af08247 0x48c53f89af0fee 0x295c25085890b62 0xc1418688010be6))))) (q (q (q (q (w 0x1e841cc851301d2 0x1ffc04487eb01ea 0x139a044c0bf003a 0xd2c0eb40bf88fe) (w 0x11dc5238e0a81d3 0x360c151412388fe 0x1b6436a867d0e02 0x25044c443019706)) (q (w 0xe662448367147e 0x3322230c60f0111 0x1a408944e7848e 0x20a62a38508904f) (w 0x2caa468c1a90519 0xdc461f48d386d6 0x15ac51249418912 0x26be1a18c249313))) (q (q (w 0x17c24d8c55b1429 0x2b624eac14519fa 0x6a472d4a038e96 0x25de7178976941f) (w 0x334c16185e51155 0x31245634a558352 0x298e532833c94bf 0x13c252ac51114a9)) (q (w 0x8342a24a6f8866 0x2b4e0c582a494ef 0x14fa570c50f1965 0x15ec1ee4b01980e) (w 0xf763d9836b1106 0xb12363c31b0d8d 0x6a41348883863a 0x283e0808a0e9607)))) (q (q (q (w 0x234a0ecc2cb03b1 0xd944144b1d8d96 0x95412981f69053 0x2d3e6d18622966f) (w 0x23425bcc3071c19 0x19f465c48d18596 0xf762a483dc9797 0x1b425fdc32d0af1)) (q (w 0x5844534c0198d2 0x62c1b28996914f 0x258a601c5050a06 0x301e2af83eb07da) (w 0x2f5a612c58309d9 0x62c51b4c4189fa 0x18fc6fc4c4786ca 0x7da634cdaf0382))) (q (q (w 0x277c0894c7393e6 0x26604c81f693bf 0x1412640c05d0a0d 0x6b46394c838aba) (w 0x5bc44c4c73858a 0x52c641416f9392 0x38bc639414b83ee 0x33a410384dc9393)) (q (w 0x20a60c5882898e7 0x176c2eb830914d1 0x320e18d8e208bb7 0x38ba64dc8bb11cd) (w 0x14546504cc98106 0x2a0e5418c5299a3 0x2b4052822f04ad 0x191c3688066845f)))))) (q (q (q (q (q (w 0x1d642c18cbe80cf 0x1c6204ae795ce 0x220e0d6888299a7 0x108266ec18b0cd5) (w 0x118c08b4cf58706 0xf5c2a78a7a822f 0x15743bd4a7b87e6 0x34362a58dd899ef)) (q (w 0x22ba688c15d04f9 0x11c420c4d178ab6 0x25ac17580c7818e 0x1ac0df42eb84e2) (w 0xc34465827e80d7 0x128c5e9447184be 0x206e135881a9197 0x25ca5e9c2c71c71))) (q (q (w 0xcdc4a34973895e 0x29561658a54928f 0x25a2389ce1d0e25 0xcd469d49699c3a) (w 0x301e2ad8c069a37 0x14ca4fdc51d13f5 0x147c68645338a3a 0x8860cc82209a1b)) (q (w 0x26da1edc3f307b5 0x147464749b796ea 0x313e0d88c4e96eb 0x18a4647c0731671) (w 0x38ba693c4210d9a 0x17409f4d3b8302 0x15245738c2c9a8f 0x30b66ce86ac95cf)))) (q (q (q (w 0x11826adc7f90111 0x16341624d7b90f2 0x362670b873a9b03 0x2a6a6cec3e71bb9) (w 0x13c255dce2f1576 0x37542ac4dbb976a 0x37560b082809b8f 0x265a6ecc5b911f1)) (q (w 0x182e07a860b0b06 0x776257832303b9 0x1314286855b1821 0x223e44789629bbf) (w 0x196a705c7fb1159 0x28d2706c24d048e 0x9c40a54a358652 0x243415e8e0f8b22))) (q (q (w 0x24143344e118352 0x385e07d86ea8cd3 0xb025d7c365175d 0xa0270cc15702aa) (w 0x7da140cc6904c2 0x5846d74c69835a 0x184c4e282809b5f 0x4d469180a48503)) (q (w 0x2540a24135823a 0x29541464e21893e 0x7da146c1a90596 0x6a45384e27845a) (w 0x38c61fa857094e3 0x38e61a0833d0e75 0xac471781751965 0x32ce08080fb1c72))))) (q (q (q (q (w 0x38c209ac07f0269 0x14c6687839b0a62 0x1f5c2028bad0d65 0x9c41624e31886e) (w 0x98413f4e39921a 0x151c6c68da49c7b 0x3d445d8d150b3a 0x30c407a88a30f26)) (q (w 0x101c6f786108f27 0xb540cf8d2d0c7a 0x89400f8d770402 0x35841528b3918ca) (w 0x19f43148613113a 0x24042ce87390e5a 0x3d414c876704be 0x184641488e0833f))) (q (q (w 0xebc00980170675 0x10d231ec35f06b2 0xd5a19bc335066e 0x5740a448298d2e) (w 0xa34454414982c6 0x97c0a4428d8a22 0x18f20a4c2990ece 0xc405248e18ab6)) (q (w 0xd8e51883629863 0xcac2ea85330ae5 0x140a299c30f0612 0x35de2c4850b0396) (w 0x36362438405086d 0x15e42bb85391bc1 0x14e63598df907ea 0x18a6cbc4071b2d)))) (q (q (q (w 0x18e1bd850b07da 0x2e5a6f0c08d0149 0x14b452c4b978cb6 0x37be2c982bc94b3) (w 0x16526a0cd410b3d 0x1bec5134e41881e 0x16046dd4e4995aa 0x141a4cbc997054a)) (q (w 0x16144cb4ad395a6 0x3ac6c0460b8c16 0x27424f8146932f 0x34be1328d2e9b77) (w 0x64c305c0f50c15 0x64c1b5860a9c9b 0x1d041828b4c9c9f 0x29065208d60969b))) (q (q (w 0x373a50bca17191d 0xebc19f4e51959e 0x395606581129ca7 0x26ca72bc09b07dd) (w 0x2540a14e5986d6 0x398610482569cbf 0xf763d9857d07b9 0x15ca3d9cbc10f41)) (q (w 0x17dc34b4acd959a 0x284e0c58a129783 0x38c2731c5491a1d 0x841ab4e3186ce) (w 0x2b4a732c3910716 0x1812219c3650866 0x13b2569c0d1019a 0xcfa218c5810862))))))) (q (q (q (q (q (q (w 0x26bc6bf4e678202 0x40416249af9b42 0x34542e98e069cd3 0x31f46d245d39176) (w 0x2e860378ba098fb 0x13ca703cb291061 0x39ae48d8741053e 0x152448d88bb1b59)) (q (w 0x1d042ea843a9b5b 0x16843968da5113a 0x1bc1c74e6d81ea 0x2da436e85fb0692) (w 0x101428f83d9091a 0x31643b387410876 0x246c14c80f51056 0xd2644e896106d6))) (q (q (w 0x10ea415c59117ad 0x13c4f44e319c62 0x39a2027c0ad0152 0x6a46db4e698362) (w 0x6141af84e09b6f 0x234c37d81c09cdf 0x2ed41514e71849e 0x1f4a739c5850862)) (q (w 0x159273ac7e9061a 0x114411b850107ce 0x17b42f7858b1b02 0x39de51287f88acb) (w 0x168439a871d1c05 0x39e64338bd30fc2 0x14441658a550b55 0x21441648d2094ab)))) (q (q (q (w 0x4c00b8bd49cf7 0x3234251844d001a 0x1a043cd840d08aa 0x1e6e06580d51086) (w 0xd7c23c8c911761 0x103422a842d191a 0x1ad406a88430f22 0x1e6c06580ff020e)) (q (w 0x203c4288e7b0ff2 0x93c2b9447990f2 0x147c28e86690e32 0x1434650466990e2) (w 0x19a6334885d0f37 0xd2c4f685851215 0x115c334490b82c6 0x21e44078a550fc2))) (q (q (w 0x27b622b8ca08cd3 0x19a640781050cd1 0x11e43348e7b0ff1 0x11e643c8851101e) (w 0x312a334c1051cf1 0x21d42cf872f114a 0x1fe25eac86708f2 0x11e443a8bd50cd2)) (q (w 0x11e64338851101e 0x29d2334c9290b35 0x62c6e64929820a 0x246c27684ef06ca) (w 0x148428f859f0e5a 0x203a5eac499101e 0x2f5423c4c91820a 0x21d25eac85110f2))))) (q (q (q (q (w 0x21e44288bd51a42 0x3400b86b497ab 0x33346494e798026 0x13b427783650316) (w 0x21d42cf872d1236 0x203c290851f08ae 0xb245c98874999b 0x28925c9c5210a3e)) (q (w 0xd945c987f911da 0x148c28e8ccd1562 0x23b640785210a3e 0x2e4e20684530891) (w 0x21445ea8c9111d9 0x1fe223cc47910f2 0x337416248ed85ee 0x9ac08287e117ab))) (q (q (w 0x289419387f91c5a 0x172c1768b8f10ba 0x3246182851d0a46 0xd941bb84ed10cd) (w 0x176464888431726 0x2254452891b1176 0x1ce4397872d138a 0x148428f85230b32)) (q (w 0xbb44f887f89923 0x7042e58a2502b6 0x1c8438c89c5114a 0x1f84039824f0ae6) (w 0x333628f85230a3a 0x29265c78a491681 0x24e442e884305da 0x297435a85131036)))) (q (q (q (w 0x23ee165826b11f6 0x13b448b83651b99 0x1fe4512873f1236 0x147466682cb11f6) (w 0x350c290851f0a46 0xddc6e048fb88ae 0x21d422b88fb10ce 0x214423c88711922)) (q (w 0x11d45d848fb901e 0x305c35a835b06be 0x103451e8b931952 0x2e3a1adc4570f82) (w 0x23b248bc7450dae 0x23b652482ed13ce 0x36ac16489171ced 0x23b435a81071a02))) (q (q (w 0x115c6a185230a3a 0x176445e8a2491db 0xb2416287f9060a 0x34046518dab0b26) (w 0x148c28e86b5020e 0x138248bcd430a3e 0xa0c0ad8a49878a 0x324616487f901aa)) (q (w 0x113c6d5871f199d 0x184c6484ccd88ae 0x1fe451282f70e96 0x39e41ae8ccd0592) (w 0x41446f8cb10b1e 0x210c476885d122e 0x147422b8d4306b6 0xc9c0df435b8a46)))))) (q (q (q (q (q (w 0xb143f0818b00e6 0x414182826b1bc6 0x22942e58c4b0ff2 0x231c39c872f138a) (w 0x147c291851d0b3a 0x21d423c880f10a2 0x203c428847906b6 0xc9e428849b11f6)) (q (w 0x172a1adc24f11e9 0x367a23cc26513f6 0x14b451248ed831a 0x1d2c4c485d891eb) (w 0x11c433386131176 0x23ee2d9825f04fe 0x314c57281671a19 0x1b4436a88950e02))) (q (q (w 0x36fc2be85b50872 0x2fd41b5852f0b96 0xa9248bc73f0dde 0x33406888ed15f2) (w 0x66452f498984be 0x1840d94a5f8626 0xada572c5050a06 0x1fd215bc627121e)) (q (w 0xc92648c9b518a2 0x22545b943258476 0x33761a58b72999b 0x84626e821119d1) (w 0x1314285815518d1 0x11242c7850a98d3 0x321e24b8c869a03 0x367e2ad83770a05)))) (q (q (q (w 0x34de29b852f1a6d 0xdce0cd83730c15 0x36ae1358e4b0589 0x370617c82f11a31) (w 0x752582cb0510e1 0x378e0be84df0062 0x39de262850d0a05 0x225437f81b909a5)) (q (w 0x152451987510ea6 0x6e629784c11bca 0x322688c2fb1a21 0x39e620a827301fe) (w 0x112273dc5930891 0x2b0273ec33d067e 0x2dea73fc30d0b66 0x236e46d874516da))) (q (q (w 0x137a5b6cc67108d 0x8ec6994e818a1a 0x1c3e0f281ad0e1e 0x3a0e2db85b513f5) (w 0x2aa2742c2f7065d 0x130448b4e87849e 0x17bc2a382f70e82 0x17cc40c83210942)) (q (w 0xbb44e1491786d6 0x151c0c581c514b6 0x295c2f782bd0b62 0x145413583210942) (w 0x245c3f882c91412 0x71627285f3107e 0x211a48bc5f31b91 0x1cc72441c5838a))))) (q (q (q (q (w 0x1fc415f82cb0fb2 0x36044fb858d0316 0x714075832114ae 0x31da0e2c5f3107e) (w 0xb2413582bd09f2 0x296e19085f31412 0x7643ec8b6d0fe2 0x20fc2f981c51082)) (q (w 0x24e447e86c0838b 0x19fc15e81ad13b6 0x7663d8826b0592 0x1b025b6cb6d0fe1) (w 0x276c44288fd189e 0xb240ec8be71c5e 0x1ec43c48b6d04d6 0x39c442341d9907e))) (q (q (w 0x1b025b6c07302c6 0x38bc08080fb110a 0x9ac3d882bd0582 0x19ac12788469c93) (w 0x27141648e490316 0x39240c58ad50e0a 0x2db43f887890592 0x212c41f81d91082)) (q (w 0x14cc45641d9838a 0x25bc3aa8b830afa 0x1c0c38084870e2e 0x234c61f89410e82) (w 0x14ce40c88471546 0x21041b584c101d6 0x25060e2884b107e 0x40465980770d81)))) (q (q (q (w 0x283c2c882bd0ed6 0x1ec44a085110352 0x7643ec82cb085e 0xdac26085329283) (w 0x122429845339082 0x1d545d083dd0c0a 0x246c380899f0e2e 0x211c55188d30e06)) (q (w 0xdac29980ef01e6 0x20644a088d11082 0x714425883f1086 0x14c2302c1d90fb2) (w 0x20644238aa31a72 0x1c0438b87551086 0xc140c58ad51236 0xb2c07d82bf0582))) (q (q (w 0x212c41f84e504e6 0x18140ec87d9038a 0x234607d88d08a63 0x1c0e381899f1741) (w 0x211c29988d31ace 0x14ce420836b1032 0x14c2381c70319d5 0x181446888410a66)) (q (w 0x71442581d90fb2 0xc44a641c5907e 0x15fc47a84e283b3 0xbdc141827f02b6) (w 0x14ce12f8a408a63 0x1f420a8c2f702a1 0x18163f889b51afe 0x2346485858115b5))))))))) (q (q (q (q (q (q (q (q (w 0x234e0aa81590a0d 0x31da47ac477075d 0x11fc47a49418be6 0x554008868691eb) (w 0x2334245468782b2 0xebe1dd83ae919b 0x39fa398c7311b25 0x133c2e7494d849e)) (q (w 0xfa41f68d1c899f 0xdbc2794a41828a 0xf7c1c04ad58336 0x35cc60d874096db) (w 0x107a60dc8bb0a92 0xbdc3d94c3f981a 0x54c3244cb385da 0x13742a2864982b2))) (q (q (w 0x347672786b699d7 0x541868b8b0dcd 0x554008800b02ae 0x34743734d39860a) (w 0x2c00a82c9059a 0x79c6754d1d8022 0x10b2675c15902a6 0xc445c840e581ca)) (q (w 0x234606a88d09c93 0x39c61a285351121 0x1cbc46c88a513ad 0x281462c49d78b3a) (w 0x3a2623e877c940b 0x1b3a745c4991479 0x28dc2828e8d9942 0x3a342834e8f8a1a)))) (q (q (q (w 0x7b40ac81550a0a 0xebc5434e8d88ae 0x17cc24c85e90b7e 0x16046d143af88ae) (w 0xd2c4d989e10d4a 0xa540658bc90f62 0x440a9815705da 0x34e42d98ac100e6)) (q (w 0x319c3d083af0f9e 0x30541bb824f0a5e 0x3a3428886b706ca 0x7b422b8e8f0d72) (w 0x2c00a815502b2 0x2be472a43af8022 0x2d9c1768655052a 0x23a4373818d0b9e))) (q (q (w 0x1f043d5815302ae 0x319c3d0852f08ae 0x19ac38c88a50c52 0x1c844e28249170a) (w 0x5412785471b26 0x2b0603980110016 0x1f3c6598d39065d 0x1a4c56085f30b46)) (q (w 0x142c2a38d930e42 0x144435b824f075e 0x115c74786b91d1a 0x540f6815902aa) (w 0x364a1d7c0110016 0x23061278a391182 0x14442d186b71966 0x1f3c36785b311a6))))) (q (q (q (q (w 0x2c00a81ed0be6 0x1df2560c5470022 0xb240848c0711ea 0x1adc63385ad0f42) (w 0x3a3c35c8ac1075e 0x540aa815903da 0xebc72d80110016 0x16b6008815502b2)) (q (w 0x1e8438c8b190525 0xd2c2978c670ae6 0x169c1ff824f0d72 0x1a1c3d886b70a1a) (w 0x151c2d684591cb6 0x5640aa815302ae 0x1ed4008800b002a 0x2ac37645ad875e))) (q (q (w 0x142c50a83df07d2 0x79c0f6825700f6 0x16b42828511075e 0x44005815502b2) (w 0x38418143af802a 0x55c0f387b30526 0x7ce3d081f302a6 0x64c5408cd10f9d)) (q (w 0xb2435b86e7049e 0x1ba422c81f3059a 0x440058015075e 0x1ed22d6c2790992) (w 0x1f3c66884571a3a 0x1b9c12781931502 0x132416682c90d6e 0x2c00a83af0dd2)))) (q (q (q (w 0x83c2b948f58022 0x83e29785490b66 0x2c1c3da80890a29 0x2a0613c87c11a42) (w 0x2b063a286d719b9 0x2a043e785b31472 0x16b43d888f51966 0x541d786e90992)) (q (w 0x16b629780110016 0x67445d83051721 0x13439f82cb1bfe 0x28e4373821f049a) (w 0x2bc53e820f118a 0x1eac36585490b66 0xbdc1d786e90f82 0x2c00a8c670f3a))) (q (q (w 0x11843d847ab8022 0x1f04690882f0f6a 0x1bd466e482f8be6 0x1ba417b88990cda) (w 0x19b6008800b002a 0x19b447ace890d81 0xebc41782cb0dce 0x54633879d0a5e)) (q (w 0x1eac3e780110016 0x2c00a85ad0dd6 0xee405643af8022 0x2b21dcc3610786) (w 0x13842a283c9077a 0x64c33543b98772 0x54c1dc86ec8b5b 0x79c0f6825702b2)))))) (q (q (q (q (q (w 0x1ee4675851300f6 0x440058015075e 0x2c00a801908fa 0x5400c43af8022) (w 0xee2336c0110016 0x1eae16881cf039a 0x55c417c1051969 0xd2c46d4a8182aa)) (q (w 0xebc41b88db8a5e 0x2c6600880150016 0x168439788d9187d 0x2c1d78837187f) (w 0x32ce3d88011002a 0x337c12b807b0771 0x32c70e86ed0f56 0x2c643dc8ceb1966))) (q (q (w 0x7b40ac815303ce 0x5400583af0f62 0x1eac37641ed8022 0x196c372848a8773) (w 0x2a747238c5510ee 0xca454087cf0b66 0x1cbc46c842f0f82 0x1cd438e872d1176)) (q (w 0x2c1d788370b42 0xbe41788011002a 0xee46aa86b7049e 0x33ac3d982950196) (w 0x5640a9815703ce 0x2c1d787b104f2 0x7b41768011002a 0x2b6c2c08c7482b3)))) (q (q (q (w 0x168439788d90696 0x5400583af106e 0x14bc6fd41e78022 0x55c5bf81e68773) (w 0x5435c82ed02a6 0x7b40ac80110016 0x55e336847d0f62 0x56600e847d0d81)) (q (w 0xebc41b81570f6a 0x19b4008800b002a 0xc344d18cca82af 0x229451541e78b66) (w 0x1bac2ce82f70e5e 0x2c1d7883702ae 0x23d20f6c011002a 0xbdc0f6827f01aa))) (q (q (w 0x1bac2ce87390c26 0x2c1d7883702ae 0x2aea0abc011002a 0x115c22441ed820a) (w 0x62c28586e8875f 0x345415385470a92 0x114407581050dce 0x55c19f833d0682)) (q (w 0x2cfc28786b68cdb 0x44c56d80730f57 0xee447687aa8f67 0xd0428387b301a6) (w 0xcf41d583310d6a 0x62c0ab839f074a 0xa21dcc2650b0a 0x5b41a6806f01a6))))) (q (q (q (q (w 0x185c319860300fa 0x6640c986010cb2 0xee437483a90336 0x161412f826518ae) (w 0x318458982a70546 0x324c07581050dce 0xcfc19e83310d6a 0x1ce4314867d02ae)) (q (w 0x166439788a511b2 0x5b433686da82db 0x1a4c33e88bb1986 0x1b042cc87390e5a) (w 0xcfc1d7883708a6 0xcf42248157067a 0x5b624d8157067e 0x1b9c082849b08a1))) (q (q (w 0xcfc19e86db061a 0x17321dcc16d02ae 0x151c2f886178b62 0xfcc74185cc8cdb) (w 0x1c7433685770ae6 0x16643978735114a 0xebc37388370616 0xee424c8c93020a)) (q (w 0x5b418283290656 0x55c19f833d0662 0xcc61c184d082db 0xee606780d30c05) (w 0x159a336c9fb0b91 0x8de2838503046e 0x35e23d5c4550859 0x12641d747b380e6)))) (q (q (q (w 0x1f3e04181328f83 0x267417d81671c51 0x268e22c8c1c91eb 0x28ae22c8bc90859) (w 0xcec35a80890d82 0xe940b68b99067e 0x9e40ab83ab073e 0xcec19f8a2a8d6b)) (q (w 0x2c1c2e24a2b82ae 0x30ea540c515137a 0x310a55dc1ef05ca 0x2dfe1358b198942) (w 0x2dfc4e580e713d5 0x2a0455d85c50be6 0xb241d58a2b0d6a 0x55c19f826b0b2a))) (q (q (w 0x296e52d8a818682 0x14b42978c33167d 0x171428689bc9577 0x16545408a5b046e) (w 0xcf41a082c904d6 0xe941d586b5067e 0x2d3c64749bd82ae 0xffc45a4a5b87fe)) (q (w 0xd045eb850d0d72 0x2aec35a89bd067a 0x2e6451586c10676 0xeac1cf83a502da) (w 0x15ec0eb4a8182ae 0x143435c834b1502 0xcec1a08abb17ae 0x2e641ff86b5067a))))))) (q (q (q (q (q (q (w 0xe941cf83ab02da 0x26f451586c102ae 0xd0472786e88683 0x1ad435b89bd0dce) (w 0xe7c1d2816d1732 0x1baa1a0c1570756 0x2aca35ac3410c1e 0x11f407246e7840e)) (q (w 0xd0435a86c108b2 0x3960ab833b067e 0x1e1c1a0c57f1525 0x1ba62a4895c8d6b) (w 0x1cdc4cf83490e59 0x5b40ac8b9892bb 0x55c1d5839f074a 0x39600c80e5106e))) (q (q (w 0x10e20acc4911945 0x11cc00b43ab8afa 0x124626283770b2a 0x6147378cd916b1) (w 0x13824dec4c519be 0x28ae1438a219442 0x2a06678841105d1 0x2ace3e58e2f1b55)) (q (w 0x16fc7204abb8362 0x21dc2a78be2969f 0x153c1f9880296ff 0x15f42bd80e89733) (w 0x3342fd40e98b92 0x2c446b080d88bf7 0x2262588c2990ece 0x10b2502c3ff140a)))) (q (q (q (w 0xa5c26ccc8d09b2 0xfe41fd8b349887 0x3186727886e966b 0x28a50bc25f142d) (w 0x3a12651c0ad07c6 0x15fc51c4cb3849e 0x1bd4309874704fa 0x314e2978c530df2)) (q (w 0x1b6e07e81030db5 0x103401e80390f55 0x140c1f584488073 0xf9c1f5844e8f57) (w 0x32066408bd699a3 0x32527c377149d 0x23b266fc47b08ea 0x27146e74ceb85e6))) (q (q (w 0xecc1ab4d158e72 0x34762628e808767 0x18f2539c2c914e5 0x303c73b44a5894a) (w 0x162c4944c0f898a 0x24a62f98dc908ae 0x22746c78a8f0875 0xc345544a8f81ea)) (q (w 0x363e23a8e1a9a73 0x368e1fd83f91c35 0x24ca6d5c54718ed 0x34f62a481931a7a) (w 0xa9c33a88a51475 0x2bfa6e4c30d0b66 0x17cc68b4c499892 0x13442c088b49a2f))))) (q (q (q (q (w 0x16cc51d87450dae 0x1fd429789b51c3b 0x1ede3db850a9c53 0x1faa70ace150a15) (w 0x2cbc6244e418642 0x2bfc382867d0326 0xc340c98ae68e0b 0x1c3c3678d3295cf)) (q (w 0x3f473e470f8886 0x1faa57fcbe10206 0x1bfc32f4b2f861a 0x4141674be18cfa) (w 0x130464c84f09893 0x41c07f86ea9933 0x396e6d187629a67 0x321c740c47f1c35))) (q (q (w 0x321e3b1878108ee 0x1372353c6a71b41 0x39f453c81830b46 0x386c2c783791c5e) (w 0x29e6225844f1222 0x41423f84bd134a 0x14b41f88d430f02 0x28cc49187eb0fea)) (q (w 0x115c3d08ae70372 0x1f4412787f70fde 0x12f422e8a789247 0x23346a1810508fe) (w 0x14b429a83f10fea 0x15dc6c988770fd6 0x1bfc38e8d3d0ae6 0x1fb43d087530eaa)))) (q (q (q (w 0x1fbc22b842f0ff2 0x248c3e8824f0fee 0xfa466782c49247 0x112c22781450b26) (w 0xc1418687eb020a 0x1d6433e89229467 0x1fdc22b8a331ae6 0x30543e049238f02)) (q (w 0x23123e0c58b198e 0x1d1448d86d70662 0x762198c4c10e7e 0x5f426e84df0782) (w 0x28ce037839283b3 0x2e1253cc26511d9 0x11220b2c1650e66 0x17b42c585a91852))) (q (q (w 0x1d645f087528e67 0x4740a14ae78bb2 0x305608e8e1a97c3 0x2e92614c24b0af1) (w 0x14bc4d58a3b0b02 0x71a5d2c7f5136a 0x186281850500c2 0x22e20e3c0c70189)) (q (w 0x386a45ccc8f1402 0x1034527847508f6 0x3f43754a0188a6 0x34f63348978999f) (w 0x17f273ec10508a1 0x1e02744c06f00d2 0x207c54a4e8d88fa 0x3a4e23b87809d23)))))) (q (q (q (q (q (w 0x396a44dc8af1135 0x3d47204e5b9d26 0xf841ef889a9c83 0x3a4e23087d087c3) (w 0x1f4274acc9f1979 0x10342244d5b9ab6 0x14bc6d04e9788aa 0x246c45d83549d33)) (q (w 0xd9427643558a92 0x3a6e1fe85810892 0x5c41a680230841 0x3a7e1ba838e9d3b) (w 0x355a596c0771659 0x12f26abc4c50a1e 0x251c20e4ea19cb6 0xdf42264ea381a6))) (q (q (w 0x9cc07f82c0889b 0x333666687189d4b 0x1a0460b83bf1b1d 0x1e84527849b075e) (w 0x1b2c4624d8f881a 0x1bfc61282a2918b 0x32743ac87530cfa 0x144c52e87eb061a)) (q (w 0xd9407588c50fea 0x10341d786811246 0x1fdc3f787fd0b66 0x225459e43af9b1e) (w 0x321c25883ae918b 0x1a0405c833c875f 0x1132340ce971952 0x40c667444d8206)))) (q (q (q (w 0xebc74887fe984b 0x25460a43af88fa 0x2a260ac1450282 0x114c1d74ccf811a) (w 0x363e2df8cbc875f 0x2d562f8854716a9 0x2dea748cb370fa1 0x159a74bc895114a)) (q (w 0x33342b94ea78476 0xf0c1b04ccd8a92 0x14bc64843c3806e 0x324644a88d90fea) (w 0x23641a5852f18a1 0x29dc0ea4c51912a 0x3aa62d9892a94ef 0xaf22fdc0d10bf5))) (q (q (w 0x389a755c5f10b1a 0x1462713c2dd0412 0x62c284850b098a 0xe3c2b68365037e) (w 0x3ab603981b71afe 0x6fc2b9818b13b1 0x6fc2a38d6493b3 0x44a6b2c24f1006)) (q (w 0x149c5c549f593ea 0x112c227859306ca 0xf945df4527820a 0x105c4974bbf942a) (w 0xa4415986069d5f 0x8ec1624eb184d6 0x3ad60d6877b1d67 0x3c26284fd0a0d))))) (q (q (q (q (w 0xabc14844fd882a 0x273a75bc26b05ba 0x13141758887050e 0x1054208858b0012) (w 0x13f428240c38186 0x131405e80c31d6e 0xf9c07f8a148187 0x3c2838505058a)) (q (w 0x9ac061859505ca 0xa2c43d42eb898a 0x3ac406e80b9110e 0xba416f82e505d6) (w 0x9ac26280c30b2a 0xa5406e887a8187 0x7dc0c084dd042e 0x5413584c5035a))) (q (q (w 0x179c753428b8186 0x2e405e82c50b2a 0x141428383e704d6 0xa5205ec4c50516) (w 0xa2e0c084dd042e 0xa2c0fb80fb1d69 0x131400a80c3017a 0xa2c2a240bd84d6)) (q (w 0x137c26e887b06ba 0x5540d8833d030a 0x9ac26285050a06 0x2edc26e40c3817a) (w 0xe842a282eb9296 0x13144c985950832 0xa2a208c0bd04d6 0x9ac262818110f6)))) (q (q (q (w 0x1654234841889fb 0x141c02f82c505ca 0x2f413584c50362 0xcf41d2823688d3) (w 0x7dc05e84c508d2 0x1512208c4fd0822 0x137c234c4dd06ba 0x131420889cf830a)) (q (w 0x3774283441189fa 0x10440d6855f1d6a 0x30e061826b098a 0x30c0abc1570f8d) (w 0x1ce44e285f88187 0x287419d44118b3e 0xcf40c285f989be 0x131428285030362))) (q (q (w 0x1f1e0618687017a 0x6145dbc0e50dc1 0x137a2fcc5f91bbb 0x16540c0828b0852) (w 0xb1436785e7121a 0x6c4283805f1d6a 0x2f413584c50bf2 0x30e3e380c30d0e)) (q (w 0xa2e26280bd0bf1 0xa2a214c073170d 0xdf46f5428b82ae 0xcec5be84688bf3) (w 0x5b43704469898a 0x13f423484df030a 0x17e414580bd11a6 0xcf2234c4c50186)))))))) (q (q (q (q (q (q (w 0xa2c05e84fd139e 0x30c23484c50bf2 0x54c3248cae817b 0x17e414580bd0016) (w 0x1e5205ec4c50186 0x124473c80c381b6 0x55c1be833d082a 0x24342e2415384d6)) (q (w 0xe8417285410517 0x54e1d0815288d3 0xc7c4c9818109c1 0x54c00b85c508d2) (w 0x165417284290686 0xcf407f8415058a 0xd940ab826b098a 0x1f941bb837d09f6))) (q (q (w 0x2f4286887d0a1e 0x1654209800c82a7 0xc7c48687a30a82 0x10a41a184e11716) (w 0xd940ab826b098a 0x21f40c2837709f6 0x2f428787e50a1a 0xbb45ed879489fb)) (q (w 0x2294270852d131a 0x1674214872f0686 0x9ac26284fd10fe 0x143443e818506ca) (w 0x54c05e850f0fca 0x13f606f803e82a7 0x171448681810d89 0x181c1628595023e)))) (q (q (q (w 0x131407f841501b6 0x2e2a08fc15704d6 0x37c14a82ff1c5e 0x9ac08f833d030a) (w 0xdf405e84fb02ae 0x8bc4fa411f8742 0x1e5c2d087390c52 0xef414a80cb005a)) (q (w 0x138451583c90a82 0xcf42ca818506ba 0xb1407580ff088a 0x143413584c5057a) (w 0x2f427d81570a1e 0x38ba08fc11f06fa 0xef608f81570a82 0x181e0c2835d09c1))) (q (q (w 0x3a9413582b11969 0x10542ca82e50b8a 0x13141de860702da 0xdf405e84fb04d6) (w 0x47e08f81530742 0x24ba0a9ccd909c1 0x5a1dec00d0826 0xcf2303c26b1d5e)) (q (w 0x131408f8607077a 0xddc1be815704d6 0x359c2028438823f 0xfcc34b869d0cae) (w 0x269c01383b307ea 0x271444e899f1b9e 0x168439c872d0e6e 0xd941dec24f0852))))) (q (q (q (q (w 0x212441e88191086 0x143c28684c90fb2 0xa2a303c11f017a 0xb940ab826b13d6) (w 0x24e401d8a208517 0x2e419e818501be 0xe9c60c85950516 0xaf453282c1142a)) (q (w 0x55c27d826b098a 0x1e2a145c11f017a 0x37c324c797003a 0x9641e18c308d8b) (w 0x276c66c823f09c2 0x61436282950c92 0xfa41ce8157067a 0x1b1602f8a1507be))) (q (q (w 0x1f6a0a9c28702a5 0x1b8600e85a11a2a 0x131415880fb0d89 0x13dc287850d04d6) (w 0xa2c08f80bd09f6 0x54c14a46c58c0e 0xe741b0864901b6 0x1e8e004800f142a)) (q (w 0x83410c80a30eed 0x2f427d850d1566 0x47424a813e8f8f 0x83410c80a691a7) (w 0x267c4d38e2f07e2 0x1f6c2cc87370eda 0xb141b287c7003a 0xcf402d80550d8a)))) (q (q (q (w 0xa2c3d1864901be 0x143c27d811f0c0e 0x55c262826b0a1a 0x10a442b4219817a) (w 0x32d42e247c78fb6 0xe8420c859505ca 0x37c10c84e106c2 0x1e8c32486c5058a)) (q (w 0x13ec08f86070516 0x131413580bd0a1a 0xa5417f8e2e8433 0x55c28686490432) (w 0x1b141628607023e 0x34ec13580bd09f6 0x13ec13586c5058a 0x21f210cc0bd02ae))) (q (q (w 0x8644238855003a 0x47e05e850d023e 0x17c10cc0fb0679 0x6140c08e2f058a) (w 0x3ac1d5428b84d6 0xbb44ed85cb1106 0xa2c27082950a5a 0x9ac262879501c2)) (q (w 0x1cb444e872f114a 0x1cdc4cf838f0686 0x1cc1b2811f0b3e 0x143c3f2815709f6) (w 0x215405e850d10fa 0xcf41af81528757 0x17c50a839d01f6 0x131418e82bd058a)))))) (q (q (q (q (q (w 0x55c27d811f04d6 0x26f410c4153817a 0xa2402f8a15073a 0x143413582bd058a) (w 0x2f40ab84fb023e 0xcbc64b838e8433 0xa263f187e700e6 0xd0c144824f0efd)) (q (w 0x7dc0c0821709c2 0x276c10c830505ba 0x143426282ed02a6 0x2f40ab83650a1e) (w 0xa2c5f941538756 0x93c10cc26b0efe 0x2f40ab84fb0a1e 0xa260a983ab023e))) (q (q (w 0x2c1410c8c6d0779 0x13242d087350e3a 0x55c27d83650a1e 0xeac08f841b017a) (w 0xa2a10cc28902a6 0xa2605e815709f6 0xa2414a80e10f2d 0x143413581530432)) (q (w 0x2cea0a9c0bd023e 0x89c0d080030092 0x14b431d861f0ae6 0xecc27086970d3a) (w 0x373c4d3815b004e 0x27144cf871d0cd6 0x1ce439b87350c52 0x93c03983430b42)))) (q (q (q (w 0x54c3ed88570f8e 0x131427284c90532 0xd94287850d04f2 0xeac05e811f0836) (w 0x11ac1e2800c8007 0xa2c27041539cde 0xb14248835908d2 0x54c19e80ff19e2)) (q (w 0xdf41bb840d0b2a 0x131427d811f0006 0xe05e815704d6 0x3aca08fc4ad0b89) (w 0x9ac0fb8c69035a 0x1d6a0a9c00302ae 0x12bc2f784b9015a 0x138431e83210ab6))) (q (q (w 0xbfc104821500f6 0x60414a85c5042e 0x33c4540847302a6 0x2405e850f04d6) (w 0x131451780dd001e 0x7dc5618c6880f7 0x3ec03d41a185be 0x8662e08a4480f7)) (q (w 0xa262e283a70acd 0x142c14485bf11c1 0x28ac737833b0362 0x60414a82ff042e) (w 0x9ac26281e503d2 0xa2e03d800302ae 0x13141358bdd0b29 0x61408083a485bb))))) (w 0xb942b38295058a 0x86416e81ef05be 0x1ec00181570a16 0xb76262826b0b2a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1040457421360128181),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,85771705958532),(14,8120885333),(20,130868728892618215167950853),(21,936845489248256133),(25,936830645841281160),(26,125355601207437),(28,1121514519010779269),(35,103374594950219899986845703),(39,7674638260567641563276),(48,71939646596776408280121521),(49,69823804943402543954854023),(51,15348082927576656674823),(53,1333091880732508167),(61,8523427203478751453331),(68,761166616981053492),(76,837764099563708551),(79,113260906021007),(87,4685981958109397442613),(89,155037179535383),(91,124824616366432827151122451),(93,122055791108238),(94,1044962122512392373),(95,136353267556472),(97,99515802738800),(98,76775128419706258697986203),(99,117661972979867),(108,25389877416323669033009156),(114,80273342496881),(116,208914457862229),(123,1842018981268070406),(139,155037515333659),(143,1130526116647985338),(145,113261778542644),(151,779215654804922503),(154,5792975780109901430917),(164,421967749017621098016838501415330152333316),(165,631419546256495266526410383522),(166,222108194734179),(167,224307217989731),(168,66524010659876),(169,69823915529300741966889110),(171,163),(172,986407080080064647),(178,3984951637362918891525),(181,10773132750418941878276),(182,968354193227153521),(183,762659319474357768217977749508),(184,10773348927599370608644),(195,810742502202318980),(196,68915560935102388437680260),(203,130881457555906122228359190),(206,262460819745340580137078677510),(207,36573769570976976991485972),(208,41709214171406565842697991190197141666),(217,819750800968704134),(218,1035923583082487942),(220,4685981958111746572329),(226,9187505485982911357012),(227,628941852161942732933455650971),(235,3984951637365402255428),(236,8560320698773063147653),(237,810745251316965428),(238,140204511453359),(241,1806001728584532012),(243,115466436739914812774383671),(245,115154353777909426801123369),(246,67103315912816914985099409),(248,1819524075560099884),(249,117110337724468),(250,207266130042957),(251,102266259734690),(253,123314344715807602564980802),(254,2150158270771006118243477641109550),(263,4685981958111746293808),(264,71335183677961894102368397),(268,631425288654138442612059979938),(272,13209264929289064030255),(279,7674620246167789863048),(283,9371990951566763475142),(284,860283745827127432),(289,1819512527466668073),(292,1333121018059104264),(300,11879645328),(301,1026939476591943827),(308,9371986446864738533545),(315,1481731012152557588),(320,589387837002693854732814973197721404506118),(324,1144052310101934254),(325,5091456808033581441277232514703508),(326,1121523313090568342),(340,210015244501039),(347,1932092074602184724),(365,126941712344346214680379418),(366,4685803659364576923345929565946004),(369,981889732597473426),(371,105015844151461),(372,124258908332187),(373,71335183677961896250146997),(378,1387164214124494893),(384,33249260460539738191224854),(394,38085074311363111413989420),(396,77077802650513628523192454),(402,1144045709810942134),(403,7181353014),(408,14056914439506230026321),(411,188022797295683),(415,950348591616016516),(416,8120664115),(420,15238487854838012633143),(425,11363685274753373192237),(426,15237582624166085443646),(427,11953940565911115702276),(429,34156213174254881468891177),(432,116561924366468),(433,8412652158497456267406),(441,56630687752199),(442,12027736550504854511622),(447,1121523314164293758),(448,126457663250566),(460,572004987136761911),(461,15053020595190753755202),(463,923326993851793540),(465,1878068120661958733),(468,544997684231839829),(470,126457663250575),(471,968391029953650740),(473,11953940565911451246596),(475,1540278906819895303),(476,1824004582758588422),(481,14228693133),(483,4685981961960037007408),(484,1941645),(491,1860056472676393039),(493,572019280922140680),(494,572019281996005463),(496,77380661294731738014687439),(517,14757823148216879308818),(520,66523205255204),(524,981902380739747986),(532,66525151658025),(536,13208364209366274596947),(537,6288121451134050686827150770102322),(544,463926292795531319),(547,14966907031),(550,1040450275608510599),(560,92915846799445),(562,1878052727767580698),(563,1153040265822920901),(566,102265051635858),(568,4685743240939995267092),(572,63140804533556802054149174274742968366),(594,8449613206687674122437),(609,213861857525859),(611,15436906723),(613,1603338098971279396),(614,572019281996062790),(615,1711423388368994341),(618,62129185661010),(620,8597155632980245651604),(627,1657394489444892719),(638,59244043621148172366184581),(639,209462670016580),(653,572023680713678910),(658,25502408757),(659,886432171481282706975266553959),(660,262474118076930293647676858374),(661,122060220833975),(664,114859317102700197465989140),(665,3210012724991399206932),(668,65804250032558405567460275649184743465),(670,208915397386285),(671,13429734148748914294828),(673,15906668748),(674,15906472108),(683,13503521126143398363182),(684,13503584176538181550126),(689,139654017630382),(690,77380661294731186580938902),(691,139654017433774),(698,911213333594141958286417928200),(707,1945622115810689074),(726,1333122118241878057),(738,139654822838458),(745,68623971448030684283894035111118954518),(749,7748194942240954539450896461873196),(752,141304090321071),(763,1751936540138848260),(764,8560329705974398378119),(765,1769950940997263366),(766,1787965337157812228),(767,8560320698774472663204),(768,1751958533056086060),(769,1823994134176776196),(770,99140329878559292205432884),(772,229252201357332),(773,463918595073040422),(774,1873531533537984534),(775,696373),(776,63477573957288180182837350397078986774),(777,3547445),(778,1860056471401062438),(779,25503424572),(780,3318029),(781,14646976032994075500562),(782,1612345298024325127),(787,3514649),(788,3547417),(789,3186971),(791,3318043),(792,3350811),(794,3252517),(796,3350821),(797,3186983),(798,1031444175731146949),(799,3252519),(801,3350823),(804,136353804419157),(805,972895731307806868),(807,508962287257034793),(808,124826092160020613624643610),(809,126035017979635242799349786),(810,1783483730447679532),(811,14352044320389790793794),(812,1819512527466643500),(813,1842030525603495980),(814,2271773491464582780508344156209156),(815,108210298332287599078989862),(817,14499618272979467206722),(818,14942340130748496445506),(820,3121273),(821,162730942472230),(822,940871306263756782623368101934),(824,1117012568382251128),(825,2548009),(827,1400689311288770615),(830,3547447),(831,1121500773102297223),(832,75263823593770421912248452),(833,1878068121400131634),(834,1148548762098712766),(835,127558852722851),(841,3547457),(842,3187055),(844,3252549),(845,3318085),(851,1481746407060275241),(852,3481929),(853,98963563388949),(855,1896082519909613618),(856,3318111),(857,14610298737421724516418),(858,66524480446484),(859,756685010740740136),(860,1026900988382969956),(864,954843394345042004),(867,1148539963320803478),(869,1616862092798517349),(871,139654017376430),(873,3449175),(875,3449189),(877,1144032512986611838),(880,7895963134811244462116),(881,963850593599782998),(883,1031448572636569773),(884,13208440776058034995287),(885,810728206269186100),(886,80274013601924),(888,1878060425020088388),(889,62129185677397),(890,3481957),(891,262470492295739762522475110406),(893,2941225),(895,3449191),(896,3481959),(897,5963283469650676715366618245554181),(898,38387453520386983515840553),(900,1040457421158686884),(903,5152306513329225642186313446121638),(904,13540387581146570522690),(905,6789217066326523355284),(910,3481969),(911,1121523316177961144),(913,1860053722890649650),(914,51177427936563469212387987540404125700),(915,51177427936563469212387987541813526534),(916,68915560935102388437680265),(917,8560320698774942482564),(920,544997684701601840),(921,5192928283219313987066473135718574),(925,8560329705973257527465),(926,15906414764),(928,15237506057473788264470),(929,69825297309751),(934,3137893),(935,463926292795531286),(942,1000371018179327176931267133493),(943,140202699489415),(947,1491011),(948,9408969982265559056532),(957,8781695141208258961583),(963,544968543817842708),(969,70126220505434224914317367),(973,1148554809681158360),(975,1040449722765156487),(978,15906414781),(979,69521425955105635693084806),(980,544968543952085012),(981,574474002033400409435856822470),(982,1400667318572466196),(983,1121514516997644423),(985,1261054628465025046),(987,911193692718942752470580691024),(989,972894631593811989),(990,9408654724793481052317),(991,11363649242107861958661),(992,631425289318279795305568993495),(993,1035926876180766772),(994,14094316844858177626215),(996,382851053672497160),(998,1337602078235050020),(999,6936754980772325261457),(1003,119998505593084561080893444),(1015,1035926878865449012),(1021,1612356293946564646),(1025,1657386792661942313),(1026,1144039658134085701),(1032,792375319181330021054232731685),(1037,959367338091946117),(1039,12080873533),(1041,522466313918402277334697787524),(1042,25502253109),(1043,153933104447495),(1044,14315123807345938309124),(1045,70126220825223339737153670),(1046,1878047778421571637),(1047,1148536114761842854),(1049,1720444882952609847),(1051,1116972980930379896),(1052,999919528296767623),(1053,26297272802364131995992084),(1058,186922681139205),(1065,17614319690372888063741565640026431525),(1071,2150187974379703077300932383662086),(1076,1261055727171174407),(1081,14905446623357811671084),(1083,1657386791655301168),(1085,8560320698774942154901),(1089,1040432131183337622),(1090,828761848849604741),(1091,855785096552554646),(1092,999903581418184846),(1093,210015244501054),(1094,1540282755446382614),(1095,9371945888629166096526),(1096,1711554782625964100),(1097,936862533826240647),(1098,3416421),(1099,34156213174253781957345348),(1100,1387155418501275701),(1101,633902377916765230322947842246),(1102,3383639),(1103,3210102802482377187336),(1104,108210298300744259275636758),(1105,3383607),(1106,3416445),(1107,421971238626495623837783361260723659489286),(1108,1153058409375260841),(1109,1071984270166614182),(1110,14093884496544566927422),(1111,1153061708313116883),(1112,549494685581328444),(1113,140754200223928),(1114,549498534945792082),(1115,1396149973036736534),(1116,391859900516737044),(1117,3383679),(1118,3137917),(1119,846776246285262988),(1120,4501514521222941474857),(1121,572019282331623504),(1122,1878063173933506628),(1123,69827109437502),(1124,14021128839616258678852),(1125,1148538315932745878),(1126,32040039506532928642973762),(1127,3121461),(1128,1531279404347858985),(1129,120407060562062),(1130,1148519072331514006),(1131,1148519072331612310),(1132,3416405),(1133,544997684097491004),(1134,3449173),(1135,136903627784342),(1137,792713258406576209),(1138,940872515005181023456139509826),(1139,1720444884831944759),(1140,1153058408301519029),(1141,3137857),(1142,2150098843603716459575852614696964),(1143,1715941284600668222),(1144,1387138925356941332),(1145,1724940787072729168),(1146,14020912666833674739757),(1147,1607847196626649136),(1148,262470492037476332793191841836),(1149,38387564016181300592812052),(1150,846777897163399315),(1151,15237433991081509568534),(1152,544965795038658580),(1153,1044962122310688903),(1154,3416373),(1155,25692699239112873404039188),(1156,2924885),(1157,3726683702385613021204),(1158,1148522920622260386),(1159,3514709),(1160,918843738142515350),(1161,3449209),(1162,1012738319093439253098075930628),(1163,140204511797431),(1164,188022327394323),(1165,3383655),(1166,8486502186286723874966),(1167,950360688727212182),(1168,15384967400829514850324),(1169,5050889510830653109793233897922612),(1170,1026919677798555669),(1171,4501491975733792620564),(1172,140204444410039),(1173,20737638460),(1174,549472143445098516),(1176,3121463),(1177,1396185707164614694),(1178,2531625),(1179,7047484998006233858196),(1180,846777897163571333),(1181,1017933926738911410),(1182,170982246285372),(1183,2271904730338006202848682145497134),(1184,140204444598462),(1185,314473646385412919117069566022),(1186,3449161),(1187,32039670540121858879045636),(1188,25503309946),(1189,1044961022799610052),(1190,4685981957009483161641),(1191,3449129),(1192,27985395772),(1193,8560320698775009591429),(1194,1387141674270367780),(1195,114861087454136391097090084),(1196,828762948898160788),(1197,2793801),(1198,1697926335664152631),(1199,1396149973036736550),(1200,188023401275411),(1201,9371945888628964769934),(1202,1396161518378606630),(1203,1603340847750471748),(1204,828762948898046100),(1205,1126024165750956215),(1206,3121495),(1207,3514711),(1208,1400667318371532822),(1209,140201625510042),(1210,1148555359436914863),(1211,9187302802008508219542),(1212,25502408812),(1213,1396214294936739878),(1214,27649851452),(1215,169330495381557),(1216,235301193048117),(1217,187472437239861),(1218,169328347856916),(1219,125356540272694),(1220,65969227100266819955277148344132378645),(1221,1396163717401862182),(1222,208915732987964),(1223,140203706269883),(1224,3984951637365536497717),(1225,1148555905367113890),(1226,1333127614860410888),(1227,1130507972356915223),(1228,14093884496544566927454),(1229,208915397484589),(1230,1711434936193818669),(1231,3514697),(1232,70126147164364328347664516),(1233,140204444393656),(1234,120411020517526),(1235,180325276237865),(1236,186923755413524),(1237,186923755413586),(1238,13134590743870720876585),(1239,911223009391568946601518563369),(1240,9408915964910768808070),(1241,180324605132841),(1242,1026919676791791668),(1243,945824577910313307724025806892),(1244,1026920776303419446),(1245,208915397189701),(1246,5030609579222626515573783680680069),(1247,819754093932625941),(1248,186926976639044),(1249,846777897297813668),(1250,3547433),(1251,1860040527677186103),(1252,5071174386037333283627667668836502),(1253,8449437548707872874653),(1254,1121496924677243028),(1256,1044961022798503973),(1257,98967321485352),(1258,9408965503957450866838),(1259,66527701934100),(1260,61150491973822813080957092998769090568),(1261,851279847053607069),(1262,229253879201852),(1263,169876023050248),(1264,3984951637364395507720),(1265,1044962122512515238),(1266,2924841),(1267,1121499673590669445),(1268,92370050818182),(1269,828761849185280148),(1270,140204444549335),(1271,98966516178965),(1272,1121499673590669476),(1273,9224227824150620029085),(1275,1121500773102297238),(1276,1531332180906229780),(1277,34156176199688194714189870),(1278,1720444882952634419),(1279,1657386792527716400),(1280,1040449725718233140),(1281,28992069692),(1282,3210116313280722427957),(1283,3481897),(1284,1153058409375260853),(1285,1148555359906676919),(1286,1950105371452784676),(1287,75264155684703895750516887),(1288,17047396478),(1289,1396220899052937238),(1290,117661570228358),(1291,3209981195944777252884),(1292,1396146124611698710),(1293,103374594950228148538884118),(1294,8560320698775009263749),(1295,17046683732),(1297,27985395820),(1298,208915397443637),(1299,10920927384338228887560),(1300,7674638263315883761806),(1302,122058542530583),(1303,1126024165952250003),(1304,936857034120347781),(1305,180325276221445),(1306,1387176309423513620),(1307,1121523316177813670),(1308,1711434936194211900),(1309,208915397484645),(1310,122060220833942),(1311,210015244501047),(1312,9408839394920540651670),(1313,572019281995685929),(1314,631419243840446821342454792354),(1315,13825712275),(1316,1031448573240705188),(1317,549494684440174633),(1318,57732997112675917362274437),(1319,1040450275608510671),(1320,120411020517574),(1321,2810153),(1322,9408961000904961892502),(1323,140754603163838),(1324,1031448570488528965),(1325,3726634162789846163476),(1326,1121523865061089449),(1327,38387896273771052065546287),(1328,229255422976036),(1329,60150848751903525773131908),(1331,846777897162416149),(1332,314470321470415540720478142508),(1333,126037453499358650271703108),(1334,9408875406123427233942),(1335,108202661326193491427246103),(1336,70126220951341721758015622),(1337,1121523864993980597),(1338,1148536666665402518),(1339,71637415020244223690834056),(1340,2150098842696874520912291057254404),(1341,572019280922140720),(1342,4685981958111746293798),(1343,463918596079403028),(1345,34156213174254881670037540),(1346,1531279404348096589),(1347,140751985631440),(1348,1071983720074371111),(1349,4685981957011160924196),(1350,828762948695810071),(1351,124830151204916428565831735),(1352,8523251547150365376687),(1353,8188272700),(1354,8523817020),(1355,732948758531360015135107252228),(1356,1612398074918617126),(1357,67102135280663800927461526),(1358,69827109306430),(1359,846777897163235461),(1360,67103316034428400521511079),(1361,1035944471051493460),(1362,1035945576267300947),(1363,117655261208647),(1364,4685981958109129048112),(1365,463918596079673364),(1366,1022420481855627428),(1367,1022418282630906004),(1368,1148536666665304214),(1369,74960153139684088222875768),(1370,6789226075723526119559),(1371,8523224525002509566087),(1372,1612349146651090982),(1373,614088081703954938262115614840),(1374,103915594285212),(1375,8449437547608159715461),(1376,1715930838569099349),(1377,1076461478293684399),(1378,828762948898250902),(1379,1612349146651205670),(1380,828762946816958503),(1381,13577375657532561612848),(1382,911200947159412255368883830832),(1383,9664077865),(1384,824244503850303620),(1385,1842008535035191302),(1386,1612349146650828807),(1387,97318457376933),(1388,25502408764),(1389,1531279404348096532),(1390,1031448572636012581),(1391,62870636653088117823225992),(1392,69823915520293541906776200),(1393,116558702747783),(1394,71939646596776408078729384),(1395,38387896273771049448300582),(1396,1071984270167023814),(1397,210015244632126),(1398,93701196901639459355156502),(1399,1130533264211607716),(1400,9445881505701738938530),(1401,881501563282706316697627066372),(1402,2150190453584585897409895756611588),(1403,1333157302144147492),(1404,1787965339640979460),(1405,64079746868077093224218708),(1406,1130522268155822230),(1407,8523395679932774629508),(1408,277331515939669825596911108140),(1409,76775312972715938335236246),(1411,140204444549304),(1412,118209647976595),(1413,1396149973036711957),(1414,66526292500501),(1415,93698687811147172499873813),(1416,767549121592844646420087619588),(1417,170428463505427),(1418,544961945942671368),(1419,544961945942654984),(1420,77380661123576807749419170),(1421,103374594950228149008785430),(1422,572019281996062807),(1423,1720444882952773703),(1424,999917327528108167),(1425,1026918033095172228),(1426,1878056575655444533),(1427,13208332681418425950249),(1428,1612358493171146819),(1429,13208440776058035019846),(1430,7674638261116860506245),(1431,819754096751271988),(1432,1477236208819634217),(1433,1121522215793647785),(1434,1144034166146474110),(1435,837766848812695697),(1436,1261055728110698504),(1438,1603343596663906372),(1439,1026940575633997924),(1440,25502244924),(1441,1711437684973281340),(1442,114856365533520330727522364),(1443,186922681647127),(1444,3113067),(1445,25501859899),(1446,8377269068685465818510895134269462),(1447,1148542164492001458),(1448,1117010915222388856),(1449,1720444884831576111),(1450,631424986090479973706251468880),(1451,74960337625144171764678804),(1452,9150431836806961201300),(1453,14094708658021262041135),(1454,13134568224769045602309),(1455,33853834064321745236099138),(1456,195720251220004),(1457,66527097954324),(1458,229254953082957),(1459,3113019),(1460,38085074455495893286748226),(1461,1711563578249191501),(1462,126457864577158),(1463,1612345298024915023),(1464,1396170314471628822),(1465,1603340847884836932),(1466,841833382890235757127981498374),(1467,210015244501051),(1468,1819512527802261548),(1469,14021128836867009577020),(1470,108312969494662),(1471,14094969866803542089776),(1472,1333088032240345093),(1473,1540287703248683030),(1474,1333121018260430853),(1476,66525822746632),(1477,968378385771675814),(1478,972895727079120967),(1479,195720251220053),(1480,1720444884026376251),(1481,122060220833990),(1482,1711554781082427469),(1483,277332120402588641210264829996),(1484,1657394489444655145),(1485,27985436732),(1486,186923084324932),(1487,8523817013),(1488,180326685523973),(1489,1607807609510068232),(1490,102767107193256102125543476),(1491,999917878961037335),(1492,7674638254518985408645),(1493,8412688192243149996164),(1494,1603343596529541197),(1495,180333263233032),(1496,1026940575633998021),(1497,68916815471344631917691028),(1498,2941239),(1499,9798992004),(1500,187471430713385),(1501,1148536114828992690),(1502,1148536114828992693),(1503,9408965495159814340742),(1504,1463706163987136516),(1505,1130504673687797908),(1506,999917328869679127),(1507,950362887817699476),(1508,117110136283270),(1509,1950128461331210262),(1510,564557484106178380711255556244),(1511,7859209291242790887558),(1512,4685743240939995267094),(1513,1040432131384615062),(1514,89467521238487166968266793),(1515,70126220951332925597876358),(1516,131407076245695),(1518,17047707834),(1519,186923755462741),(1520,999919526551462030),(1521,210015244632158),(1522,936845491261546636),(1523,1040432681274720431),(1524,64382089111547529435299997),(1525,792713258406576263),(1526,7674552685026553741448),(1527,139654017458350),(1528,15053002578593220976646),(1530,195719848542285),(1531,1396198901773951026),(1532,99143944944950097314693188),(1533,1657386792527724605),(1534,1396172513025081391),(1535,1531279404482338836),(1536,188571949088836),(1537,4827787959671130380271401805692950),(1538,1148538315999994054),(1539,1076487318427582614),(1540,1396163716931960851),(1541,186922681532421),(1542,8120852540),(1543,9187550532977523728510),(1544,9408961004756541432034),(1545,131407076188294),(1546,549707039670082670407407771700),(1547,534854480019739119655786397847),(1549,8377090783557078043452415968731206),(1550,140204444418232),(1551,1603343596529418276),(1552,77380661420841873899577478),(1553,1477236208819552264),(1554,968372886065676340),(1555,508962289807294517),(1556,13577312604387119833129),(1557,1612350795918622799),(1558,180872884330534),(1559,572019281861673008),(1561,1121526065091354820),(1562,824251100920053800),(1563,6678478045741919027240),(1564,9187519006128649724039),(1565,69520245219352135872135336),(1566,1153058409308528824),(1567,66526158225428),(1568,591805464999363113123472277638),(1569,576945348160505232766885339284),(1570,3800484189481279455252),(1571,1121523316176773159),(1572,968375636791197847),(1573,25502244917),(1574,8449437547608159789189),(1575,1040432681274720391),(1576,1878063173799157780),(1577,4169428086949341995044),(1578,1531276106215890964),(1579,1878068120527716429),(1580,1540278906820018231),(1581,8120918076),(1582,210022761488511),(1583,13503584176538181550119),(1584,9371981886633818906665),(1585,1126026915805282482),(1586,1387141674270367764),(1587,62129185398825),(1588,71939609694265668510605484),(1589,7268863942938726662278),(1590,8120721449),(1591,572019279579766837),(1592,231452902572100),(1593,71335183677961894102442152),(1594,544997684097597508),(1595,140754603065534),(1596,1121523315305283753),(1597,1153061708312993982),(1598,63478284034711521827191134588122882070),(1599,66526158405700),(1600,70126220951332925597876375),(1601,140200551743650),(1602,968391031967482004),(1603,1153040266292527156),(1604,1040457421158785193),(1605,33853834064321745101840450),(1606,972894631594926228),(1607,1261055728110870548),(1608,126038929220832764056993812),(1609,1148536116573946006),(1610,1612420065151172678),(1612,3800484181234002763814),(1613,1860056473280430135),(1614,1720444884832075831),(1615,1153058409308528856),(1616,140204444549336),(1617,932341889620869256),(1618,1148536666665402503),(1619,999917878962151559),(1620,1121518367436087431),(1621,9187523510829668032647),(1622,1040453574143393927),(1624,999919528296767638),(1625,1441214007326711849),(1626,1148518522240155798),(1627,1396185707164614678),(1628,1396185707164639254),(1629,1657386790648406055),(1630,9445881521098660233422),(1631,1950128461331185702),(1632,1616862088905768998),(1633,175929444253741),(1634,62871780360216891752513671),(1635,1130525566757953671),(1636,7047480483959836647565),(1637,1441221703773904944),(1638,38387564223370526038982704),(1639,936845489248239751),(1640,1076479072627450006),(1641,591805464999363113123472277637),(1642,1396185709312139317),(1643,140754602885328),(1644,15906472125),(1645,14647106646730057334788),(1646,1603340847884836949),(1647,14295875717),(1648,25502367789),(1649,981901280825409620),(1650,139654017433777),(1651,140754200363221),(1652,71335183677961894102401192),(1653,17613609734229285804612571495567343620),(1654,1040457421293019305),(1655,208915397484621),(1657,1860038328989499447),(1658,12544168821176234729492),(1659,9408884439714383716527),(1660,8560068465856640852101),(1661,8449626711987856973988),(1662,16040902799),(1663,13909236889828251312135),(1664,71939609662750368669941926),(1665,999917878961578119),(1666,1603336999258464292),(1667,136351858475049),(1668,127008090284179),(1669,1477240606530576454),(1670,279808000370424893023302664236),(1671,1720444884026613847),(1672,1387137825644060713),(1673,14020570457042058510458),(1675,9408961000907579482319),(1676,2576128491667288936085707345477676),(1677,32039855025580842439712786),(1678,1121523316177797284),(1679,209461126332464),(1680,140204444410040),(1681,119860794368133),(1682,544994935318421572),(1683,26297272892443271704682516),(1684,484580037223544979833145699940831188074540),(1685,126452360929359),(1686,252559716987521837668862312452),(1687,2150098842696874529921138170052612),(1688,1612345298024448007),(1689,7932924209393097015348),(1690,1071983720276615337),(1691,51177570019895351799639026285452345350),(1692,4685981958108994789424),(1694,8523817068),(1695,124833028351988749761298454),(1696,4464607518425262374934),(1697,999917878961954963),(1698,11363649242107862130708),(1699,999890936833097863),(1700,116558701961237),(1701,1121522215793655977),(1702,549710667369995814319500083332),(1703,8707908163811694452869),(1704,13909417055807471452239),(1705,1540282755446358095),(1706,846777347407683748),(1707,1040457422433755271),(1708,77078245444448234050519202),(1709,810695767387177000),(1710,1261054626384470024),(1711,13134536697925339521029),(1712,1396163717401862197),(1713,25502253115),(1714,7464659664470876563976334306779144),(1716,117661570228361),(1717,10920927384338698674184),(1718,1071984270166999175),(1719,210015244632123),(1720,208915733028965),(1721,1720444884228038718),(1722,4685981958111746310192),(1723,9261337508720391168169),(1724,1261054628464869384),(1725,1144007222541082709),(1726,207259418394632),(1727,180325276221481),(1728,1130507972356915350),(1729,1612349146651090995),(1730,207266465587301),(1731,10920936392637465042952),(1732,6937158558450904536755311070560278),(1733,4686017992406860439614),(1734,1540300897656692758),(1735,9445881510103007060174),(1736,208914457518133),(1737,1657386792662114352),(1738,10920756244804012417032),(1739,1540282755446136851),(1740,819750800968704151),(1741,9371945897975350673543),(1742,131406002446487),(1743,9408884439714182652111),(1744,1657386792527724585),(1745,981899629812654132),(1746,1697904892972613687),(1747,11438314421428945076231),(1748,1121515618052923526),(1749,140754602672239),(1750,15237582624166085582910),(1751,6004321182253595136336352428212229),(1752,1035941177348726927),(1753,140204511707326),(1754,1153061708313116735),(1755,1040435979809628329),(1756,10773132750418941878293),(1757,932349588215644310),(1758,1603336999258267693),(1759,208914457526331),(1760,314468810017979606455774847022),(1761,1319612968828518444),(1762,25502253147),(1763,311994441502579288907440308268),(1764,4685981957009147478038),(1765,186923755429973),(1766,8191322751510926254246),(1767,162730942472228),(1768,15237560097920202022971),(1769,544992185599803414),(1770,11363433067675876753413),(1771,126035018141784072717393970),(1772,2576170584952838601561957374214188),(1773,1441214007326769193),(1774,1031423831544316038),(1775,1148554809681158351),(1776,936828446482432135),(1777,70126147164344535259332741),(1778,1720444884228038750),(1779,202317723689001),(1780,17614360255192095367082413534394785831),(1782,1333091880732368901),(1783,950363987329343654),(1784,1657386792527716423),(1785,1387137825308483604),(1786,7305658333200229924999),(1787,1720444882952626235),(1788,14610330271413866733609),(1789,25502253107),(1790,1477224662940442631),(1791,104465954168995),(1792,1477228511097069575),(1793,24696938537),(1794,180326282944580),(1795,196821105041475),(1796,10773389486384832880644),(1797,945894393560868001294238335014),(1798,1842034377115516977),(1799,631419546256301607894142754978),(1800,631419546256306113692793381026),(1801,981897982156128310),(1802,77380661366797578859495590),(1803,6752319061932744146996),(1804,101167352012950),(1805,981897982156111924),(1806,4685981960860525568068),(1807,981897982156013608),(1808,113812205387921),(1809,59243416400319521383055493),(1810,792729751416569992),(1811,105016045478050),(1812,8412526015371054587956),(1813,14315123785353289572356),(1814,1031427681043259561),(1815,105015642783906),(1816,59157582676319694354885823030234365956),(1817,119860593524892),(1818,6752319077325906935860),(1819,13577312601638340788271),(1820,77075920906969478210011286),(1821,10847144917140509089798),(1822,1387141674538803220),(1823,8523251547150365376681),(1824,9408699764082584485911),(1825,32039855016569794759639046),(1826,6896281735733863701920082846433286),(1827,14093884496544566591535),(1828,1720444884026351671),(1829,1116993323036344440),(1830,463918595073040425),(1831,56630687752233),(1832,162737384923172),(1833,65894242622850078675615876),(1834,153941627289608),(1835,8781650092566125265031),(1836,1477237308465381417),(1837,14027227188),(1838,9371990951566763212966),(1839,999912929481670801),(1840,103915728519336),(1841,14093884491596093415511),(1842,99143871148965503710101574),(1843,7785350246907816067204),(1844,1040435979809603719),(1845,124825649622825273462874167),(1846,4686017986907825815607),(1848,1711554782961508429),(1849,272377941987911969985345806358),(1850,1144014372185038888),(1851,1121527164602982598),(1852,968374535534575763),(1853,999917878962077875),(1854,999917328870719671),(1855,4685981957009483161648),(1856,981897980545310772),(1857,4538408008819061309486),(1858,175926021627952),(1859,4685981958109129048105),(1860,218257487446025),(1861,140202162692246),(1862,14295662644),(1863,75264155698221293917028518),(1864,56221692237172996280057896),(1865,6641305295930400342056),(1866,633902378359608692429211500750),(1867,1878060425019949116),(1868,1657386792057962537),(1869,108207052182773762571952211),(1870,841887481988622120654861598757),(1871,812187196989031196101783388166),(1872,1153043564894519348),(1873,841831266384576189692098289670),(1874,968375087236694163),(1875,139654017433791),(1876,20737679420),(1877,77077802650515278864507046),(1878,6653363285463187350857177060900905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31a416f8ddd0529 0xa2c16e84f90362 0x165403d8003017a 0xa42145c4c504d6) (w 0x165414589eb0342 0xc0ab826b098a 0xc0c2408cd88343 0x103c31e828709c2)) (q (w 0xa540c28e66850f 0x7dc561855f050e 0x9ac2628c6902a6 0x68403d800302ae) (w 0xd642628a48850f 0x1f6c4ca88548517 0xb7e0c08cfa85bb 0xb962b3890d1cd1))) (q (q (w 0x55c13581b10a16 0xa1c0f7839d0006 0xa1e262835905be 0xa1c19f81850515) (w 0x68603d81570342 0x55c13581ef05c9 0xa1c0808152850f 0x38c1cf81b10a16)) (q (w 0x1ec00181570342 0x13141ac82df073a 0xa1e4868ea68343 0xa2e0098b4f1d4d) (w 0x1e5a172c8c71421 0x156c172830388fa 0x68413583050516 0x13140d8850b0a8e)))) (q (q (q (w 0x39a405e850d0006 0x2d3c009428b84d6 0x38c4de42e58ab6 0x14340d0828b176e) (w 0x138203dc07b017a 0x61401d8939042e 0x2adc4438bb7149a 0xee13584c5020a)) (q (w 0x2afc5db8107156d 0x21fa01dc26b0076 0x151c18288c7196a 0x9ac262850b058a) (w 0x276c3ca41a18006 0x6b40de815b052a 0x1cc0ab826b0316 0x2e2c15881a08517))) (q (q (w 0x7442a826b0516 0x211c2cf8739138a 0x2f428787e500f6 0x39f41fe841e8343) (w 0xec0d080cb0936 0x236400e88550006 0x1ec423859f0e5e 0x39e4174811e8077)) (q (w 0x1654228846f0186 0x215401d80ff082a 0x9ac2628847003a 0x171201dc07b0006) (w 0x165417484731926 0x276a061c4151cf2 0xa5428582c50476 0x19ac0ad818b0f16))))) (q (q (q (q (w 0x7413580c30dc2 0x166439c89c5049e 0x55c28784c501f6 0x47e01d8003017a) (w 0x56c5db81070dc1 0x6861358293157e 0x1db432482ff045d 0x13841e18031020a)) (q (w 0x39a45db8185052a 0x200c2b983f10a5a 0xacc158850b0a8e 0xc13584c50342) (w 0x1434127801d00f6 0xec2cc87350e3a 0x68608f80bd0a1e 0xbb4197830517a9))) (q (q (w 0x8be127826b052a 0x18c28582870589 0x6ec5db80650316 0x56c0c281810382) (w 0xc0ab826b098a 0xbf417f815280c7 0x684031822e80cb 0x1ce434989c5023e)) (q (w 0x18e01d824f0b32 0x30a08fc0650529 0xc13584c501fe 0x6c424c83188187) (w 0x54c48682c509f2 0x2f40ab850f04d6 0x143c032877e82a7 0x317416241a1817a)))) (q (q (q (w 0x54c0d887e90a16 0xa540c28181176e 0xc13584c50342 0x7428787db0186) (w 0x1cb445d8105017a 0x7403187db0b32 0x2ea2031c0bd0a1e 0x276c5db8231047a)) (q (w 0xfc428582950202 0x1e243b5818b02b6 0x1c743358dcf1aca 0x166439c8735138a) (w 0x55c13584c500e6 0x1ec3ec824f0006 0x68607d80bd0a1e 0x373c3c4815b023d))) (q (q (w 0x6842cc8739138a 0x9ac03187d9049e 0x2f4287803b00f6 0xc14463884a80c7) (w 0x142c1628cb50a8e 0x1ce44e2866b0316 0x15ca08fc24f0b32 0xfcc285854716ea)) (q (w 0x19ac6b280490316 0x18a412780730226 0x1cbc46c8739138a 0x31b42d087350e3a) (w 0x47e135811f0196 0x165416f83fd13f1 0x54c2ad85e71c3e 0xc1446387e91196)))))) (q (q (q (q (q (w 0x6c428582c50a8e 0x1cbc46c877f186e 0x1f6400e85990fb6 0xc13584c5023e) (w 0x2f4287803b00f6 0x1f6a01dc0630196 0x47e3ec801d020a 0x47c0398d7d0b31)) (q (w 0x18c065803b01d6 0xee03d80bd0a1e 0x18e06d80df176d 0x3240c0858b1391) (w 0x9ac0328119052a 0x1924424411f82ae 0xec03d80c3023e 0x2eda061c0bd0a1a))) (q (q (w 0x14340c281811576 0x1943cb411f817a 0x9ac061811f052a 0x19605e850d0076) (w 0x1e5c4ed855f017d 0x256414a82b30a16 0xc0ab826b098a 0x19405e850d0076)) (q (w 0x2fc0c28e4a817f 0x2f4286803b00ca 0x14b41e184e080cb 0x14402b8573014a) (w 0x1e5c28580630a8e 0x1ddc0c583f102b6 0x1c743358d651b9e 0x3ac0898625140e)))) (q (q (q (w 0x1cc43e824f098a 0x1b9a05fc0cb0fce 0x20c1ce80a906c2 0x32d4559856717de) (w 0x18c0d8808d0a16 0x1ddc3cb888301be 0x131401d8065017e 0x2f4287850d04d6)) (q (w 0x6fa001c07b0006 0xb1201dc073159e 0x4a032c5950bce 0x324a03dcbb708f6) (w 0x1ec22d82d3123e 0x28dc67680030202 0x7da03dcbb70362 0x1c2467b81771c72))) (q (q (w 0xb4c46a40bd8a1e 0xc22d863d017a 0x2fe0d8837d00be 0x1942c682ab14ad) (w 0x14346088419187a 0x131405f84590be6 0x17c1be81570362 0x1fca03dcbb700f6)) (q (w 0x2fe3f887ff003a 0x2354001879b05a5 0x2edc02f807b0362 0x30e31e80bc80f7) (w 0x9c426e81770295 0x131405e80650782 0x30c20c8d350a1e 0x55c1be805f00f6))))) (q (q (q (q (w 0x1965db80130362 0x1ee36781ef0b89 0x23e205ec5f311d1 0x3492061c4e71b8a) (w 0x1004232411f8696 0x1cbc452852482a7 0x15445b58dc08343 0x8be2d98e991472)) (q (w 0x227439c867d008d 0x31d43fe40478e5a 0x17040a542878fea 0x1434607414b8b12) (w 0xa4413780e48517 0x1eda155c297030a 0x12fc21c83650706 0x225426b84d30b02))) (q (q (w 0x1c74396889d0e5e 0xfdc1c942df8e6a 0xa8c71d82a485d3 0xee42018ada8633) (w 0x1bc31986370bee 0x13146b2433b80d2 0x18141b284eb0fee 0x1cc0db83911006)) (q (w 0x1fda19ec24f0cd6 0xcfe2a38ead09d6 0xe7e6c38dcd0fd5 0xcba1d2cadd0fe9) (w 0x100418485bd1ba2 0x130c32b86010ab2 0x1fe40b886330d2a 0x3dc38a41718fda)))) (q (q (q (w 0x64414f8c5f0226 0x1e040f687eb1996 0x7e4100832f0936 0xe942b9822702e2) (w 0x1fb43d087f7098a 0x1cb42cb841b017e 0x1cd438e86290d26 0x1ce44e28dcf0cd6)) (q (w 0xd0c61187f5049e 0xfcc1c7834d068a 0x1cdc4cf83910ec6 0x3aaa0b8c0730b42) (w 0x20042a384990642 0x138c2968acb0ae6 0x13946c385170fd6 0xe3c3fa834302e2))) (q (q (w 0x165c20d80bf1846 0x1cdc4cf8073036e 0x19ac0c587350e3a 0x1ce44e28dcf02b6) (w 0xcfa0b8c24f0b42 0xcfe2b985790706 0x108219ec5690679 0x1a8433180f70802)) (q (w 0x126c1cf43a58d3e 0xfcc1c183a506ea 0xcfc19e857707ea 0x62c0b88365009a) (w 0x23644cf871d0cd6 0x1cbc39b8735138a 0x93c16985a10e72 0x2fc00e87ed0ff2))))))) (q (q (q (q (q (q (w 0x1cc2cb81b70836 0xcfe751842282e3 0xb646b9848f02a5 0xc84710415385aa) (w 0x200423f8e1b020a 0x8945fe8e470fd6 0x13b42c181530caa 0x1fe42b4876309e6)) (q (w 0x165c20d80bf003a 0x22ec48d87390cfa 0x14dc2da845d0e5a 0x166439788a51b8a) (w 0xb661238e3682a7 0x54c1cfc1110721 0x22941cb85b50b9a 0x166439b899f0e5e))) (q (q (w 0x1fb407b86e50bfa 0xe7a0a9c0d3019e 0x1fe40a9839b07e6 0x23647388737133e) (w 0x3dc2cc872f114a 0x32542f841538fda 0x1f421cbc5b10af6 0x27ec4bc43a582e2)) (q (w 0x15440f382f10757 0x16cc47383d9090e 0x2e5c113898a877b 0xef454a82f105f2) (w 0x19f434987ed0ff2 0xc3439788a50e72 0x1fac2d988e707b2 0x1fcc2cc872d1176)))) (q (q (q (w 0xcbc0ff85ca877b 0xd3c1c541ff85f2 0x19941eb83d10a7e 0xed468544658a3e) (w 0x267c39788a512f2 0x17f2234c5990e6e 0x23e423283d11bfa 0x10ec21a8405080e)) (q (w 0x195468c870d17c6 0x22ec44e86590cb6 0x3d44b882a688cb 0x46c0a1446f87fe) (w 0x120624d852a88e7 0x32120acc41302b1 0x127468b448f881a 0xf8625483e08923))) (q (q (w 0x2902057cc6f015d 0xddc3d544af895e 0x12a6254889a8987 0x2e5a10cc5890431) (w 0x131474744f98a3e 0x14ae19b87d68a4b 0x243219bc3371c61 0x1c032455f82ae)) (q (w 0x13146768a71001e 0x14122dec3a1073a 0x2eda2e0c5ef1426 0x47408c85e7801a) (w 0x32240bd89a08c0b 0x79455e4607898a 0x19262da85cc8c3f 0x1a5603189e90529))))) (q (q (q (q (w 0x1a5e16b82d50545 0x31e2362c30d15cd 0x34c08946e1859a 0x7fc476470980da) (w 0x99c132857f0536 0x205c266880a8537 0x1eae62a88cc8f47 0x5141f7823b0ac5)) (q (w 0x2c7a2b1c10306f2 0xa6c15347b787a6 0xa643b3830d0546 0xf441e78be28537) (w 0x4cc7138142879f 0xe3a3e3c0bb0232 0x1ba21d9c3910766 0xf8425e47d78b06))) (q (q (w 0xeee1dd84bc87c3 0x1f8e1868e730601 0x3412353c6a71661 0x9240af8647112a) (w 0xa9c2c1826511da 0x15744c9489b8546 0x238652981be9197 0xa9a473cc81180d)) (q (w 0x3962474c66b0ce6 0x283213bc3ff04ee 0x234448586cd0b06 0xeca468c0d502c6) (w 0x285411b490b9782 0x19f448d88a0923f 0x2912450c7390e5a 0x1a4c408492f977e)))) (q (q (q (w 0x16342f448118cfa 0xe74003872a92e3 0x262e262823717ae 0x129e2df84a70bd9) (w 0x11a4cac2c90b5d 0x100c72140438086 0x11e211841f0802 0x108a4d0c26b0581)) (q (w 0x1d246e249bd921e 0x2b6c34f890f0cc6 0x124275894706ea 0x2e144d983f507e6) (w 0x15e433585730226 0x188c32386a50e32 0xd2c628852f049e 0x273e42a89c980e6))) (q (q (w 0x251a4fac851103a 0x2e8c26549f99abe 0x2f9c15e884f0316 0x27ac0ad89db1c5e) (w 0xb2413589cd0522 0x322c59844cb8f6a 0x23645b2899f17be 0x1684214872f0e6e)) (q (w 0x23b43354a0d8696 0x42c44d4a138486 0x19f406980cf00e6 0x1cc4e2824916f2) (w 0x226e40e88510772 0x132c42b88db1419 0x214440e889b1012 0x23443f980730696)))))) (q (q (q (q (q (w 0x283244dc78b0196 0x202426588570e62 0x1954509866b044e 0x17f444d82f10486) (w 0xd2c428881d0772 0x271412488d10fe6 0x34c06780cb00e6 0x13416e47318f16)) (q (w 0x1cc1a581b70852 0x3c46d3489b938a 0x226c42b84cb1012 0xd2c065878b0e62) (w 0x19f446887f300e6 0x214440e89cf138a 0x16045fa89f88e63 0x26cc1e6804b1356))) (q (q (w 0x1ab436686f91662 0x12e1a588510e62 0x13041b78bf50ded 0x273e07b8bf09137) (w 0x27e65fa85811355 0xa9433c8a0705b9 0x167c42b84cb1012 0x1fcc03981b70b06)) (q (w 0x1e2c02580cb11a2 0x226c4e7804d0e72 0x214437c86cd17be 0x26cc40e8b31079a) (w 0xd2c4fa87310d5a 0x134429783f68097 0x27e433186bd0096 0x2cc44d98bdf079a)))) (q (q (q (w 0x1cc435686cd0df2 0x12e1a58851103a 0x36fa16ec4a11d41 0x132e17883091a3e) (w 0x307c2bc83890491 0x1d1c4e286d70e3a 0x266c0af874b0e8a 0x1ffa35ec5b30a5e)) (q (w 0x214c269473182e2 0xcbc2bd85b50452 0x1ce43498dbf1472 0x2dac1278d9307a2) (w 0x14bc39a871d1b42 0x8a63978895114a 0x1fc21e8cd850b35 0x251459848539d1a))) (q (q (w 0x226e29785790e36 0x75a4fac52f0de1 0x151c2858947097e 0x364c0c58365009a) (w 0x1c645c2866b1366 0x93c29786470d4a 0xfcc4a3c9f503af 0x1fe44da889b07ea)) (q (w 0x1fdc429824f0992 0x15340c784ee9137 0xf4c677866493eb 0x6e40f581f11b8a) (w 0x1af459587ef1aea 0x14bc3f687f90b66 0x6e6127889b09ca 0x1fc41b589b513c1))))) (q (q (q (q (w 0x17cc4948ce70fe6 0x6e20f5c4c10992 0x20020dcc89b0d96 0xb4c16781b903d6) (w 0x6dc28a80730a5e 0x7ae264889b09ca 0x14bc1fa88f717e9 0x2d405881128d7b)) (q (w 0x28ea058c4c10d5e 0x2bd420480b10e8a 0x1fe431489c50cd6 0x1fb468685b500e6) (w 0x93c26081650d7a 0x339a058c52f1136 0x16643f887ff0be6 0x2d637c873919ba))) (q (q (w 0x8a42cc8b070ffd 0x14540f587ed0ff2 0x200426484e5036e 0x1ffa0f5c89b0372) (w 0x25842cc87f31252 0x1c5c38d889d1226 0xbc40588af51b26 0x9240c987eb03d6)) (q (w 0x145405a89c50cd6 0x6e40b2880100e6 0x226c27284c1049e 0x13243f687f90a5e) (w 0x115c64340b1836e 0x14ec45a40b58fe6 0xd1c5b58b8882cb 0x1fd42f98c3c8373)))) (q (q (q (w 0x50a0f5c7fd0162 0x71c367823d0476 0x62c22c8a370a0a 0x1e04262871f0a1a) (w 0x2c412787f511d2 0xb3c07a842f0ffa 0xc3472787f7036e 0x1fac4008743090a)) (q (w 0x1fac72787f703d6 0x2c6a0e3c1b7059e 0x356a0f5c8a3113a 0x11f43f84229838e) (w 0xb72114c7810452 0x39c46f4423b8be6 0x19143618487037e 0xf7417882f90e7e))) (q (q (w 0x1fdc3e18aa906aa 0x93c53d87ed0ff2 0x6fc6238434868f 0x1d643a989c50da6) (w 0xcf42e544099116 0x25144a7871d0bb2 0x1a3434788bb114a 0x93c19786890d16)) (q (w 0x2ebc68e433d8b66 0x373c0c5815b146e 0x1cc4a2894f037e 0xfd41a287c88d5f) (w 0x1abc3a98e471b82 0x16cc1a38409067a 0x1fc41ff87ed0ff2 0x1cc05887f5049e)))))))) (q (q (q (q (q (q (q (w 0x169c5188d4e867b 0x3ec61d8af10dd6 0x377c04a85610202 0x11fc2968e1b182a) (w 0x17bc6d185470ae6 0x245c190858d0b7e 0xcbc40f87630942 0x6dc3d0868d0e36)) (q (w 0x17cc05887f5049e 0x245c1908996868f 0x6fc3fb818b1706 0xd1c369894f0d5e) (w 0x1cc19e88010476 0x3a343f883ff0452 0x3a4c05887f5049e 0x8a63fc8e8d0fe2))) (q (q (w 0x328452e8b2f1001 0x224429433d8a26 0x84402743478ff2 0x1d8c1f884dd18e6) (w 0x93c2b985770a5a 0x13e3e880b10fea 0xd940c588e10869 0xa2c73b85050baa)) (q (w 0x1abc38d804f0a8e 0x93c11484c50a1a 0x1f4403980b10fea 0x11643f883ff068e) (w 0x8a418289408423 0xe8c4cd8d188813 0xf740278719114a 0x16cc18783090fde)))) (q (q (q (w 0xd1c11487ed0ff2 0x8443fb84590fe2 0x373c4e88e588d7b 0x1c8438d89c5128a) (w 0x20042a384088e2f 0x1fdc38b86bd009e 0x93c05887f50422 0x346235ec3470fa2)) (q (w 0x1fbc1ee835b0a6e 0x1fb43fc830f0612 0x245c0e347178fee 0x226e2c483470fa2) (w 0x1fbc38b853506b5 0x8a425f889b1002 0x1fdc3e183470fa2 0x37042e547178422))) (q (q (w 0x15cc38c88a50746 0x29ec1ee848713f6 0x1f0e2d9830f0612 0x245a44dcac31875) (w 0x102444d88e18b1a 0x1fb43fc87c31002 0x1fdc0e38229060a 0x93c22c87f10422)) (q (w 0x1af42d383470fa2 0x102440045a78e2e 0x8442d385470fde 0x1fe43e188528423) (w 0xd1c3e8824f0fda 0x10263fb87ef0452 0x844204823b1001 0x28541ce89108477))))) (q (q (q (q (w 0x39dc28281b10566 0x1c6c3c0804f0a8e 0x1434262824f0d5e 0x10bc3e880b10fea) (w 0x8ec38f81c7060a 0xd1c3e880b10fea 0x2c63fe82290422 0x2d20e3c0f7056d)) (q (w 0x126c49140b58162 0x17cc40080b10fe6 0x3472108c7fd016a 0x2a6c70d818306ba) (w 0x39dc3bd89a506ee 0x151c24d8c4915fe 0x1314167871b009e 0x844286871f0d5e))) (q (q (w 0x1e843e8824f0f02 0x2c43f987fd08ae 0x1d141fe8c70809f 0x336409985c9018a) (w 0xd0c1e1835d0a5a 0x5f443d8d1d09ba 0x115c2898a5d15fe 0x1f401440c5898a)) (q (w 0xee47448e9d069a 0x3a6c31a85fd0c32 0x195432c8b131ce2 0x19f446c88a50dfe) (w 0x1d443a981990336 0x2b9c17882f90eb2 0x1fdc3f78d391ae6 0x1e8424d8781018a)))) (q (q (q (w 0x16cc3fe87ed0ff2 0xcf426483af0fe2 0x13c2898a5d0fd6 0x200405887f308ae) (w 0x1962014c0b50be6 0x2d9c20f807d8772 0x236445286ff1d36 0x2b9c3a887530336)) (q (w 0x3143fb87ef1ae6 0x1fb43fc87a10936 0x20041d787f10b66 0x1fac19e80b50be6) (w 0x115c027851314ba 0x93412380b10fe6 0x38a43c087fd0052 0x20041d787f10ffa))) (q (q (w 0x2c43f980b50be6 0x13e2d18c208053 0x2bd2058cac101d1 0x12fc68940b5819e) (w 0x2ee44d540c58af6 0x112c22783fd06ca 0x29542218cec81d3 0x1ffc00e88528423)) (q (w 0xf443ff42298052 0x378c375423b8052 0x355c581823104e6 0x131469a82690a1e) (w 0x1fd2118c1050352 0x8c43fe82698476 0x8c640082290fe6 0x1fc411883a50ff9)))))) (q (q (q (q (q (w 0x200411487f3075e 0x1ff2114c0290ffe 0x2354114423182e2 0xc46a7433d8352) (w 0x2b8412a820d00f2 0x17c708817703a6 0x1e60d48ced0a1e 0x7421a3c0770ec5)) (q (w 0x385a0edc1a903b6 0xcf40ed8051068e 0x1fcc29782de83b7 0x3a94083816c85bf) (w 0x1ffc075859905be 0x56c0ba87fd0052 0x1e43fa81a903b6 0x1e63d08229067a))) (q (q (w 0x29142ae84470be1 0x16342c8827103ee 0x1e8403c890d1c7e 0x1e619e81a90452) (w 0x2e2a0b6c0fb1969 0x8a43d0890d1c1e 0x33e43b141758352 0x17c20bac1a902ea)) (q (w 0x76e19084ad1b02 0x76c2c984f708a1 0x8a40d484ad196a 0xdd20bac10502ea) (w 0xe3c1c986a1079a 0x32d20edc10d01ee 0x5d4699879f1c6a 0x5d60d482290ec6)))) (q (q (q (w 0x1d8c59b817703a9 0x240c17282711c1e 0x34d428785bd14e2 0x5d405f87a1098a) (w 0xb9601482290352 0x15c40ea83f115bd 0x1cec2a3890300b6 0x6a42c888ab14e2)) (q (w 0x56c16f405b84aa 0x240c16281d51c82 0x1fcc538873b00be 0x14bc3b1805b04aa) (w 0x1cd438e82e50fea 0x5d401487ff0b3e 0x1baa16fc2290352 0x56c0ea807502da))) (q (q (w 0x16c16f84bf09a6 0x1cbc44a8cf904aa 0x14bc2cf87350e3a 0x1fd43b181a902ea) (w 0xa43ff822905ca 0x2d541f98b6880b7 0xd3c19b84851b8a 0x1fb43fc8bf5050e)) (q (w 0x14bc01487ff0ba2 0x36220b6c7f50ffa 0x3ac0b68581097e 0x52c4868e0f058a) (w 0x22543f987a100b6 0x1cb444e872f114a 0x8a40d481750b3e 0x1ff417280290ffe))))) (q (q (q (q (w 0x22942bd8a3a80b7 0x25c50a414b8e5e 0x264c27b805f047e 0x52c0b642198432) (w 0x1fcc16280eb0432 0x227439788a5112a 0x6a40ba859f0e5a 0xb943fa87fd0ec6)) (q (w 0x16c0e680290ffe 0x8a43d0890d00f2 0x23c2ae823e8297 0x1644138892f03ee) (w 0x1e84486814b0b1a 0x8a43b181a902ea 0x52e03c805b039a 0x117470d80870159))) (q (q (w 0xfcc1fa824711f2 0x156c2b8857307e2 0x7e43f687f90a8e 0x73c0a58db302db) (w 0x22946b1805b039a 0x1fd429787630e5e 0x1cd438e87fd05ca 0x1e401487ff0b3e)) (q (w 0xfa405342198452 0x207c50a808307be 0x36046bb8a3900be 0x52c0b682190b62) (w 0x358c02d81cd039e 0x14bc3b1872f114a 0x1c743fe82e50fea 0xa43ff859f0e6a)))) (q (q (q (w 0x8a403c81a902ea 0x2fa02dc2290642 0x25aa03cc0291d1a 0x1cc20a5c1f71326) (w 0x1e450087f10052 0x16e02d87d10ffa 0x5b622885010be1 0xc140a28e211b61)) (q (w 0x1fd20bac36506aa 0x70c56384ef018a 0xafc0c582d30396 0x1fbc6b98305058a) (w 0x22ec48d872f114a 0x1ff43fb859d0e5a 0x1ffc02d80bf020a 0x3162c980290836))) (q (q (w 0x72e19084ad13a9 0x4142c580c51002 0xa402d841b017e 0x24441ce891c818b) (w 0x41419084ad08a2 0x11440ba8762839b 0x7344008de5090a 0x2fc0828781018a)) (q (w 0x167439688bb0ffa 0x1ffc02d87f70836 0x13c202dc8530052 0xff42c082a5178a) (w 0xc2c30040bf8b0a 0x840138b16818b 0x5d629b8c288043 0x1ffa0e6c0f1104d))))))) (q (q (q (q (q (q (w 0x5aa0e7c0290462 0xe9c6c742198676 0xcfc1c281528453 0x1ff43fc8069008e) (w 0x1962034c0290ffe 0xdbc1c183b905b2 0x8c63fe87ed0ff2 0x166c450819b02a5)) (q (w 0x1ffc3fe805b0fd6 0x8c419f41538052 0x1a4089815306de 0x1e0423f8e1b0796) (w 0x2a4c2e486970a6e 0x1fe422987f11ce2 0x229446c86290fee 0x2bb439a871d0e5e))) (q (q (w 0x1ff42cd87390cfa 0x16c3f580290ffe 0x200403c84990452 0x1a672d880119ae) (w 0x2a82118c2dd1001 0x142c2f788af0a1e 0x13142ad83770b82 0x9c4091878084e3)) (q (w 0x8c422987f1174a 0x1cbc33e88d915da 0x16c3f5859d0e72 0x1ff440080790932) (w 0x1a603480290ffe 0x1fc03b817d007d 0x54c1b2844f184a 0x5c43e8850f0fee)))) (q (q (q (w 0xd0c25b80790932 0x107c4f780cb18fe 0x1ff42ce872f11b2 0x200403480290ffe) (w 0x27bc23f89b51296 0x163c63f841f0686 0x167439788d907fa 0x3a4201fc0290ffe)) (q (w 0xf9c0b8802b131e 0x11fc23b8e1b012a 0x1ff401487ff0f42 0x1e0440080790932) (w 0xfc53a8449184a 0x200472d80790932 0x1d8c4298069096e 0xea407881da807f))) (q (q (w 0x1fb43fa89b51922 0x267c397842f0ffa 0x16c3f5859f0e6e 0x3a2c3f880290ffe) (w 0x200403c803f01d6 0x86c29689d680d3 0x30fa091c32f05da 0x5dc0858123065a)) (q (w 0x1d8c3e882550106 0x1e840348c8302e2 0x167c39c86930ffa 0x3a2c3f880290ffe) (w 0x200403c803f01d6 0x11441f38e8080d3 0x17b42f7858b0b7e 0x200403c849900d2))))) (q (q (q (q (w 0x3052034c03f01d6 0x3ac03c849908fe 0x32c2091c801007e 0x1e424c8da30976) (w 0x54e01f80eb1002 0x1bac0edc095148d 0x4bc0a98b2d0152 0x2cdc0918c830106)) (q (w 0x5c43b187d10d8e 0x1a43fe84990f42 0x3a2c3f880290ffe 0x200403c803f01d6) (w 0xc140918762807f 0x9a201fc781007e 0x1a601f87fd0a1e 0xfc1d781cf0fe1))) (q (q (w 0x1a457487f480f3 0x1ff403c87d10476 0x231a034c03f0a8e 0xc3401487ff0fde) (w 0x1e601f805b0fd6 0x139446380690779 0x16c3f5830d00f2 0x1a601487ff007e)) (q (w 0x1ffc01f805b0779 0x195203cc4e50052 0x2c4c744810d0d2e 0x192429b85690722) (w 0x1fe44668dc518aa 0x19f42a785510fda 0x1cbc45288d90e72 0x1fac2cd8737133e)))) (q (q (q (w 0x10bc54e87fd00b6 0x1fc401487ff08d2 0x1a41b2803f075e 0x16c3f5830d00f2) (w 0xc344634079807e 0xfc02d87eb00f2 0x327203cc0290ffe 0x246c45d84ed0af6)) (q (w 0x1fdc3f785a10e5a 0xfc034836500f2 0xa43ff805b0fd6 0xfe1f483ac8053) (w 0x134202dc04b1079 0x17f429c4069869e 0x994188865280f3 0x127c59f41238b76))) (q (q (w 0x2841f74153892a 0x1441fc8cc48143 0x2820b8c6b90026 0x2140a940a180aa) (w 0x9d409889f2839f 0x2cfc0fb86b90b86 0x1ee404a8093011a 0x8c603f80850106)) (q (w 0x47408c817103ed 0x8c40a18473028a 0x1fc04280830f72 0xfe40554171839e) (w 0x7dc192822d0142 0x2863dc8c831c5e 0x1d5c62b81c70735 0xfbc2a385d90ea2)))))) (q (q (q (q (q (w 0x16cc3a183f9090e 0x3ac081884d07fe 0x2840f78d9b12c6 0xc14410885d0796) (w 0x320c4328e2f1016 0x2cfa050c0410f72 0x19b20e3c08508ee 0xadc151874904ca)) (q (w 0x2840e3422d8f5a 0x5c40e7847d107e 0x2243ee40a18106 0x2f320e3c85d1c9e) (w 0x217423080c10262 0x2134492807f0d72 0x89c11684f88183 0x1d243ab81ff0bb2))) (q (q (w 0x9940e382b70d22 0x1eb46b082a3054e 0x1d0c24384890182 0x3ac07e884d0b66) (w 0x1ae405d8119027e 0x11f441f88210142 0x202c18281cf00fe 0x5c464188651c5e)) (q (w 0x322050c7b90106 0x1ae420b82e1025a 0x23409c8b3f03ee 0x28409d80950126) (w 0x20c042807f02e2 0x20444aa40a18f72 0x54c09f40bb8c26 0x30608c81db08fe)))) (q (q (q (w 0x1f1c05483f9148d 0x1ee4060813b027a 0x127c0a140c18142 0x30408c8a47012a) (w 0x340c22b8b568183 0x393c42d40c9852e 0x27344058c07025b 0x324426801d10c6)) (q (w 0x46c173860f0052 0xfbc3ee8e27024a 0x15403a8145027e 0x2940a987b900a2) (w 0x2cfc04a83f90152 0x1a52064c47708fe 0x216c7138c0712e2 0x223c72781450be6))) (q (q (w 0xb44e6880b0212 0x1ae403b87dd005e 0x1ee40a980a90f8e 0x2cfc04a83f9014a) (w 0x10bc050847708fe 0x4c430780288263 0x216a098c01d10c6 0x164c43284c31486)) (q (w 0x1a542d185f30b22 0xb444308457150e 0x4a40828a9f1016 0x1dc3ee81431c42) (w 0x54c05487c70d72 0x2541fc80a50f72 0x28423b847f167e 0x237c2c986948277))))) (q (q (q (q (w 0x4cc54f813716ae 0x183c014813b1c4e 0xbc03b8131109a 0x1f1c05286b9005a) (w 0x25405083f90152 0x11fc0a98477167e 0x32605080c90f72 0x29a098c78d0ede)) (q (w 0x1da401440a780fe 0x4ee1338a78826f 0x2eda09ec4a30451 0x1e520a9c10701fe) (w 0x19a44c6417188fa 0x73e6bc884a838f 0x212a0edc9ef0f11 0x1e22116c859003a))) (q (q (w 0x2102118c78b003a 0x2b211dc84f003a 0x14940e487650972 0x8341e481e5193e) (w 0x1434262817709ba 0xd642a241c98e3e 0x14342628d1d09ba 0x2894467828284d3)) (q (w 0x11d423d8e1284e3 0x70c2828a3707ce 0x9a4262850d0e3e 0x1cf426e41c38392) (w 0x72428684c51a3a 0xbdc75482828393 0x201c4df81c902b6 0xa43cd88170386)))) (q (q (q (w 0x1c7a0e1c71f059a 0xf142a241c9859e 0xf423f836084d3 0x143426284db09ba) (w 0x159c6cc8c0684eb 0x9a40f28ae50a4a 0x70c28684c504ea 0x70e3c18c9f0be6)) (q (w 0x70c134c47d0f05 0x9d623b87828387 0xd8426e818519d1 0x28541ce894b0a8a) (w 0x141428181e5035e 0xa020d7c4c515ca 0x108436688d900ce 0x136c26e834302b6))) (q (q (w 0x2b43b2406787fe 0x15141b0820d0062 0x19c1e483c51296 0x201c4078029137e) (w 0xbaa033c81300e6 0x15cc3c1852d08fe 0x19c12786af0e36 0x202426284e5096a)) (q (w 0x6bc2a387d31026 0x14340e1845908ae 0x8f402f814480cf 0xf9c3678ea71b52) (w 0x202423080668503 0x203c22c8457100e 0x143430340678386 0xa1e4ad84228387))))))))) (q (q (q (q (q (q (q (q (w 0x254c1af83c51865 0x2edc16cc50d098a 0xa3216ec4c5145e 0x1514674428d941e) (w 0xafc2d285ec85bf 0x24342c9843f087a 0x131467b814b1326 0x33dc0a542e18a1a)) (q (w 0xa34108870e85cb 0xb2c0d48b3319da 0x3342108c50d098a 0x1054631428d8566) (w 0x13142fc8b7d04e6 0x1c48f42eb8a1a 0x252c1098187073a 0x14342628c331a3a))) (q (q (w 0x289435787448677 0x15fc3e6433d849e 0xbdc127833d1b9e 0x16cc138433d8052) (w 0x21fc35582f704e3 0x9c21a3c029108e 0xd1a138c2f701aa 0x84c0c38039067a)) (q (w 0x30cc2968d1d02b6 0x9c43f4433d8006 0x14b4014833d0fb2 0x84c0c3803902b6) (w 0xe668e80031866 0xdfc2c984450589 0x174467b814b121a 0x55c28684c50072)))) (q (q (q (w 0xe66198d1d0426 0x1c7c2f182b3089d 0x140c28382e1193e 0x1c7a138c4c50a1a) (w 0x9c411b8457051a 0x84c01c85070a06 0x55c2628c331a3a 0xd7400640398a1a)) (q (w 0x33a40f485c484e3 0xd8420a83c10b2a 0x269431e8271176e 0xc2fc871f055a) (w 0x304428281050072 0x1314286850306ee 0x177c367428d88ae 0x33a417581e515fa))) (q (q (w 0xc28684c509ba 0x79436742e1993e 0xf0465082df046e 0xa3422b8cd105c2) (w 0x14342628039020a 0x51a01cc0670006 0xfb416e8595018e 0x30e415682af07d6)) (q (w 0x1b3c29285670512 0xb7c063c1e503d2 0xc286871f098a 0x31c67441478782) (w 0x143438f84c5028e 0x15fc51240c78006 0x327c2f980c6828f 0xacc6ce8a36818f))))) (q (q (q (q (w 0xcea063c71f018e 0xb641d0841905ca 0x55c28684c51296 0x30cc10981870012) (w 0x1caa0c3cd1d0006 0x165416e84190012 0xe9c16f81e90b8a 0x6c41568a15073a)) (q (w 0x31c28285031822 0x1434262871f030e 0xad40a240c78006 0x17142ca81878572) (w 0xb7c00481e90832 0xe9c1f483e506c2 0x11646d4833b073a 0x14140d885030006))) (q (q (w 0x6c606384c50a1a 0x318a109c3e71b51 0x241448419030e 0xfb416f872b03d2) (w 0x6b41ce83a707d6 0x14342628507046e 0xb7a0c3c4590006 0x1b3c0f28ce90782)) (q (w 0x1434262833b030e 0x61e06381b10006 0x1c39583a100c9 0x30446ef8213001e) (w 0x6b622c850d098a 0x136a0d8c00d0e55 0x17b44c98541077e 0x6c425085f302ae)))) (q (q (q (w 0x6b428382af094e 0x33dc22c8b070be6 0x143426281871bbe 0x8440338039018e) (w 0x12dc52e403980ce 0x2022033c5111152 0x116422b880708c2 0x1082063c067101e)) (q (w 0x259c0c3c9bf1372 0x201a0d6c80b1372 0x1b5c0d681b184d2 0x14bc512874511ba) (w 0xa465088170b66 0x204c0638c79059a 0xe428880671016 0x156c1bb84a880cf))) (q (q (w 0x113c2c78c80818f 0x6b61bb8497149e 0x75a108c279059d 0x203c4a342138de2) (w 0xfd43e9880b0696 0x1a9a11bc03907e6 0xe440582370a5e 0x6c440980670fa6)) (q (w 0x1bd43a48b7a8363 0x196a11bc6c9121e 0x15f4493428985f2 0x2b6a146c2f70b0a) (w 0x8de297834b046e 0x8da0a3c14704fd 0x14bc17b80d5051a 0xab623e87d8851b)))))) (q (q (q (q (q (w 0x20fa157cc67051a 0xe4157847d0c1e 0xbb454542af80ce 0xb244e6829102b6) (w 0x313c03142b584d6 0x9ac3f482b50573 0x11f43ec82c90fba 0xb7637987da856b)) (q (w 0x1f743ec82b51a42 0x394215ac47d0592 0x376c346894f0472 0xbb44ed8a91060a) (w 0xa44394815b006a 0xb240ab826b139a 0xb2413582b50572 0x6c401c82af0052))) (q (q (w 0x271401d423980ce 0x2b5c651818b0e96 0x187c66f8def1686 0x1ca449b803505da) (w 0x2734148818909b2 0x116416485af04d6 0x9ac1648c4e8313 0x624651876e855f)) (q (w 0x2b5c01a8a1f19be 0x38c30f89cd0e52 0x2f415780e513ce 0x9ac20d845904b6) (w 0xd2c60f40bd8592 0x191c44a878d0f12 0x56c15e818b0376 0x9ac16489cd126e)))) (q (q (q (w 0xffc11b4189849e 0x6ee3c6878b038a 0x41422784fb1341 0x6ec22b8a730936) (w 0xb2405e81890196 0xbb401c80670472 0x27220ddc1b113ce 0x1e343c8878917fe)) (q (w 0x19ac32388d90f0a 0x39c05c82c10316 0x2f40c480cb0376 0x8e40338039049e) (w 0x1dfc0d882c904d6 0x1e3205cc23900ce 0x19c01c877f18ce 0x2e605c80290472))) (q (q (w 0x1f9443088d10051 0x2eda05ec171108e 0x276c4f388fd189e 0x9ac0ab879517ce) (w 0x7ea05ec0bd0592 0x2e405e40e781ee 0xe60d880670072 0x255a033c27913a5)) (q (w 0x2e62978895114a 0x3205ec1c51079 0xfda0c4c47708fe 0xd9c07b86bf16d6) (w 0x1d244d98b311c02 0x1b2448786a90dea 0xd9c23241b19356 0x37c57d41bb936e))))) (q (q (q (q (w 0xadc4c041c58f12 0x35ec42c41fb81aa 0x21fc37988648473 0x364a157c8590a1a) (w 0x347440242b5849e 0x70444f815b0686 0x1fa443f824f00e6 0x10e436c89c50472)) (q (w 0x216401c80f507fe 0xae65ca88f8856f 0xb7e6e78e091b89 0xee41218d1b0c6e) (w 0x10745b380d3019e 0x229450388b91356 0x1d9c311862511b2 0xdb41ff88790532))) (q (q (w 0x26ac4c588648487 0xffc20d80390532 0xa9a170c23910b2 0x1924670832911da) (w 0x243c33e874916ce 0x12342da82e10d9a 0x323c06780f70dca 0xa643b382430e12)) (q (w 0xe407a827910f2 0x8e43f48365055e 0xadc42c836d06ce 0x1b4446c82e08487) (w 0xadc1b28243111a 0xe442c80f5055e 0x216406a88b88487 0x8e43f482430052)))) (q (q (q (w 0x97c4c242398072 0xfcc1fa82128487 0x2194402852f0d4e 0xf0c054421390f2) (w 0xfc429687791866 0x1b3c2bb8573047a 0x6b42a38ce50e36 0x143414586af1316)) (q (w 0x93c20d82990426 0x115c43f86e10fd2 0x8e430780290072 0x9bc06e82948427) (w 0x11d45278bb28473 0x225445288c8847b 0x84c50f428b8a5e 0x13140ec81c28427))) (q (q (w 0x12b457f41c38a22 0x3e4011860283b3 0x9f413f82f516f2 0x184c4af82a51812) (w 0x97c14c87670cfa 0x151c2d888c081f3 0x371a157c5ef0bda 0xa9a15bc30d0616)) (q (w 0xa643b382a30276 0x7942b38ae485c3 0xbae2ad8c7a85cb 0xbd6297834b1d2d) (w 0x34a219dc3750719 0x2ec501433d9b7a 0xf7c70a40bb85ee 0xbec67543478ab6))))))) (q (q (q (q (q (q (w 0x9f41acc2990ece 0x3a5c26780b884fb 0x2eda05cc8a50a5e 0x17fc68e437f8182) (w 0x128c41c804e870b 0xd2c3ec404f980a 0x24c1918142871b 0x1ef44ed87ce874b)) (q (w 0xeb606d8119074a 0xe9409980830f79 0xef65c288ec875f 0x22941518e4708f1) (w 0x1a2434588a31176 0x16cc14c8767065e 0x1c2414d43bf861a 0x1a2439f86210cfa))) (q (q (w 0x3d462c81eb0db2 0xb821e2c3ff061a 0x35c43c643cd8e12 0x6ca1f2c751114a) (w 0xfae28483ef012e 0x16cc64e83e50f29 0xfb62a3847d07cb 0x6ca1fbc00d1ca5)) (q (w 0x156c2f5850b0466 0x105e503803a8813 0x93c33582f10779 0x1dfc3c68cc31686) (w 0xa643b387910f2a 0x27144528b13061a 0x1d643a886930cfa 0x10f651f83bd861a)))) (q (q (q (w 0x253442a443f890a 0xfe420b4443909a 0x16415383ef0cf2 0x12142a3850b0316) (w 0xc341de87430bb2 0x105e07a837b0b66 0x3702223c24f077d 0x1e543c885510762)) (q (w 0x1d0c20b85d90026 0xa643b3830d077a 0x310a1d8c78b0b66 0x395a1dec4250856) (w 0x4c1bd841709ea 0x38c3408bb70f16 0x10b220bc1570072 0x168c1de8417178e))) (q (q (w 0x12c425c847b08ea 0x17cc109877f04b6 0xef617686e108fa 0x27a41f480a50eb5) (w 0xd41d883f717ae 0x163c2068427052a 0x11ec23a82990b26 0x395a01ac2ed08fa)) (q (w 0x4c1bd83e50a8e 0xec601c80e3176e 0xee15286730075 0x1841f4818b0146) (w 0x9742c8882b1156 0xdc07a829507da 0x1e2c003803d0062 0x8f45d5842d1766))))) (q (q (q (q (w 0xef42d780350762 0x12c425c847b08ea 0x17cc109877f04b6 0xe414c86e108fa) (w 0x62c01d403585da 0x168c14a825d1156 0xe46358b7d06c6 0x8cc0908dba8077)) (q (w 0x168c572850503de 0x10b42c9858f1272 0x1b8414c83e90076 0x3d412d8bb7001a) (w 0x168c281403b8072 0xf62c9858f1272 0x395a030c40d0479 0x11d4009837b07da))) (q (q (w 0x84c25884b908f6 0x1e52119c0390be6 0x1d0c5678487077e 0x3984621423d81ea) (w 0xfa41f580970b46 0x28c437080390532 0xc401b823d015a 0x2edc0718039085a)) (q (w 0x6ca01bc3cb04b6 0xa6401e850b0c3e 0x258a01ec58f0072 0xf41f4803b0c3e) (w 0x110c08483ed006e 0x2edc071800d00c2 0x96c3bf80350466 0x11d437080390532)))) (q (q (q (w 0x12c425c847d08f6 0x2f72006c5f30426 0x9bc5728c6303de 0xe414c8bb71882) (w 0x239a01ac50d098a 0x293c01a8d6d06f6 0xb644a584250c7a 0x17cc00684c50a1a)) (q (w 0x11d437080390532 0xf94109400d88f6 0x327c01c85470ab6 0x1dbc6178794806b) (w 0xde1f883f9159e 0x2ac052820b0115 0xdc21f8e568077 0x327c01c82130efe))) (q (q (w 0x351a01ec37b006a 0x395c171834707c6 0xdec01e875f05d6 0x119c285403d806a) (w 0xa5430f81b3068e 0x10b426c85890b1a 0xe414c84910bd2 0x38c37080350b52)) (q (w 0xd664f825b176e 0x84c3bf80370979 0xd664f86e1006a 0x121424e843d0425) (w 0x1b8401c803d006a 0x96c23e847b08ea 0x179a01ac00d193e 0x96c01a80138026)))))) (q (q (q (q (q (w 0x11ec23a800d193e 0xb7c1cd400d8052 0x243c1fa89c50e92 0x18dc20e87c90d9a) (w 0x1cc06980f70772 0x227c1b3836d1a4e 0xffc03982990ece 0x1284576899a806b)) (q (w 0x19ac10988ed0be6 0x1a4433d864d0536 0xe407a82990ece 0x1bcc0984037849e) (w 0xd2c0d8403d8a1a 0xffc01e886114b6 0xe428682990ece 0x38040c88c2c807b))) (q (q (w 0x17cc25082ae80c3 0xc34045c3290426 0xe433e8b11060a 0x37141178b68812f) (w 0x35fc6cb82b516d6 0x1b6437c87210e96 0x227c1b380970d5a 0xa643b380d9080e)) (q (w 0x93c03080730a5e 0x27945c240618072 0x14bc127806116ba 0xb841f982b680c3) (w 0xbe45c28d7f056a 0x281c354871d1ac6 0x18944528e971146 0x18464786230c42)))) (q (q (q (w 0x93c01c80f509ca 0x21dc15b40618a5e 0xcdc12482b51626 0x281c38e8d63006e) (w 0x225445288a3113a 0x188c31086250c4e 0x1cc01c80f509ca 0x15e201bc52f049e)) (q (w 0x1b643908c590706 0x1d9c06c8097080e 0x14bc01c824f0532 0xc140454097869e) (w 0x25c0c888e91b92 0x1841a78037191e 0x20fc421803901ea 0x1864238037849e))) (q (q (w 0xf6286800d007a 0x1cca045caf905c1 0x1e2204bc5ef0aba 0x36667180a588fe) (w 0x3a42c2867517ed 0x3a61a584d50516 0x3a459f847f0f19 0x11ac02740d981b2)) (q (w 0x3074286803901b2 0x13e24c85f3018e 0x11fc52384770025 0xc14027879501b3) (w 0x17cc0638499012e 0x16e02d884c809f 0x75a009c0170025 0x153c1fa8d71114a))))) (q (q (q (q (w 0x14bc1e386a70a3e 0x5e127834b061a 0x18a41e640978072 0x107407586cd0cfa) (w 0xddc24b83fd089e 0x16cc06c8a4b149e 0xd2c04b88710f2a 0x4c401c8213061a)) (q (w 0x3643c4409780b6 0x34042a383c681d3 0x113c07588e90316 0xc340748377092e) (w 0x211c127883f0072 0x13c1098097812e 0x3872027c50d00b6 0xf402741b38a5e))) (q (q (w 0x37c41c5403d801a 0x13e38c86a507e6 0x75e23b8d23150d 0x17cc105c1b30425) (w 0x1d8424d8aff03ae 0x1f943ec81570efe 0xf43ee800d071a 0xb7401486e10a1a)) (q (w 0xf43ec87dd0fca 0xa4370800d0a1a 0x6bc669872a807b 0x1bcc3ee4233898a) (w 0xa643bf847f0466 0xe43ec87db0fca 0xdc0528232847b 0xe414c8847107a)))) (q (q (q (w 0xa400686e1047a 0x1d4c64e4037807a 0xa640d786af0a8e 0x29612785b30072) (w 0x217401a83451a31 0xbe4178818d014a 0x93c223801711d2 0x1b8411e82990ece)) (q (w 0x121c1cc830d01ea 0xe401b800d0e86 0xf40148ca10426 0x59437b8a5a802f) (w 0xd941b6898b10c2 0x121c00b8871078a 0xa643b383990e86 0x16cc370823d0072))) (q (q (w 0xf40148ca10426 0x5e01b83ff001a 0x5c02d80a510a9 0x84c370800d047a) (w 0x5e01e80291942 0xd60c282711a39 0x318c2f0807b15c9 0x2edc6a6826f082a)) (q (w 0x16a40ab89a5006a 0x1b8401c8299035a 0x2b9201bc4c51956 0x318c03d85c503de) (w 0x2edc395826f0742 0xe414c898b098a 0xe841728544814b 0x2940c2803509ba)))))))) (q (q (q (q (w 0x6b46558037088a 0xa642628ca11316 0x25a01ac6e10072 0x1b843bf8213085e) (w 0xa6465081ad01b2 0x5c01a86e10072 0x36014800d007a 0x233200bc5b91199)) (q (w 0x13141c2403587b2 0x1ec4c540378a1a 0x6041428c631196 0x8cc1d08419006e) (w 0xb34620800f0d0e 0xe414c850d098a 0xe414c82cd035e 0x6ba01ec50d0052))) (q (q (w 0x12cc0e1898b0502 0xa6401e8c3d160e 0x143400680290072 0x3201ec00d08ae) (w 0x13fc51d407b88ae 0x6c452d409786a2 0xd2c1ff82990ece 0x31641db80e6814b)) (q (w 0x2d9444e8bdf17fe 0x1d9c311862111b2 0x2bca073c3ff0532 0x135405283190b06) (w 0x34c1dc86370c82 0xd2c1ff80f509ca 0x1bd4366867d06da 0xa643b38dcb0d92)))) (q (q (q (w 0x2fec11b40a58072 0xe1c23087e50a5e 0x1c740528a5b0226 0x39c1ff8dcb0d92) (w 0x862052c03901ea 0x307c17a889f0402 0x26cc44a82990ece 0x34c1a586d50d52)) (q (w 0x10e436888d917fe 0x3272073c3ff01ea 0x16cc3a18489127e 0x1c4c583821d0426) (w 0x1f943ca8511059a 0xe414c876709ca 0x26cc07380cb0052 0x1aa43ab8bdf17fe))) (w 0x1b544b788d916ca 0x3d405284390da2 0x29601c834b07fe 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,127008962437301),(2,1805979735667294212),(6,136904701575220),(9,14631420108),(11,314473948358577372546760015938),(12,85771705958532),(14,8120885333),(16,544973491284549637),(20,1474612),(21,936845489248256133),(25,936830645841281160),(26,33551602631941034418470978),(27,1121523316177871012),(28,16711999542),(29,62871669594184056575164548),(30,1121523316177928244),(31,15436669071),(33,1697904891965546503),(35,12544263398417475207174),(37,963825851366547497),(39,1873559574641500228),(45,1026938377012428841),(48,616563963442872230301554606121),(49,99516339626118),(50,5172586446448372684998147017162884),(51,92364681420840),(52,1603340847750594565),(53,1333091880732508167),(60,4103509998749526093514718898381470790441811972),(61,136904701567028),(62,262468980437398880948345544710),(68,761166616981053492),(69,8052884167513039563336315427954692),(75,4501514516274065588301),(76,837764099563708551),(79,113260906021007),(80,1026907036435193956),(82,75264155144209811615948852),(83,62870636581019528467644549),(87,572019281995685941),(88,59380540940373),(89,155037179535383),(90,17614360242809067532587891706348871684),(91,124824616366432827151122451),(92,229255758520380),(93,571991241227935785),(94,9187505487084369928276),(95,886458768070675109866157563942),(96,1026907036569444452),(97,517290344783778397352031808865659641085996),(98,14352044305545041469484),(99,9445881510652360188111),(100,1026907036434858069),(108,1687709),(114,80273342496881),(116,14228766804),(123,1842018981268070406),(124,1072088114281993254781722206246),(139,155037515333659),(143,66527702065237),(145,15385156547615750807578),(150,8486529149602854527017),(151,779215654804922503),(152,15301640277),(154,5792975780109901430917),(155,9408969982263881269300),(157,262463237633895815541051154436),(158,1153061707776221399),(163,14020912664082144206868),(164,421967749017621098016838501415330152333316),(165,77077359874610465344946338),(166,222108194734179),(167,224307217989731),(168,66524010659876),(169,118209782145156),(171,163),(172,120411020517511),(178,549494685581328461),(181,10773132750418941878276),(182,5172633488774476053746941877870742),(183,762659319474357768217977749508),(184,1745008),(186,1657386790648389673),(195,102767107202295185338417206),(196,13825712261),(203,130881457555906122228359190),(206,262460819745340580137078677510),(207,36573769570976976991485972),(208,25301082165),(217,572019281861713988),(218,1035923583082487942),(220,14021128844013835231240),(221,20741886032354377318435768045533095947593375396582712001544236),(226,954862636805177428),(227,69827109421116),(228,75264155698215794077237416),(229,9408965503956981047446),(230,153935319040007),(231,84634179273845880473698312),(235,9445705861466839720069),(236,9408879927867479441540),(237,116560313417749),(238,140204511453359),(241,1806001728584532012),(243,115466436739914812774383671),(245,15237402456538739040278),(246,67103315912816914985099409),(248,1819524075560099884),(249,117110337724468),(250,207266130042957),(251,102266259734690),(253,391859900516835350),(254,2150158270771006118243477641109550),(255,1711543788449021997),(261,76775977064471303058792516),(263,4685981958111746293808),(264,101717040758837),(265,139654688727166),(272,13209264929289064030255),(276,1153061707776245979),(278,1144031967324389497),(279,4237642542518147976566425146743491240563064873),(280,117661972529273),(281,574474002144071865029189091496),(284,959370086870974611),(285,1035945576267456614),(289,169328482099220),(292,1333121018059104264),(300,11879645328),(308,14295679030),(312,1031444175261311109),(314,14698332214),(315,3800421139085556785172),(318,51177427909326672617222310703468265476),(323,180875367579668),(324,1842030525804920878),(325,229255758520388),(326,62129185660981),(340,210015244501039),(341,69217939977471082215030897),(342,92369513513000),(346,1657386792662114345),(347,274854729019061315146927759404),(348,517285692059805596275738639152109695909932),(365,126941712344346214680379418),(368,767554863178799545422083964932),(369,981889732597473426),(371,105015844151461),(372,101561870416187248460988424),(378,1878063173799157820),(384,33249260460539738191224854),(385,16644743288),(394,38085074311363111413989420),(396,767611684168060962188527058950),(402,1144045709810942134),(403,7181353014),(408,14056914439506230026321),(413,6653437517734143567478510355283974),(414,484580037223544979833145699940831389499438),(415,102762605759835960655773702),(416,8120664115),(420,15238487854838012633143),(425,11363685274753373192237),(426,15237582624166085443646),(427,11953940565911115702276),(428,262461726476630302804435681284),(429,34156213174254881468891177),(432,116561924366468),(433,8412652158497456267406),(441,56630687752199),(442,12027736550504854511622),(447,8412422442476639387748),(448,126457663250566),(454,954855486757838888),(459,108208269694890482143649862),(461,15053020595190753755202),(463,180325276237845),(465,1878068120661958733),(466,1148539962515472529),(468,544997684231839829),(469,940872817421031300909836484654),(470,77077212170041940461641873),(471,5172564151134810639860319990743185),(473,99143871148965503038455812),(475,1540278906819895303),(476,1824004582758588422),(477,140752388292813),(481,14228693133),(483,4685981961960037007408),(484,1941645),(487,210015244394575),(488,69827109462117),(491,1860056472676393039),(493,572019280922140680),(494,572019281996005463),(496,9445881505704557863119),(516,42540468498606082556513490065899716742),(517,14757823148216879308818),(520,66523205255204),(532,66525151658025),(536,13208364209366274596947),(537,6288121451134050686827150770102322),(544,463926292795531319),(550,1040450275608510599),(564,69827109167174),(566,102265051635858),(567,3210116313280856645670),(568,4685743240939995267092),(569,999903583431532686),(576,14430150839),(583,118211795779732),(594,8449613206687674122437),(599,1148536116372553878),(611,15436906723),(613,69826236604464),(614,572019281996062790),(618,62129185661010),(627,1657394489444892719),(636,33854018585804027250196524),(638,59244043621148172366184581),(653,572023680713678910),(659,886432171481282706975266553959),(660,262474118076930293647676858374),(661,14648255077280829849604),(664,114859317102700197465989140),(665,3210012724991399206932),(670,208915397386285),(671,13429734148748914294828),(673,15906668748),(674,15906472108),(683,13503521126143398363182),(684,13503584176538181550126),(687,140200551833772),(689,628943061382923777836328272007),(690,77380661294731186580938902),(698,911213333594141958286417928200),(707,1945622115810689074),(726,1333122118241878057),(745,68623971448030684283894035111118954518),(749,7748194942240954539450896461873196),(763,1751936540138848260),(765,1769950940997263366),(766,1787965337157812228),(768,1751958533056086060),(769,1823994134176776196),(770,927853683961716870),(772,229252201357332),(773,463918595073040422),(774,1873531533537984534),(775,696373),(776,63477573957288180182837350397078986774),(777,3547445),(778,1860056471401062438),(779,25503424572),(781,14646976032994075500562),(782,1612345298024325127),(783,12685009052),(787,3514649),(788,3547417),(789,3186971),(791,3318043),(792,3350811),(794,3252517),(796,3350821),(797,3186983),(798,1031444175731146949),(799,3252519),(801,3350823),(804,25502113852),(805,972895731307806868),(807,508962287257034793),(808,124826092160020613624643610),(809,126035017979635242799349786),(810,1783483730447679532),(811,14352044320389790793794),(812,1819512527466643500),(814,2271773491464582780508344156209156),(815,108210298332287599078989862),(817,14499618272979467206722),(818,14942340130748496445506),(821,162730942472230),(824,1117012568382251128),(827,1400689311288770615),(830,3547447),(831,1121500773102297223),(833,1878068121400131634),(834,1148548762098712766),(841,3547457),(843,1396149423549374486),(844,3252549),(845,3318085),(852,3481929),(856,3318111),(857,14610298737421724516418),(858,66524480446484),(859,756685010740740136),(864,954843394345042004),(866,4686022494356817502246),(867,1148539963320803478),(869,1616862092798517349),(873,3449175),(877,1144032512986611838),(881,963850593599782998),(883,1031448572636569773),(884,13208440776058034995287),(886,80274013601924),(889,62129185677397),(890,3481957),(893,2941225),(895,3449191),(896,3481959),(897,5963283469650676715366618245554181),(898,38387453520386983515840553),(900,1261054627659563013),(904,13540387581146570522690),(910,3481969),(911,1121523316177961144),(913,1860053722890649650),(914,51177427936563469212387987540404125700),(915,51177427936563469212387987541813526534),(928,15237506057473788264470),(929,69825297309751),(934,3137893),(935,463926292795531286),(942,1000371018179327176931267133493),(947,1491011),(963,544968543817842708),(969,70126220505434224914317367),(975,1040449722765156487),(977,76775202080543825650565174),(978,15906414781),(979,69521425955105635693084806),(980,544968543952085012),(981,6896281737245057883437319374520340),(982,1400667318572466196),(983,1121514516997644423),(985,1261054628465025046),(987,210015244378183),(989,972894631593811989),(990,9408654724793481052317),(991,11363649242107861958661),(992,631425289318279795305568993495),(994,14094316844858177626215),(1003,13208440776058034905139),(1009,38387453520383686658678806),(1021,1612356293946564646),(1025,1657386792661942313),(1026,1144039658134085701),(1037,959367338091946117),(1041,522466313918402277334697787524),(1042,25502253109),(1044,14315123807345938309124),(1046,1878047778421571637),(1047,1148536114761842854),(1049,1720444882952609847),(1051,1116972980930379896),(1053,26297272802364131995992084),(1058,186922681139205),(1071,2150187974379703077300932383662086),(1076,1261055727171174407),(1081,14905446623357811671084),(1083,1657386791655301168),(1085,8560320698774942154901),(1089,1040432131183337622),(1090,828761848849604741),(1091,855785096552554646),(1092,999903581418184846),(1093,210015244501054),(1095,9371945888629166096526),(1096,1711554782625964100),(1097,936862533826240647),(1098,3416421),(1099,34156213174253781957345348),(1100,1387155418501275701),(1101,72241804080033096134967464),(1102,3383639),(1103,3210102802482377187336),(1105,3383607),(1106,3416445),(1107,421971238626495623837783361260723659489286),(1110,14093884496544566927422),(1111,1153061708313116883),(1112,549494685581328444),(1113,140754200223928),(1114,549498534945792082),(1115,1396149973036736534),(1116,391859900516737044),(1117,3383679),(1118,3137917),(1119,846776246285262988),(1121,572019282331623504),(1122,1878063173933506628),(1123,69827109437502),(1126,32040039506532928642973762),(1128,55531041890345),(1129,120407060562062),(1130,1148519072331514006),(1131,1148519072331612310),(1132,3416405),(1133,544997684097491004),(1134,3449173),(1136,140204444147891),(1137,792713258406576209),(1138,940872515005181023456139509826),(1140,2287643989510520619030),(1141,3137857),(1142,2150098843603716459575852614696964),(1143,1715941284600668222),(1144,1387138925356941332),(1145,1724940787072729168),(1146,14020912666833674739757),(1148,262470492037476332793191841836),(1149,38387564016181300592812052),(1150,846777897163399315),(1151,15237433991081509568534),(1152,544965795038658580),(1154,3416373),(1155,25692699239112873404039188),(1156,2924885),(1157,6652877963395630028434681800736772),(1158,1148522920622260386),(1159,3514709),(1162,1012738319093439253098075930628),(1163,140204511797431),(1164,188022327394323),(1165,3383655),(1168,15384967400829514850324),(1173,20737638460),(1174,549472143445098516),(1176,3121463),(1177,1396185707164614694),(1178,2531625),(1179,7047484998006233858196),(1180,846777897163571333),(1181,1017933926738911410),(1182,170982246285372),(1185,314473646385412919117069566022),(1186,3449161),(1188,25503309946),(1191,3449129),(1192,27985395772),(1194,1387141674270367780),(1196,828762948898160788),(1198,1697926335664152631),(1199,1396149973036736550),(1200,188023401275411),(1202,1396161518378606630),(1204,828762948898046100),(1206,3121495),(1209,140201625510042),(1210,1148555359436914863),(1211,9187302802008508219542),(1212,25502408812),(1213,1396214294936739878),(1214,27649851452),(1215,169330495381557),(1217,187472437239861),(1219,125356540272694),(1220,65969227100266819955277148344132378645),(1222,208915732987964),(1223,140203706269883),(1224,3984951637365536497717),(1226,1121523865061089461),(1228,14093884496544566927454),(1229,208915397484589),(1230,1711434936193818669),(1231,3514697),(1232,828762948898177174),(1233,140204444393656),(1235,180325276237865),(1236,186923755413524),(1237,186923755413586),(1238,13134590743870720876585),(1239,911223009391568946601518563369),(1240,9408915964910768808070),(1241,180324605132841),(1244,1026920776303419446),(1245,208915397189701),(1246,235850948968468),(1248,186926976639044),(1249,846777897297813668),(1250,3547433),(1251,1860040527677186103),(1252,279806489139345388991288778772),(1253,8449437548707872874653),(1254,1121496924677243028),(1255,252565763055637102945328340998),(1258,9408965503957450866838),(1260,61150491973822813080957092998769090568),(1261,851279847053607069),(1262,229253879201852),(1263,169876023050248),(1264,3984951637364395507720),(1265,1044962122512515238),(1269,828761849185280148),(1270,140204444549335),(1272,1121499673590669476),(1274,13208377720165357707305),(1275,1121500773102297238),(1277,34156176199688194714189870),(1278,1720444882952634419),(1279,1657386792527716400),(1282,3210116313280722427957),(1284,1153058409375260853),(1285,1148555359906676919),(1286,36574138591452135017693225),(1288,17047396478),(1291,3209981195944777252884),(1292,1396146124611698710),(1293,103374594950228148538884118),(1294,8560320698775009263749),(1295,17046683732),(1297,27985395820),(1298,208915397443637),(1299,10920927384338228887560),(1300,7674638263315883761806),(1302,122058542530583),(1303,1126024165952250003),(1304,936857034120347781),(1305,180325276221445),(1306,1387176309423513620),(1308,1711434936194211900),(1310,122060220833942),(1311,210015244501047),(1313,572019281995685929),(1314,631419243840446821342454792354),(1319,1040450275608510671),(1320,120411020517574),(1324,1031448570488528965),(1325,3726634162789846163476),(1327,38387896273771052065546287),(1328,229255422976036),(1329,60150848751903525773131908),(1331,846777897162416149),(1332,314470321470415540720478142508),(1333,126037453499358650271703108),(1334,9408875406123427233942),(1335,108202661326193491427246103),(1339,71637415020244223690834056),(1341,572019280922140720),(1342,4685981958111746293798),(1343,463918596079403028),(1345,34156213174254881670037540),(1346,1531279404348096589),(1348,1071983720074371111),(1350,828762948695810071),(1351,124830151204916428565831735),(1353,8188272700),(1354,8523817020),(1355,732948758531360015135107252228),(1356,1612398074918617126),(1357,67102135280663800927461526),(1358,69827109306430),(1359,846777897163235461),(1361,1035944471051493460),(1362,1035945576267300947),(1363,117655261208647),(1365,463918596079673364),(1366,1022420481855627428),(1367,1022418282630906004),(1368,1148536666665304214),(1370,6789226075723526119559),(1371,8523224525002509566087),(1372,1612349146651090982),(1375,8449437547608159715461),(1376,1715930838569099349),(1378,828762948898250902),(1379,1612349146651205670),(1380,828762946816958503),(1381,13577375657532561612848),(1382,911200947159412255368883830832),(1384,824244503850303620),(1385,1842008535035191302),(1386,1612349146650828807),(1387,97318457376933),(1388,25502408764),(1389,1531279404348096532),(1393,116558702747783),(1395,38387896273771049448300582),(1397,210015244632126),(1398,93701196901639459355156502),(1399,1130533264211607716),(1400,9445881505701738938530),(1401,881501563282706316697627066372),(1402,2150190453584585897409895756611588),(1403,1333157302144147492),(1404,1787965339640979460),(1407,8523395679932774629508),(1408,277331515939669825596911108140),(1411,140204444549304),(1412,118209647976595),(1413,1396149973036711957),(1414,66526292500501),(1415,93698687811147172499873813),(1416,767549121592844646420087619588),(1417,170428463505427),(1418,544961945942671368),(1419,544961945942654984),(1420,77380661123576807749419170),(1422,572019281996062807),(1424,999917327528108167),(1425,1026918033095172228),(1426,1878056575655444533),(1427,13208332681418425950249),(1428,1612358493171146819),(1429,13208440776058035019846),(1433,1121522215793647785),(1434,1144034166146474110),(1436,1261055728110698504),(1438,1603343596663906372),(1440,25502244924),(1441,1711437684973281340),(1442,114856365533520330727522364),(1443,186922681647127),(1444,3113067),(1445,25501859899),(1446,8377269068685465818510895134269462),(1448,1117010915222388856),(1449,1720444884831576111),(1452,9150431836806961201300),(1453,14094708658021262041135),(1455,33853834064321745236099138),(1456,195720251220004),(1457,66527097954324),(1458,229254953082957),(1459,3113019),(1460,38085074455495893286748226),(1462,126457864577158),(1463,1612345298024915023),(1464,1396170314471628822),(1465,1603340847884836932),(1467,210015244501051),(1468,1819512527802261548),(1471,14094969866803542089776),(1472,1333088032240345093),(1473,1540287703248683030),(1474,1333121018260430853),(1478,972895727079120967),(1479,195720251220053),(1480,1720444884026376251),(1481,122060220833990),(1482,1711554781082427469),(1484,1657394489444655145),(1485,27985436732),(1486,186923084324932),(1487,8523817013),(1488,180326685523973),(1491,999917878961037335),(1494,1603343596529541197),(1496,1026940575633998021),(1497,68916815471344631917691028),(1498,2941239),(1499,9798992004),(1501,1148536114828992690),(1502,1148536114828992693),(1505,1130504673687797908),(1508,117110136283270),(1509,1950128461331210262),(1510,564557484106178380711255556244),(1511,7859209291242790887558),(1512,4685743240939995267094),(1513,1040432131384615062),(1516,131407076245695),(1519,186923755462741),(1520,999919526551462030),(1521,210015244632158),(1522,936845491261546636),(1524,64382089111547529435299997),(1525,792713258406576263),(1526,7674552685026553741448),(1530,195719848542285),(1532,99143944944950097314693188),(1534,1396172513025081391),(1536,188571949088836),(1537,4827787959671130380271401805692950),(1539,1076487318427582614),(1540,1396163716931960851),(1541,186922681532421),(1542,8120852540),(1544,9408961004756541432034),(1545,131407076188294),(1547,534854480019739119655786397847),(1549,8377090783557078043452415968731206),(1550,140204444418232),(1551,1603343596529418276),(1553,1477236208819552264),(1555,508962289807294517),(1557,1612350795918622799),(1562,824251100920053800),(1563,6678478045741919027240),(1565,69520245219352135872135336),(1567,66526158225428),(1570,3800484189481279455252),(1573,25502244917),(1574,8449437547608159789189),(1576,1878063173799157780),(1577,4169428086949341995044),(1578,1531276106215890964),(1579,1878068120527716429),(1580,1540278906820018231),(1581,8120918076),(1584,9371981886633818906665),(1586,1387141674270367764),(1587,62129185398825),(1590,8120721449),(1594,544997684097597508),(1595,140754603065534),(1598,63478284034711521827191134588122882070),(1599,66526158405700),(1601,140200551743650),(1606,972894631594926228),(1607,1261055728110870548),(1609,1148536116573946006),(1612,3800484181234002763814),(1613,1860056473280430135),(1614,1720444884832075831),(1616,140204444549336),(1618,1148536666665402503),(1619,999917878962151559),(1620,1121518367436087431),(1621,9187523510829668032647),(1622,1040453574143393927),(1625,1441214007326711849),(1626,1148518522240155798),(1627,1396185707164614678),(1628,1396185707164639254),(1629,1657386790648406055),(1630,9445881521098660233422),(1631,1950128461331185702),(1632,1616862088905768998),(1633,175929444253741),(1635,1130525566757953671),(1636,7047480483959836647565),(1637,1441221703773904944),(1638,38387564223370526038982704),(1639,936845489248239751),(1640,1076479072627450006),(1642,1396185709312139317),(1643,140754602885328),(1644,15906472125),(1645,14647106646730057334788),(1646,1603340847884836949),(1648,25502367789),(1651,140754200363221),(1657,1860038328989499447),(1658,12544168821176234729492),(1659,9408884439714383716527),(1662,16040902799),(1663,13909236889828251312135),(1666,1603336999258464292),(1667,136351858475049),(1668,127008090284179),(1670,279808000370424893023302664236),(1671,1720444884026613847),(1672,1387137825644060713),(1676,2576128491667288936085707345477676),(1678,1121523316177797284),(1680,140204444410040),(1681,119860794368133),(1685,126452360929359),(1686,252559716987521837668862312452),(1687,2150098842696874529921138170052612),(1688,1612345298024448007),(1691,51177570019895351799639026285452345350),(1692,4685981958108994789424),(1694,8523817068),(1695,124833028351988749761298454),(1696,4464607518425262374934),(1697,999917878961954963),(1698,11363649242107862130708),(1700,116558701961237),(1701,1121522215793655977),(1704,13909417055807471452239),(1705,1540282755446358095),(1706,846777347407683748),(1708,77078245444448234050519202),(1710,1261054626384470024),(1712,1396163717401862197),(1713,25502253115),(1716,117661570228361),(1717,10920927384338698674184),(1719,210015244632123),(1720,208915733028965),(1721,1720444884228038718),(1724,1261054628464869384),(1728,1130507972356915350),(1729,1612349146651090995),(1730,207266465587301),(1731,10920936392637465042952),(1733,4686017992406860439614),(1734,1540300897656692758),(1736,208914457518133),(1738,10920756244804012417032),(1739,1540282755446136851),(1743,9408884439714182652111),(1744,1657386792527724585),(1746,1697904892972613687),(1749,140754602672239),(1750,15237582624166085582910),(1751,6004321182253595136336352428212229),(1754,1153061708313116735),(1755,1040435979809628329),(1756,10773132750418941878293),(1760,314468810017979606455774847022),(1761,1319612968828518444),(1762,25502253147),(1763,311994441502579288907440308268),(1767,162730942472228),(1769,544992185599803414),(1770,11363433067675876753413),(1771,126035018141784072717393970),(1772,2576170584952838601561957374214188),(1773,1441214007326769193),(1775,1148554809681158351),(1776,936828446482432135),(1778,1720444884228038750),(1779,202317723689001),(1782,1333091880732368901),(1785,1387137825308483604),(1786,7305658333200229924999),(1787,1720444882952626235),(1788,14610330271413866733609),(1789,25502253107),(1791,104465954168995),(1793,24696938537),(1794,180326282944580),(1795,196821105041475),(1796,10773389486384832880644),(1797,945894393560868001294238335014),(1798,1842034377115516977),(1804,101167352012950),(1807,981897982156013608),(1808,113812205387921),(1809,59243416400319521383055493),(1810,792729751416569992),(1811,105016045478050),(1813,14315123785353289572356),(1814,1031427681043259561),(1815,105015642783906),(1817,119860593524892),(1822,1387141674538803220),(1825,32039855016569794759639046),(1826,6896281735733863701920082846433286),(1827,14093884496544566591535),(1828,1720444884026351671),(1830,463918595073040425),(1831,56630687752233),(1834,153941627289608),(1836,1477237308465381417),(1838,9371990951566763212966),(1839,999912929481670801),(1841,14093884491596093415511),(1842,99143871148965503710101574),(1844,1040435979809603719),(1845,124825649622825273462874167),(1846,4686017986907825815607),(1848,1711554782961508429),(1850,1144014372185038888),(1853,999917878962077875),(1854,999917328870719671),(1855,4685981957009483161648),(1857,4538408008819061309486),(1858,175926021627952),(1859,4685981958109129048105),(1860,218257487446025),(1861,140202162692246),(1866,633902378359608692429211500750),(1869,108207052182773762571952211),(1871,812187196989031196101783388166),(1874,968375087236694163),(1876,20737679420),(1878,6653363285463187350857177060900905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29428e85231169 0xbb453340a587fe 0x225417a8c51183e 0x82c42a40e78696) (w 0x1f6c28882cd160e 0xa4052804b0696 0xedc723885e814b 0x1d4466182a70546)) (q (w 0x16cc34586750da2 0x156c06c41ad861a 0x4c20d8c5e9035f 0x29603d803d014a) (w 0x5aa030c0611079 0xe6c45286391336 0x16145fa84d3035a 0x16cc14c87670b06))) (q (q (w 0x160c29780690a5e 0x1a62c281ad112a 0x151c5d684bf1805 0x139c64e80c3067a) (w 0x1d645a2899b1ac6 0x19f444a88a50e3a 0x1a415186750cf2 0x1d0c2978489090e)) (q (w 0x211c10985b3061a 0x1f6428882cd160e 0x20f441f80f500c2 0xf403d80a51086) (w 0xe414c876709ca 0x3600684590052 0x37ea01ec34b0365 0x18615182e10a6e)))) (q (q (q (w 0x1f92034c54f13f5 0x34b203dc86111a2 0x100c151895f01e2 0x19d4337890f15b6) (w 0xbbc1838b251132 0x35412f82990ece 0x42c15240a591a2 0x191448288a31a8a)) (q (w 0x1cc12f8a270c8e 0x6b64ef8d448187 0x199c242857d1935 0x5a43df8aff120e) (w 0x32e20d9c25f0036 0x2a3a0e1c5b30cee 0x226433388a30866 0x6b2100c25f140a))) (q (q (w 0xa92105c0d100da 0x97c33e861304fa 0x11ec31e8bb08433 0x2e4c51e8c1708ea) (w 0x126c2068a4f02ae 0x6b603981ac846f 0x19ba11ec457046d 0x76c1a58899137a)) (q (w 0x1e3417b823d0f12 0x76e006803904f2 0x6cc07880a50cb9 0x32e45898b5b0a7a) (w 0x228c45d874b0696 0x199c30988610176 0x35444c847111f6 0xbdc0ab85b309ca))))) (q (q (q (q (w 0x42c5e540a5861a 0x211c47d8b450e96 0xe417b830d014a 0x362052c457001a) (w 0x29410985f3018e 0x115c11b81db08ae 0x32ac6848bb6814b 0x2ee2868457098a)) (q (w 0x172c0c58cbf0e95 0x1374018852d14ee 0x2ec0be8d1d006e 0x3401c825f05ee) (w 0x27b410985b3098a 0x115c38f82cf0a1a 0x9e401c8299014a 0x183c00640a5801a))) (q (q (w 0x1e2c23e80a5107a 0x11640e440a5814a 0x3413c80390532 0x101c08b80b68177) (w 0x285c0b081490a56 0x195432c89890c5e 0x63444e82990ece 0x97c07a88a3054a)) (q (w 0x31e1798b4a816f 0x24144528d11016e 0x45e12f86230c42 0x52645183071ac1) (w 0x25f20d9c6571051 0x52617985b70292 0x1a642fe836d0765 0x191435181bf1bf2)))) (q (q (q (w 0xa643b380b711da 0x24d46e740b780e6 0x726125815d1a22 0x3443d980cd016d) (w 0x72408b8149191e 0x285a05bc25f01ea 0x210c01b80d502b6 0x217428680bb0466)) (q (w 0xe414c81b7016e 0xde00680a5085e 0x33540e1856b1279 0x16cc07a82f717a2) (w 0x29401c800d016f 0x339c0fd883e8177 0x144405d82130be6 0x3401c80f50fba))) (q (q (w 0x3a201bc0a5006e 0x377c28685f319ce 0xbdc05b82010426 0xe401b84c50a1a) (w 0x304201bc0a5001a 0x2dc3c48213035e 0x3405280390de6 0x2dc10940bb806e)) (q (w 0x2ec074c4591942 0x2ee0528039001a 0x29400680e90071 0x12842f981b081d3) (w 0xe405b87890426 0x3a42c480a5001a 0x14bc05d84bf1322 0x2de00680a5006e)))))) (q (q (q (q (q (w 0x2ee14682ad0efd 0x2dc2888037001a 0x1bd43a38b48816f 0xbcc06688ed16c2) (w 0x30c0e4820b035a 0xdc05b81630c9e 0x3d412f82990ece 0xde0068039014a)) (q (w 0x2de17d83530b95 0xbdc66a8b9b0ce9 0x2941098039001a 0x211c01b81708187) (w 0x34288850d00f6 0x7ec423407b806e 0x3d403d85f319ce 0x3401b8039014a))) (q (q (w 0x1f042f7400d8186 0x126422b85f30bda 0x32f41ce8482806f 0xb3401440398452) (w 0x29645e8b4280f7 0x30e49083430a61 0x112a074c4c1184d 0x1fa208bc41501fa)) (q (w 0xc1c06241499942 0x3ac4708a6c818b 0x343ef8a7f001a 0x9ac4f58b1882c7) (w 0x32c06a80290592 0x58e3ce85f302c6 0xafc160831d0369 0x6b661a86b704e6)))) (q (q (q (w 0x8a20d7c09501b1 0xa20d8c00d0926 0x34408941c39272 0x66c03e406f80de) (w 0x13a42e9407d8332 0x266473684311a82 0x22ec48d80f50a92 0x122418983aa8393)) (q (w 0x343c5f188c71c92 0x1cb445d872f114a 0x1545b641db8b3a 0xfc0418a290146) (w 0x99403e8aaa80ab 0x19f43058cc30546 0xdac1ff84390db2 0x192424641fb81ea))) (q (q (w 0x1ce40cb872c8403 0x3840144197861a 0x82e4fb802881c3 0x1812109c26f0051) (w 0x5040a2847f011a 0xdac73642299c42 0x15a46eb8e648467 0x17342e4869905ae)) (q (w 0x361433286b3029a 0x1cbc45284871a32 0x1cdc4cf872d07ae 0x16cc2a885490b3e) (w 0x8de2a883aa829b 0xa4001830d100d 0x27ec19e883f05ee 0x210c40c8581080a))))) (q (q (q (q (w 0x2a8c1eb872f112a 0x22ec6fb888b0aa2 0xe4a11ec59f0e5a 0x532125c9bb07ea) (w 0x22942a883ab03be 0x166439683d70e5e 0xbfc014414d890e 0x5fe0bf802884b7)) (q (w 0xa20b9c1730051 0xa4c014426f851e 0x9f6442802884e7 0xa2140c8870051) (w 0xb2401442858522 0xa4614a8028851f 0xa2149c2970051 0x37c0144295917e))) (q (q (w 0x36e06d802881bf 0xa206ec0dd0051 0x5e401440e381c6 0xa5e163802882f3) (w 0xa2135c26b0051 0xbf4014426d84da 0x5ee0bd80288537 0xa20c0c1810051)) (q (w 0x9e41694185830a 0xabe4e18028855b 0xa2163c9f10051 0x276c01442c992d2) (w 0xb3e4e68028859b 0xa2169ca090051 0x24dc01442d7953e 0xb76562802885b3)))) (q (q (q (w 0xa216fcabf0051 0x2abc01442e5955a 0xbbe584802885d7 0xa217eca6b0051) (w 0x2d6401442ff961e 0xd1e5f48028866f 0xa21a9cbc90051 0x2f34014437b8cfe)) (q (w 0xe1e5de8028870b 0xa21ccc7af0051 0x272c01443ab986e 0xede62680288763) (w 0xa21dec9590051 0x206c01443bf979e 0xf366aa8028878b 0xa21ebcbd30051))) (q (q (w 0x23f401443e38f7a 0xfa6716802887cb 0xa21f5cdb70051 0x18c01443ed89fa) (w 0xaae155802880c7 0xa2001c0030051 0x2f0c01443f79342 0x101e4ca80288807)) (q (w 0xa20c3c279030d 0x71401442398472 0x9e61d68028838b 0xa21d6c3af0051) (w 0x34420402981ce 0xd444540e79092 0x2dfa01ac5b30bb2 0x1cd438e872d1176))))))) (q (q (q (q (q (q (w 0xf3c3db8390875f 0x105e57c8112879f 0x106606b81611201 0x10960df8a890721) (w 0x109e08080fb0dc5 0x229a215c3b70461 0x3446ea43118622 0x10c632489fa885b)) (q (w 0x371416a8b5303f9 0x22940e38d510ae6 0x231c39a871d0e5e 0x166c0fa872d1176) (w 0xd4414541fd8b66 0x14bc4528dc511f2 0x9b414d829085ab 0xbae17584de8537))) (q (q (w 0x56c6e78a610c8d 0xbdc176824f066e 0x21f4431852f0fce 0xa26178828886a3) (w 0xeb61d683a50599 0x1ae476806b0c05 0x14bc29b8dc31c11 0xbec0b38c528867)) (q (w 0x2414452814682cf 0x216c1e8886a828f 0x14fa17dc86d10de 0x1c1c1e8c6031742) (w 0x29a430086591b8a 0x13ac0cd826508d2 0x231c2aa82a70546 0x1cdc4cf872f114a)))) (q (q (q (w 0x167439c867d1626 0x196438683d08873 0x19246e282f10512 0xba21e8c469119a) (w 0xe546e2853f069e 0x1b7c3018e890916 0x196432a86bb0e0e 0x24cc132860103c6)) (q (w 0x10e407883d109d6 0x231c2aa85530466 0x1a4c0ff8737133e 0x2c4c39788a50b66) (w 0x22ec44587390cfa 0x231c2a4859d0e5a 0xba618688191086 0x227447f86110875))) (q (q (w 0x3d43c985d51176 0xcf21a7c59d0e5a 0x1a5c24385d516e2 0xcf411e8436867b) (w 0x143c41f8b450a5e 0x210c2a8854f069e 0x1ce433e80f51032 0x227439788a5112a)) (q (w 0x8da11ec59d0e5a 0x53421b8833080a 0x3d42d980730496 0x22ec44e872f114a) (w 0x167439b899f0e5a 0x8f43ec81db0a9e 0x2104421881903b6 0x167439685b30392))))) (q (q (q (q (w 0x2c9a0a6c847107a 0x246c15081c98b06 0x1ce4396867d03b7 0x1dc5188e22846f) (w 0x71404a83f902f2 0x1dac3cf80d90d82 0x166c0d0878905de 0x23b20d0c841029a)) (q (w 0x19ac75682f10042 0x1f644238ddb049e 0x151c40c88430b2e 0x1cdc4cf89c5118e) (w 0x22940ff867d1626 0x167439c86930e5e 0x21040d0830d0b66 0x12641f041a185d2))) (q (q (w 0x8de0c98236847b 0x176a174c2310f2d 0x2e446ec433d919a 0xfcc1fa88bb115a) (w 0x225c3778247049a 0x13041a58cdd199a 0x23bc512434f8a92 0xb04161826b060a)) (q (w 0x16cc3658ac70316 0x35ca161c52f0a92 0x33043fd40a5814a 0x1b121e8cae70afe) (w 0x14bc05843e18326 0x3160628e2a8163 0x1c9221bc15b1a09 0x5740b0858313ea)))) (q (q (q (w 0xcda21ec28304fe 0x1dfa21fc2cd02fe 0x2a543f4444388fa 0x16cc45d81ba888f) (w 0x11760bf82908377 0x604148446184b6 0x119e1a18e0488cb 0x672235c6fd0dd1)) (q (w 0x6041634471809a 0x15cc102832e88f3 0x316c47c4205849a 0x320c2d88acc8923) (w 0x7e44cd8537049a 0xbdc06a80c28927 0x14dc24840c3914a 0xfcc2b84495931a))) (q (q (w 0x1cbc30980c2893b 0x1a7c5fc40c38e72 0x29440ac83808947 0x1fea1c0c45702b3) (w 0x387a10fcb53043e 0x17cc09e83bb047a 0xe021ddc457001a 0x5121c0c00d074e)) (q (w 0xedc57f44a7807e 0x102422344a99cf6 0x614155840305da 0xc262800701be) (w 0x26c60383ee8813 0x12d420486b70206 0xb4417784a9096e 0x1e741bb80030fca)))))) (q (q (q (q (q (w 0x743ed849700ce 0x387c22187d90fce 0x324a204c47f08ee 0x46c19282850b26) (w 0x5141f780cb0252 0x40c04d8047027e 0x12d424b83cb0082 0xbb40ee8446864b)) (q (w 0x1634136833703ee 0x1adc16f818504fa 0xbbc19283ab088f 0x387c3ce87e105a2) (w 0x1f6c033847f08ee 0x166439788d9003a 0xc9622187d90fce 0x1fa42d885610bd1))) (q (q (w 0xbb41668a950b9a 0x54c2b244a98f3a 0x54e0c281810abe 0x32c1d58041008d) (w 0xeae22187d90fc2 0x7c432c8555118d 0x105407f84508963 0x1041dc804681ff)) (q (w 0x338425880ff0d6e 0x6140a987e90b66 0x1f8419284a9066e 0x743ed84970faa) (w 0x23641d588a516ce 0x10243ef85990e5e 0x387c1e580670fce 0x110c3ec847f08ee)))) (q (q (q (w 0xbbc35b4153896e 0xde42548337030a 0x1f6c24b84b702a6 0x23641d588a5003a) (w 0x19c3f385990e5e 0x11fc23b8e1f0796 0x54e3bf84430fb2 0x1fa42d885611ab1)) (q (w 0xb3412d8a950b9a 0x1adc0c2833705da 0x1f64033879d1a86 0x111a192c7e70886) (w 0x1e7419282d105de 0x1f9c22187d900ce 0x22941d58153194e 0x125c2cc872f11b2))) (q (q (w 0xf2c3f3801d0fb6 0x19c23f84771c3e 0x54e22187d90efe 0xb4624b8457194d) (w 0x338429f8b7903f5 0xd1472185b51b8a 0x1a4c46c88a5083a 0xee436c86d10e16)) (q (w 0xffc5558c59019e 0xec471741fb86d6 0x7ec3e9828f06f6 0x1f8402082d10fb6) (w 0xf2c26487d50f3a 0x19c23f84771c3e 0x343ef84430fb2 0xa3c1db81ac8083))))) (q (q (q (q (w 0x104006806704d6 0x7ea0d6c4430fb2 0x1f6c0d687d306e6 0xf2c26487d50fc2) (w 0x1f7c23f84771c3e 0x1f643bf8153001a 0x2d9c03e41ad8886 0x229466181fb808e)) (q (w 0x1d440cd869311b2 0x15246b98ae70eb2 0x1f843f48e750b66 0x1f4c22187d90faa) (w 0x1f9400687df0776 0x350c1db86b685a3 0x115c168826b051e 0x54c02081ad092e))) (q (q (w 0xf2c22187d900ce 0x1dfc23f84771c3e 0x19e4e082908083 0x15242be87c51d35) (w 0x139c6a882d482a7 0x14bc2d9899b1ac6 0x1cd438e872f114a 0xb4633184a2835b)) (q (w 0x47c020852f0fb9 0x1043ee84430fb2 0xd16297834e864b 0x27b40a484071cea) (w 0x1f643ea87e108ae 0x14543ef87dd0886 0xc943f38041001a 0x10405d87dc8293)))) (q (q (q (w 0x308a05dc7e50292 0x2bcc000801f06ea 0xe6c33186390d3e 0x7e2c08d050802) (w 0x24520a4c3ff1801 0x5941cd86430e06 0x1fa42d984870912 0x2e0c48c87d302c6)) (q (w 0xdac0a48c59086a 0xffc3ea87e1071a 0x1f9c00687df0982 0x1f6c22187d9003a) (w 0x10602087dd0176 0x217205dcba709e5 0x1ac32c4149971e 0xc1c035c2990ece))) (q (q (w 0x1f8c1ee41638616 0x382a0b2c0f50a92 0xc962a4891b1176 0x86a016c02d0c95) (w 0xbdc05c421b8a86 0xde61f4804086eb 0x58421e8af51a61 0xa0c2c1826104c6)) (q (w 0x22bc225416184fe 0x115c69084990562 0x33445ec42618be6 0x115c69082610562) (w 0x3c42fb4261801a 0x11418c426381da 0x18ec1318a191af2 0x141a022c16f0c66)))))))) (q (q (q (q (q (q (q (w 0x1120b7c5051362 0x1ce433e86290c26 0x288c39740458b3a 0xc6663f859d0afa) (w 0xe3646c88a51121 0xeae403801d1011 0x1912022c25f0089 0x23cc2ec43bb864a)) (q (w 0x5ee0bd804087d3 0x9ba204cbb5164d 0x163414244158b26 0x10d66a58040883b) (w 0x14141b2818b1435 0xf3221ec0f50a06 0xbb417b83cd82e6 0x111e1ec84f88887))) (q (q (w 0x128e2bf89fd193a 0x32ec2ec83b5002d 0x1340ce822509ce 0x34427401787a6) (w 0xaf40d182cc833b 0xed614b826b1bfe 0x9ac0e1861f1875 0x12a61358a6c87a7)) (q (w 0x9ac254829711ad 0xf8c166845c8953 0x68c1e683e28967 0xa5c1da8dff057a) (w 0x12ca1e6c32104d6 0x2c63b81890ac2 0x4d412c44b381be 0xf8c1c2809d047e)))) (q (q (q (w 0xa440bf802f030a 0x25ca04ec0df0016 0x177c04e82cd0252 0x10fc1f1409d8016) (w 0x37c005809d03ba 0x743b5409d8966 0x62212cc76d0eee 0x9ac14782b3013a)) (q (w 0x40407d8bb7079a 0x50a04ec3210952 0x282c11a841d0252 0x27415e889b1876) (w 0x3ec1e68bb701be 0x9ac25083210202 0xf1412b409d8952 0x12e467e82e90056))) (q (q (w 0x7dc578898f0be6 0x397a12bc4a10efa 0x11ec23a8e330242 0x7a40bf82cf05d2) (w 0x7bc23683a48243 0xd4c53f81c482ff 0x5fc12b81210196 0x1e2c19084a10f1e)) (q (w 0x41408080fb0032 0x12a4075809d0eb6 0x486113866a813b 0x358c15a89ff1b8e) (w 0x2714452871d0926 0x93c39c872f0e6a 0x1e343ca859b0a5e 0x13942e887910f2e))))) (q (q (q (q (w 0x3425081570006 0x27419083eb0082 0x87421f81f682ff 0x27fc2a38dc7131e) (w 0x174429782b51ac6 0x7a62498041049e 0x380c0f4847d107d 0x1cbc39a88a50e3a)) (q (w 0xc272801d0b36 0xfac020800d02ae 0xc8473484a100c6 0x14bc2e741e984d6) (w 0x27642a3868483df 0x1d1c4e2871d056a 0x146403981ef0e96 0x7a41a888630a5e))) (q (q (w 0x1040068003049e 0x39a4250806307d6 0x211a0f4c26b0642 0x3443e801d08fa) (w 0x11f402d41e983d2 0x2edc020817f03d2 0x39a408280fb07d6 0x274001826b0642)) (q (w 0x46422e8bb683d3 0x50454d82cd00c6 0x220c65a84a102aa 0x55613583211cd2) (w 0x2760bf809d03d2 0x404213801d0389 0x12e025884c82ff 0x1b040808ab51bc1)))) (q (q (q (w 0x9f412d8083052a 0x4d409941e984d6 0x211a0f7c07f05ae 0x20fc0f782ed1472) (w 0x3ec0e286c105be 0x7a471782810202 0x16cc2ce872f114a 0x21520f4c26b0f62)) (q (w 0xa040f782ed1472 0x9f44268e2f0b66 0x1ed413580df05be 0x1b8c0298de0843b) (w 0x38bc166808307ca 0x109c14082c105ba 0x1ed439788a5043a 0x9ac0f4801d0b3a))) (q (q (w 0x8761fc80d883d3 0x165c116825903d2 0x62c20841e9813a 0x56c1da82bd0082) (w 0xd1c1398285063a 0x9ac0f480e103e6 0x1040ad841083d3 0x298c73e8823055e)) (q (w 0x62c71782cd04fa 0x38641fb828105ba 0x7a4082849b05de 0x87401541e984d6) (w 0x4041158bb70126 0x9ac18e82bd01f6 0x2edc06f81ee83e7 0x55c07d8101059a)))))) (q (q (q (q (q (w 0x29f43ba41ef83e6 0x38bc17682bd0316 0xb7c13e81c30ede 0x1bb43b8800b01be) (w 0x1de408080fb001a 0x27413581ef0eee 0xffc622400b83d2 0x1dbc0ad83990eda)) (q (w 0xec43b586ed058e 0x37c07080db059a 0x386416e8e2f0196 0x3410582c90ee2) (w 0x7be00581e90eee 0x69c56b8cc90145 0x37c5db805300b2 0xb7416682c701b6))) (q (q (w 0x82c1648e190582 0x14e0f7800b04d6 0xb3413e83e5106d 0xa043e5831d1c5e) (w 0x28a4591826e8147 0x38bc16683b1025e 0x234c3388281063a 0x1f2c0518007011a)) (q (w 0x7a400581ef00a6 0xb9c157400b84d6 0x127c71980870152 0x40400782e3027e) (w 0x23418b80111c5e 0xe8455a803a80a7 0x404003826b00a6 0x200c00b403b811a)))) (q (q (q (w 0xc9438e85dd1ade 0x1cd445d8dad06aa 0x1e542cc85490e5a 0x5e3c8878507e2) (w 0xec10482150151 0x1e643c7808d002e 0x7e418282990eb6 0x2adc04e80111c5e)) (q (w 0x5e005810104d6 0x3a1c3c682ed08f1 0x1e643c787950586 0x1e5c16081a70082) (w 0x2741828e2f002e 0x4041358ab70022 0x4608082810016 0x640e182ed1529))) (q (q (w 0x44135828101f6 0x5e04e800b0f32 0xc3c681ad1419 0x1e443c28041036a) (w 0x35cc3ca40198b3a 0x22ec00c83d70f1e 0xfdc3c4859d0e5a 0x6618e83050902)) (q (w 0xee118835305b1 0x5c01d81050031 0x2c04e826b0f32 0x3a1c3ca40178022) (w 0x70c1e982ed060a 0x66020878f04d6 0x9ac16082dd0369 0x2b4400680188077))))) (q (q (q (q (w 0x1e2200cc00d0076 0x1e340448d4b08b2 0x641b58795099a 0x343c787910f16) (w 0x1e3453e87948033 0x25dc599818b0886 0x41422b83f70076 0x1df43cc878f0032)) (q (w 0x4400b8797001a 0x10c2005c09d0016 0x2b2c6b7830f0652 0xc3c785491ae6) (w 0x93c1d781ad0f1a 0x1e443c282970082 0x22ec39788a50f12 0x167439a871d0e5a))) (q (q (w 0xa3c3cb809d0f32 0xe5424540118016 0x154c2e48b01002f 0x176454e86b10aaa) (w 0xbc417c83290962 0x10bc2d98791152a 0x1cb445d872f114a 0x33c30d40198b3a)) (q (w 0x100462a86550d06 0x176454e80350aaa 0x23642d982f10652 0x176c5b7833c8077) (w 0x2d9429e803b0c92 0x1e443c280190982 0x1cbc452842f0b66 0x167439688bb1236)))) (q (q (q (w 0xc506878c8033 0x1e2400880190f1e 0xa5c02082990902 0x1e4404e87990f0a) (w 0x46005828f0f2e 0x2ddc0dd8329038d 0x1cb445d8a9d0552 0x662ce8737133e)) (q (w 0xcb46e081210bb1 0x6e400c8a950652 0x27143c8878500e6 0x1cb445d88950e72) (w 0x1e3429e82970082 0x1cbc452878f0006 0x1e5c008878b0b3a 0x1e642d9800b051e))) (q (q (w 0xca454e4019813a 0x6451c82b5045e 0x1043c780030f1a 0x16cc3c88785052e) (w 0x1c7439788a5112a 0x443c5859d0e6a 0xa3c3cb809d0f32 0x370454a40198016)) (q (w 0x16cc2ec8a9d0aaa 0xee2ce872d1176 0x11a401d83291529 0x443c5801906d6) (w 0x2743cc87910f0a 0x46005828f0f2e 0x660a182b1027d 0xcda01dc47d0021))))))) (q (q (q (q (q (q (w 0x116c05481ed040e 0x12f40948127024a 0x127c04a83f90032 0x55c008829701b2) (w 0x2c147809d0bea 0xc3b740118076 0x362c4bc40198ee2 0x6201dca950652)) (q (w 0x200c6d085490a5e 0x1cd4452871d0076 0x1dd43bc859b0e5e 0xa3c04e80110eee) (w 0x2e00582970082 0x3962008ce890721 0xd4c0e240198d4a 0x21e2f981b080a7))) (q (q (w 0x32f2044c4ab194d 0x147c6e3409d801a 0x2a628e8b008147 0x273a06dc55514bd) (w 0x147c15b4121866a 0x5600a82788253 0x1a2097c223043d 0xbdc0a340698aa2)) (q (w 0x6b628e8432828f 0x10204dc09b0ac5 0x5cc02041b184aa 0x6e6289804082e7) (w 0x1020ddc50f0081 0x94c02041c38596 0x1de03b8040838b 0x10203ac0750081)))) (q (q (q (w 0xa5c020417982f2 0x68e0d1804083d3 0x1020d2c1a50081 0x6a402041ab8356) (w 0x5de0bb80408353 0x1020bec17d0081 0x1ec02041a7834e 0x74e0e9804080f7)) (q (w 0x1020e8c1d10081 0x6dc0da404183aa 0x7560db8516836b 0xab20f7c1b70a29) (w 0x6dc10841f3836e 0x7e60bd84de836f 0x3262103c2f70d69 0x89c2514209951a))) (q (q (w 0x14f415182a704ca 0x8462d9830d193a 0x3063c680c10edd 0x1341b5806f1a59) (w 0x5de0bb8040842b 0x2040d880770159 0x163406f84608103 0x100c0ee83e2843f)) (q (w 0x219a06fc0df04fa 0x20f20eec875001a 0x2340da42238936 0x8be34e83b28457) (w 0x7040ca80271215 0x1b4c4a789610cd6 0x251472c807306d6 0x94e2a5849c832b))))) (q (q (q (q (w 0x53212ac1c517c9 0x11d4009414d803a 0x166c05c872e84af 0x13140be8a1c84f3) (w 0xd7c325417d8376 0xa56253844e8503 0x84214bc2270a51 0x1cb433e88a51176)) (q (w 0xb2108c7390e5e 0xeec0df402d8062 0x2645db42a9849e 0x5040a281190236) (w 0x4660bd83bc8133 0x96013802511e1 0x15c208dc2f31c79 0x23b20a0c1750146))) (q (q (w 0x354a0bac2f105f2 0x20945498e8310ee 0x1cbc45282f7181a 0x1cd438e872d113a) (w 0x6ec4f142ad8b3a 0x24341bd42b18352 0xace0bc8173176e 0x2baa15bc07517d5)) (q (w 0x197a161c30f0aaa 0x246c39c867d0326 0x160430e42cb8e5a 0x246c089841f008e) (w 0x1cbc396862911b2 0xb3e039859f0e72 0xb5e24c8ca50f4d 0x15040c1835d15dd)))) (q (q (q (w 0xefc64682568307 0xb664578c9284af 0x8aa16ec47b0025 0x41c1fb422b8126) (w 0xe6a083c1e9034e 0x7a41c342df9c1a 0x35c012842285c7 0x1cbc46c87390c26)) (q (w 0x6c464140258b36 0x9740bc829081af 0x40c1518063176e 0x1122173c2ef01d6) (w 0x17bc2c58cc71826 0x2d8c61542f38bda 0x2140488012862f 0x4a042cccf0156))) (q (q (w 0x214048c3fb07f2 0x162c01f8c92810b 0xc7624c89d5028a 0x2ac041808f03ed) (w 0x4f40ac84bb199e 0x55c03a8085074e 0xeb403b8134811f 0xbbc24c8103176e)) (q (w 0xc7406b808e8157 0x41c3b281030d8e 0x35e24c815700c6 0x15451484b51561) (w 0xc7464181390362 0x55c3b283ad0156 0x35e17180d70932 0x18c09ec1030639)))))) (q (q (q (q (q (w 0xe4c1a6800482b3 0xa8c08a810f0c5a 0x358c13286530ade 0x1d9c45286490b6e) (w 0x42002cb130532 0x1d9c110865506d2 0x32c61f40118532 0x12441f98576821f)) (q (w 0x2d0439a871d1a1a 0x39c414c87670c92 0x168439788d9114a 0xe5c67a8578822b) (w 0x4544cd85370afa 0x1cbc45288d90656 0x1cd438e872d1236 0xc2c18383050b42))) (q (q (w 0x15cc27582a48443 0x266c29b857f072e 0x229439c867d022a 0x1c74396891b0e5e) (w 0xc1c18285a10e6a 0xfcc00843258616 0xc9412682df0023 0xc740758221019e)) (q (w 0x246c33e84990ee2 0x192439b899f0e5a 0x39c414c87671682 0x1ce439788d9114a) (w 0x88618383050b42 0x3b42be82531c89 0x266c29b810b01e2 0x1c7446c8115064a)))) (q (q (q (w 0x22943248b410e6a 0xc2c18385a10e5e 0x456055831c81e3 0x43c0ab83050442) (w 0x66c697422181ae 0x3ac00d82a70546 0x1d9c09e831d176e 0x93617787710532)) (q (w 0x320c12d82ff187d 0x55c3b7817b049a 0x2c4c39788a51682 0x9362d087390cfa) (w 0x358c002856b15a9 0x442484005914a 0x267c396891b000a 0xa643b38b410e6e))) (q (q (w 0x1cbc46c88a51ce2 0x91c33e8b131986 0x168439c8693065e 0x2edc6918a28800b) (w 0xc740478c830272 0xeb4055829b023a 0x1442d817b05de 0xcbc1208247049a)) (q (w 0xbd408782211986 0x1cbc06b849902ae 0x462d087390d26 0x4f403180ab0ee9) (w 0x202055c157063a 0x35e5db84771a46 0xcbc1208775011e 0x2ac1828c830636))))) (q (q (q (q (w 0x1a4c0ab801105de 0x3c2008c5a10e72 0xb8c3c180050656 0x1264008878f0f2a) (w 0xde41d4876e8023 0x452055c7650ee2 0x23a078c15702b2 0x320c18d80d70362)) (q (w 0x23e0ab82ef01e2 0xbb405582e30f06 0xa4c26084368157 0x7a41bc806310c2) (w 0x21ac4098795020e 0x168439788950156 0xc5c02340ab85da 0x236439c8629039a))) (q (q (w 0x1684396891b0e5e 0x42c03e82a681e3 0x1ce433e80f1021f 0x3c614c87670b42) (w 0x4563c7808f0ee1 0xbe4178832901e1 0x1e44047877281e3 0x2ae055811501e2)) (q (w 0x2ac3ca808f0ee9 0x5fa008c60f0022 0x46419082bf0856 0x3782055c1e904d6) (w 0x50c00983f9024e 0x42402b805117c2 0xeac00283050452 0x128400a847f0156)))) (q (q (q (w 0x21342cb823104b2 0x1600e88550752 0xbb407883790755 0x21441d4884d000a) (w 0x7400888550476 0xe2421040058c1e 0xc84082831c8023 0x15cc27583968157)) (q (w 0xc141958d370b96 0x42c50c88b70336 0x201c12f87a9019a 0x126442388190156) (w 0x229439c86130cfa 0x1c74396891b0e5e 0xbdc420859b0e6a 0x1dac04787888157))) (q (q (w 0x2a4a047c0050156 0x201c2508321072e 0x20f41b585d10692 0x267c396891b1082) (w 0x2ae17b85990e6e 0x201a078c18b1571 0x21042e8800b0692 0x167c39b899f0e5a)) (q (w 0x14047883d0156 0xc146d58e6a800b 0x2ae0c581d2811f 0x31408ac52f1049) (w 0x27fc15c85788233 0x164403341279b8a 0x19e27184dd0686 0x14d42e741398a5a))))))))) (q (q (q (q (q (q (q (q (w 0x7420acc6490d66 0x4e20bfc2bb1c4e 0xc1c094413985da 0x6ec06185a08253) (w 0x7461ba880a839b 0x236401289a90089 0x74406a85a10e5e 0x1684397876709ca)) (q (w 0x25fc4094025839a 0x168439c8613004a 0x9744174025800a 0x35430982f704fe) (w 0x140d485a10e72 0x6ec0614025804a 0x30e2cc8005008b 0x1cbc06183751099))) (q (q (w 0x7401288550b32 0x14b41a18318804b 0x13140bd84dd09be 0x73638885588187) (w 0x74604181b10159 0xe32061c1bb0185 0xa8a0e9c52d0686 0x8c194863304c6)) (q (w 0x135c17c8db90b06 0x8e1a58c5109a2 0x7a40d483210579 0x40c6fa422184d6) (w 0x6ae1be81ab00ea 0x9f4201897507c5 0xd8413a82708463 0x137426f8d9f0782)))) (q (q (q (w 0x131400181bb02f6 0x202a001c005004a 0x1cba08fc987023e 0x16843c687950052) (w 0xaf45db890d04fa 0x7a40d48ea5020e 0x94001811f04d6 0x5b2001c157000a)) (q (w 0xa84152830501d6 0x62c2ce87390cfa 0x10412e858d0b26 0x85c1b080310522) (w 0x21ec1e08545041a 0x6ec0bd84dd09be 0x2c2a020c005098a 0x314463a83290b06))) (q (q (w 0x19f4098834b05ea 0x47e2cc872f0e72 0x3644d583cb003d 0x2d943ca834b003a) (w 0x1d9c272811f10c2 0x1cdc4cf88d90532 0x166439788950292 0x1424c80030082)) (q (w 0x8840024003804a 0x30c002401f804a 0x8c46d4041804a 0x225439c867d103a) (w 0x94297859b0e5e 0x104426801f0756 0xe00e800310aa 0x1dc09a81af0285))))) (q (q (q (q (w 0x8a408080fb176e 0xc8425087890ed6 0x33fc294401f8006 0x28e407c8d910afa) (w 0x1ce4309852f11ea 0xbdc2ce872f114a 0x6ec6cf80d88047 0x45441f4025898a)) (q (w 0x143c48847004a 0xc2ce872f114a 0x54401180c4804b 0x33fc2be80b704be) (w 0x33450c82251a5a 0x35840cf80f501a2 0x184c4528025107a 0x167439c872f0cfa))) (q (q (w 0x139400f880704be 0x211c40c8843000a 0x904471401f8006 0x8fa011c5730ae2) (w 0x6941918093038a 0x35c1f140258aba 0x6ac012878905de 0x1400f81570ed6)) (q (w 0xadc06b40418006 0x541f181b10106 0x1dac17480250942 0x7c00281570b2e) (w 0x2152001c0030082 0x8ac04f4005803a 0x72c25781451b02 0x126400fc321020a)))) (q (q (q (w 0x6d2049c0030083 0x164c0b6409f846a 0x3b41ac40b791aa 0x2da062c7b30cd6) (w 0x2de5dd81050b1a 0x1ecc0628af91bf1 0x3712062c2990ece 0x229446c8b9d14b2)) (q (w 0x3e6527801281af 0xb6207dc25b08c9 0x40624c855b06ee 0x9c208ac2e510f5) (w 0x18c5db82eb01be 0xb34106806681bf 0x2341918c831452 0x26bc1f880df027a))) (q (q (w 0xbbc3b2880b02b6 0x341c1d48dcf08ee 0x7543078157101a 0x1cbc46c8739138a) (w 0x1cd438e8737133e 0xc12785970b42 0x7e0018499003e 0x7e00f80930f05)) (q (w 0x40c72a8231176d 0x113a049c2ef01d6 0x126425b80d906ee 0x40608080d8823f) (w 0x56c049c093023e 0x165c683824f1b9e 0x1ce44e286290932 0x55c307801f0b42)))))) (q (q (q (q (q (w 0x55208fc00300e6 0x183c00f811f020a 0x62c417401f8f06 0x7c135824f0cd6) (w 0xc2d08739138a 0x494149401f8c1e 0x234191813f059a 0xbbc06f813d0206)) (q (w 0x56c3b8885b08ee 0x1cc0148dcf1b0e 0x1cbc24c860f02ae 0x27141278d0703aa) (w 0x7c14c859b0e72 0x1e3a046c0030b2e 0x1ce44e2824f0b5a 0x234001801f0b36))) (q (q (w 0x200c00881c0811b 0xa142a3815b0196 0x164c1fe85f104de 0x236439c89c50b16) (w 0x93c39a871d0e5e 0x37e03182aa8023 0x17940ad8af70a15 0x27142c9801104de)) (q (w 0x3ac649824f0e72 0xa4c0318e5506fa 0x1cc314849905ca 0x1ce44e28dcf02b6) (w 0x39542014011849e 0x1574182829f0be2 0x4417682cd1bb6 0x1cc3358dcf02b6)))) (q (q (q (w 0x1a4c24c860f02ae 0x166c39c89c50c52 0xc127808d003e 0x3ac20a8c928023) (w 0xa4c0318e5506fa 0x376c2ae8db4823f 0x56c08f82ed059a 0x93c0398dcf0022)) (q (w 0x1a4c24c860f02ae 0x166c39c89c50c52 0x7c14c8d07011a 0x24ea008c5970006) (w 0x5d46ed411f84da 0x2edc076829f0036 0x32c57182130226 0xa643b3829304de))) (q (q (w 0x3dc4ff839a824b 0xa7c3848113035a 0x4941768ddb060e 0x6440c6815b01ae) (w 0x93c262866b1b9e 0x39c401487910f1a 0x18a4349876700e6 0x229446c8739138a)) (q (w 0x166c39a871d0e5e 0x341c307808d0022 0x165c001801f0532 0x7e307800a8023) (w 0xa9c1ea810b059d 0x19ac19582cb046e 0x1ce44e2867d0326 0x21c4435808d8b36))))) (q (q (q (q (w 0x24e24c8092824b 0x2edc08184b70201 0xbc056410185de 0x762017c07f1a46) (w 0x373c120802f0202 0x1cc3ba809302b6 0x165c68389c50c52 0x1ce40ab879508ee)) (q (w 0x204c30781250b36 0x460088003003e 0x183c00e800b1011 0x37b4422401f8022) (w 0x15cc5ca81cc805f 0x2b61278da113fe 0xfcc1c883d51005 0x2b44fd810180e6))) (q (q (w 0x1924183830b011a 0x236440e85d11bb6 0x1cdc4cf872f114a 0x1a4c39a871d10a2) (w 0x7400f859b0e72 0x5d2046c0110006 0xca4589866b005e 0x19f44e288d9011a)) (q (w 0x7c2cd87390e5e 0x7440e8851049e 0x4400280110006 0xc1405b8040800b) (w 0x12642cb81f31966 0x140018847100e 0x168439c86930016 0x2a5a008c005100e)))) (q (q (q (w 0x2e04131810d0c66 0x90c0668162803f 0x3444421824f1966 0x10b44e2869304be) (w 0x211c2cd87390c26 0x14001801104be 0x56c04988408083 0x341c6e78d870f12)) (q (w 0xa640ab8597049e 0x1ce44e286290082 0x1cc42380110b36 0x502008c0050006) (w 0x16404f40418aea 0x19ac11282ac80b3 0x1ce43498cb3138a 0x4441e88190b36))) (q (q (w 0x93c0028003108e 0x2360018005108e 0x24e17c85370b9d 0x201a04fc8770401) (w 0x23604680050016 0x1b60368ded1671 0x23b46cb8329013d 0x2de43588307049e)) (q (w 0x10c301409f8126 0x2de404f8c09162a 0x1cd438e80930cfa 0x1cbc452872d113a) (w 0x18a44e2824f00da 0x1b4170859b0e72 0x18a433e824f0126 0x1cbc4528739138a))))))) (q (q (q (q (q (q (w 0x234021c0f50b36 0x20f440c88430ba2 0xc00288470022 0x1620b86548007) (w 0x4603a8077176d 0x17c42d882f712a1 0x3ac13488b7060a 0x1ce4397867d1d16)) (q (w 0xb5c5c983e70b42 0x12040018453081a 0xd8c3b740758006 0xa2c07e8bb706be) (w 0x1cbc229864b0686 0x11f41df87950b42 0xe7401f83df00ea 0x114c16b8ca51726))) (q (q (w 0x55c001840d1d16 0x1de134800280eb 0x1e32046c47d0005 0x1e540ec827902fa) (w 0xbdc04681570006 0x24e001807508a6 0x32945c98a4f04ad 0x24c0ab840d08a6)) (q (w 0x123a03ac00300ea 0x1ce431481130196 0x10a403983430b3e 0xd9474580eb00ea) (w 0x1d625680031726 0x148c28f8c9d064d 0x175c51a85dc8127 0x20c6418098813f)))) (q (q (q (w 0x522056c15700fe 0x137205bc0930e9a 0x6e42d540fd8376 0x4f625584a4824b) (w 0x74402a80ff0021 0x1560ab81ed0362 0xfa207fc1c51c49 0xfc22841418a92)) (q (w 0x476209811d027e 0x122a09fc34d1465 0x69c160414986d2 0x5564958c6482a3) (w 0x58e1a68287027d 0x39f42c980590589 0x55c0fb4059807e 0x5d60ab82cc82db))) (q (q (w 0x29120d2c157068d 0x55c71741af82ae 0x7160ab83e2836b 0x320a0e5c15715fd) (w 0x55c0a541cd82ae 0x2660ab80988297 0x5fa0ecc1570565 0x183c424415782ae)) (q (w 0x5120bfc79708fa 0x6fa02cc10500b2 0x5fa097c18f025e 0x73404c41bf88ae) (w 0x108c4848b3c83db 0x6e42d441f78696 0x2544085860c8403 0x97c2d9830d02aa))))) (q (q (q (q (w 0x3a0c412420d85ee 0x1bf43a58bfd1856 0x1824309857b0cea 0xbdc12f824302aa) (w 0x85e1068a1082ab 0xfc01680330501 0x32a407287650972 0x85c24d81171726)) (q (w 0x3421a82010386 0x152419888c2805b 0x3a2019c52f1ae2 0x21bc43281550f76) (w 0x3414c8767041a 0x1204406403f881a 0xd9424087a281cb 0x22ec6f284851726))) (q (q (w 0x205a074cad90e7e 0xbdc07280e90902 0xb6006802d007e 0x21fc10684811025) (w 0x17cc11e402d805a 0xb4206800d05ae 0x2102016c17f037e 0xfe437885b007a)) (q (w 0x212c43280d503ed 0x3a6307884081cb 0x201a0fbc60f1095 0x7dc106c0af0c1e) (w 0x3421a81c301d2 0x149c0c388068443 0x35cc0a98485060a 0x246c45d88dd1bca)))) (q (q (q (w 0x1524057873f0e8a 0xfc17b80e515b2 0x5fc0df800d0442 0x183c42340e5805a) (w 0x39601680e502a7 0x3620c3c1b91941 0x5546a48221847a 0x202c14688068457)) (q (w 0x9843b380e90456 0x61c24c85f305e6 0x260c409422b801a 0xbcc1a582610846) (w 0x12642f980d510c2 0x3941158847030e 0x6fc0bf800d005a 0x3960e18434805b))) (q (q (w 0x5820c3c49705b9 0x1d2c0ae8b290c26 0x18242e6892d0dfa 0x12043c1415d8b66) (w 0x16210bc47d042e 0xbdc74383050446 0x183c21780e9041a 0xb40a981f7001a)) (q (w 0x6da02cc21702fe 0x17cc17988b304c2 0xb402c800d0932 0x306a016c17f037e) (w 0xdac2a4891b01e2 0xdc4244894280b3 0xc4c0c688e881e3 0x3f20dbc24501ea)))))) (q (q (q (q (q (w 0x25b45c140fd898a 0x5520dfc4050c92 0x6fc24686dd0bf6 0x5561b982f701ea) (w 0x13140d481bb0a09 0x206040816c837f 0x5b65a18931196d 0x1d7473886490cc9)) (q (w 0x1a3c3a386c90eaa 0x23ac57541f785ee 0x24466b420d865e 0x27ea10bc5f3010e) (w 0x23c333422b8912 0x2c42047cc650a66 0x2e4301867516f2 0x314c0b4808f019a))) (q (q (w 0x17cc100878d02ce 0x1e1405783730f32 0x116420d82f70f22 0x23e006878f06d6) (w 0x30743c684cd0f31 0x343c781c301ca 0x23c3c140b988b2 0xb43c5836b0172)) (q (w 0x23e0bf800d0f1e 0x23c05cc60f0f11 0x85c3cc408f8f2a 0x6543a2875b15b2) (w 0x1e3c3ca824f0f0a 0xbdc22c841b001a 0xb43c5879518ce 0x23e05c817f011e)))) (q (q (q (w 0x16602c873f15b1 0x199c351839f0485 0x5541f9854b0e82 0x2be1b580af01ea) (w 0x1a740b383f506ad 0x2b4c08c8391071e 0x1bc12189550222 0x184c45286a9116e)) (q (w 0x1b4436a867d0c52 0x3d41b9843b0db2 0x23a037c36b05ee 0x183c41e408f88fa) (w 0x1ba05cc02d011e 0x210440c8843015e 0x164425406f801a 0x2f40e181b9160e))) (q (q (w 0xb4420806f100e 0xbdc047817f001a 0x1c046c140598172 0xbdc75481f704fe) (w 0x16cc078854901aa 0x20b4235406f87fe 0x11aa057c3330672 0x1bc28e8521028e)) (q (w 0x1be06a82f7015e 0x57202cc60f00b1 0x2144427883d01aa 0x16417b808f005a) (w 0x2b62016c17f001a 0x1bc40c81950e8a 0xbdc047802d01d2 0x3402c8c67049e))))) (q (q (q (q (w 0x34074402d82fe 0x1d1430b891680df 0x212c7278807032a 0x1bc307824f1032) (w 0xbdc047802d0172 0xb60bf805918ce 0x3794731822b1595 0x1cfc3a388bb0e3a)) (q (w 0xb4047815280b3 0x1be5a681ea805b 0x1c9a047c04d0765 0x19aa057c66b0092) (w 0x23c0de40b99592 0x196413d869b0c06 0x271463680c71526 0x267c39788a50e72))) (q (q (w 0x23e016859f0e6e 0x31e1228d951c8d 0x46c08082f70929 0x1c743098c6d01aa) (w 0x1cbc452824b0e6a 0x16cc0638737133e 0x271439688bb00e6 0x396016859f0e72)) (q (w 0xfcc1fa840516d1 0x8541c88c590876 0x3340888a19044a 0x19f40cf80f51ac2) (w 0x1cb444e87390c52 0xb42cc8737133e 0xd9c1f989a681d3 0xc9c64e887881e3)))) (q (q (q (w 0x72a08cc5230a3e 0x1de43cc849b03ae 0xbdc2fa8a9510de 0x51e229802d0b2e) (w 0xb40a38b9f10b1 0xdd40228864828f 0xb2022c86f1096 0x51c0228153973e)) (q (w 0x11601685990e5e 0x11f423d80f90f1d 0x3e6229840d08ea 0x184c314811b0009) (w 0x8640c88310800b 0x3340858a190546 0x19f412f842d000a 0x33404740058c26))) (q (q (w 0x32cc0f980b8811f 0x1a4c2cb8105049e 0x267400280e5100e 0x16cc063872f114a) (w 0x1cc4e2872d1176 0xb42cc873918da 0x10640628898800b 0x35408d89c50c52)) (q (w 0xb42cc87390c26 0x31618a8cb28173 0x32ec02483f3008d 0x1a4c06282450cd6) (w 0x236439a871d138a 0x35408d8df30e5e 0xb42cc87390c26 0x1442581cf0172)))))))) (q (q (q (q (q (q (w 0x166439c862901f2 0x160228073005a 0x44c12782f7015d 0x1ce430989c50c52) (w 0x1cc0168c6d0b32 0x39423e883c8093 0x11400288590f16 0x166439788a51896)) (q (w 0x16e40a44005805a 0x22ec1868c9d06aa 0x11c427740458a92 0xca445640af89da) (w 0x2bc2c1857b0f0e 0x27c32c86b1008a 0x246c39c86131ade 0xb42cc872d1176))) (q (q (w 0x2cac1d940458a92 0x334088860306de 0x1a6c02280d501a2 0x1cdc4cf891b0cb2) (w 0x166439688bb1ade 0xaf2022c549005a 0xb0c022409f8346 0x1cbc45285b3133a)) (q (w 0xb42cc872d1176 0x1664396891b1c0e 0x35450f4045805a 0x41408e80908173) (w 0x1e643bc881700aa 0x1ce4309849b0486 0xb42cc84e50172 0x116002804510b2)))) (q (q (q (w 0x39402480d1011d 0x27142d9899d018e 0x1cb445d88a50e72 0x1cbc44a89ad00e6) (w 0x582024c02d0b32 0x37cc396891b05ee 0x31b42cc87390c26 0x11402480b9005a)) (q (w 0x1cb445d8119000a 0x1e2a002c02d0b32 0xc03a804588fa 0x16002802d0093) (w 0x15631f8daf0bf9 0x3a12047c2070059 0x19546fc866b044a 0x44c07780551692))) (q (q (w 0x1566f98c8f10d2 0xe3a05cc10d045d 0x3160d986b319b6 0x356016801d0496) (w 0x102072cb0d0059 0x3142db83f50a6a 0x229439c89c501aa 0x7439a871d0e5e)) (q (w 0x1cdc4cf80f100e6 0x1cba020c02d0b32 0x316016859906ea 0x10bc0a98a110459) (w 0xb206ac02d000a 0x3f43c640ef811a 0x28e42e5852d0f1e 0x9fc141857f02b6))))) (q (q (q (q (w 0x6c40bb40f185ee 0x3c032840f0296 0x5bc67b855b1ad2 0x5f40dd81bf0562) (w 0x3c2007c1a9098a 0x229439c861301de 0xb406a85990e5e 0xc23e875a80cb)) (q (w 0x3a403b40ef805a 0x166439788a51896 0x1e32074c5d1005a 0x10bc3c7800f018a) (w 0x3a423e802d0006 0xc03280e501de 0x3e016800501aa 0x18a4349811b00a9))) (q (q (w 0x229439c8613138a 0xb463685990e5e 0x1924020405580e6 0x27146e78d6b04f6) (w 0x166439788a50e72 0x344039802d18da 0x154625824f019a 0x166439788a5001e)) (q (w 0xb400280d50ba2 0xb46068dd2801f 0x2b4c06880b88083 0x10407980c5011e) (w 0x1cdc4cf82f70f0a 0xb42cc836b003a 0x354001800508fa 0x2eda002c00f005a)))) (q (q (q (w 0x2e7c43f400f995a 0x106002802d00ea 0x7402ac171108d 0xb4002804110aa) (w 0x202403a8816800b 0x10623e878e805b 0x196428807510f1 0x23e43280751099)) (q (w 0x2e642a807510fd 0x1d63cc80750f15 0x2dca062c0031095 0x8b2066c9bb0a76) (w 0x22ec1e740d18006 0x35639b899f0e5a 0x1682072c005023d 0x13403c40e992ba))) (q (q (w 0x2c4c153854f0d2e 0x65c6658d8d1b4a 0x19f434980f5061a 0x1cd438e872d113a) (w 0x18a412789c500da 0x1d2026c5a10e72 0x4f4007406d88fa 0x2a007c40d06be)) (q (w 0x1ec21a4079800a 0x38c14040ef800a 0x1403d812481e3 0x4362a483e081f3) (w 0x6ec07e87a509bd 0x76a088c00502f6 0x16d44cd41199146 0x21ca08dc6b30caa)))))) (q (q (q (w 0x47e15382a3031a 0x49610980dd04e5 0x3c209ec30d0a35 0xdb414b40f1800a) (w 0x7fc153851f04ca 0xc3464e8cb703d6 0x1a4c07a85b30466 0x1cbc45287390cfa)) (q (w 0x51e2ce872d1176 0xa4407e80e10f1d 0x1a0c6e2825d0a5a 0x1b940a7840b0916) (w 0xbc4144854f03c6 0x146c5898e4705da 0x79c51f8c9d1336 0x13242d98093061a))) (q (q (w 0x14452817b0836 0x19f4349872f00da 0x166439688bb0e72 0x8e400880228127) (w 0x44429683c90a8e 0x13140dd80fd087a 0x227423e875b0f1e 0x5ec1a487350e3a)) (w 0x19f439b899f028e 0x24c2ce872d0e72 0x24e1818171000a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,17114497145),(2,53),(5,1499188),(6,2040039),(7,8523427204580276478098),(8,80274080735272),(9,14631420108),(10,9408839363030676545588),(11,1576312102153994317),(12,1873554075673985065),(14,8120885333),(15,6003840850638056921242578800795669),(16,544973491284549637),(17,111226525590905982049697900),(18,1148544910317723688),(20,15385413281934387879988),(21,936845489248256133),(22,819724409534857270),(23,12545119082344662507525),(25,69826572509285),(26,945824577319918409376216924222),(27,1148554809815261374),(28,77380661420840224632242332),(29,1711437685510250577),(30,69826572492885),(31,9371981942717301006438),(32,15436783718),(33,311997464075400761859159547945),(34,14363041878),(35,12544263398417475207174),(36,17113751638),(37,1026938368556703785),(38,314473344153971522408957796393),(39,1873559574641500228),(41,81922609545268),(42,917588),(44,7727912529917219743355640828264494),(45,1026938377012428841),(48,7708083206368057089980709774475268),(49,86321663098932),(50,69277353599062),(51,841870561897736527933711491124),(52,38387564236884622717763642),(53,49183585923077543432724233529443106820),(54,117106445066326),(55,8377269068685465818510895134203926),(58,85770363674710),(59,140199947345974),(60,183),(61,136901613223976),(62,2150190459327278751542655389589525),(64,7674683299861107875880),(66,8043573135993176391815),(67,17114800347),(68,118761685901447),(69,8052884167513039563336315427954692),(70,17114046585),(71,1026889992394014806),(72,14631444625),(73,1117018615963901992),(75,4501514516274065588301),(76,8191210147224778621060),(77,76775276047720187724161159),(78,9445881521099935301838),(79,7010591510958326538280),(80,1026907036435193956),(81,38085258954455229361668140),(82,4685981958111746310204),(83,62870636581019528467644549),(84,33853944789819433645621292),(85,8560118009300697546791),(86,9408839363030877872269),(87,59485184138905808780370772040410824744),(88,62129320009813),(89,155037179535383),(90,17614360242809067532587891706348871684),(91,1026890541210189909),(92,69277353640022),(93,886432171481282662989432143895),(94,9187505487084369928276),(95,886458768070675109866157563942),(96,15302025316),(97,8523427152894638850088),(98,116556689252436),(99,945875655210704508584185896968),(100,1026907036434858069),(102,14021128844563725459533),(104,117661972283513),(106,207266465308680),(107,15385616006044254429269),(108,1687709),(109,4686022490508392587311),(110,117107988783156),(111,69217939977457887135801396),(113,117107988668468),(114,124259512541371),(115,116556286443604),(116,567520080415088695),(119,136904567357480),(120,1031443076353794181),(123,1842018981268070406),(124,140754200338472),(125,8449410521610939695156),(127,788209658779205672),(128,1657504990363246633),(131,968374534258720808),(134,4686022496006084943913),(135,51509735027124817353792082289768103957),(138,574473397053855650222317936692),(139,122060287959187),(140,124825391219775708923764774),(141,8032775071631983842071492260479022),(142,8486502193434622926998),(143,1000349247404596392922376904726),(144,30830781623002576042762246),(145,15385156547615750807578),(146,959367886706729012),(147,4237642539859408018881229952500723396683087916),(148,4095636594410694041644),(150,8486529149602854527017),(151,945894399795930544750801002504),(152,15301640277),(154,5792975780109901430917),(155,9408969982263881269300),(156,841869352860943671450489298996),(157,262463237633895815541051154436),(158,572023680713678903),(159,180325611864069),(160,38387896287284599861149758),(163,572023678968455208),(166,7896161296495799885879),(167,224307217989731),(168,6789226075723526103080),(171,472950223541218124266982146088),(172,119697676176309344799309884),(177,46734613053445),(178,572019281995948087),(181,10773132750418941878276),(182,38387564191821686060236822),(183,77077581330138584218648710),(184,1745008),(185,95118829191208),(186,103915527053364),(188,90718635196456),(189,125905154768936),(192,125905692565556),(193,1130529414310109317),(194,125905155432500),(195,122610177990869),(196,13825712261),(206,136903559790678),(208,954832948111769655),(210,7859141735599918260276),(211,100616522227752),(213,1040449721154461736),(214,34156176055558711644823556),(215,77077544414117043620905126),(216,97318390079528),(218,12819292332),(219,4685981949312566157353),(220,136904835899432),(221,128108608659496),(226,1148513574035103796),(227,69827109421116),(228,13208332666024256495657),(230,17114325164),(232,7674624743720103247912),(233,229264080805973),(234,136355080093737),(236,77078208303230768560635944),(238,8053940326),(243,115466436739914812774383671),(244,101717106917416),(245,15237402456538739040278),(246,9408839371277684883588),(247,128108541542441),(248,1819524075560099884),(250,207266130042957),(252,8560320698773867495464),(253,517285692059837782716649324525571033849862),(254,38387859393797552289431618),(255,1711543788449021997),(258,13578244852260778000429),(260,3732416506927285264219139593281559),(261,1121500773102043188),(262,572017629976821808),(263,4685981958111746293808),(264,113945944476132762079125526),(269,68916298836389435035385996),(270,14027038865),(271,1130498624762978356),(272,1153061706836664477),(273,122609774280788),(276,999903581418209425),(285,1035945576267456614),(286,1153061706836664527),(292,1333121018059104264),(293,14021002743774829977608),(297,1657386792527913039),(298,936844939492425768),(300,136353804877968),(301,103915459944500),(308,14295679030),(309,12282388532),(311,846777896962129972),(312,1031444175261311109),(313,828760198978109492),(315,3800421139085556785172),(318,828757449729155124),(324,224857241919534),(327,136901614297140),(328,846774597487591476),(329,846777896022474804),(330,8486502191785355755670),(340,38387564200829983886983176),(343,846777897297674292),(346,1657386792662114345),(353,210015244574767),(355,1121499673590530100),(356,828762946817654836),(360,54500498015166509884480244650269507650),(361,1153058409375260724),(362,69288301455047769355612546311119028268),(365,126941712344346214680379418),(367,279806488733480985624857493553),(368,767554863178799545422083964932),(371,6288079348174217024546202817298472),(372,136353804877980),(373,70126147029240944149037108),(375,118208037281844),(377,77380661330763833635692734),(381,1144050660230856806),(382,126037453499314668732710964),(383,93698687734529903271772181),(384,33249260460539738191224854),(385,16644743288),(398,1148544363246633110),(403,7181353014),(413,6653437517734143567478510355283974),(415,102762605759835960655773702),(416,8120664115),(418,314470926044064373017649102910),(423,2576145826757548943048334918565950),(429,34156213174254881468891177),(432,116561924366468),(441,56630687752199),(447,8412422442476639387748),(448,16711901399),(461,15053020595190753755202),(465,1878068120661958733),(466,1148539962515472529),(468,544997684231839829),(469,963886880704634934),(471,1697926886090989616),(475,8449437545957482864692),(476,1824004582758588422),(481,14228693133),(483,4685981961960037007408),(488,4685968447310246895654),(493,572019280922140680),(494,572019281996005463),(496,4686022494356817502249),(498,846777895552704564),(502,59243416400315122732539956),(515,1121523865061089332),(516,11474338738489728098345),(530,6653363282440614524867427883622408),(540,21103948881978190468940754798015512598),(544,463926292795531319),(547,33854018585813373099032620),(550,1040450275608510599),(563,180333128179791),(567,3210116313280856645670),(569,999903583431532686),(583,118211795779732),(586,517250301668710918533954622646145650212910),(599,1148536116372553878),(611,15436906723),(613,69826236604464),(614,572019281996062790),(618,62129185661010),(636,33854018585804027250196524),(670,208915397386285),(671,13429734148748914294828),(674,15906472108),(683,13503521126143398363182),(687,140200551833772),(707,1945622115810689074),(766,1787965337157812228),(768,1751958533056086060),(769,1823994134176776196),(773,463918595073040422),(778,1860056471401062438),(787,3514649),(788,3547417),(789,3186971),(792,3350811),(794,3252517),(804,25502113852),(808,124826092160020613624643610),(810,1783483730447679532),(812,1819512527466643500),(818,14942340130748496445506),(821,162730942472230),(830,3547447),(833,1878068121400131634),(841,3547457),(852,3481929),(856,3318111),(857,14610298737421724516418),(873,3449175),(877,1144032512986611838),(883,1031448572636569773),(893,2941225),(895,3449191),(898,38387453520386983515840553),(900,1261054627659563013),(910,3481969),(913,1860053722890649650),(929,69825297309751),(935,463926292795531286),(947,1491011),(981,6896281737245057883437319374520340),(982,1400667318572466196),(1003,13208440776058034905139),(1025,1657386792661942313),(1026,1144039658134085701),(1053,26297272802364131995992084),(1085,8560320698774942154901),(1092,999903581418184846),(1093,210015244501054),(1095,9371945888629166096526),(1097,936862533826240647),(1098,3416421),(1102,3383639),(1103,3210102802482377187336),(1105,3383607),(1106,3416445),(1110,14093884496544566927422),(1112,549494685581328444),(1116,391859900516737044),(1117,3383679),(1122,1878063173933506628),(1123,69827109437502),(1132,3416405),(1134,3449173),(1138,940872515005181023456139509826),(1140,2287643989510520619030),(1142,2150098843603716459575852614696964),(1148,262470492037476332793191841836),(1165,3383655),(1177,1396185707164614694),(1186,3449161),(1188,25503309946),(1200,188023401275411),(1202,1396161518378606630),(1210,1148555359436914863),(1212,25502408812),(1213,1396214294936739878),(1219,125356540272694),(1229,208915397484589),(1231,3514697),(1233,140204444393656),(1241,180324605132841),(1244,1026920776303419446),(1245,208915397189701),(1250,3547433),(1251,1860040527677186103),(1252,279806489139345388991288778772),(1262,229253879201852),(1264,3984951637364395507720),(1270,140204444549335),(1277,34156176199688194714189870),(1279,1657386792527716400),(1288,17047396478),(1295,17046683732),(1302,122058542530583),(1303,1126024165952250003),(1310,122060220833942),(1311,210015244501047),(1313,572019281995685929),(1319,1040450275608510671),(1324,1031448570488528965),(1325,3726634162789846163476),(1335,108202661326193491427246103),(1341,572019280922140720),(1345,34156213174254881670037540),(1346,1531279404348096589),(1354,8523817020),(1356,1612398074918617126),(1358,69827109306430),(1361,1035944471051493460),(1362,1035945576267300947),(1363,117655261208647),(1372,1612349146651090982),(1376,1715930838569099349),(1381,13577375657532561612848),(1388,25502408764),(1395,38387896273771049448300582),(1397,210015244632126),(1398,93701196901639459355156502),(1401,881501563282706316697627066372),(1404,1787965339640979460),(1411,140204444549304),(1417,170428463505427),(1418,544961945942671368),(1419,544961945942654984),(1422,572019281996062807),(1424,999917327528108167),(1434,1144034166146474110),(1443,186922681647127),(1448,1117010915222388856),(1455,33853834064321745236099138),(1458,229254953082957),(1459,3113019),(1468,1819512527802261548),(1473,1540287703248683030),(1474,1333121018260430853),(1478,972895727079120967),(1484,1657394489444655145),(1485,27985436732),(1488,180326685523973),(1497,68916815471344631917691028),(1499,9798992004),(1519,186923755462741),(1520,999919526551462030),(1526,7674552685026553741448),(1532,99143944944950097314693188),(1541,186922681532421),(1557,1612350795918622799),(1579,1878068120527716429),(1584,9371981886633818906665),(1595,140754603065534),(1598,63478284034711521827191134588122882070),(1614,1720444884832075831),(1620,1121518367436087431),(1622,1040453574143393927),(1627,1396185707164614678),(1633,175929444253741),(1635,1130525566757953671),(1644,15906472125),(1651,140754200363221),(1657,1860038328989499447),(1662,16040902799),(1667,136351858475049),(1676,2576128491667288936085707345477676),(1680,140204444410040),(1685,126452360929359),(1692,4685981958108994789424),(1694,8523817068),(1695,124833028351988749761298454),(1704,13909417055807471452239),(1710,1261054626384470024),(1713,25502253115),(1719,210015244632123),(1721,1720444884228038718),(1731,10920936392637465042952),(1744,1657386792527724585),(1760,314468810017979606455774847022),(1762,25502253147),(1767,162730942472228),(1773,1441214007326769193),(1778,1720444884228038750),(1779,202317723689001),(1827,14093884496544566591535),(1830,463918595073040425),(1831,56630687752233),(1836,1477237308465381417),(1838,9371990951566763212966),(1848,1711554782961508429),(1853,999917878962077875),(1855,4685981957009483161648),(1857,4538408008819061309486),(1859,4685981958109129048105),(1866,633902378359608692429211500750),(1871,812187196989031196101783388166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753263 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa82070c0050249 0x361c195832d0682 0x271402080730326 0x3f62cd87390cfa) (w 0xcb427c818d0cd5 0x327406a81ff05e2 0x1b42d9830d152a 0x1a4c4e288a51176)) (q (w 0x1ce4397872d00e6 0x3f607e84e50b3a 0x93c0398d870081 0x123c22680528223) (w 0x1e2c2068453001e 0x373c0ad80e108fa 0x93c39c89c50222 0x341c20d80fd0b36))) (q (q (w 0x3e00280930532 0x102021c04d0085 0x379c02140419c9e 0x167439a871d02e2) (w 0x24c14c8767001e 0x27ec6d0400f8606 0x2c0078268809b 0x45c5db400b800a)) (q (w 0x3c41c081871952 0x2a007c00b08aa 0x3c022405381de 0x2c22c8052801f) (w 0x2c0068040808b 0x34fa005c045001e 0x2c134400f9146 0x4e44bc400b80f2)))) (q (q (q (w 0x19a020c00515b2 0x1446c88a51292 0x14e07b8046808b 0x19e26f81d309b9) (w 0x19c148867512f5 0x24e005887b000a 0x1400581150525 0x140bd807b0372)) (q (w 0x224663809c81c3 0x1412d4089895a 0x3c6002826e813b 0x9f207ec00504e5) (w 0x141484111800a 0x4960028292822b 0x38a06ec00501b9 0x140b540e3800a))) (q (q (w 0x526002826a8273 0x6120a5c0050301 0x141574153800a 0x57600282c682ab) (w 0xb220b0c0050415 0x140ba4167800a 0x5ae00282d282d3 0xbf20bac00505dd)) (q (w 0x1417f4177800a 0x4de002813682fb 0xeda0bfc0050349 0x140e24181800a) (w 0x61e00283e4830b 0x2bca0cac00507d9 0x142034197800a 0x68e002828e833f))))) (q (q (q (q (w 0x18a00ac0050029 0x140144063800a 0x69600281ac8053 0x7e20d4c00505d5) (w 0x1403d41ad800a 0x5ee002817a80f7 0x7a20bcc00502f1 0x140b941b3800a)) (q (w 0x6f600282e682e7 0x41a0dfc00503b1 0x1410f4107800a 0x30e00280c28387) (w 0x3ea06fc00501bd 0x1400f40fb800a 0x7e0c98118800b 0x231c17882f9088d))) (q (q (w 0x107a08cca95153a 0xa841538585000a 0x71632286c3000b 0x71430a8b8d003d) (w 0xc340c982a701d6 0x23644528040803f 0x2c0d0859d0e5e 0x2cc31587068083)) (q (w 0x1ac400b41c58a7e 0x7fc2e486590152 0xa8c0e282da802f 0x2a613282f11ac6) (w 0x1d645b38017147d 0x228c33e88a50d12 0x64c00241c58cea 0x1cbc46c89c50cfa)))) (q (q (q (w 0x1eaa0e5c59d0e72 0xa9c2c2810b18ae 0x2a468c410b9266 0x1cfc33e83a303fe) (w 0x1b4436981990d12 0x2e0c23781eb0db2 0x3d42d9830d06d6 0x2a63a1848707fe)) (q (w 0x1120e7ce4f1079 0x116452864905da 0x74e463851f0069 0x6342ab80530e29) (w 0x19f446380050322 0x1cbc46c8739138a 0x147c2ce807301aa 0x393c42b4005918e))) (q (q (w 0x75e0bd804080a7 0xb0c6958b67002d 0x22ec2d988c7153a 0x1cbc3968693114a) (w 0x21c4264859d0e72 0x5e272830d085e 0x21f40ecc45701dd 0x13240e54017802e)) (q (w 0x2c423830d0ece 0x34ac2aa81c48397 0x115c2d983e1003e 0x139400b81cb10fa) (w 0x211c43887670992 0x5e186842f0016 0x3443e81bb03ad 0x32b200fc01710d6)))))) (q (q (q (q (q (w 0x49407880630b26 0x21f4002801e838b 0xc3400b886b001a 0x2c42387670992) (w 0x115c1108794800b 0x2e443f887d0be6 0x2a2002c42f000a 0x3443588710992)) (q (w 0x2c423801d10fa 0x17cc72780f8802f 0x34435801710fe 0x1442a801d10fa) (w 0x163b3800b108e 0x5e1d189bb0031 0x4f4002c0051025 0x7e516800e8033))) (q (q (w 0x153c176817d0f55 0x2bac0f38e71147e 0x5ec2178767061a 0x236439c867d0d26) (w 0x1cb445d872f114a 0x210443380050b42 0x32da054c00b0032 0xbc409186310166)) (q (w 0x2ce47c839b04ca 0x94c1c584bf14b1 0x25141f983691856 0x1d5438e87530dfe) (w 0x1f603e80468247 0x1c74102812303f5 0x66c34988d9114a 0x2b9c3ac87510eaa)))) (q (q (q (w 0x21d43b3830d115a 0x212400285b30a92 0x5ec054886d0016 0xc3404940a983b2) (w 0x39740c580411092 0xf042a28cd903ca 0x13140dd84dd035a 0x2c0bd81d90152)) (q (w 0x15fc49940938ba2 0x228c186818d1c8e 0x5f402340a99176 0x3b60768d5c808f) (w 0x403880210675 0x117c391826700d6 0x1a840a78da100d2 0x330c17882890076))) (q (q (w 0x22944cf871d1bb6 0x147c2a88693138a 0x1cb439b8735075e 0x231c54e87390e5e) (w 0x10bc3b384c90b36 0x24c086824f061a 0x182000c0050b66 0x19543d580d315f2)) (q (w 0x2364452899b1ce2 0x6443508e9e8043 0x19ac0358289004e 0x1a946ed8cc30382) (w 0x153c010868b0c8e 0x2a45898aeb147e 0x93c18688a31176 0x8603985b3021a))))) (q (q (q (q (w 0x3b4335802f11d9 0x188432286c31986 0x93c18680210d12 0x118c51f402180e6) (w 0x228c45d86510166 0x14d4344868b0a9e 0xbc42658ddb041a 0x840ef81e104ca)) (q (w 0x774186842f0ece 0x434005800101ce 0x24c002824f0b66 0x3e05d800e8003) (w 0x37142b4856b0849 0x271446381d30a8e 0x92c39688bb0e72 0x22942d98737133e))) (q (q (w 0x3a010c59b0e5e 0x15b409f400f9236 0x1b244e286a90cd6 0x9e1a684210d9a) (w 0x186301899b0cb1 0x302a013c0d3004d 0x6340c88061069a 0x1a612080aa80c3)) (q (w 0x2c4a035c19d10ad 0x1c607a80cf0f5a 0x6411d81bb0081 0x66005817b0002) (w 0x121425e821d04b1 0x17443cb87430bea 0x64020c85708b6 0xf4200cc0010016)))) (q (q (q (w 0x152469c830d00d2 0x1a603d859700d6 0x9541e1812b0351 0x5943c7877102d2) (w 0x12ec034817b0016 0x38417680f901de 0x6400681b900f6 0x66000800502f6)) (q (w 0x315c4cd86490165 0x1a2c2a888a3114a 0x16cc6ed820d0d12 0x11a034c24f061a) (w 0x6446ed810105da 0x23644cf871d02b6 0x2c5c58a86930cfa 0x1ce439787370e6a))) (q (q (w 0x215c2d0830d049e 0x14000883d10a2 0x11e00c80730016 0x2c023814d0081) (w 0x290c03540478002 0x34c0b140938b2e 0xbc417c88ed07ea 0x1a403888e91b82)) (q (w 0x6dc186824f0e86 0x2a9403983db01ea 0x24c727884110ce 0x2c00c8047001a) (w 0x600080050ece 0x216200cc0c51091 0x29a023c8570006 0x26c04a8bb7111e))))))) (q (q (q (q (q (q (w 0x126c08e8b3501b2 0x3fc0b4406982ea 0x1a436d81bd00fe 0x24e0ba87790022) (w 0x4d407f81690265 0x1a40318bb700fe 0xc143bc80111642 0x5d424d867d0126)) (q (w 0x1d4061859d0e72 0x400c800310b2 0x3fc0c240698016 0x4404880ad03a2) (w 0x61409a83a48127 0x24404981d116a2 0x11dc0ba84990022 0x24e44088570eee))) (q (q (w 0x1a43cb80690002 0x152c132807c80d3 0xdcc1808cc30546 0x19f4349836b0c16) (w 0x2e0c36888d90db2 0x61203ec0f507fe 0x21400981d11126 0x42402b8be10122)) (q (w 0x11fc03e83050452 0x12843bb80150022 0x21d4217876710da 0xa94033867480fb) (w 0x3ec0b7825d0316 0xf041b08545000e 0x6ec26e887b09be 0x14174807d098a)))) (q (q (q (w 0x3d4217888102f6 0x2c0008019003a 0x12dc077406780d2 0x19e033806981f2) (w 0x229438e85c7024d 0x19e433e858711b2 0xb8409d814f0cea 0xcbc66182f10512)) (q (w 0x7b203ec18d049e 0x17f2053c14b02a6 0xcbc14f81590e12 0x56c43781c505da) (w 0x19ac58b8d870322 0x93c03a81011a0e 0x1a4c21780650ece 0x267c39788a5138a))) (q (q (w 0x3b439a871d0e6e 0x1cc2cd87390c52 0x64001849b00cb 0x19c002800b0002) (w 0x23645a382a68153 0x19ac32288a30c8e 0x602055c193049e 0x3ac5a882a504ba)) (q (w 0x2fc0558305063a 0x19ac32288a31236 0x126400c8d07049e 0x2c00280011102) (w 0x19c054886d0326 0x2642c68180815b 0x5a404e832312ea 0x26405381c48133))))) (q (q (q (q (w 0x16344ba81848133 0x2645a881810222 0x126403380ad1a0e 0x1e5c00080a91102) (w 0x14c43640998152 0x19c000800b01a2 0x1b9c0d740538132 0x2f842398361010a)) (q (w 0x1c02f805d00a2 0x2c114810900ae 0x128423f8015098a 0x974065883a800f) (w 0x52c04e80f1024a 0x9640038305039a 0x3d40338d070f2e 0x2204029801910ae))) (q (q (w 0x4005809901a2 0x120c0c18bb6800f 0x22408b81cd0072 0xa941b781c8802b) (w 0xa5408d80eb0bfa 0x3b40558305060e 0x2fc2a6854b004e 0x246c00786271ce2)) (q (w 0x193446c88a51146 0x1cc33586470c8a 0x21e4005884b0ece 0x93c006886f0326) (w 0x19c00384570936 0x882007c001000a 0x2c00a85f308ae 0x21c2f98457001a)))) (q (q (q (w 0x1c4f680370932 0x318442c400f801e 0x3c003800d0002 0x2594055400180ce) (w 0x64c33586451146 0x33f400f4015849e 0x541828c770a8e 0x64c0e7866b0c8a)) (q (w 0x3c2f984a1049e 0x2c0028067001a 0x18200ac0070002 0x228c46c88a515da) (w 0x53c344868b138e 0x22e406980f700fa 0x64407a886700e2 0x1dc40488bec803f))) (q (q (w 0x50c0a2810900a2 0xc1463b8cfd1112 0x7c47440278942 0x2a9407a878f004e) (w 0x128400a806b1082 0x1d9c00584c9049e 0x17cc043800f0b2e 0x1c00680670002)) (q (w 0x119c3324001800a 0x2bc25f80d709c2 0x7f44cd852d03e2 0x35cc1618de503ea) (w 0x5ec40787670b66 0x267c48d872f114a 0x142a48d6f0e6e 0x201c2cf872d1176)))))) (q (q (q (q (q (w 0x10bc016800b0002 0x1e00081d9102a 0x9c41f880e50101 0x140c1b283770716) (w 0xc407f80230a8e 0xd0c1e183610eca 0x13740d6852d0782 0x1c40684c50376)) (q (w 0x1c7439b899f02f6 0x2c002859f0e6a 0x1e00081d9102a 0x80c47c85b90089) (w 0x2c5c56583f502b6 0x93c6b78b991006 0x7542a4880f0ece 0x1c7439784e50b2e))) (q (q (w 0x1445d812f0e6a 0x2714039872d1236 0x2c403859d0e72 0x2e6a007c001000e) (w 0x6946e786470652 0x2d200ac24f1596 0x2294089866b1336 0x1c8438c8629138a)) (q (w 0x40c5db801b002a 0xb0c182829501d6 0x13940398d6f1ae6 0x562d9824f0a92) (w 0x63c0178b670349 0x1c7433581c11596 0x1d544e288d9114a 0x1cc00a87590ea2)))) (q (q (q (w 0x115c08b824f0936 0x143b3800f102a 0x2c4038007101e 0x120a007c0010936) (w 0x5600581830386 0x2edc00a823d1d29 0x45c1798089039a 0x205422b83810be6)) (q (w 0x126c0078817005a 0x3e217800109ca 0x341c06f82ed0929 0x35440787830612) (w 0x1cbc45288d91ce2 0x1ce44e285b3018e 0x2c842ce872d1176 0x1cc2628021060a))) (q (q (w 0x126c3b3842f005a 0x3440a80070eca 0x2c403800f101a 0x2052003c001000a) (w 0x2c00383ab00d2 0xe8c68c400f8002 0x1d4417c82f1031e 0x16cc4568e870552)) (q (w 0x172c00b8dc0802b 0xc3c18489fb00b2 0xf7453d8487002a 0x56039824f0b66) (w 0x3a0c2f4854706b5 0x9da00bc5b10af6 0x3cc1dc8603069a 0x7e1ff8b8312c2))))) (q (q (q (q (w 0x373c01781a50b91 0x1b444e288d9114a 0x196400b801f0db2 0xbc417c836b049e) (w 0x19ac37d8ab8803f 0x86127818f0a9a 0x227446e8b471705 0x7c2e6873f0e8a)) (q (w 0xffc06c83cb002e 0x1e0c01084a106d6 0x1d9c00a88170be6 0x34406880f000a) (w 0x202400783ab102a 0x2c0008807000e 0x38c5db400180f2 0x5e407e400581ba))) (q (q (w 0xbb40bb400781c6 0x2edc08881b48017 0x5240828175057e 0x492007c1070366) (w 0x560318bb702f2 0xa9a005c00b13b9 0x112407583650812 0x45200bc1930896)) (q (w 0x113c73d810300c6 0x62c537888a803f 0x3ac0b082c1060a 0x22ec48d81a30292) (w 0x423e878c8043 0x19f4113810a804f 0xc3439788d90e72 0x22ec64e8a3f07b2)))) (q (q (q (w 0xbe2d9859d0e5a 0x1722018c00110c1 0x271c08740379582 0x4643d584010982) (w 0xf640178b650166 0x147c39688d9153a 0x7fc14c8767118e 0x16cc39788a50d26)) (q (w 0xc42cd87390cfa 0xa7454c402f861a 0x117c0758683089e 0xb0c06680b30872) (w 0x2a741ec84850982 0x22ec48d88950cfa 0x1d9c463851f0e5a 0x1ce434981ff0532))) (q (q (w 0x16cc2cd872f114a 0x6842298031061a 0x3ac51e4039805e 0xbc0d080390422) (w 0xc42cd8a9d090a 0x1e4409402f861a 0xbe42a802f0073 0x293c00284751765)) (q (w 0x114c206849b195a 0x2d9419f40458002 0xbb400a405391b2 0x100400988b10136) (w 0x1dd401a809108fe 0xdc005853b0ea2 0x204c1c0830d0696 0xc42e8807b001e)))))))) (q (q (q (q (q (q (q (w 0x3443588711062 0x16cc23e8847022e 0xbc43e849b08ae 0x1114447400b90aa) (w 0x2545db83ef0056 0x24423f80130136 0x5c2a384130eea 0x1744409830d0e0a)) (q (w 0xc4006886b0982 0x21f424d8457022e 0x3e0058855005e 0x3c009c1ef033d) (w 0x21f422b800d0016 0x1e540008855005e 0xc3463e82108017 0x22ec39c867d01ea))) (q (q (w 0xc4005859d0e5a 0xa9c2758aea801f 0x5645188bb03d6 0x1994197866104a1) (w 0x1b0c29e8a851b82 0x36c00a86890e7e 0x16cc18680f50062 0x1d0c243848907fe)) (q (w 0x54403140158016 0x396401086a2802f 0xd2c00584c10e9e 0x3c01c40218062) (w 0x2a9c726400f90fa 0x21c4418842f002a 0x211c007800d10d6 0x59a00ac00b02e2)))) (q (q (q (w 0x843a780eb002e 0x524006886b0062 0x3c00a88130346 0x1e540058171108e) (w 0x1e3c007ca430017 0x1e3c3c8834e802b 0x5e005852f0f12 0x5043a883831189)) (q (w 0x1e32010c4cd1ae6 0x5e40ca402b8002 0x284008834306fe 0x1e340608bf90356) (w 0x14bc2b482fb0ede 0x1a84372848b1b8a 0x22944cf8a950512 0x1cdc28f85510a9e))) (q (q (w 0x2a742cd88c70e5e 0x2c2e8830d027a 0xb54403402f8002 0x154417882f908fa) (w 0x71c6a8872f0f06 0x202c4c3859b03fa 0x16cc3b3800b064e 0x3240d040358002)) (q (w 0x14bc3b7878d08fa 0x229438e803b1b42 0xbc2cd872f0e6a 0xbe000800b006a) (w 0x2124005803d10c5 0xbc3cb800108fa 0xd14005402f80f2 0xde00080b6806b))))) (q (q (q (q (w 0x3400580330f1d 0xbc013803988fa 0x4098883e804f 0x113c33e81bc807b) (w 0x5c1b2875905da 0x88c2668d73014a 0x165c006800b01ce 0x5e186802f08ae)) (q (w 0xdc01f830d0069 0x3400585d1002e 0x203200bc001005e 0x9c01e80170066) (w 0x1d9c017800d0016 0x202c086885a802f 0x22a013c0010016 0xb5433a8647170a))) (q (q (w 0x15442a78aa30caa 0xf1c0ee82f908fa 0xc340078e7f002a 0x2c127852f0996) (w 0xbb40ad801e801f 0x126c541878306ca 0x20342a484cd041e 0x93c013852f001e)) (q (w 0x340058767002e 0xbc2d984570b2e 0x34f442b400f80f2 0x3c426800b0a5e) (w 0x8442740158002 0x16cc2978015001a 0xc34007884d0016 0x1e400788090002)))) (q (q (q (w 0x18043198138801f 0x5e0a3800e802b 0x376c178803b0099 0x121c34988a50e3a) (w 0x1cbc39a83af0aa2 0x93c4638a9d0e72 0x3c18680170b36 0x261c69e40178016)) (q (w 0x1e40008767002e 0x3d43eb8cb6802f 0x1d643a9867d0dfe 0x7e186885b1ae6) (w 0x2c431880b001a 0x860008017001e 0x9e0078b1d0015 0x8401c80170605))) (q (q (w 0x10bc02088148043 0xbe0108017001e 0x3c006801f0015 0x15441e3401f8002) (w 0x2c1788dc105be 0x5c01381dd061a 0x3c3a184870912 0x5b413282de8067)) (q (w 0x122424380331cfe 0x21045528743012e 0x3d400f802703ba 0x2c00b800f085e) (w 0x203200bc5b3001a 0x2c00b880b163a 0xbc0068767001e 0x2e03c80010042)))))) (q (q (q (q (q (w 0x218c40580e9011d 0x1b2007c00b0002 0xea405c40178016 0x2c00780170032) (w 0x1e5c0058093002f 0xbe42e74017802e 0x562978d63002a 0x64134800b01d1)) (q (w 0x7e0058017003a 0x3d43a783030031 0x3c00b801f102a 0x4dc517400f8016) (w 0xc7c04f4017976e 0x5a00fc1b30292 0x1e40074005800a 0x5cc0ab8154801f))) (q (q (w 0xb0415e80510abe 0x1c0bf8005034e 0x1600f81b30292 0x5d45db81ab0ef1) (w 0x2164007886f00ea 0x11443740078016 0x5e0058859001e 0x8a010c3cb0311)) (q (w 0x1fc008852f0252 0x1de45af82a30a7a 0x2be40cb85830af6 0x8435982d10c6a) (w 0x6c4028bdf00ea 0x645b280070012 0x22944cf871d002e 0x1cd433e88d9112a)))) (q (q (q (w 0x167439c872f0e6e 0x2c4328879001e 0x2c40b87670002 0x2c5088018800f) (w 0x124003c007003a 0x33cc1fa88e48013 0xcb4194857913fe 0x1e5429785cf0016)) (q (w 0x1d9c046878d0f22 0x1c74396872f114a 0x24003859d0e6a 0x1dc00340098002) (w 0x20c10d40078012 0x5a423f81730362 0x22043bb8025030a 0x1c007879710da))) (q (q (w 0x1e03c800b0002 0x268c004c00b143d 0x134a007c00700f6 0x1a8c3778ba1002a) (w 0x12840cc806f0e7e 0x20f407a836b0c16 0x130429785f31a42 0x211c4038843107e)) (q (w 0x34004800f1082 0x3e000800700f6 0x2c0008b0710c9 0x56005887e8023) (w 0x21ac690844110a9 0xc403d800d002a 0x2c443240159026 0x4005800d10de))))) (q (q (q (q (w 0x6e0008130802f 0x5403d8d21002d 0x135200bc00f000e 0x6c00b80b1154a) (w 0x3400780150836 0x61c0df400f800e 0x1c03d816902ba 0x2f200ac00f003e)) (q (w 0x1ec00480051a42 0x3c003800d098e 0x2c443f40058002 0x1c006886f10ca) (w 0x26000800b000a 0x3e00480150f29 0x3c01580b10f1d 0x340028009002a))) (q (q (w 0x7bc6734005800e 0x14000800d0be6 0x40478862800f 0x28c15a40098016) (w 0x267c38e8d630202 0x57c0c9818d114a 0x2c5439787370e6a 0x93c2cc802d162e)) (q (w 0x14005852f00e6 0x9a2004c0090606 0x1cd438e8de70086 0xc0c00287670b32) (w 0x2c00c80550012 0x1c508400980f2 0x27b402d400f8016 0x2400681ef1096)))) (q (q (q (w 0x3c0058001000a 0x67c40b400f8012 0x7bc003845918c2 0x4002800b001a) (w 0x2f40e78806800f 0x3c217800701ce 0x400280090b2e 0x21fa004c41b000f)) (q (w 0x11c016849b00ca 0x1c0058881003a 0x3e03c8009000a 0x26cc0c881930241) (w 0x13c32386a50cd6 0x205468389c90052 0x10bc1a5883510ea 0x218c43e852f049e))) (q (q (w 0x14003800f0006 0x36200ac0090002 0x541908105095e 0x3c0018797001e) (w 0x135443e40158012 0xffc007800310c6 0x40038015008e 0x191a001c00b0012)) (q (w 0x64c1a5866b118a 0x344378865102e 0x4001887f049e 0x4c0058007000a) (w 0x14001800d08ae 0x340f740098002 0x14001800913da 0x1c002804b0002))))))) (q (q (q (w 0x3409640098002 0x1400080090006 0x3c2208006801f 0x2de408f40138012) (w 0x14c33a86470492 0x34c1b3836d0c06 0x1cc52d889f019e 0xa643b383ff0696)) (q (w 0x3d42cb81dd001e 0x1400480030026 0xdac104400f800e 0x20140a481a30e9e) (w 0x2c0038005102e 0x68c00840138002 0x4600080031016 0x261c1b5807313c1))) (q (q (w 0x4c2f9816b1372 0x340f780110982 0x1400780090006 0x16aa003c0070002) (w 0x20342f981a303de 0x34007800710de 0x2c00080050006 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h16 h28 h32 h36 h44 h52 h58 h59 h62 h64 h79 h100 h110 h112 h120 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4049,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1081 21),(R u57 Z2070 57),Z3323⟩,⟨⟨Z285,Z4166,Z285,Z285⟩,(R (R Z1312 u28 28) u58 58),(R u110 Z2373 110),Z3591⟩,⟨(R u79 Z555 79),(R (R Z1548 u96 96) u126 126),Z2639,Z3789⟩,⟨Z927,(R Z1814 u100 100),(R u57 Z2926 57),(R Z3944 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4087,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),(R (R Z2141 u44 44) u58 58),Z3432⟩,⟨Z392,(R (R Z1363 u28 28) u59 59),(R u112 (R u79 Z2418 79) 112),Z3651⟩,⟨(R Z669 u69 69),(R u79 Z1598 79),(R u37 (R u21 Z2719 21) 37),Z3832⟩,⟨Z962,(R u101 Z1891 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3984⟩⟩,⟨⟨⟨Z88,Z4117,Z88,Z88⟩,Z1182,Z2201,Z3505⟩,⟨(R u65 Z446 65),(R Z1391 u123 123),(R u57 Z2490 57),Z3703⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 (R u65 Z1704 65) 101),Z2798,Z3874⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1937 101),(R u121 Z3144 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4144 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1242 57),(R u37 Z2290 37),Z3550⟩,⟨Z504,(R u85 Z1484 85),(R Z2592 u122 122),Z3755⟩,⟨Z897,(R Z1760 u100 100),Z2852,(R Z3900 u8 8)⟩,⟨(R u21 Z1050 21),(R u101 Z1987 101),Z3240,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4055,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),(R u57 Z2083 57),Z3331⟩,⟨Z290,Z1326,Z2399,Z3614⟩,⟨(R Z562 u76 76),(R u32 Z1557 32),(R Z2645 u123 123),Z3813⟩,⟨Z932,(R u36 Z1831 36),(R u121 Z2939 121),(R Z3950 u14 14)⟩⟩,⟨⟨⟨Z61,Z4091,Z61,Z61⟩,(R u21 Z1144 21),Z2152,Z3439⟩,⟨(R Z403 u80 80),(R Z1367 u59 59),Z2425,Z3656⟩,⟨(R u110 Z707 110),(R u32 (R u16 Z1609 16) 32),(R u101 (R u85 Z2745 85) 101),Z3841⟩,⟨Z971,(R u101 Z1896 101),(R (R Z3099 u122 122) u123 123),Z3990⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4121,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1193 32),(R Z2217 u123 123),Z3510⟩,⟨Z455,Z1424,Z2541,Z3712⟩,⟨Z830,(R u36 Z1725 36),Z2811,Z3878⟩,⟨Z1023,(R u101 Z1941 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z4011⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4149,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1256,(R u110 (R u101 Z2307 101) 110),Z3564⟩,⟨(R Z509 u76 76),(R u85 Z1493 85),Z2610,Z3765⟩,⟨Z903,(R u36 Z1771 36),Z2862,(R Z3905 u8 8)⟩,⟨(R u85 Z1062 85),(R u101 Z1997 101),(R Z3258 u123 123),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1108 85),(R u121 Z2100 121),Z3338⟩,⟨Z333,(R Z1337 u122 122),(R u112 Z2409 112),Z3618⟩,⟨(R u16 (R u12 Z576 12) 16),Z1566,Z2682,Z3820⟩,⟨Z944,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2943 121),(R Z3955 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4095 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),Z2181,Z3449⟩,⟨(R u1 Z414 1),Z1373,(R u112 (R u110 Z2464 110) 112),Z3663⟩,⟨(R u110 Z717 110),Z1659,Z2765,Z3860⟩,⟨Z982,Z1905,Z3105,Z3996⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4127,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1205 u8 8),(R Z2222 u123 123),Z3517⟩,⟨(R u12 Z473 12),(R (R Z1445 u76 76) u96 96),(R (R Z2562 u52 52) u58 58),Z3718⟩,⟨(R u21 (R u1 Z849 1) 21),Z1729,Z2815,Z3882⟩,⟨Z1036,(R u37 Z1961 37),Z3211,Z4017⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4154 u120 120),(R u36 Z157 36),(R u36 Z157 36)⟩,(R u121 Z1274 121),(R u101 Z2320 101),Z3570⟩,⟨(R u12 Z520 12),(R u62 (R u32 Z1504 32) 62),(R (R Z2618 u52 52) u59 59),Z3776⟩,⟨Z908,Z1782,(R (R Z2880 u52 52) u64 64),(R Z3911 u8 8)⟩,⟨(R u85 Z1068 85),Z2011,(R Z3263 u123 123),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4081,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1112 85),Z2112,Z3378⟩,⟨(R u79 Z343 79),Z1341,(R u112 Z2414 112),Z3635⟩,⟨(R u79 Z645 79),Z1592,(R (R Z2699 u100 100) u120 120),Z3827⟩,⟨Z954,(R u37 Z1885 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4101,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1169 85),(R (R Z2194 u44 44) u59 59),Z3496⟩,⟨(R u65 Z434 65),Z1381,(R u112 (R u110 Z2475 110) 112),Z3680⟩,⟨(R u79 Z764 79),(R u37 (R u1 Z1678 1) 37),Z2769,Z3864⟩,⟨Z990,(R u101 Z1932 101),(R u57 Z3117 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1233 u96 96) u120 120),(R u112 Z2261 112),Z3524⟩,⟨(R Z484 u14 14),(R u21 Z1455 21),Z2583,Z3724⟩,⟨(R u85 (R u65 Z875 65) 85),Z1755,Z2832,Z3886⟩,⟨Z1040,(R u37 Z1972 37),(R (R Z3233 u59 59) u64 64),Z4023⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4160,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1288,(R u110 Z2362 110),Z3577⟩,⟨Z532,(R u62 (R u32 Z1515 32) 62),Z2627,Z3783⟩,⟨Z923,Z1809,(R (R Z2885 u52 52) u64 64),(R Z3917 u8 8)⟩,⟨Z1076,(R u112 Z2046 112),Z3318,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4051,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1083 21),(R u57 Z2074 57),Z3325⟩,⟨Z287,(R (R Z1314 u28 28) u58 58),(R (R u110 Z2380 110) u126 126),Z3593⟩,⟨(R u79 Z556 79),(R (R Z1550 u96 96) u126 126),(R Z2641 u123 123),Z3791⟩,⟨Z928,(R u36 Z1819 36),(R u57 Z2927 57),(R Z3945 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4088,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3433⟩,⟨(R Z400 u80 80),(R (R Z1364 u28 28) u59 59),Z2420,Z3652⟩,⟨Z703,(R u79 Z1599 79),(R u37 (R u21 Z2720 21) 37),Z3833⟩,⟨Z967,(R u101 Z1892 101),Z3096,Z3985⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4118,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1187 32),Z2205,Z3506⟩,⟨(R u65 Z447 65),(R Z1392 u123 123),Z2511,Z3707⟩,⟨(R (R u79 Z774 79) u80 80),Z1712,(R (R Z2800 u120 120) u126 126),Z3875⟩,⟨Z1017,(R u101 Z1938 101),(R u121 Z3150 121),Z4008⟩⟩,⟨⟨⟨Z139,Z4145,Z139,Z139⟩,(R u57 Z1245 57),(R u37 Z2291 37),Z3557⟩,⟨Z505,(R u85 Z1487 85),(R Z2593 u122 122),Z3756⟩,⟨Z898,(R Z1761 u100 100),(R Z2854 u120 120),(R Z3901 u8 8)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),Z3245,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4057,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1105 85),Z2086,Z3333⟩,⟨(R Z298 u69 69),Z1328,(R (R Z2404 u15 15) u48 48),Z3615⟩,⟨(R u16 (R u12 Z566 12) 16),(R u32 Z1558 32),(R Z2646 u123 123),Z3816⟩,⟨Z936,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2940 121),(R Z3951 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4092,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1156 85),(R u110 Z2161 110),Z3441⟩,⟨(R Z404 u80 80),Z1368,(R u79 Z2426 79),Z3658⟩,⟨Z714,(R u32 (R u16 Z1614 16) 32),(R u101 (R u85 Z2746 85) 101),Z3854⟩,⟨Z972,(R u101 Z1898 101),(R (R Z3100 u122 122) u123 123),Z3991⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4123,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1195,(R Z2219 u123 123),Z3512⟩,⟨Z459,Z1429,Z2547,Z3713⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1726 36),Z2812,Z3879⟩,⟨Z1024,Z1958,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4012⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4150 u120 120),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u121 Z1265 121),(R u110 (R u101 Z2310 101) 110),Z3566⟩,⟨Z512,Z1496,Z2613,Z3773⟩,⟨Z904,(R u36 Z1773 36),Z2863,(R Z3907 u8 8)⟩,⟨(R u85 Z1064 85),(R u101 Z1998 101),(R Z3259 u123 123),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4061 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1109 85),(R u121 Z2102 121),Z3339⟩,⟨(R u79 Z334 79),(R Z1338 u122 122),(R u112 Z2411 112),Z3619⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1571,Z2688,Z3823⟩,⟨Z945,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2944 121),(R Z3956 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4096 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1166 85),Z2188,Z3488⟩,⟨(R u1 Z417 1),Z1375,(R u112 Z2467 112),Z3665⟩,⟨(R Z718 u80 80),(R u37 (R u1 Z1666 1) 37),Z2766,Z3861⟩,⟨Z983,(R u37 Z1906 37),(R u62 (R u57 Z3106 57) 62),Z3997⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,(R u112 Z2250 112),Z3519⟩,⟨(R u12 Z474 12),(R (R Z1446 u76 76) u96 96),(R (R Z2563 u52 52) u58 58),Z3719⟩,⟨(R u85 (R u65 Z862 65) 85),Z1730,Z2823,Z3883⟩,⟨Z1037,(R u37 Z1969 37),Z3227,Z4018⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z4155 u120 120),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u121 Z1277 121),(R u101 Z2322 101),Z3572⟩,⟨(R u12 Z521 12),(R u62 Z1507 62),(R (R Z2619 u52 52) u59 59),Z3778⟩,⟨Z920,Z1785,(R (R Z2881 u52 52) u64 64),(R Z3912 u8 8)⟩,⟨(R u85 Z1069 85),(R u36 Z2017 36),(R u112 Z3296 112),Z4040⟩⟩⟩,⟨⟨⟨⟨Z35,Z4082,Z35,Z35⟩,Z1128,Z2117,Z3401⟩,⟨(R u79 Z344 79),Z1352,(R u112 (R u79 Z2415 79) 112),Z3639⟩,⟨(R u79 Z647 79),(R u79 Z1595 79),Z2700,Z3828⟩,⟨Z956,(R u37 (R Z1888 u5 5) 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3981⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),(R (R Z2195 u44 44) u59 59),Z3498⟩,⟨(R u65 Z437 65),Z1384,(R u112 Z2478 112),Z3689⟩,⟨(R u79 Z767 79),(R u101 (R u65 Z1692 65) 101),(R u62 Z2770 62),Z3866⟩,⟨(R (R Z1011 u28 28) u52 52),(R u110 (R u101 Z1933 101) 110),(R u57 Z3118 57),Z4003⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1234 u96 96) u120 120),(R (R Z2273 u76 76) u100 100),Z3525⟩,⟨Z491,Z1470,(R Z2588 u122 122),Z3735⟩,⟨Z883,Z1756,Z2849,(R (R Z3896 u8 8) u14 14)⟩,⟨Z1041,(R u37 Z1974 37),(R (R Z3234 u59 59) u64 64),Z4024⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4161,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1305,(R u112 (R u110 Z2366 110) 112),Z3578⟩,⟨(R u79 Z550 79),(R u62 Z1518 62),Z2630,Z3784⟩,⟨Z924,Z1810,(R u57 Z2923 57),(R Z3941 u14 14)⟩,⟨(R u21 Z1077 21),(R u112 Z2052 112),Z3319,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4052,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1085 21),(R u57 Z2076 57),Z3327⟩,⟨Z288,Z1316,Z2382,Z3610⟩,⟨(R u79 Z557 79),Z1553,(R Z2642 u123 123),Z3792⟩,⟨Z929,(R u36 Z1822 36),(R u57 Z2928 57),(R Z3947 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4089,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1140 21),(R u110 Z2148 110),Z3436⟩,⟨(R Z401 u80 80),(R (R Z1365 u28 28) u59 59),(R u79 Z2421 79),Z3653⟩,⟨(R u110 Z704 110),(R Z1601 u96 96),(R u101 (R u85 Z2736 85) 101),Z3835⟩,⟨Z969,(R u101 Z1894 101),Z3097,Z3986⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4119,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1189,Z2211,Z3508⟩,⟨(R u65 Z449 65),(R Z1393 u123 123),(R u121 Z2516 121),Z3708⟩,⟨(R (R u79 Z775 79) u80 80),(R u36 Z1723 36),(R (R Z2803 u120 120) u126 126),Z3876⟩,⟨Z1019,(R u110 (R u101 Z1939 101) 110),(R Z3155 u126 126),(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z141,Z4147,Z141,Z141⟩,(R u57 Z1248 57),(R Z2299 u46 46),Z3560⟩,⟨(R Z506 u76 76),(R u85 Z1488 85),Z2594,Z3757⟩,⟨Z899,Z1765,(R Z2855 u120 120),(R Z3902 u8 8)⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),Z3246,(R Z4030 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),(R u121 Z2093 121),Z3335⟩,⟨(R u79 Z331 79),Z1331,(R (R Z2406 u15 15) u48 48),Z3616⟩,⟨(R u12 Z567 12),(R u32 Z1560 32),Z2675,Z3817⟩,⟨Z941,(R (R u36 Z1841 36) u52 52),(R u121 Z2941 121),(R Z3953 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4093,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1157 85),(R Z2167 u122 122),Z3446⟩,⟨(R Z405 u80 80),Z1369,(R u79 Z2427 79),Z3660⟩,⟨(R u110 Z715 110),(R u32 (R u16 Z1620 16) 32),Z2753,Z3858⟩,⟨Z980,(R u101 Z1901 101),(R (R Z3101 u122 122) u123 123),Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4125,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1197 32),(R Z2220 u123 123),Z3514⟩,⟨(R u12 Z462 12),Z1435,Z2551,Z3715⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1727 36),Z2813,Z3880⟩,⟨Z1033,(R u37 Z1959 37),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),Z4015⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4151,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u121 Z1268 121),(R u110 (R u101 Z2311 101) 110),Z3568⟩,⟨(R u12 Z515 12),Z1500,(R (R Z2615 u52 52) u59 59),Z3774⟩,⟨Z905,(R u36 Z1774 36),Z2869,(R Z3908 u8 8)⟩,⟨(R u85 Z1065 85),(R u101 Z2000 101),(R Z3260 u123 123),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1110 85),(R u121 Z2106 121),Z3341⟩,⟨(R u79 Z335 79),(R Z1339 u122 122),(R u112 (R u79 Z2412 79) 112),Z3620⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1579 u15 15),(R (R Z2696 u100 100) u120 120),Z3825⟩,⟨Z946,(R u37 Z1875 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z3957 u14 14) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4097,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),(R (R Z2191 u44 44) u59 59),Z3491⟩,⟨(R u1 Z420 1),Z1378,(R u112 (R u110 Z2472 110) 112),Z3668⟩,⟨(R u79 Z761 79),(R u37 (R u1 Z1672 1) 37),(R u62 Z2767 62),Z3862⟩,⟨Z985,(R u37 Z1908 37),(R u62 (R u57 Z3111 57) 62),Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4129 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1220,Z2252,Z3521⟩,⟨(R u12 Z475 12),(R u21 Z1449 21),(R (R Z2565 u52 52) u58 58),Z3721⟩,⟨(R u85 (R u65 Z868 65) 85),Z1732,Z2824,Z3884⟩,⟨Z1038,(R u37 Z1970 37),Z3231,Z4020⟩⟩,⟨⟨⟨Z173,Z4156,Z173,Z173⟩,(R u121 Z1280 121),(R u112 (R u110 Z2356 110) 112),Z3574⟩,⟨(R u12 Z522 12),(R u32 Z1511 32),Z2621,Z3780⟩,⟨Z921,Z1791,(R Z2882 u52 52),(R (R Z3914 u8 8) u120 120)⟩,⟨(R u85 Z1073 85),(R u36 Z2023 36),(R (R (R Z3312 u96 96) u120 120) u126 126),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3417⟩,⟨(R u79 Z346 79),Z1355,(R u112 Z2416 112),Z3641⟩,⟨(R u79 Z648 79),(R u79 Z1596 79),(R u37 (R u21 Z2710 21) 37),Z3829⟩,⟨Z957,(R u101 Z1889 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3982⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1171 85),Z2197,Z3500⟩,⟨(R u65 Z441 65),(R Z1389 u123 123),(R u112 (R Z2486 u80 80) 112),Z3690⟩,⟨(R u79 Z769 79),(R u101 (R u65 Z1698 65) 101),(R u62 Z2771 62),Z3868⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1934 101),(R u57 Z3124 57),Z4004⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,Z2276,Z3545⟩,⟨Z495,(R u85 Z1475 85),(R Z2589 u122 122),Z3752⟩,⟨Z894,Z1757,Z2850,(R Z3898 u8 8)⟩,⟨(R u21 Z1044 21),Z1983,(R (R Z3236 u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u14 14),(R Z4162 u120 120),(R (R (R Z271 u5 5) u8 8) u14 14),(R (R (R Z271 u5 5) u8 8) u14 14)⟩,(R (R Z1310 u28 28) u58 58),(R u112 (R u110 Z2368 110) 112),Z3579⟩,⟨(R u79 Z551 79),Z1532,Z2632,Z3786⟩,⟨Z925,Z1811,(R u57 Z2924 57),(R Z3942 u14 14)⟩,⟨(R u21 Z1078 21),Z2064,Z3321,(R Z4046 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4054,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R u57 Z2080 57),Z3328⟩,⟨Z289,Z1325,Z2394,Z3613⟩,⟨Z558,(R u32 Z1554 32),(R Z2644 u123 123),Z3810⟩,⟨Z930,(R u36 Z1825 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3948 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4090,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R u110 Z2150 110),Z3437⟩,⟨Z402,(R (R Z1366 u28 28) u59 59),(R u79 Z2424 79),Z3654⟩,⟨(R u110 Z706 110),(R u32 Z1608 32),(R u101 (R u85 Z2742 85) 101),Z3837⟩,⟨Z970,(R u101 Z1895 101),Z3098,Z3989⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4120 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1191 32),Z2214,Z3509⟩,⟨(R u65 Z450 65),Z1422,Z2537,Z3710⟩,⟨(R u79 Z776 79),(R u36 Z1724 36),Z2806,Z3877⟩,⟨Z1020,(R u110 (R u101 Z1940 101) 110),(R u62 Z3167 62),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4148,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1251 57),(R u110 (R u101 Z2304 101) 110),Z3563⟩,⟨(R Z507 u76 76),(R u85 Z1490 85),Z2607,Z3763⟩,⟨Z901,(R u36 Z1770 36),(R Z2856 u120 120),(R Z3904 u8 8)⟩,⟨(R u85 Z1061 85),(R u101 Z1996 101),Z3252,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),(R u121 Z2096 121),Z3337⟩,⟨Z332,(R Z1336 u122 122),(R (R Z2407 u15 15) u48 48),Z3617⟩,⟨(R u16 (R u12 Z570 12) 16),(R u32 Z1562 32),Z2677,Z3818⟩,⟨Z943,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2942 121),(R Z3954 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4094,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1158 85),Z2170,Z3447⟩,⟨(R u1 Z408 1),Z1372,(R u79 Z2428 79),Z3661⟩,⟨(R u110 Z716 110),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u62 Z2764 62),Z3859⟩,⟨Z981,(R u101 (R Z1904 u69 69) 101),(R (R Z3102 u122 122) u123 123),Z3995⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4126,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1200 32),(R Z2221 u123 123),Z3515⟩,⟨(R u12 Z463 12),(R (R Z1441 u76 76) u96 96),Z2560,Z3716⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1728 36),Z2814,Z3881⟩,⟨Z1035,(R u37 Z1960 37),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z4016⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4153,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u121 Z1271 121),(R u101 Z2316 101),Z3569⟩,⟨(R u12 Z516 12),(R u32 Z1501 32),(R (R Z2616 u52 52) u59 59),Z3775⟩,⟨Z906,(R u36 Z1775 36),Z2875,(R Z3910 u8 8)⟩,⟨(R u85 Z1066 85),Z2009,(R Z3262 u123 123),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),(R u121 Z2109 121),Z3372⟩,⟨Z336,(R Z1340 u122 122),(R u112 Z2413 112),Z3632⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u79 Z1591 79),(R (R Z2698 u100 100) u120 120),Z3826⟩,⟨Z953,(R u37 Z1879 37),Z3052,(R Z3958 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4098,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R (R Z2193 u44 44) u59 59),Z3495⟩,⟨Z429,Z1379,(R u112 (R u110 Z2473 110) 112),Z3670⟩,⟨(R u79 Z762 79),(R u37 (R u1 Z1677 1) 37),(R u62 Z2768 62),Z3863⟩,⟨Z989,(R u37 Z1911 37),(R u62 (R u57 Z3112 57) 62),Z4001⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4130,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1230 u96 96) u120 120),(R u112 Z2255 112),Z3522⟩,⟨Z479,(R u21 Z1452 21),(R (R Z2567 u52 52) u58 58),Z3722⟩,⟨(R u85 (R u65 Z873 65) 85),Z1737,Z2829,Z3885⟩,⟨Z1039,(R u37 Z1971 37),(R (R Z3232 u59 59) u64 64),Z4021⟩⟩,⟨⟨⟨Z179,Z4157,Z179,Z179⟩,Z1282,(R u112 (R u110 Z2359 110) 112),Z3575⟩,⟨Z528,(R u62 (R u32 Z1513 32) 62),Z2626,Z3782⟩,⟨Z922,Z1808,(R (R Z2884 u52 52) u64 64),(R Z3915 u8 8)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2035 u8 8) u48 48),Z3317,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3420⟩,⟨(R Z349 u69 69),Z1358,(R u112 (R u79 Z2417 79) 112),Z3644⟩,⟨Z650,Z1597,(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨Z959,(R u101 Z1890 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3983⟩⟩,⟨⟨⟨Z87,Z4116,Z87,Z87⟩,Z1180,Z2200,Z3501⟩,⟨(R u65 Z443 65),(R Z1390 u123 123),Z2488,Z3696⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 (R u65 Z1703 65) 101),Z2776,Z3873⟩,⟨(R (R Z1014 u28 28) u52 52),(R u110 (R u101 Z1936 101) 110),(R u121 Z3143 121),Z4006⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4143,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1239 57),(R u37 Z2287 37),Z3547⟩,⟨Z502,(R u85 Z1482 85),(R Z2591 u122 122),Z3754⟩,⟨Z896,Z1758,Z2851,(R Z3899 u8 8)⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),Z3239,Z4027⟩⟩,⟨⟨⟨Z284,(R Z4164 u120 120),Z284,Z284⟩,(R (R Z1311 u28 28) u58 58),(R u112 (R u110 Z2370 110) 112),Z3589⟩,⟨Z554,Z1543,Z2636,Z3787⟩,⟨Z926,(R Z1813 u100 100),(R u57 Z2925 57),(R Z3943 u14 14)⟩,⟨(R u21 Z1080 21),(R u57 Z2067 57),Z3322,Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
