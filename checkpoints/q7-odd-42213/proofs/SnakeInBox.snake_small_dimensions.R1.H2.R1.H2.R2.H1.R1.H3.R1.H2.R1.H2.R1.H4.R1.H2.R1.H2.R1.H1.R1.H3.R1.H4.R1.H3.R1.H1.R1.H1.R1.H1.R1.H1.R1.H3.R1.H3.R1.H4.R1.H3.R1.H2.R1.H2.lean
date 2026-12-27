import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (lf 57349) (lf 26391030824968) (lf 6510223439) (lf 8523833435)) (node (lf 95118293082253) (lf 16040452239) (lf 1810525) (lf 3178789)) (node (lf 14429642887) (lf 549473243359494170) (lf 123709890896033) (lf 126453501706256)) (node (lf 1319057) (lf 1035941177349128326) (lf 7315693645) (lf 123157516910646))) (node (node (lf 873787397950718084) (lf 8560118009301034123400) (lf 123709085556881) (lf 141304358887647)) (node (lf 26940249612297) (lf 132503030849681) (lf 123709890863261) (lf 3326251)) (node (lf 14564139145) (lf 11732696719070832541742) (lf 55531914428452) (lf 15771861020)) (node (lf 29139809902597) (lf 1925325) (lf 110620845065368920025317422) (lf 1925187))) (node (node (lf 1105927) (lf 1417261) (lf 5503483924) (lf 3195139)) (node (lf 1812111379) (lf 29140480991253) (lf 12913288357932669026382) (lf 3293521)) (node (lf 18143888236565) (lf 1597507) (lf 130857454854310) (lf 1925283)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 62129856946225) (lf 139652339056726))) (node (node (lf 7305658333200028598407) (lf 7449485359) (lf 136904298930391) (lf 3277077)) (node (lf 12147990677) (lf 855785096552431766) (lf 17114587351) (lf 3285391)) (node (lf 12819030159) (lf 112163408068740) (lf 1080992019110461608) (lf 139649252048936)) (node (lf 127005875314855) (lf 5302181903) (lf 1007667) (lf 131956831289446)))) (node (node (node (lf 548871) (lf 128104984289447) (lf 6510223437) (lf 8188166236)) (node (lf 112711552966797) (lf 7583703087) (lf 761947) (lf 3309861)) (node (lf 118209782145171) (lf 104466222637210) (lf 8302034753247350751392) (lf 139647641436176)) (node (lf 15100813469) (lf 5369282628) (lf 132507057823917) (lf 15772074038))) (node (node (lf 4630585349) (lf 483375) (lf 1008921229322190992) (lf 140754602934462)) (node (lf 114908697059469) (lf 132503030800529) (lf 121510666272924) (lf 3309887)) (node (lf 972878684649324680) (lf 12819292335) (lf 1892455) (lf 11275624488)) (node (lf 55528894275589) (lf 1794243) (lf 132507192058063) (lf 16107724912))) (node (node (lf 2617434119) (lf 11879686309) (lf 51682885648454) (lf 3260675)) (node (lf 84672462880915) (lf 3557064724) (lf 15101321435) (lf 3318163)) (node (lf 121506572181645) (lf 811075) (lf 130857387475110) (lf 98967321215016)) (node (lf 25841275035655) (lf 15906480325) (lf 62129655382064) (lf 15772418144))) (node (node (lf 2751602697) (lf 4228243471) (lf 136354476007638) (lf 3211543)) (node (lf 1237015) (lf 104465886920854) (lf 53332690051153) (lf 3187075)) (node (lf 999903581619568790) (lf 6912925767) (lf 1925227) (lf 117659824472116)) (node (lf 6715398561535624495238) (lf 14027448519) (lf 67076786634802) (lf 16108052592)))) (node (node (node (lf 1204357) (lf 128105521160357) (lf 6510223377) (lf 2089087)) (node (lf 113809185431687) (lf 7583703085) (lf 6510321693) (lf 3260711)) (node (lf 118209782145159) (lf 1564735) (lf 9445746396616225063072) (lf 100066027552796)) (node (lf 319523) (lf 630851) (lf 1957999) (lf 14362001475))) (node (node (lf 9463472261) (lf 1532077) (lf 712787) (lf 141304358969569)) (node (lf 114909770817673) (lf 3691421747) (lf 69825498701915) (lf 3162443)) (node (lf 10537361555) (lf 1144019321196298414) (lf 60480052543526) (lf 1335363)) (node (lf 99517413531813) (lf 5436448837) (lf 140203773452495) (lf 17047249022))) (node (node (lf 10134560903) (lf 12684992677) (lf 122610110881991) (lf 3350935)) (node (lf 1946329093) (lf 34638307680295) (lf 140202833862863) (lf 3309923)) (node (lf 8117288054694580748428) (lf 630853) (lf 136905372803303) (lf 117659019165736)) (node (lf 56627600613383) (lf 15906480269) (lf 9445818464107210014928) (lf 126459138850916))) (node (node (lf 11342520455) (lf 12819243183) (lf 8255152219) (lf 3326231)) (node (lf 1252047976952643590) (lf 136901614297257) (lf 53332622934048) (lf 92368640737296)) (node (lf 1318945) (lf 56630687883271) (lf 1007723) (lf 12080472116)) (node (lf 1384489) (lf 14966972615) (lf 2039929) (lf 17047576702)))) (node (node (node (lf 1335431) (lf 6789194545579406164104) (lf 132506252353743) (lf 69827176546398)) (node (lf 13892706439) (lf 7583703057) (lf 761933) (lf 3195179)) (node (lf 12416360585) (lf 8523341879) (lf 59930162520101) (lf 123155772080156)) (node (lf 1368227) (lf 12175328519692063703106) (lf 69826572574799) (lf 15301640259))) (node (node (lf 11074117765) (lf 1925295) (lf 6241804309) (lf 141304291852512)) (node (lf 7674638256168252850312) (lf 3691405331) (lf 69825364451415) (lf 3342667)) (node (lf 120407060603027) (lf 507936) (lf 131407277777063) (lf 15301640227)) (node (lf 125906229469349) (lf 7315497029) (lf 8855513644349823500462) (lf 14362173526))) (node (node (lf 13355835527) (lf 15906218125) (lf 999917878962077846) (lf 3178765)) (node (lf 10537312403) (lf 34088551858198) (lf 14967070935) (lf 3244397)) (node (lf 12819112091) (lf 5167947781) (lf 132506789388457) (lf 11275165736)) (node (lf 88859811120685952352403462) (lf 6376005711) (lf 9445818464106941382832) (lf 136354743648356))) (node (node (lf 11342585993) (lf 11745419407) (lf 14967087323) (lf 3211553)) (node (lf 1237127) (lf 16711622825) (lf 123710025179297) (lf 13087408144)) (node (lf 1297089471455658000) (lf 127007486173319) (lf 7584194661) (lf 139650057355316)) (node (lf 26940786647049) (lf 14966972559) (lf 1153058409375531192) (lf 26940786647049))))) (node (node (node (node (lf 155653) (lf 97318121824421) (lf 7583965263) (lf 8523833403)) (node (lf 112710479126669) (lf 8781505959783715618958) (lf 6510321755) (lf 3195173)) (node (lf 14429905047) (lf 12819341499) (lf 141302345441489) (lf 15771762704)) (node (lf 1843361) (lf 5436399685) (lf 7315693613) (lf 125356540198966))) (node (node (lf 1089541) (lf 8560118009301034107016) (lf 132505178579089) (lf 141304358887615)) (node (lf 44532435656713) (lf 97318390276241) (lf 123160135155916) (lf 3211569)) (node (lf 828750302433935496) (lf 12819325111) (lf 59380406452260) (lf 131951865233436)) (node (lf 55528894308389) (lf 1695939) (lf 110621361578709332567638062) (lf 1597547))) (node (node (lf 1543577607) (lf 3288703013) (lf 6174572564) (lf 3219847)) (node (lf 3422724115) (lf 3557179428) (lf 12913288357382577635406) (lf 3211615)) (node (lf 51129505521685) (lf 565315) (lf 1071984270166769830) (lf 16107462768)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 62129789829200) (lf 125359358771296))) (node (node (lf 1122313) (lf 4228243495) (lf 15101272279) (lf 3293461)) (node (lf 12147925125) (lf 104465954168998) (lf 17114587343) (lf 3309935)) (node (lf 14966841487) (lf 1630279) (lf 1117020816129425576) (lf 100067638165556)) (node (lf 127004935774343) (lf 7449862223) (lf 811091) (lf 136354877866086)))) (node (node (node (lf 548883) (lf 101716168335497) (lf 7583965261) (lf 999532)) (node (lf 918828891648401540) (lf 3288703017) (lf 6241869853) (lf 3326245)) (node (lf 12282159239) (lf 103916399665309) (lf 9445746397716005191840) (lf 10940022812)) (node (lf 123705863938193) (lf 4698177544) (lf 130307497500845) (lf 131953610063926))) (node (node (lf 2483200005) (lf 10994736881380318609442) (lf 1080978823360118928) (lf 1153061708313116862)) (node (lf 114908697059465) (lf 797232803100295312) (lf 123160135041180) (lf 3350935)) (node (lf 972878685320429704) (lf 140200551833775) (lf 56631493189671) (lf 12080021539)) (node (lf 88253503491431971867082756) (lf 1925339) (lf 132507192058031) (lf 16643981379))) (node (node (lf 4764917767) (lf 12685025453) (lf 51682885648406) (lf 3293443)) (node (lf 1220629) (lf 12416622757) (lf 123710025162959) (lf 3342687)) (node (lf 121508719730837) (lf 1614019) (lf 132506789404901) (lf 100066832859176)) (node (lf 56628003282983) (lf 13758931085) (lf 141303419363505) (lf 131956428636256))) (node (node (lf 9740061023700435124228) (lf 7449600047) (lf 1794139) (lf 3227927)) (node (lf 47832446984211) (lf 101717107974313) (lf 53332690051105) (lf 3219847)) (node (lf 999903581619568782) (lf 5839052807) (lf 893035) (lf 123157382692916)) (node (lf 8486322024707362447522) (lf 14966989007) (lf 2040037) (lf 16643981419)))) (node (node (node (lf 1335429) (lf 128105521225897) (lf 7583965201) (lf 69827243663423)) (node (lf 11745239183) (lf 3288670225) (lf 6510321741) (lf 3309863)) (node (lf 12416458903) (lf 4228341815) (lf 6913040483) (lf 10469531676)) (node (lf 417827) (lf 745549) (lf 69826572574823) (lf 14362894422))) (node (node (lf 10000343173) (lf 1925293) (lf 745555) (lf 141304358904033)) (node (lf 6493974569610265067656) (lf 3959857203) (lf 53332690001999) (lf 3195211)) (node (lf 12550643867) (lf 4228259873) (lf 56631426072614) (lf 1597603)) (node (lf 95119098552453) (lf 6241787981) (lf 140203773452463) (lf 123159664394326))) (node (node (lf 11208302727) (lf 11611185293) (lf 119311441649815) (lf 3178761)) (node (lf 3557007381) (lf 30239992635415) (lf 15101321423) (lf 3342691)) (node (lf 8117414157133615939732) (lf 827461) (lf 132506789404841) (lf 123156577386536)) (node (lf 56628540203047) (lf 8707854109071898083468) (lf 9445818464107210014896) (lf 15301697636))) (node (node (lf 9731907717) (lf 11879702671) (lf 6376087635) (lf 3195163)) (node (lf 1237139) (lf 16711622839) (lf 53332622835744) (lf 98965710602256)) (node (lf 2214830097) (lf 98531217821735768159698950) (lf 1941739) (lf 15772057652)) (node (lf 26940786663461) (lf 16040714439) (lf 17249018073) (lf 136355548954736)))) (node (node (node (lf 1597575) (lf 8560118009301034123428) (lf 123709085573265) (lf 69827176546366)) (node (lf 13892968591) (lf 91882494582086001678942224) (lf 6241755165) (lf 3244331)) (node (lf 14563844233) (lf 8523341871) (lf 59930162274341) (lf 125354795368476)) (node (lf 1351717) (lf 1695949) (lf 69826572574767) (lf 15302418532))) (node (node (lf 13221601413) (lf 1532067) (lf 6241689621) (lf 141303889133792)) (node (lf 7674638256168252833928) (lf 3959840787) (lf 69825364418639) (lf 3178833)) (node (lf 14698111123) (lf 4161142816) (lf 128108608413863) (lf 15302156388)) (node (lf 125905424130181) (lf 7315628109) (lf 9372026984762365821102) (lf 15772336214))) (node (node (lf 11208417415) (lf 1433647) (lf 122060287959190) (lf 3178773)) (node (lf 12147925139) (lf 30239925518358) (lf 17114587355) (lf 3309933)) (node (lf 14966841505) (lf 6778560517) (lf 136904835899561) (lf 15771959336)) (node (lf 100617059377319) (lf 7449747535) (lf 9445818463007429755056) (lf 139653278580836))) (node (node (lf 756683911430455428) (lf 16040452263) (lf 14832853147) (lf 3244321)) (node (lf 1499287) (lf 1116994424628740264) (lf 123709890961617) (lf 117657408552976)) (node (lf 1319069) (lf 127008023044231) (lf 62129722662989) (lf 12214362166)) (node (lf 26391030841380) (lf 16040714383) (lf 1040507) (lf 26391030841380))))) (node (node (node (node (lf 548869) (lf 101716705222823) (lf 5436465169) (lf 8255135803)) (node (lf 95118293049477) (lf 1450033) (lf 6510321755) (lf 3227941)) (node (lf 12282159251) (lf 12685107355) (lf 141302345441441) (lf 131951059927056)) (node (lf 15100813457) (lf 4765294601) (lf 110016382146554406048989228) (lf 126456051843126))) (node (node (lf 1409359877) (lf 385069) (lf 132506252353681) (lf 140754603065566)) (node (lf 44533509398537) (lf 132503030833321) (lf 123160135155868) (lf 3227955)) (node (lf 972865490509791368) (lf 140200551866551) (lf 15638241477) (lf 136349911810076)) (node (lf 55528088969221) (lf 1794255) (lf 110621361574202983892762670) (lf 1925315))) (node (node (lf 2617319431) (lf 7315267629) (lf 1761367) (lf 3227907)) (node (lf 3422740499) (lf 3557179412) (lf 123710025195735) (lf 3244383)) (node (lf 86322065875085) (lf 581699) (lf 127558852591782) (lf 16644333688)) (node (lf 1368103) (lf 14027432077) (lf 62129789829168) (lf 126458870415456))) (node (node (lf 2751537159) (lf 3154436111) (lf 16711885015) (lf 3326229)) (node (lf 99516339626117) (lf 104465954168982) (lf 9371954918371161194702) (lf 3342703)) (node (lf 855771900466610318) (lf 5839118407) (lf 1117024664621465768) (lf 12080144436)) (node (lf 127005875364007) (lf 7449731087) (lf 811059) (lf 139653412798566)))) (node (node (node (lf 9518817198302440767492) (lf 128105521160359) (lf 62128917192781) (lf 999516)) (node (lf 918828892453707908) (lf 62125695672361) (lf 6510321741) (lf 3211559)) (node (lf 14429642887) (lf 103915996946589) (lf 9445746397716005126304) (lf 92369446043676)) (node (lf 15100813457) (lf 5369282568) (lf 1080994218401956012) (lf 136351656640566))) (node (node (lf 4630683653) (lf 1433773) (lf 1080987069898670224) (lf 140203706269886)) (node (lf 114908697043081) (lf 1080961229026328744) (lf 1826911) (lf 3211591)) (node (lf 972878685320413320) (lf 17114325175) (lf 61029808136231) (lf 12080930868)) (node (lf 88255274378863047984037892) (lf 1053962173398220994) (lf 140203907735759) (lf 16644595832))) (node (node (lf 4765048839) (lf 11879686285) (lf 47834259308566) (lf 3318163)) (node (lf 1946329107) (lf 846777897163456660) (lf 140202833862871) (lf 3162467)) (node (lf 121508719730829) (lf 1630403) (lf 136904835916005) (lf 11274838056)) (node (lf 30239321546759) (lf 15906611405) (lf 132507057660081) (lf 136354475212896))) (node (node (lf 9731907719) (lf 4058562945784431820814) (lf 6376104027) (lf 3277079)) (node (lf 47832446984199) (lf 12416639157) (lf 53332689952801) (lf 85771570872336)) (node (lf 999903581619536014) (lf 6912794631) (lf 909419) (lf 125356405981236)) (node (lf 8486285992611741450374) (lf 16040730831) (lf 2039989) (lf 16644923512)))) (node (node (node (lf 1597573) (lf 128104984289417) (lf 62128917192721) (lf 69827243532351)) (node (lf 13892722831) (lf 7583703081) (lf 53332555702301) (lf 3326247)) (node (lf 14563860617) (lf 8523341883) (lf 106993846205060452603936802) (lf 13087506460)) (node (lf 811043) (lf 647235) (lf 62129856897103) (lf 15033172035))) (node (node (lf 11074084997) (lf 1433763) (lf 679955) (lf 141303956250849)) (node (lf 7674566190327676371080) (lf 3557187603) (lf 69825498701911) (lf 3244363)) (node (lf 14698127515) (lf 4161142816) (lf 60480052314150) (lf 14362632278)) (node (lf 125905692598437) (lf 7315529805) (lf 131407143362735) (lf 125358687682646))) (node (node (lf 13355786375) (lf 12684992653) (lf 122609976533143) (lf 3211529)) (node (lf 3556941829) (lf 34638307581975) (lf 17114603743) (lf 3178861)) (node (lf 8117414157133615939724) (lf 565253) (lf 136904835915945) (lf 125355600674856)) (node (lf 56628540137479) (lf 1695823) (lf 8892402629997261095088) (lf 15772450916))) (node (node (lf 92918464454789) (lf 16040468655) (lf 8255168603) (lf 3326235)) (node (lf 12282159251) (lf 12416622761) (lf 53332488618016) (lf 100065222246416)) (node (lf 6509830173) (lf 127008023109831) (lf 1958123) (lf 131953475846196)) (node (lf 22542605918217) (lf 13893165199) (lf 17249018041) (lf 139654083887216)))) (node (node (node (lf 1335443) (lf 8560081976655523119240) (lf 132505178595473) (lf 69827176415294)) (node (lf 927837190414786694) (lf 97318524493969) (lf 761885) (lf 3260715)) (node (lf 14564139157) (lf 69823216705591) (lf 59380406698052) (lf 126454307012636)) (node (lf 29140078370853) (lf 1679555) (lf 69826438291535) (lf 15435874371))) (node (node (lf 13221666949) (lf 1925307) (lf 6174687300) (lf 3162371)) (node (lf 1204243) (lf 92484965266054652776169490) (lf 105785658228184424664186958) (lf 3211601)) (node (lf 981886983818403986) (lf 4161142816) (lf 131407143297191) (lf 15436374118)) (node (lf 99517413499013) (lf 3984911095072614285324) (lf 9372022478413690945710) (lf 131955757547606))) (node (node (lf 13355901063) (lf 3288719399) (lf 118761685827734) (lf 3195157)) (node (lf 99516339626131) (lf 34088551759894) (lf 140202699579599) (lf 3342701)) (node (lf 12819062927) (lf 125907840311429) (lf 136905372803241) (lf 131952670539816)) (node (lf 127005338443943) (lf 6375989319) (lf 1007715) (lf 15435915366))) (node (node (lf 9887652997286160605188) (lf 12819226767) (lf 14967070875) (lf 3293473)) (node (lf 1761431) (lf 4228341811) (lf 141302345474265) (lf 123154966773776)) (node (lf 10805813393) (lf 1035945575865442498) (lf 7584194637) (lf 13087719478)) (node (lf 22542538801160) (lf 8781650092566125265038) (lf 1007707) (lf 22542538801160))))) (node (node (node (node (lf 155655) (lf 97318121824393) (lf 62128917192783) (lf 8255283293)) (node (lf 112710479093893) (lf 3288719401) (lf 53332555816989) (lf 3260709)) (node (lf 14429642899) (lf 12819325083) (lf 9445746397716005191888) (lf 136349106503696)) (node (lf 10805813393) (lf 5436383241) (lf 132507057823949) (lf 12214689846))) (node (node (lf 2483101701) (lf 483373) (lf 1080987069898670284) (lf 140754603065534)) (node (lf 44533509529617) (lf 132503030833297) (lf 1008927827197264028) (lf 3277119)) (node (lf 972878685320429716) (lf 17114325179) (lf 1062977070777794724) (lf 139648446742556)) (node (lf 55528894341157) (lf 1925327) (lf 140203907735783) (lf 16107044931))) (node (node (lf 4764803079) (lf 7315234853) (lf 52232641372183) (lf 3252619)) (node (lf 10134659219) (lf 29140413874196) (lf 140202833862875) (lf 3277151)) (node (lf 121506572230805) (lf 680003) (lf 1071984270166769830) (lf 17046986878)) (node (lf 30239724216359) (lf 14832738501) (lf 62129789599792) (lf 15033262176))) (node (node (lf 2751537157) (lf 7449468967) (lf 16711950553) (lf 3162391)) (node (lf 810733704834072708) (lf 101167352037526) (lf 1843297) (lf 3252619)) (node (lf 999887088542466190) (lf 6912860231) (lf 1117024664621449384) (lf 13087703092)) (node (lf 127005875298439) (lf 4058707078566841466894) (lf 679987) (lf 16107044971)))) (node (node (node (lf 1106053) (lf 101716705222821) (lf 7584096337) (lf 884828)) (node (lf 9731956871) (lf 3288702993) (lf 794717) (lf 3227943)) (node (lf 14429905047) (lf 103916332548268) (lf 9445746397715736690848) (lf 98966515908636)) (node (lf 303139) (lf 5369266184) (lf 1067481769849749676) (lf 139650191573046))) (node (node (lf 4630814725) (lf 1417379) (lf 1080987069898653840) (lf 141304358969585)) (node (lf 114910844559501) (lf 1080961229026328720) (lf 53332690034775) (lf 3227975)) (node (lf 1270064574820999186) (lf 17114325167) (lf 60480052543558) (lf 12215148598)) (node (lf 88255274414894044026257412) (lf 1679437) (lf 140203907735727) (lf 17046683715))) (node (node (lf 9597689991) (lf 15906250925) (lf 51682885550102) (lf 3326211)) (node (lf 3556941843) (lf 1499191) (lf 15101321431) (lf 3228003)) (node (lf 6936696433977169445004) (lf 1613893) (lf 128108608659625) (lf 13087604776)) (node (lf 56628540153895) (lf 14832738445) (lf 141303419314353) (lf 139653010145376))) (node (node (lf 92918464454791) (lf 11879702695) (lf 6241869907) (lf 3293463)) (node (lf 1252030384766599174) (lf 12416639145) (lf 53332622934096) (lf 10939924496)) (node (lf 999903581216882830) (lf 56630687948871) (lf 876643) (lf 126455917625396)) (node (lf 8486322024707295297670) (lf 14027448463) (lf 1876149) (lf 17046683755)))) (node (node (node (lf 1204359) (lf 128105521160329) (lf 101553901350691461298487312) (lf 69826438225983)) (node (lf 11745222791) (lf 62125695639569) (lf 6510321693) (lf 3162411)) (node (lf 14564139159) (lf 4228309039) (lf 1876069) (lf 117658213859356)) (node (lf 1351843) (lf 745539) (lf 62129856897071) (lf 15033983072))) (node (node (lf 10000375941) (lf 1532079) (lf 5839151123) (lf 141304291852528)) (node (lf 7674638256168252850316) (lf 3959873587) (lf 69825498701903) (lf 3293515)) (node (lf 102814874558611) (lf 507952) (lf 131407277777095) (lf 15033720928)) (node (lf 99517145063557) (lf 6241755205) (lf 140203773255855) (lf 126458199326806))) (node (node (lf 11208351879) (lf 15906349229) (lf 122060287959238) (lf 3260681)) (node (lf 10182836931262867980292) (lf 34088551858214) (lf 140202699612375) (lf 3195245)) (node (lf 8117414157133615890572) (lf 6778626117) (lf 136905372803301) (lf 126455112319016)) (node (lf 88859811084653856798556166) (lf 5436465223) (lf 9445818464107209818288) (lf 131956697071716))) (node (node (lf 11342520453) (lf 12819226791) (lf 6376087579) (lf 3178785)) (node (lf 14429642899) (lf 16711622837) (lf 141302345490649) (lf 9664225296)) (node (lf 6509830161) (lf 118211393151111) (lf 1941613) (lf 136351522422836)) (node (lf 26940786663433) (lf 16040845519) (lf 141303956185305) (lf 139654620758136)))) (node (node (node (lf 1597587) (lf 8560118005452542083208) (lf 132506252353741) (lf 69826371108926)) (node (lf 1187857) (lf 132503030849705) (lf 123709890977949) (lf 3309867)) (node (lf 14563942537) (lf 69823216672815) (lf 59380406698020) (lf 10469859356)) (node (lf 55528357437477) (lf 1794253) (lf 69826438291503) (lf 15436636262))) (node (node (lf 7231862348606289805445) (lf 1053944579064430754) (lf 6174687252) (lf 3187075)) (node (lf 1543675923) (lf 1482805) (lf 12913153249393756520526) (lf 3260753)) (node (lf 1286173) (lf 393248) (lf 130857454854342) (lf 1335403)) (node (lf 125905692565637) (lf 14027432133) (lf 1974385) (lf 136353804124246))) (node (node (lf 13356032135) (lf 4228259887) (lf 122060220711062) (lf 3227925)) (node (lf 10537312389) (lf 105015642742935) (lf 14967038159) (lf 3211631)) (node (lf 14966546575) (lf 125358017388738) (lf 1117024664621465828) (lf 136350717116456)) (node (lf 100616656707719) (lf 7449731143) (lf 1007699) (lf 15772467302))) (node (node (lf 86321394720901) (lf 16040583343) (lf 122060556427418) (lf 3326241)) (node (lf 12282159239) (lf 8254906427) (lf 141302345474257) (lf 125353990062096)) (node (lf 15100813469) (lf 963883583311200390) (lf 7584194605) (lf 117659958689846)) (node (lf 26391030841352) (lf 1712209) (lf 1007675) (lf 26391030841352))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11223fcc3690891 0xb323fdc36f0966 0x6f607281bd061a 0x39607281b70599) (w 0x112a3fec5fb0c39 0x177c21e47ff8862 0xd4c29148018c12 0x177c30e48038af2)) (q (w 0x5b402e83fc900b 0x201e138827509a6 0x115a404c3cb0115 0x124c278480b89ba) (w 0xc7c0e382d6901b 0x1a0434d81ad0456 0x18f4322863f0c8e 0xa0404e480f801a))) (q (q (w 0x204e2c9861a9023 0xeb240ac5e105b1 0x112a40bc4d30992 0xac416c48198bce) (w 0x2076218843e9037 0x8240fc0fd08b5 0x1a42410c0f301f2 0x60c09546918dc2)) (q (w 0x2096289852e9047 0x1aca413c5af0505 0xbdc3af48298dd6 0x60c092482b85ea) (w 0x20be197823e905b 0x1482418c32d05c1 0xcb417248338bc6 0x20de267845a906b)))) (q (q (q (w 0x20e622485df0c31 0x20ac3a482f90eed 0x6e43ea823e9057 0x187241dc1970362) (w 0x1bac339483d8632 0x20fe33480ee8ce7 0x1c32420c17b02c9 0x3c2421c72505f2)) (q (w 0x38409148458cd2 0x9a413282d6908f 0x9a60bd816684cb 0x19ba424c2b1058d) (w 0x1b2435b464d8c9a 0x19be11583990d3e 0x20e2425c1df05cd 0xb321f0c3e107ca))) (q (q (w 0xc4417243e58362 0x8ac32886a09073 0x21360ef82e08d43 0x1482427c1df00c1) (w 0xc4419e48518bca 0x2156270881e90a7 0x1d8a42bc6e70cd5 0x1d2a42cc74905de)) (q (w 0x216642c82f505da 0x19ae33586e70d89 0x8fa338c6510ce1 0x1eb4010485b8492) (w 0xbe43c647ad8e8a 0xc9411f485d85de 0x2186218844090bf 0x1102431c6010c39))))) (q (q (q (q (w 0x1a7c11548658bce 0x60c26a850e8d3f 0x21a62c9861e90cf 0x11fa435c3f30b79) (w 0x3dc01041398272 0x1e4c410486d8202 0x1cba437c0fd0e6a 0xb72438c19905ce)) (q (w 0x125c30648738632 0x1ef431787c090eb 0x21e615882c290ef 0x15e443b487b8346) (w 0x21de306860f0bf6 0x1d8a43ec5fb0c19 0xb5a43fc2f305ee 0x36401048818632))) (q (q (w 0x68c161488381be 0x221e06f812c910b 0x13920a2c1450165 0x5941f884e588fa) (w 0x20a436f488982da 0x22362d0888b8732 0x12d444085e11079 0x22463738644911f)) (q (w 0x1ad2449c00d0d36 0x22461cc800d1122 0x343208643107d 0x225625a84488c87) (w 0x123c44bc3530879 0x226e2f282d69133 0x148244ec2b105ad 0xc1c198489f8346)))) (q (q (q (w 0x193a450c16d02ce 0x178c28e464f8ca2 0xd4c1c44651887a 0x22960d181fa9147) (w 0x200a453c4310891 0x17ec30448a98346 0x22b618c889c9157 0x22be24880d3087d)) (q (w 0x21f2458c40f09e5 0x138431248b3891e 0x1e0c2bc878a916b 0x22e620784f4916f) (w 0x93e2ec824f0ba1 0x22ee2fc84510c49 0x22f62e8824f0b1d 0x189445fc3f106fd))) (q (q (w 0x9bc10281e89183 0x2316207838c9187 0x182a463c57f0c15 0x15dc30548c98b82) (w 0x23361a984429197 0x1832467c5eb0ed9 0x191400648d1891e 0x17ac3ed46458c8e)) (q (w 0x234e2f587b48c8f 0x179c21f48d58346 0xf0c2c748d7858e 0x5a246cc5d30bb2) (w 0xd4c1c548db8266 0x237e25a88a691bb 0x1db2470c4ad08b5 0x1a8437248e386a6)))))) (q (q (q (q (q (w 0x239e1a9878291cb 0x1bca474c3b90c11 0xc4430d48eb8822 0x224e449822a91db) (w 0x8aa477c5e10589 0x177c304469b8d36 0x177428e48f1887e 0x1ad635a839891e7)) (q (w 0x23d6186830b047d 0x10f447bc5df0c19 0x136c09a847e91f3 0x23f620788a291f7) (w 0x229247fc0e908b5 0x1fc0ab4901852a 0xc2609983089207 0x241644085e10c39))) (q (q (w 0x32483c48d0879 0x13c231ec63f0c7a 0xcb4316463f8922 0x13c2485c4ad1213) (w 0xd3c21e490d891e 0x21de43b88d2921f 0x230a488c1350759 0x124438848c38332)) (q (w 0x24561a6837e9227 0x9ac2d0831511c9 0xb6a472c6190c3a 0x68c0fe49178562) (w 0x246e2fa82e49233 0xb6c18880e91111 0x17c48a491d85ae 0x248604080b6923f)))) (q (q (q (w 0xb14491c5e10c19 0xd34222837e924b 0x24a615380b6924f 0x18b2495c1310191) (w 0x24be11f892d864e 0x2cc05c8083084d 0x60405c4931830e 0x34c248881c9267)) (q (w 0x24de03980b4926b 0x1e2a49cc0691189 0x1e0a47ec8fd115a 0x237a47ec8fd115a) (w 0x1e405c493b86c6 0x24ec456877e927b 0xac448e493b838a 0x714456491d8f1e))) (q (q (w 0x2506256881e927f 0x250e441817b024d 0x1c9a4a2c0d30589 0x251444a89479286) (w 0xd8c0cc844d01d2 0x10c4158805f069a 0xb6a4a4c5f30bea 0x251438b894301d2)) (q (w 0xd340cc81c51292 0xac42f985f500be 0x252e031838c9293 0x20f44a6c9450e4d) (w 0x17d42f989430562 0x253e0cc834d00be 0x12b44a785fb1299 0x66407e845b1286))))) (q (q (q (q (w 0x17cc2fa805f069a 0x1e3a4a4c9490562 0x251a4a4c9491166 0x23442f085fb128a) (w 0x17cc2fa834d01f6 0x25362bc8608928f 0x17c0cc89471291 0x25260ba84f0928f)) (q (w 0x22fe1a68455117d 0x48a4a7c293067d 0x13ba4a8c0e900c6 0x20a43614953881e) (w 0x130e26188298732 0x21da49bc07f126d 0xc141874877891e 0x25562f9812c860b))) (q (q (w 0x24ba4abc0631189 0x2e405a826f049a 0x5c40cc892f92ae 0x4c403b802092af) (w 0x3a40b389598246 0xcb40f482f9089a 0x17c441836304ee 0x11324adc199069a)) (q (w 0x256c0b6895d81d2 0xfa41fa89570dda 0xd8c1bf83a707e2 0x21dc218805f069a) (w 0x255e0bb817502e2 0x59a4adc2790139 0x24dc01088210262 0x20861f883e907ea)))) (q (q (q (w 0x255e4a3853d12ad 0xdfc410c34d1041 0x255c391870512bf 0x6640b8817502ee) (w 0x251c317805f069a 0x24bc410872292af 0xfa41fa8181126a 0x6641bf83a707e2)) (q (w 0x14f402f834d06c6 0x20864a3862f10ee 0x22e219dc2990675 0x17ac3eb4877891e) (w 0x258620884f4925f 0x208424788770e0a 0x20864a3862f12ae 0xdfa441c88312b1))) (q (q (w 0x255e02f834d07ea 0x21524acc0fb1069 0x251c410896388ca 0x12b44a4870e9043) (w 0x17d407e845b1286 0x123c02f834d0332 0x250e41084650bda 0x231437980631265)) (q (w 0xd8c1bf83e91272 0x18bc3ba8939869a 0x7a413c888f0ef2 0xbe441588c30ed2) (w 0x714179887f05ee 0x208402f85f10332 0x24e43a4488f9286 0x17c137827903ba))))))) (q (q (q (q (q (q (w 0x237c3bc862f0eea 0x20841b189430ed2 0x1c3c4af86f29187 0x6640b8817502ee) (w 0x1de249cc05f069a 0x243425688df0c5a 0x251e3b483631272 0x220e134817b1105)) (q (w 0x2ca20ac41509e9 0xa8c03c822304a6 0x255c20a86f30302 0x24b4196823f03d2) (w 0x24e448684ad128e 0x1de431787751186 0x17c1b1819911be 0x223c24787730a7a))) (q (q (w 0x20844a187690a76 0x1ef440187b49043 0x230e154893c911f 0x1da2410c5ed1041) (w 0x24e61b188df1276 0x1fd448e81711171 0x139c0e289390ef2 0x17c1a6837f07ea)) (q (w 0xfa431288bd091e 0xdfc1d3839b07e2 0x17b42fc85eb08ca 0xd340cc81e905f2) (w 0x208429e853b00be 0x223c46a8750923b 0x11941b188df0ed2 0x1fd44548760911f)))) (q (q (q (w 0x223e44787790fb6 0x223a46ac0fb05c9 0xfc41f48625117a 0x11941bf83a70736) (w 0xbcc2fc85eb0bda 0x14ec02f834d03c2 0x20f2447c8210a7a 0x24ee25a89398bf6)) (q (w 0x23f43ba894d0ed9 0x17ac46c85fb091e 0x9bc1b181c50bda 0x223c48e822d0472) (w 0x23f629d853d1042 0x23643ed89010fe9 0x1d842f685eb0ef2 0x9dc0ee862711fa))) (q (q (w 0x2474116823904de 0x14ec0e28821111e 0x21ec3ed48218a7a 0x17ac3bc878f0ec2) (w 0x17e42f682f305f2 0x2302447c7cf08ce 0x7a245dc34d1176 0x9dc45d82f305f2)) (q (w 0x17c0cc888f0c4e 0x22ee26a8624911f 0x223a460c5ed0ef1 0x223e410853d0a76) (w 0x5b40b483f51221 0x113247ec34d102e 0x21b43e089118862 0x4b4093807701d2))))) (q (q (q (q (w 0x32c06987270312 0x7843c782b1058a 0x17d43ed89010ec2 0x6640e284670bd6) (w 0x18d43fa834d06c6 0x230444788210f9e 0x1f0c480876a90db 0x18bc3e585eb0bda)) (q (w 0x2084447886d0c62 0x251438c48c1838a 0xac422680e91106 0xfc41fa84310332) (w 0xd8c42a87b306fe 0x7843c0805f069a 0x17cc2fa88c10ea6 0x21b431885ed0ed6))) (q (q (w 0x23521bfc821111e 0x127430645f585e6 0xb1c2f2851e90db 0x223e24e881c9107) (w 0xf0c2e948c181a6 0x178c29743c38bb2 0x104c1c648d5889a 0x247604980b89203)) (q (w 0x10fa49ec5930c31 0x2040ab4943893a 0x25262d9823e928f 0x11024a6c4c508ad) (w 0x176a419c3531066 0x18a24abc5d70a72 0x144c298495f89aa 0x259e2fd886c92cb)))) (q (q (q (w 0x25a602e805f05cd 0x19ba4b5c3f30b75 0x14ca4b6c59d0b3e 0x1204283496f8bc6) (w 0x25ce13b81ec92e3 0x25ca4bac0530255 0x117417382e512d2 0x177429749738206)) (q (w 0x25e62fd861892ef 0x205e3b38773102d 0x143a4bdc4190a1d 0x40c438497d899e) (w 0x132c287497392e6 0x1284288497f8832 0x131424f850a9303 0x26162bc860a9307))) (q (q (w 0x148a4c3c3630a91 0x14ec17349898af2 0x262e081853b88ba 0x26360958033024d) (w 0x263e31a85510bf1 0x1a44c8c413071d 0xd4c24e843c9327 0x265e1b4844e932b)) (q (w 0x266601980350599 0x9dc16f805b03d1 0x26761b487bc9337 0x216a4cfc3690899) (w 0x1542a2485b84e2 0x268e04b816c9343 0x324d2c5490ac9 0x133422c464f8c9e)))))) (q (q (q (q (q (w 0x26a6034838e934f 0xb9a4d5c05305cd 0x24c0b649ad83ce 0x217e195885e935f) (w 0xb9a4d8c49d0c1d 0x171a4d9c2e504ee 0x116a4dac4130b26 0xc4417049b7899a)) (q (w 0x164c2e249b9838a 0x26f62c8862c9377 0xa4c38249bf8622 0x9e40b649c1852a) (w 0x271619489c385c2 0xb924e3c4130b91 0x109405d49c990be 0x273628985329397))) (q (q (w 0x92415649cf86d2 0x274e069894293a3 0x186a4eac0fb024d 0xc4431449d78bf6) (w 0x24b4417862893b3 0xc9c31449db8b4e 0x94c0e049dd847e 0xfec40840398072)) (q (w 0x94e01d88088383 0x266a404c05712b5 0x65c01c48118332 0x7ae0cc81ea8073) (w 0x16e22dec5750b79 0xd341be45b98aea 0xe061a6838086fb 0xd821afc34b06bd)))) (q (q (q (w 0x6640f4434b8696 0x7be0cc81ee83d3 0x16ea0f6c19903d9 0x15cc2c643618aea) (w 0x163e2b9858e8b1b 0x21aa0e1c1970385 0xbb44ac45bb8aea 0x216e0cb885a90d7)) (q (w 0x16124adc57512d5 0x6440ec45858ad6 0x6460c881d683b3 0xdca0ebc1930579) (w 0x63c0d542bd868a 0xdce2b685a28357 0x16822d1c56d0b49 0x15bc28a45a18ada))) (q (q (w 0x6b60c781ac8a2b 0x24da0d7c18f035d 0x5fc47e45a5830e 0xf8625d83e091fb) (w 0x201a49bc56d12d9 0xb3c4b9427384e6 0x203e0c7880e900f 0x32325c64b0019)) (q (w 0x192400646418c82 0x192634b822a801b 0x8aa34bc6990455 0x1a940eb422b8d3a) (w 0x1a66358839883af 0xe6234ec6b30731 0x1ae41cc46a58d6e 0x1ac636785148733))))) (q (q (q (q (w 0x1452359c6d30a29 0x1b3428a46b78da2 0x199e37486668a2b 0x1a62324c6e90c91) (w 0x1ba428a46998dd2 0x1976375865c8a2b 0x1b5a341c6eb0d05 0x1bac32046b98dd6)) (q (w 0x1a5e37586968c83 0x197a34ec6eb0d39 0x1b9c342465f8dce 0x1a3e373868e8d0b) (w 0x75a357c6e70d5d 0x1b9c35841d78dce 0x1a1e37086868d63 0x1afa32bc6e10cad))) (q (q (w 0x1b8400646bf8dc2 0x8ae370822a801b 0x19f2331c6c90cc5 0x1b24360467d8d92) (w 0x192e364864a8d83 0x1a2a352c6c90d49 0x1aac33a468b8d56 0x1a5635586948ceb)) (q (w 0x19fa332c6ab0cc9 0x1e94010467f8d56 0xe8e1d180208d57 0x82364c7a30041) (w 0xd3401043418682 0xe761ce8020869b 0x821d4c3a90041 0x1e6c01046cd8e9e)))) (q (q (q (w 0x1b463d880208d9f 0x82369c7a90041 0x1df401046d78f26 0x1b9e3cf80208dc3) (w 0x82374c7970041 0x1be401046eb8ece 0x8638a80208df3 0xeb200fc01f0759)) (q (w 0x541d647158e66 0x6e00d83ac802b 0x1aaa1d6c7410e29 0x1cfc36446ab8e82) (w 0xd0639883408d93 0x1ada359c1950d65 0x65428a46b7832a 0x1ac60ca86b08a2b))) (q (q (w 0x1b3a366c7290d99 0x1d1c36846cf8e76 0x1b4e3a186d28da3 0x1b8236bc7350dad) (w 0x1cf437346e18e5e 0x1ba639b86e88dcf 0x1be2375c72d0dd5 0x1c2c01046ef8dde)) (q (w 0x1be60d188828043 0x68c38ac8510585 0xad415988928e67 0xb2416281a10e9f) (w 0x6c00f87ac8ecf 0x1eb23bec7ed002a 0x15123c9c0ff01ea 0x107c2e8479783c2)))))))) (q (q (q (q (q (q (q (w 0xac4162479b8b0e 0x1e8e06984408f3f 0xa643d2c579138d 0x1ec61b4876e8f53) (w 0x113c21b836b0c89 0x164c3b748518896 0xd4c3ed48838eea 0xb8c192885a92d7)) (q (w 0x7842a98221043e 0x3fc07a86cc90b7 0x25ce0f0854092db 0x180c41e499b8b4e) (w 0x278620785c893bf 0x55a4f1c295067d 0x224201cc2cd0072 0xe3a448c4350866))) (q (q (w 0x219416249e5881e 0x279e0e7853090cb 0x101e203840d0731 0x1712206c1cf12c9) (w 0x3224f4c56b0ada 0x37409889eb820e 0x27b615c82d881bb 0x10f24f7c0cb0881)) (q (w 0x12c427849f18906 0x27d6270862893e7 0x5b24fbc4e10c59 0x121c4f949f9811e) (w 0x27ce0e78532890f 0xb5a4fdc07f0175 0x73416d49fd8bc2 0x23c04080b293ff)))) (q (q (q (w 0x280e1f185c29403 0x1e64502c5790a39 0x13d2503c3430692 0x15c43054a09891e) (w 0x17ec4c24a0b8ad6 0x283e2b88608941b 0x186a508c5ff0c19 0x10f2509c25f04c2)) (q (w 0x187a50ac3470686 0x117250bc25f04c2 0xd4c3284a19821e 0x28761b1838c9437) (w 0x97c12e89fd1425 0x1aee34c86ba93fb 0x147a50fc32d0c51 0x75c34d4a218ade))) (q (q (w 0x179429941d785fa 0x97c12e82dc85fb 0x283e2b58a0e9447 0x1604512c3570ca1) (w 0x16041d88650944f 0x28a602585328ca3 0x28ae130825d12c9 0x14ba516c5130a3d)) (q (w 0x28a2517c3dd07c6 0xcb44fa4a298092 0x28ce2d385d89463 0x186251ac5130a39) (w 0x187251bc5710ada 0x147251cc3150c06 0x144c5144a3b8776 0x28fe2c18522947b))))) (q (q (q (q (w 0x12dc27983db0c31 0x28862b58a209483 0xce2521c5830c15 0x14642f44a45862a) (w 0x23cc3054a478c0e 0x292e270878e9493 0x7f2526c673025d 0x6c3674a4f8056)) (q (w 0xe62528c015003e 0x9143074a538772 0x18b42d3863a94ab 0x169c3164a578c52) (w 0x296e08782e894b3 0x29762b5856f0a39 0x189252fc6030c35 0x107405b4a618b5a))) (q (q (w 0x16444764a63812a 0x29960e282e891db 0x299e1d883b51001 0x29a635286db0b09) (w 0x176a535c6e50b41 0xa2c34f4a6d8aee 0xc6c19e4a6f850e 0x16ac0f2854094e3)) (q (w 0x5400d86d694e7 0xce253ac7bb003e 0x17f43064a778642 0x29ee353832094f3) (w 0x7f253ec85f0c51 0x10cc21e4a7f838a 0x29fe0cd8a7e9503 0x144c20683df0a65)))) (q (q (q (w 0xd8c22c4a83839e 0xe2a543c0e9150b 0x67c51f4a89869e 0x2a2e0e481fe947f) (w 0x18bc546c5a70c49 0x27c621989f0951f 0xb9a548c48f1429 0xfcc3164a93838a)) (q (w 0x2a5e1f48426952b 0x1fc254cc41109e5 0x117a54dc5750c4a 0x117254ec0e906c6) (w 0x6c3694a9f86f6 0x7a2550c7e9003e 0x2a8e2a2853f04f6 0x18a4312827f0b71))) (q (q (w 0x8fc1938626954b 0x22f2553c2a70542 0x20c0ab4aa98b5a 0xa8404980b69557) (w 0x2abe04780b2955b 0xe22553caa70bb1 0xb5a558c3450686 0xb6a559c31703a6)) (q (w 0xf5c2974ab583aa 0xd8c1c44ab787b6 0x2aee0ed82e29573 0x115a55ec5770c1d) (w 0x91c0d54abf89ae 0x266e2a9899a9583 0x184429f837f0a81 0x14dc1f983809587)))))) (q (q (q (q (q (w 0x22fe02e88be958b 0x1296255839f0949 0x12ae32486d50b09 0x1c32563c1750c7d) (w 0x9f404e4ac9893a 0x25e2565c16902ce 0x5240464acd8b26 0x2e41268037079e)) (q (w 0x15e42e24037816a 0x2b3e1a988f8811b 0xe02568c4810a15 0x3f441b4ad380aa) (w 0x15dc293483788c6 0x268602989a095ab 0x4a256bc5870a4d 0x183a56cc2e700a6))) (q (q (w 0x40c22d4adb8af2 0x2b7e039812c95bb 0x117422d83f10701 0x2b8e03986cc95c3) (w 0x604572c0f90255 0xd9c2974ae780da 0x1440964ae98b2a 0x3f40934aeb824e)) (q (w 0x2bbe04080ba95db 0x1b324b7c96f0ff1 0x1502578c0d901be 0x237a579c53f1042) (w 0x10c43fc4af586d2 0x37c039812295ef 0x24c13780b295f3 0xffc2eb4afb83d2)))) (q (q (q (w 0x15345794afd8aee 0xd941f083e695ff 0xda41c643e18b32 0x2c061a9852087cf) (w 0x9bc0f64b038a26 0x2c1e52a833e960b 0x2c262368473087d 0x1c4a585c5ed0ec9)) (q (w 0x1dc4434b0d826a 0x2c46232881e961f 0x2c4e1a183450715 0x142a45cc1751171) (w 0x232430d4b158306 0x2c6615885e8962f 0x2c6e2fd8349068e 0x119c58eca910f29))) (q (q (w 0x2c8624e8a14963f 0x5b2591c5af0c55 0x2ac2592c62b0502 0x10942864b2787fe) (w 0x2cae2fd85e89653 0x2572586cb211619 0x5b2596c347068a 0x6e41664b2f8136)) (q (w 0xd142264b3185ea 0x18c1c54b33868e 0x2cde1a18345166b 0x1e9c32b841300d5) (w 0x1ebc26086330d8e 0x1d9415885e90bf6 0xd1c1ca874d05ea 0xe5c1a48009000a))))) (q (q (q (q (w 0x2c8406b465789ce 0xe5426086c30cba 0x139c1cb800b000a 0x198435f84168cbb) (w 0x2c8431b80d70b7e 0xe440058005072a 0xafc32e8611000b 0x195c0f8806905f6)) (q (w 0xd0c1a2838b1562 0x19763bd84e70be2 0x197428683ff0711 0xd144308b370246) (w 0x218406584ad0686 0xd0c1a383450892 0x1e440c18b3301d2 0x285232ecb1d106e))) (q (q (w 0x134431546c78902 0xd0259dc5ad1673 0x106459ec01f002a 0x1976363865c967f) (w 0x27ca5a0c3ef02d9 0x2cfa5a1c349068a 0x134c5974b3f883e 0x2d1626a862a965f)) (q (w 0x37c0ab80310249 0x2d1e20d850e8063 0x2d2622d83f108b9 0x2d2e0c080790245) (w 0x2cfa5a6c2930679 0x18a259fc8670f42 0x24e43d74b4f860e 0x2d4e25684d516a3)))) (q (q (q (w 0x1e9c56d84811629 0x18c42f58b3f0f32 0x19743d58b1d08ce 0x2c6c5854b0d961a) (w 0x1eac5868b158f5e 0x1dec5a9877b0cba 0xc6430d465d963a 0x115c02e845a961b)) (q (w 0x4341bb8458967f 0x2d5618c881286ef 0x18925abc1890a15 0x142c250801b0b62) (w 0x5c3d0813d02fe 0x142a5a7c631169e 0x2d3c23d862902b2 0x2c7426a865d0c62))) (q (q (w 0xb620acc77b162a 0x2d3e1588b158632 0x1e520accb1f02b1 0x17ec5aa4b1f88ce) (w 0x18d43d787a716ab 0x107c00d4b598c62 0x142c288847d07d6 0x1e9c56687ae88fb)) (q (w 0x142c23e84ad09aa 0x2d6436387a10306 0x19743ce8b1f0f2a 0x24ca23ec1590ef6) (w 0x1bdc3d382a9011e 0x1c41ff8411081e 0x1d341a183450712 0x1e743bd865d1686))))))) (q (q (q (q (q (q (w 0xb120acc47d02b2 0x20bc0b6447d8196 0x1e84398808f0102 0xd1c4f781248f3b) (w 0x9cc05c482f8686 0x24ce599879084e7 0x20ba58fc0e90202 0x2d0e0c18b1f166e)) (q (w 0xafc05a879d0009 0x7c403482fb0dee 0xe2c1ff850d0cae 0x112425686c71562) (w 0x1c4c0998347068a 0x32c0c181231642 0x118c3c8834310c2 0x2a443ca8b1f1686))) (q (q (w 0x163bd865d02b2 0x143437b80690cad 0xe2c00283ff011e 0x2c7c0c181231562) (w 0xd0c43080cb0d8e 0x1e441a28449095a 0x1dec32e8b4308c6 0x2cdc1a38a910f2a)) (q (w 0x56626a850c800b 0x1c4c17d88f502a5 0x9f432b8b2103e2 0x5a40b381230a1a) (w 0x3a41ff80630306 0x2ac41c580cb095a 0xd1422088a71666 0xd0c1a387a10e62)))) (q (q (q (w 0x118c3c885f1000a 0x2d4232bc77b0d8e 0x142428884ad0c66 0x3dc06d80c88cbb) (w 0xffc0c1865c8f3b 0x197632b877b1562 0xcfa58fc01b1679 0x1b1c32e4b3d82e6)) (q (w 0x2c7e3d08b1e8cbb 0x16325a1c2710bad 0x3f44994b5184b2 0x17bc503493381d2) (w 0x27ba503c65d0f4e 0x2c7a5acc343068e 0x11243c884c50996 0xd145938509095a))) (q (q (w 0xc6419b4b5b868e 0x135414c87af16bb 0xf1404185090dee 0x1c4c0c4815116b6) (w 0x2854220848101a6 0x1d940028343068e 0x1dec32b8a0716b2 0x18aa002c65d0f4e)) (q (w 0x2c7a32bc3eb07da 0x2b2a32ec4d30992 0x49402783ef0156 0x25143894a0782ce) (w 0x1eba58fc4a11597 0x141a58dc6311636 0xac458d8b1f16a6 0x2c7e3bd80050f56))))) (q (q (q (q (w 0x2d4e250817f0a11 0x143d58b1f1615 0xa6420985c6963f 0xac40c48aca96b7) (w 0x143c2f6877b0eca 0x143d58b1f0cba 0x197458d8b0a8cbb 0x2c9c00287ab0ef6)) (q (w 0x1600287ab08ce 0x2ea32ec2950b8d 0x2c723bdc4230106 0x32c3cf4005800a) (w 0x2c2e0f885629597 0x49258dc1750671 0xe0422b4b1f81fa 0x2d7e247843c964f))) (q (q (w 0x104438981870ded 0xd0c1a283890c7e 0x40c470882f02e2 0x216409448e1800a) (w 0x110403487a30196 0x6340c486f70e26 0x23843ca8b13105e 0x40c1678343068e)) (q (w 0x1c4a3d1cb37000a 0x34c074812502f6 0xd14220844d0196 0x1d9459b8343068e) (w 0x1e8c3c8800505da 0x3a441a87ae905f 0xd1c1a2844d112a 0x1e8c3c8882f000a)))) (q (q (q (w 0x2cb441148958f2a 0x22543d18791105e 0x3fc56c47a3966e 0x22560c48126905f) (w 0x3a4081844d0f21 0xba2470c347068a 0xc4419b4ad9865a 0x3ba59bc2e9165b)) (q (w 0x241ca84c10cd6 0x1416783970016 0xd1c1a2844d0892 0x1e5423187910c22) (w 0xffc28643978f46 0xe5e54883968cd7 0x1e8e3d184631639 0x1d342df8069082d))) (q (q (w 0x48c28682ef0c6e 0x2c4c558806307fe 0x12b4077866d0d7e 0x1b1c22684490196) (w 0x230438981890882 0x1e8c3c888df0f2a 0xe541a285ef0eca 0xd0c0058009068e)) (q (w 0x1449982cf0722 0x262f583970f5e 0xe02005c5911211 0x294558439180be) (w 0x63437b833f1626 0xe56548879502e2 0x24cc03189ef0245 0xd0c1a38b13072a)))))) (q (q (q (q (q (w 0xbbc399874c872b 0x1e640028343072a 0x78417343958012 0x23d447089b2872f) (w 0x66c1668b210e26 0x1e843988b590a42 0x243cc83490686 0x141ca876505da)) (q (w 0xe560c181268013 0xcda35fc0551431 0x1bde18886c7850a 0x4aa3d1c8390671) (w 0x62409148e182e2 0x2ac623189b69267 0x1a4a589c68f03b1 0x2aa2360c4170d82))) (q (q (w 0x2aa6319839b0832 0xc2240cc81905b5 0x8fc47a8b1d864e 0x542590c2a70542) (w 0x224a5acc4a10106 0x2acc16d8313017e 0x9d41b0489385ae 0x77414f822084eb)) (q (w 0xeec236839896c3 0x151e2d3854696c7 0x2d9618e831f0cdd 0x2d9e06780d50c9d) (w 0x4f25b4c48f11f1 0xc0c11f4b6b860e 0x1fa400a8aa096db 0x1d3e3a782c49543)))) (q (q (q (w 0x21d25b5cb6b02cd 0x11a409348758bf6 0x11241c184ee96df 0x2dc6218848f11f2) (w 0xac415a802f0c85 0x190e21d82c50592 0x2dce081846308b1 0x12aa5bac54f0f2d)) (q (w 0x182c1dd8a47048e 0x27fc0d644ab8c1a 0x1a6c325868501da 0x91c3074b778d3e) (w 0xa041fd85b896f3 0x2df65bc82c296f7 0x3b416d804d0899 0x63c0c982c296ff))) (q (q (w 0x2e06218899e8327 0x14ca5c1c363089d 0x262c4034b8586d2 0x262e240887c900f) (w 0x63c2f78b010e71 0x444425418f832a 0x1ce608782e6832b 0xb82425c49d159d)) (q (w 0x112a5c3c1db0652 0x2e25c4c62d095a 0x189a5c5c425031a 0x103c2e34b8d8b4e) (w 0x2e46247881c971f 0x2d2a5c9c5850c15 0x18cc3144b9585ea 0x2e662c889f6972f))))) (q (q (q (q (w 0x15045cdc3f31229 0x3fc0388122973b 0x2e8607d8396973f 0x63e0c781930e55) (w 0x2b0a0c9c5910b85 0xc444af472b8b4e 0x2e9623385f89747 0x144248ec29d1239)) (q (w 0x15443954ba787d6 0x78417782e68e57 0x634212850e9753 0x1ade1a486b69757) (w 0x1aca358c3490d61 0xd2428a46b38692 0x14561e88b508693 0x2d625a8c55316c1))) (q (q (w 0x15ac5b14b598316 0x2d8e1778b9e96c3 0x2b82513c499144d 0xe9c5544b9f802e) (w 0xf8625d83e09553 0x10b6217839b0859 0x299a217c3b30ca1 0x100c1f046518932)) (q (w 0x120c246839887c3 0x227e289889e94cf 0x2ca25d6c431112d 0x73c16d4b298c66) (w 0x11045b38a66975f 0x14c25d8c18f112e 0x98412f889b9136 0x2ed61b4852e9767)))) (q (q (q (w 0x2eaa528c7d514a1 0x87a5dbc4cd08c6 0x1b425dcc07103be 0x39a5ddc10101ee) (w 0x1302073c017001e 0x1fbc5dec69d0d86 0x5ec09e4bbf8f5e 0xb6a0b7c16d02de)) (q (w 0x10f25e0c0eb0572 0x35a474c49911d2 0x2f0e0c7863d0cb6 0xe325e2c2f516dd) (w 0x2f1e1b288a707b2 0x6ba5e4c243035d 0x38c56f4bcb8d02 0x3dc06d812695bf))) (q (q (w 0x2f3e2d98542979b 0x1ba25e8c5b30c59 0x25225e9c0f901e6 0x142a4a4c5490aea) (w 0x123c2774ba7974e 0x3ac0768bc297ab 0x2f66266845e97af 0x2f6e20f84a10a19)) (q (w 0x11be237847309dd 0x11ce12e82670b8d 0x54c13e825516d9 0x9560b4826902a2) (w 0xb6416b804901e1 0x16c02f845884fb 0x14402a845896db 0x2f7e083845a97bb))))))))) (q (q (q (q (q (q (q (q (w 0x186a5f0c18502cd 0x12ec3374815902a 0x525f1c18f0972 0x23925f2c4210836) (w 0x63c49b48e5831e 0x1d9e0c78766926f 0x3231ec18f0c79 0x63c320400d831e)) (q (w 0x22460c788908c83 0x1912327c18f0c9d 0x63c3254645831e 0x1a7e0c7869e8c97) (w 0x1a6a350c18f0d41 0x63c324469b831e 0x1a5e0c786968c93 0x2142115c18f0455))) (q (q (w 0x63c3374851831e 0x75e0c781d68cdf 0x224a537c18f14dd 0x63c5b24893831e) (w 0x190e0c7864296cb 0x12aa3a7c18f0e9d 0x63c5b344ab831e 0x63e0c78b7696cf)) (q (w 0x2dde2aa855b0fa1 0x1eb25f3c0790de9 0x1a7a5f4c0d901be 0xdb42994beb8c96) (w 0x7842a7854097db 0x1ed40d1875097df 0x2fce5b3839897e3 0x1a222dec5bd0ba9)))) (q (q (q (w 0x4aa5fac1ad0c96 0x12d42784bf780f2 0x1eb4038812a97f3 0x1ba23c9cb0f0f26) (w 0x1f2400f80150036 0x2ff6327839897f7 0xce419f831314dd 0x30061b2838897ff)) (q (w 0x179418a84ab0585 0x14c2255c5e30bba 0x116a601c2db0bca 0x16043374c058212) (w 0x183430785ff0bfa 0x88401a821a980f 0x96412b81569813 0x26ce17689b29817))) (q (q (w 0x2f760808bdd0249 0xb0c162802b17e9 0x18641ec85c297eb 0xd942244c0d8b32) (w 0x2d9c3594c0f8976 0x20fa608c36906d6 0x8ac53d483f8c82 0x304e0d382c294f7)) (q (w 0x30560f1837b0a89 0x224260bc0bf1785 0xd5427a843f0802 0x12bc35a4c1986a2) (w 0x9842d04c1b8966 0x307e0698924983b 0xd445fe4c21893a 0x10f406880cd1847))))) (q (q (q (q (w 0xdac1b28431111e 0x309e0e28986984b 0x1522614c1e10a91 0x40c5d44c2b838a) (w 0x30b602a89149753 0x1502617c5270fa9 0x68c1004c318a96 0x150402f853e9867)) (q (w 0x25a42a44c358aea 0x1c8261bc57503ce 0x32c0708c39911e 0x4ac063812c9877) (w 0x3d407f86aa818f 0x30fe0e7889c987b 0x204a620c4630f91 0x128c0ab4c438bf6))) (q (q (w 0x311e1718788988b 0x19ba542ca850a69 0x73c0ff4c498afe 0x31360d182c89897) (w 0x2442627c5750a7d 0x37c0914c5181d2 0x30f661e82e498a7 0x1aaa62ac0ff1229)) (q (w 0x5ba62bc0db01c6 0x316600b805d00b2 0x5c02d805702dd 0x38406d813c98b7) (w 0x25d602d897498bb 0x1f2431a84250ba1 0x317e2b9857515e6 0x120428484cf1229)))) (q (q (q (w 0x10941d3818d0c1a 0x8e411982ad0556 0xe9c4934c618bf6 0x18cc63087f0924f) (w 0xab42b984250ba2 0x8e461a82330556 0x40c0954c618aea 0x319623187ba98c7)) (q (w 0x313c6308c35124e 0xd3c1a98c2e98c3 0xe240cd8c2f8ae6 0x18e42e883ff03f6) (w 0x31843ad82850ae6 0x8cc15582ad18be 0x150411c81c506c6 0x11444844c5f8aea))) (q (q (w 0x319e1d38575122a 0x317a485c5751215 0x150461a81e918ce 0x249a62fc2390aea) (w 0x3641a64927986a 0x319e0c3812501be 0x319c3908175067d 0x1eec0ff80630206)) (q (w 0x30d40e281e9124e 0x1f246278c5f0a82 0xa143a0857518c2 0x8e411982ab0eb6) (w 0x313e142833e924f 0x5d43e484cf1755 0x249c2e782ab189e 0x2eae11c8233055a)))))) (q (q (q (q (q (w 0x201c1768c330ee5 0x2eac3908c6700c6 0x1d6c14287410206 0xab42a587d50556) (w 0xdec49382390466 0x10044488b5e900f 0xe2403280670812 0x118c3e483530716)) (q (w 0x1e842b48363100e 0x249c2a587d50eb6 0x201e11c8233055a 0x1dcc1768b2d05c9) (w 0xa1408181fb0346 0x201c2a481c50faa 0x8cc156854b0aea 0x201e3ad89270472))) (q (q (w 0x113262fc8dd0fa9 0xf645fe4c61907e 0xe2405f83b308da 0x110421e8449089a) (w 0x1e842b4843106a6 0x10462f806718d3 0x1d6c1d38363122a 0x291a62fc7bb0faa)) (q (w 0x12745248bc30186 0x10c41a98441087a 0x7fc01381a300ca 0x317c2a481c503f6) (w 0x1e842ba88070f76 0x152c3ea875b050a 0x8e411982ad124e 0x122c24d86b4900f)))) (q (q (q (w 0x1e842b486451786 0x252418c87f098bf 0x3ac15c81c505b2 0x8f43a082331782) (w 0x31ac3998c5e98d7 0x31a4220843d06ca 0x19c03283530862 0x2eac2488c4098bf)) (q (w 0x118c24787c89757 0x1c840c380e1024a 0x8e411982ab1756 0x31ae18886269883) (w 0x179c44082d70fe2 0x68c3b98c41112e 0x7140f481fb00b6 0x18c62f87bb0a92))) (q (q (w 0x1e242e782850aea 0x249c2a587d5100e 0x1d6c11c8233055a 0x317c61581fe98bf) (w 0x317e3ad82850aea 0x22fc15c8b151535 0x2eac6208bc3182e 0x173c3d08441087a)) (q (w 0x19c63487bb00c6 0x1d6c1a9838b00ca 0x317c1b188070f12 0x8cc156854b0faa) (w 0x2c563b989270472 0x1f244408bb70fe1 0x2244290840103ea 0x1e842b485e70bc6))))) (q (q (q (q (w 0x7d6033806506a6 0x1eec0fa87331629 0x194033842f18d2 0x317c1b1838b0712) (w 0x1e242e782ab06a6 0x249c2a587d5100e 0x1d6c11c8233055a 0x201e61a891483eb)) (q (w 0xc44493c2850679 0x25ce2ba8972962b 0x18b25d5c0e10e41 0x30d61428575165a) (w 0xa1461a8b5d0fe1 0xc6431687f0986b 0x2452620c5750622 0x43c3c44c5f88c2))) (q (q (w 0x25cc1098397186a 0x31a60fa8c350f12 0x84c6348c371229 0x1e240f089730a92) (w 0x7d41d38575186a 0xd8c25688a6986b 0x31a61bd87bb186a 0x1fc2636c28516b9)) (q (w 0x31be61a8c6d09c2 0x1e244b982130a75 0x31a448a845118de 0x30d40fa83a7117e) (w 0x14ee2ba8c2888a3 0x8cc4a48c6d0fe1 0x14ec3c4823d0e82 0x82429f497383ea)))) (q (q (q (w 0x11440fa857512e6 0x204c2ee8bb483eb 0x3ec17044518b26 0x13ac603497385de) (w 0x17a41b784750982 0x191421b844d0896 0x144c3d082db03aa 0x15a434b86c30d36)) (q (w 0x3b416a8892976b 0xc4c0d381a9176a 0xcdc19f82c3058a 0x2acc14287a10ad2) (w 0x2ed60fa87df0562 0x83c16182b1188d 0x1fc1a54c298336 0x1204390815704a6))) (q (q (w 0x218447c8c210196 0x30a4293834f061e 0xcdc19f831102e2 0x15cc1d0823d0466) (w 0x18da61ac2bf050a 0x14441548c47899a 0x118c12980af0a12 0x32c39087c902ae)) (q (w 0x21946108b690902 0x149c1a7830f11f2 0xcfc18881711852 0x15cc11e8233066e) (w 0x30d43dd82bf050a 0x2adc1c44c298be2 0x27dc3f84ab786ce 0x1e24634c319186b))))))) (q (q (q (q (q (q (w 0x31be188857512e6 0x31c62ba84cd0c59 0x31be1428c6f066d 0xc64639c9730f11) (w 0x13543164c758622 0x31d45da8c7298ef 0x31bc3dd86c70622 0x1aaa5dacc290faa)) (q (w 0x87c07c80f3036e 0x1c0c0708079172a 0xcfc0ba81770e42 0x13543e4828505ea) (w 0x2ed43b985750c5a 0xb8a614c285165a 0x1bdc5ae878905d6 0x1dcc1428c290fe2))) (q (q (w 0x17bc3ea4bb5976a 0x31be22382dc9853 0x31a62ba831118d1 0x384639c0fd0245) (w 0x2cb43134c7585ea 0x30a263cc2850aea 0x32c4aa48039006 0x5c44018773124a)) (q (w 0x87c0cd840f1412 0xabc24782f900f2 0x8cc63c862f0fd2 0x200e5da87ed0472) (w 0x200c3e486311175 0x200e5da87ed0aea 0x1f524aac593171d 0x3ec1734c7b8bd6)))) (q (q (q (w 0x1e2263fc2f918fb 0x1fb463f8c8198da 0x200e40187f1176a 0x1eea5dac5ed0ee5) (w 0x7d43ef846515ea 0xb1c2f7877295eb 0x1f540cd80bf018a 0x19c1a98c2f0c8a)) (q (w 0x105c1c6838900ca 0x12e435a869d0d7a 0x2444607844911d2 0x1e842b483690862) (w 0x31940fa87df0bf6 0x2cfc5934c658f92 0x7d41d384cf164f 0x1dcc0d082c298ff))) (q (q (w 0xb841768a29107e 0x1e242f385e3086e 0x113c49c84490622 0x7d43ef87a10ffa) (w 0x12b44c585089907 0x60415684251906 0x8e411982ab0eb6 0x179c0e788809907)) (q (w 0x3a407d899f0f12 0x31fc3dd83691906 0x1f2463281f50fbe 0xaac04f82ad0b7e) (w 0x200c3ad82390466 0x73c17e888098cb 0x320e1a9889e85fb 0x2cde14280fd166d))))) (q (q (q (q (w 0xae4642c6411089 0xb74440806500ce 0x1e240e783191896 0x1d6c3d08445166e) (w 0xa1440181f50fbe 0x1dcc0d08200966f 0x1e8441f82ed00ce 0x1e2418882e10f12)) (q (w 0x10dc40280e91452 0x1fe422782fd0bc6 0x2cdc3dd84b506d2 0x7d43ef828518ca) (w 0xba221bc8030eb6 0x10dc3f8832d01f6 0x19041b48844889f 0xb5c2f282b90a66))) (q (q (w 0x1f7c3d0831105ba 0x25ba402c78903ea 0x13843dd484586d2 0x201431684ad108a) (w 0x73c0ff806500ce 0xa142ba844f0f12 0x1fc40fa87df0eb6 0x13ba21bc803086e)) (q (w 0x15d4313444f895a 0x20160ba8baa9007 0x1aaa4b7c0d90d55 0x2cde0638ae7161e) (w 0x2eae06c80f31695 0x1c8459b85f70c75 0x2cde273817102ea 0x15d431684ad1161)))) (q (q (q (w 0x2cdc49383110fd2 0xabc15682150426 0x31e42e782330472 0x1a1434d4215886e) (w 0x17f42448608855f 0x22c62ba8c76886f 0x22c2493cc510245 0x1f2414283370622)) (q (w 0xcb44af4215842a 0x15d41888b449163 0x2cde087845e92bf 0x492632c1710679) (w 0xba2569c45d15a6 0x20fa37bc0fb0dee 0x1bdc6404c79819e 0x241210ac2150fe2))) (q (q (w 0x73c18c82fd18de 0x25d408181ee8def 0x81c0f64c6f8256 0x133c22b4c8180a6) (w 0x322635086e4990f 0x322e10482030a4d 0xdc29385cf0a21 0x10940cd818d024a)) (q (w 0x322c3ad82ab03f6 0x3c02d80570696 0xa142b983a10466 0x7d410a8c81038a) (w 0x12040ab40378472 0xcfc306872102e2 0xd2c01e85fb10da 0x30a46458253061e)))))) (q (q (q (q (q (w 0x1f5401b81ed0552 0xe8411e82390466 0x7d410a82850ae6 0x273c63f87ba806f) (w 0x7140fa87df006e 0x25c421e4037842a 0x24f41a784ad0c6e 0x17742f183ff1916)) (q (w 0x259429885c70faa 0xdc3f482ad0b26 0xa142b982390466 0x1f7c2f88215038a) (w 0x1eea01bc61103ea 0x1b1a01ec46306d2 0x14d421884490c2e 0xdc231803d0f76))) (q (q (w 0x7d43ef8215038a 0x18cc4af86c6806f 0x8e411981f1055a 0x18b2129c0370fe2) (w 0xc444af812d09ee 0xcfc19b80cb02e2 0xa142ba84310882 0xdc3f882391902)) (q (w 0x322c1a7820503ea 0x15cc10a82530eb6 0xcdc1888c7084a7 0x1fc414282530f76) (w 0x7ba129c7d5006e 0x1eec2668b6d16e6 0x27341b1803d06d2 0x8540e2823904a6)))) (q (q (q (w 0xdc3f881f50fbe 0x21f43f840378f92 0xc444018253891e 0x82415685cf0d8e) (w 0xdc10a82390466 0x1b1e0cd82c28b9f 0x18345b485e1185e 0x173c2f78773091e)) (q (w 0x165c33745cf806e 0x19540bb806a9007 0x1024320833f071e 0x2ec40d48891086a) (w 0x7c41a9836d0a42 0x144c14287a10ad2 0xdc4e6896507be 0x7d43ef85cf0faa))) (q (q (w 0x22943ad8215038a 0x1f5410a81c5050a 0x80c61745cf8b9e 0xdc5b482150412) (w 0x1c841768846914b 0x854640817102ea 0x16c19f823903ea 0x1dcc45281ed03d6)) (q (w 0xdc14282390b9e 0x25d201bc21503ea 0x7bc62781710be6 0x1fb40fa8239059e) (w 0x173e10a8205006e 0x17ce01b85f30fd9 0x32c35580df1871 0x1eec2f9812d018e))))) (q (q (q (q (w 0x77c11c81f51902 0x85410285cf0f12 0x119463745f382e2 0x7d464081710be6) (w 0x81401b87ed0472 0x214c48d45f3842a 0x173c3c485f3050a 0x1e2407d80370fda)) (q (w 0x30bc21e45cf8b9e 0x1f243dd848f0862 0x173c2fc846708ca 0x81410480370fda) (w 0x1f52101c2150406 0x7d43ef85571906 0xab43ad80370fda 0x81610182390466))) (q (q (w 0x1fc43e48af515cd 0x7b4155862f0c6a 0x7ac11982ad05e6 0x7d410a82390406) (w 0x2eb2104c0370fda 0x17ce3ea85cf891e 0x11942f587c90f76 0x8242e885f9084a)) (q (w 0x15cc2ba820505e6 0x7ac11982ad0556 0x7d410a82390406 0x1fb45da80370fda) (w 0x15d445d4037806e 0x7d62fd860a83d7 0x1f5445482f90eb5 0x1fa42f685eb0ee6)))) (q (q (q (w 0x15cc2ba80370ba6 0x8162478ada8407 0x1f22104c35310c1 0x1f542fc820508ce) (w 0xdc2e987e90bd6 0x80e10185730aea 0x1fa42f58adb0fa9 0x94c101848f0c5e)) (q (w 0x18c450687f0842b 0x8543e486350fd2 0x310a101cc7b0406 0x227c3ad42158622) (w 0x80c3f4855d06a6 0x12d427742ab8fbe 0x10f2423c40f0fdb 0xd4c28e48a58862))) (q (q (w 0x15543ef88bb8a26 0x1fa42ad87d50af2 0x19ba48dc2030aba 0x246c3ad495f8bfa) (w 0x17b415587729237 0x1fa42ab87d50aa2 0x22a45da42038406 0x17ac48d82030faa)) (q (w 0xaae02c83808407 0x110248dc45902da 0x123c567496586a6 0x1484560851c92e3) (w 0x2bd604786aa9583 0x13a424289370c31 0xacc16144858bf6 0x2ec615b82d689d3)))))))) (q (q (q (q (q (q (q (w 0x27da5dac3110c59 0x28f43254c2f8aea 0x2a062448a809873 0x2fc5f54c4f86a6) (w 0x192436a4c6f8056 0x9142c28a1318e3 0x21f4305833f0776 0x31ee52285fb0ad2)) (q (w 0xcfa63fc64b14dd 0x1aec20b4c8194de 0x6941ad85208d77 0x323632086a29917) (w 0x1912647c31514bd 0x1722648c69b039a 0xa5419b4c93852a 0x31de1968c76992b))) (q (q (w 0x182264bc1cf0fbd 0x182a64cc5fd08da 0xbac1724c9b8bfe 0x31de2ba8c7685d7) (w 0x14ec170805d1229 0x1fc264ec3a703c2 0xd4c5024c7798ee 0x327e6148a058a26)) (q (w 0x1f7a650c291066d 0x4bc1804ca3932e 0x12d448587f0994b 0x14ee29d87de9217) (w 0xce2653c6970d19 0x12b46204ca98622 0x329e65381909957 0x32b618d83150d3d)))) (q (q (q (w 0xb924bbc9771025 0x28343ea4caf85da 0xbb441c4cb18bde 0x32be07d8cae9967) (w 0x7fc474888b1839 0x315c0e2812300c6 0x14a461b843105ce 0x30de17687a10ad2)) (q (w 0x59c09180e10279 0x7b400b805700a6 0xb9c1d5823d0472 0x3ec176875b186e) (w 0x273461440578306 0xda4173813d838a 0xbb402b83970fbe 0x12b42fd861b1962))) (q (q (w 0x32cc3fe84b90976 0x20dc3dd405781f6 0xcda02bc057139b 0x23262fd861b1192) (w 0x7fc07680270c89 0x99c16e8bc103f6 0x1a7436f85a1183a 0x30a63d085690d6a)) (q (w 0x30a461bc43111d1 0x17ec30d83e30dee 0xc6449c88c90972 0x272464c0570f12) (w 0x8e45ca812300e2 0x5a462e82f5074e 0x8f419883ab1142 0x6dc10c4c298472))))) (q (q (q (q (w 0xb7435581c500ee 0x30a407480f301f2 0x60c464875b05ea 0x12b418c8611006e) (w 0x232602b87891272 0x15c3c489411271 0x15e46487bb08c6 0x55a464c6031025)) (q (w 0x12241cc408b8116 0x2f8c35086190b32 0x15a419b831b062a 0x2f8a614c5fb0f42) (w 0x170430c861b062a 0x15a44638c290512 0x182c43e83bb0f42 0x6746564c298bf6))) (q (q (w 0xa4c03483370402 0x2e2c03f8af498bb 0x1a940988c5d0e06 0x1c84607815302ae) (w 0x47446084310912 0xdc3d085690242 0x182c43e83bb0902 0x15c3b981830bf6)) (q (w 0x2e2e610872095eb 0x29940ff4cb181b2 0x158a659c3370622 0x31ec28b89191856) (w 0x142425687fd0666 0x1c0c21289150baa 0x4940318cb30526 0xe9c2ba86ab1962)))) (q (q (q (w 0x21f424080370ae6 0x1dcc0c180fb088a 0x1d6c3f4820300ae 0xb240ce87668ac7) (w 0x22a48cc7a10ad2 0x50c092872100da 0xcdc18d89190196 0x12041d08233067e)) (q (w 0x1b4092408b8082 0xa4c3b387030196 0x104045828b1426 0x17ec3d085690ac6) (w 0x1dcc0c180fb10fa 0xbbc3ad8af500ae 0xc45c5408b8fd2 0xbbc3ad8af50116))) (q (q (w 0x60c07d887d0902 0xc63f480570ee6 0x31740bc8a451901 0x303c1cc86a50cfe) (w 0x15a421889d30912 0x182c43e83bb0f42 0x1f2402b87730bf6 0x7145c2408b8eb6)) (q (w 0x12ac64e89730fbe 0x11142b483110636 0x29c05083e68287 0xcdc13085a102f2) (w 0x1b8c0a1861b0672 0x303c1cc86a50cfe 0x15a421889d30912 0x182c43e83bb0f42)))))) (q (q (q (q (q (w 0x1dcc61480310bf6 0x15c119823d061e 0x1f244e6808b0f92 0x2d840248b668063) (w 0x1e7c16c861b07c6 0xac418c88ad1272 0x182c43e80310f12 0x15c3b987a10bf6)) (q (w 0xf7c1cc40318f92 0xd8c01e853a80af 0x2860e285348117 0x10944ab40a785c2) (w 0xa4c3f487030c66 0x14c0ff81ed052a 0xdc2b9823900c6 0x2a6a0a1c75b038a))) (q (q (w 0x1f7a1f3c50509f2 0x50c0458397027a 0x22e17682e70246 0x24543ef82df1291) (w 0x3a407f899f1712 0x8cc61d83e70116 0xe9c11e87410aea 0x22e21884450fe2)) (q (w 0x4f63f48c9f0fbd 0x1fa414a8c41066d 0x1d6c3c4863309ee 0x18cc2eb42df83d6) (w 0x1ea41c787e907fe 0x1c0c2f787d506a6 0x15cc2ba806300f2 0x71416e43e7806e)))) (q (q (q (w 0x1f7c2568c411292 0x3a41b1803d0ffe 0xbd41f38123124e 0x1e2461d818305be) (w 0x8f43a082330116 0x30b44a4403d8fe2 0x8cc0f58633027a 0x11141d3823d0e82)) (q (w 0x22e61d882d0286 0x204416e8549192d 0x1d6c2ba862d0622 0x2444256836301d2) (w 0x3a401887f10ffe 0xf443587890116 0x22e3e480310fe2 0x22c17a83e70259))) (q (q (w 0x1f2401e8c3b0306 0x5e201ec0310fe2 0xcdc19c87e90532 0x18b431283110c66) (w 0x19ec3e484d50aea 0x2dfc06780d50c8a 0x31dc3c482b10f3e 0xc43f887a113a6)) (q (w 0x1f24218803d0ee6 0x22e2318854807b 0xc43f8803d0f76 0x3845e240318f92) (w 0x4f61a98732807b 0x1c0a0a1c2530061 0x7ae0b88181129e 0x24f416fc5dd0a61))))) (q (q (q (q (w 0x3ac42843e78b26 0x13e6034838c8957 0x2dc229dc8070a7d 0x25622b1c0311216) (w 0x1dc62947c985de 0x20b60ba84f4900f 0x71416a8b831291 0x1d0611e87410466)) (q (w 0x1dcc01885ef0be5 0x1a6c255818e8be7 0x68c0ce8313062e 0x15a416183370342) (w 0x158c3c482b10f42 0x3b432244ab8be6 0x1a6a40ccbc11032 0x7cc40c889d0626))) (q (q (w 0x12ac0d0819d050e 0xac43d085690586 0x1d6c2f985630f12 0xcdc0f9889c8957) (w 0xac41618c4110a3 0x1e243ad84ab095a 0x328a255c5f30ac6 0x1e240a182d50e82)) (q (w 0x91c4f041438ac6 0x50c40c869b0522 0x1e842b48313062e 0xc416282c30056) (w 0x17cc2b187890562 0x15ec1ab83bc8287 0x181435a8a67080e 0x144c21885e90ff6)))) (q (q (q (w 0x196434f819100fa 0x193c32586450d1a 0x3ac5fa86410c7a 0xa64144817501da) (w 0xce444e82d90522 0x1e842b48143066e 0xb0c01584ab03e2 0x1e241588031058a)) (q (w 0x14ea03ec5f30ac6 0x50e1d385750aa6 0x1a8c12181770535 0xb5432083370672) (w 0x21140ea899701d6 0x1fa40a187df1566 0xb14161802b00fa 0x1e2415884450f42))) (q (q (w 0x12ac0f885f30ac6 0x13b42e4407d8062 0x50e1488247067e 0x158c3c48cab00f9) (w 0x101e2bd8a24877b 0x3ac3228bf51836 0xce416c84eb01da 0x15a43f48143077a)) (q (w 0x1f425581f10f42 0xc416282c30056 0x17cc2b187890562 0x1a1460381ac8287) (w 0x15a4337869b0926 0xcfa1dec0310f42 0xef41218b7d09d6 0xc41588313062e))))))) (q (q (q (q (q (q (w 0x3ac646829a877b 0x974121817701da 0xcdc19c889d05b2 0xac0a185bf077a) (w 0xac43d082c50586 0x7c42f985630f12 0x1f425784b30956 0x9ac298407d8062)) (q (w 0x374355414384c6 0x1c84381805300e6 0x5d40bb88050246 0xc4419c803102e2) (w 0x37617682e505ce 0xa6e03e87bb0206 0x1acc2f4846f0731 0x164c2cc86130776))) (q (q (w 0x103c5c784ef0b92 0x1e842b482c30346 0x19432243bd8062 0x32cc0e281fb0342) (w 0x1a6c1de82b505d2 0x40c3d085690d42 0xa54188807d0f76 0xc6c14d87731472)) (q (w 0x11be53281fa877b 0x11bc0ce83bd1869 0x1eec0818575052a 0xa6c3b9831100fa) (w 0x124e17782e4877b 0x1eec08183bd0eb6 0xef63f4831100fa 0x15cc2ba86390ba5)))) (q (q (q (w 0xc42738203006e 0x12ae0818a64806f 0x1e8403280cf0c89 0x7fc1998c7a89d7) (w 0x1f43dd84ab09d6 0x1a6c1de85bf0622 0xc6c14d87731472 0x7445f644eb8ad2)) (q (w 0xb143b385e50a77 0xdc2a587df09d6 0x6840d1819d0faa 0x1dcc1de87a10ad2) (w 0x1fc418d875b0536 0x203424288e4806f 0xa2c52084f109e6 0xb0c23785e10666))) (q (q (w 0x15a43f88a39006e 0x1f43dd81030f42 0xc41de85bf0622 0x27dc3ad829b0ee6) (w 0xc4403e87bb0aea 0x1f43dd81030926 0x1ff43f840378622 0x1f43dd8c2f0537)) (q (w 0xcb414d43bd806e 0x1aaa01bc037077a 0x2d2c5d580df032a 0x5d40bb87210e06) (w 0x1eec08180310672 0x257a14dc2ef00fa 0x2da4508860d06a2 0xc424787a10ad2))))) (q (q (q (q (w 0xa1c24784ef0802 0x31a401883370516 0xdc3c4807d0f76 0x22740f982c2877b) (w 0x19b2237c2b1066e 0xac242c27d001a 0x22741618049017e 0x1dcc158879f1036)) (q (w 0x1c84381807918ea 0xce40b8817502ee 0x1eec63480310f42 0xef43ad849380fa) (w 0x1f5201bc0370f12 0x23141a987e90a96 0x15242a083630716 0x15d40e281cf0fbe))) (q (q (w 0xbbc0ca43bd8062 0x1f406e87ba832b 0x10d40328bc281bb 0xd4c44b88cd0716) (w 0x17bc22f87d506c6 0x12b403e87bb0f42 0x7f2275c773006e 0x1f5403381a5077a)) (q (w 0x4fc3b985ef09d6 0x1dcc06e8789091e 0x1c82275c0310eb6 0x31a401884eb1636) (w 0x1eec3b980dd0f12 0x319409140dd80fa 0x31a41de806303ee 0x31121dec07d0f76)))) (q (q (q (w 0x27406f84eb80fe 0xe9c1d082390d56 0x5a409884e70756 0x12b418881eb02da) (w 0xba20f5c031006e 0x12b41d5823d18b6 0xc3c0f54037806e 0x8f41198311006e)) (q (w 0x37c4b741eb857e 0xe9e0bb8b4c8473 0x8e449584eb0d55 0xc427383ab0742) (w 0xcb412943a182f6 0xe9c38183a1006e 0xc43ad80dd03d6 0x7ae1c0845e806f))) (q (q (w 0x8f4119830f006d 0x22ba01bc0dd057e 0x1522119c9450bce 0xef43ef823906f6) (w 0x31a444e8c3f038a 0x1c8401b878905f6 0x15d406e82bf0466 0x80c3ad807d0f76)) (q (w 0x65411c40378062 0xa6c1888c3c81bb 0x3740bd812300ee 0xdc03e87bb05de) (w 0x374249878881bb 0x10460c40dd806e 0x15a40658c570886 0x1c0a0cac0310f42)))))) (q (q (q (q (q (w 0x13d40ca8411172a 0x1c842488175006e 0x1dca01bc03101ba 0x37439080370466) (w 0x1f43dd80fd0062 0xde06a86448063 0x1f6352819f0d3d 0x3761f183d90b8d)) (q (w 0x1ffc224804b182d 0x8020cac0090862 0x11320d2c025034a 0xdc4226420387ba) (w 0x7fc02189108467 0x10f20e8c1d106e2 0x25e211cc3571476 0x1354594423d87be))) (q (q (w 0x12ec60e8a5e84a7 0xc3e34d829b995a 0x307411c85dd0c35 0x1a721d0c6e50732) (w 0xc0436f85e50472 0x4bc52f86030b42 0x4be1d086750d42 0x2ef211cc48914f1)) (q (w 0x313c1cc412f825e 0x9740ec43a18c9e 0x7f21d3c1fd0402 0x17fc5c943ab809a) (w 0x1a6433786d5077b 0x8940ec44938912 0xe9c5e481af03fe 0x158e2e187e689d7)))) (q (q (q (w 0x13aa2b4c3b90879 0x1904325868d0d12 0x15b41a883988ae7 0x2ccc25c8319102a) (w 0x15d6218844d07ba 0x174e0fe8bc903fd 0xe622f9c5ef0ea9 0x12e425d85fb186e)) (q (w 0x69e0d382c88c0b 0x187430f847100ad 0xe202bc64b195a 0x1a3c2754613861a) (w 0x196634c86b50d02 0x19d62f482d30ba5 0x1acc340869509d5 0x21ac3c043498692))) (q (q (w 0x17a423886588d47 0x19662b980c50692 0x1acc34484710ce9 0x3ac327864b0732) (w 0xd941c283690cb2 0x12c1db80090862 0x196617682e688e3 0x11c233ac64d01dd)) (q (w 0x10c422487ff06aa 0x1ae41de869688e3 0xdbc1d3868d077b 0x97414582950926) (w 0xa4017820103fa 0xd945fe425d876e 0x11c422046ab86aa 0x11c61048431087e))))) (q (q (q (w 0x1f4a35cc29513d1 0x11c4381c7710bde 0x193c02b44718412 0xdbc0e5866e80af) (w 0xdbe589869a8397 0xf9e1f389b910d1 0x2ff2390c1e70a89 0x122e068848b0936)) (q (w 0x80224dc025149d 0x30723a0c0250056 0x1d0414a828b1912 0xf7c133848b032a) (w 0x1bdc18c861f120a 0x112402580bf0012 0x28e451b87ff0862 0x19d633a8a6e8eb7))) (w 0x20fc02580bf0e82 0x1e260e286588ee7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,67),(5,140202632208495),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(24,235),(27,14647012061239258005510),(28,4624934140076169162931527503552660),(30,614085967227468743583462563990),(43,172881056573557672137484684199246769995780),(62,17614319690372888063741565640026431525),(69,17114603735),(70,62129789771824),(80,91816603738182),(83,57430765657755213477240902),(99,972878685320405128),(110,62128782958640),(114,6936804533563372576901),(115,98966516703367),(151,46079451212599143701648411620574404800143128172198241886254891026),(156,999920078253432979),(158,6778429481),(161,56631426015279),(162,435803256654214220941869826184),(172,9445881507354093682848),(183,67103426624814250410000526),(199,1182075622925584638699248678375628351238979588),(200,10847144907794660253702),(201,131399223705680),(202,3468379727614158479364),(210,454889953395122181),(211,55528894341140),(213,10773132750418941878276),(214,10773348923201055662084),(215,10773348927599370608644),(222,828761848849604741),(224,131401304367238),(225,1026919682631049348),(229,144296839210555928168030771995941166981159),(232,463918593596530695),(235,262462330902642123870004674578),(236,10847144912193109417990),(244,819750800968704134),(245,8486502191234995634310),(246,1035923583082487942),(247,1035927981531652230),(250,1040492),(257,427889798859579414),(258,7584129121),(260,6778707988),(266,105011884204135),(277,1806001728584532012),(281,463918595878076423),(284,91),(286,69825297244231),(295,9445818464106941382829),(297,9408924968811890999441),(298,4746633559128831132592460893700244),(302,144296340810904736124302382843354784251909),(306,30239925592079),(308,999885439275024526),(313,4564057206446336809721012212007047),(314,1144046262788145329),(318,10256777048639016419346),(333,549957119701187067130858567274130766700588),(341,126457663250575),(343,1319612968828518444),(350,12027736550504854511622),(367,67627347927078),(373,855784546662424726),(382,572013782222954537),(386,103915929829531),(388,104466222637213),(391,4505289598187145591626515121654805337720864812),(413,62126567981073),(416,80273342496835),(420,2069053397503233977329353310126084),(421,13691822212),(422,896305396087570564),(431,15302492357),(432,1144046262788145326),(439,262474118076966323544475885574),(441,13503584177088541343790),(443,999917878962151559),(446,126458200178887),(447,1121523314164293758),(448,126457663250566),(456,126457663250599),(458,1013428675763421332),(459,1040432681274646678),(460,15053020595190753755202),(462,923326993851793540),(464,262473816583480273020737601540),(465,932334193106534532),(467,88859811120683203371794438),(468,986377388634980484),(469,319778115947659271),(470,119860593524899),(478,118781094325246368537755692),(481,9445818464106941358256),(496,69826572378191),(498,6936804533563641110676),(499,55617339886213690410459230),(515,62129185718349),(518,495452590638030889),(522,508960090381090833),(534,131956429430928),(535,6778658893),(539,884827),(551,122602056810576),(552,572019281995948094),(567,34088551882793),(568,423386197218631700),(569,62127776063527),(574,9999654962),(578,212945636320753039272520499204),(579,572010485097168925),(581,262471398731795987425350795270),(585,2271892349123892524186366908940332),(589,22542538678277),(594,15034196124),(597,118210252169255),(609,311992929939422362203222278210),(626,9371954918370892693659),(628,3959857188),(629,48855051561269917769169213553247305732),(636,43985163067409),(650,16108069005),(669,56631425835015),(675,9408924972660920205478),(689,1080924390957080656),(692,59929558401101),(697,16949685350642450149446969670903054340),(698,123315119501576696033107990),(706,13429734148748914294828),(710,131957301805228),(711,130307430383788),(720,13503521126143398363182),(721,13503584176538181550126),(722,936835043887792261),(732,1080995317645164718),(733,1144045712428294318),(734,5152328797761643523430703074508974),(743,6778789975),(745,88255274414892394825711620),(761,99517077422120),(762,16711663799),(770,15053115179580162498626),(777,4624934138867132626823659052572820),(798,1751936540138848260),(799,53332622442525),(800,1769950938648330244),(801,3431405182371705839622),(802,1787965337157812228),(803,139654687866980),(804,1751958533056086060),(805,1823994134176776196),(806,3318039),(807,1842008532686258180),(808,663629),(811,1153061706366836926),(812,100617462005910),(814,62129789599785),(815,3252501),(817,3318037),(818,3350805),(819,3186967),(821,9445746397716004733009),(823,262470492037476332793191841836),(824,3350807),(825,3219739),(826,262460819745354089285552324614),(830,3318049),(831,3350817),(833,3219749),(834,3252517),(835,3285285),(837,3350821),(839,3252519),(840,3285287),(842,3350823),(843,1769972931565568044),(844,14352044320389790793794),(845,1783483730447679532),(846,14499618272979467206722),(847,1819512527466643500),(848,1842030525603495980),(849,1148541062429278262),(850,14942340130748496445506),(853,2150158273491089234898790004178950),(855,3252551),(856,218259904036963),(857,224307217989731),(858,14610298737421724516418),(859,222108194734179),(860,7584178217),(861,2271892347914856037619194541916176),(863,972895729294057607),(864,89162411699641512257749008),(867,11073396786),(868,80273342496875),(870,756685010740740136),(871,1026900988382969956),(872,1143994578694602878),(873,1080944183911415920),(875,963850593599782998),(880,819735405523927094),(883,1035908187637710950),(884,1008886589873487968),(885,810728206269186100),(887,657604719426961424),(891,572013783363805225),(892,486444288650321940),(897,7181467700),(906,55529901039652),(912,1044962120432017543),(917,140204444623079),(921,55529901039657),(924,118209849516198),(928,26391030702085),(935,262463237560086321246666539012),(941,314465183166733774727600742421),(947,262463237560086321248075939846),(953,17613711158657611187063172404420427782),(957,72845344589573134576918664),(958,1117012568181407864),(964,100617461874727),(969,5030572427419925521217902966095992),(971,1044962120432017577),(973,77380144857964065217847501),(974,118209647952019),(975,3691421716),(977,101167351906336),(978,62129185357841),(980,7584129041),(982,1116972980930379896),(984,1035926876180766772),(996,17114259625),(1014,572010485164728400),(1020,56631157776466),(1021,463924093772251215),(1022,8523595838),(1023,6308945942),(1024,7248511044),(1025,18777597050402363529304283675741339692),(1027,6789163015433608151173),(1028,113260906021007),(1029,1148536666665377990),(1031,1416241616446957777358985134688689933623803908),(1032,105014636109975),(1033,572024230469492798),(1034,572017629976780822),(1035,1013432525396541492),(1037,34088551882774),(1038,6174728212),(1039,14899937495),(1040,1121523314164293729),(1041,1013428675763421320),(1042,60480052568134),(1043,77077913186856835860447374),(1044,12950091770787864870978),(1045,101712879058984),(1046,53332488618013),(1047,972878686863917191),(1048,1148519072331514006),(1049,6778290196),(1050,140200082071702),(1051,1843415),(1052,101167351906367),(1053,6863004042621361627236),(1054,69827176415287),(1055,2435213424755130548228),(1056,855770251199168654),(1057,833251701023899676),(1059,572019281593335895),(1060,30240126828564),(1061,827421),(1062,7010591510957722353799),(1063,59848580340445931772117127),(1064,279253417023840293),(1065,12818186272),(1066,17114530007),(1067,3252503),(1068,101708449873960),(1069,631422266450292380783674204296),(1070,101716167950390),(1071,9408893424920318804130),(1072,5839028244),(1073,69825297342526),(1074,4563836948),(1075,1153061707440652496),(1077,17114259637),(1078,999453),(1079,10134519894),(1080,101166009729078),(1081,69822679662614),(1082,8523620381),(1083,7584096288),(1084,3691421732),(1085,55529028624425),(1086,1040476),(1087,136901613240372),(1088,69822679760934),(1089,8855473082259450224692),(1090,55528894382121),(1091,7969822190145429897349),(1092,628941247698974383220416757902),(1093,13540387581146570522690),(1094,2271904730338006202848682145497134),(1095,5838708756),(1096,32039596730626465721270276),(1097,17614360195764021198591594200123359236),(1098,8302007711854417330324),(1099,6778749010),(1100,6778789970),(1101,495452588020785190),(1102,34088551882790),(1103,463926291520200745),(1104,76774980719648480066453646),(1105,6778650694),(1106,6174728260),(1107,6308945990),(1108,62129185398825),(1109,8523710556),(1110,69822679785510),(1112,140754602959031),(1113,1040481),(1114,140754603065559),(1115,1080989267109191734),(1116,62128917282845),(1117,7248601189),(1118,633898146676450631113330262220),(1119,14966907031),(1120,5838905373),(1121,8892267485169968095374),(1123,8188207149),(1124,572019281995743291),(1125,1941626),(1127,136901278072884),(1128,999521),(1129,136903559774294),(1130,495452589698629654),(1131,50581091942420),(1132,633898146676450631113330000044),(1133,8191210155471317213334),(1134,6778568712),(1135,69825498636358),(1136,972878684649226273),(1137,125356405727284),(1139,125356539945014),(1140,8187953229),(1141,810727104274112564),(1142,131404458352762),(1143,8254824468),(1144,7248510996),(1145,67627213692996),(1146,8633927506343123763357),(1147,753747),(1148,753732),(1149,140202498285725),(1150,70730462401132714161053846),(1151,122060287959063),(1152,62127104729096),(1153,66497856775238581375606917),(1154,572008833883758630),(1155,53331817504836),(1156,140203706269879),(1158,6510329888),(1159,13221199954),(1160,5839044630),(1161,819740900598718518),(1162,117661570228358),(1163,30240126844950),(1165,569519521424225365397653946518),(1166,7674633757517434462344),(1167,117661570228391),(1168,62870636653085369849487502),(1169,753715),(1170,6174449684),(1172,72845455256526777146785932),(1173,86321730322579),(1174,140203706269883),(1175,136905304703076),(1176,594278926303732229409510375560),(1177,8301863581822464721032),(1178,53332152852509),(1179,314470321470415540720478142508),(1180,8523595831),(1181,69825498636343),(1182,572024230469492830),(1183,91817744195637),(1184,14497275999),(1185,5503164436),(1186,3557179421),(1187,66497856833787026402869393),(1189,9194569798),(1190,1013430327178879174),(1191,2751725585),(1192,828750302298693641),(1193,62128917299292),(1194,572019281996030000),(1196,17114267831),(1197,1144046262788087982),(1198,83018967040070),(1200,53332488224785),(1201,17114800343),(1202,6778667028),(1203,1040413),(1204,109413756493959),(1205,139653278580805),(1206,824251100920053800),(1208,827489),(1209,104465886945446),(1210,972878685790273671),(1211,4685981961960171290686),(1212,8523726942),(1213,77380144799411771631329440),(1214,9445746394417134698656),(1215,77380144799408473029337248),(1216,77379554463061318959366301),(1217,77379554476576516559077533),(1218,8188207205),(1219,130857387212871),(1220,62129185521700),(1221,1810559),(1222,972878685320429701),(1223,9187564043226247266488),(1224,62126970511368),(1225,62126970707985),(1226,6778667037),(1228,846777897163235461),(1229,1148550411634270377),(1230,1080981565830127687),(1231,56630687973398),(1232,127558852092039),(1233,8191210148874247389319),(1234,74962256325247207124304038),(1235,9408852906269715513494),(1236,43985028849681),(1237,828762946817564807),(1238,1040432681274491015),(1239,8191210148874247389329),(1240,884765),(1241,100617462079638),(1242,572019281995628561),(1243,1148541614534877334),(1245,572019282331623472),(1246,140202632265839),(1247,140202631618623),(1248,131951059410985),(1249,67102393580122877321281686),(1250,8191183131675536392342),(1251,62129655119889),(1252,77077654905422054251839638),(1253,72846082459336082153635976),(1255,56631627538470),(1256,1080961229026295973),(1257,5503361053),(1258,972878686864015508),(1259,8523726910),(1260,140754602934335),(1261,633902378027499746207540281506),(1262,77380661348778229326250146),(1263,69825297080375),(1265,7583637536),(1266,62128917086216),(1267,495452590436704297),(1268,7584178224),(1269,118207835963539),(1270,34088551628819),(1271,9999892548),(1272,6510305348),(1273,463924642386993193),(1274,140754602877118),(1276,8191210140627239051399),(1277,62870636594536924620849285),(1278,69822679752751),(1279,247725470047715335),(1280,53199119357155448965890183),(1281,508966137896763471),(1282,7584145509),(1283,67103352923392055109140628),(1284,6510215200),(1285,107),(1286,8523751525),(1287,876636),(1288,753723),(1289,69827176046639),(1290,753731),(1291,69825296998447),(1292,118761685827767),(1293,7248584796),(1294,13355319304),(1295,140754602934455),(1296,7181475876),(1297,30239858483222),(1299,827469),(1300,56631425687559),(1301,56631627227183),(1302,59380540940324),(1303,56631426277455),(1304,140754602877111),(1305,77380661380308928101482672),(1306,59380540940356),(1307,8523702366),(1308,8523595835),(1310,56631627014151),(1311,55529900974121),(1313,8188108845),(1314,8523309088),(1315,4021845122763840700453),(1316,7248584772),(1317,1004420926618452022),(1318,1769964133459124242),(1320,1026940575633997924),(1321,123314455468331288261861442),(1322,6174416941),(1323,9408956497308086419646),(1324,1148550411634589886),(1325,118210252169382),(1326,7181475908),(1328,1153061708514443471),(1329,8892262985418631422092),(1331,15053020599040051101762),(1332,2271899778577775274351287710793772),(1333,15053047628335000698926),(1334,9445818460806795624557),(1335,1819512527466668073),(1336,69822209974304),(1337,1085495069048758447),(1338,981902380337037398),(1339,11732696716321784971296),(1340,753755),(1341,38085074311363111413989420),(1342,77380661348778229930229922),(1343,91820294217736),(1344,745540),(1345,463926292258414633),(1346,67103352950408152362049574),(1347,999917878961037335),(1348,13221019656),(1349,216198623388565511),(1350,1153061708514517214),(1351,1148554810352263390),(1352,794691),(1353,101167351906343),(1354,1148539964663324862),(1355,1080987069898653895),(1356,53332622442513),(1358,122060219670551),(1359,1040450275608019079),(1360,1080983771162443888),(1361,8560329690579020873862),(1362,9445881515601102094542),(1363,5192928280801425508401058518679697),(1364,9408924972660719100111),(1365,66498484090639526938181777),(1366,8892267488468502978700),(1367,6493974569610130817159),(1368,140202833797270),(1369,56628540227631),(1370,463901001544548359),(1371,56631426146372),(1372,13355319364),(1373,855785096552505513),(1374,1941596),(1375,1148538315999994054),(1376,88255311515560969450618884),(1377,1148554810150944999),(1378,131407277514886),(1379,6510329885),(1380,92369446477864),(1381,9999671349),(1382,69826572509278),(1383,827484),(1384,9445746397715736297565),(1385,69521204589668200392867988),(1386,1044961020786016365),(1387,8892375604549394137252),(1388,140200014823574),(1389,7584129116),(1390,122060287959223),(1391,7969822201690503389317),(1392,1035946675980648582),(1393,6198763614035793461288),(1394,972878685320315015),(1395,118759605018759),(1396,62129319985231),(1397,972878685320413319),(1398,972895729361354900),(1399,62870636653085369849487496),(1400,756691059061342248),(1401,1121527164670107745),(1403,6912983127),(1404,6789122481387224572037),(1405,450660955346235410771977764998),(1406,9445818464103182475345),(1407,1121527164602982497),(1408,6778798116),(1409,6913040420),(1410,1035925232349929606),(1411,6174384160),(1412,6376087572),(1413,1117020816129425449),(1414,69827176546359),(1415,7969822195093433720965),(1416,16711925975),(1418,12819243040),(1419,572024230469156913),(1420,549493036112338997),(1421,6510067741),(1422,140200350539933),(1423,972895727750643848),(1424,631422266450067196952605597841),(1425,9445881516150320775343),(1426,77380661294717441678770326),(1427,1035949974583173326),(1428,77077913344508114605703313),(1429,69825565704242),(1430,1564720),(1431,8301967182757513920662),(1432,1031427680908943508),(1434,9194487876),(1435,122060220711095),(1436,9445881514501254799550),(1437,9445881516150522241214),(1438,3221463057),(1439,122060287959175),(1440,8191295734861366821014),(1441,77380144857966262831538351),(1442,1153061708313141438),(1443,77379554490087314904318097),(1444,118761685901462),(1445,828755250236260497),(1447,69822679785494),(1448,8892371076208741654664),(1449,8302034751047790600349),(1450,69826572509239),(1451,9445746397716005191837),(1452,8301958157414907936913),(1453,7584202769),(1454,8523276336),(1455,6510231620),(1456,15053034108739421585474),(1457,824251651279978631),(1458,2576128490155799620174094440783916),(1459,1842008535035191302),(1460,794692),(1461,549711270947254737214635131022),(1462,999917878961823879),(1463,74961665921323516776595604),(1464,6510329943),(1465,1013431976379072695),(1466,1040457421293019305),(1467,1121524411662123108),(1468,6174384165),(1469,131957436235919),(1470,50581092057133),(1471,391858251249369095),(1472,6912925718),(1475,828762948495548566),(1478,1153061708514517182),(1479,62129789739056),(1480,6510272532),(1482,815244451354149009),(1483,1148550411231936702),(1484,140202162503791),(1485,131406002446470),(1486,8560329699376254730374),(1487,1035946675980648595),(1488,127005942538409),(1489,140754602958911),(1490,1153058409375604920),(1491,9445746396616225054880),(1492,127008022913193),(1493,828755250706014353),(1494,6778749015),(1495,463901001544704022),(1496,34088820334630),(1497,463901001477644326),(1498,140203706269759),(1499,9445881516150522306705),(1500,8560118013149324804231),(1501,1144032512986611838),(1502,311992929976338370547801489474),(1503,76771438557433324471173196),(1504,47832447107091),(1505,19949194611137382822494212),(1506,614085967227468743583462506644),(1507,5839118344),(1508,10773348927599706152964),(1509,14315123789751604518916),(1510,7969961814929628725395),(1511,9408884439712303276198),(1512,1148544913472209071),(1513,123155436830816),(1514,6510329936),(1515,215421516141055859897210675204),(1516,1148541614467629206),(1517,77380144799411770892746909),(1518,8191327264454791561351),(1519,122060287959187),(1520,8302034716959037333646),(1521,2576128491667288936085707345477676),(1522,8634089656273022886021),(1523,819748050108334096),(1524,1116979029250982008),(1525,262463237744553761983627837444),(1527,1071983720276615337),(1528,8412679160296561352741),(1529,262470492037476332792856092678),(1530,247607957088679772347728805894),(1531,7969822195093433663633),(1532,572010485164728352),(1533,1008926177124515936),(1535,1819512527265275936),(1536,47834125164612),(1537,495452587550883862),(1538,999917878961954963),(1540,8560118009301034123397),(1541,8744747577974843482260),(1542,572024230469533775),(1543,69824827506767),(1544,30226798337544528532512789),(1545,55528894382125),(1546,1044962121572753543),(1547,19949194611138482535448580),(1549,119687567288493311217205314),(1550,13503521126143398363185),(1551,6174449693),(1552,434205),(1553,262470492037444807593115566084),(1554,32039928826069035671633949),(1555,130857386434599),(1558,117661570228361),(1560,1085498367584018598),(1561,454892702644117512),(1563,8187994189),(1564,122407539720160235898421252),(1567,463904850171043881),(1569,69826572509246),(1571,9482743478550794068183),(1572,2292182188181057955849465059819566),(1573,463901001410486280),(1574,55528894308372),(1575,827483),(1576,10134151238),(1578,963883583311110295),(1580,8191336262859966857351),(1583,9187491977934352736390),(1584,215426352397799705313294729220),(1585,7969961814929762943112),(1587,534850247008262334054359171206),(1589,140754603065407),(1590,11879309367),(1591,2150098843603384418180325745795078),(1592,1643872141999194156),(1593,968375085693042824),(1596,19949268510704768057917444),(1598,12349530278),(1599,262463237744567271133242507268),(1601,56631627259945),(1602,3173137230899041058820),(1603,123709555400902),(1604,1652879341253935148),(1605,55531914207237),(1607,8523726907),(1608,17613609726801645310645872814238875652),(1609,62129655382057),(1610,7583809577),(1612,7248535643),(1613,884795),(1616,7583809581),(1618,698235057715145910116499554322),(1619,262474118076930293647676858374),(1620,1564704),(1622,1819524075560099884),(1623,12752183477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e861b286bb071d 0x126424487890f0e 0x1d040fe8293052a 0x240ca80250056) (w 0x11243ff80e90876 0x34441f47898862 0x2fc00487890f77 0x1ffc21884490096)) (q (w 0x94e0c182528f13 0x1f562b8856f0bd1 0xb4c24c84890f42 0x1d040fe8293052a) (w 0x240ca80250056 0x10c422487ff0876 0x11c424e87df8f12 0xf5c1ef85c28fd3))) (q (q (w 0x1fa615f87e88fe3 0x24224804b107d 0xc645378336900b 0x192c4028a371472) (w 0x1fa421e802d017e 0x10c4224804b0012 0x1fa615f84710ffe 0x174c35582d510c5)) (q (w 0x192c344835306a2 0x1ffc21884490096 0x20660ce82c8901b 0x31e2422c02f0591) (w 0x211402b486981aa 0x15e2208819076e 0x2fc02580090ee5 0x18c40647739472)))) (q (q (q (w 0x10f40c1802d0246 0x1dcc167875b05f6 0x1dc43b580cb017e 0x1fa400485f108e2) (w 0x1ffc218844901d2 0xf7c30083988eb7 0x8023b9c61f0c3a 0xc7443147e9848a)) (q (w 0x68c0ce880f0d56 0x12c15880eb1092 0x11041db87ff0892 0x15ca422c431087e) (w 0x20322b9c02d06a6 0x20362188449070a 0x211642481a11089 0x12c431c009107d))) (q (q (w 0x1ffc2188804915f 0xe141b483a6900b 0xac40ce880e918b 0xad4162480f8346) (w 0x20160d08805119b 0x201416382b500ad 0x11240258009146e 0x15e218843f0ffe)) (q (w 0x2016004804b10d1 0x1ffc218844900ae 0x21a6047806080af 0x3544ef880f0585) (w 0x15c15880eb108a 0x1124025875b146e 0x1d6e00484310ffe 0x1eee05f80090f75))))) (q (q (q (q (w 0x1a7434887fb074d 0x123407786690cda 0xb4015843d13e2 0x243dd8195004a) (w 0x10c4224804b146e 0x10f23ddc7ff017e 0x2460b8491101a 0x10c4224804b146e)) (q (w 0x1fee3dd87ff017e 0x1a9414686e31839 0x1dcc1ef86030d42 0x73c246861f0c3a) (w 0x10f44f88a1705aa 0xb4015874103fa 0x11c43dd87fb004a 0x10c422487ff0012))) (q (q (w 0x211a3ddc75b146e 0x71c1ef85a1091a 0x30fc44e861f0ee6 0x21145b386e50632) (w 0x28dc00487bb00ae 0x1ffc21884490096 0x169c29f40578eb6 0x20fa3b9c54b0eb7)) (q (w 0x1eee02580090342 0x22bc01486750401 0x12c3dd82c70566 0x1ffc21884490882) (w 0xda435286b68ceb 0x233433a47bb86ca 0x1ad233ac4711416 0x15ca3fdc4990912)))) (q (q (q (w 0x19d22b9c369070a 0x1ffc2188449100a 0xa541d986c0900b 0x1d041c783a70526) (w 0x122c0ca80250056 0x15cc21e87890ee2 0x24218836506d2 0x1e2605f88628d83)) (q (w 0x12c33a80bf0d81 0x20143ff84310892 0xe6434a81d88ceb 0x224a360c36506d2) (w 0x6844244805839e 0x15a41cc480d81aa 0x8e43fd85698c1e 0x193c21882b10faa))) (q (q (w 0x3ac076880d0c8a 0xc5c34d480f86ca 0xa4c2f4833705fe 0x2ffc40281790d6e) (w 0x1f540048879033a 0x183a17fc67b0562 0x2440748058772 0x225c52e848a901f)) (q (w 0x8e4612484586a6 0x11c40ca849d141e 0x242188449101e 0x21120cac6750ffe) (w 0x1822422c43106ca 0x94c3ba48478bc2 0x1f7c37987790ed6 0x10f42408293052a)))))) (q (q (q (q (q (w 0x654016874101a2 0x1ffc224880f08e2 0x2dc402b84310cea 0x656021838c80af) (w 0x11c61a8836b0d55 0x5b433ac3fb0c59 0x203e3198a1e8fbf 0x7f21d5c0470755)) (q (w 0xeac22680490086 0x218e0cc82e28757 0xd6c5b082b50c9d 0x10fc22086f9058e) (w 0xf7463046f98346 0x1be41ad82b5115f 0x242188441058e 0x3742c242c78346))) (q (q (w 0xa1c36a86f98732 0x20643b3863d0c9e 0xb1415a82c90342 0x1945378a8a8343) (w 0x19223b3c6a50cde 0x16140ff86d5050e 0x113432e80430092 0x1d9c1ee83d907c6)) (q (w 0xacc30581a10ecf 0x20641628a0b0bc2 0x2421f8b090932 0x231422641a18862) (w 0xeac320868d107e 0x33c06a84310582 0x22bc3fd48198012 0x35421883ab0c8a)))) (q (q (q (w 0x282c457c009019e 0x10c41608819087a 0xee437c48198342 0x29bc11c8b7d0c1e) (w 0x1b7421887d51422 0x231623a85e88df3 0x1be2466c5a71861 0x3540048b670c96)) (q (w 0x68421d8819019e 0x183c1dc876691cb 0x1d9e2188a110472 0x10ec47283ab033a) (w 0x68421888190faa 0x1132472c00900ae 0x19b4485c3dd01de 0x10c45b3800d0732))) (q (q (w 0x3606780d50012 0xa1c48cc2950925 0x32b426049278932 0x1a743618927066e) (w 0x1264236848f0d4a 0x1a9c0bc8a76924f 0x8ae34f822b0cfa 0x1a9e2c286b10db1)) (q (w 0x8ac2ff8c9b0bd2 0x7fc29a8293050e 0x113432e80430092 0xf741ec83e30976) (w 0x10c43ea8009124e 0x182a4a4c499091e 0x32353c5e90d4e 0x1264457819d1292))))) (q (q (q (q (w 0x1f54472843d08da 0x274c02b81a11032 0x22bc44b41a18862 0x68c51083ab058e) (w 0x68602b84310342 0xbfa163c1cf0a69 0x191432589d3091e 0xac45bf879f019e)) (q (w 0xbfe40680090862 0x192c17f86f90879 0x243cf80cf16ce 0xac45bf880d00ae) (w 0xac444281a10862 0xe1427541a18342 0xe9a17fc44d133e 0x1ae43f344eb8d22))) (q (q (w 0xf640ca844c8d23 0x12422646b987ba 0xdac37cc0650ba6 0x435c86a50d12) (w 0x1a2434982fe8fab 0x15cc22642ff817e 0xb40048431107e 0x1f5435282ff0ae7)) (q (w 0x24218802d06a2 0x122e066848a85ff 0x27b240cc6150bd1 0xae440c88af81d6) (w 0x20641aa864e9033 0x7f235bc4310d6e 0x2f04327802f0052 0x1dbc466877491cb)))) (q (q (q (w 0xe3a4a4c76d0ef2 0x11c2e94957804a 0x190407681cd089a 0xf641c445d38d06) (w 0xb740e6864e8d07 0x15d618c88af0aea 0x307418785710c35 0x192c19b82870516)) (q (w 0x15d40768c950c8a 0x10c401685d30dbe 0xc6445784bb0012 0xc411f430f8dee) (w 0x15d601888d8847f 0x23f236fc03111e9 0xc445e48d98062 0x23d601889da917b))) (q (q (w 0x277242fc03110bd 0xc44e448fd8062 0x216e018885a92bf 0x6a00ac0310029) (w 0xc400f401b8062 0x25be0188aa6803f 0x2c824cbc03114f9 0xc45f249b98062)) (q (w 0xc601882549393 0x9565e0849b01ad 0x5d41cc83b109e9 0xb40048bc30c9e) (w 0x276e12381ae939b 0x10ec507823905fd 0x7c402b81a10d72 0xe141a449dd8862))))))) (q (q (q (q (q (q (w 0x2fc061844d0bd2 0x7c40d084310ae6 0x15c17f8475005a 0xd264ee81f10342) (w 0x27741a487890405 0x684016870300ae 0x1cf2101c43103e2 0x1cec3a38743119a)) (q (w 0xf7437c43498332 0x196c33086990d0e 0x1c00080d70e06 0x2cac5de44758012) (w 0x113406183dd0f76 0x1be600487891786 0x1a4c34e864d1215 0x9401583a70d1a))) (q (q (w 0x11d400486f90006 0x186c1468c1c8c9b 0xadc168874117c6 0x1b8c40c85e91786) (w 0x1a9435881cd038e 0x12643fd866504aa 0x10c430285fb093a 0x15c23680090342)) (q (w 0x2fc06b41cd83e2 0x241cc8665133e 0x1a1c5e44255805a 0x2f0c33083ab03a2) (w 0x240d0843101ae 0x73c35b41d183e2 0x1a8c3e742d191ca 0x5437546618ed6)))) (q (q (q (w 0x1a943ea82d08d0f 0x240d084310c0a 0x7c402b84bb0972 0x21ac39342d18932) (w 0x68417f46b78e22 0x283c02b84af0966 0x10c45af81f1091e 0x273458387668f13)) (q (w 0x240d080cd02ea 0x283c02b84af0966 0x10c45af81f1091e 0x8044ed860e8ecf) (w 0x1a943428a6f070a 0x284425784b31836 0x1d9c5eb844d100a 0x2d7c507802d0f12))) (q (q (w 0x68402b8431091e 0x15ca3b3c1f10012 0x8e430783b90faa 0x33424e8703087a) (w 0x240d080570862 0x2fc4cf457383e2 0xb42b9820303a2 0x2ef20e8c431087a)) (q (w 0x305c101c44d07ba 0x1d9c00481a10862 0x12640f8805708da 0x3bc1de86688f13) (w 0x124c1ee844d077b 0x1d04143828b052a 0x126423a87890006 0x15c21881d108da))))) (q (q (q (q (w 0x15cc0f880090342 0x7460f881a10e06 0x276c19b82d503f5 0x192c226868114de) (w 0x13045bf83dd0c7a 0x183430786c30bc2 0x127450885d30472 0x15c21880cd01a2)) (q (w 0x1d9c0f880090342 0xee45de478983a2 0xf743b382390c1e 0x10f40168bd7089a) (w 0x74400487890342 0x1eee0f880570862 0x6842188bd70405 0x1e240e887670012))) (q (q (w 0x12640f8805708da 0x19f453748198f76 0x1a9c19c85ff02f2 0x1134169c2d305aa) (w 0xa540e7849307ba 0x126c143828b0526 0x1eec24c88190e82 0x2402b84310f12)) (q (w 0x1c0c0e8876703e2 0x267a0e8c1f10342 0x30dc3268475182e 0x12e43b385730bf6) (w 0x240e884310342 0x246223ac1f100ae 0x11d43a082870516 0x68421882ff087a)))) (q (q (q (w 0x15c25d84b90012 0x7c40e885fb186e 0xbfe0f881a10e06 0x186c21e856d0399) (w 0xbfc18c830f0dee 0x10c40e884bb0bf6 0x7360f881a100ae 0x74614382930455)) (q (w 0x19f4115c06902f1 0x7ec0ff81af0d12 0x6bc131836e835f 0x17fc0e88337067e) (w 0x5e419f41af8d4e 0x19fc1c6806903ee 0x177430585850dba 0x6be0d7852f0a6a))) (q (q (w 0x1aa433e84f902f1 0xa2c19b833f0642 0x3140d78227044a 0xf8c226865d107e) (w 0x1f545de83dd07b2 0x15c58481a10012 0x10fc24c888f1722 0x3160f88431039a)) (q (w 0xa1c14582950779 0xa412e8201089a 0x11043ea8003005e 0x734584843f0932) (w 0x7c400480570342 0x8ac10041af8862 0x182c1458247067e 0x17ec302867f124e)))))) (q (q (q (q (q (w 0x240d780c50976 0x10fc4478b9100ae 0x1c0c0f88431039a 0x1a7a062c1f10342) (w 0x5e45ff41af862e 0x192c5e3867900d2 0x6843ea888f0ba6 0x2ef41ee844d01d6)) (q (w 0x2e44584844105a2 0x240e6843f0932 0x31421881f100ae 0xa2c14982d283a3) (w 0xbc014820103fa 0x1134163865d03a2 0x2ef41ee83d907c6 0x2e44584844105a2))) (q (q (w 0x10c421f8499111e 0x2402b81cd018a 0x7c40d0870303e2 0x7fc021844c818b) (w 0x72c51581fa839b 0x7465d680c48397 0x275a0fec04303fd 0x284c0fd826704c6)) (q (w 0x144c1d3425d8bf6 0x4012802b1916 0x72c34f42d181ae 0x181c2c185e90576) (w 0x3120e5c5130a3e 0x2fc10142bb8b9e 0xf740e481cc85a7 0x198c34c864914de)))) (q (q (q (w 0x2406b8bc30cb6 0x7361a980c48393 0x144c0e58a470a39 0xcdc13186c08397) (w 0x11b416942ff83f6 0x197c34782d085a7 0x94275866c85a3 0x241d58bc301de)) (q (w 0x5e40eb8338861f 0x7fc5248293148e 0x72402480430452 0xc3c015819f1786) (w 0xf741f1844d104a 0xb4c168867b0ff6 0x68421881cd0882 0xaec0628a270012))) (q (q (w 0x7c402b81d108da 0x2f8c14d82fe83af 0x148c12e85830af2 0x11b425d86a50dc6) (w 0x8a45238a488453 0x2fc061844d0396 0x10c400381cd0882 0x31451384bb0d4a)) (q (w 0x240eb81d108da 0x182a061c1f100ae 0xd6c32283ab0a36 0x1ad406182d10882) (w 0x11b40eb84bb0bf6 0x68402b843103a2 0x7c40628a270012 0x282c0628431132a))))) (q (q (q (q (w 0x72e5b28bbc8187 0x11341ee8353147e 0x2421880eb115e 0x123c06280c3144e) (w 0x75e0f8805708da 0x15c21881cb025d 0x30c51381f10012 0x329434b412f818a)) (q (w 0xce40bc86790ce6 0x4bc1ee844d05aa 0x69424d82870526 0xeac2f285131786) (w 0x123c00481a10a42 0x12740f8805708da 0x10c40e6844103ae 0x15e42c186070186))) (q (q (w 0x722097c1d1018a 0x4bc0158a47056e 0x11b451381a10b06 0x75c24e81f100ae) (w 0x10c40e6844103a2 0x73452480c50186 0xd4c52e4057818a 0x15e06280570187)) (q (w 0x34406683710c89 0x289c21f86b5089a 0xac45bf40c58862 0x2ef41ec8a02825f) (w 0x1a0a0d0c5791932 0x4bc5b341a587ba 0x72e00d86868393 0x2b542e241cd803e)))) (q (q (q (w 0x7461428213041e 0x2fd20ebc5ef0e75 0x1624293420f96fa 0x88a109c559036a) (w 0x1b32114c34b00ee 0x2c8a12ec015003e 0xcbc11f429b865e 0x2645b5816c8577)) (q (w 0x10c40e442d181f2 0x19140768a228393 0xb4e18b88af067a 0xb565088b070d3d) (w 0x1b1c29342d385a6 0x183c30685770bc2 0xc3e169874a85ff 0xb42f782d311cd))) (q (q (w 0x306c352886b0643 0x12bc25983b109da 0x10c421e8a15103a 0xc5c12a8190867b) (w 0x35c00388af1782 0x12cc60d865f0d1e 0x9560ba802d095e 0x6dc1adc07f007d)) (q (w 0x95443588e686df 0xcf427a85ef06a2 0x10f450a8057057e 0x6b219ec81d0862) (w 0x2df434283a78a36 0xee42f08c1b0586 0xeae3a4860f0c1a 0xb5419f825f0671)))))))) (q (q (q (q (q (q (q (w 0xec427686a505ab 0x10f450a84af0966 0x11a409643b18862 0xef606586f500f2) (w 0xef423ac1c904a9 0x139c2f884450732 0x10f450a84af0966 0xd440bb81710862)) (q (w 0xef650a802d0756 0x13d44ac8431087a 0x207402b833d0762 0x1a9412a830e867b) (w 0xb425784b31836 0xbb442c830f900a 0x10f450a82bf05ea 0x146c2c244eb8862))) (q (q (w 0x18342f08b7d0586 0xb5423a88590c1e 0x12cc1cc86a50db6 0x10f450a881d095e) (w 0xd44276c0570862 0x17c431d85bf067a 0xcf6218843d09ce 0x15c4ac830f0e95)) (q (w 0x2074218843d142a 0xb4e12a82d2861f 0x10c421e8a150641 0xdbc3704321903a) (w 0x1bd407980f900f2 0x5d40bb8bc50d6e 0x17c4222832102e2 0xd3c40e80cb09ce)))) (q (q (q (w 0xc821b7c431087a 0x306c352836f04aa 0x285425784b300ae 0xc3c40e8431087a) (w 0x17bc3c14255857e 0x10f41a88254861f 0xb0a12ac86b0862 0x18340d683218bc2)) (q (w 0x183c3c585790afe 0x13d21b7c4750ec6 0x207412a83b1077a 0x287c02b8431087a) (w 0x13aa12ac33d095a 0xdba19ec81d00ae 0x13b434282d50b7e 0x15c60d83990d4a))) (q (q (w 0xb450a84af0966 0xcf440e8431087a 0x954218843d06a2 0x306c35282d2867b) (w 0xb4e01684af0966 0xd5c1b7c5ef0fb5 0x10f450a82bf05a6 0x294c30742d38862)) (q (w 0x1e3c16987790392 0x10f440e8057067a 0x12cc2578a150862 0x31451e89cc8393) (w 0x5ec3f28727019a 0x3ec3ed8bc5072e 0xbb412a87610bde 0x15c2f88445057e))))) (q (q (q (q (w 0x10f440e80cb09ce 0x12cc2578a150862 0x5dc38440c58392 0x95407d82d51696) (w 0x3141d581c90196 0x10f450a881d005a 0x1a9212ac0570862 0xeac1778255100a)) (q (w 0x285401681c9018a 0x12cc257881d087a 0xc3a062c0570862 0x10c421e81c986a6) (w 0x5cc0358bc684ab 0x18f4325865305aa 0x2f1a169cbd701da 0xc3e09182d580c6))) (q (q (w 0xcf602b87530306 0xf7422680bf05a5 0xd5e11c8bbc85a7 0x10f4016805705a5) (w 0xb4e1ab881d0862 0xafc00280c504aa 0x956218843d06a2 0x149c297854f0f09)) (q (w 0x2ef43c183dd07c6 0x1774161819b0a36 0x15dc30682390bc2 0x15c3a587630c1e) (w 0x10f41a78005018a 0x2fd212ac43104aa 0x183c5be82c30a36 0x10fc067812f0562)))) (q (q (q (w 0x9541698431087a 0x201400280c500ae 0xcda12ac431087a 0xb4e1618bf50486) (w 0x1f6a1abc52b0321 0x9542f78bad10d6 0xec6190860c8757 0x8e400686b91779)) (q (w 0x1d241dec60f0772 0x10f41d58a15059e 0x31412a881d0862 0x25643bc447580ae) (w 0x95423a82ef0756 0x207421e8a15077a 0x95416780c50862 0x3b41b5844c818b))) (q (q (w 0xeae45c871084ab 0x5b21dec5130a41 0xcbc592447596f6 0x13b61978bd089d7) (w 0x3745e3829900d5 0x1644315451b80ae 0x15ce27588fc8a57 0x174e0bd81830e31)) (q (w 0x181e0bd81810dd9 0x2dba326c0790259 0x123c062465382f6 0x8fc19789a28cb7) (w 0x11344a8838c865f 0x12645de83dd07b2 0x11b4218871101c2 0x15c42c8005018a)))))) (q (q (q (q (q (w 0x127432d86a30306 0x12645de4663818a 0x14062866d88da 0x2f143a946738cb6) (w 0x19f621d83888cf7 0x2f6c00d80150d99 0x195428d875d0c66 0x19f443083550c82)) (q (w 0x1ca40188131026a 0xf5424084ad00ae 0x3ac07680e907b2 0xc3a33ec3dd1222) (w 0x38433d867d05ea 0x174c02b85f1088a 0x19ee1ee891101d2 0x143411185cd0a4d))) (q (q (w 0x146c39186330ab2 0x190438d86550372 0xd3c038835506a6 0x36c07188610042) (w 0x1c6417a830f0196 0x3b4075867b0e1a 0x12b402b891101d2 0x19cc1ee85d30902)) (q (w 0x198c002865b018a 0x1f12187c0c5093a 0xb8c0e281e10a6a 0x2ef419683dd07c6) (w 0x31423684990f2a 0x15c3a9830f05da 0x17bc30945cd8cb6 0x28140f287568c27)))) (q (q (q (w 0x1d743aa80390dbe 0x265c17186330bde 0x3840c4861310be 0xbb402b87290e1a) (w 0x2ef41ee89108073 0x1b7c07283410cc7 0xb8c074810503b6 0xcb441a810b10c6)) (q (w 0x127401c849908da 0xbb425680c50902 0x20d41ee8c508073 0x11b401c8713177a) (w 0x31424e849905da 0x217c36f83e48073 0x196c01c432b8656 0x1b9a01cc30f0b9a))) (q (q (w 0x113436f80e506d2 0x3a407a81db03c2 0x38419582eb05c6 0x1cf44cd86d283b7) (w 0x3a4524899f0af2 0x6640eb865906a6 0x2d8c0ed801d0026 0xbb421880e10312)) (q (w 0xbae0ef865883b7 0x198a187c0e91069 0x31424c848f08da 0x48c16a8bbc8657) (w 0x11b416ac32b01d2 0x1c3c0c484990eca 0x314247876b093a 0x36407c86ea8683))))) (q (q (q (q (w 0x31424e870f01be 0x18cc109857287cb 0x2ef432a851b0eea 0xcac1aa80eb0c82) (w 0xd3c02083e511c6 0x36406f84410dd6 0x12b421883410196 0x15c3a4876508da)) (q (w 0x1c3c0c484990e5a 0x314247876b093a 0x3a410143418072 0x12643b2846d0862) (w 0x8fa101c0c5091e 0x1dd4319821309d6 0x238c32086550a36 0x694099834f0052))) (q (q (w 0x3ac5de8031178e 0x12b4218832b04aa 0x1d243b2846d0902 0x1c3c0c484990e5a) (w 0x314247876b093a 0xa601c820300ae 0x1bcc047814517c1 0x3743b681d10532)) (q (w 0x12b45de81a107c6 0x18cc3ba876b0eca 0x1104375850b069e 0x36406f811d0232) (w 0xd0410180290196 0x12643b5870f0312 0x12b4218848f093a 0x1d24062846d0902)))) (q (q (q (w 0x1ec2014c0570072 0x1d2208cc36316ea 0xa43b180570f92 0x3fc42640298072) (w 0x36406f86e88073 0x123c3ca866c828b 0xa9411f41a1818a 0x190c0d241d1853e)) (q (w 0x11342478795025e 0x1e02101c43107ba 0x684101832b8f92 0x31402b848f0ea6) (w 0x2d9c22041a18052 0x13041db86cb0407 0x6b21a0c46d177a 0x10ec0d243e58d02))) (q (q (w 0x11040ca86428a37 0xf741ec844d0a36 0x11b4218851b977a 0x12640d0800909ce) (w 0xd02014c029018a 0x6941c78389008e 0xd061ab85e88343 0xd5e1948323047d)) (q (w 0xe5c3f2882506dd 0xf741f1844d01d2 0x10c43bc82ed177e 0x126402b876108da) (w 0xa43c780c5091e 0x1ebc23684310a36 0xa4062848f0932 0xbd407082d486df))))))) (q (q (q (q (q (q (w 0x126402b876108da 0x127439387af0312 0xa4062848f0f9e 0xf6421d81a085ab) (w 0xb543bc8bbd0f3e 0x10c4247849906de 0xa43d780c508da 0x1892062cb710053)) (q (w 0x5c45b741a187e6 0x207406584f105ab 0x3a427385f1088a 0x5ec01e436f8ffe) (w 0x1dac2f787c2807b 0x173609880308a37 0xe3a321c6ab0881 0x17f4355465987fe))) (q (q (w 0x2fc307860d0772 0x12c004843f087a 0x196e3ff84310892 0x11143a9803d0e31) (w 0x81c2ec403d8be2 0x48c2a985a70a8e 0xe3c0c4878507fe 0x18cc1b1871106d2)) (q (w 0xe5c1b4871c840f 0x104c5f341db83b6 0xe3c0c4878b0246 0x81e0ed8711040e) (w 0x257c2a3c1890c25 0x94103874b0e1a 0x24065843b182e 0x21c424e84810096)))) (q (q (q (w 0x81e074805710b2 0x1c344af80e10a8d 0x14fa2a3c8710e96 0x1b7c2d986138a9e) (w 0x1c441b48b310f0a 0x21c41b181db11ce 0x820edc0570a8e 0x36c071871105d6)) (q (w 0x11042a381db01c2 0x15c2188859040e 0x76e24e848101d2 0x18cc37884130eb9) (w 0xffc366850d00da 0x1914238838f0046 0xcf409880630ff6 0x38426a80310246))) (q (q (w 0x2402b87290e1a 0x12742e984890902 0x1b4c26a85cc840f 0xffc0ac42eb81d2) (w 0xbac0acc633071e 0x48c038807700c6 0x56439142eb81d2 0xda4546873c82b3)) (q (w 0xbac3a1863309aa 0x3a4091806302b2 0x1e42f786fe82b3 0xac0ac89891322) (w 0x12c004843b182e 0x48c031849d0902 0x24218864301d2 0x3ac24484990096))))) (q (q (q (q (w 0x32c321415983b6 0x10c4103815905d7 0x126402580e90012 0x76c2e980eb0912) (w 0x2c540b74159893a 0x5e4378808f0172 0x484319875d1322 0xe3c1ff85090a1a)) (q (w 0x19fc01180250d9a 0x1fec1cc88610c8a 0x4c409a836508e2 0x38426a80310266) (w 0x56417a87290e1a 0xf40ed80eb0ba6 0x12c074800900ae 0x12043ff84310892))) (q (q (w 0x196c2448499093a 0x1d8c1cb87b0807b 0x1baa0acc74910b2 0xc403b80710262) (w 0x1dd20edc72d0246 0x23c31986f31322 0x78c1ff80610a1a 0x94375838f00e2)) (q (w 0x1fec43086450046 0x1ec4098836508e2 0x12041b180090062 0x1cb402b87490912) (w 0x135424e870f0312 0x1dac0ac80eb05d6 0x196c24c8489007a 0x1ffc07484490096)))) (q (q (q (w 0xa400480570862 0xad4238403d818a 0x8e421882c50882 0x5661958752818b) (w 0xfa103c59116b5 0x1fec21e42b5810e 0x1914218836508e2 0x8e406280cf01aa)) (q (w 0x972062c04b0012 0x314224425d8036 0x10c401e87ff018b 0x123c1b7403d8052) (w 0xc2c0e885da85d7 0x15dc018815309ee 0xffc29181310aa6 0x120401587270fea))) (q (q (w 0xe8442287a9071e 0x1f6c4b58a27112e 0x1dc03886d10bde 0x1c24093812300c6) (w 0xd943f28b950306 0x2fc224804b06d2 0xbac3ff87cf01d2 0x1d1c3d780290862)) (q (w 0x15c01e876105ea 0x17bc4b542eb8196 0xbac01e84310882 0x1ffc21880c485d7) (w 0xf417587790052 0x22bc13181908053 0xc7c1a0403d9782 0x31616c82db0c2a)))))) (q (q (q (q (q (w 0xbae245864f0ad1 0xc2e03880f90245 0xbaa195c0f30b99 0x193a175c0d1019a) (w 0x1d2c366803d0046 0x1d3407c80fb01e6 0x26243d0403d8d2a 0x1d5403d8353013e)) (q (w 0x12e417385ef03ce 0xb340cd85fb186e 0x48c4cc80630eae 0x267c226836b007a) (w 0x60c3a686050862 0x15c01484b50ea6 0xb74133819080f7 0x1ec3a58319102a))) (q (q (w 0x10c4226899f06d6 0x15c3a686050d2a 0xd4c2f9407b8052 0x111c09180630716) (w 0x1d4c0c1807b01d2 0x1ee02b8029096a 0xf44d988730e95 0x11344cf836b0322)) (q (w 0x270a01ec25b0d2a 0x2d7419b874b0622 0x16fc20b8493051e 0xd4c1ff850d0c6e) (w 0x48c031838b071a 0x96c01e80e9088e 0x259c240870d0dbe 0x1a7435e807b10fa)))) (q (q (q (w 0x10c42fd8605186e 0x1ca43a686110be2 0x60c25d84b9095a 0x15c01484b50ea6) (w 0x384564881c807b 0xf602b803d0196 0x1340c886950c09 0x205416e852d04ce)) (q (w 0x1d3403dc431089a 0xa3e02b80290632 0xd5422080250715 0x10c4302864f067b) (w 0xd0602b80290e9a 0xd021b7c3551845 0x22bc147844701da 0xa401e88590632))) (q (q (w 0x20e43fe403d80ae 0x255a147c8590e96 0xd642d084410816 0x1a5434e86410dca) (w 0x14b413381910d1a 0x187c482860107be 0x15c18c883d01d6 0x1ffc21884490096)) (q (w 0x3a414783418052 0x15c3a6803d0ffe 0xd5c55d403d8052 0xa3e07281bd0dbe) (w 0x54c16681331075 0x1c6c0bf89c50dbe 0xdba1acc5ef03ae 0x15c03d43a18686))))) (q (q (q (q (w 0x1ee01483190012 0x122e621859f0925 0x186a1d9c3b30711 0x10ec30644938b36) (w 0x2d4445b452d8bf6 0x1be436f85170c16 0x1b84011807701ca 0x1c443c2830b0656)) (q (w 0x174c17a84ad0e5e 0x1cf414786e68a8f 0x23b42a4428f8e3a 0x2f414781e105c6) (w 0x1cf419586e6851f 0x35c0118ba10e3a 0xdac2a38b63051e 0x12b42268363133e))) (q (q (w 0x174c25c85fb05ea 0x406b428f896a 0x127414780bf01de 0x10c4296843d0902) (w 0x19942fd8c37007a 0xa400486050ce2 0x146c07d8358851f 0x7261a981c905ea)) (q (w 0x7221acc01d0655 0x2074220888f0902 0x12d42568431051e 0xe2a0e4c03d0052) (w 0xa3e1b5844d0086 0x186c12083530915 0xe5c18883570e3a 0x1c2c01080fb0072)))) (q (q (q (w 0xbd42fd888f0e22 0x10c422083b70012 0x87a245c029103a 0x122a2a3c1e30a9e) (w 0x32c07080db01c6 0xf401484bb0392 0x11041758bd68393 0x22bc218836f067a)) (q (w 0x111c07680290632 0x240e4807b80f6 0x72601484b90976 0x3bc42b87fb0c19) (w 0x112402583450bf6 0x2fc01487ff0862 0x10c460787ff01df 0x1b3a2b4c1c90052))) (q (q (w 0x48c18580770bde 0x20fc05e818305ea 0x12c1a2851b01d2 0x139c16a84f28b43) (w 0xd541a983830b42 0x17c422285690882 0x1ffc07484310892 0xb5601e82f50392)) (q (w 0x36c0708c0f0915 0xa421880cb01c6 0x110201ec03d05aa 0x303c3ff843101de) (w 0xf2077c0290862 0x72422483450682 0x3ec0ed403d8862 0x5fc3b1874910b2))))))))) (q (q (q (q (q (q (q (q (w 0x1d9414782eb0e1e 0x12ec25c84ad00ae 0x32c01e84b50ed6 0xa421e84810882) (w 0x14b401441c98862 0x151c44142d58392 0xd5c30d81b50426 0x1bac03880390622)) (q (w 0x1c3c0ed80df01b2 0x3ec39685fb093a 0x256c5f741db8902 0x76c40e42eb96ea) (w 0x21640c188e305aa 0x12b43b180570e92 0xf401484b50ed6 0x3bc0e4c1c9069e))) (q (q (w 0x3bc08c88e281df 0x10c43b181c90892 0x3be02b803d0e92 0xd0425c84bb00f5) (w 0xa401e876501de 0x110424c800c807b 0x12e401e8431051e 0x36218843d0052)) (q (w 0x32c06985d30245 0x186c60e833680f7 0x46620c850c81df 0xb2430582470359) (w 0xd5c46d823e8393 0x15c2fd81c883b7 0xd5421d803d0052 0xedc1cc868b06a6)))) (q (q (q (w 0xd0c01484bb0972 0xc44053400d801a 0x7265098336814f 0x36006887d0051) (w 0xb24123802f074d 0x166c2e2428f8c16 0xd0e32287fa85ab 0x110421e80cf01aa)) (q (w 0x1fec342828e868b 0xf7c1a285fb0876 0x24224804b12f2 0x15c3ff887d0862) (w 0x36006803d0052 0xa3e60481c30435 0x1a5c2f48c130d65 0x1a541318615063a))) (q (q (w 0x31416d82d90d1a 0xac4218844706d2 0xdbc1d98398818b 0x113419e80eb0c9e) (w 0x10c40978057018a 0xf400682cf000a 0xd0401484bb0972 0x15e00682cf000a)) (q (w 0xa425c84bb06dd 0xb3c002812f087a 0x10c402b843f019e 0x141a0803d001a) (w 0x36505800d059e 0xa603b892b0f59 0xe5201ec9670e49 0xd5c172405781f6))))) (q (q (q (q (w 0x4be5ce8544818b 0x256c2a0433d8aaa 0xcf44b485448683 0x119c09343458aaa) (w 0x145401f436f8312 0x123c5fc43958a4e 0xece25689bc874f 0x1fca1dbc4b50ffd)) (q (w 0xa7414f87070f52 0x11264cf87e2888f 0x1b7c223821903ba 0x1eb40db80e500ee) (w 0x3a43a280f301f2 0x122e2408bac888f 0x10c44b384470e49 0x3e43d64447801a))) (q (q (w 0x16ac2a044f381e6 0xc2c01481228a5b 0x127c3be402981c2 0x142c5ed84190a8f) (w 0x120444b45698a1e 0x340bf80288b43 0xa407086528053 0x3401e8447088a)) (q (w 0x1b7c2768448888f 0x3a43a284f301ca 0x1736319856881cb 0x17ce20d84210ef9) (w 0x1fdc21884d501c9 0x2c7411f40e5801a 0xa422380e48c0b 0x3960bb89608053)))) (q (q (q (w 0x34223c9710f99 0x12745d640298052 0xa400686158e4a 0x190e269877c8053) (w 0x1f62329c3690fc5 0x1eb232dc00d0bde 0x198e185812300ee 0x196a332c34f11f1)) (q (w 0x1bc50040298052 0x19b6138816c8cb7 0x19ce03880f91045 0x157433dc6350bf1) (w 0x181636f86048cfb 0x49c33fc0f30d9d 0x1b7c16646838616 0x17b4014468781c2))) (q (q (w 0x1a3e0c1812c8053 0x5aa32dc2a30cb5 0x15f462446958262 0x1db451a876e8d47) (w 0x3cc37546a791c6 0x2c3c1b7830b0d53 0x1c3c2e989ef08ce 0x17e4318877912ce)) (q (w 0x1dd42bc86a70aaa 0x10c43b584670cfa 0x238c3b6800d0eee 0x1a9e014876d0b9e) (w 0x92419e800f0385 0x7a0e1c21f0442 0x1a9a124c49f0942 0xa400687770bd6)))))) (q (q (q (q (q (w 0xa40f8882a8053 0x225c4674029801a 0x119c33e46a78862 0x1aae54687e28cfb) (w 0x72a2a3c4a10a8d 0x14820e5c49f0492 0x144c2f484410582 0x1ace1a980290862)) (q (w 0x1fdc5d08b4f0f19 0x80c1cc46b78c66 0x24e2101c4890932 0x3b410184bb8976) (w 0x3a41cb878d0407 0x183435987e30d6e 0x17ec3d5843106a6 0xa4319800d0fee))) (q (q (w 0x217235bc00d0fb2 0x1ae631987f7169e 0x80e1a984310405 0x21720e4c31b0391) (w 0x1eac30686b90406 0xa431987f70bf6 0x343ec86b7001a 0xd4c47989848d6f)) (q (w 0x1b063f986b98af2 0x23bc30546db801a 0x1f6435b86da8dc7 0x3cc36946b7801a) (w 0x1be6233836f15d6 0x364369807115c9 0x174c3918b0f0df2 0x1be623384e710da)))) (q (q (q (w 0x1be216ac28905a9 0x1ae43fa46f9930a 0x18c437cc6f90bf6 0x1c0e35b82f90c6a) (w 0x36441180710d9d 0x624587868301f6 0x1a0e4b3871b08ce 0xd12085c10b0679)) (q (w 0x267c3e8834583c2 0xb923a0c431088a 0x3a41cb87d1042a 0x1f6c31a87d70e82) (w 0x2c3c33f42158c62 0x32c1b7830b08ce 0x1c6c162830b82fe 0x8543c182b110da))) (q (q (w 0x18c43ed85fb0052 0x85635b870305f2 0x1ade3a2832b0cc5 0xe45dc81b506ad) (w 0x1adc06c80df0f5a 0x13f427b874501f6 0x36402b47038312 0x1c940c487030f26)) (q (w 0x2b52381c5591182 0x1c0c31b4741869e 0x3410a80290c22 0x1d9e21884488e07) (w 0x1743c4c5b11229 0x3a43b38b7517de 0x2dec3164793888a 0xc3c3b347a182da))))) (q (q (q (q (w 0x2fbc31182e0861f 0x1fdc3c9830f03c2 0xbbc00682150e06 0x1c0e09887ac861f) (w 0x198c27e84f70655 0x198e0bf8745024e 0x153c10f81c505b5 0xac40068b810fc6)) (q (w 0x13cc03b81bb0052 0x198a3b3c0e9001a 0x1c943b382c50196 0x3401482b1128a) (w 0x130432286c48cc7 0x11343ff825506ca 0x304446243658862 0xd9622687ff06ca))) (q (q (w 0x2d3c1628023019e 0x139c21880e909e6 0x3401482b10f56 0x3b407582d28047) (w 0x1b161588319169e 0xb1406780d506c9 0x1eac36282b10862 0x340f880290a2e)) (q (w 0xe642018c0086cb 0xb140148b670876 0xa415884990912 0x1eac23888f88f27) (w 0x2d6c3834471801a 0xad23d7c061011e 0x1ebc3d682b586ba 0x844106854f06fa)))) (q (q (q (w 0x2843d7420d842e 0x28603887e306fa 0x15042a2862318b1 0xad2050c0a103c6) (w 0x2843d680770376 0x4cc09a877d041a 0xf542a380310656 0x1d1427384c107c6)) (q (w 0x18cc3f984d502fe 0x111423888a70fee 0x24945b386cb0196 0xd9407680eb0f26) (w 0x1b143fb86330fe6 0x251439286630046 0x343d582b109ce 0x29e40f880290a2e))) (q (q (w 0x1fcc1b280ed0f26 0x7c436287f70c66 0x1e343d5851709ce 0x854187800d0052) (w 0x2860f0833c8047 0xb4a106c02f10c9 0x17ac10a421181da 0x25c43ec40238046)) (q (w 0x3401182158f9a 0xd8c3ad8652842f 0x156421880e9089a 0xb4e1a78b68856b) (w 0x1d14177895f0426 0x394383430f801a 0x5ec09280790657 0x343e6844508d2))))))) (q (q (q (q (q (q (w 0x24944a280cb0e4a 0xad4187878d0562 0x1f3431c848f042e 0x8c014800d0c76) (w 0x1e045a787ce842f 0xc3e43e878e856b 0x24ec19ec9710fb5 0xad4187c48f061e)) (q (w 0x3a4014862f01f6 0x1f0c35c87ca856b 0x11341b5820e8983 0x1e0c1588925019e) (w 0x123c00481f112e2 0xdae218802901d2 0x8c15a80fb0982 0x1acc3e242b5842e))) (q (q (w 0x1f3c1cb85fb0ca7 0xcf2331c2f90f86 0x198e33186b39166 0x17a416185190c15) (w 0x80e101860c8bd3 0x1f3c15885fb0bd1 0x17a621887810f86 0x8c0148663061e)) (q (w 0x1bfa187c2b5042e 0x24940658b4b01ca 0x123c17c802912e2 0xc3c31784c10cc7) (w 0x8e10b8023056a 0x201a15ac06300f5 0x17ac011430f82f6 0x9bc0f74023842e)))) (q (q (q (w 0x7c41b8820e842f 0xa406782b1091e 0x1b2e4a5812286e3 0x249421883710899) (w 0x83a1b8c029091e 0xac40f8837101da 0xa42478925019e 0x1264244866e86e3)) (q (w 0x1ec663885848f5f 0x66c3ec8b030fc5 0x88410c85590aa6 0xe40ef832303a2) (w 0x1d1409180d90f5a 0xbbc3e68189100e 0x1f5606c892a8f77 0x201c3dd80710f5a))) (q (q (w 0x1eee17787cd0312 0xca417588130fc5 0x3643d680390622 0xbbc40386110246) (w 0x26d43f140398fe6 0x1e43838299072e 0x1fcc50687d90072 0x230439281890f76)) (q (w 0x17ec17787cd01f6 0x1b1201cc029001a 0x1e345a785fb0406 0xa43d581f10072) (w 0x1f243fb4039801a 0x1aaa101c00d0072 0x3a426a800d1702 0x1b6c3b387d885d7))))) (q (q (q (q (w 0x1fdc3e6802305d6 0xbae006878d0072 0x2e043ec86130fc5 0x1fcc1f483ed0d72) (w 0x219c28585690a8e 0x8c175811709aa 0x1c940c480390fee 0x1f34218802913a6)) (q (w 0x45e10180e9001a 0x1ada175c32711b5 0xd4c22080cb0b42 0x201c1a582130fb2) (w 0x1f340c48bdb0862 0x10643be4569801a 0x1d14018850d026a 0x1f62309c18917b6))) (q (q (w 0x16b42eb88970b12 0x184c240854709f6 0x17340e88569023a 0x13ac175823f0862) (w 0x1d143e6818909aa 0x1e4c1074569801a 0x1f641b280eb01da 0x1eac15881f10db6)) (q (w 0x15a400687f30052 0x1c9401c87f70046 0xa4101878d13a6 0xe608b800d0862) (w 0x11c208bc4d515a1 0x33c22687ff095e 0xa421880e9124a 0x22cc3fb4203891e)))) (q (q (q (w 0xd961778834841f 0x15142a083f31859 0x153c0928b6f0416 0x24943f180cb02f6) (w 0x1c941b2878d06e2 0x83c44b89350fb2 0x10c422284690406 0x139c00680290f56)) (q (w 0x42a01cc039091e 0xbe433e410b83c2 0xd12105c0390407 0x1a0c3ed434585e2) (w 0x17ac10582f10df2 0x8c45843658072 0x2d545bb436586ca 0x1be43eb87db0f06))) (q (q (w 0xbe423385f90ab6 0xdba1b8c0390046 0x1f843918b8101d2 0x11c635c80d30196) (w 0xbe4238830b0e35 0x45a185c02901a6 0xc2c4e989250ba6 0x119c2f585f90aaa)) (q (w 0xe4011843105f2 0xd941b8802909ce 0x26840e140238416 0x155417881e10142) (w 0x45e26a8b568143 0x194a050c5eb0141 0x1f3a0e1c5fb1166 0x17d20e1c1c30b9e)))))) (q (q (q (q (q (w 0x2840e1820b865a 0xe401482bf088a 0x22cc10587da8143 0xe42f580a10f86) (w 0x2cd403d40a18046 0x2e041b480e90882 0x10c43e282f906a6 0xdac33141c38052)) (q (w 0xe44b881c28617 0x17a439584c08387 0x70c4b885170052 0x17ac3e141c38072) (w 0xd942f5830a86cb 0x28401180390386 0x65c0cc821a8047 0x2860ea8bea8073))) (q (q (w 0xcea0e1c1771531 0xa7411f430b82ee 0xabc0d6429d8546 0xc4c18b8bea8677) (w 0xdc648a854886d7 0x25120d7c313035d 0x119c28744718562 0x15a614c89b48983)) (q (w 0x8ca2e6c00f0695 0xfa4286423381da 0xc6461f45e987e2 0x194e02c89148c27) (w 0x18a2331c4111351 0x2a8a33ec62707ee 0x25c11f46839736 0x112e076844a8d57)))) (q (q (q (w 0x151235bc05b0a89 0x2243be43418682 0x1b160a98157026a 0x24da36dc3190671) (w 0x186630e8619062a 0xaea37cc3570be9 0x174c28842bb864e 0x16e62dc8626864f)) (q (w 0x4aa3b3c4c904b9 0x27523c9c2f301f6 0x1f263c087bb85e6 0x1ffe23381890a21) (w 0x200a2dcc67d0b71 0x11d4484467d8b2a 0xb0a23ac32d01f6 0x37c4814803833a))) (q (q (w 0x201e03281fe900b 0xdc2409c06d0f59 0x25e04d80970502 0x2ee204dc4d708bd) (w 0x18cc5db428185de 0xd1e1a3889086e3 0xb4240ac009182d 0x15ac35142d1802e)) (q (w 0x19f62b6867c8d47 0xc204bc279012d 0x74c5d9403182f6 0x196e0be865a83a7) (w 0xd62168c3a505a1 0x1fbc011435981b2 0x207617c8ba49033 0x76a321c4c90c85))))) (q (q (q (q (w 0x168a411c357135e 0x4d40b445a39912 0x20ee0398124906b 0x1c4241ec41b0a19) (w 0x34c38e483f81a6 0x19b633688a0908b 0x1444285841f0c85 0x21761df834a909b)) (q (w 0x6643a385a70a81 0x78442f82e290c3 0x218e0c480e690bf 0x1d3a354c0f90d51) (w 0x69e0d382c90352 0x7620d4c1050dd5 0xa1c53841d9808a 0x223e54981fe90e7))) (q (q (w 0x5b2249c31b0925 0xfac05c4891812a 0x8fa457c09502da 0xd343cb48b184e2) (w 0x22e615982c4916f 0xac40d1819d031d 0x1bc20c7c2cf000a 0xe5a462c2950532)) (q (w 0x2d246dc2ef01ea 0x3b44ff48e5811e 0x23b63508a6a81db 0x20c2477c1ed05c1) (w 0x24c41348f381f6 0x240e1588bae904f 0x22bc0b284e502d9 0x131c54644e58126)))) (q (q (q (w 0x24160e789ce915f 0x143a485c4c70c51 0x125427a491189a2 0xa8411f44098812) (w 0x7660ec81fa892b 0x1fe2156c24b0559 0x300a48cc93d0bbe 0x9ac53d4927839e)) (q (w 0x24f60368122926f 0x158a4a5c28b067d 0x1c9a2b1c56b0ada 0x634284495182ea) (w 0x14fc48f854092af 0x258618d8336923f 0x24624b5c9870715 0x5dc3764987896a))) (q (q (w 0xc643a5498982ea 0x11ec25149978ec2 0x53c1e084fb1333 0x158a4cdc0bb02ae) (w 0x2b122b1c7e7081e 0x17e43128457167e 0x268623084cd0c62 0x253a4d1c1031561)) (q (w 0x12b430f49a982ee 0xb8422d8311135f 0x15bc2b68530936b 0x26f62d4853e8adf) (w 0xd0a4e1c1c71921 0x63c16143438012 0x2d04284418f8562 0xee42c249c589a6)))))))) (q (q (q (q (q (q (w 0xfe4027809c8773 0x13e08a81691082 0x150429f805f03d1 0x27361aa844087f3) (w 0x253a4eacb3f0701 0x9fc198494f82e6 0xd8c2c889a493bb 0xfa400d838093bf)) (q (w 0x27b62658b4693c3 0x27be2d883750a7d 0x23324fbc1af066d 0x32202fc77300be) (w 0xd3422b49ff8212 0x169c30d86d09403 0x7941734a038b22 0x2856233805683cb))) (q (q (w 0x25d24c7c467131d 0x9dc0f6882f10c6 0x119c10182e505ce 0x232c293482f85e6) (w 0xb24162819b0bc2 0xe6c1df85bc90c7 0xa0403b88b68b7b 0x236c17781e1043e)) (q (w 0x22de24f83ac8503 0x152201cc55d0071 0x17ac39d48cb8332 0x25d63a188a911b7) (w 0x280a50bc6130d99 0x64009801d0632 0x21c2501c73d0bf6 0x4c00e86e105e6)))) (q (q (q (w 0x280c4ad48718032 0x66439e85450a82 0xe2501c747046a 0x73c39482f918da) (w 0x280c5aa86d3115a 0x17b437580fd10e2 0x1d1c00c8013003a 0x40c438403992c6)) (q (w 0x64009801d0dc2 0x1b4c2ae8a1690e3 0x64009801d16aa 0x15544ba86cc9407) (w 0x74501873d0aa2 0x1cb24bac0190026 0x1d1c01c89750bda 0x1b3201cc87112c6))) (q (q (w 0x1cfc1a980230e66 0x7400980190dd6 0x1d142f680390e6a 0x13d201cc74511b6) (w 0x103c5c7848f0666 0x1d162108b528e67 0x1ccc438c8370e6d 0x1b8418c88610e86)) (q (w 0x4c00e831114b6 0x6642a085910032 0x22de25088b68e67 0x23dc396889703ad) (w 0x120445b80211842 0x75e00c8013003a 0x228c2c685270e75 0x14241ff842110ba))))) (q (q (q (q (w 0x1334231818d03ae 0xdd41b18197045e 0x1bbc2a2823512b6 0x15042c8874316b6) (w 0x64009801d0332 0xe243a0873a83af 0x65c20782050b86 0x15141b181d70e6e)) (q (w 0x1ccc4eb88610e86 0x1cf40cc85410b22 0x66400c812e83af 0x1cd2097c73d03ae) (w 0x10041a341d7801a 0x225c1c4806700ca 0x1b341a98a2711ba 0x18ec2df85530692))) (q (q (w 0x1cfc273848f0c4a 0x232c36883630be2 0x7400c80130e7a 0x1b442708871025e) (w 0x7400c801303ae 0x8be41484be80cf 0x75c03388b310e1 0x4c43789a680cf)) (q (w 0x1b821a4c463088a 0x275c188831914b6 0x66400c8013003a 0x15e42a7873a8b1b) (w 0x103c32e85c30e52 0x169c1a487430e6e 0x4c00e858d0da2 0x117a1a4c5910032)))) (q (q (q (w 0x2b141a4458d90de 0x1cf409780670032 0x3401c406783ae 0x1b3c4b88870825f) (w 0x4c00e86d70bde 0x75e396812f0032 0xd2626b84dd0759 0x1264244859d045d)) (q (w 0x21f44eb87fd1166 0x1cfc3988ad90e8e 0x66452d83110206 0x6400986d700ce) (w 0xf6c1b944dd803a 0x312c1638295071a 0x1a84031804b0dca 0x6740bd81231126))) (q (q (w 0xb6c43c831310de 0x1c2c61f8ab3115a 0x1e7c06580d301aa 0xac4009873f0e62) (w 0x17c436682fb039e 0x137437082bf00ce 0xdce00e80190026 0xac406780d50909)) (q (w 0x19c29481ea890b 0xcc427080fd0736 0x1b5c11a84dd0476 0x4c00e8039025e) (w 0x1e7c37041eb8032 0xcc600e80190026 0x6b40ea8a3d05b5 0x1cc434d86850c8a)))))) (q (q (q (q (w 0x13843d046e58e7e 0xcfc0b8886f0e17 0x6400e80130dae 0x7560ea84848e67) (w 0x1b94189873d913a 0xdcc0f887310486 0xcc406780d510f2 0x1b8403382b11566)) (q (w 0xe409781d709ba 0x1cfe00e80190026 0x1cfc5ae87330da1 0x137437081eb0a52) (w 0x7401c8067025e 0x22b2399c0190026 0xcc4398831903aa 0x75c26e86e100ce))) (q (q (w 0x640098039025e 0x1e410e41d5803a 0x1cec04e85590552 0x21bc60984e102de) (w 0x1cfc19b83130dca 0x21e439981d50da2 0x2acc19880cf01aa 0xe7c1b981f103d6)) (q (w 0x8d40cc81970736 0xac436b80670476 0xe409784dd0dc2 0x75c00e80190026) (w 0xeb41c0809a832f 0x19d40b741998032 0x1b441a48199074a 0x4c00e83110632)))) (q (w 0x1e7a0ccc23b0032 0x21bc0cc87310e7a 0x75c26e86e1032e 0x19c294812f0dae) (w 0x64009801d0072 0x27 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,67),(5,140202632208495),(6,991319),(9,163),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,11342266455),(20,11342110772),(24,67103500285673813031698580),(27,14647012061239258005510),(30,136349911867512),(39,537323407446474334105320423561),(43,1013428675763691668),(47,1148550411634647175),(61,6789077433842454142997),(62,17614319690372888063741565640026431525),(69,17114603735),(70,62129789771824),(75,127007955738767),(77,1148538315932745878),(80,17614360195764928077432756408097587204),(83,55617339886204343890264127),(97,876645),(98,828762948294164630),(99,972878685320405128),(110,62128782958640),(114,6510313489),(115,98966516703367),(118,391843407506776071),(119,110621398517234025747824702),(133,9187518997881305768087),(139,9445881507354093748381),(140,77380144799411771899764896),(156,999920078253432979),(158,6778429481),(161,56631426015279),(162,1008892638194090080),(172,1148541056724680744),(183,67103426624814250410000526),(199,2150150837085366486082543937536004),(200,10847144907794660253702),(201,131399223705680),(202,43985162919943),(208,1153061707239252167),(210,6375989316),(211,32040260759357278010900486),(212,6752319061932744146996),(213,10773132750418941878276),(214,10773348923201055662084),(215,1819512527802261548),(222,828761848849604741),(224,131401304367238),(225,6510329873),(228,8523825199),(229,68010231742057156204273716),(230,981897982156111924),(232,1085469776657326242),(233,56628540219439),(236,727939572700668332718904606729),(237,549700692219197857197966205078),(242,1040432681274695830),(244,819750800968704134),(246,1035923583082487942),(247,1035927981531652230),(250,1040492),(254,216195324652478471),(257,136905372737705),(258,7584129121),(259,16039944209),(260,6778707988),(261,17114800311),(262,29139541327877),(263,139654620708961),(264,16617114680373791671879261082035085330),(265,1085493417432424617),(266,136354744500344),(267,1035927981732978822),(276,70125224696540859104305316),(277,10625756954563132489737),(279,262472306053458114634320543810),(281,463918595878346759),(284,91),(286,69825297244231),(287,102266259734690),(292,1013431426018943123),(295,9445818464106941382829),(297,1148550411231920273),(298,47834259185671),(302,981897982156013608),(306,30239925592079),(308,999885439275024526),(313,4564057206446336809721012212007047),(314,1144046262788145329),(318,10256777048639016419346),(320,8560329682331811217570),(327,574473093789347045242760929446),(333,1153061708514443439),(334,837766848812695697),(341,126457663250575),(342,1080967826297438376),(343,1319612968828518444),(346,6789077411849335644169),(349,140200551743650),(350,12027736550504854511622),(355,495452588557656105),(360,999912927468421255),(361,1613921),(362,69826572550191),(367,67627347927078),(373,9408839379524223475862),(382,572013782222954537),(383,1044961020785426485),(386,103915929829531),(388,104466222637213),(389,62128917037073),(391,828755250706038917),(400,8254824484),(403,77379554481080115716161564),(405,1116971880478941276),(407,631416522281496055744790970503),(413,262473513614020486333089488900),(414,139653278580833),(416,9372026980913873535142),(417,3911128621273931890692),(418,1121523315171057833),(419,3911083585281550499844),(421,13691822212),(422,896305396087570564),(427,105015642783906),(428,999920074294010003),(429,59243416400319521383055493),(431,15302492357),(432,1144046262788145326),(434,136904230862944),(437,262463237929061735117369688068),(439,9187491959789122142356),(440,1148550411231879313),(443,999917878962151559),(446,126458200178887),(447,1121523314164293758),(448,126457663250566),(456,126457663250599),(458,594281345004011761899538546821),(459,1040432681274646678),(460,15053020595190753755202),(462,923326993851793540),(464,3911115110478472429574),(465,932334193106534532),(467,69825498636320),(468,986377388634980484),(469,6715317466501063868470),(472,6174449700),(473,140200484135007),(475,69825498636310),(476,13429734148748914237484),(478,56631627382820),(481,9445818464106941358256),(496,69826572378191),(498,14315123785353289572356),(499,55617339886213690410459230),(508,8781695141205104771240),(515,62129185718349),(516,53331481591837),(518,495452590638030889),(522,508960090381090833),(534,131956429430928),(535,6778658893),(539,884827),(547,136354475212901),(548,9150620954450769625110),(549,423386199232012295),(551,122602056810576),(552,572019281995948094),(567,34088551882793),(568,3691421725),(569,62127776063527),(570,9408920467961177104544),(574,9999654962),(578,25994340371185673940672518),(579,572010485097168925),(581,14831886423),(585,69827176570927),(586,8892168410377017901201),(589,22542538678277),(594,15034196124),(597,118210252169255),(605,69824827482167),(608,9445854485756463677600),(609,311992929939422362203222278210),(626,42207532655818064223487422742362464392),(628,3959857188),(629,9445881505701805949078),(630,140203236507823),(633,136349576364152),(636,43985163067409),(650,16108069005),(653,123152013983796),(661,1153061707239112815),(662,1085495069048692902),(669,56631425835015),(675,9150598491985956544632),(689,16107004001),(692,69826572509201),(695,7181492262),(697,77380661294707545201705110),(698,77380144857964065150337196),(706,13429734148748914294828),(710,999917328064872534),(711,130307430383788),(720,14831886418),(721,311994441502579288907440308268),(722,936835043887792261),(732,9445881515601101832366),(733,1144045712428294318),(734,5152328797761643523429053203087534),(742,13691822215),(743,6778789975),(745,10805313564),(756,9445746396615621009568),(761,9150598490336890331256),(762,16711663799),(770,9408654724793481052317),(771,10804756496),(777,572013781216305193),(778,1116978477548740695),(780,314473646016437503046470615084),(798,1751936540138848260),(799,53332622442525),(800,1769950938648330244),(801,1117016417612955768),(802,1787965337157812228),(803,139654687866980),(804,1751958533056086060),(805,1823994134176776196),(806,7969822195093433647249),(807,1842008532686258180),(808,663629),(809,117661570228367),(811,1153061706366836926),(812,14026309640),(813,779215654804922503),(814,62129789599785),(815,3252501),(816,1008875592206434356),(817,53330877685777),(818,1613916),(819,3186967),(821,9445746397716004733009),(822,76774980719650129333895310),(823,262470492037476332793191841836),(824,3350807),(825,1013428675763576967),(829,9187564043776003080376),(830,279808000370424893023302664236),(831,1026903737162039396),(833,72241878051673468302590086),(834,3252517),(835,6789217066326187851933),(837,3350821),(839,1013428675763404936),(840,16107003945),(842,8191210140627708829838),(843,1769972931565568044),(844,14352044320389790793794),(845,1783483730447679532),(846,14499618272979467206722),(847,1819512527466643500),(848,1842030525603495980),(849,34156176199688194714189870),(850,14942340130748496445506),(851,1121495269436481588),(852,98966181019700),(853,837764099563708551),(855,3252551),(856,218259904036963),(857,17047519329),(858,14610298737421724516418),(859,1044962120431755399),(860,925797),(861,2271892347914856037619194541916176),(863,972895729294057607),(864,136355548954725),(866,5030582337589516297595698224988280),(867,11073396786),(868,80273342496875),(869,6789122477538799124550),(870,756685010740740136),(871,1026900988382969956),(872,1143994578694602878),(873,1080944183911415920),(875,963850593599782998),(877,8523276320),(879,851279847053607069),(880,819735405523927094),(881,7248191508),(883,1035908187637710950),(884,1008886589873487968),(885,810728206269186100),(887,657604719426961424),(891,572013783363805225),(892,136901479989410),(897,9150292210922579591288),(901,77077876473534115019489430),(906,55529901039652),(912,1044962120432017543),(917,140204444623079),(924,118209849516198),(930,8302034751047588880529),(935,262463237560086321246666539012),(941,1148550411701772486),(947,8302039249149591093288),(953,1148550411634647238),(957,72845344589573134576918664),(958,1117012568181407864),(964,9408915964910768808070),(969,1121515066753286280),(971,1044962120432017577),(973,77380144857964065217847501),(974,118209647952019),(975,3691421716),(976,77077876473537963310186646),(977,101167351906336),(978,62129185357841),(980,7584129041),(982,1116972980930379896),(983,32039965665502441817620524),(984,277331515939669825596911108140),(989,1121515066753286292),(996,75263897385221178379730998),(1002,10537320595),(1007,9408839390521353044118),(1012,490917101146767368),(1014,572010485164728400),(1016,62129655373895),(1020,56631157776466),(1021,1783483732796751938),(1022,8523595838),(1023,9445854485756329459869),(1024,7248511044),(1025,29140413947945),(1026,8117414157133615865989),(1027,26391030841351),(1028,113260906021007),(1029,1148536666665377990),(1030,30240126869509),(1031,1148550411231936695),(1032,105014636109975),(1033,9150242665829321703544),(1034,1918587497101152796676),(1035,1013432525396541492),(1036,139649319157847),(1037,34088551882774),(1038,1153058409375604905),(1039,14899937495),(1040,1121523314164293729),(1041,549700692145365843807141281937),(1042,60480052568134),(1043,77077913186856835860447377),(1045,101712879058984),(1046,53332488618013),(1047,75264524637605815765074070),(1048,1148519072331514006),(1049,6778290196),(1050,8191340761509778399382),(1051,1843415),(1052,101167351906367),(1053,7969714098256210960517),(1054,77379554490089513927573649),(1055,819740897712709653),(1056,855770251199168654),(1057,833251701023899676),(1058,1035913683047718933),(1059,7248511027),(1060,30240126828564),(1061,827421),(1062,633900262407274882162121506936),(1063,59848580340445931772117127),(1064,279253417023840293),(1065,12818186272),(1066,17114530007),(1067,3252503),(1068,101708449873960),(1069,77077913371508819166044296),(1071,77077544224957611994587298),(1073,1044961020785106964),(1074,4563836948),(1075,1153061707440652496),(1076,7305658333200229924999),(1077,17114259637),(1078,999453),(1079,10134519894),(1081,69822142816288),(1082,8523620381),(1083,7584096288),(1084,3691421732),(1085,55529028624425),(1086,1040476),(1087,136901613240372),(1088,69822679760934),(1089,8855473082259450224692),(1090,55528894382121),(1091,7969822190145429897349),(1092,628941247698974383220416757902),(1093,13540387581146570522690),(1094,2271904730338006202848682145497134),(1095,6789226060323517440008),(1096,8191286718314249896081),(1097,17614360195764021198591594200123359236),(1098,8302007711854417330324),(1099,6778749010),(1100,6778789970),(1101,495452588020785190),(1102,34088551882790),(1103,463926291520200745),(1104,76774980719648480066453646),(1106,6174728260),(1107,6308945990),(1108,62129185398825),(1109,8523710556),(1110,69822679785510),(1111,9445881516150925041883),(1112,860289795288826018),(1113,1040481),(1114,140754603065559),(1116,3959857172),(1117,7248601189),(1118,77380144857964065150599372),(1119,14966907031),(1120,5838905373),(1121,8892267485169968095374),(1122,92368641335345),(1123,8188207149),(1124,572019281995743291),(1126,1148550411634647206),(1127,136901278072884),(1128,999521),(1129,136903559774294),(1130,495452589698629654),(1131,50581091942420),(1132,8301953676907440742550),(1134,6778568712),(1135,69825498636358),(1136,972878684649226273),(1137,125356405727284),(1138,7674566190327542120583),(1139,125356539945014),(1140,8187953229),(1141,810727104274112564),(1142,277332120402588641210264829996),(1143,569509848836932694865106616454),(1144,7248510996),(1145,140200082071718),(1146,77380661380308377741394082),(1147,753747),(1148,753732),(1149,140202498285725),(1150,9445881505701738938530),(1151,122060287959063),(1152,62127104729096),(1153,463901001746030614),(1154,463926292795285545),(1155,53331817504836),(1156,140203706269879),(1157,1153061707440677054),(1158,6510329888),(1159,13221199954),(1160,77380661308242536427020448),(1161,819740900598718518),(1162,117661570228358),(1163,30240126844950),(1164,572019281996005463),(1165,569519521424225365397653946518),(1166,7674633757517434462344),(1167,1071984270166900942),(1168,62870636653085369849487502),(1169,753715),(1170,6174449684),(1171,495452587550908438),(1172,72845455256526777146785932),(1173,86321730322579),(1174,140203706269883),(1175,136905304703076),(1176,594278926303732229409510375560),(1177,8301863581822464721032),(1178,53332152852509),(1179,38085258972461381534007340),(1180,8523595831),(1181,69825498636343),(1182,6789122477538799657095),(1183,91817744195637),(1184,14497275999),(1185,5503164436),(1186,3557179421),(1187,66497856833787026402869393),(1188,54407786769205916978675764),(1189,3020234784),(1190,1013430327178879174),(1191,2751701009),(1192,1144000075715584033),(1193,62128917299292),(1194,572019281996030000),(1195,8302034753247350751377),(1196,17114267831),(1197,1144046262788087982),(1198,83018967040070),(1199,9408668240540165488790),(1200,8523218991),(1201,17114800343),(1202,6778667028),(1203,1040413),(1204,109413756493959),(1205,1071983716047814664),(1206,824251100920053800),(1207,633902378027517761154865971345),(1208,827489),(1209,104465886945446),(1211,4685981961960171290686),(1212,8523726942),(1213,77380144799411771631329440),(1214,9445746394417134698656),(1215,77380144799408473029337248),(1216,77379554463061318959366301),(1217,77379554476576516559077533),(1218,8188207205),(1219,572019281996030039),(1220,85771571437601),(1221,1810559),(1222,972878685320429701),(1223,1121528813870391480),(1224,62126970511368),(1225,62126970707985),(1226,6778667037),(1227,1144014372185038888),(1228,123160135041179),(1229,4401748402645823513273701432918152),(1230,1080981565830127687),(1231,56630687973398),(1232,1148554809278390456),(1233,140202833797303),(1234,74962256325247207124304038),(1236,6509895697),(1237,828762946817564807),(1238,1040432681274491015),(1239,122604070223934),(1240,884765),(1241,100617462079638),(1242,534855083523314634201018392686),(1243,1148541614534877334),(1244,77077913146324988097437841),(1245,572019282331623472),(1246,1085495069048955078),(1247,140202631618623),(1248,131951059410985),(1249,2150098843603716459575852614696964),(1250,68010194893606654997430422),(1251,62129655119889),(1252,1013429776952729733),(1253,72846082459336082153635976),(1254,5503090693),(1255,56631627538470),(1256,1080961229026295973),(1257,5503361053),(1258,8486502191785355886791),(1259,8523726910),(1260,140754602934335),(1261,10773389486384832880644),(1262,1144045709810942134),(1263,74962256302693472711598151),(1264,1035947775090065607),(1265,7583637536),(1266,62128917086216),(1267,495452590436704297),(1268,7584178224),(1269,118207835963539),(1270,77379554463065167384281233),(1271,1148545463832207567),(1272,6510305348),(1273,463924642386993193),(1274,140754602877118),(1275,1819512527265333292),(1276,8191210140627239051399),(1277,62870636594536924620849285),(1278,69822679752751),(1279,968374535534575763),(1280,67103352950414751847989380),(1282,7584145509),(1283,67103352923392055109140628),(1284,6510215200),(1285,107),(1286,8523751525),(1287,876636),(1288,753723),(1289,69827176046639),(1290,1121520014622908564),(1292,118761685827767),(1293,7248584796),(1294,13355319304),(1295,140754602934455),(1299,827469),(1300,56631425687559),(1302,59380540940324),(1303,56631426277455),(1304,140754602877111),(1305,77380661380308928101482672),(1306,59380540940356),(1308,8523595835),(1313,8188108845),(1314,8523309088),(1315,4021845122763840700453),(1316,7248584772),(1317,1004420926618452022),(1318,1769964133459124242),(1320,1026940575633997924),(1322,6174416941),(1323,9408956497308086419646),(1324,1148550411634589886),(1325,118210252169382),(1328,1153061708514443471),(1329,8892262985418631422092),(1331,15053020599040051101762),(1332,2271899778577775274351287710793772),(1334,9445818460806795624557),(1335,1819512527466668073),(1337,1085495069048758447),(1338,981902380337037398),(1340,753755),(1341,38085074311363111413989420),(1343,91820294217736),(1344,745540),(1345,463926292258414633),(1346,67103352950408152362049574),(1347,999917878961037335),(1348,13221019656),(1350,1153061708514517214),(1351,1148554810352263390),(1352,794691),(1354,1148539964663324862),(1355,1080987069898653895),(1358,122060219670551),(1359,1040450275608019079),(1360,1080983771162443888),(1361,8560329690579020873862),(1362,9445881515601102094542),(1364,9408924972660719100111),(1365,66498484090639526938181777),(1366,8892267488468502978700),(1367,6493974569610130817159),(1369,56628540227631),(1370,463901001544548359),(1371,56631426146372),(1372,13355319364),(1374,1941596),(1375,1148538315999994054),(1376,88255311515560969450618884),(1377,1148554810150944999),(1379,6510329885),(1381,9999671349),(1382,69826572509278),(1383,827484),(1385,69521204589668200392867988),(1387,8892375604549394137252),(1388,140200014823574),(1389,7584129116),(1390,122060287959223),(1391,7969822201690503389317),(1392,1035946675980648582),(1393,6198763614035793461288),(1395,118759605018759),(1396,62129319985231),(1397,972878685320413319),(1398,972895729361354900),(1399,62870636653085369849487496),(1400,756691059061342248),(1401,1121527164670107745),(1403,6912983127),(1404,6789122481387224572037),(1405,450660955346235410771977764998),(1406,9445818464103182475345),(1407,1121527164602982497),(1408,6778798116),(1409,6913040420),(1410,1035925232349929606),(1411,6174384160),(1412,6376087572),(1413,1117020816129425449),(1414,69827176546359),(1415,7969822195093433720965),(1416,16711925975),(1418,12819243040),(1419,572024230469156913),(1420,549493036112338997),(1421,6510067741),(1423,972895727750643848),(1427,1035949974583173326),(1428,77077913344508114605703313),(1430,1564720),(1431,8301967182757513920662),(1434,9194487876),(1435,122060220711095),(1436,9445881514501254799550),(1437,9445881516150522241214),(1438,3221463057),(1439,122060287959175),(1441,77380144857966262831538351),(1442,1153061708313141438),(1444,118761685901462),(1450,69826572509239),(1451,9445746397716005191837),(1452,8301958157414907936913),(1453,7584202769),(1454,8523276336),(1459,1842008535035191302),(1460,794692),(1461,549711270947254737214635131022),(1462,999917878961823879),(1463,74961665921323516776595604),(1464,6510329943),(1465,1013431976379072695),(1468,6174384165),(1469,131957436235919),(1470,50581092057133),(1472,6912925718),(1475,828762948495548566),(1478,1153061708514517182),(1479,62129789739056),(1480,6510272532),(1483,1148550411231936702),(1484,140202162503791),(1487,1035946675980648595),(1489,140754602958911),(1491,9445746396616225054880),(1492,127008022913193),(1493,828755250706014353),(1494,6778749015),(1496,34088820334630),(1498,140203706269759),(1501,1144032512986611838),(1509,14315123789751604518916),(1510,7969961814929628725395),(1511,9408884439712303276198),(1513,123155436830816),(1514,6510329936),(1516,1148541614467629206),(1517,77380144799411770892746909),(1518,8191327264454791561351),(1519,122060287959187),(1524,1116979029250982008),(1528,8412679160296561352741),(1529,262470492037476332792856092678),(1530,247607957088679772347728805894),(1531,7969822195093433663633),(1533,1008926177124515936),(1538,999917878961954963),(1540,8560118009301034123397),(1541,8744747577974843482260),(1542,572024230469533775),(1546,1044962121572753543),(1549,119687567288493311217205314),(1551,6174449693),(1552,434205),(1555,130857386434599),(1561,454892702644117512),(1563,8187994189),(1564,122407539720160235898421252),(1567,463904850171043881),(1569,69826572509246),(1571,9482743478550794068183),(1573,463901001410486280),(1574,55528894308372),(1575,827483),(1578,963883583311110295),(1583,9187491977934352736390),(1585,7969961814929762943112),(1587,534850247008262334054359171206),(1589,140754603065407),(1591,2150098843603384418180325745795078),(1593,968375085693042824),(1598,12349530278),(1599,262463237744567271133242507268),(1601,56631627259945),(1602,3173137230899041058820),(1603,123709555400902),(1605,55531914207237),(1607,8523726907),(1609,62129655382057),(1610,7583809577),(1613,884795),(1616,7583809581),(1619,262474118076930293647676858374),(1620,1564704),(1623,12752183477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fa00cc0cf006d 0xfa41c0401d886a 0xd442be8800806f 0x19e1e0850a8073) (w 0x4be24e88f71285 0x2d720cbc43b0c1d 0x6662fd8319162e 0x321a0eac5e91229)) (q (w 0x1ff436841d788c6 0xd3422f84ad09c2 0x7ae222886f0026 0x2fec11ac40f17a9) (w 0x43c22f84ad099e 0xea436883190dc2 0x4c1ce83a3069a 0x138422f41eb83d6))) (q (q (w 0x7ac222886f0477 0xe20f5c013069a 0xd342c640398932 0x100c1174331888a) (w 0x9ec1b043498816 0x45a13dc5450a7e 0x1b2401143738c62 0xe741d181eb14ea)) (q (w 0x29421cfc0130752 0xe7c36688a90bd6 0xe741d185ed0dd6 0x1eb21cfc0130752) (w 0x7ac53a839f001a 0x4c1d483a3073a 0x134c0c182d0873f 0x13763198a8c875b)))) (q (q (q (w 0x163606e859912f1 0xb0c16280d50359 0x38c36b42b38566 0x3fc36b459981b6) (w 0x38449945e981ea 0x1cc03686d68ceb 0x1c403b86d68d93 0x1cc649188848dcb)) (q (w 0x2e3a399c3751379 0xfbc059473d852a 0xa540fd473f8176 0x1d0e2f089848e83) (w 0xfde29f83f708ad 0x116a35bc6b71545 0x91419f4747898a 0x20a62bf860e9003))) (q (q (w 0x55a1acc17b06b1 0x17e2182c151060a 0x141a42ec6350aae 0x21a2430c4190c6a) (w 0x23c44484e504de 0x13963198a3284df 0x1946247865109e9 0x20b2437c0f708b9)) (q (w 0xf040e64871892e 0x205a444c47907d6 0x205e2858511083e 0xcd2451cbad0ed1) (w 0xa4c43e87791746 0x1bcc24f870f02e6 0x107c20c8425039a 0x205c24082030e92))))) (q (q (q (q (w 0x21fa19ac4670306 0x2eb43b6487f9272 0x1da43bc887f10ba 0x13044be8867095a) (w 0x119c40b8481066a 0x17ac2b043358306 0x1db2014c0290ac3 0xcd4014854d112e)) (q (w 0x1da423385f90862 0x15e44554029906e 0x219c1ff8c92902f 0x1db42bc88170ef2) (w 0xcd43ba84670bd6 0xa62f880291056 0x20ae210841b0399 0x21762f58a0d0ed9))) (q (q (w 0xcd243fc8370ed1 0x2a8a19ac7750c6a 0x18c401448b7922a 0x1db42bc88ab0ef2) (w 0xa619a85eb0902 0x22ae0c489b10e1d 0x119c42e83730ef1 0x205c3b6485d8052)) (q (w 0x2174387849d0bd6 0x142c26688a2902f 0x127440b87790c62 0x119c42e870f1156) (w 0x17ac3b685790052 0xa6459e4029866a 0x40407b86ea866b 0xdba42ec45b102f)))) (q (q (q (w 0x64c2a448a381b2 0x4340838a008327 0x220c39e410788b6 0x107c0e6473d8eea) (w 0x72c28548ab8832 0x170a0e5c97f17b6 0x8b414748cb881e 0x236e09a816a851f)) (q (w 0x1722491c4230399 0x275455f428d851a 0x250e00687689267 0x4c4253497588c6) (w 0x1bac35481670276 0x2ac03980b100da 0x2452055c3c11112 0x21fa058c77300be))) (q (q (w 0xe94251413b801a 0x4ec354c427094f 0x21f43bc413b8782 0x120427f8a8d10ff) (w 0x2bea4bfc13b1112 0xd4c47189490426 0xdec0548389069e 0x26c0b3823f06c6)) (q (w 0x3f4496890909da 0x11ec2df85290e5a 0x10a41ff81870156 0x1de42d384a5074a) (w 0xf044bf84a31316 0x2a64a188890276 0xdc02e808f02cd 0x2ac04d887e8157)))))) (q (q (q (q (q (w 0x10740e6847b01fa 0x13d40b883c11112 0x2ae24083ff0152 0x139c05584a70851) (w 0x39c50340ab8782 0x4ee0eb80fd006e 0x4ea214c0e717b9 0x13ec0e588ab08f6)) (q (w 0x1dac27f85011112 0xda055c0a90156 0x2afc43f413b8852 0x2224240849f0276) (w 0x2d6a09dc5010152 0x1bcc40587791106 0x4ec0e6882b13c2 0x2a405587750782))) (q (q (w 0x2a454b84568153 0x2a605583c11112 0x2ac05484fb0d51 0xfb431240a98782) (w 0x2a605489428157 0x2a43bb80290ed5 0x72e1f4880a8277 0x2afc2138a8f006d)) (q (w 0x139c1e08889167e 0x2a43bb83a50276 0x10a424587688853 0x2a43bb85eb0eda) (w 0x119435387688853 0x2a43bb848108f7 0x1fb43b444298852 0xffc21487791622)))) (q (q (q (w 0x1ddc09d88890902 0x139c1e084a30152 0x164c4bb40a98276 0x10a65148ab48277) (w 0x122e26c84df0399 0xf4a251c0950399 0xc8c52d4087810e 0x1cb415082a7047e)) (q (w 0x12961a889068543 0x2392253c54b0e65 0x11c15e450180da 0x13ba312c389071e) (w 0x1d44fd46a78802 0x143c054850a8d53 0x1fb608482e68e67 0x2392399c1830e65))) (q (q (w 0x125c27a480b80aa 0x21fe04780b69057 0x1422444c24503e9 0xf3c28448ab8316) (w 0x9fc1b043cf878a 0xec1e5834a84ff 0xc0c12588b08077 0x231c2f088028697)) (q (w 0x73c19982dc86c3 0xfc454a43cb9896 0xe7c36948b1922a 0x1c861bd87208da7) (w 0x1c5a0f3c1e715b1 0x23043de48e5928a 0x1740f349078e46 0x24564ba877683cf))))) (q (q (q (q (w 0x1b4a4a1c9430eed 0x11b444641e783ce 0x186c13085c107c6 0xeec50583370c3a) (w 0x170643e85fb0c16 0x183c12f83b50cdd 0x2c1c508833f0672 0x2914204866e84bf)) (q (w 0x10262f08880876b 0x182c07783bb1115 0x183423685fb10fa 0x275c3fe83e30bf6) (w 0x222e07c893c81df 0x11341b183830325 0x64e291851f0bc6 0x1334226c18b1651))) (q (q (w 0x24f63a389c88a47 0x182a0ccc19901dd 0x1e4a4bac337048a 0x5aa4bbc18308ce) (w 0x40c2f4497f8266 0x269e26c8b108bd3 0x26f2402c1871009 0xa448a49bd8a96)) (q (w 0x1f7e27187de922b 0x23b21fbc37507ed 0x4c2b948ed8ada 0x208e0be88228ae7) (w 0xcc21e4c3c90b79 0x2d245694331895a 0x273606a89cc8b7b 0x97a242c0090909)))) (q (q (q (w 0x8a4109425f941e 0x10ec17f4229836a 0x302c18242ff869e 0x18cc45745158a2a) (w 0x137626a84dc915f 0x79a4eac41907f9 0x1b4a0f3c017001e 0x4d409889fb802a)) (q (w 0xd3450c86e09403 0x1f0c44f87c49407 0x17f4236860c913f 0x107c20c8a5088db) (w 0x55c128803e940f 0x285e1e083bf060a 0x20ba510c49f16ad 0x75a417c2f3131e))) (q (q (w 0x19c4be4a2386c6 0x132c2844a25899e 0xf7411e4a298836 0xf6c1ec8978847b) (w 0x28ce0bd88349457 0x72c2874a3789b6 0x142c1e0850e9477 0x19360c6864c947b)) (q (w 0x4aa51fc0fd0255 0x127c23f4a419356 0x73c3a04a45826a 0x25be2d3896e8e83) (w 0x2bca527c081047d 0x136c3144a538b4e 0x9be271826e94bb 0xe8252fc1811115))))))) (q (q (q (q (q (q (w 0x110c21f8433086a 0x21cc4a583b48743 0xed65638175096e 0x21ce23180f7136d) (w 0x110c4b283bb068d 0x126435d434786a6 0xf442c746bb8912 0xecc2e3425984b2)) (q (w 0x1f428f43b389de 0xcdc2ee85fd04d6 0x2341ed8c9b130a 0x15e4649842f052a) (w 0x182203ec7650ee2 0x1252046c5810932 0x12b43fc43d1854e 0x10be0bf898087b7))) (q (q (w 0x1dac247894109e1 0x3f418744958052 0x12540ba870f05f2 0x1daa187c0290ed6) (w 0x217224ac029091e 0xbe45fb451f861e 0x13c40b881770de6 0xa43b5849508aa)) (q (w 0x117228fc51f095a 0xc3e187851f102e 0x12b427089390ef1 0x147c50c87628a3f) (w 0xa4278876a8a3f 0x319a24ac4ad092a 0x202c1b1872d166a 0x1c3c211808311c6)))) (q (q (q (w 0x5dc0ba81cd0de6 0x1dd424a8171134e 0xa43b5851700fa 0x11541f8830f0e92) (w 0x1f640f88cf0a3e 0x1da401485cf0ed5 0x1f62f5876d00fa 0x11ea187c5e513e5)) (q (w 0xa43b5807d091e 0x1f62c889788053 0x2dca1f8c0811251 0x2b7222ac3750996) (w 0x11ee3b58463099e 0x1256014800d0eed 0x11ee23d851f8ed2 0xed61da8175090d))) (q (q (w 0x11ee23d88b30ef1 0xa062a781b50501 0x121e0f0883108f5 0x1bca140c28110bd) (w 0x1dd414282a30f4a 0x1db40f0885b0432 0x1606396847b0502 0x160402880770351)) (q (w 0x1440d44581890e 0x1da42bc81928353 0x1fb408881ea8327 0x216c3ba80e90326) (w 0x16040cd81b30352 0x121c140876d03c2 0x1cb442f872d08f6 0x7c442c419388f6))))) (q (q (q (q (w 0x18b20c9c2cf0326 0x19720d4c45f0a7a 0x1dd423d840f1732 0x64e0c987490a3e) (w 0x64c3b58915136d 0x296428f847b0206 0x147c23d84e108f6 0x1d220c9c47b065a)) (q (w 0x14d40e289730e7a 0x64c2df88830ede 0x1dbc2568acc8367 0x2cdc4a141eb8326) (w 0x6ca0f5c1eb0052 0x7ac1b1813b0622 0x1dbc4a188370ed6 0x1bca0d9c0290326))) (q (q (w 0x24240c0859116b6 0x6cc3bc84e108ea 0x64c01485bf1286 0x60447584f48367) (w 0xe0459b41eb82e2 0x23c31684e10b5a 0x7ac0b680e50de6 0x6cc3ba80fb091e)) (q (w 0x64c3bc84e1065a 0x18cc231873283d7 0x7ac3b5428189c2 0x6cc3ba87790502) (w 0xe2431c8afc83d7 0x18443b688e31176 0xf2411442818052 0x74414085590426)))) (q (q (q (w 0x1dbc396832306ae 0x2e1c30885bb06c6 0xb940c980fb05de 0x250c59b80fb05de) (w 0x16405941d18052 0xa9c531838100da 0x5ec07d88230102 0x1bcc20884f880b3)) (q (w 0x1c3c22f836300b2 0x1dac0e88749076a 0x64c3b287710e5a 0x7ac0d9877501f6) (w 0x250c41b80291286 0x37c41d40598052 0xaa458282a083a3 0x1e447741eb8326))) (q (q (w 0x2dc05d81630242 0x2ab42808ae103d6 0x70c37984230106 0x1dac563870f02f6) (w 0x16425684cf0916 0x3ec01481931286 0x13d202cc1b30eea 0x6ce24b819384be)) (q (w 0x178c16d8a9d0a65 0x20541e541eb8bce 0xe0c1c284f502ea 0x123c02c876306da) (w 0x8a62ee860c8427 0x10f424d82130a66 0x123c0e781eb087e 0x18b20f5c0590ec6)))))) (q (q (q (q (q (w 0x25242a583f904ee 0x1642df88970eda 0x84e3bc876f0b4e 0xb5c12fc3170c91) (w 0xd4c1dc89c30daa 0x23dc109428186aa 0x147c3bc84e103d6 0x123c43e8749091e)) (q (w 0xd8c36541eb8ed6 0x3f4584845f0196 0x13bc0b883e30986 0x103c01c8b8f09ea) (w 0xa5400687650ee2 0x1ddc3bc84e1091e 0x2d743b587750052 0x250c3b182fb052a))) (q (q (w 0x1643a481eb0eea 0x15fc14640598052 0x84e20e892283d7 0x128a146c8b30ed5) (w 0x1e405d80b90106 0x84e109817b0552 0xffc05d891d149d 0xbac14e848f09de)) (q (w 0x1de439684e101fa 0x61c02c8079051a 0x2b1c38781c30de6 0xa863b584950ed2) (w 0xc8e3ba88770ed5 0xa8425683f508bd 0xd5624a8769102e 0xd540e6846b0985)))) (q (q (q (w 0x230c35480bb0106 0x1bcc03c81870552 0x13d41ff83d90822 0x1c3c191848f0ca2) (w 0x1643b587650ee2 0x73624a82a1051a 0x11b427a83d90365 0x73424882a10eca)) (q (w 0x37c50b41b38ed6 0xfbc1ac84270dd6 0x196c05d80b30152 0xa431d85730102) (w 0x3f4175829d00f2 0xa8425684950ed2 0x1de40b881750e1e 0x1dac0bb86f3051a))) (q (q (w 0x73602c872d0366 0x23ec15d80a915dd 0xaa410980fd146e 0x5d4379870f00f2) (w 0x6cc0b881cd02ee 0xa343bc84950ed2 0x20dc396876b00b2 0xa43bb800d0ed2)) (q (w 0xbf454382dc8053 0x2a9202cc319039e 0xfd415540a9874a 0x109c1f582d08367) (w 0x1b405c80b3078a 0x13444bd41cd811e 0x46626881188427 0xc640e784090c35))))) (q (q (q (q (w 0xadc18e8300851b 0x20dc3da429d8c06 0x295c3d042a1801a 0x214414083110b7e) (w 0x9f2140c2b10be2 0x1a043338649062e 0x3f42708281035a 0x21e43cc87d3088a)) (q (w 0x1f6c2ef843d0bfe 0xac45be88d10bf6 0xa063e1848f0c1e 0x354140800d0f69) (w 0xaae3cf8281819e 0x1c6a150c17b0542 0xbf615082d188e2 0x1b3a180c0f90cfd))) (q (q (w 0x4c411f8a5104de 0x21040b68133026a 0x204180817d0e76 0x24ec3ed426f8106) (w 0x1cec1ab82bb0f06 0x13242698a50863b 0x137c26c8a508647 0x2b605683fc86ab)) (q (w 0xff2139c41b04e5 0x1f6c2db8283015e 0x2b602a80ac815f 0xa0e3da8b710f85) (w 0x9bc098806d0d9d 0xd54191817d02ca 0x9be03f83010106 0x57c36780d90191)))) (q (q (q (w 0xe0e03f8301011e 0x2041c1831d04dd 0xd543da83230f86 0x534184426f8106) (w 0x294411f86cf0272 0x1cec04a8093011e 0x9bc03f80830102 0x1f0c1db80ae8273)) (q (w 0x17402d87b504e6 0x2944367810d00a2 0x4d4098823f01d2 0x4e40b5897f02da) (w 0x20c040817d0e76 0x18202dc26f00fe 0x2b405c83e90602 0x8fc4ee827704e2))) (q (q (w 0x2b639d82bb06ae 0x2b411b83011141 0x2b639d82bb06ae 0x4d4057c30102cd) (w 0x20c0be80ad14a2 0x20402d826f00fe 0x1b3c09880ae815b 0x9bc03f817d015a)) (q (w 0x3240a4847e815b 0x23c0ae8a510d9e 0x16c0568161012a 0x16e041807f04de) (w 0x1f445478c950fad 0x9543228c1b15ee 0x2b63cc87d30862 0x1ed4057c46508b5)))))))) (q (q (q (q (q (q (q (w 0x35414087d9015a 0x2ec03c8755124a 0x120405e83af0782 0x1f6209cc2490f86) (w 0x2b20a4c9a705fa 0x249406a8431094a 0x53617c8baa815b 0x1f640a680ad0ea9)) (q (w 0x29440a487b50542 0x1f6c19687830272 0x92401487c310fa 0x54436f834b0902) (w 0x24c0b180d9029e 0x16c0be873b012a 0x2b61888131017a 0x2dc1e083eb14a1))) (q (q (w 0x53c0a8834b08f2 0x2b40b380d90e76 0xc04098805b02fa 0xac45be81ae815b) (w 0x1d54225864b08de 0x1f64492814d01aa 0x1e643e982ab0862 0x1f6a05ec0bd02fa)) (q (w 0x2f43da84e11272 0x27fc14140bd895a 0x52c12480bd0f06 0x2540b484ad0902) (w 0x59404986df0052 0x2f639d817d0262 0xc0405e80d902a1 0x2b4098805b02fa)))) (q (q (q (w 0x2b406c814e815b 0x2b602d817d0262 0x1b4a05ec1e91349 0x9dc0f74139953e) (w 0x52e2648a448293 0x2820a6c9fd04d9 0xac440d82db04c6 0x44408486d28143)) (q (w 0x5963448ac082c7 0x1f020b5c3cd0b1d 0x3438b4237801a 0x9be0068a7484db) (w 0x146029805105c1 0xb22029c00d0f6d 0x9ce0fa8271848e 0x20d2140c3ed084d))) (q (q (w 0xd7400a428389b6 0xaae1f98c5e8543 0x9fc22986230bf1 0x15041cb83f30216) (w 0xbc42aa82e30f2e 0x2eb43bf410b83c2 0x123c2f5878308ca 0x1dfa13fc10b0f02)) (q (w 0x1e1c13f84610046 0x8143c1427f8216 0x42c3c0878b0bd6 0x18c4506878e85fb) (w 0x17ac3c185550bf2 0x1e2c13f82fd05f2 0xf14140410b8216 0xa06210851084ff))))) (q (q (q (q (w 0x17b417ec8a90051 0x17ac17e87828603 0x1e2c085874b0bda 0x20dc10487508613) (w 0x1bc2104c8a90216 0x4b44b680730f52 0x34c386818906de 0x22a417982090196)) (q (w 0xa2104c3090216 0x826104831d8bda 0x26b44c688a3073d 0x1c6c07d818905e6) (w 0xc7441b87b51182 0x119c18485eb0412 0x43c49e85088413 0x22a438d4323899e))) (q (q (w 0x1c141498c3286ab 0x3d403186d300e6 0x6241b78aeb025a 0x265422087230196) (w 0x119c41b87bd0862 0x1f5c014835305e6 0x17ac10485ed0eba 0x1ff2104c3090216)) (q (w 0x17d43fa8311096a 0xc2410487cb0416 0x4e60b1813886bb 0x1c143918187024d) (w 0x235c4d48c210196 0x68c24784650206 0xd743de875d0fae 0x8242f680290f96)))) (q (q (q (w 0xbcc2f5810b0612 0xbcc18441638612 0x21bc41087ec86bb 0x2be08180ae8707) (w 0x2634057815b0be9 0x119408183830272 0xe7a057c30906ba 0x4b457580f500e6)) (q (w 0x2b41cf4139824e 0x61c07d888b15f2 0x24944d480cb0dfe 0x1ed449a871b091e) (w 0x58c1ae80af1152 0x1d420adc5eb0612 0x17ac0ad87550b9e 0x21c2057c0af0216))) (q (q (w 0x2bc18e415b881e 0x1d4c18087c2815f 0x8242f5810b02c6 0x4f43e140af815e) (w 0x2ea41a2410b8bd6 0xc743c0810b0ea6 0xe6c20c88bc8217 0x263c057416398be)) (q (w 0x18d415581628413 0x826179820882c7 0xaae250849f0029 0xc060d180d30591) (w 0x142c38884190555 0x44c45f83010982 0xa455181630bf2 0x17ac10487830bda)))))) (q (q (q (q (q (w 0x3c05785510c6a 0x80c3a5416383e2 0x58e05781630412 0x1302104c2f3131d) (w 0x3dc45b88bf0832 0x44c35b805d069a 0x15443978203131e 0x42c0b180af0c6a)) (q (w 0x20bc08580af0412 0x176057810b0bda 0x17b43a5813d0051 0x42c02e87830406) (w 0x31fa02ec0af0bd6 0x17ac359410b89d2 0x176057805d0e56 0x2be2d483750a85))) (q (q (w 0x172089c8190f81 0x58e2f587db10f6 0x44c3b085ed0052 0x8143234113906e) (w 0xcf2089c1130f9e 0x80c3e742098bd6 0x1d8408987f50412 0x41a089c31d02c6)) (q (w 0xbe44c7416389c2 0x3cc45142098f7a 0x62458786730da6 0xbe4233898f0e46) (w 0x10c42f6802913a6 0x1f1c01140f38412 0x3ce07982098f66 0x20743188a0d0225)))) (q (q (q (w 0x3ce07982090aaa 0x19fa155c5eb0e35 0xdbc2f58b0f15d6 0xaac06582f90312) (w 0x1e7c233802901a6 0x824079802900ba 0x283c01140d38bda 0x23da011c0d3091e)) (q (w 0x225c46940f3891e 0x8c079c48f01e6 0x124242402381a6 0xc644d7845681a7) (w 0xb6406982d68413 0x1b1c10f40d38562 0xdfc07b86d300ee 0x2b0c310845708b6))) (q (q (w 0x17415881130e56 0x305423282f90bf2 0x14f414742ab8aaa 0x150213ac95b04ea) (w 0x9ec13a828f927e 0x18442aa85eb0052 0x1554147427580ba 0x116a13dc05d0556)) (q (w 0x30241a680f7135e 0x16442e582090a7a 0xaac18c827504f6 0x11942fc8c1507ee) (w 0x1742f6802905f2 0x8e00980230aaa 0x278a104c1010da5 0x1cac089427582e2))))) (q (q (q (q (w 0x17418c811284f7 0x119c03384c0851f 0xaae2d88b3880cf 0x2a8412e88a914a1) (w 0xa426a818300ce 0x1cac2f582ab0bda 0xc2618886311216 0x17b43e582fd0f85)) (q (w 0xc243a9872b0bd6 0xa2147c023051e 0xa3c17ec5ed08de 0xc2602e80230ea6) (w 0xd1602e828f08dd 0x2e9c285841f0ecd 0x120442181890ffe 0x1cac089887d093a))) (q (q (w 0xd143ae898f0c6a 0x8c18484670be2 0x826104845a8613 0x1d52184c3090639) (w 0x12463743458bd6 0xb6416182c50512 0x1419b8ca1113a 0x26142ff82b1059e)) (q (w 0xa42f587590eaa 0xc2464a805d0bda 0x822147c023051e 0xc6417e420997be) (w 0x18bc4b742d98226 0x294c08942fd8226 0xd760c085008613 0xbf21bfc68315fd)))) (q (q (q (w 0xa3c02e85511276 0x2b436942fd8026 0xfc1e38998815b 0xab44e88157029e) (w 0x1cc2d280bb0126 0xd740c080ad01be 0x53e0ad871a8127 0x24e27387d70126)) (q (w 0x174167854d06fd 0xbf4049828f0046 0x24e1ae828f0046 0x1f5a156c31908dd) (w 0x21f4089872b02b6 0x17ac02d871b092e 0x1bfa049c28f0126 0x24c2f587551352))) (q (q (w 0x9ea049c28f0046 0x10b4147805d1276 0x27e14784e7013e 0x9ee14783ff1411) (w 0x63e1138225031d 0x1423780ed06d5 0x3b60c782b1059e 0x1f4c49280cf01aa)) (q (w 0x17dc5e74225891e 0x18142d988b10c4e 0x6f456f8afb0576 0x38444580ad00e6) (w 0x44c112802905ee 0x5d438d805b1276 0x17416785bf04f6 0x8c3aa8013051e))))))) (q (q (q (q (q (q (w 0x24c04f86ff0302 0x2b626d8a8e80b7 0x2944056893b0225 0x16c3eb841d0846) (w 0xa3c02e809f0dfe 0x16e46985eb0126 0xac40118751110a 0xc64184409380ba)) (q (w 0x27e2a8828f00ba 0xa3a049c0930639 0x16e049805b0b9e 0x58c25689390225) (w 0x119402e80130412 0x17ac1aa409380b6 0x8c0e8870d015b 0x1194147817502e2))) (q (q (w 0x17ac37f422580b6 0x24c11286f11152 0x5dc02d802301fa 0x24e2f68029051e) (w 0x3f40e8816305b1 0x1d74391870508ca 0x5c40ba81770126 0x4c147802300ba)) (q (w 0x258c02d409380b6 0x58c36d811282c7 0x27aa049c09300ba 0x2dc1ce815f01b2) (w 0x108c041845b06ba 0x269c07e825d03a2 0x1bc438680af08ca 0x4c456846f038a)))) (q (q (q (w 0x5c458d855100b6 0xcdc142833902ee 0x27c2f68029051e 0x44c02e80230126) (w 0x6c4fd402382c6 0x1284124849f00b7 0x16e00f805a80bb 0x22aa049c18b0501)) (q (w 0x1adc22c409f8842 0x54403f842a815f 0x8ba05bc00f1402 0x13645fd411387c6) (w 0x58e25b83a082a3 0x142c5d384c700b5 0x68459342258126 0x65c16241a188ae))) (q (q (w 0x62425441979492 0xe941cd85070a1e 0x15e43a18196844f 0x8c2b085f88493) (w 0x97e189825e84f7 0xac0d68681066e 0xae15882c3058a 0xaa140c4c91441)) (q (w 0x229414c824106a6 0x195c3ae86f10576 0x120412e84190836 0x135408b886700ce) (w 0xa040c487290eb2 0x106412e402b88ce 0x1d7425680670982 0xac3b08b55114e))))) (q (q (q (q (w 0x1d5c1b484670502 0x2e02015c1890046 0x9ec417806781d2 0x119c015874b05e6) (w 0xae15f80230eae 0x228c4c68a410da5 0x2d543a582f301f6 0x18c431a87610eba)) (q (w 0x8c3ab84670056 0xa2015c31d0312 0x1c3421885ed13a6 0x1284049427b8056) (w 0x27b44c1825d0503 0x131c054428f88c2 0x138c44840a98046 0x2cc02a803685b3))) (q (q (w 0x1560d980811242 0x2b8a17ec00d0ea1 0x49c0968aeb01ee 0xa3e0c5828e8613) (w 0x189a1aac4cb10c1 0x1d821b5c5af1686 0xd121bfc9631166 0x123c1bf8751175a)) (q (w 0x3860708028868b 0x24ca1bfc1811075 0x171a1c1c3a509ae 0xc821c2c59b1426) (w 0x200419f860b0486 0xc862f780288487 0xa2186c30d0051 0xbdc01441b18362)))) (q (q (q (w 0x6f60de802885ef 0xa2166c2cd0051 0x38c01440db81b6 0xb2e165802881c7) (w 0xa217ac2f50051 0xbb401441b7836e 0x6e60dc802885db 0xa217dc2bf05f5)) (q (w 0x21ac01443978dbe 0xe863ce8028873f 0xa21d7c9b90051 0x2b7c01443b5979a) (w 0x39e15f80e6876f 0xa21e3c9b30051 0x1a1c01443c98c0a 0xf3665780288797))) (q (q (w 0xc121f4c6750051 0xafc50b4305857e 0xfb615f851487d7 0xa215fc2bf105d) (w 0x118c1c140298b32 0x149c36383208707 0xfd614b820087df 0x1ff21fbc0e715d5)) (q (w 0x44e2fd861b0226 0x83606a820d0591 0xe340e289df0a4d 0xd3c0cd85770b8e) (w 0xfd44e3841303fe 0x17c414b80691322 0xe3214bc1f10b7e 0xd6a1c6c1ff184e)))))) (q (q (q (q (q (w 0x101c337435b81be 0xfd62bc84370f5e 0xfe61cb89470791 0x192a203c17f0d29) (w 0x276a204c9c3100e 0xabe2bc857f055e 0x1046263849f0899 0x280a215c2ed05c9)) (q (w 0x5fc5ed442d8026 0xc3e18782d6887f 0x112e0ce888903f5 0x12f2226c4cd1475) (w 0xc3a229c69d0d86 0x14ac163430f839e 0x1c92163c30f0622 0x6743f4446b84da))) (q (q (w 0xe942548ba688f3 0xeec2c2447b8736 0x255223fc60d0c16 0x1ea437d4485852a) (w 0x28143da44878c9a 0x1edc10187bd0bd6 0x119c347448b8046 0xbdc43d877e8923)) (q (w 0x122c3a8849105e6 0x31343da449191a6 0x124406580290bd6 0x122e007848b0ea2) (w 0xce24580331429 0x1bec031829303fd 0x1dfc0e780110d92 0x122c03b87510066)))) (q (q (q (w 0x21e2008c0230f6e 0xbcc17b877f17e2 0x122c03b85eb0022 0x22a415f87bc8023) (w 0x1d4443d877f0bd2 0x1b8a008c7b50022 0x119c2bc84870196 0x4410187bd05f2)) (q (w 0x1efc18e87bf0f6a 0x183a008c7bf0bd6 0x97c1f24033891e 0x35406988790407) (w 0xf964b887b4857f 0x1efc00880f30f65 0x249417f8b688023 0x9ac44e40f3891e))) (q (q (w 0x15e419d426784ce 0x18345be860f0bfe 0xcee070812c84d7 0x3c2243c35705c1) (w 0x220416e804b0572 0x23b442b81cf061e 0x149a025c3190d36 0x135440740f1957a)) (q (w 0x12462628b268917 0x193a24ac6331675 0x1cc1f54497808e 0x18c43b043eb8106) (w 0x4ac35f8af08947 0x1d2c08182f30272 0x17ac3af413996aa 0xb0c12385c48953))))) (q (q (q (q (w 0x27141c844bd8522 0x40c0c181d714b6 0x118c3fe8311132e 0x1d7c308800d0ea2) (w 0xe4446887528723 0xe4629485eb0bf6 0x13061ae8ae30175 0x1fc040832f0d99)) (q (w 0xd6417583d10982 0xcbe39484e101fa 0x5c40bb86f105fa 0x123c27784f107fe) (w 0xe44563870d0ec2 0x130411a875c8983 0x1ebc53c44a98952 0x278428444c18cde))) (q (q (w 0x118c0c4838308ae 0xe6c59344c5899a 0x30843868463098a 0x1d4c19084cd0a52) (w 0xe461c887610952 0x9ee006827b0ebd 0xe461c88af70ea1 0x12a600684cf0ea1)) (q (w 0x22bc319879b04b9 0x1d44253854b0b4e 0x1316011875f001a 0x41c0b683230139) (w 0x29cc08187210306 0x1ff42548311132e 0x129c308854b0e52 0x1d7c006875108c6)))) (q (q (q (w 0x2761c887570046 0x274191c8b30ea5 0x1d441ff832e813b 0x5d438688a709de) (w 0x1bc424784f102e2 0x13141b187530386 0x1d5c04e87610ee6 0x311c04f409d8722)) (q (w 0x1d1c386825d0126 0x8c19081031842 0x24e0c684631452 0x8c3af883705f9) (w 0x2743ae82350ea6 0xc8204ec3910eae 0x118c56e409f81e6 0xe4604e84ad065f))) (q (q (w 0x27c254c8370ea5 0x25344e48508898b 0x12b4231818d0412 0x826262854b013a) (w 0x12a4263cbb50615 0x1d843ae8b5b0b22 0xdec57883088953 0x8261048463031a)) (q (w 0x295c184c31101a5 0x1c34378879f0412 0xc8417d84710952 0x111404e84ad0e96) (w 0x1d8401184c50a96 0x13142a580928413 0x18ec50f40938412 0x152c04e84ad0126))))))))) (q (q (q (q (q (q (q (q (w 0x8c26287610412 0x131c19787528127 0x24c3788b5b0b22 0x27425687610412) (w 0x24e262854b0eba 0x82604983910645 0x14a43a689970b81 0x24e10480930c22)) (q (w 0x12c425b86a31195 0x8263ab85930e9a 0x171c2e182450d2d 0x8bc25f840b0d86) (w 0xe4623189568647 0x11143a687590645 0xe4437843238b26 0x27425683ff0826))) (q (q (w 0x170c12284c08723 0xc8c1c983910b8e 0x1d4c2c9874d0eb2 0x24c3ab809d0412) (w 0x170c2bb83ee8413 0x28bc201834f0bca 0x2742b28209034a 0x24c3ab85930b7e)) (q (w 0x91623084908413 0x1d5a104c5eb0411 0x2e3a191c3151192 0xb7a1c9c5930512) (w 0x1d5a1c2c38508e6 0x164c1c243938726 0xe4c3a987570722 0x82604983230412)))) (q (q (q (w 0x1d5c2cf831b13ad 0x12ac29a43238126 0x25d41888617132e 0x323a1c2c5fb0c22) (w 0xe4653487b107c6 0xe4411783dd0709 0x7d4236887d0932 0x1d6410483231166)) (q (w 0x111404e85170e9a 0x29a2104c0930eae 0x183c2b28b7d0b7e 0x3cc2f085fd094a) (w 0x17ac24788d111ee 0x145c3a687590642 0x8a429743238126 0xc8c1f183dd091e))) (q (q (w 0x8a60498757013a 0x183421d82c50641 0x14bc0d285e50bba 0xf741f180930eae) (w 0x118c0d04323813a 0x8a43a9809d095a 0x24e04982090ec2 0x1d7401c846d08a5)) (q (w 0x1d4c19180930c66 0x111410487610452 0x24e04e874d0eb2 0x9ec3a8409d85fa) (w 0x2743af83450ea6 0xe9412240938126 0x3084190409d8046 0x6cc0b642098e1a))))) (q (q (q (q (w 0x9164c580928453 0xae006802b0ebd 0x271c2cb857f0981 0x1d6437888c516b6) (w 0x24c2408a110e9a 0x6cc22b427b8072 0xf543ab827b0b4a 0x132c1bb88730d9a)) (q (w 0x1134319875d09fe 0x24c250849f04ba 0x9143b0818908c6 0x9ee104802b0ea2) (w 0x152405e827907f9 0xdd44f785b108aa 0x18c431984ff04f6 0x9141bb8761089a))) (q (q (w 0xac3a884cb08c6 0x128424f825d0312 0x206a05ec0930412 0xafa024c89d0092) (w 0x82649282b116fa 0x1614277828901b9 0x192434c86dd0802 0x183c0d686810d16)) (q (w 0x17f42ff83b1094a 0x35428b88d10bbe 0x17845be40dd924a 0x1d6406ec8d101ba) (w 0x1d4c04984810e9a 0xfd2049c321017a 0x231c64d82d5181a 0x237205ec5790bf6)))) (q (q (q (w 0x1d6405e424586c6 0x2f604987550e9a 0x19540d281c300d5 0x33c00c86410d6a) (w 0x11c2bd89f110ca 0x1d52035c40f0712 0x2ba0e1c0930af2 0x142456e83ff1572)) (q (w 0x159c266818908c6 0x2f43b085bf0be2 0x286c24088bb0eae 0x24c3aa83530386) (w 0x2bc1028752815f 0x128a057c0930eaa 0x1bc40c4828f0272 0x1d5c3aa84610f52))) (q (q (w 0x2bc3af80930046 0x2f41a28752817b 0x1a9a057c0af0ebe 0x25c43aa40bd834a) (w 0x289c3aa41398126 0x10e447b41a58126 0x70c523843c8387 0x97643282c10387)) (q (w 0x2b040138a2311b9 0x97454083990d16 0x144c51a83bd156e 0x1d541a9874d0eb2) (w 0x69409c87530126 0x9c15e88dc84f7 0x1a2c3568ac10002 0x2c0421983990d3a)))))) (q (q (q (q (q (w 0xf5c46e42898bc6 0x2164096428f871e 0x62423180e105b6 0x1a0431e8043008a) (w 0xa3c03180270356 0x2c0428e82470512 0x1d642f385e3086a 0x1d541a984450e9a)) (q (w 0x69409c87530126 0x1c06b41ab84f6 0x1fec32f86af057a 0x28c052833e800f) (w 0x1c00082bc814b 0x189420b80a511ba 0x1fec34e86af0d7a 0x20445ec40019502))) (q (q (w 0x18cc2d3862b0a92 0xd8c11e8761099a 0x1bc42918760800f 0x1c1c484051456) (w 0x259421e84810002 0x4fc3a687590356 0x24c3aa8353088a 0x4e43a980af0eba)) (q (w 0x1e13d8757034a 0xd4c524825d0e29 0x1e00380930eaa 0xae003802b0ea1) (w 0x1d4c1a282fd0ebd 0x23e2003c0070056 0x1c386802b893a 0x1e049875506a6)))) (q (q (q (w 0x1f4a049c4d31079 0x102434f40a58186 0xc4c057c2cf000a 0x6040e640c3862e) (w 0x4e61ac87ac81af 0x696508843b1171 0xb7c00c804d0a5d 0x1834492869b0bba)) (q (w 0x9424b404d9422 0x23c20d5c38f0712 0xc642e041cd891e 0x15043c4854484f7) (w 0xafe006877e857b 0xb0600a82a115ad 0x1f8a16ac00d0f65 0xb7e3df87f71232))) (q (q (w 0x14641a182330d61 0x182c43e82390d6a 0x17ec61b8b1910f2 0x12ec06780d50862) (w 0x88c00342fd8f3e 0xc8442587c28447 0x6e60dc80068647 0x1eb21a2c103078d)) (q (w 0x198a1bac0f70202 0x13cc4fc438586a6 0x1c400343918f5a 0x8c07b8b9e80e3) (w 0x21ec38d40f788ca 0x21ec36743938e22 0x175a1eec6e107af 0x87c00343ef8b12))))) (q (q (q (q (w 0x189c58a83c2843f 0x40c176895e87fb 0x54626f81508803 0x802202c08f0e05) (w 0x343e641d983b2 0x1bec00687068813 0xefe1df803e8817 0x105e37481750041)) (q (w 0x10ce17680fb1355 0x14746458ab7068d 0xc843da851306a6 0x1c00680531416) (w 0x10d64b387f6868f 0x102c047884f068e 0x25dc065846b02e6 0x20dc1be84330246))) (q (q (w 0x5c402083ad135a 0xd1e07d82ed073e 0x118c3d6800d0051 0x4ac4bb80e301b6) (w 0xdf607d82ed0246 0xc74014800d0ef9 0xe741d1842d0752 0xb3c07180db0236)) (q (w 0x212c3da40298026 0x10d4231800d0642 0x15c233846308d6 0x5c41a3837d0052) (w 0xf2a014c2ed073e 0xbb41e382e714fe 0xfa4009800700c6 0x1b921a3c2ed01f6)))) (q (q (q (w 0x118c1f48347001a 0x38449582ed00ae 0x31202bc02901f6 0x15c4d587ad037a) (w 0x3ec1b783e91256 0xa4070801305da 0x1bf40b987188053 0xd41e383cb1312)) (q (w 0x5c4071812300e6 0x3ec014801305da 0x26ac49586e8806b 0x15e17680e10246) (w 0xd402b83230e31 0x15e014817101f6 0xb9418881630ff9 0xbb4020871f0196))) (q (q (w 0x1c9c20b848f01c2 0xa41cf80e101b6 0x3160ba803501f6 0x5d41cf88b30e4d) (w 0xcc43fe40db80ae 0xb94188892b0da2 0x48c009806d16de 0x1bba0b1c2ed063a)) (q (w 0x36c0b189ab1256 0x15c0bb80c50246 0xa4176839f02e2 0x1b5a014c03501f6) (w 0x69c1594035801a 0x299c337868b16ce 0x27941c480470fe2 0x170c1308483091a))))))) (q (q (q (q (q (q (w 0x15e20785c90522 0x1b44062c0fd0475 0x2a631880a881b7 0x5420b1c4df06ed) (w 0x61c0e84151899e 0x69e0c38af882e7 0x24aa08cc6330231 0x1cc1ad4105820a)) (q (w 0x24e0c28092837b 0x168a0e8c0231549 0x15ac3d8423b8ada 0xa460118a5684c3) (w 0x29a2159c56d1119 0x62c11243238ad6 0xabe2b582ae844b 0x1aea027c11f009d))) (q (q (w 0x17ec0e4411f891e 0xcc60be83f88393 0x1a1a3c0091909 0xd6e2fc82f985f2) (w 0x1a1bec55d000d 0xa9400342a38546 0x6c60d88006854b 0x1a1d6c55b000d)) (q (w 0x153c00343c78ab2 0x105e2a9800687f3 0x1a178c2f1000d 0xa7c00342a98552) (w 0x1e603c8006853f 0x1a03bc077000d 0x1bc003407580ea 0x6de0db800680df)))) (q (q (q (w 0x1a177c2ef000d 0x78c00341dd83ba 0x7860f0800683c7 0x1a0dac1b5000d) (w 0x77c00341bb8376 0xbd617a800683bf 0x1a10dc21b000d 0x88400342198432)) (q (w 0x1e10e80068443 0x7b20f4c1f103d1 0x7c42b241ed83e2 0x7c60f882fa843b) (w 0x542025c2b70095 0x22b406d41519166 0x1b9c0e7834d0642 0x1b8436983c70a96))) (q (q (w 0x13840a886d081b7 0xe741a680db166e 0x54623c81f481b7 0x1ba204fc0db013d) (w 0x27e1a6809f03ae 0x9ba06dc27703d1 0x1b3a0f4c6e903ae 0xd404f82fb92e2)) (q (w 0xea41d181e90026 0xd6009834d073a 0xbe41be84670cf5 0x1ba42f582fa813f) (w 0xd43d686d3013e 0x2eb42f586ce83d3 0x119c36b86e9091e 0xbee01a87ad08ca))))) (q (q (q (q (w 0xbdc37085eb07ad 0x7a401a87ad05e6 0x18bc43e86d085ef 0x17e431a86e9091e) (w 0x1eb436982fb05ee 0xc743d642f7806a 0xdbc37443a3806a 0x110424780e90196)) (q (w 0x10c45d68b810042 0xf7417983530602 0x7a41d180230dce 0x1b4c17b85570d9e) (w 0x280a010c0350f5a 0xe8c010801110f6 0xbec17b85570d9e 0xd43d6801303d2))) (q (q (w 0xd3429f40218da6 0x1b4436985a70026 0x64a01ac6d3082e 0x13c427a83d908da) (w 0x7a60c589ca8327 0xbde15281b5000d 0x6a217dc2ef0e71 0x20920d4cad9065a)) (q (w 0xa7c11f434d8b3a 0x118c223436f854a 0x34c16243a38022 0x3f438542c58562) (w 0x11841aa43a982f6 0xf5e0fa87c086ab 0x31c09580ff0041 0x31c0288020818f)))) (q (q (q (w 0x31e038802080a3 0xb821eec0d90041 0x4aa088c1df0222 0x1afc1ee442d80f2) (w 0x2634081812b024e 0x3fc07a802087bb 0x10ce0f082fa81ff 0xbcc22e89690701)) (q (w 0xe065a480230206 0x30fa21acb6d03d9 0x18bc1ad44398622 0x714542435b86fa) (w 0x164c1f389b5095a 0x8a6114845887cf 0xb3607181b70599 0x1fb4172827703d9))) (q (q (w 0x1c40a241098212 0x4b213bc1270256 0x3e45e9814500ee 0x274c38c85d304ee) (w 0x110617c8431063a 0x85e1118217043d 0x111e01180670f89 0xdf4226c2a50445)) (q (w 0x17ac4e787c288a7 0x115601187c5038a 0x115e1be82a50435 0x18c03c89010df9) (w 0x116601187c506d2 0xa8c3e187a90df9 0x116410f8219075a 0xbe422a84570f96)))))) (q (q (q (q (q (w 0xbe403d879e88af 0x13c15d87ce88bb 0x86c142829f16ba 0x4c422c87cb06fa) (w 0x117403880790dd2 0xbe439b89d30e32 0x115c22384410862 0x1e02027c31d08aa)) (q (w 0x115c22a804f090e 0x13e22382f90e6e 0x4c409986ab0041 0x1f0a10dc16902da) (w 0x21e40dc84419606 0x13c0cd80230f8a 0x1be40da8440888f 0x13c0cd84470f02))) (q (q (w 0x13e01187c50e6e 0x1f140cd81bb0881 0x1be2220c04f0046 0xd92223c2f908a6) (w 0x1cdc22387cb140a 0x13c03b80230f8a 0x28143e144478882 0x85c1be83ad0f96)) (q (w 0x3c03b8441088e 0xbe401187c5009e 0xc7401187c51906 0x29c09d400f86ca) (w 0x3c204404f8b26 0x7841778c7c801f 0x4ee18c8198814f 0x6660f084170441)))) (q (q (q (w 0x212210bc2ef12b1 0xb9a017c02f005a 0x7144b5436583c2 0xb624d802d004a) (w 0xa2c53781af1761 0x73c46687c486fb 0xfe42a24409838a 0x2aba223c1e10883)) (q (w 0x774296445380de 0x73c44d4455882e 0x175c585836e88af 0xa942ed44598ba2) (w 0x89a22ec3c70b12 0x6e429342278832 0x1334314446d878e 0x17641f78b0a88f3))) (q (q (w 0x821f7c4190b5a 0x5600f801b002a 0x9fc059401b8832 0x2dec2e382850172) (w 0x244c1d5401f8b22 0x8213fc7810f16 0x18ea1d5c07100ee 0x1e400f44838be2)) (q (w 0x5ec188830b0dea 0x103c13f89f5116a 0x16e213fc4830f16 0x40c4af822d065a) (w 0x4c13f822d85de 0x8b43c0427f8906 0x8b6241801304fe 0x123c10280dd0f05))))) (q (q (q (q (w 0x282c00482170f16 0x3743da415982b2 0x9fe006848f12e2 0xafa243c00f0f65) (w 0x564116848d873e 0x33c21d81aa82b3 0x25c424782088357 0x8b62b184450413)) (q (w 0x562248c3110751 0xc44162422d845a 0x1c6422283a9092f 0x56411682b1128a) (w 0xb3c002827e845b 0x56411684870ac6 0x8840dc855e845b 0x35c0a444a38432))) (q (q (w 0x7c151862b0946 0x6c41e5898900f2 0x5c407e857309d6 0x103c11a84f5095a) (w 0x123c17a80130be2 0x1c8c065812e803f 0x60427583cb0246 0x3f427081b900f2)) (q (w 0x39400f87d70e0a 0x17c424789710c76 0x7e17a82cf0026 0x2794352802702c9) (w 0x2c042bd8ae913e2 0x1ed428988bb06a6 0x7c3db87bd0642 0x342b182cf000a)))) (q (q (q (w 0x35e0d883ca803f 0x7e116801f02b1 0x7c3e586b90a35 0x1e4111401f845a) (w 0x1bd41e381b90552 0x25c43c141498f06 0x37624780dd02b3 0x596004848f0325)) (q (w 0x1b620a4c9710291 0x2da41dc81ad0d0a 0x25c4247820d0762 0x40c4af82410066) (w 0x9fc17780130b7e 0x376505800901ba 0x37417a839f0291 0x37600f816502ee))) (q (q (w 0x5263ef82830029 0x3406e8a0b0411 0x1bfc03c8c7281bb 0x11b20d6c2f50642) (w 0x110c38d8577069e 0x6b406580e1039a 0x1ed20d6c971091e 0x6b419081b9959e)) (q (w 0x5dc0ba80dd091e 0x7c006816502e2 0x6b63bd814881bb 0x46e1d5811b0209) (w 0x6bc1018c390141 0x21e412183390626 0x8fc13c80068143 0x5b41d5824106de)))))))) (q (q (q (q (q (q (q (w 0xd64188820305d6 0x120406980fd09c2 0x145c1e382ff11f2 0x1c643d987370f8e) (w 0x1e7c43c819b1842 0xd4c12e88ba800f 0x2840b880070f86 0x1e0443c879f019e)) (q (w 0x1f1c3ca820d042e 0xf2c38c4007801a 0xd143e181b11096 0xbd439b83210802) (w 0x88e1a88260839b 0x1a8400182b704f9 0x19c40d7825b1582 0xe6435283cb0d16))) (q (q (w 0x1c6455b85830336 0x313c28988bb1602 0x1f0c4258353144e 0xbd40e687810642) (w 0x1cdc3e38795000e 0x3743e2800d0f66 0x19940de4003803e 0x28a401084810376)) (q (w 0x118c3a2805b06ee 0x124419b40078312 0x7e3c586f50532 0x7c06ec2ef18c5) (w 0x118c2668189000e 0x1e43983ab0706 0x7e266832f0e21 0x1c3c582490f05)))) (q (q (q (w 0x308400f818901ba 0x1e43983ab08c6 0x240508171163d 0x7e3cf80cf0196) (w 0x7c38e8189163d 0xeac003879f0196 0x834610887308c6 0x7e26a8474800f)) (q (w 0x286610826d0312 0x17742ca84290685 0xb1410188c7097a 0x1e7c559826b019e) (w 0x28415f82b110f2 0x1c3de80530492 0xc006820d1416 0x1342be867c800f))) (q (q (w 0x6be41b8002809b 0x2e4041809100b5 0x106c02d409190fe 0x1e8202dc0910842) (w 0xc843da4091899a 0x14c00687bd140a 0x7a003c007035e 0x28f400a401f8306)) (q (w 0xe0c1138189039b 0x8b6266863308c6 0x1c00182498e22 0x268c001425d9842) (w 0x1e7c184847884d7 0x1c319826b04ba 0x70212ec003001a 0x28dc46d841101f2))))) (q (q (q (q (w 0x18cc5ed862b04de 0xc4426a84950312 0x9b4006879f01a6 0x9c437140f99842) (w 0x3e410b82be84d7 0x3e6001800704ba 0x18cc24a8a5d0029 0x97604a8014842f)) (q (w 0x1962138c4cd172d 0xf2c560836b004e 0x9b43fd819b0d0a 0x2b3c1de8ab70aee) (w 0xd4c28988bb1096 0x18cc17a83210f6a 0x343c887b90e6a 0xc07c81af00a6))) (q (q (w 0x35c1e44003800e 0x94424400785ea 0x9601789e5004e 0x35e4b880f30f05) (w 0x1b8a07cc63b1461 0x520d7c8b904c2 0x9e60c08a3705b2 0x2e4041809504dd)) (q (w 0x11320c2c1850176 0x5dc20a41b18362 0x17c44d8846a84ff 0xb660c4833a858b) (w 0x3c647c834f01e1 0x15e03580571435 0x120c45a85370189 0xd4c02b838e80d7)))) (q (q (q (w 0x1e02012c025081e 0x125c314405781ae 0x11142f884e10c76 0x15e001806b00ae) (w 0x1ae00183f901e5 0x343de80250f69 0xafc002806b014a 0x23ca012c057090e)) (q (w 0xc01281e105de 0x15e0248bf4804b 0x15a035c08b0049 0xec18282410406) (w 0x62424083ed0a4e 0x83423e80f1019e 0xfe443c879f0336 0x1ee400280030a2e))) (q (q (w 0x11c413682b1001a 0x960358025057e 0x9402bc6b90f69 0x96006806b0f7a) (w 0xfe42a281e70579 0x1ef402b800303c2 0x96006802500d6 0xe72035c0f30f01)) (q (w 0x52427083590582 0x3a418885d3146e 0x3c448b889d0902 0x21e4079819b0e32) (w 0x105c0098c2100d6 0x7840e284a700be 0x1ae0018025119a 0x2922052c1590f01)))))) (q (q (q (q (q (w 0x8243e183530386 0xac443c879f1416 0x5660f085408293 0x169c0358149014a) (w 0x11140018025082e 0x79e20b80f280d7 0xc941d5836f0331 0xbbc17382e301ea)) (q (w 0x4c0f380a503c2 0x340a441998006 0xc16a81e70332 0x52035c06b004a) (w 0x13345464149883e 0x169c0ac41998c66 0x12040ea4159882e 0x18cc02f877301e2))) (q (q (w 0xd4c0e1819681e3 0x66c0c480f10f6a 0x3447288790f3e 0x5643bf82b10332) (w 0x105c0358199001a 0x292012c003004a 0x9400184330642 0x2960a787d680d7)) (q (w 0x5f404082a30175 0x1e40c38c7281e3 0xbd40708adb0dfe 0x53c4b880a4829f) (w 0xa22052c48f04fe 0x289c44b8353017a 0x1422280a50fae 0xc842478a0f059e)))) (q (q (q (w 0x1ac01280030a52 0x2f60128320814b 0x1f2c05e86b90f85 0x26240c940a5814a) (w 0x1c11f81b100f2 0xbd4270892d08aa 0x123c20b82cf000a 0x1ac01280130b4e)) (q (w 0x1d6a035c003014a 0x774110414f882e 0xe820acc417053e 0x8fc0db8035026e) (w 0x18c0d881590796 0x53c1b1837b11ba 0x184417a884b0e32 0x29405e87c3082e))) (q (q (w 0x1ac0098003004a 0xc8400681b8806b 0x121c01a8025091e 0x4344344035806a) (w 0x1ae1bd81e300de 0x15a052c8370069 0x3405287bd017a 0x5c40aa82c480af)) (q (w 0x107c2e8857707fa 0x96418383030c66 0x17441b7816b171a 0x5420f83c3049e) (w 0x18cc0cc83211552 0x15c2d38417115e 0xd401280030026 0x87451880d6804b))))) (q (q (q (q (w 0x29ea01ac5f10c76 0x3464a87b70286 0x29600687bc80af 0x15c42ee85ff00ae) (w 0x123c1d8860d033a 0xd60128611006a 0xd43c08a3105a9 0x30fa01ac5f10c76)) (q (w 0x276464a405793b2 0x942f8863b09c2 0x2acc508804c817b 0x123c40182390066) (w 0xac400680bd0f6e 0xd434882cf000a 0x88c47c404d804a 0x123c40180330626))) (q (q (w 0x1f8443d8ab3187e 0x9401a82b1009a 0x3a415a8c4a809b 0x1f2c48182950f3e) (w 0xb3c0f8804d0f8a 0xd601285f1006a 0x13661083a90e21 0x325200ec0cf0039)) (q (w 0xc4402640d78622 0xd4266832f192a 0x1414048404d804a 0x15c18880e908b6) (w 0x13340268c3f1206 0x1e2a026c025006a 0x240a048c4cd065e 0x1334231809111fe)))) (q (q (q (w 0x13601a8025009a 0x6243cf80cb15d9 0x118c0f884710e3a 0x1342f889a30f0a) (w 0xd2026c035004a 0x13415f804d0142 0x674449879e806b 0x312c3a08043004e)) (q (w 0xd415881cf1206 0x1ef43c887b9052a 0x94006804d00a6 0x325452589d8806b) (w 0x9430885f10c76 0x40c0d48034809b 0x61c555404d809a 0x136270804c8123))) (q (q (w 0x1d3a050c63b13b1 0x354061410d8032 0x1e7c4018c95019e 0x13414a86910562) (w 0x17fc468404d804a 0x22742f880a0826f 0x203409b8b7d1386 0x7407c878b0562)) (q (w 0x1e9c01285f109c2 0x1343e5848f0fce 0x7f448b404d906e 0xc4420783b28143) (w 0x1ecc2478295192a 0x50e012800d009a 0xba443185391211 0x53e1968865069e))))))) (q (q (q (w 0xffc20586c90309 0x2c2f8865d16b6 0x53c06581570496 0x28cc02e826f0112) (w 0x25c0ed81690262 0xcb40b688a90f6a 0x3ec01a8c2104da 0x50c26a81830026)) (q (w 0x1f7c0268025001a 0xcb407d81430306 0x1a6c050810c8017 0x11bc18983171386) (w 0x1e7c06780d506c2 0x1ee43c8800b057e 0x94026800d052a 0xb92005c04d014a))) (q (q (w 0x26fc493403590a6 0x2052026c1cf05ba 0x126c0ff82dd0086 0x15f426181c71612) (w 0x324c27783e30476 0xa54004848f0cba 0x25e41b80bc8087 0x2ba050c0fd0b79)) (w 0x4bc18b80cd01a2 0x20a45088295192a 0xaf893a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,83818033476926109327225468278253809075008522636460053),(1,140203168571432),(2,1491011),(3,9408623192998012157992),(4,67),(5,140203839660085),(6,991319),(7,15033172055),(8,14362280022),(9,163),(10,14631420108),(12,1787965339506745350),(13,1085491219885859020),(14,6174449683),(15,1148549861811691703),(16,9798992004),(17,2040039),(18,17113751592),(20,12281348129),(21,557085),(22,1071983707658821637),(23,37936842579973),(24,67103500285673813031698580),(25,884833),(26,828762946816835616),(27,126457864577158),(28,925773),(29,1613965),(30,136349911867512),(33,94294716664883205407476633053975812753095087129698332),(36,34088551882759),(37,172882053839387663550061933066651768815657),(38,9408839333337687728150),(39,55617339886213690410459206),(40,65289004850700932552474756),(41,126458199482470),(42,69520577224711166858862737),(43,77380661294669604869021737),(44,67103352950395507508174889),(45,4868335443787030466444542472159367),(46,1080987620459790493),(47,1148550411634647175),(51,10134282327),(53,1040449721154461736),(55,79723788034088),(56,9195020328),(58,79723788017704),(59,9195003944),(60,9731907624),(61,6789077433842454142997),(62,16040058974),(67,71334740861516989099909253),(69,17114603735),(70,8188108877),(72,8117490733720443977873),(73,1153045214430617745),(75,1148549860804206705),(77,1148538315932745878),(78,136904298946775),(79,136905372737576),(80,1035946675980730516),(82,131955757621360),(83,15503646760),(84,1148554810285105371),(85,1153061707239268559),(86,9187181172375190577180),(87,508965035700461597),(88,9408924972111030304974),(91,4868323061667661521313334088073349),(97,262462330939517593770287841284),(98,17114521798),(99,80273543823400),(105,387343656505745429),(107,12818718761),(109,860287595594170409),(110,7969961814378463428648),(112,10537312308),(113,10000310324),(114,6510313489),(115,85771907293237),(118,32039744200983617906819076),(119,4685977456161453523006),(120,7674624743720103247912),(121,127558717546549),(123,16711868563),(124,9408956502255888687287),(127,12282159236),(130,100615851245715),(131,999917878961782916),(132,69521167556555819269013545),(133,2150098842092337810615132561129476),(134,982956430162020659744666075140),(136,7932955736791659372584),(137,314468810054886610900305330238),(139,9445881507354093748381),(140,9408924968811891384480),(141,977381734990553128),(143,33853834077832544118128656),(155,794683),(156,74961592161353974550659192),(157,572015433637969975),(158,6778429481),(162,1008892638194090080),(164,1085491219885859022),(165,15101288605),(166,38387453335714109019439118),(168,571986292754423816),(172,8892371076208741384232),(173,7584096285),(177,118761685901447),(178,794656),(183,67103426624814250410000526),(185,972863841242325125),(199,262469584494457800093228744708),(200,10847144907794660253702),(202,43985162919943),(204,1148550411634614487),(208,9445881510103007035607),(210,4630994997),(211,828748653166469253),(213,15089855531044653408277),(214,5172611193460581917670144126099592),(215,33853612640327070627758100),(217,15436669071),(218,125905692565544),(221,125905155432488),(222,882795697455374469),(224,131401304367238),(228,1040431),(229,1148536666665394383),(230,77379554490088415020302496),(232,9445881520549575508174),(233,56628540219439),(235,15101255878),(236,88859811120687052333850660),(237,549700692219197857197966205078),(239,100616522227752),(240,127005875298344),(241,127004801294376),(242,1040432681274695830),(244,72846082459334432886194312),(245,62127776047145),(246,1035923583015108649),(247,1035927981531652230),(248,1116994424627699753),(250,1040492),(257,262473513798528459466831339524),(258,7584129121),(259,16039944209),(260,3911146640072971296808),(261,17114800311),(262,434181),(263,139654620708961),(264,16617114680373791671879261082035085330),(265,77380661380305078804144288),(266,136354744500344),(267,1148550411231789246),(268,6789194543930004275240),(269,549702807765550169408197017732),(270,1117024664621465641),(271,8560118003803140194344),(273,33853944789815585354924076),(274,633902377990565719615758114961),(275,9445818456959444779215),(276,69521425955105634350530710),(277,10625756954563132489737),(278,9408924971561006063773),(279,262472306053458114634320543810),(281,463918595878346759),(282,7584096350),(283,139652339056761),(284,91),(286,8523472967),(287,102266259734690),(289,3557138464),(290,13355491336),(292,631422266302691423638595747868),(297,1148550411231920273),(298,47834259185671),(300,15906668685),(302,119860458823823),(303,1751958533391704108),(304,33853944789819433645621292),(306,30239925592079),(307,61026586763311),(308,999885439275024526),(309,3557138452),(312,1148550411231879358),(313,69822545502228),(314,10805452841),(315,554662426383232034517465956392),(316,9408758316379996864657),(317,69825834008631),(318,10256777048639016419346),(320,9445746394416463192209),(321,9408825870374608806038),(326,572017632728244265),(327,55530639360008),(328,1148544913606688958),(331,1031390842704961553),(333,1153061708514443439),(334,69822948237338),(335,132503030849576),(336,1031444175261311109),(337,97318390079528),(338,132503030833192),(340,132503030603816),(341,9445881510652964102334),(342,69822679785513),(343,34156176055558711644823556),(345,277332120254960645426268094510),(349,140200551743650),(351,117659958976566),(354,117658214146156),(355,77380661294669605875671081),(357,12416491572),(358,846777893941313576),(360,1026906483658776629),(361,1613921),(362,123159664599136),(364,8302007711854417215540),(367,76775940166535082624819294),(373,9408839379524223475862),(374,12416639028),(375,12416639016),(376,136901614297128),(378,12415565864),(379,72846340952451042572828712),(380,16711622696),(381,118209782267944),(382,4685950424115912826933),(383,1044961012262281237),(384,55528894308381),(386,66497266479428222669914165),(389,62128917037073),(390,103915459944500),(391,463909248687333417),(398,2039860),(400,1876020),(401,277331515718263861816842534956),(403,77379554481080115716161564),(405,1116971880478941276),(408,631415917375819351915316256820),(410,7583539217),(414,139653278580833),(416,9372026980913873535142),(417,3911128621273931890692),(418,118209782341684),(419,387322213545590788),(420,279806488954918483400961171522),(421,105016045478050),(422,572013784303525958),(426,9187564039927376830671),(427,105015642783906),(428,122060555919507),(429,1148554810352140328),(430,114358941220999),(431,15302492357),(434,1040432681274490920),(439,1085469776657268776),(440,1148550411231879313),(441,9408960997608910422173),(442,1117010915222388856),(446,14905446623357677412390),(447,972859992817410181),(448,1121515068900958358),(450,55531847098385),(454,8781690554583355826184),(456,614085361879020632493251395704),(457,8412535038509201039388),(458,594281345004011761899538546821),(459,851275997957562420),(460,15053020595190753755202),(463,17114259508),(465,1117012012653387862),(467,69825498636320),(468,9408920467960707399837),(469,9799016488),(470,136904835899432),(471,77077913128302342915104820),(472,6174449700),(474,7969961814928219332660),(475,7969822190144624566324),(476,13429734148748914237484),(479,63173937978606307440132229),(483,132506789388328),(484,9408623198495906701364),(486,12752183348),(487,8302034751047588905101),(488,1085469776657268881),(491,139652338909270),(493,122602459422802),(494,65289927187904618030145686),(496,69826572378191),(498,125358687658070),(499,534855083523314625403381751911),(500,8301863581822464622644),(501,517520899773209454755183632437),(502,72544293924448578298871861),(503,42540468493657344861576027869608779817),(504,72845455256526777952116878),(506,279806489139309349748372521004),(507,7969822190145362780213),(508,128108608659496),(512,9408807852128613974068),(514,74959193791883820064079992),(515,8302034736750716412046),(516,631422266265793366462084489255),(517,136353804320784),(518,495452590638030889),(523,132506789404712),(533,104465886789684),(534,7969822190144960208936),(535,9445746394416664912029),(537,127008022913064),(538,69521425955105633276846121),(539,884827),(540,860244157368016937),(543,9445818456959444689053),(544,1040457421292879912),(547,1040457421293019176),(548,9150620954450769625110),(549,571986292754423846),(551,122602056810576),(552,572019281995948094),(553,6493974569610130808872),(554,132506654728232),(555,495452588020785193),(556,42540326499458052276906483848052162722),(558,9445818459157528158248),(565,136353804419100),(567,34088551882793),(568,3691421725),(569,62127776063527),(570,9408920467961177104544),(573,9445746394416597434524),(575,1639377342089166892),(578,572019281996029993),(579,15034138720),(581,140203907621047),(582,1148535560844263476),(585,69827176570927),(586,1148550411231813822),(594,6510231629),(605,69824827482167),(608,32039412254173031276331052),(609,311992929939422362203222278210),(622,140203907670241),(626,77077913376038260135559344),(628,3959857188),(629,9445881505701805949078),(630,140203236507823),(633,136349576364152),(669,56631425835015),(675,9150598491985956544632),(689,16107004001),(692,69826572509201),(695,7181492262),(698,77380144857964065150337196),(710,69826572312624),(720,14831886418),(734,8486475169634144403604),(742,13691822215),(743,6778789975),(745,10805313564),(756,100615448461398),(761,9150598490336890331256),(771,10804756496),(777,572013781216305193),(778,1116978477548740695),(780,314473646016437503046470615084),(798,1751936540138848260),(799,53332622442525),(800,1769950938648330244),(801,1117016417612955768),(803,139654687866980),(804,1751958533056086060),(805,1823994134176776196),(808,6510190624),(809,117661570228367),(811,1153061706366836926),(814,62129789599785),(816,1008875592206434356),(821,9445746397716004733009),(822,76774980719650129333895310),(823,262470492037476332793191841836),(843,1769972931565568044),(845,1783483730447679532),(846,14499618272979467206722),(848,1842030525603495980),(849,34156176199688194714189870),(850,14942340130748496445506),(860,925797),(863,972895729294057607),(864,136355548954725),(866,5030582337589516297595698224988280),(872,1143994578694602878),(873,131951194325124),(891,572013783363805225),(920,55531511652393),(927,7637744768020833730696),(928,508963386433019940),(930,8302034751047588880529),(931,1013430327178879126),(953,1148550411634647238),(957,72845344589573134576918664),(958,1117012568181407864),(969,1121515066753286280),(975,3691421716),(977,101167351906336),(980,7584129041),(982,1116972980930379896),(983,32039965665502441817620524),(989,1121515066753286292),(996,75263897385221178379730998),(1002,10537320595),(1007,1148531717184946326),(1020,56631157776466),(1022,8523595838),(1025,29140413947945),(1026,990895282651799685),(1027,26391030841351),(1028,113260906021007),(1030,30240126869509),(1033,9150242665829321703544),(1037,34088551882774),(1041,67102135271651103778979985),(1043,77077913186856835860447377),(1045,53331682918429),(1046,53332488618013),(1048,1148519072331514006),(1049,6778290196),(1051,1843415),(1052,101167351906367),(1055,819740897712709653),(1058,1035913683047718933),(1059,7248511027),(1061,827421),(1062,633900262407274882162121506936),(1064,279253417023840293),(1066,17114530007),(1072,75264524615086170844102863),(1075,1153061707440652496),(1078,999453),(1081,140202833797267),(1082,8523620381),(1084,3691421732),(1085,55529028624425),(1086,1040476),(1088,69822679760934),(1090,55528894382121),(1091,7969822190145429897349),(1095,6789226060323517440008),(1097,17614360195764021198591594200123359236),(1098,8302007711854417330324),(1099,6778749010),(1100,6778789970),(1103,69521647351997886754103337),(1106,6174728260),(1108,62129185398825),(1110,69822679785510),(1111,1148550411634614491),(1113,1040481),(1117,7248601189),(1120,5838905373),(1126,1148550411634647206),(1128,999521),(1130,495452589698629654),(1132,8301953676907440742550),(1135,69825498636358),(1136,972878684649226273),(1139,125356539945014),(1140,8187953229),(1146,77380661380308377741394082),(1147,753747),(1150,9445881505701738938530),(1151,122060287959063),(1153,463901001746030614),(1154,463926292795285545),(1155,1080981568782991413),(1156,140203706269879),(1158,6510329888),(1159,13221199954),(1160,77380661308242536427020448),(1164,572019281996005463),(1165,569519521424225365397653946518),(1167,1071984270166900942),(1168,62870636653085369849487502),(1170,6174449684),(1175,136905304703076),(1176,594278926303732229409510375560),(1179,38085258972461381534007340),(1181,69825498636343),(1187,66497856833787026402869393),(1191,2751701009),(1192,1144000075715584033),(1193,62128917299292),(1198,83018967040070),(1199,9408668240540165488790),(1200,8523218991),(1201,17114800343),(1208,827489),(1210,8187789357),(1212,8523726942),(1214,9445746394417134698656),(1215,8191210155471317213326),(1219,572019281996030039),(1221,1810559),(1222,972878685320429701),(1225,62126970707985),(1229,4401748402645823513273701432918152),(1230,1080981565830127687),(1231,56630687973398),(1232,1148554809278390456),(1235,16711901399),(1236,6509895697),(1238,1040432681274491015),(1245,572019282331623472),(1246,1085494519158923462),(1248,131951059410985),(1250,68010194893606654997430422),(1254,5503361029),(1257,5503361053),(1258,72846562295392469364818062),(1260,140754602934335),(1264,1035947775090065607),(1265,7583637536),(1267,495452590436704297),(1268,7584178224),(1272,6510305348),(1275,1819512527265333292),(1283,8892357587952733921380),(1285,107),(1286,8523751525),(1287,876636),(1288,753723),(1294,13355319304),(1295,140754602934455),(1296,9445746397715938082973),(1298,9445746394417134674080),(1299,827469),(1301,8523489359),(1302,59380540940324),(1305,999919526551462038),(1307,1148538314254688406),(1308,8523595835),(1311,972895729361354888),(1313,8188108845),(1317,1004420926618452022),(1318,1769964133459124242),(1322,6174416941),(1325,118210252169382),(1327,101165003055239),(1328,1153061708514443471),(1334,9445818460806795624557),(1337,1085495069048758447),(1341,38085074311363111413989420),(1344,745540),(1345,463926292258414633),(1348,13221019656),(1350,1153061708514517214),(1352,794691),(1364,9408924972660719100111),(1371,56631426146372),(1381,9999671349),(1382,69826572509278),(1383,827484),(1388,140200014823574),(1389,7584129116),(1390,122060287959223),(1392,1035946675980648582),(1395,118759605018759),(1396,62129319985231),(1397,972878685320413319),(1403,6912983127),(1409,6913040420),(1411,6174384160),(1413,1117020816129425449),(1414,69827176546359),(1430,1564720),(1431,8301967182757513920662),(1434,9194487876),(1435,122060220711095),(1442,1153061708313141438),(1450,69826572509239),(1452,8301958157414907936913),(1454,8523276336),(1459,1842008535035191302),(1460,794692),(1461,549711270947254737214635131022),(1465,1013431976379072695),(1468,6174384165),(1469,131957436235919),(1470,50581092057133),(1472,6912925718),(1479,62129789739056),(1480,6510272532),(1491,9445746396616225054880),(1494,6778749015),(1501,1144032512986611838),(1509,14315123789751604518916),(1519,122060287959187),(1524,1116979029250982008),(1529,262470492037476332792856092678),(1538,999917878961954963),(1551,6174449693),(1552,434205),(1561,454892702644117512),(1567,463904850171043881),(1569,69826572509246),(1573,463901001410486280),(1574,55528894308372),(1575,827483),(1578,963883583311110295),(1589,140754603065407),(1601,56631627259945),(1610,7583809577),(1613,884795),(1616,7583809581),(1619,262474118076930293647676858374),(1620,1564704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5a026c8ff0099 0x25c3e589710642 0xdfa045c08b0016 0x2c246409781fa) (w 0xabc30740bd8116 0x123c64a8a11062e 0x1d0414a8c4b004e 0x3404587b30016)) (q (w 0x22c3db8025017a 0x276402140cd801a 0x103c11a81eb095a 0x123c508800d0c22) (w 0x2c2f8813f0c76 0x1ecc06685290f72 0x94006808b017a 0x1ecc0ad87168087))) (q (q (w 0x10e0458043001a 0x343bf802913c5 0x2e045800b004a 0x7aa05ec9e30049) (w 0x19e434b869d0806 0xc5c3da829702f2 0x325411c86b90626 0xe400687b90f22)) (q (w 0x2c273813f017a 0xe6012808b0086 0x1ee401c80af0e2d 0x94006808b0016) (w 0x142005c08b014a 0x6cc0624039931a 0x98c403863c8087 0x6741dc8a7b0daa)))) (q (q (q (w 0xec44b881a50066 0x33c00488f7087a 0x282c247892501aa 0x2c2df861100a3) (w 0xa44021408b804a 0xc4419f817102da 0x22c3c0810f09c2 0x5b2045c08b05aa)) (q (w 0x1bd40c080438086 0x292c18880fd01ca 0x123c18882910c22 0x27c2052c6111496) (w 0x98c26181ff070e 0x19442788a7b07b2 0x29401484f5160e 0x943088a911422))) (q (q (w 0x22c2228a0b091e 0x22c330808b091a 0x40c215408b8c22 0x2da44018222814b) (w 0x2be15889710066 0x2de405ec25f1795 0x312c0e781fb004e 0x2da41dc860e819b)) (q (w 0x43e36a80d1891e 0x4be2478a0f04be 0x1c7407e83af0359 0x1384148413f8e02) (w 0x91c1008063027e 0x26a4307817102ea 0x4c066812f160e 0x2bc2478a0f0622))))) (q (q (q (q (w 0x16fc0458313062e 0x3364b880250016 0x209a097c971025d 0xebc0fd83c9038a) (w 0x5d437d82470e2e 0x90458389a90c1e 0xc44009800d025e 0xc5c057848f019a)) (q (w 0x2c2df808b0626 0x2fc16d40cd804a 0x279c3e240bf8572 0x177431682910b22) (w 0x182c24c8260825f 0x16fc23f413f8c1a 0x1f1c12f86d50016 0xd4c115828e8287))) (q (q (w 0xcfc30684c1093a 0xc5c18982cf000a 0x289c3e3825f0cee 0x334270812f0286) (w 0x1ecc04580250622 0x7ea0a1c00d019a 0x182c3e182470812 0x1ecc270812f1486)) (q (w 0x50c012800b001a 0x22e188808b019a 0xc44066c2710015 0x122c00541438116) (w 0x50c3bf814f8116 0x1e7c05e4143801a 0x11c2f280271126 0xb1c298840d03f6)))) (q (q (q (w 0x169c0298c4b039e 0x1ee426a8b450b22 0x2c3198311019a 0x50c01282cf000a) (w 0xb12013c08b001a 0x7ec0ce82470792 0xa6c47a8053039e 0x9c40a782bf09aa)) (q (w 0x22c31980270482 0x2c01280130622 0x11e0398020804f 0x82013c027066d) (w 0x17c06d408b80da 0xac4401405f919a 0x211c4748260817b 0xcc1118b68819b))) (q (q (w 0x61c02140db826e 0xe2a021c4e10206 0xeec19181f906ce 0x326c50881a509d2) (w 0x4de11c80090516 0x4fc08685dd0a75 0xa2c14381370d36 0x6ba086c20d0012)) (q (w 0x4343e241378932 0xa1c28b85bf01b6 0x9c505800b0516 0x192408740db804a) (w 0xc82087c48f1422 0x25c408740db81b6 0xa2c1438a0b0287 0x1cc421d82c8829f)))))) (q (q (q (q (q (w 0x5563e1889f0346 0x1e040aa832d0149 0x2c2df8025029e 0x50a06dc0db004e) (w 0x36c3d982870516 0x16fc012800d1416 0x15a06dc0270016 0x53c013405789c2)) (q (w 0x50e012800b0b7e 0x17842f382b70199 0x4fc270812e819b 0x4be14583110626) (w 0xf7c15b87af0199 0x4bc22b830f05ae 0x73c3e382cf000a 0x1a92066c28b03a6))) (q (q (w 0x3345138a83189e 0x1f143d981cf06fa 0x16fc00681430f8e 0xb3c00280270016) (w 0x43a066c02501b6 0x36e2478a55050e 0xe2c0fc80650215 0x2492085c0cf05fe)) (q (w 0xd8c106810b026e 0x145c2a587730642 0xa2c14387c70f2a 0xe5c4a3410b8b7e) (w 0xd1420080e1030e 0x4c240849d0e32 0x1f0c09e82930dfa 0x2c01280270216)))) (q (q (q (w 0x340a187b3019a 0x9c08587c3159e 0x940a180cd0016 0x21ec09788508217) (w 0x16fc013828710f2 0x9400687b30016 0x43e0a1810b0f02 0x7e41be828f0d49)) (q (w 0xb6a097c35303e6 0x7dc03280bf068e 0x17940168001051e 0xd4c09785211066) (w 0x1e5400685290b7e 0x12742448a270f8e 0x1f0c3c080270b4e 0x334085810f0642))) (q (q (w 0x2b3c0a180250016 0x50c08783210f86 0x22ec5858a6c8003 0xdc437a402d8a2e) (w 0x1942668a1e80cb 0x2c01386330526 0x1c02032c0250002 0x2c1b88463009a)) (q (w 0xa4c03284cd004a 0x6640008027004a 0xc82026c0010016 0x17c401687b5021a) (w 0x343dc82850b7e 0x17c420584250c66 0x2c01380250526 0xb6000804d00a6))))) (q (q (q (q (w 0xd4c3378063051d 0x10dc64d81e9144e 0x15dc12c87b5058a 0x169c27285d70a96) (w 0xa1c3198285005a 0x343c887b90516 0x17c4026840b084a 0x401380250526)) (q (w 0x11c05d40018016 0x108c1e8808f0262 0x5b441181690112 0x5f407d827905d6) (w 0x9607d82788017 0x9e03780750da5 0xb606c80df0da1 0x11e17781030245))) (q (q (w 0x5f43bd825d0171 0x14e104878e809b 0x1841ab82a300a9 0x1ac047811103be) (w 0x3f41778047005a 0x5202ac01300f2 0xaa43bd804d083a 0x1c2402a8052809b)) (q (w 0x1fbc0b8844502ee 0x77c17d40538002 0x594459805280ab 0x18609883aa80a7) (w 0x19618f82670c3d 0x1902030c06102d1 0x34c3348443005e 0xac4004804904fa)))) (q (q (q (w 0x44a8402f803a 0x14e0b280531166 0x3252035c21d01e5 0x7ac508865d126e) (w 0x103c5058053091e 0x1be45980010fea 0xcda03ac9710fad 0x282c4b880db00a2)) (q (w 0x22cc03780530b7e 0xa5405e80c280a3 0x158c01783190fea 0x744068001088a) (w 0xc5c18980ae803b 0x742df8445005e 0x760288053091e 0xbe401888504c1))) (q (q (w 0x86a028c1e11061 0x4c03f80810576 0x2be0bd8a3e80df 0x13b205cc3c70fb1) (w 0xbcc1ee40bd89c2 0x30e08180bf88ca 0x107c21740cd82f6 0xd5431a809d002a)) (q (w 0x42e04e814881b7 0x742086c9c51235 0x18c426685070396 0x8c00b8108821f) (w 0x22b442a87ce802f 0x5ec0618781039e 0x42623280230f8a 0xbe40bd80fd04ed))))))) (q (q (q (q (q (q (w 0x42624784650212 0x36e230848101b5 0x44620d84210029 0x1f445aa8add0f05) (w 0x320c3f0412f8fae 0x17ac09741379152 0x191c26784610046 0x11840118373026e)) (q (w 0x36e084848101b6 0x82087c461021d 0x4ac096810101be 0x62417c80f70756) (w 0x36e084846101b6 0x42a080c49d0e31 0x1334087850710c2 0x1c42084c4610c62))) (q (q (w 0x1274193410b8c26 0x18d404e8015083e 0x404232848106aa 0x5c2e98038813b) (w 0x310c08182f30622 0x119424e87230216 0x127438e4017813a 0x1c9a00bc023002e)) (q (w 0x4040848017093a 0x2ba411740178902 0x1c8c38d8513159a 0x126438e871f0e4e) (w 0x27c2f5849d0912 0x240808109002e 0x1204222802301b6 0x1fc0104017891e)))) (q (q (q (w 0x9c0c5873f00b6 0x2ec041801480b7 0x9c0c585f300b6 0x18cc21f8014804f) (w 0x1f3202dc17f0232 0x5e2478017106e 0x2d203fc18d0859 0x53201bc1b3006e)) (q (w 0x27618f826508e6 0x2cda05ac01710f9 0x4c11f40db8366 0x42600983968203) (w 0xc2085c01311f9 0x4c1ab40318026 0x46600981da821f 0x41a097c0131045))) (q (q (w 0x4c15d41078026 0x50e009834a826f 0x86a0a4c0130661 0x4c003414d8026) (w 0x53e009836e800f 0x257a0aac01308b1 0x4c00541658026 0x4e43e87f68017)) (q (w 0xd9206dc0db02d9 0x2dac06d416b85de 0x301408187470306 0x36e5b981b308c6) (w 0x6cc1e0809b0ef9 0x1c920bcc0b30176 0x6cc134417d9842 0x61607e813108be))))) (q (q (q (q (w 0xeaa0c6c20f0f99 0x64e095812701b2 0x2cc5f4815d0061 0xa8c39f845302f2) (w 0xeac185870700de 0x13841888137030a 0x5f40bd83a901fa 0x5763e6818d0fe6)) (q (w 0x11141d1806b0fb1 0x49c5738be880d7 0xcb418581f10e0e 0x5ec1d480fd0622) (w 0x5743f9806b02fa 0x1fda035c7cd031a 0x114c01b40b5816a 0x53c026806f0136))) (q (q (w 0xeac19584e105d6 0x5ec07e84e1030a 0xde05a817d002e 0x13652f81a70f59) (w 0x1340f8832d0085 0x249407280cb0e0e 0x5c07e84e1030a 0xde01b80b502fa)) (q (w 0x494021c0cb1249 0x3f42708bdf0756 0x1360be801702f6 0x20dc3e6803700d5) (w 0x81422087d8806f 0x5f2035c37b03c6 0xf0409c409b82f6 0x3c439f842707d6)))) (q (q (q (w 0x2d65f482a300de 0xc2c56d82030585 0x1e405a40f18562 0x249406a80f10e0e) (w 0x3e4085878d0482 0x1fac00b80bd09c2 0x18ec04d818d02fa 0xdc3e687f300d6)) (q (w 0xb4c293406b81fa 0x266c3ec825704a2 0x1c1c037897100f2 0x40449280cb01ca) (w 0x13841758455029e 0x5f400b817b041e 0xdc03587cd082e 0x25c407987d880d7))) (q (q (w 0x1ac026820e8137 0x312026c0fd0f9a 0x1fdc0918063143a 0x103c16788b303e2) (w 0x1ae07e817d02f6 0x1ac3c680f90025 0x1f343f989250196 0x1cc2009c04d002e)) (q (w 0x1f32026c04d002e 0xde01b854b01e6 0x1f62005c32d0015 0x20dc009804d006e) (w 0xde18c80d28027 0x682026cadb0fb5 0x2382035c4cd0c62 0xbe423284f501fa)))))) (q (q (q (q (q (w 0x1d420780f70756 0x2b6c3e140758bd6 0x17ac00b80750f96 0x1ae43e840758026) (w 0x13643e804c817b 0x17ac026887d0fe9 0x8c00b807500d6 0x16f2026c01308ca)) (q (w 0xc2c30380fd0086 0x8c3f28319183e 0x113c336404388ca 0x1b404781811262) (w 0x1c9c2de802d02c6 0x3943848181105a 0xb3c021861301fa 0xb6207802308ca))) (q (q (w 0x8c3c280cd0e39 0x1c240c380c28087 0x394242878f0e4e 0x103c016882d0086) (w 0x40c17983e6805b 0x1f143e786130f02 0xb60118465005a 0x75c4be8a2513c1)) (q (w 0x8c15687e48087 0x10e0c1804280d7 0x133c0c184390451 0x1194011806b01fa) (w 0x36a036c013009a 0x8c2678183017e 0x263436940758206 0xbcc13a80bf07ee)))) (q (q (q (w 0x1b443e878f0206 0x13401680f708ca 0x1f82016c0170026 0x30a036c0230c26) (w 0x307c07287230c0e 0x1fd43e5806d0f16 0x1fd4156804c80db 0x23c03a878a811f)) (q (w 0x4c00b802d00da 0xb60098963009a 0x1e0c3e182f31341 0x2b840738128809b) (w 0xbe41d580fd015e 0x1b607b84650046 0x308406586070b79 0x1194011892501ca))) (q (q (w 0x18d4021407581fa 0x10e4d384650046 0xab406585d30f91 0x1f3c03689251842) (w 0x1b603a84650086 0x211403ac1870141 0xe1462687010196 0xd6c2f580230fa2)) (q (w 0x15a047c46500da 0x1194036835b0c5e 0x1d437a4057811e 0x31341c280cb107e) (w 0xd6c2f580230f06 0x15e02b846500da 0x1d623281030701 0x1f0c026822d05a1))))) (q (q (q (q (w 0x922026c0230bd6 0x13443d87810602 0x1b41ad807500ae 0x4c01684650046) (w 0x28343ec4013802e 0x2242c583d2802f 0x1361258920805b 0xa1414c80270e0d)) (q (w 0xfe42a040278fe6 0xca4597405783c2 0xcb421f821680db 0x20141c840758c66) (w 0x5cc202408986b2 0x204a047c16d02d2 0x23043df40a180e6 0x3a446a40af8026))) (q (q (w 0x1f8c5bd836902da 0x12b4057872502f6 0xa442c880130f7e 0x18ec256820f0c56) (w 0x6f205fcca909ce 0x1f6427981bb05a6 0x11a42188899011e 0x2bc39287bf02f6)) (q (w 0x2d2061c01309ce 0xa8c22980b302c2 0x1e406181370102 0x12b405f81770e0e) (w 0x1c940bd820f09ce 0x2ce3f98235015e 0x2e3c2c88c6b08dd 0x139c31d8295041e)))) (q (q (q (w 0x2ce3f980b30f1a 0x8d2039c07309e5 0x2cc1968629095a 0x139c10787f30c76) (w 0x26c4b880b88167 0x1cc093409b8166 0x26a40658707025a 0x7c4234848f124a)) (q (w 0x1c94273817b0136 0x2a039c013015e 0x26a4383890d095a 0x2bc392820f0136) (w 0x282005c0730166 0x2fa42348125020a 0x94041842306ba 0x5dc383832d01f6))) (q (q (w 0x2cc039800b02e2 0x83c27380af0e4a 0x11443f1400b8026 0x1ce03b84f2804b) (w 0x276419b409b824e 0xd640188135004e 0x1eac17e87f709aa 0x1e3400987bf0fd6)) (q (w 0x2ce00587cd02fa 0x195c05b83c5077d 0x13cc0dd881b0622 0x143456580b301d2) (w 0x13541ac83ab0312 0x1f343d582fd0fee 0x4c3df87eb0016 0x1f62059c17d0f1a)))))))) (q (q (q (q (q (q (q (w 0x1fcc05980b58d72 0xac4108881a8167 0x192c12089f68173 0x101c1198101004e) (w 0x16dc1fd87e312fe 0x2e41888b450556 0x249444b80cf01aa 0x2cc240805d093e)) (q (w 0x1354218817d0312 0x1f343d582fd0fee 0x4c3df87eb0016 0x9c19b40b38f1a) (w 0x3a45658031026a 0x2cc27e83591036 0x1eac17e87f709aa 0x1efc3f5800b0f9a))) (q (q (w 0x9e0be878d0026 0x90401f87af121d 0x8408081bb010a 0xc441ea8099165e) (w 0x53205fc313062e 0x1e7a016c087005a 0x904020869b0032 0xec15083050f5a)) (q (w 0x5b405f877d005a 0xeac21882eb146e 0xc4c18b84d506b2 0x9c1888acb07da) (w 0x1eac17e87f70a06 0x6243c687bf0fd6 0x2c3e680b309fa 0x18b200cc01302fa)))) (q (q (q (w 0x13545c087e30b62 0x1f343d582fd0fee 0x4c3df87eb0016 0x52c150403b8f1a) (w 0x11240dd83f9072a 0x6407484f30076 0x10c401383111596 0x2cc27e83590756)) (q (w 0x1eac17e87f709aa 0x1efc3f5800b0f9a 0x660be878d0026 0xefa013c0b50fe5) (w 0xc4401d80b7079e 0x3a4279881b0376 0x14241d58acb024a 0x13540be818906b2))) (q (q (w 0x1f343d582fd0fee 0x643df87eb0016 0x1063c68013004e 0xea030c0610249) (w 0x2e4188806101d2 0x17449280cb019e 0x145c00c80410902 0xbf43fb84d5004e)) (q (w 0x1e343df87eb0f56 0x1f340be81890026 0x173429340198016 0xbdc0da858903de) (w 0x4d40184027878e 0x168426a805b0063 0x9c3ec879f0196 0x174c21882eb0202))))) (q (q (q (q (w 0x135421f829b09ba 0x1eac17e87f70c66 0x2c3e680190fd6 0x1efc3c688c10e4a) (w 0x13743f180670026 0x1f343d582fd0fee 0x4c3df87eb0016 0x22ea013c0190f1a)) (q (w 0x11740aa87d90aee 0x59c27d81010382 0x454098835905d6 0x9c1d5807100f2) (w 0xa6c46087250ba6 0x13743f1863309aa 0x1fac3d582fd0fee 0x6400587cd0f1a))) (q (q (w 0x151a013c0130f7e 0x13540138117044e 0x23043fb87250c66 0x1efc3f587ab05fa) (w 0x1e34009800b0f9a 0xfe401240198032 0x43c00b81b5043e 0x2fa40ef82e10622)) (q (w 0x4c3df82ef0246 0x3ec00587cd0312 0x3ec0c9811b0032 0x1f340c4801905de) (w 0x7a00bc7f70016 0x5c17780fb00a2 0x2c3e680af0e4a 0x1f6200bc7f30032)))) (q (q (q (w 0x8640cd81b51606 0x77c170810f054a 0x174c392812317d2 0x1f8c177800b1182) (w 0x1efc00c801702d6 0x5e00c80fb0026 0x1c940988be90191 0xeac07a80711182)) (q (w 0x4c3df8019002e 0x51c04c8166802f 0x7e2c8865c8033 0x33c325818f13ed) (w 0x10c44e682550f3e 0x1fac3d587f3052a 0x1e3400980170f7e 0x190c018877c804b))) (q (q (w 0x152c44b87d8804f 0x1efc21885a90bb2 0x190c11340318026 0x62442684a10a8e) (w 0x1eac17e87f68077 0x4c3df878d0fd6 0xa4c62587e28083 0x16c38388af00d2)) (q (w 0x2fa2028c4d504a6 0x206c3c640198032 0x30fc3f1405b8622 0x5c61987d900be) (w 0xfba02fc3110f1a 0x18c02f82850062 0xbac08080190246 0x120426a829b03e2)))))) (q (q (q (q (q (w 0x1254319803b09f6 0x1c940c480510a8e 0x1efc3c680171182 0x10400587cd0026) (w 0x3a402d4019804a 0x1442a384950032 0x9446087250082 0x5c00987bf0f1a)) (q (w 0x26b200cc00b0f9a 0x963f18be9023a 0x15a43f182070719 0xc614a80690826) (w 0x164c256866b0cb9 0xee3fb87e305be 0x14340af804d0609 0x10845ac80830122))) (q (q (w 0xec2948025004e 0x18dc01887070126 0x1c940c4801901f6 0x5c3f987f71182) (w 0x2c3e680130f7e 0x143a013c7f71316 0xa043218a210be6 0x9c31b80310e0e)) (q (w 0x1fdc46087250312 0x5c3f9800b0f9a 0x2422013c0130f7e 0x13543838413003e) (w 0x22412580ba803f 0x7c2f980a100de 0x13540b481310506 0x7e07d832d0312)))) (q (q (q (w 0x7c02e84fd0555 0xcb426a84750fe6 0x202456c401f8312 0x1f7c07d832d02da) (w 0x13b408c801f011e 0x3ec26a832d08ea 0x9c46087250312 0x1efc00c800b0f9a)) (q (w 0x175200fc0170026 0x55c01f824b0a4a 0xb8404281bf0242 0xfec5f481ed0042) (w 0x10641d2816f0132 0x4642c4823106b2 0x62407d806d09a6 0x7c0be813d0fb2))) (q (q (w 0x5c00c800b0f9a 0x9e00b8293165a 0x107c2c38a890059 0xda40c48a330efa) (w 0x1f3400f80130f7e 0x5f400c80fb0016 0x1efc21883da805b 0x9c4e240318026)) (q (w 0x1f640348189005a 0xa4c09e8b2d01f6 0x2c3e6801902fa 0x262c3f180170062) (w 0xa9c0f440278fee 0xd6409780a10102 0x10c41ed802d81f6 0x4c3df801902fa))))) (q (q (q (q (w 0x1f3401387070fc6 0x4ba018c01f0016 0x3ec321809507e2 0xc401dc4a10a8e) (w 0x6240138707084a 0x2c3e6801f02fa 0x50c0ab40278032 0x942ea88d9049a)) (q (w 0x6242a589bd0b12 0x6407d852902fa 0x2c3e684190736 0x1424013801f0b52) (w 0x152c53981190832 0x5f40c48027003e 0x6407d800b0f9a 0x194c4048544804b))) (q (q (w 0x9419b831102da 0x9c61987d90a96 0x1c1c07d829300d2 0x7c0be80130312) (w 0x6400587cd002e 0x152c03e891e804b 0x12b42698c330fb2 0x1c1c1498069004e)) (q (w 0x1f3400b801f0026 0x9200bc7f70016 0x5e3fb80171316 0x2d64182815f07e1) (w 0x190c041835d17d2 0x5f40c48019005a 0x2c3e68017084a 0x5c212803b003e)))) (q (q (q (w 0x1f3400f817d0312 0x1d200bc0190016 0x7c0be801709aa 0x2e00587cd0032) (w 0x1c8c38e89870e4d 0x1f0443a8716802f 0x6431f80168033 0x7e00580230026)) (q (w 0x7a012c40f1055 0x660098019096a 0x5c00c80250fe9 0x5c0ba800b0046) (w 0x8c0098011001e 0x4c008400f8016 0x4c0ad8906802f 0x8cc1a88bf28033))) (q (q (w 0x229449284af0966 0x1c4c24789530862 0x7e011871d0e3e 0x1c8c00f820b0e21) (w 0x2c00980190e2e 0x4c243400f801e 0x2304008400f801e 0x11ec0e640198026)) (q (w 0x18c40c184d508ce 0x1c8c5aa87270152 0x1bb200fc0230e3a 0x2e0407487a900fe) (w 0x1c7423385eb0e36 0x7c38882f10046 0x3c00580130e2e 0x26ea007c0190e46))))))) (q (q (q (q (q (q (w 0xc541f084b90d46 0xa5448c8c430636 0x1c8c056800e803f 0x1eea007c00b0032) (w 0x173c3e2401982f6 0x9e2f587d0804b 0x440058023004a 0x6544cf40258026)) (q (w 0x12cc1cc8b9116ce 0x22943fc8351095e 0x103c5058431091e 0x44243800906d2) (w 0x342012c0250026 0x2d9c36e897116fa 0xb621882b10466 0x6ec0da80ff02c9))) (q (q (w 0x225c3eb83ad0a4e 0x2da4019834f0aee 0x1fd4492802d0f16 0x8c3f0899d11be) (w 0x1ef4218848f0f4e 0x1f2c00582f90026 0x12cc57b4031804a 0xcc11c819d0646)) (q (w 0x2eb421883b1094a 0x1e9c00580230fc2 0x1f2c00987bd091e 0x1e12012c031004a) (w 0x1f7400482fd01f6 0x8c2f580bc8063 0xbe44ae81928067 0xda421884670312)))) (q (q (q (w 0x3c01280170066 0x18c44740178016 0xbf43c2879305e6 0x1f7423381890062) (w 0x5c14a8025001e 0x44004800b0046 0x2400b801f0026 0x9a00fc0130022)) (q (w 0x22a4013c00b0046 0x3ac0764031802e 0xa544f48903139a 0x4c00880310862) (w 0x35c01c4031802e 0x6407d82f301b2 0xce3c784670312 0xdcc28780ab00b9))) (q (q (w 0x18c40bf84d508ce 0x244402e40338066 0xee0c582250222 0x2c00f80310065) (w 0x5e00b8025001e 0x3a40118b810fc1 0x62423382f90326 0x2b9c4e08b2c803f)) (q (w 0x36406f80210072 0x1e2c179801901f6 0x119c3f387a705fa 0x4c3de801f0312) (w 0x94005800f002e 0x1a4619892e8033 0x2a401d87051382 0x7c00c87f50c62))))) (q (q (q (q (w 0x9400b87bd08ce 0x3e0058013001e 0x2a00bc5eb0015 0xb43e8401980d6) (w 0x3c2df800b0046 0x4c008848f0012 0x2c2f5892512e2 0x82c3f2401f891e)) (q (w 0x8c3c2860d0bf6 0x96005801f091e 0xda446f80170fb5 0x960098011004a) (w 0xb62f5820b0f05 0x25c4005801f004a 0x7c04f8486803f 0x96007800b0026))) (q (q (w 0x13544338a21140d 0x184c00b87db0726 0xb3c0078635004e 0x119c008843113a6) (w 0x7c243800b004a 0x288400a40178026 0x60c26a8213087e 0x313448288450032)) (q (w 0x18d40118467002e 0x121c012800f0016 0x5e0098011003e 0x2e9c20f84c90029) (w 0x12742e9850b0a22 0x119c00786350902 0x4c00f84870016 0x3c43e8646801f)))) (q (q (q (w 0x2c00b802d0016 0x272005c025027a 0x2a007c2b104ce 0x18041a44013803a) (w 0x3e249800f00ca 0x50406084771499 0x28e4346879f0672 0x3c6538191053a)) (q (w 0x220418c8ca10092 0x2413d400f8562 0x5e0318244802b 0x43e7801d0f81) (w 0x43c740198016 0x7e00087ce803b 0x1e7a00dc41f0035 0x43c52d4023806e))) (q (q (w 0x9e0008726804b 0x5aa016c26b035d 0x111c21983f318aa 0x29c3db403180ae) (w 0x169c554891e8067 0xcc3bf827b0f82 0x1ef43db84170012 0xde41b8033890e)) (q (w 0x10cc3c08015003d 0xe600580158f8a 0xee11e8a2b0711 0xce01980370071) (w 0x64c2f48077110d 0x28343da403785de 0xfe00087c08073 0xe6019800b0072)))))) (q (q (q (q (q (w 0x240074041906e 0x10cc00787808093 0x1f1c01c80330012 0x2c020801f0f8a) (w 0x18cc2688a8c801f 0x1dfc13d87c10162 0x243db87bd0062 0x792018c837001e)) (q (w 0x111c1a085b518aa 0xfe417781e100ae 0x1dfc3dc80488067 0x16fc3db86110066) (w 0x2c01f800f0062 0x8c00f400f906e 0x5424340318f02 0x2a007c00b001e))) (q (q (w 0x3e0078015801a 0xce0058001046d 0xcc29488b3001d 0x2c294800f00a6) (w 0x12642448112801f 0x22cc2fd80090c1a 0xc3e087b90632 0xce00a800b001e)) (q (w 0x183424083590755 0x3c00187c10bf6 0x540058c210e2e 0xd3403d802c8073) (w 0x2411780fb047a 0x7242fd88d10f72 0x3ec11e804e8083 0x12b401c822f0082)))) (q (q (q (w 0x126417787b90012 0x17ec468860d0912 0xcc3bf80030f82 0x2c00780150f6e) (w 0x47c051838a8067 0x2d9c21d81ab06da 0x167412182730732 0xcc4bc8acd0c32)) (q (w 0x2430684990912 0x1f042fd87b70f72 0x54005800f0006 0x5600580530007) (w 0x3f426783110219 0x118c24085d30226 0x21f411c83bb1842 0x24011860b0f02))) (q (q (w 0x17ec0018445001e 0x182019ca0b002a 0x34c07e84cf0622 0x118c01380cb0312) (w 0x7400f84710f3e 0xc22280150066 0x1540a2401d8016 0x5ec01b8463008e)) (q (w 0xce0018445003a 0xdc019811b0039 0x111400a801d02f6 0x5c43d140338006) (w 0x7408182ef01ba 0x1afc57040378006 0x74081800f006e 0x308438c400f8006))))) (q (q (q (q (w 0x54019800f08c6 0x111401840038006 0x2582007c0130016 0x4fa00ac003050e) (w 0xc5414585fb027a 0x5419c833f13c6 0x163409f401d8006 0x44c18a83330f5e)) (q (w 0x8e40fa887d0776 0xc00485fb027a 0x6400e8a0b002a 0x7140124015888a) (w 0x9040ce828b03f6 0x4c001800f002a 0x8c3e0400f906e 0x2c00782bf0002))) (q (q (w 0x1f02009c00b001a 0x2c24380011166 0x2adc0ec4015801e 0x11432583430d26) (w 0x33c06a843b0bca 0x67414581510896 0xb3c09f802d005e 0xc542fd813d07ae)) (q (w 0x122424c81c90226 0x1ee4001800910fa 0x5411b801309ce 0x4e007800b0002) (w 0x4c14a858d0d45 0x12640e48113062a 0x8dc1eb887d0912 0x2400a84e70002)))) (q (q (q (w 0x3c3dc800b0006 0x162001c00b001a 0xc18e400b895a 0x4e0018320801f) (w 0x2e18c800b0ff9 0x61c57583b70041 0xc3200ac00301c2 0xc07140198006)) (q (w 0x8e00182ca803b 0xe7a012c0030211 0xc1da402d8006 0xc600183cc805f) (w 0xbb2019c00307d1 0xc07040378006 0x10600181488073 0xa2022c00305e9))) (q (q (w 0xc1a240298006 0x12600182cc808f 0x1a026c00305b1 0xc05240078006) (w 0x4940b9808a8007 0x25d4025404f8072 0xa342cf859d1102 0x3411b85fb0632)) (q (w 0x12e0e780010ade 0x16a404c837913a9 0x7c3e6405389a6 0xfe01f87be80ab) (w 0x41c00ec01d012d 0x16601c803c80af 0x16e0148ca90005 0x1766278a270225))))))))) (q (q (q (q (q (q (w 0x4c3e187c70632 0x16c00288b30f02 0x1ecc00983e4800b 0x16e49d8005800a) (w 0x343c68029074d 0x16e007805b000a 0x1202fc00f0f99 0x1602d805f001a)) (q (w 0x16e00987b5106e 0x16a02fc00f0fb1 0x4c02f805b801a 0x4ac4c680c680bf) (w 0x1140c180fd005e 0x186002802f88c6 0x17600284e700b9 0x18e18c87b900be))) (q (q (w 0x3ec41c87b900b9 0x18c15f804500be 0x3ba031c00900c2 0x282c00483190016) (w 0x176505805c8017 0x289c01d8a810731 0xc6c18a86a111ce 0x282c2fd8a4300ba)) (q (w 0x14a421a403b8026 0xc443fe80ef095a 0xdc001804705ce 0xec00284630206) (w 0x2400284630016 0xe02f80631416 0x282c004804b0275 0xc2005c00300c6)))) (q (q (q (w 0x2c15f805d0622 0xe02f80090006 0x2d7414980570e0d 0x142318043099e) (w 0x3c3f9400980c2 0xe444a40098012 0x40c01b803d0017 0x3c00284630f1a)) (q (w 0xe00180110012 0xa004c37508b5 0x1cc0054011801a 0xca018c045009a) (w 0xda45c080e9166a 0xc02f8353000a 0xcc3ea80c68077 0x10e022804909e6))) (q (q (w 0x1c427b83590041 0x16ac0ac857500ee 0x4c14f8045082e 0x11c01d87e2808f) (w 0x9400c860d0902 0x11400280310086 0x4401e80110bf6 0xc643687248033)) (q (w 0x21436280530041 0x54c0ab81330202 0x9401c818306b2 0x12e4159825b0b42) (w 0x1430e8b0d095a 0x23425d87250632 0x1f8c02f84310bf6 0xc00c878d0dee))))) (q (q (q (q (w 0x17ec43680110f56 0x102c1498034804b 0xc2014c029088a 0x48c01480a1020a) (w 0xdc0c180fb00b2 0xc00285fb004a 0x1600780110032 0x1fca008c09b0259)) (q (w 0x3c0028003001a 0xc506805a8007 0x3c0098003016a 0x1f6400087da8007) (w 0x25c4002c0030026 0x2c03b8bba8033 0x212c2318027009a 0x6400f8001007e))) (q (q (w 0x7e0018045000a 0x1efc00c802f00a9 0x3400fc003003e 0x114033800a804b) (w 0x5ec23480108017 0x7c022844509ce 0xd62008c0250072 0x1c01084eb09fa)) (q (w 0xcc03b807109aa 0x6240058b8101d2 0x1fdc00f801100aa 0x18540018025008a) (w 0x16012801f000a 0x1fdc00284dd0fc5 0xc01280190f9a 0x4c01287d90d82)))) (q (q (q (w 0xcf402a4005801e 0x492003c0130006 0x62407e81d7002e 0xc3ed84630072) (w 0xac013400b8026 0xc3ed83530016 0x1fdc006803f0026 0x852003c0070006)) (q (w 0x2e00980070002 0x1654516819f07e9 0x144c0e785310b2e 0x15e464d80050af2) (w 0x288400d850e801b 0x18cc26684630312 0x1c1a008c0070016 0x44392894f06e2))) (q (q (w 0x14003800b0002 0xdd401181bc8023 0x543a2804f06be 0x4266887308c6) (w 0x1c1a00ac0130316 0x1fcc3ec80150f52 0x4400580130002 0x740044015800e)) (q (w 0x133419a870708c6 0x1c9400887f30016 0x260038001002a 0x13540288a610a8d) (w 0x1c31980010f1a 0x102008c0050016 0x120401c84d509da 0x343f18431112e)))))) (q (q (w 0x264c20587eb0f56 0xfc00087d906a6 0x1fcc00980050006 0x4005878d0022) (w 0x1c0168009000e 0xc015846a8007 0x43ec83530012 0x78013000e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h28 h30 h32 h36 h42 h44 h52 h58 h59 h62 h64 h76 h79 h100 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1015 u28 28) u52 52) u148 148),(R u36 Z2016 36),(R u57 Z3117 57)⟩,⟨Z287,(R u85 Z1171 85),Z2329,Z3488⟩,⟨(R u76 Z547 76),(R (R Z1470 u30 30) u157 157),Z2476,Z3911⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1814 u100 100),(R u62 Z2770 62),Z4056⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z1040,Z2052,Z3245⟩,⟨Z370,Z1218,Z2370,Z3525⟩,⟨(R u76 Z611 76),(R Z1579 u15 15),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3956⟩,⟨Z897,(R u101 Z1892 101),Z2829,Z4092⟩⟩,⟨⟨Z88,Z1076,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3319⟩,⟨(R u1 Z411 1),Z1296,(R Z2406 u15 15),Z3694⟩,⟨Z672,Z1659,(R (R Z2642 u113 113) u123 123),Z4008⟩,⟨Z932,(R u101 Z1933 101),Z2863,Z4132⟩⟩,⟨⟨Z139,(R u21 Z1133 21),Z2255,Z3417⟩,⟨(R u76 Z497 76),(R Z1388 u89 89),(R u79 Z2427 79),Z3823⟩,⟨(R u79 Z767 79),(R (R Z1760 u100 100) u106 106),(R Z2696 u100 100),Z4033⟩,⟨Z971,(R u37 Z1971 37),(R u57 Z2925 57),Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1022,(R u36 Z2022 36),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z293,(R u32 Z1191 32),(R u62 (R u42 Z2335 42) 62),Z3495⟩,⟨Z554,(R (R Z1496 u89 89) u125 125),Z2483,Z3917⟩,⟨(R u76 Z816 76),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2792,Z4060⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1050 21),(R Z2059 u100 100),(R (R Z3260 u123 123) u125 125)⟩,⟨Z383,Z1227,(R (R Z2380 u106 106) u126 126),Z3611⟩,⟨(R u76 Z615 76),(R u79 Z1596 79),Z2594,Z3982⟩,⟨Z903,(R u101 Z1898 101),Z2838,Z4096⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1103 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u79 Z2412 79),Z3756⟩,⟨Z715,(R u37 (R u1 Z1678 1) 37),(R (R Z2646 u113 113) u123 123),Z4017⟩,⟨Z942,(R u101 Z1937 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4136⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1143 21),(R (R Z2270 u100 100) u106 106),Z3424⟩,⟨Z512,(R (R Z1393 u89 89) u123 123),Z2437,Z3866⟩,⟨(R u79 Z773 79),(R u36 Z1773 36),Z2700,Z4040⟩,⟨Z983,(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1030,(R u36 Z2029 36),Z3211⟩,⟨Z333,(R u32 Z1197 32),(R u42 Z2342 42),Z3503⟩,⟨Z558,Z1553,Z2487,Z3945⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1874 37),Z2806,Z4083⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1062 85),(R u57 (R u42 Z2067 42) 57),Z3296⟩,⟨Z397,(R u57 Z1239 57),Z2385,Z3661⟩,⟨(R u79 Z645 79),(R Z1601 u96 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3991⟩,⟨Z920,(R u37 Z1906 37),Z2849,Z4102⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1107 85),Z2201,Z3328⟩,⟨(R u42 Z477 42),Z1352,Z2416,Z3773⟩,⟨Z719,(R u42 (R u36 Z1723 36) 42),Z2678,Z4024⟩,⟨Z946,(R u101 Z1941 101),Z2906,Z4141⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1157 85),(R u37 Z2284 37),Z3430⟩,⟨(R (R Z534 u12 12) u15 15),Z1429,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3900⟩,⟨Z777,Z1785,(R u37 (R u21 Z2720 21) 37),Z4044⟩,⟨Z989,(R u101 Z1995 101),Z3052,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1036,Z2045,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z344 79),(R u32 Z1202 32),(R u62 (R u42 Z2346 42) 62),Z3519⟩,⟨(R u76 Z605 76),(R u32 Z1560 32),Z2548,Z3952⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),Z2814,Z4087⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1068 85),(R u42 Z2124 42),(R (R Z3313 u96 96) u126 126)⟩,⟨Z404,(R u57 Z1251 57),Z2394,Z3670⟩,⟨Z651,(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),Z2627,Z4001⟩,⟨Z924,(R u37 Z1911 37),Z2855,Z4127⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1112 85),(R Z2218 u105 105),Z3372⟩,⟨(R u76 Z486 76),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3813⟩,⟨(R u79 Z753 79),(R u42 Z1730 42),Z2686,Z4028⟩,⟨Z962,(R u37 Z1960 37),Z2910,Z4145⟩⟩,⟨⟨(R u76 Z184 76),(R u85 Z1167 85),(R u101 Z2304 101),Z3470⟩,⟨(R u79 (R u76 Z543 76) 79),(R u76 Z1440 76),Z2468,Z3905⟩,⟨(R (R Z799 u12 12) u15 15),Z1810,(R u62 Z2764 62),Z4049⟩,⟨Z1001,(R u101 Z1999 101),(R Z3103 u123 123),Z1001⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1016,(R u36 Z2017 36),(R u57 Z3118 57)⟩,⟨Z288,Z1180,(R u42 Z2330 42),Z3489⟩,⟨(R u76 Z548 76),(R u85 Z1475 85),Z2478,Z3913⟩,⟨(R u79 (R u76 Z810 76) 79),(R u36 Z1819 36),(R u62 Z2771 62),Z4057⟩⟩,⟨⟨Z35,Z1041,Z2053,Z3246⟩,⟨Z371,Z1220,(R (R Z2376 u106 106) u126 126),Z3546⟩,⟨(R u76 Z612 76),(R u79 Z1591 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3957⟩,⟨Z898,(R u101 Z1894 101),Z2830,Z4093⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1077 21),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3320⟩,⟨(R u1 Z414 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2408 u15 15),Z3752⟩,⟨Z684,(R u37 (R u1 Z1666 1) 37),(R Z2643 u113 113),Z4010⟩,⟨Z934,(R u101 Z1934 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4133⟩⟩,⟨⟨Z141,(R u21 Z1140 21),(R u76 Z2256 76),Z3418⟩,⟨(R u76 Z499 76),(R (R Z1389 u89 89) u123 123),(R u79 Z2428 79),Z3824⟩,⟨(R u79 Z770 79),Z1765,(R Z2697 u100 100),Z4034⟩,⟨Z972,(R u37 Z1972 37),(R u57 Z2926 57),Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1023,(R u36 Z2023 36),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z296 u69 69),(R u32 Z1193 32),(R u42 Z2336 42),Z3496⟩,⟨(R u79 Z555 79),Z1532,Z2484,Z3942⟩,⟨Z818,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2798,Z4061⟩⟩,⟨⟨(R u1 Z43 1),(R u21 (R Z1059 u5 5) 21),(R Z2060 u100 100),(R Z3261 u125 125)⟩,⟨Z386,(R Z1229 u96 96),(R (R Z2381 u106 106) u126 126),Z3613⟩,⟨(R u76 Z616 76),Z1597,Z2610,Z3983⟩,⟨Z904,(R u101 Z1901 101),Z2839,Z4097⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1104 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨Z459,(R u122 Z1329 122),Z2413,Z3757⟩,⟨Z716,(R u101 (R u65 Z1692 65) 101),Z2674,Z4018⟩,⟨Z943,(R u101 Z1938 101),Z2894,Z4137⟩⟩,⟨⟨(R Z162 u12 12),(R u21 Z1144 21),Z2276,Z3425⟩,⟨Z528,Z1422,Z2439,Z3868⟩,⟨(R u79 Z774 79),(R u36 Z1774 36),(R u37 (R u21 Z2710 21) 37),Z4041⟩,⟨Z984,(R u101 Z1986 101),(R u122 (R u121 Z2974 121) 122),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1033,(R u36 Z2030 36),Z3226⟩,⟨(R u79 Z334 79),(R u32 Z1199 32),(R u62 Z2343 62),Z3505⟩,⟨(R u76 Z597 76),(R u32 Z1554 32),(R u57 Z2490 57),Z3947⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1875 37),Z2811,Z4084⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1064 85),(R u57 (R u42 Z2070 42) 57),Z3298⟩,⟨Z400,(R u57 Z1242 57),Z2387,Z3663⟩,⟨(R u79 Z647 79),(R u32 Z1614 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3992⟩,⟨Z921,(R u37 Z1907 37),Z2850,Z4124⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1108 85),Z2205,Z3351⟩,⟨(R u42 Z478 42),Z1355,(R u79 Z2417 79),Z3774⟩,⟨Z720,(R u42 (R u36 Z1726 36) 42),Z2680,Z4025⟩,⟨Z954,Z1957,Z2907,Z4142⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1158 85),(R u37 Z2287 37),Z3443⟩,⟨(R u79 (R u76 Z539 76) 79),(R u76 Z1430 76),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3901⟩,⟨(R u32 Z791 32),Z1791,(R u101 (R u85 Z2736 85) 101),Z4045⟩,⟨Z990,(R u101 Z1996 101),(R u122 Z3090 122),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1037,Z2046,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z346 79),Z1205,(R u42 Z2347 42),Z3521⟩,⟨(R u76 Z606 76),(R u32 Z1562 32),Z2560,Z3953⟩,⟨Z883,(R u101 Z1889 101),Z2815,Z4088⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1069 85),(R u42 Z2135 42),(R (R Z3316 u96 96) u126 126)⟩,⟨Z405,(R u57 Z1254 57),Z2399,Z3689⟩,⟨(R u79 Z657 79),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z2630,Z4002⟩,⟨Z925,(R u37 Z1913 37),Z2856,Z4128⟩⟩,⟨⟨(R u65 Z128 65),Z1129,(R (R Z2219 u105 105) u123 123),Z3412⟩,⟨(R u76 Z488 76),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3816⟩,⟨(R u79 Z760 79),(R u42 Z1732 42),Z2688,Z4029⟩,⟨Z967,(R u37 Z1961 37),Z2911,Z4147⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1168 85),(R u101 Z2311 101),Z3471⟩,⟨(R u79 (R u76 Z544 76) 79),(R Z1442 u96 96),Z2472,Z3908⟩,⟨(R u79 (R u76 Z804 76) 79),Z1811,Z2765,Z4051⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z2000 101),(R u62 (R u57 Z3106 57) 62),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1020,(R u36 Z2018 36),(R u57 Z3124 57)⟩,⟨Z290,Z1182,(R u62 Z2332 62),Z3491⟩,⟨(R u79 Z550 79),(R u85 Z1481 85),Z2480,Z3914⟩,⟨(R u79 Z812 79),(R u36 Z1822 36),Z2776,Z4058⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1044 21),Z2057,(R (R Z3258 u123 123) u125 125)⟩,⟨Z372,Z1221,(R (R Z2378 u106 106) u126 126),Z3557⟩,⟨(R u76 Z613 76),Z1592,(R u122 Z2581 122),Z3958⟩,⟨Z899,(R u101 Z1895 101),Z2832,Z4094⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1080 21),Z2170,Z3321⟩,⟨(R u1 Z420 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2409,Z3753⟩,⟨Z702,(R u37 (R u1 Z1672 1) 37),(R (R Z2644 u113 113) u123 123),Z4012⟩,⟨Z936,(R u101 Z1935 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4134⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1141 21),(R u76 Z2259 76),Z3420⟩,⟨Z502,(R (R Z1390 u89 89) u123 123),Z2429,Z3825⟩,⟨(R u79 Z771 79),(R u36 Z1770 36),(R Z2698 u100 100),Z4036⟩,⟨Z980,(R u37 Z1974 37),(R u57 Z2927 57),Z4153⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1024,Z2025,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z298 u69 69),Z1195,(R u42 Z2340 42),Z3500⟩,⟨(R u79 Z556 79),Z1543,Z2485,Z3943⟩,⟨(R u76 Z821 76),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z2803 u126 126),Z4062⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1060 85),(R Z2062 u100 100),(R (R Z3263 u123 123) u125 125)⟩,⟨Z392,(R Z1230 u96 96),Z2382,Z3644⟩,⟨(R u76 Z617 76),(R u79 Z1598 79),Z2613,Z3984⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),Z2840,Z4098⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1105 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3326⟩,⟨(R u42 Z466 42),(R Z1335 u89 89),Z2414,Z3765⟩,⟨Z717,(R u101 (R u65 Z1698 65) 101),Z2675,Z4020⟩,⟨Z944,(R u101 Z1939 101),Z2901,Z4138⟩⟩,⟨⟨(R u76 Z172 76),(R Z1154 u151 151),(R u37 Z2278 37),Z3427⟩,⟨Z532,(R u76 Z1423 76),Z2444,Z3896⟩,⟨(R u79 Z775 79),(R u36 Z1775 36),(R u37 (R u21 Z2716 21) 37),Z4042⟩,⟨Z985,(R u101 Z1987 101),(R u122 (R u121 Z2976 121) 122),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1034,Z2031,Z3227⟩,⟨(R u79 Z335 79),(R u32 Z1200 32),Z2344,Z3506⟩,⟨(R u76 Z600 76),(R u32 Z1557 32),Z2511,Z3948⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1878 37),Z2812,Z4085⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1065 85),(R u57 (R u42 Z2074 42) 57),Z3307⟩,⟨Z401,(R u57 Z1245 57),Z2388,Z3665⟩,⟨(R u79 Z648 79),(R (R u32 (R (R Z1627 u28 28) u30 30) 32) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3998⟩,⟨Z922,(R u37 Z1908 37),Z2851,Z4125⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1110 85),Z2214,Z3352⟩,⟨(R u42 Z479 42),Z1358,(R u79 Z2418 79),Z3810⟩,⟨Z721,(R u42 (R u36 Z1727 36) 42),Z2682,Z4026⟩,⟨Z956,Z1958,Z2908,Z4143⟩⟩,⟨⟨Z179,(R u85 Z1159 85),(R u37 Z2290 37),Z3449⟩,⟨(R u76 Z541 76),(R u76 Z1434 76),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3902⟩,⟨(R u32 Z793 32),Z1808,(R u101 (R u85 Z2742 85) 101),Z4046⟩,⟨Z992,(R u101 Z1997 101),(R u122 Z3091 122),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1038,Z2047,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z349 u69 69),Z1214,(R u62 (R u42 Z2348 42) 62),Z3522⟩,⟨(R u76 Z607 76),Z1566,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3954⟩,⟨Z894,(R u101 Z1890 101),Z2823,Z4089⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1073 85),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3317⟩,⟨Z406,Z1256,Z2403,Z3690⟩,⟨(R Z669 u69 69),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2639,Z4004⟩,⟨Z926,(R Z1931 u166 166),Z2858,Z4129⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1130 21),(R (R Z2220 u105 105) u123 123),Z3413⟩,⟨Z491,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2425,Z3817⟩,⟨(R u79 Z764 79),Z1757,Z2691,Z4030⟩,⟨Z969,(R u37 Z1969 37),(R u57 Z2923 57),Z4148⟩⟩,⟨⟨(R Z268 u5 5),(R u85 Z1169 85),(R u101 Z2317 101),Z3473⟩,⟨(R u79 (R u76 Z545 76) 79),(R u21 Z1458 21),Z2473,Z3909⟩,⟨(R u79 Z805 79),(R Z1812 u100 100),(R u62 Z2767 62),Z4052⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2009,(R u62 (R u57 Z3111 57) 62),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1021,Z2019,(R u62 Z3166 62)⟩,⟨Z291,(R u32 Z1187 32),Z2333,Z3493⟩,⟨(R u79 Z551 79),(R u85 Z1487 85),Z2482,Z3915⟩,⟨(R u76 Z814 76),(R u36 Z1831 36),Z2791,Z4059⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1046 21),(R Z2058 u100 100),(R (R Z3259 u123 123) u125 125)⟩,⟨Z373,Z1224,(R Z2379 u126 126),Z3610⟩,⟨(R u76 Z614 76),(R u79 Z1595 79),(R Z2590 u113 113),Z3960⟩,⟨Z901,(R u101 Z1896 101),Z2837,Z4095⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1083 21),Z2188,Z3322⟩,⟨(R u65 Z434 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2411,Z3754⟩,⟨Z704,(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123),Z4016⟩,⟨Z941,(R u101 Z1936 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4135⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1142 21),(R u76 Z2268 76),Z3422⟩,⟨(R Z510 u106 106),(R (R Z1391 u89 89) u123 123),Z2435,Z3854⟩,⟨(R u79 Z772 79),(R u36 Z1771 36),(R Z2699 u100 100),Z4037⟩,⟨Z982,(R Z1983 u167 167),(R u57 Z2928 57),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1026,(R u36 Z2028 36),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z331 79),(R u32 Z1196 32),(R u62 (R u42 Z2341 42) 62),Z3501⟩,⟨(R u79 Z557 79),(R (R Z1548 u96 96) u126 126),Z2486,Z3944⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z2804 u126 126),Z4064⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1061 85),(R Z2063 u100 100),Z3295⟩,⟨Z395,(R Z1232 u96 96),Z2383,Z3645⟩,⟨(R (R Z640 u5 5) u15 15),(R u79 Z1599 79),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3986⟩,⟨Z908,Z1905,Z2841,Z4101⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1106 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u42 Z469 42),Z1341,(R u79 Z2415 79),Z3769⟩,⟨Z718,Z1712,Z2677,Z4021⟩,⟨Z945,(R u101 Z1940 101),Z2903,Z4140⟩⟩,⟨⟨Z173,(R u85 Z1156 85),(R u37 Z2281 37),Z3428⟩,⟨(R (R Z533 u12 12) u15 15),(R u76 Z1428 76),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3899⟩,⟨(R u79 Z776 79),Z1782,(R u37 (R u21 Z2719 21) 37),Z4043⟩,⟨Z988,(R u101 Z1988 101),(R u122 (R u121 Z2981 121) 122),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1035,Z2035,Z3231⟩,⟨(R u79 Z343 79),Z1201,(R u62 Z2345 62),Z3517⟩,⟨(R u76 Z601 76),(R u32 Z1558 32),Z2541,Z3951⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1882 37),Z2813,Z4086⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1066 85),(R u57 Z2080 57),(R (R Z3312 u96 96) u126 126)⟩,⟨Z403,(R u57 Z1248 57),Z2390,Z3668⟩,⟨Z650,(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),Z2626,Z4000⟩,⟨Z923,(R u37 Z1910 37),Z2852,Z4126⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1111 85),(R (R Z2217 u105 105) u123 123),Z3355⟩,⟨(R Z480 u12 12),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2420,Z3811⟩,⟨Z723,(R u42 Z1729 42),Z2684,Z4027⟩,⟨Z959,(R u37 Z1959 37),Z2909,Z4144⟩⟩,⟨⟨(R u76 Z181 76),(R u85 Z1166 85),(R u37 Z2291 37),Z3469⟩,⟨(R u76 Z542 76),(R u76 Z1436 76),Z2467,Z3904⟩,⟨(R u32 Z797 32),Z1809,Z2753,Z4047⟩,⟨Z995,(R u101 Z1998 101),Z3095,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1039,Z2051,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z353,Z1215,Z2359,Z3524⟩,⟨(R u76 Z609 76),Z1571,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3955⟩,⟨Z896,(R u101 Z1891 101),Z2824,Z4090⟩⟩,⟨⟨Z87,(R u85 (R Z1075 u69 69) 85),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3318⟩,⟨(R u1 Z408 1),Z1288,(R Z2404 u15 15),Z3692⟩,⟨Z671,(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R (R Z2641 u113 113) u123 123),Z4007⟩,⟨Z928,(R u101 Z1932 101),Z2859,Z4130⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1131 21),(R (R Z2222 u105 105) u123 123),Z3415⟩,⟨(R u76 Z496 76),Z1384,(R u79 Z2426 79),Z3820⟩,⟨(R u79 Z765 79),(R (R Z1759 u100 100) u106 106),(R Z2694 u100 100),Z4031⟩,⟨Z970,(R u37 Z1970 37),(R u57 Z2924 57),Z4149⟩⟩,⟨⟨Z284,(R u85 Z1170 85),(R (R Z2325 u105 105) u125 125),Z3475⟩,⟨(R u76 Z546 76),(R u21 Z1462 21),Z2475,Z3910⟩,⟨(R u79 Z807 79),(R Z1813 u100 100),(R u62 Z2768 62),Z4055⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2011,(R u62 (R u57 Z3112 57) 62),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
