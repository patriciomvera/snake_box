import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private def s2690513 : Store4 := (node (node (node (node (node (lf 57349) (lf 26940786663461) (lf 16040845519) (lf 3244331)) (node (lf 10268778631) (lf 62126769446929) (lf 423388948615282714) (lf 13087408144)) (node (lf 14295670933) (lf 4362575931) (lf 130857454854310) (lf 105565196386356)) (node (lf 53330676293657) (lf 14430101703) (lf 811059) (lf 15772450916))) (node (node (lf 873787397950718084) (lf 483373) (lf 132506252353743) (lf 3227973)) (node (lf 13758472325) (lf 106114751733905) (lf 53332690034775) (lf 117657945423896)) (node (lf 14429642899) (lf 4362592315) (lf 9150666052579048063144) (lf 123158187999296)) (node (lf 12953329817) (lf 1044953874766020804) (lf 884796) (lf 12953329817))) (node (node (lf 11074183301) (lf 11879686285) (lf 12470404365078690807826) (lf 3211601)) (node (lf 2951695242168969052168) (lf 32988905898004) (lf 53332690051153) (lf 1335363)) (node (lf 7969822190145161576596) (lf 35738289045536) (lf 132507057627309) (lf 15436636262)) (node (lf 29140078370853) (lf 1794255) (lf 3162371) (lf 29140078370853))) (node (node (lf 11208417415) (lf 16040452263) (lf 15101272279) (lf 3342701)) (node (lf 1243006692703223812) (lf 12953526425) (lf 1876069) (lf 16107044899)) (node (lf 990895282853200020) (lf 1614019) (lf 1076488969238724782) (lf 16644735096)) (node (lf 1368103) (lf 8707854109071898083468) (lf 3227927) (lf 1368103)))) (node (node (node (lf 286727) (lf 22542538801160) (lf 1712209) (lf 3211569)) (node (lf 9731907717) (lf 106114751783081) (lf 1810525) (lf 125353990062096)) (node (lf 1252013892092182534) (lf 4362575917) (lf 15638257893) (lf 117659824472116)) (node (lf 1297089473536073744) (lf 14430036103) (lf 2040021) (lf 131956831289446))) (node (node (lf 4630585349) (lf 1925293) (lf 16174948557) (lf 3162439)) (node (lf 1216014783430647814) (lf 7084346957107568115856) (lf 6510338127) (lf 10201423896)) (node (lf 1761431) (lf 12953575599) (lf 876643) (lf 15772155968)) (node (lf 15101075617) (lf 1044953874766020744) (lf 901214) (lf 15101075617))) (node (node (lf 1543577607) (lf 1433647) (lf 51682885648454) (lf 3162451)) (node (lf 7674638256168252850316) (lf 12819308695) (lf 53332622934096) (lf 14362001443)) (node (lf 1269787) (lf 141300197728433) (lf 62129856897103) (lf 1925315)) (node (lf 55528088969221) (lf 1053962173398220994) (lf 3252619) (lf 55528088969221))) (node (node (lf 13745036271623) (lf 35737416622121) (lf 14564384921) (lf 3285391)) (node (lf 117108257235091) (lf 16711622809) (lf 55531914428452) (lf 105564391079976)) (node (lf 10403111055) (lf 14295867589) (lf 62129789829200) (lf 14362173526)) (node (lf 10847144907794593103878) (lf 7449747535) (lf 3178785) (lf 10847144907794593103878)))) (node (node (node (lf 9518817198302440767492) (lf 128104984289447) (lf 53331750395921) (lf 3227955)) (node (lf 10268844169) (lf 132504104607919) (lf 123709890978005) (lf 10200834072)) (node (lf 118207768879251) (lf 12953559227) (lf 16712016103) (lf 12080472116)) (node (lf 1843361) (lf 13356277897) (lf 1745077) (lf 16643981419))) (node (node (lf 4630683653) (lf 1053944579064430754) (lf 132505178579089) (lf 3342663)) (node (lf 11745222791) (lf 3557187603) (lf 15101321435) (lf 11274616867)) (node (lf 18143619768329) (lf 1564847) (lf 7584194661) (lf 1736899)) (node (lf 1335331) (lf 745551) (lf 141303956250849) (lf 1335331))) (node (node (lf 2617434119) (lf 4228243495) (lf 122060287959238) (lf 3342685)) (node (lf 5570207763) (lf 12752191638) (lf 141302345490649) (lf 15301640227)) (node (lf 14698111123) (lf 9445602264933595480224) (lf 7449927727) (lf 16644595832)) (node (lf 88255274378863047984037892) (lf 7315529805) (lf 3326211) (lf 88255274378863047984037892))) (node (node (lf 22541666164741) (lf 35737416605737) (lf 16711885013) (lf 3187075)) (node (lf 10268876933) (lf 1531963) (lf 61029808136231) (lf 117659019165736)) (node (lf 999887088542466190) (lf 14295801989) (lf 141303419363537) (lf 125359358771296)) (node (lf 11342766215) (lf 7449731087) (lf 3309861) (lf 11342766215)))) (node (node (node (lf 1335431) (lf 8560118009301034123428) (lf 12396716465226540220432) (lf 3309887)) (node (lf 9731940485) (lf 132503030833321) (lf 15101305045) (lf 105563317338136)) (node (lf 10268893319) (lf 12953559213) (lf 16712081641) (lf 12885450816)) (node (lf 12953329809) (lf 14027366537) (lf 16711884985) (lf 12953329809))) (node (node (lf 11074084997) (lf 7315267629) (lf 132506252353681) (lf 3260747)) (node (lf 1187857) (lf 33538661720085) (lf 14967070935) (lf 12885426211)) (node (lf 17593863946248) (lf 35738356162593) (lf 7315693645) (lf 15033983072)) (node (lf 811043) (lf 1679555) (lf 141303889133792) (lf 811043))) (node (node (lf 11208302727) (lf 11879702695) (lf 122060220711062) (lf 3342691)) (node (lf 84672462880915) (lf 12416622761) (lf 9445746397715736690848) (lf 876579)) (node (lf 12684845197) (lf 565315) (lf 132507192058031) (lf 15436775526)) (node (lf 125905424130181) (lf 14027432133) (lf 3260685) (lf 125905424130181))) (node (node (lf 84122371432583) (lf 62125695672337) (lf 16711884953) (lf 10939924496)) (node (lf 117108257235077) (lf 4228341811) (lf 60480052314150) (lf 11275165736)) (node (lf 999903581216882830) (lf 56630687948871) (lf 9445818464107209818288) (lf 131956428636256)) (node (lf 15503581351) (lf 14027448463) (lf 3260711) (lf 15503581351))))) (node (node (node (node (lf 155653) (lf 26940786647049) (lf 14966972559) (lf 3309867)) (node (lf 11342520455) (lf 91880723694654925561987088) (lf 14967087323) (lf 14228258832)) (node (lf 1237015) (lf 4094124085) (lf 127558852591782) (lf 12080144436)) (node (lf 53330676293649) (lf 15503843527) (lf 679987) (lf 131956697071716))) (node (node (lf 1089541) (lf 876603) (lf 123709085573265) (lf 3260741)) (node (lf 13758734477) (lf 132504104607913) (lf 6510338139) (lf 123155503644696)) (node (lf 14429642899) (lf 4362592303) (lf 1925227) (lf 125357211287616)) (node (lf 15100813465) (lf 972891882010476680) (lf 753724) (lf 15100813465))) (node (node (lf 13221666949) (lf 15906250925) (lf 990910679573102740) (lf 3244369)) (node (lf 97316511015049) (lf 12685090997) (lf 53332690051105) (lf 1597603)) (node (lf 7969822186296669536392) (lf 35738154827808) (lf 1067481769849749676) (lf 876611)) (node (lf 55528357437477) (lf 1925327) (lf 3187075) (lf 55528357437477))) (node (node (lf 13356032135) (lf 16040452239) (lf 136904298930391) (lf 3162479)) (node (lf 1243022085866012676) (lf 16711688377) (lf 59930162520101) (lf 16107462768)) (node (lf 990895282853200012) (lf 1630403) (lf 1974385) (lf 123159664394326)) (node (lf 56628003282983) (lf 1695823) (lf 3277079) (lf 56628003282983)))) (node (node (node (lf 548871) (lf 26391030841352) (lf 62128917192783) (lf 3260721)) (node (lf 92919001325701) (lf 97318524493969) (lf 6510321755) (lf 15771762704)) (node (lf 1252047976952643590) (lf 4094074925) (lf 136905372803303) (lf 123157382692916)) (node (lf 1319065) (lf 15503777927) (lf 2039989) (lf 136354877866086))) (node (node (lf 1409392645) (lf 1433763) (lf 14027432081) (lf 3211591)) (node (lf 9731956871) (lf 8855301943827497320616) (lf 6376087639) (lf 15771828248)) (node (lf 14429642887) (lf 1581247) (lf 1941739) (lf 131954281152576)) (node (lf 123705863905425) (lf 1044953874766004360) (lf 901182) (lf 123705863905425))) (node (node (lf 2617319431) (lf 3288719399) (lf 51682885648406) (lf 3277139)) (node (lf 7674638256168252850312) (lf 12416508055) (lf 53332622934048) (lf 14362632278)) (node (lf 1269907) (lf 141300197695665) (lf 7584211023) (lf 16107044931)) (node (lf 55528894341157) (lf 1679437) (lf 3260675) (lf 55528894341157))) (node (node (lf 22541129293831) (lf 26941189333009) (lf 15101272277) (lf 3309935)) (node (lf 12147925139) (lf 106115288604825) (lf 59380406452260) (lf 11274838056)) (node (lf 14966546575) (lf 15369609413) (lf 62129789829168) (lf 15772336214)) (node (lf 11745435815) (lf 6375989319) (lf 3293473) (lf 11745435815)))) (node (node (node (lf 1106053) (lf 101716168319113) (lf 62128917192721) (lf 3178813)) (node (lf 11342585993) (lf 132503030849681) (lf 15101305051) (lf 10939990040)) (node (lf 10268893319) (lf 12685107381) (lf 136904835915945) (lf 15772057652)) (node (lf 10805780625) (lf 14564335815) (lf 2039929) (lf 16644923512))) (node (node (lf 4630814725) (lf 1417261) (lf 16175079633) (lf 3162443)) (node (lf 13892706439) (lf 11289668610479358230546) (lf 123710025162959) (lf 11275624488)) (node (lf 18143619751945) (lf 1581121) (lf 62129722662989) (lf 14362001475)) (node (lf 303139) (lf 745539) (lf 141303956250817) (lf 303139))) (node (node (lf 4764917767) (lf 7449468967) (lf 999917878962077846) (lf 3318163)) (node (lf 5570224147) (lf 12349390998) (lf 8302034753247350751392) (lf 15302156388)) (node (lf 12550627475) (lf 9445602264933327044768) (lf 7449731119) (lf 14363033686)) (node (lf 99517413531813) (lf 6241755205) (lf 3350935) (lf 99517413531813))) (node (node (lf 22541666230281) (lf 26941055115281) (lf 14564368537) (lf 3219847)) (node (lf 12147957909) (lf 4228358203) (lf 60480052543558) (lf 123156577386536)) (node (lf 999903581619568790) (lf 117111747289221) (lf 9445818464107210014928) (lf 126458870415456)) (node (lf 15503532199) (lf 4058707078566841466894) (lf 3162407) (lf 15503532199)))) (node (node (node (lf 1597575) (lf 8560118005452542083208) (lf 15101206735) (lf 3326271)) (node (lf 11611021453) (lf 106114751766673) (lf 15101305037) (lf 10201096216)) (node (lf 118207768879239) (lf 12685058221) (lf 136905372803241) (lf 13087801408)) (node (lf 15100813457) (lf 14564237449) (lf 1153058409375531192) (lf 15100813457))) (node (node (lf 13221568645) (lf 4094009381) (lf 8855446076609906966672) (lf 3293515)) (node (lf 44533509529617) (lf 32988906012708) (lf 14967038159) (lf 12886237248)) (node (lf 17593863929864) (lf 35738289143856) (lf 7315693613) (lf 15301640259)) (node (lf 1351843) (lf 1794253) (lf 141303889133760) (lf 1351843))) (node (node (lf 13355786375) (lf 16040468655) (lf 123709622509781) (lf 3178861)) (node (lf 1220629) (lf 12416622745) (lf 9445746396616225063072) (lf 1925155)) (node (lf 14832328845) (lf 581699) (lf 132507191861423) (lf 1736811)) (node (lf 99517413499013) (lf 14832771277) (lf 3293455) (lf 99517413499013))) (node (node (lf 92918464454791) (lf 35737416572945) (lf 1794139) (lf 92368640737296)) (node (lf 117110136316053) (lf 104466222637210) (lf 128108608413863) (lf 15771959336)) (node (lf 1318945) (lf 56630687883271) (lf 9445818464106941382832) (lf 136354475212896)) (node (lf 15503515783) (lf 14966972615) (lf 3309863) (lf 15503515783))))) (node (node (node (node (lf 286725) (lf 216195324652584968) (lf 16040714383) (lf 3326251)) (node (lf 84122371432581) (lf 91882494582086001678942224) (lf 14967070875) (lf 117657408552976)) (node (lf 47830433718291) (lf 35738221977645) (lf 1071984270166769830) (lf 13087703092)) (node (lf 1297071879269580816) (lf 13893165191) (lf 6577340466) (lf 136354743648356))) (node (node (lf 1409359877) (lf 10994736881380318609442) (lf 132505178595473) (lf 3293509)) (node (lf 918828891648401540) (lf 132503030800529) (lf 53332690001999) (lf 125354526933016)) (node (lf 1237127) (lf 1432179870104240174) (lf 893035) (lf 126456722931776)) (node (lf 12953329809) (lf 1044949476048404616) (lf 7248511036) (lf 12953329809))) (node (node (lf 13221798021) (lf 11611185293) (lf 1761367) (lf 3293521)) (node (lf 6493974569610265067656) (lf 846777897163456660) (lf 53332689952801) (lf 1736739)) (node (lf 7969822190145161576584) (lf 106115557171377) (lf 1957999) (lf 1925187)) (node (lf 29139809902597) (lf 1794243) (lf 3195139) (lf 29139809902597))) (node (node (lf 7305658333200028598407) (lf 8781505959783715618958) (lf 123709622509721) (lf 3211631)) (node (lf 10268876947) (lf 12416524441) (lf 59380406698052) (lf 16644333688)) (node (lf 990895282853150860) (lf 1613893) (lf 62129856946257) (lf 125358687682646)) (node (lf 56627600613383) (lf 5436465223) (lf 3293463) (lf 56627600613383)))) (node (node (node (lf 286739) (lf 26391030824968) (lf 53331750412305) (lf 3326257)) (node (lf 10268778629) (lf 132503030849705) (lf 6510321741) (lf 131951059927056)) (node (lf 10268893331) (lf 11658630518499585720364) (lf 16175145191) (lf 125356405981236)) (node (lf 1319057) (lf 127008023044231) (lf 1876181) (lf 16107044971))) (node (node (lf 4630618117) (lf 1925295) (lf 132506252353741) (lf 3227975)) (node (lf 11745239183) (lf 8855234388183685070992) (lf 6376054863) (lf 131951596797976)) (node (lf 1253401) (lf 12953575599) (lf 1958123) (lf 136352327729216)) (node (lf 123708011454617) (lf 647245) (lf 770110) (lf 123708011454617))) (node (node (lf 4764803079) (lf 4228259887) (lf 47834259308566) (lf 3178845)) (node (lf 7674638256168252833928) (lf 104465954029718) (lf 53332622835744) (lf 15033172003)) (node (lf 1532059) (lf 7121298999747529801888) (lf 7584210991) (lf 16107724912)) (node (lf 55528894275589) (lf 5436448837) (lf 3293443) (lf 55528894275589))) (node (node (lf 22541666164743) (lf 62125695688745) (lf 136904298930389) (lf 3342703)) (node (lf 14295408787) (lf 136902151184553) (lf 1062977070777794724) (lf 13087604776)) (node (lf 14966513807) (lf 13758931077) (lf 62129789599792) (lf 131955757547606)) (node (lf 96218610196615) (lf 7449731143) (lf 3178789) (lf 96218610196615)))) (node (node (node (lf 1335429) (lf 128105521225897) (lf 12396716473473078771788) (lf 3211583)) (node (lf 11342651529) (lf 106114751766697) (lf 14832853205) (lf 92369177608216)) (node (lf 1253527) (lf 106115557138605) (lf 15638257833) (lf 131953475846196)) (node (lf 12953329817) (lf 15638077639) (lf 17249018073) (lf 136355548954736))) (node (node (lf 9463472261) (lf 3288703013) (lf 15101206673) (lf 3195211)) (node (lf 13892968591) (lf 1482805) (lf 15101321431) (lf 12080021539)) (node (lf 17593863946260) (lf 35738356260913) (lf 7584194637) (lf 14362894422)) (node (lf 319523) (lf 12175328519692063703106) (lf 141303956119745) (lf 319523))) (node (node (lf 4765048839) (lf 4228243471) (lf 122060287959190) (lf 3228003)) (node (lf 10134659219) (lf 12752044182) (lf 9445746397716005191840) (lf 15435874339)) (node (lf 14832378011) (lf 9445602263833815416992) (lf 110620845065368920025317422) (lf 15034122336)) (node (lf 95119098552453) (lf 7315497029) (lf 3178761) (lf 95119098552453))) (node (node (lf 9739988966106397196292) (lf 62125695672361) (lf 16711950553) (lf 83572547584016)) (node (lf 14295441557) (lf 4094124083) (lf 60480052543526) (lf 125355600674856)) (node (lf 999903581619568782) (lf 8412670172895966150788) (lf 9445818464107210014896) (lf 15033262176)) (node (lf 127004935774343) (lf 14966989007) (lf 3211559) (lf 127004935774343)))) (node (node (node (lf 1335443) (lf 8560118009301034123400) (lf 16174948559) (lf 3350935)) (node (lf 13758505101) (lf 132504104607917) (lf 14832804045) (lf 13087473688)) (node (lf 14429659287) (lf 864795044787683500) (lf 16175145129) (lf 14228652096)) (node (lf 15101075617) (lf 15638143185) (lf 7315628093) (lf 15101075617))) (node (node (lf 10000375941) (lf 7315234853) (lf 6107619411) (lf 3342667)) (node (lf 1771031555610981269512) (lf 32988906012692) (lf 1008928926708973774) (lf 548899)) (node (lf 6789122479188201341064) (lf 35738289143840) (lf 110016382146554406048989228) (lf 15302418532)) (node (lf 1368227) (lf 1925325) (lf 141303889002688) (lf 1368227))) (node (node (lf 11208351879) (lf 12819226791) (lf 14564384981) (lf 3195245)) (node (lf 29138736029715) (lf 16711622837) (lf 6913040483) (lf 1335403)) (node (lf 846764701211852940) (lf 680003) (lf 1080995317913796814) (lf 1925332)) (node (lf 6641602578041397330052) (lf 15906513101) (lf 3178773) (lf 6641602578041397330052))) (node (node (lf 9731907719) (lf 62126769446953) (lf 6376104027) (lf 98965710602256)) (node (lf 12147925125) (lf 1548349) (lf 131407143297191) (lf 131952670539816)) (node (lf 35736342700049) (lf 12027664488512300269574) (lf 9445818463007429755056) (lf 126459138850916)) (node (lf 8486285992611741450374) (lf 16040714439) (lf 3162411) (lf 8486285992611741450374))))) (node (node (node (node (lf 155655) (lf 26391030841380) (lf 8781650092566125265038) (lf 3178801)) (node (lf 92918464454789) (lf 91882494649641645491191824) (lf 122060556427418) (lf 123154966773776)) (node (lf 47830433718279) (lf 4362575925) (lf 130857387475110) (lf 14228553780)) (node (lf 1297089471455625232) (lf 15503909063) (lf 2040037) (lf 15772467302))) (node (node (lf 2483101701) (lf 1433773) (lf 15101206733) (lf 3342661)) (node (lf 1171471) (lf 132504104607889) (lf 6510338135) (lf 126454038577176)) (node (lf 14429642887) (lf 12953575611) (lf 909419) (lf 12885778496)) (node (lf 15100813457) (lf 1044953874094915720) (lf 7449862207) (lf 15100813457))) (node (node (lf 1105927) (lf 15906218125) (lf 52232641372183) (lf 3342673)) (node (lf 7674566190327676371080) (lf 12819308711) (lf 53332555735073) (lf 1736867)) (node (lf 7969822190145161560200) (lf 141300197728441) (lf 7584211047) (lf 1597547)) (node (lf 55528894308389) (lf 1925339) (lf 3227907) (lf 55528894308389))) (node (node (lf 1122313) (lf 1450033) (lf 16711885015) (lf 3244399)) (node (lf 99516071190675) (lf 16711622825) (lf 59380406698020) (lf 98967321215016)) (node (lf 14966841505) (lf 1459208065340948484) (lf 62129856946225) (lf 126458199326806)) (node (lf 10846892702916925472774) (lf 6376005711) (lf 3326231) (lf 10846892702916925472774)))) (node (node (node (lf 548883) (lf 97318121824393) (lf 62128917192781) (lf 3162419)) (node (lf 11342520453) (lf 106114751783057) (lf 1567305453124927564) (lf 136349106503696)) (node (lf 10268893331) (lf 106115557187765) (lf 132506789404841) (lf 126455917625396)) (node (lf 1581217) (lf 8486466157489704943750) (lf 1876149) (lf 16108052592))) (node (node (lf 2483200005) (lf 1925307) (lf 123709085556881) (lf 3293511)) (node (lf 13892722831) (lf 3959857203) (lf 123710025195735) (lf 136349643374616)) (node (lf 18143619768341) (lf 1564859) (lf 1941613) (lf 1736771)) (node (lf 123708011454609) (lf 745549) (lf 7382745150) (lf 123708011454609))) (node (node (lf 1543626759) (lf 7449485359) (lf 51682885550102) (lf 3293533)) (node (lf 1543675923) (lf 12752191654) (lf 53332488618016) (lf 15033720928)) (node (lf 1794203) (lf 9445602264933595545760) (lf 7449927759) (lf 16643981379)) (node (lf 88253503491431971867082756) (lf 6241787981) (lf 3318163) (lf 88253503491431971867082756))) (node (node (lf 13745036271621) (lf 62125695688721) (lf 123709622493337) (lf 3252619)) (node (lf 117110136283283) (lf 9150449853405299277976) (lf 1892455) (lf 14228455464)) (node (lf 855771900466610318) (lf 15369674949) (lf 62129655382064) (lf 136353804124246)) (node (lf 127005338443943) (lf 7449862223) (lf 3227941) (lf 127005338443943)))) (node (node (node (lf 1597573) (lf 6789194545579406164104) (lf 12396644407632502292496) (lf 3277119)) (node (lf 1207006484530044932) (lf 97318390276241) (lf 123709890928845) (lf 98966247473176)) (node (lf 14429659287) (lf 12953559221) (lf 16175145189) (lf 136351522422836)) (node (lf 15100813465) (lf 15638143175) (lf 17249018041) (lf 15100813465))) (node (node (lf 10000343173) (lf 4094042157) (lf 16174948497) (lf 3244363)) (node (lf 927837190414786694) (lf 33538661834773) (lf 15101321423) (lf 12080930868)) (node (lf 13745371906056) (lf 35738356260897) (lf 7584194605) (lf 15033172035)) (node (lf 417827) (lf 1695949) (lf 141303419248833) (lf 417827))) (node (node (lf 10134560903) (lf 7449600047) (lf 118761685827734) (lf 3309923)) (node (lf 10403094675) (lf 12953526453) (lf 9445746397716005126304) (lf 15436374118)) (node (lf 10403094669) (lf 1597507) (lf 132507192058063) (lf 15302557796)) (node (lf 99517145063557) (lf 7315628109) (lf 3227913) (lf 99517145063557))) (node (node (lf 9740061023700435124228) (lf 35737416605713) (lf 15101272217) (lf 9663963152)) (node (lf 99516071190661) (lf 4094124059) (lf 56631426072614) (lf 126455112319016)) (node (lf 999903581619536014) (lf 1630279) (lf 8892402629997261095088) (lf 15772418144)) (node (lf 11745419399) (lf 16040730831) (lf 3227943) (lf 11745419399)))) (node (node (node (lf 1597587) (lf 8560118009301034107016) (lf 14027448465) (lf 3178821)) (node (lf 11610988677) (lf 132503030833297) (lf 1826911) (lf 14228324376)) (node (lf 1237139) (lf 1564735) (lf 16712016041) (lf 117660629778496)) (node (lf 10805780625) (lf 14564335753) (lf 884828) (lf 10805780625))) (node (node (lf 11074117765) (lf 7315365933) (lf 5839151123) (lf 3178833)) (node (lf 2951623176328392572936) (lf 29140413874196) (lf 1843297) (lf 1597475)) (node (lf 7969714099905612644488) (lf 292768064666468384) (lf 132507057823949) (lf 15435874371)) (node (lf 1351717) (lf 1695939) (lf 141303352131776) (lf 1351717))) (node (node (lf 13355835527) (lf 11745419407) (lf 119311441764505) (lf 3309933)) (node (lf 29138736029701) (lf 12953526441) (lf 106993846205060452603936802) (lf 1925283)) (node (lf 990879889287708812) (lf 811075) (lf 1080995317913600174) (lf 16107864176)) (node (lf 8412526040113556504708) (lf 15906480269) (lf 3277077) (lf 8412526040113556504708))) (node (node (lf 92919001325703) (lf 62125695639569) (lf 6241869907) (lf 105562780467216)) (node (lf 14295408773) (lf 35738222026805) (lf 130857454854342) (lf 136350717116456)) (node (lf 53328528744465) (lf 12027736546106338197510) (lf 811091) (lf 15301697636)) (node (lf 1384489) (lf 13893165199) (lf 3195179) (lf 1384489))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3f40ed831b0589 0x3f40eb82c483b7 0x1e5e28a83a483af 0x1e662c7859106e9) (w 0x2da3cdc48d0995 0x151c2d5426384c6 0x12dc25883c88f3b 0x1e862c1844a8f3f)) (q (w 0x1e8e0a580eb02b9 0x1e9608681130041 0x1e9e259838108a5 0x8c22fcc6690bf1) (w 0x512193c327065a 0x1374279432d832a 0x11e423987608f53 0x1abc238869e8f57))) (q (q (w 0x67439647ad8f56 0x19cc31a47af8ef6 0x11dc23987548f63 0x11dc23487628f67) (w 0x1ede28f859a8f6b 0x1ba23dcc4730e39 0x1a623ddc2e105ca 0x1eee3dd869505be)) (q (w 0x140a3dec1f30a05 0xe1c22b47bf870e 0x1f0e1c484528f83 0x166a3e2c18b02dd) (w 0xa5411847c78a32 0x1f2e1b484428f93 0x18ea2e7c5cf0bc9 0x8941da86030ca6)))) (q (q (q (w 0xfc61f885a88bcb 0xb423e6c3890041 0x174c30247cf863e 0x3d409f4605844a) (w 0x1f4e1c484568fa3 0x1f5619581f10599 0x4fa3ebc58109d1 0x1f6e07a87d98316)) (q (w 0x19bc2f047dd8e0e 0x3cc07a87068bc3 0x4242e985e68fbf 0x1b943a880208213) (w 0x1b960f582cc8bcf 0x1c723a8c3630f99 0x86a3e6c755035a 0x114a3f0c1bb037a))) (q (q (w 0x39401047e3896a 0x180e30182248fcb 0xb4a2b0c3fd0ac1 0x54424347e783e6) (w 0x1b2c39a87a482a3 0x1b1c3d247e9822e 0x6f416947a58e62 0x1474151821c8fd7)) (q (w 0x1fbe0e382c08fdb 0x1f923f8c49d0f95 0x24409f47e581e2 0x1fd629785a08fe7) (w 0x51a3fbc1c70575 0x121425e47f981e2 0x1fee0bb816f07f6 0x19923fec4a70891))))) (q (q (q (q (w 0x15543d8c3b50f62 0x20060c681768fff 0x44300866f0b8d 0x20160e382069007) (w 0x1742403c1c709d1 0x162434f45d18ba6 0x20260e384ea8ba7 0x150c2bd82430ae5)) (q (w 0x15ec3af42438ae6 0xd0a1c9c4710726 0x14dc2d0480b860e 0xe4c1338342901b) (w 0x10dc3414393860e 0x203e2bd880b04f6 0x202a408c27d1015 0x20443af880f04ce))) (q (q (w 0x1bbc171871d0302 0x162c2c4870703e6 0x203e2e984fd09f6 0x1bba1c9c8110725) (w 0x13ec0c0839303e6 0xc64193439389fa 0x63c27ec35506a6 0xc9c188834e9023)) (q (w 0x204414a88138462 0x1d740de81ef031e 0x2056133880483df 0x1d4a40bc1030271) (w 0x78440a4819870e 0x104c266481b8dde 0x1d740de8810903b 0xe4c38e81ef1036)))) (q (q (q (w 0x162c38385870eae 0x203c27d85890b36 0x171c00841ef8ba6 0xb8c2cd43938b92) (w 0x17260f082088b8f 0x15d42bd83dd0a85 0x15ee0a6817287bb 0x168a407c0730271)) (q (w 0x1814336481b860e 0x20861ea859e903f 0x892411c14d02c5 0x180411248039006) (w 0x18de31b83b48c03 0x8c2187c30f0461 0x2012189c31b0626 0x1704008482584fa))) (q (q (w 0xcac1a645c18b86 0x209e081844e8b87 0xc92414c5310b3d 0x129c265482b8c2a) (w 0x207a417c489105b 0x16b412b85550642 0x161c3ab481f8b52 0x1fea419c5311063)) (q (w 0x4e4081832b031e 0x1a0c05b817f00e6 0xd3241ac445097e 0x20d419581a5102a) (w 0x1d5c17180630706 0xbf4183871d0b0e 0x7cc37788330b42 0x7842e9858b0e0e)))))) (q (q (q (q (q (w 0x20ce2cb82d0902b 0x133241ac0df0275 0x202c138881f07d2 0x1d6c36284ef0b52) (w 0x1d7c2d9871d0302 0x7e440a4837894e 0x174c0f986ef106e 0x20640f7858b0e0e)) (q (w 0x174e0a5816083df 0x32240ac09b0191 0x5540bb4819853e 0x129c378415582f2) (w 0x20de0a580d882f3 0x7cc374483981da 0x7be2c481ee9077 0x58241ec085018d))) (q (q (w 0x11e42cd483f829e 0x210e0c581409083 0x35c0b847e58fca 0x165c2ca87e4908b) (w 0x18c0de811506c6 0xc2c2d0459783de 0x26441e47e58a6e 0x97e12f80b6907b)) (q (w 0xd0a423c1030899 0xc54187484984f6 0xc4418c8230861f 0x212e2a685a8862b) (w 0x7bc27d82e91081 0x12d426941ef8b2e 0x165e1b2844289f7 0xafc420c58109cd)))) (q (q (q (w 0x11342bf84f2909b 0x214605680ca909f 0x115a429c5470b51 0x137427a48558246) (w 0xff61fe855e90af 0x21662a785510bc9 0x13d242dc0590289 0x151c279485d8a8e)) (q (w 0xa74148881290bf 0x151c2b5481389fa 0x218e21384da90c3 0x1e7a432c5190f1d) (w 0xc9a3cfc7050e26 0x219e1a78355053a 0x1faa434c4b509b1 0x12cc26c486b823a))) (q (q (w 0x126c26d486d8842 0x12bc24984d490df 0x21ce28c875e90e3 0x16823fcc08d0ff1) (w 0x40c16948758a62 0x51401b814090ef 0x21ee244844290f3 0xd3c1aa829b064d)) (q (w 0x21fe056826490fb 0xbea440c1f9059d 0x116c22a42fb829a 0xdc01c82c49107) (w 0x1d7c2a38758806f 0x17462e88010910b 0xb4a443c291061d 0xca4187488980b2))))) (q (q (q (q (w 0x5da445c35506a6 0x2ac065488d815a 0xb4412e82d2911f 0x96612c82cc9123) (w 0x13da449c4390199 0x16dc433489589ba 0x22660578406912f 0x226e219850d0751)) (q (w 0x227602c805d0189 0x966194825906a5 0x1f1a44fc32b0599 0xe2c44d47c788ea) (w 0x222c44388669137 0x98e2028262910f 0x157212fc05d04bd 0xd8c1c7455d8a5a))) (q (q (w 0xdd61b08374871f 0x1e9a3ccc3610f31 0x6f40fe47a788c2 0x157e296855e83fb) (w 0x7722a1c52b0a85 0x6ec0ef41dd8376 0x1586296856083bf 0x1f1a1fec52d07f9)) (q (w 0x149429e47c78b62 0x79e0da81e68a7b 0xaca0f4c1b503d1 0xd7422042b3836e) (w 0xdf61ad837c8883 0x73a1bfc35b06fd 0xd641b341cf8366 0x1556293855486cf)))) (q (q (q (w 0x74226fc52909bd 0x4943ea41d18366 0x20f60cf883c8fab 0xfc243ec19910f9) (w 0x149c42c43f1895a 0x17362e6801090b3 0x422e2c5c50021 0x17f411240118b96)) (q (w 0x8962ff82248b97 0xaca2fec6110565 0x18cc1da42b38c1e 0x183e31a83b48bff) (w 0xed2308c6390769 0x18f41da46338c76 0x18d63258440876b 0x137a220c6490881))) (q (q (w 0x196426f46398caa 0x137e32b84de8c77 0x18a22f9c6710be5 0x19c433146298ce2) (w 0x172e33885ca8c7b 0x17fa159c6710565 0x19c422045ff8ce2 0x1926339865c8883)) (q (w 0x8922e2c6730b89 0x19cc30742258ce6 0x175e33785d68c1f 0x17da2f7c66f0bdd) (w 0x19bc31045f78cde 0x18b6337862c8c43 0x18e22fec66f0bf9 0x19a431146398cde))))))) (q (q (q (q (q (q (w 0x176633485d88c47 0x42305c6690c15 0x19a430840118cd2 0x176e32985da8c23) (w 0x18922f5c6530bd5 0x194c31746258ca6 0x191632986448c5f 0x1732325c6530c9d)) (q (w 0x194c31945cd8ca6 0x186e30e861a8c67 0x82306c61d0c19 0xefc010461d8e92) (w 0xd861b08020877f 0x82327c6bf0041 0xd5c01046538e8e 0xd8e1b1802086af))) (q (q (w 0x821dcc3b90041 0x1bb401043c5878a 0x195e39e80208cab 0x8232cc7310041) (w 0x1d34010465d8e36 0x19a639a80208cc7 0x82337c7410041 0x1ce401046718d3a)) (q (w 0x1a7638280208ce7 0xf22010c6810041 0x1b0c1e4401f803e 0x5e00b83c88d03) (w 0x1a0200dc01b0791 0x1b7c30e43c98dbe 0x193e0d8864e8c3b 0xd5a329c6dd0ca5)))) (q (q (q (w 0xb7c3ea43578d82 0x18ee0dc863a8d03 0x18e226fc1b909bd 0x1acc32a46398372) (w 0x195e36986568cab 0x197232cc6c70cb1 0x1b8c331465d8d76 0x19a636586688cc7)) (q (w 0x19c2337c6d70cdd 0x1b3c33946718d26 0x1a7635b869c8ce7 0x2132010c6790041) (w 0x1f5c15d4679838e 0x20444d46bf838e 0xac415788028d87 0xb0415e81c50ddb))) (q (q (w 0x6c00f85e68e0b 0xd8238dc793002e 0x1952398c119021e 0xea239ac0e901f2) (w 0x179239cc4330a3a 0x13a4292823907aa 0x151c387473d89ce 0x43c32a47418e2a)) (q (w 0x7cc28047478232 0x9fc039820c8e93 0x1f5630f83668e9b 0x200a3ebc27d0685) (w 0x8c2401c1e303ca 0x141a14dc29b051e 0x128c2d6484d870e 0x102c20783b49117))))) (q (q (q (q (w 0x228e07586589143 0x229629285270ad5 0x229e0da81b3040d 0x52c454c12101b1) (w 0xb5c1a648ab81d6 0x22be2a583b4915b 0x4a4458c32b05a1 0x177a45ac2d71167)) (q (w 0x63433f40118022 0x22de26e885e8cff 0x5c00d801f0cb9 0x26404480cc9173) (w 0x223e03e888e9177 0x22400b841f0199 0xb5c16848bd8132 0x230619588ac917f))) (q (q (w 0x6cc0dc84e70da1 0x231622e84549187 0x13923e1c1270f85 0xd7c39d88c78a62) (w 0x14942d048c986b2 0x9f445a871c9197 0x233e309830c919b 0xed42b683ef0999)) (q (w 0x16b2468c8a51142 0x122c46848d385e6 0x103c12b86050b3e 0x15bc2b583010612) (w 0x14c40c083430682 0x229445a87570e3a 0x164446488cd114e 0x234609387d2919b)))) (q (q (q (w 0xeaa46ac4bb08a5 0x1d4a46bc06706e2 0x233646688d98b22 0x236e45d888f0bcd) (w 0x237609081270bcd 0x237e126824f0b55 0x16be126824f0b5d 0x1b409c80510411)) (q (w 0x238e2aa85a891c3 0x239614385cb0c0d 0x106431fc5ff0c7d 0x23a61c3845091cf) (w 0xc41b385d10c4d 0xcc443f48eb86b2 0xc409d41f983f2 0x23b629484e690ff))) (q (q (w 0x2312477c5550b55 0x18341da48f18252 0x8dc2928539050e 0x128c254859f11be) (w 0xbd42c2460d8b46 0x1af43a1835f11ca 0x183446f823706ba 0x14942cf42f58b46)) (q (w 0x6040bf82f48c1b 0xf9c30688e68e87 0x167c29c84a3099e 0x18042fe858491e7) (w 0xd7435e800f06be 0x183417a88f30602 0x3e2d1823711be 0x178c085800101c5)))))) (q (q (q (q (q (w 0x33c2ff86110bba 0x178e2c8872e85eb 0x1cc09d813905ea 0xf9c30682b5001e) (w 0x167c29c84a3099e 0x6d40d98208801f 0x3e466800e85eb 0x23ce29d82370b49)) (q (w 0x167a47ac6450831 0x4407148f78a72 0x23343a1800e8023 0x239445a86b8801f) (w 0x168c2d685af05e6 0x3c265818102fe 0x3e466860d11e6 0x215a2d7c05309ed))) (q (q (w 0x139a3a1c24f0496 0xfbc27948f389ba 0x1c443f48f987d6 0x16be02885ae90ff) (w 0xc60e4803109d1 0x13921e6c3cd06cd 0xebc20c48fb89ba 0xf5c27543af8762)) (q (w 0x34422048fd87a6 0x4a416a48ff88fe 0xc8433288ee9203 0x23cc29485e50c1e) (w 0x16a2332c8fd09ce 0xc842d648ef8a4e 0x24162c8871c9207 0x16ba483c38709fd)))) (q (q (q (w 0x10dc1d245af89ba 0x23fc06981369213 0x168427185850882 0x181c47282f905e6) (w 0x130c14385ad11de 0x8d446f848b02fe 0x130420688e285f3 0x182c04b8287017e)) (q (w 0x17742ef863d0bb2 0x44071804f0b5e 0xbe409c813b019e 0x123411a82030392) (w 0xc5c456404f91be 0x130c2d6831f120a 0x42a04bc26702f6 0x13740f485fb0b9e))) (q (q (w 0x33c008887f09d2 0x237c10481390276 0xfa42d4423591c2 0x23b217cc4a9099a) (w 0x8dc2d045cf8a4a 0x1cc11a45d98a76 0xbe42ff8607050e 0xad402785cf012e)) (q (w 0x176446f848b091a 0x14a41598584809f 0x177422085ff0446 0x4e409d80cf01c6) (w 0xcf204bc2030392 0x17942ce80e38642 0xbe404b85cf0cca 0x123415a804f0302))))) (q (q (q (q (w 0x13e2ec88df0916 0x161204bc5910d89 0x33c008422389c6 0x1160228360846b) (w 0x3c2f18097009d 0x16443ab400f919a 0x822007c00f009f 0x6c32b42b3805e)) (q (w 0x1792220c017003e 0xd0417988a705f2 0xc241a083230686 0x16443ad44e38686) (w 0x138e246848b09c6 0x182e0e480710419 0x1f02271c5e309c5 0xc8c1a045e388ba))) (q (q (w 0x138e00784e28c7b 0x4e409d80510469 0x241211ac8a70416 0x1962271c4e3116a) (w 0x2412332c8ab0156 0x1994065487f8302 0x1a0c21b82a71176 0x199603385910ebe)) (q (w 0x138e27188b510fd 0x112453c31f0b59 0x182c11a40458376 0x1ca445c48ad8e5e) (w 0x190419182249173 0x132c47b83e70832 0x22b40398341099e 0x1c741a183090602)))) (q (q (q (w 0xad42c886c50eb6 0x138e271800f119a 0x1cc34181a50cc9 0x1cbc15a860b046a) (w 0x3c46684e30b22 0x2f605480bc801f 0x322007c87f001d 0x3a11ac0af084a)) (q (w 0x78416a400f916a 0x199600f836289c7 0x14f243fc3d10b3d 0x1552456c6330cbe) (w 0x3c02748cd8cda 0x13e18080e2801f 0x38e13482710c05 0x7c00b801b0cd1))) (q (q (w 0x3c46c48e18ed6 0x23660c688da801f 0x172246dc9030bc9 0x6641a845c9837e) (w 0x117447448e3854e 0x14341c383a891d3 0x1074214871a91db 0x242e04c80c8920b)) (q (w 0x243625484a30c65 0x243e25484a30c6d 0x24462ab83830a09 0xb3c489c1e10415) (w 0x245e20884ce922b 0x246614e82910461 0x19961c083890cc9 0x1e3c00f801b0cc5)))))))) (q (q (q (q (q (q (q (w 0x10ac1b683aa9237 0xe0425d8450923b 0x2476044891c88a3 0xee1d4803b0741) (w 0x3221bac3750741 0x220248fc293015a 0x14c443049218662 0x1d0e3a183409247)) (q (w 0xdf247cc8f90999 0xf94279492580aa 0xd0a47cc8f907d2 0x12fc2de427784ee) (w 0x24a618385a0924f 0x12dc495c41b09b1 0x24be298856a925b 0x115a498c11d08a9))) (q (q (w 0x104c2674933823a 0x50402b8146926b 0x24e620483a4926f 0x24ee27f81ef0a01) (w 0x24f607880850279 0x24fe08f81250ca9 0x20424a0c06103f9 0xfca188c3110536)) (q (w 0xc4443e43f187e2 0x66414d834c8623 0x15f6219857c87e7 0x132a43ec12b08ad) (w 0x21d24a1c48b0942 0x16d426a4945860e 0x3fc1b88442928f 0xd7c1ac84e49293)))) (q (q (q (w 0x25361c184fe9297 0x253e1ae835b0ff9 0x254600f801706ad 0x4fa4a9c3f902ed) (w 0xd644034955811a 0x2540a1495786be 0x256e226873292b3 0xdd24aec8950e7d)) (q (w 0x17bc0e843758076 0x59401a813e92bf 0xfec22b403581e2 0x64c3f9496188aa) (w 0x259613d834092c7 0x135a4b3c9570dd5 0x2040a249698352 0xd7c1ad885e92d7))) (q (q (w 0x25b606d82bc90bf 0x1cca40ec17f1039 0x1024264496f929e 0x12d423087c292e3) (w 0x25d61b7844292e7 0x25463a2801b12a1 0x20324bbc4b709a5 0x644269480d8612)) (q (w 0x121a4bdc49b12f3 0x3a41ab44878926 0x25fe18382ba92fb 0x3324bec0f912f9) (w 0x25c2218c431013a 0x23b647488ed093e 0x5124b8c38b09fd 0x1154168816782ce))))) (q (q (q (q (w 0x260e18f82d49303 0x261618f891305a9 0x1cba4c3c4b908a9 0x10cc1d5498981f6) (w 0x26362c6872e9317 0x211e1ae835b108d 0x5024b5c11912d5 0x4744ad498f8346)) (q (w 0xd761ae835b0206 0x1cda4adc1a30e6d 0x7cc4ae499192de 0x259c381495d83c2) (w 0x25424c9c2db05ca 0xfec2218483093a 0x117c08e845508ae 0xb321fdc94f0e66))) (q (q (w 0x25f4031805b02ce 0x117c22a845707f6 0x253c3998993023a 0x259a0b3c98d0e76) (w 0x59c39743fb812a 0x26341fd873a82cf 0x25460b3895a87f7 0xb944a883fb0289)) (q (w 0x263439d89570dd6 0xfea4a8c11d07f7 0x11dc4a88733108e 0x22420b3c1670e6e) (w 0x6fc162831306ba 0x1d14360898909d2 0x263439d835f06b2 0x59e0b3870305b6)))) (q (q (q (w 0x59a02dc05b1265 0x25721aec8c906de 0x99c19d43fb86b6 0xb3410c8847863e) (w 0xd6427481bf07f6 0x255c375851d06be 0xd664c9835d0e96 0xd641fdc5910e05)) (q (w 0x1fc4be43598e32 0x11bc0d68141028a 0x117c07a895892a3 0x254439b894f0e66) (w 0x6841ac49519326 0x514040897c86b3 0xd664c983590282 0x256e237845f1321))) (q (q (w 0xe440a1435986b2 0x3ec4ab87028287 0x59c4a886eb0286 0x50e4c9895b08ae) (w 0x225a1c8c30707f5 0xfee3a286c1035a 0x1cdc4a781430e65 0xbf41c8871907f6)) (q (w 0x264c1ae874b06b2 0x50c1b7873a8287 0xdc4398414382ce 0x50e0b386c10286) (w 0x7a20b3c1a30279 0x9140ee43598bee 0x50e0a1872e848b 0x1cbc4b7846b0e6d)))))) (q (q (q (q (q (w 0x217c3a5435d88ba 0xd761ae872e8723 0xe8a1fdc3070679 0x7c32c47318112) (w 0x225e3ae801b002e 0x254607280f10cb1 0xed23e4c2890f91 0x79a4adc3d708fa)) (q (w 0x257627984f704a6 0x19c244cc41f1131 0x1aac00b801b003e 0x3be07780d892cf) (w 0x246a422c0d51089 0x256a48dc78f002e 0xaf42d0802f0ba2 0xb324adc2bb0b46))) (q (q (w 0x97c170896f822a 0x127424a891a92fb 0x1bb637682bc9313 0x51a4c6c30b0b45) (w 0x4f24c8c09508e6 0x8f42d249938122 0x25fa2d2c30b0576 0x139a4bfc1b3036e)) (q (w 0x14c446149958a62 0x217436a49978da2 0x6d428b85090dc2 0x12242d1485d8372) (w 0x17fc21e837c9333 0x1b5427a84f70a9e 0x1b8430f850d0c52 0x13a429c853106ce)))) (q (q (q (w 0x21742c286d11186 0x2400281b7036a 0x1b6435e81b90366 0x266e033813a90bb) (w 0x2676253817f0999 0x155420c86450cd5 0x132c1e785a905f2 0x267e2538181099a)) (q (w 0xddc1c388950da9 0x4ea4d0c3a9036a 0x7c32749a380e6 0x1b524d2c0170036) (w 0x269e1bb838709ee 0x214a308c6110c69 0x129c4294635893e 0x26ae25385a89353))) (q (q (w 0xd9a4d6c53d0b41 0x1427484e70a72 0x188c4d7c1b90366 0x6dc15f80e10bbe) (w 0x1ad40d9800d000a 0x1634368812d012e 0x1fc09e40058d8a 0x25fc35a400d8232)) (q (w 0x5fc26545df812e 0x127424a89a48c47 0x4bc227497f8db6 0x132426583e5134b) (w 0x110c23586cd094a 0x187c2ff83e312fe 0x14e44d7859d06ca 0x163436888c309d2))))) (q (q (q (q (w 0x161421e86d90d7a 0xafc15d80db0372 0x25c35a81b3036e 0x1600286910d8a) (w 0x1af6370858d132d 0x13220eac1d5043d 0x36c2cb46d9894e 0xa2e14588508b2f)) (q (w 0x132a4bfc3f509b5 0x136a4cbc4a70302 0x26ce21989b188d6 0x166a4dac1810685) (w 0x162436249b788ce 0x26ee23487c09373 0x1ae415182df06a9 0x268436843558bbe))) (q (q (w 0x117400286c90b1a 0x1cc33b885d086e 0x1436482f500ce 0x63c1aa485d8d8a) (w 0x177c35c885d0d62 0x1ad40d982bb05fa 0x204a1aac1b7012e 0x1ae436d81b105c2)) (q (w 0xd5434881a10bbe 0x1b1435e85df0d72 0x1b2422e86c48363 0x18a430f4355800a) (w 0x22544d783ed06fa 0x1400481b510ae 0x1fb4047864e8013 0x1b542f181f30246)))) (q (q (q (w 0x163446886d10012 0x1b2436282df06aa 0x177e36286bd000a 0x16f2314c2e512b1) (w 0xd540d88455096a 0x4a400286c91372 0x6c62ef80050d92 0x193c0d384351175)) (q (w 0x1cc09581230cee 0x1436481150d22 0x6d4103826705ea 0x177e0d981b10d62) (w 0x6e40da89a708ad 0x177c1aa80050d92 0x1b5447686e0836b 0x230c00485310b3a))) (q (q (w 0x19c362858d0da2 0x6cc0db82f50576 0x1ac41aa80050d92 0x1b3404b86b50362) (w 0x50c34d4005836a 0x25e1af84de8013 0x18ea0a1c35f0c71 0x11dc36141b186be)) (q (w 0x36172800c8367 0x23b20dac2d7110d 0xf3c47b41b788ba 0x1bfc049868e8373) (w 0xd5626e880685eb 0x8221afc1cd057d 0x136a26fc1e500da 0x41422645df886a))))))) (q (q (q (q (q (q (w 0x17444574639887e 0x1421e843f0b52 0x11063c084408c77 0x4ec09c80cf11d5) (w 0x414225464f800a 0x12640d484da8cef 0x1a462db843308d6 0x51e23781ad028d)) (q (w 0xb3234dc97f09a9 0x9da358c32b05be 0xdc4398427782fa 0x1ae625585a88d6b) (w 0x179235ec63106fd 0x1b0e00284ab095a 0x10be2178423002d 0x2162362c005103d))) (q (q (w 0x1438246c9800a 0x1b4600288028d9b 0x170236ac0050e79 0x142e245c1800a) (w 0x174600285d08b8b 0x17321c9c0050725 0x1430145cd800a 0x181600286048c07)) (q (w 0x172a300c0050c01 0x1411245cb800a 0x1b6e00288da844b 0x38a2f2c0050bc9) (w 0x1447240e3800a 0x4600280108dc3 0x1bb2382c00511d5 0x144ad46ed800a)))) (q (q (q (w 0x1cc62c68764800b 0x175239ec509120d 0x1fb603b85d58b82 0x200e0e885cd0be1) (w 0x79e30085f703cd 0x7c00b801b0ce5 0x17441da48078eee 0x21660918454903f)) (q (w 0x123a42ec2db1121 0x200a326c5ff0c9a 0x200e15d82bd005e 0x152c2d483e70ad1) (w 0x1fce23487f2910f 0x224625284a10c6d 0x110a457c24f0aa9 0xdc407c88c388e6))) (q (q (w 0x14b4219857291b7 0x129c2d648e58a56 0x1a2c153878e91d7 0x23de24c84d491db) (w 0xf3412985cb0c3d 0x13ac2b7856b0052 0xc2c1818805041a 0xf360e3853110ea)) (q (w 0x1aaa4acc52d12e1 0x18b41bf495b81e6 0x3940a049718c6e 0x43c08c861c92ff) (w 0x23b603988ec9343 0x1d724d3c1e1059d 0x26e63c089af8b1a 0x105a4dec1250c39))))) (q (q (q (q (w 0x12b41e8863f8c7e 0x16a42b686b9094e 0x1d14291854710c2 0x14de29b85e4937f) (w 0x8b4166805b03f9 0x45c195832d09de 0x269c103405b88d2 0x259c0078713038e)) (q (w 0x1384195826700b6 0xf0c1e388e10df6 0x22da02dc9b9077a 0x1e3c29083a906ee) (w 0x1cc34582a7086a 0x138437d84ef00ce 0xcb62c984611372 0x11940d6811d0289))) (q (q (w 0x2454033832d0d56 0xcac133805b0eee 0xf0c1e388e10df6 0xb5c389405b877a) (w 0xcb410681c708cb 0xcb64dc86fb04ce 0x22dc2b683771271 0xa9c3c785210a8e)) (q (w 0x83403380730d16 0x1c4c0e3835506ca 0x99c1968807001e 0x238437d84e109de) (w 0x164c1de83c3078e 0x1aaa196c05b1372 0x16e02d832d05c2 0x81c0f081290599)))) (q (q (q (w 0x26e41958267038e 0xf0c1e388e10df6 0x16c3c982e3077a 0x16c3c9858b0e26) (w 0x83429888ec80b7 0x1bec4dc826711e6 0x22fc4a082ce865b 0x13bc195822d09c3)) (q (w 0xa9c4df878e8a43 0x1bec13380730d16 0x454355405b80b6 0x8340f082cd00b6) (w 0x71c1958267040e 0x148438986fb1372 0x23407c814680b7 0xb841968966828f))) (q (q (w 0xf1c1e183bd038e 0x11944dc805b0df6 0x14c44dc405b80b6 0xa8c3c78861065b) (w 0x171a02dc26700b6 0x231c22044658a22 0x1d741d5858d06ca 0x1124105857f00ce)) (q (w 0x10d40d784d9093e 0x7cc1bb86fb055a 0x1e3c28084ff03c2 0x8b4114826711ca) (w 0x1e1c29689070ed6 0xef41e183c700b6 0x1c4c40284408a43 0x40c3ae88bf0b1a)))))) (q (q (q (q (q (w 0x7cc1bb86fb089e 0x99c28084ff03c2 0x129c1e383c3077a 0x14b4483876b0656) (w 0x201c2e3c05b0f0e 0xef41e183c70a42 0x1e4e235875c8a43 0x14842e388b78eee)) (q (w 0x171e039820a8a43 0x167a35ec5d10d79 0x14b442648e58912 0x21d2426c05b0f0e) (w 0xddc41348ed85fa 0x241e283882785aa 0x1c4c48ac5910eb9 0x7844a0c8051273))) (q (q (w 0x142437d8441120e 0xf0c1de82670a2a 0x16c3c384a7078e 0x1c4a483c52d0656) (w 0x1424220800f100a 0x21340f082110df6 0xef4133890711c2 0x16c3c383c70786)) (q (w 0xb5c476834e909b 0x1e3c22088050e26 0x1a2c2868509035e 0x84437d820b00e6) (w 0xf0c1de826703c2 0xcac02d8787078e 0x2392476c84d0eee 0x1124083863b0a66)))) (q (q (q (w 0x136c305849f089e 0xe543b5844109b2 0xef41c38509072e 0x1d1429183c70786) (w 0x1e3c15681af06ee 0x1ddc116822904ce 0x1e1c4768507109a 0x143437d852d00b6)) (q (w 0xf1c4b3805b0f0e 0x145429083bd0786 0xab602d87870a42 0xab4195834b059d) (w 0x35407e861c872f 0x201438982c5117e 0x81c0df85090882 0x78410881fb0df6))) (q (q (w 0xd2c1a48267072e 0xab4195805b0f0e 0x3561de83c3078e 0x1102156c10305a1) (w 0xe5c0f089af1282 0xf0c1e382670df6 0x14b43a44397877a 0x1e1c06a83970a43)) (q (w 0x26443ae40d580b6 0x86c0ef8041032a 0x25417582b50452 0x1e1c06a89af03e6) (w 0x20144dc404180b6 0x10428086fb03c2 0x16c3c3852d04ce 0x77e21f85848083))))) (q (q (q (q (w 0x35210dc5090f01 0x201410d439785c2 0xcac1cb896e8437 0x3c409e439781aa) (w 0x18ee4d082d08a67 0x1bec1cb81e10435 0x10402d878704ce 0x16c3c380410a2a)) (q (w 0xcac08a88be8083 0x106020871301aa 0x16e07380f70c39 0xaaa06ac06110b5) (w 0x8b4114850d0a2a 0x10e42b940e78082 0x14b449d87770b62 0x160c4b6421b8a56))) (q (q (w 0x12d43b5844912c6 0x168c24484d3093e 0x1c4c17783070356 0x8a415582a90872) (w 0xddc0208729045a 0xaac10d82cb122a 0x8b411480410552 0x113a0d5c52d0a02)) (q (w 0x1224269849f055a 0xc1c19d85a3063e 0x1dac0cd89150e26 0x1ca413381ab070e) (w 0x10415482ab0872 0x6ae1bb822d0452 0x6aa1cbc52d09fd 0x1aaa0d5c3970f26)))) (q (q (q (w 0x1d741918473133e 0xe1c3b584a70b5a 0x1ddc2b180b909de 0x8a415482ab0356) (w 0x1d2611680410e52 0x10e02180d706c5 0x5ca06bc387072d 0x258c0a28043058e)) (q (w 0x24408a81930756 0xd8c46b875c8087 0x1b7c081811f0272 0xb4448a82ee858f) (w 0x6041638341063e 0x99c36f80430d56 0xaac15484370e52 0x12f411680410452))) (q (q (w 0x14b4280895901ae 0x6ac3bb83c70786 0x8a415482ab0436 0xe5c3a48041045a) (w 0x3c407283628087 0x10a06bc19f027e 0x39c290404381ce 0xb944b740438086)) (q (w 0x1e1c13389be81cf 0xc1c39441ab8086 0xc7c480421b8082 0x1ca4133821b0676) (w 0x6ac3c7421b8082 0xd0c0be868b054a 0x99c07386ab060e 0x39e18f80410e52))))))))) (q (q (q (q (q (q (q (q (w 0x39c0d5c3070675 0x1dac020872904ce 0x211c39440e78436 0xb64167421b8082) (w 0x86e07387130436 0x26f2163c58f0f01 0xb6416981d7023e 0x39c10d82fd0e26)) (q (w 0x8ec11f84e681cf 0x58c01e816083af 0x86e04883a8807b 0x11521cbc5890eb9) (w 0x118425a87498252 0x1d72426c777108f 0x2241c783a506e2 0x216e02183c30026))) (q (q (w 0x3ba46bc7990e25 0x1e041aa87130296 0x1e1c1b2875d0b1a 0x52c0b840ef8086) (w 0xe941d080c309a2 0xe3c30e811f01de 0x216c021819b0786 0x1e041aa88d68187)) (q (w 0x262c1b2875d0b1a 0x216c061807d0f26 0x1ddc21c8573109a 0xaa429583bd0a5a) (w 0x1bec11682290556 0x104021878701ce 0x2ac09280648187 0x16f42b940ef80fa)))) (q (q (q (w 0x8a415582a9086e 0x12fc296852b045a 0x104061839701ce 0x39e18f88008187) (w 0x1d210dc4690435 0x158c43240758baa 0x10411682290556 0x1346061851f0186)) (q (w 0xbba22cc12908b1 0xc7c0d54215842a 0x99c10a82cf0bab 0x1ca426889150e26) (w 0x1752061c0c30082 0x1ca448a871304ce 0x30c08a82d50082 0x16410781fc8187))) (q (q (w 0x7f4031887c841f 0x1644389421588ba 0xdbc3c0835509a3 0x10dc10783a306ca) (w 0x18c11482ab0552 0x104061822d03fa 0x18e02187870df6 0x1aac0c080e70681)) (q (w 0x11ac2398777097a 0x99c1e383c300c6 0x10439482290552 0x8540fe805d00c2) (w 0x176021822d0186 0x1342031c6050cd9 0x1aac0c08343060e 0x104394826708e6))))) (q (q (q (q (w 0x1b24180833e81cf 0x8f423e83d70b4e 0x13a427284cf099a 0xe9c1d483650812) (w 0x99c3a280e70306 0xddc26e822d041e 0x1e3c152868b112a 0x10439488570a8e)) (q (w 0x1e0406181e10422 0x17402187870b1a 0x1ddc23587388083 0x151c1bb878f0082) (w 0x16343c08857112a 0x30c10781e100ba 0x1d740218787045a 0x10e0c0895a8083))) (q (q (w 0x1e7202ec48b0d91 0x3d40a040c3863e 0x13740e3899481cf 0x129c229876a841f) (w 0x4e42668103093e 0x1bec345807302fe 0x14741ca839d086e 0x14b42bc84090aea)) (q (w 0x8463bb80410a56 0x14b42bc84330f1e 0x1aac3c780410a56 0x18dc24584c8842b) (w 0xaa63a28523121e 0x129c3ae88f10ed5 0x1a2c0bf84cd093e 0x1042bb8409086e)))) (q (q (q (w 0x1382155c52b0a5a 0xaac3bb433f85ae 0xaae3c787290b6e 0x16a21cac2af0575) (w 0xd9a1cec4a90a9e 0x1b82268c2bf01be 0x20d4305817f11be 0xabc158839300e2)) (q (w 0x1d14291862109a2 0x122c31144d1838e 0xaa448786370832 0x14e429d84d10c86) (w 0x71c1aa88f309be 0xaa61ce87450a46 0x129c2d6831f067d 0x1e1c1548713001e))) (q (q (w 0x147428687810df6 0x16dc3bb82ab0a2e 0x1aac1168729042a 0xccc49342158f1e) (w 0x12d422d84d28553 0x172c32d42ab8932 0x70c138820c88b7 0x15dc21985bc89a3)) (q (w 0x104295852d0a3a 0xaa2270c3970666 0x38c10542a9872e 0x1d1429185cd0da2) (w 0x13442d780cf0062 0xc626e81390276 0x25cc09481fd05a9 0x1872268c22d063e)))))) (q (q (q (q (q (w 0x21643e181a71176 0x118426885ad093e 0xc4039868b0082 0x1aac3c386fb009e) (w 0x175608f883889a3 0x1d7423586b50c3a 0x66c06580ab071e 0x19c039868b09a2)) (q (w 0x1041e1804f0062 0xc635587870df6 0xaae0bd82ab0eb9 0x112409884f10415) (w 0x14e4326847f0896 0xcdc2a785a30b42 0x127c2d685a90672 0x1d74235849909a6))) (q (q (w 0x1dac0bd87450a46 0x2252155c7770556 0xc21c7c1e506f6 0x1e1c3bb86fb0556) (w 0x145c28687810d56 0xaa43bb84330aee 0x104295852d09c2 0x842018c2150f1e)) (q (w 0x14ac29685790866 0x1aac3c780310082 0x84619085aa8063 0x16b210ac46109f5) (w 0x15340dc85e508fa 0x221c2cf8301066e 0x14c443a856b0ade 0x26e440687450a46)))) (q (q (q (w 0x16aa154c03104fa 0x168c2cf83370aca 0xaae20484d70912 0x136a154c2a90df5) (w 0x167c20484890f26 0xb1c01885310ade 0xd0c18387130322 0xccc13e85bb0552)) (q (w 0xc437d87770ac6 0x148c1e642a9872e 0x622163c0310df6 0x23021e6c6030bd6) (w 0x8944154317862e 0x15b2270c2f309a3 0x1e02278c3e70a96 0xc429884fb8b1a))) (q (q (w 0x184c163830c8d6b 0x110a163c5230b96 0x1c4c1b2810108d6 0xb1c0e1830b09d6) (w 0x239417984fb0df6 0x16a42a686b50b42 0x70e3ae80310b5a 0x1932163c32d0061)) (q (w 0x167c2b7847d079e 0x148c0e184f1058e 0xc43bb82a90e8a 0x148c27085a08387) (w 0xc413a826d0b5a 0x10d4269430d8df6 0xc3424f832d88d6 0x6bc3ae82c711ca))))) (q (q (q (q (w 0x1ca40e1827f0d16 0x1ddc01886fb0552 0xaa6128820a8387 0x1a2a186c8e90f0d) (w 0x1ca43a68351034a 0xbcc2f283090476 0x148c2d6884b063e 0x12fc2dc80410e8a)) (q (w 0x123424588870ac6 0xb1c2cf85a105fa 0x13861cb80310d56 0x1dac2b485470619) (w 0x138424f84a70982 0x70c163859f0eba 0x167a0e1c6fb0062 0x122c45042c788fa))) (q (q (w 0x1742186c4cb099a 0x1682270c105020e 0x12342f244fb8606 0x148628a85208c27) (w 0xb7c45846ab8f0e 0x1ce616c82d08d6b 0x1e1a400c2370bc9 0xc40e1852110a6)) (q (w 0xfee0c083fa8a43 0x1932415c46b09a5 0x21362d185a10a6a 0x1d1429184ad0956) (w 0xc1c018876b0a42 0xbf442648579272 0x15a2426c32b069a 0xf3e29a859f079e)))) (q (q (q (w 0x12b4255819d1099 0x148c42b872905be 0x14840e180410e8a 0x2136018876b0eee) (w 0x1f9c39c80c30f0d 0x70c01882d90252 0x215e09488828e73 0x215a355c79d0d55)) (q (w 0x1d743bb8521093e 0x1ce43b5475d909a 0x1ce63ae8521094e 0x213619183210c05) (w 0x1ca416f818f06a5 0x1f941e7890d109a 0x1d1429185a70b72 0x14840e185630082))) (q (q (w 0xc7c25f83970062 0xd4e39c87130eba 0xc41a986ab0385 0x25ac02d81408063) (w 0x45401882db08ee 0xb4202dc031032e 0x70e018811505b6 0xc21a9c0e50061)) (q (w 0x2940b2452181e2 0x1ce64c2833a8d57 0x1ce413d89630d15 0x18741a9813f00ce) (w 0x1c4c0cb8115060e 0x1ce637d803100b6 0x148c16081c10d99 0x1e4355475d8e8a))))))) (q (q (q (q (q (q (w 0xc8c3ae80db027e 0xc41de82290676 0x4fa1dec0470912 0x1b3434580db00f2) (w 0xef413888df04f6 0x1d142918739008e 0x65c08a83070b46 0x1bec3c9805b0e26)) (q (w 0x1e4c01a803105ca 0x45418385a30912 0xc402d8713032e 0xef446f875c806b) (w 0x50439c80db008e 0x168c37d88b710f2 0xc408a8035032e 0x8bc18e8713060e))) (q (q (w 0x1ddc394805b0452 0xd4e1a9861c80f3 0x51443c814100fe 0x65c01a8079116e) (w 0xc743948031022a 0x1ddc02d8229045e 0x50406a8352806b 0x45401882cd10f2)) (q (w 0xb840d6832b0f26 0xd63bb80350062 0xd425388a70385 0x13340c1868a80b7) (w 0x15e401a8409086e 0x356475803480f3 0x122c3f2854b0c25 0xc8c18389ab0b46)))) (q (q (q (w 0x1c4c3a2852301aa 0xd4253890300b6 0x1e3c2de807880b7 0x104295852d00b6) (w 0xe5c01a84a7097e 0x62c018405b8666 0x25f449e863a80f3 0xb84195811502ee)) (q (w 0x35601881950786 0xf1c1e184bf097a 0x16c3948035088a 0x70e045853280b7) (w 0x13d2114c48d122d 0x1872117c25104ae 0x1a2c02c80851156 0x5ec0c18043027a))) (q (q (w 0xc7c19e80350062 0x47416d82d105a6 0x10e02d876b0062 0x1e1c412873d0f01) (w 0x14b416a885303c2 0x16c3b58031023a 0x1660218713063e 0xb42042c4e3040d)) (q (w 0x16437d831d85ca 0x16c3b58031023a 0x15d202cc78f063e 0x104295852d0b7a) (w 0x145c01a84bf072e 0x1c4c02c81c70f02 0x10e39486fb0086 0xbe4266879b11e9))))) (q (q (q (q (w 0x21419c827b01c6 0x47429189030086 0xc7c02d876b0062 0x1ca401a80590ac6) (w 0xc408e831d0df6 0x16b418f805b0ed6 0x47417082d08087 0x10c02d876b0062)) (q (w 0x1a2a021c5ad063e 0xc40bd81830fe6 0x11a44684035806a 0x1484072861d0062) (w 0xc1c02140598062 0x1daa042c7291272 0x18a202cc05b00b2 0x1dac02c803108d2))) (q (q (w 0x63c2e1405980b6 0xbf4018804105c2 0x39a020c0850086 0x3c44b140438342) (w 0x11a43e1861d016e 0x1dac01883c3045a 0x52c020849f00b6 0xc7c03c817302ee)) (q (w 0x1a2a03cc041093e 0x3c406b803512ca 0x1f0c229861d011a 0xc436f846910b2) (w 0x10424f805b0ed6 0x2160c18964806b 0x1ca437d80790069 0xd424f80d4806b)))) (q (q (q (w 0x1dac08b80590082 0x4da018c03100b6 0x82a01ac06d020e 0xfb42d4404180aa) (w 0x16e256844900b3 0x168202cc3eb00b1 0x14ec2d040798602 0x35619588be816f)) (q (w 0x824106824b03d1 0x124c24d88b881af 0x15602a820881cf 0x1c9a116c5690f19) (w 0xb5218ec5251252 0x72c16043398656 0x186c1924353860a 0xef618480b6872f))) (q (q (w 0xf0e28684330741 0x18021e3c27d1149 0x7ec281435986b2 0xace01282b2897b) (w 0x96012802f0419 0x15a2271c5290b09 0x18021f2c3e507da 0x8e410643ed84d6)) (q (w 0x148e195834e8a43 0x25a295c0ab00c9 0xb840a0452d8c66 0xfb613983ec8b7b) (w 0xfb412580750411 0x1d600483930c02 0x81a1cac3030729 0x1d600486d100ea)))))) (q (q (q (q (q (w 0x152054c2550151 0x1241044055809a 0x14602a844d00a2 0xb3a01fc03f0489) (w 0xb844584055837a 0xc41184245822a 0x95601883268463 0xf72193c0311021)) (q (w 0xc418943dd8062 0xc3e018830e8627 0x90a18ac0310629 0xc427e42438062) (w 0x170e018886689fb 0x5a0dac0310369 0xc414d40178062 0x6e018801a8537))) (q (q (w 0x22f200fc031003d 0xc448c46138062 0x187601888128c37 0xfca314c0310cc9) (w 0xc418843f38062 0x18ee01887c88623 0xd32018c031085d 0x5c34e442f84ce)) (q (w 0x1a2e09282cc8ccb 0x16aa355c27d0add 0x233a368c25304a2 0x63c39546df8b96) (w 0x1c4e04983a28df7 0xe8233fc18f0cfd 0x6c33247298a2a 0x18ec1a64665803e)))) (q (q (q (w 0x5c00f86548e73 0xbfc18286028e8b 0x1d7626e84e8860b 0x19523b5c51d0af9) (w 0x14c42754777811a 0x2b605680c48f03 0x8c2062c0690271 0x1ce23c3c331065e)) (q (w 0x2c40324739829a 0x6c3a240b183da 0x1d1623b896a83db 0x1e3e08f81250ce5) (w 0xb523c9c54d0b55 0x8f415d47c983e6 0x16ac2b3833a9023 0xc1c2d087e5109a))) (q (q (w 0x18762db861c9027 0x15ee3c3857b0461 0xcea39cc3150e71 0x15342b5482591be) (w 0x21960de86b090b7 0x10ba433c1d1057d 0x4544c7442f863e 0x49408f85e690fb)) (q (w 0x229e3c382d09107 0x1eda1fec3fd0a01 0x8fc36f47b788ea 0x86245bc2571157) (w 0x124c38d48bd8a3e 0x233e25b871a917f 0x235e07983130589 0x1402472c3931121))))) (q (q (q (q (w 0x237c42d45018a8a 0x14de29a853691db 0x23c6249849b003d 0x13b245fc49b117d) (w 0x2092276c53f06d6 0x24841fe48258646 0x13841da47bd8f7a 0x2406213871a91eb)) (q (w 0xe8a483c1830831 0x12dc12f43ff87fe 0xd340b9816f0542 0x1ac437283150e72) (w 0x1ac616f81a90656 0x14f2061c0c30599 0x5fc49a445b88b6 0x1ce614083428dcb))) (q (q (w 0x57a48ac42d09b5 0x15144d54917829e 0xdec1bc881e9233 0x24d6429878a924f) (w 0xb5249cc1810269 0xdec427493d8f0e 0x5fc407484f820e 0x25060bf89a2901f)) (q (w 0x148a4acc2fb0c35 0x2342994523832a 0x256e040813c8a67 0x1f824b2c0810bcd) (w 0x45412c47e1812a 0xff4281496d832a 0x25be14d80a487fb 0x21424b9c32b00a9)))) (q (q (q (w 0x12c400b48518526 0x53c051871a92fb 0x25924c2c16102ca 0x155c4a64965811a) (w 0x16a419086c8929b 0x107c06349918b5a 0x267e0c884da932b 0x512206c40d0999)) (q (w 0x268e17489a1822a 0xaea4d3c06d0271 0x3d44a849af8382 0x26e622f893092a3) (w 0x13b24dec2d90fcd 0x143448844ed8a2e 0x2536286894c9223 0x187235ec35b0d79))) (q (q (w 0xd6c4b8461d8352 0x14de292853692e3 0x1b121adc35b124d 0x12c446746c591de) (w 0x14141fc855e919f 0x7d403280b10752 0x22342bd40658716 0x2bc4ca40b18f0e)) (q (w 0x22360c884d683eb 0x25da211c42309ad 0x41409a49278836 0xb040e686ec92ef) (w 0x2656191835386a6 0xcf24dfc1070895 0x12c0f449c1909a 0x271603e852a9387)))))))) (q (q (q (q (q (q (q (w 0x3be0fd838b01dd 0x2712156c31f0559 0xcb24e2c1fb0716 0x71406b432d8322) (w 0x177e23585de938f 0x592453c7eb114d 0x31a4e4c09901fe 0xc60a781690062)) (q (w 0x5a625b80af02ed 0x1a924e5c58d0ee1 0x209c28249cd8b1a 0x16b42d4831f0a8a) (w 0x6440184827894e 0x10f424040318132 0x13a24e7c4ab0903 0x20c03249d18052))) (q (q (w 0xaf2032c515024a 0x151428349d3855e 0x275622785a906ee 0x174a4ebc0ed0d39) (w 0x11ac4ba45d381da 0x1ce60be873892eb 0x276628781f3104d 0x269a4edc32b059d)) (q (w 0xc8407149a7820e 0x7a071c343067a 0x10f4225415182a2 0x3824efc4ab13bb) (w 0xb943f340e18bba 0x9f4140867a8bbb 0x278617081448fcf 0x278e07480f90ce5)))) (q (q (q (w 0x6a4f2c0ab018d 0x139a1ecc3d907ee 0x165c16049e7838e 0x23322cbc1c70d7e) (w 0xac438248cd8c0a 0x3a433149e98582 0x92e12586e093d7 0x13624f6c3651011)) (q (w 0x5da4f7c421096e 0x9a41a049f180be 0xa4c11842698646 0x8344e182068527) (w 0x25b6170896c9387 0x195244fc115113d 0x27ce0c688bb111e 0x1afa309c42b0c25))) (q (q (w 0x27a60e387f713d2 0x20d24fac07109c1 0xde43d449f780e2 0x241c26445498a92) (w 0x95c2aa49078996 0x14c4b845558b52 0x110a4fcc4490896 0x187a4fdc47301ea)) (q (w 0x107c0f645c18b82 0xdbc461461f8856 0x27f62a386b89187 0x8b207cc0f913d5) (w 0x1742116c5250a4e 0x27424f5c0df01ba 0x13aa4e8c835039a 0x16aa4ffc0270052))))) (q (q (q (q (w 0x1ba2500c3230aa2 0x49416a4a03833a 0x281e06e8976940b 0x2826083837b089d) (w 0x7a233bc43f0ced 0x7ec5024a0b84a6 0x28362e58606940b 0x1dfa4ddc11d1375)) (q (w 0x60c424477f93ce 0x25a62db896893cf 0xb42507c4610e91 0x23143ad4a1185de) (w 0x1da44778129093e 0x22c617188b09427 0x144427f4a158252 0x12c424884d2942f))) (q (q (w 0x12dc4a984d29433 0x286e08e82d492a7 0x268e04a818b1345 0x24aa140c2810add) (w 0xd82259c4610966 0x1b0a495c12b0246 0x33250ec3090602 0x32a50fc437053e)) (q (w 0xc2c4d741af835e 0x288624583b4935f 0xbe425389970f36 0x13da511c1810c0a) (w 0x16bc09c804b009a 0x16be2c886588097 0x2542424c8490041 0x289617482d303f6)))) (q (q (q (w 0x466512811912a1 0xba408c81151085 0x25ac0fe411988f2 0xb4c12e89a30316) (w 0x1eb4439859b1066 0x158c174812d0b26 0x20c208cc119022a 0x162c383825d928a)) (q (w 0x22c438e81190ebe 0xc541a74119822a 0x49408f865885d3 0xe1c0de850288f3) (w 0x6f428347ad8d96 0x20c616d886a8a0f 0x1ada419c2e510d5 0x22c618388438b22))) (q (q (w 0x6400e80150cb2 0xc7c08a82d49347 0x289e1eb864c944b 0x16ac512c1bd1449) (w 0xe1c2834a298a8a 0x22bc29c87b08a0f 0x195c19d85a110ea 0x268c25684ab0b1a)) (q (w 0x1b7436085ad0cb2 0x7400c8a250b56 0x1b5c28386cb002a 0x5400e865d1452) (w 0x147433145078032 0x195c0e388750d66 0x3ec34e82c10b1a 0x6400a801d01b6)))))) (q (q (q (q (q (w 0x19541aa884281f7 0xd9443a86630a3a 0x12242c684430cae 0x268c23985a301f6) (w 0x5400e80190cb2 0xe3c4f4884281f7 0x168c1eb86570caa 0x7400c89a30b42)) (q (w 0xb943f046d7802a 0x1b1c07d858d0dae 0x7400c85070cba 0x1aca07dc693002a) (w 0x1b5e16081c71066 0x19a434988310d6d 0x6400e801501f6 0x13dc1bb821a8f63))) (q (q (w 0x160436982010a2e 0x36c15e86d70582 0x8433187f3086e 0xcec0bd827b04fa) (w 0xc7c08e8307067a 0x20cc32a81bd1436 0x197400e8019002a 0x7400a86690a0e)) (q (w 0xfac2f242018032 0x3ec10087b08437 0x125c43140fb8d26 0x6f4170889e8403) (w 0x15ba283c0fb0d26 0xb8443546938a62 0x93c50682828daf 0x14c4181856f0ad2)))) (q (q (q (w 0x1f8624e89fa8f63 0x13ce27a892509e5 0x6400a801d0b5d 0x112a3f9c6b709eb) (w 0x188436584e11122 0x110c1b3845d0c4e 0x122424683650afe 0x1b042cf84eb09ce)) (q (w 0x7400a86590dba 0xae42d044eb8032 0x14c43f980df09d6 0x167a275c50701b6) (w 0x163432c46c18916 0x6400a801d0d97 0x13ae27588318da6 0x14c432a86790fe5))) (q (q (w 0x7400a84eb1062 0x30c33747f38032 0x5400e89bd05b2 0xfea061c1bd0032) (w 0x30c16a869d063e 0x6f40c081350206 0x7400a84eb0a0e 0x85a061c7f30032)) (q (w 0x6ec01082a105be 0x6400e8015037a 0x19c06186bb0fe6 0x20c60818864842f) (w 0x20c410b817f0269 0x141c3f980c30d76 0x141c418813709d6 0x30c35d87f309d6))))) (q (q (q (q (w 0x734420835e8187 0xd7e2c586b6842f 0xbb62da82ed0f6d 0x19bc176820f0ca9) (w 0x16d4171859b0a22 0x7406186cf08ea 0x83e1af8019002a 0x195a176c4990885)) (q (w 0x6400a801d041e 0xd7e0ce8868841f 0xff2107c587041d 0x144411581bd0ac6) (w 0x9f445e86b28457 0x6ec16e892304ce 0x19bc107865d037a 0x6400a801d0456))) (q (q (w 0x83c4a2865c8457 0x1a7400c8015003a 0x6400a801d0456 0x83c2c386d2841f) (w 0x8ae24884d4841f 0x173421e84ab137d 0x192c06f80dd091e 0x158c2dd85de89d7)) (q (w 0x84367819b0912 0xc1c06185a30e72 0x13d434e80fb0cba 0x6400e8015041e) (w 0x1634369420f8d8e 0x7400a865910ea 0x9b41e646d38032 0x4dc15c820d0e9a)))) (q (q (q (w 0x1a7406186dd0272 0x7400a801909ea 0xd2c0b681ae879b 0x10d423585df09a6) (w 0xf3403380730042 0xb7c08186710caa 0xcac16782d505c2 0xc0c1858333037a)) (q (w 0x1b4c24c820f0352 0x5432c84f50d3a 0x30c3678019003a 0x5b609483388187) (w 0x30c1b1845d08ad 0x83e21a8712835f 0x196219cc49f08b1 0x157a0d7c129035e))) (q (q (w 0xd2e28184ff04c2 0xd2a1e6c1290bc5 0x36c43d44f58a2a 0x195c29886790b3e) (w 0x30c1b086590d96 0x177e2c4865889ff 0x13fe32c847309fd 0x1c12367c5310cf1)) (q (w 0xf4c06e857f00a2 0x1e04367859f09ce 0x238432c858d0cae 0xf1427f8671035e) (w 0x13fe06183b9077e 0x71c220c58d0881 0xf141dc83bf0cb2 0x14c422046d38186))))))) (q (q (q (q (q (q (w 0xf1432c86d309fe 0x110606183b9077e 0x10ec0bf899b0749 0x288c141443b8042) (w 0x176412782250c12 0xe9420485690ade 0x158c21d80b90126 0xd8c1b083570ca6)) (q (w 0x14c427d88070caa 0xee41df81af11c2 0x1fb2141c0c3078a 0x4ec09a804b020a) (w 0x16e41a843a589ba 0xc54066809b04aa 0x60445c828b0542 0x158c05c83a502f6))) (q (q (w 0x19bc10b880706ae 0x110432a82830a2a 0xefc0d788e10a62 0x85e06183c50772) (w 0x9e4141c4a50bc9 0x15bc266848b04de 0x5fc20986e50452 0x1234245828284f3)) (q (w 0x15bc26784cd049e 0x3741d242838ad2 0x12c4e8864f0fda 0x1e5c33784dd11f6) (w 0xd8c1b08409081e 0x13ec13c80210126 0xd5c0d788e10a62 0xee41df83c50ca6)))) (q (q (q (w 0x12e22086550186 0x12c2b785d90505 0x14c427d83570ca6 0xee41df81af11c2) (w 0xaea025c0c3078a 0x139c26385810f62 0xa0e3f285310b3e 0xae410bc409042d)) (q (w 0x1f9414188750f62 0x84049804b0302 0x19c429884fb04f2 0x11c42358473100e) (w 0x6bc47083570ca6 0x30c1dc83bf078a 0x85a025c4410caa 0x9e401087b10126))) (q (q (w 0x19541ab8653100e 0x1f9429884fb0882 0xee41df81af11c2 0x6be18380c3078a) (w 0x2ec39488610cdd 0x30c1b183610812 0x151c27a866e8177 0xefc2b180bb0ad2)) (q (w 0xd841b1820f0042 0x40c35840bb8186 0x22e40d780bb026a 0x14c42208655060e) (w 0x30c1e283b9077e 0x259a05dc0db10ea 0x110c2c480bb13f6 0xd842c686570096))))) (q (q (q (q (w 0x30c1dc83bf078a 0x163441486568097 0x12e32c804b0912 0x12c05dc5af0d39) (w 0x10f416384488097 0x83e23782ec835f 0x1712079c0f302cd 0x8bc3a1416781ba)) (q (w 0x1f44f2421789ba 0x14441c1837484f3 0xa2e24684ce8507 0x5a0d5c27d0355) (w 0x2452176c49d092a 0x8e41a14383892e 0x31414243a5847e 0x8942e68609020e))) (q (q (w 0xd0c19e824d0c06 0x132c1f38418818b 0x12bc22a4419899e 0x83e07a820e8877) (w 0x1a72220c4991055 0x44422b44558102 0x18a41c0801688e3 0xedc1fb8282895f)) (q (w 0x25521a5ca170696 0x44434e43f781e2 0xffc41e41118236 0x214a1ffc08d083e) (w 0x1c1a27ac62d121e 0x266426b44ff8b12 0x16be2a285a88ad3 0x171a0fcc1f90629)))) (q (q (q (w 0x127c3a445c784fe 0x1ac627f87168c53 0xc5418c855907b9 0x170c148831487bb) (w 0x1b4e193818f0b87 0x11962da847508c9 0x110a088c8db0221 0x63c0b943998732)) (q (w 0xac09d46dd8252 0x552015c06f017e 0x102436c40bf87f2 0x19f4298828082ab) (w 0x10242c684350e1a 0x12e425d86648503 0x1424130850287f3 0x9862ae855f070e))) (q (q (w 0x22ea281c4610fc5 0x2640fa455d8536 0x22ea372c0890abf 0x2841f046138c26) (w 0x78444a471386da 0x15562aa85ac8e2f 0xbcc2cf88b70b51 0x604394c5ad0b46)) (q (w 0x1d0e09182d28e73 0x1d3611088d31359 0x231406c8485095d 0xda435b811108e2) (w 0x1f4a088c45d0886 0x12ba093c12708ba 0x26e442a8483093a 0x23434e80e90222)))))) (q (q (q (q (q (w 0x44622f86b7024e 0x1f6a238c7df0fb1 0x44622f81170222 0x120e09380ff13ad) (w 0x1992242c49d07f1 0x54c4544665892e 0x12143e583f882a7 0x8bc2d543f98e92)) (q (w 0x1ce639c84ca890b 0x234c2f283090649 0x18642d685a904ae 0x16dc1c146198c66) (w 0xfe624183f88707 0x322241c495122d 0xc5441147498156 0xfe2147c28f0536))) (q (q (w 0x124433243f988ba 0xdc449585e28ccb 0x59e06f81668f2f 0x14023d8c42b04f1) (w 0x1406105856b03c2 0x53416a825f02dd 0x234c12b80628f6f 0x12ac35c85ad0aaa)) (q (w 0xa6014836680c7 0x12f2331c04b0cc5 0x30c371438d871a 0x3ac07e86628187) (w 0xfe01f83e0897b 0x159c1f7847d0ffd 0xcec2d685ab049e 0x168c49483d71196)))) (q (q (q (w 0x125c0f6424f860e 0x20e43bb433b8922 0x1cd4239818b027e 0x14c449486e68dc7) (w 0xdbc39ac6f50b22 0x1a4c37a436f8dfa 0xe8c1d384090a12 0x11cc37e87e706de)) (q (w 0x6cc41386f286df 0x2714040836f0a1a 0x1b8c2f186f10716 0xcf20d9c6950dde) (w 0x1f421b7c1fb1306 0x204239836f02f6 0xe2e18387dc86df 0xdbe239808106de))) (q (q (w 0x4fc4b1808d0041 0x1a4e23980f51072 0xe2c41c808d0d39 0x198a1c5c473060e) (w 0xd8c33983610786 0x1a4c09f8183011a 0x5ec23980f51072 0xf0e4cc88da811b)) (q (w 0x1dde1b484290755 0x21223e8c1151071 0xe2c04687d10786 0x3ec08a859106de) (w 0x1a4a046c333025a 0xdbc04680b90326 0x1b8a046c1150b22 0x2342ee81b303f6))))) (q (q (q (q (w 0x22aa046c12d022a 0x95c2d440b985e6 0x125c38d41b38b5a 0x5340ba436f8922) (w 0xf0e08a89e08717 0x215a2eec28f0199 0xb842914693896a 0x5a60cd81688a47)) (q (w 0x1b720cdc1950785 0x149405c43c38656 0x1b7629388cc8173 0xa0a058c18d0161) (w 0xfd405f4283876e 0x6960d2828e817f 0x1f2a147c8ef0c31 0xb7c10c461981da))) (q (q (w 0xfc27646e38546 0x62c269403f8a7e 0x12c4446471b88ee 0xc2413b47d18926) (w 0x101e210840684ef 0x16123e9c0170cc5 0x1552271c4e30a5a 0x14b633683b50956)) (q (w 0x168a336c3631265 0x15041f047d988fa 0x2743d840a38146 0x134c21085ba8f63) (w 0xf9c2d444218d36 0x95c27c43e787d2 0x12c4115469b84a2 0x1f6e24c89488457)))) (q (q (q (w 0x752243c14f090d 0x76410f41d5811e 0x7160e285d083b3 0x1f7609a89f50275) (w 0x9c613883090685 0x12841da88a10515 0x1c1a145c30d094a 0xf7c2a1430d87f2)) (q (w 0x1a443834247848e 0x14ec0eb85a087bf 0x129c245872883af 0x1ca625381b2894b) (w 0x1f8e26e86c90909 0x1c2433e84131339 0x1fb62c6870c8fcf 0x17423f9c267125e))) (q (q (w 0x22844d387dd004a 0x1ce433b856f098e 0x152c25284a70a6e 0x1b9c38387f30a9a) (w 0x1c4417887e70542 0x99c38483330e06 0x9400842a18d2e 0x203c4a08107020a)) (q (w 0x18ec14d86e70cfa 0x1c0c35b86970542 0x1f52150c2670e12 0x6444d842f18bfe) (w 0x179424587070e16 0x216c24484090372 0x1e444388290d56 0x1c442c985bb101a)))))))))) (q (q (q (w 0xccc29885630e06 0x4ea03cc6b104fa 0x131e0e482030022 0x193c3ee86270051) (w 0x112231dc9a70e0a 0x1e042bf84c709e2 0x269c31c863b09ca 0xeb41f283f90e12)) (q (w 0xeb638385310e06 0xed40dc84c70add 0x1c4431c81af0ba2 0x269c0e485310e06) (w 0x183c0dc856e87cb 0x19dc09c82c70406 0xdfc35e862b020a 0x1c0c38889a707ca))) (q (w 0x80e0e483ad0a62 0x18e433b82c712e1 0x167c3c088fd0c76 0x1c441d689a70406) (w 0xfe438485310e06 0x2038e0e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150170650171030010138756093460486),(4,548888),(6,761196308224704647),(7,8412530502476195242009),(8,2435204416456364179460),(11,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(18,26391030702085),(20,178125984538633),(21,2951623180726640427013),(24,8301732974134400450693),(26,391835709247488007),(27,846777897163235461),(29,1044953874766020741),(30,990895282853200005),(31,596756318056230483889422237864),(32,319781964573900807),(33,7969952812678377578646),(34,108312969494662),(37,80273342496881),(39,4362559520),(40,391858250309730311),(42,12752191651),(44,647239),(45,5839142991),(46,274853822140296724579724247084),(49,277330609097690635687363584044),(50,1080990918658826375),(58,17614360175953655691944139750933315588),(60,6641336828823031152681),(66,436884902143926289),(70,127007888449601),(75,222108194734179),(81,8892321549808993599661),(84,1216014784571498502),(86,6494042131851214160008),(88,999893686149103761),(91,6778486829),(92,4021678473083544305710),(93,80273342496820),(94,5476443726140886613743508215889926),(95,995410430507073686),(97,1966243),(98,10231693519241073688409300636408952537001656205316),(106,12953493654),(107,10847144905045612494854),(112,1747409850968719364),(113,14905446628855973748768),(115,1013431426019229760),(119,15503335559),(121,8301863595016805597320),(124,8855396506223854534768),(125,12886237208),(132,1841985443277717510),(136,968391029953863732),(140,16711843993),(147,14430150791),(161,218259904036963),(163,8301994206005149507717),(168,999920077381402771),(169,118210050556051),(170,114905475416151),(179,14499438108649850052614),(180,1013423728363749521),(182,14429986982),(188,963862685744357416),(205,118760209064072),(210,8117436684477937098892),(213,508942496181952553),(215,59379735519302),(216,224307217989731),(217,770095),(218,9445818439364506828960),(219,72846303995934488589508700),(220,6778658893),(225,6789163015433339715717),(226,123615100264526885496700934),(231,10773132750418941878276),(232,10773348923201055662084),(234,8560118009301302583429),(235,6778798125),(236,70126146975193350909526149),(237,101167217877125),(238,810742502202318980),(239,53881908641811),(243,32038674249289998237229062),(244,1324114368627269638),(246,981897982156013608),(247,1121523314164293729),(250,932333093527847048),(252,71939609532131133451681937),(254,1035923583082487942),(256,9445746394417000456352),(257,445692570060731695427037167641),(263,123709353918617),(264,7382507579),(266,1013430876867526816),(267,463926291318824992),(269,2150170653798176453410861072367660),(273,490947890223923237),(274,1769972931565568044),(276,53331481591825),(277,9445746396066469290144),(278,16107003984),(279,56631426015279),(280,102266259734690),(282,8892262985418631422092),(289,77380144857964065150599372),(290,1581209),(291,15906668685),(293,277330607695589446404731625488),(295,459403450238091317),(298,106115691282594),(300,9445602261634188050582),(302,1121512863031631925),(303,113260906021007),(304,1080995317578129614),(305,131401304367238),(308,35737282355232),(312,35737148137504),(315,35737148006417),(316,936836693155217543),(320,68009936607649577096978484),(321,75264155693712196463362255),(325,123314603042287726832926752),(327,3468393252709913346109),(329,8892168410377017901201),(333,869296994543485073),(336,529896674126564250754455707700),(340,283753167957860360),(341,633893310382543030434692341793),(342,12348547095),(345,22542538678277),(355,7248535643),(372,77378373754333815016538272),(374,121510330744965),(376,32039854985043497856811012),(378,1116968032187777040),(380,6510207008),(381,12752224443),(386,14905446628856040955950),(390,14429880372),(391,869298644079460514),(392,1153027619828285585),(393,103915996954786),(394,106115557081250),(395,106115020226720),(398,12885778485),(403,1153027619828400290),(406,1013431976714739857),(412,14430027871),(413,8302030245798761267240),(415,8486371573100229017768),(421,616566683673625961724223586502),(425,2150185501824687082370019671310342),(426,463926291520200745),(427,80273342496835),(428,32040297616812779986280454),(429,262474421489161483201370275844),(430,1777731),(431,9445746394417134698689),(432,887298196832829572),(433,896305396087570564),(435,178125984538628),(439,9150598491986426708088),(442,70126110225840185393381574),(446,1468220762757849094),(447,1468229558850871302),(449,72846082639509208333557920),(453,999903583431557262),(454,127558852731015),(455,463926292795170823),(456,16106971203),(457,1787965337157812228),(458,3959857188),(459,1842007436194955310),(460,8117540287063730061449),(462,6913007695),(466,59927746158624),(471,1513271053555212304),(474,15053020595190753755202),(476,923326993851793540),(478,6778527789),(479,932334193106534532),(481,122060220670106),(482,986377388634980484),(483,62129588150313),(484,119860593524899),(486,15503909077),(487,7584202829),(492,1076480171736342663),(494,5192893615759984142160374250471586),(495,1085491218207899700),(499,663631),(502,14610298719827592028177),(504,4058707082415199346758),(505,58337681405932864185581713),(507,972865490711134341),(508,118211795648564),(509,436884902144024601),(510,1080991469421314214),(511,7969925792727800356997),(515,72846562295392469364818062),(518,436900846203306001),(524,101553901355201108105232400),(528,614086269754247218647254171808),(529,77379554490089513927573649),(535,7121289990347640266801),(536,8892253978219376681096),(541,1013430327178879126),(544,1013431976244936864),(552,14497276111),(554,6641516997551970091060),(556,14899929286),(557,277331515939669825596911108140),(562,136904701649089),(568,972861642218995764),(572,14228316292),(576,423388948615323674),(577,986405427121127564),(578,60480052543535),(579,15101313243),(594,3911146642823897940020),(599,981902929958592674),(601,1153045214095073440),(606,131953543258246),(616,3910998008641085620268),(623,463893304023654407),(624,15089828501747556081668),(625,252569994480491213132006965298),(629,8214613602077204696530230297436181),(630,132506520756388),(632,62128782958640),(633,12027772588649064611918),(634,98833855195094785251180610),(637,7248240693),(638,9445602261634255175840),(639,16711581748),(640,70126220442376680688132104),(641,123709488152726),(643,1335320),(656,490917101146767368),(657,140750441906329),(661,7305658333200229924999),(662,1010192925890988672556984795202),(665,828750302635278469),(667,34156176199688194714189870),(670,13429734148748914294828),(673,130307430383788),(676,508963389520404559),(682,1648379043114631246),(686,62871263900931770843013253),(687,932333093527814277),(688,131407076188334),(692,9445746397715199426620),(701,8191138089631076319382),(702,9445818463007429894320),(715,66498890031566697129222185),(722,50581092057133),(727,1957982),(734,7969862722541807911060),(736,1463706163987136516),(737,77380144655275690216931488),(738,1769950938648330244),(739,508929300431577105),(740,91820294217736),(741,1751958533056086060),(742,1823994134176776196),(743,7181475876),(744,1842008532686258180),(745,990909028627644563),(746,1745043),(747,3252489),(748,6778396717),(749,3318031),(750,544756488549360165234882478216),(751,136898996650116),(752,3252503),(753,127008023158934),(754,262470492037476332793191841836),(755,1116972980930379896),(757,3318049),(759,3252517),(761,3186983),(763,3252519),(764,3285287),(766,1787960941393371154),(767,14352044320389790793794),(768,1783483730447679532),(769,1819512527466643500),(770,1842030525603495980),(773,454889953395154949),(774,876636),(775,14499618272979467206722),(776,262470492332655769768214151186),(777,981881486528618629),(780,990910679573176467),(781,1085473625552068770),(782,1085491218207932578),(783,981899629007347752),(784,3252549),(785,436900847075663889),(786,3318085),(788,14497275999),(790,3252551),(791,3318087),(793,14942340130748496445506),(794,14966202471),(795,14610298737421724516418),(796,47833453633555),(797,215424538972176788076227665938),(798,35737349513248),(799,262472305868950137102397882384),(802,3318097),(804,3219821),(805,3318109),(806,32040076413534073967444034),(807,2804215865172004241414),(809,80273342496875),(810,756685010740740136),(811,1026900988382969956),(812,116558031536260),(814,864771401797632064),(817,131951194325124),(818,8302030245798761365556),(820,963850593599782998),(822,65289927088808932613865604),(823,1035908187637710950),(824,684627416702812184),(825,1008886589873487968),(827,51682885181459),(828,486444288650321940),(831,10805051408),(832,12953395335),(837,104465954029703),(840,132506252386497),(841,15101255893),(845,56629546967087),(846,810728206269186100),(853,508966136890007593),(858,12953395350),(860,7382720599),(863,454900949786730537),(864,7248552027),(865,262472003526792244406432153644),(866,4132530091355212881964),(868,33551491928950896100589612),(869,125903880372356),(870,2150098844208105591415721020260358),(871,508962286787174420),(872,385063),(873,1153054008711512226),(874,2048766033420227578026672261546020),(875,118210453332121),(876,53332488675408),(877,2150168177918171692144604718940204),(878,33854018585804027250196524),(879,32038895677780574549164076),(880,277330607695589446404865884176),(881,8892375584755768672420),(882,113810192081029),(886,2150098844208105591415719610859524),(893,131952200777792),(905,1062970472298815621),(907,91816133959750),(909,1013431976714698905),(916,6510272559),(920,117662039179350),(922,8412674656698746019880),(926,130857387729111),(928,1080990366486618164),(929,118209849376915),(930,1013411081966788743),(931,756688860172288040),(932,7674638256168252833927),(934,13429734143800709316667),(936,968383332164452484),(942,56631627382820),(949,9445818463006959730857),(955,8892375597403105501320),(959,8412201745201760739369),(960,62129185521700),(963,12819202210),(967,123155436830816),(969,7583809583),(971,1040449725718372514),(972,112163407962244),(973,53332622811168),(974,7584145470),(975,1013432525396541492),(976,51682885394454),(977,846776246486589580),(978,116558501437572),(979,123709488226454),(980,60480052568134),(981,14563876984),(982,127558852304982),(983,1116981226327769152),(984,112710680453255),(985,14563876960),(986,119307280056406),(987,7600914345112611504272),(988,119309897769024),(989,101709120864280),(990,8855482117500077154470),(991,127558852731046),(992,127008090284182),(993,122060287959175),(994,855768601864618126),(995,136905372737720),(996,127006345076886),(997,990910679573176468),(998,954851641957023808),(999,12349259839),(1000,140752589643984),(1001,8855419053362740609158),(1003,508942496047636512),(1004,6376087612),(1005,123709555384453),(1006,123615875086324776118198292),(1007,10268876852),(1008,117111747281049),(1009,255046176790489849143056785452),(1010,7583735853),(1012,84122774044758),(1013,12349366422),(1014,117110068772916),(1015,454896551270359060),(1016,118761551667348),(1018,1941564),(1019,454896551270432809),(1020,972878685320454277),(1021,67707742001203571661652110),(1022,53332153090118),(1023,2271904730338006202848682145497134),(1024,2150158270771006118243477641109550),(1025,2028404386586195586886435954900998),(1026,454892702644117542),(1027,1008926177124515936),(1028,486444289657053225),(1029,35737685065760),(1030,7583834157),(1031,436871705521209361),(1032,490925348289396781),(1033,1819516378978721845),(1034,7674638263316085088398),(1035,83015275585544),(1036,72845455256526777146785932),(1037,6174548021),(1038,508960090515251217),(1039,262470492037476332790507159556),(1040,6174646341),(1042,4362567727),(1043,1044962118283829335),(1044,7584129116),(1046,53332488675360),(1047,121502545141792),(1050,238708374114467845),(1051,10067542163),(1053,1040437078246555688),(1055,990912327162527892),(1058,999887088206897294),(1059,1843415),(1061,7584071727),(1062,1819512527936544812),(1063,495452589698260999),(1064,8892267488468502978696),(1065,7584145502),(1066,118761685827731),(1068,122060287959187),(1070,99517547618454),(1071,7584145475),(1075,722987208043732522256977526788),(1078,77380144799408473029337248),(1079,9445746394416664912032),(1080,9445746396066469306528),(1081,136904835760240),(1082,7584129084),(1083,12349390871),(1084,7969822190145161576581),(1086,1013428675763445908),(1087,6174679117),(1088,127006345199791),(1089,136349576364152),(1090,131956832108655),(1091,7584186447),(1092,101165137207431),(1093,6510305342),(1095,936845490254913671),(1096,119687567288493311217205314),(1097,72846082459336082153635976),(1099,119860996194508),(1100,1071978770998018193),(1101,8892371098751481217159),(1102,6494006103054195196039),(1103,106115221471385),(1105,954862636805177476),(1106,7584178224),(1107,12349440150),(1110,2271899778577775274351287710793772),(1112,117108927635517),(1113,14429987000),(1114,14429986997),(1116,981897982156210240),(1117,936845490254913669),(1119,1117016417478754424),(1120,869298094323663008),(1121,1031445275242340500),(1122,122060220833942),(1123,62129185767492),(1124,15301746755),(1127,1117016417612955768),(1128,14497276039),(1129,6308732987),(1130,972895730905170070),(1131,6789217066326187851929),(1132,9150521906049252991096),(1133,120960574496901),(1134,1117010915222388856),(1135,401455),(1137,9445818439365111021713),(1138,2150175607069896720337864199553028),(1139,277330608654923736974124138512),(1140,127008492937429),(1141,6510272574),(1142,7584186415),(1143,876638),(1144,123709890871443),(1145,59380540940324),(1146,2150158273491163044391430960373764),(1147,9445746397715736731808),(1148,463924644199129120),(1149,59380540940356),(1150,55531578957860),(1151,1751951388109856789),(1152,9150598490336890830968),(1153,6308765755),(1154,1117025213370474616),(1155,831929559901816493596499083329),(1156,8892375587506359509128),(1157,7674638256168252850309),(1158,14942340134597927993410),(1159,14610298741271156064322),(1160,132506654990502),(1161,91812442480648),(1164,16039813207),(1165,1080983771162443888),(1166,1044953874564259973),(1167,8892267488468502978700),(1168,15503655087),(1171,1013430876934627488),(1172,7248289845),(1173,968382232652865668),(1174,1153045214162182304),(1175,62129789771824),(1176,122060287959193),(1177,118761685827737),(1178,1117019159479066718),(1179,7969822190145161560199),(1180,436884899660742676),(1181,1121527164670107745),(1182,94569141387414),(1183,92369111253032),(1184,436871705521192977),(1185,53332421566496),(1186,62129185497141),(1187,75263934305763913476087968),(1188,120960776315013),(1189,7248584771),(1190,16175128783),(1191,6510272579),(1192,10268876934),(1193,68010194893606654997430422),(1195,55529833930793),(1196,8892199942722308939938),(1197,6789122479188201341063),(1198,10847149439983603220486),(1199,14647165178680061501444),(1200,118761685901462),(1202,1116976830026424440),(1204,8892344075504718577857),(1205,972878685320454279),(1206,140750441799833),(1207,505137873562217585139392815236),(1208,32040297760945562395926534),(1209,12953518243),(1210,1031448024491663508),(1211,391830761445163027),(1212,1013431976714764496),(1213,1013431976446263501),(1214,1013432525530955909),(1215,7969822190145161576595),(1216,7969961814927749595272),(1218,614084758006532751171349807224),(1219,120411020517526),(1220,1080985420899663984),(1221,8892375602351109079176),(1222,6174449709),(1223,8302007711854148894868),(1224,31133308248328310979305516),(1225,6789122479188201341073),(1226,2150185501824687095884667313881094),(1227,436899747228819481),(1228,1810492),(1231,1153045214430691536),(1232,972878685320454280),(1234,3468379737510098706453),(1235,391835709717291015),(1236,62129319977047),(1237,7382769751),(1239,29140413947945),(1241,9445818456959310536864),(1242,436884902009765913),(1243,1153058409375523000),(1245,15503909017),(1248,14905446628855973773344),(1249,10847144908894574551076),(1251,88859811116179601865359365),(1252,8117526762517664243845),(1253,123159597318240),(1254,117108189724696),(1255,50583642497050),(1257,32989308690452),(1258,1040422779696635926),(1260,1085494515131490391),(1261,12953518246),(1262,51683154124822),(1263,6107619350),(1265,8265100695865148883040),(1266,7674566190327542120583),(1267,436884902009708561),(1268,3726584609449915523078),(1269,15089733919008555704326),(1270,887268506998317097),(1271,9445818456959042052256),(1272,8191250689517230932103),(1273,7674638260566366494760),(1275,238713322386694149),(1276,262474119405294048980687765580),(1277,120960574849177),(1278,62129319927895),(1279,59380405968901),(1280,6912745519),(1281,1013402285940146216),(1282,15503704199),(1283,391842306787057683),(1284,463922444504342535),(1285,1324119320187691014),(1287,15101313239),(1288,74960485221614209822032022),(1289,876630),(1290,16711868609),(1292,8302021240249244057760),(1294,262472003526792244406902038574),(1295,8892109854234201129096),(1296,123314344747336098625716290),(1297,2150175604651270268313517980745753),(1299,32947139726638968994381890)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690513,get4 s2690513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174c4e480ef0cc5 0x167c244887505fa 0x19f4298870f0ac6 0x1c1c101817b02fe) (w 0x82c2fd8a0a875b 0x112c02981310b9a 0x20a4326847f035e 0x24bc2b781b907d2)) (q (w 0x14c438187110c16 0xfe43848677075a 0x1b7a0d7c7070406 0x9b413a887511a6) (w 0x1a5c03c8711035e 0x1c1c21a844080f3 0x9fc33e849f0e16 0x1a5c1d6820302f6))) (q (q (w 0x193441441af80f2 0x15bc27881b90407 0xeb403c82c7035e 0x14c438187110d2e) (w 0x6be1b9844280f3 0xb543db81f70461 0xa4a0dcc1250f0e 0x6444374275853e)) (q (w 0xdce1d285a08527 0x1e6c511848b051e 0x13c39482f90996 0x16821d2c4a70302) (w 0x26ac14785550aca 0x19ac246848b094e 0x1c4426682f90c66 0x122c25384ef0e06)))) (q (q (q (w 0xeb625384cb091a 0x2e62cf80b90b45 0x4c40f482050dcd 0x113c02386810bf2) (w 0x1a7411b823b0c2e 0x272436f832500b2 0x1c4417e82f3051e 0x16b40bd87010e06)) (q (w 0x7a410242378baa 0x8942fc823d0472 0x7a619286150c2e 0x35a102c20b0dcd) (w 0x17142f9853d0392 0x8ee30486070c92 0x8140f0850d104d 0x7a4110823b050e))) (q (q (w 0x113c38a81070262 0x26ac33b80590a96 0x123438382370b42 0x16b405c84890916) (w 0x129c0bf867d0e52 0x1c0c1d283ad09de 0xd42098c6e70e22 0x158c15085b903f2)) (q (w 0x12fc22284ff0d6e 0x7a64d585450656 0x1c543ff89d90261 0x2e4245848d03d2) (w 0x19f44d587290b5a 0x1c041d6817b02fe 0x1c0c38884a7074a 0x26ca05cc12d09de))))) (q (q (q (q (w 0x2844098c5b7033a 0x1f2418f84ff025a 0x16418f844f0206 0xf8c33284ad0b5a) (w 0x4c438341e98e0e 0x20620fcc70b0e2a 0xef436242058136 0x1634269870d093e)) (q (w 0x1c54219846b0322 0x1c1c27781f90e02 0x1264385871503d2 0x1fb20f4c70b0e0e) (w 0x1e627786e700f2 0x1c1c03c846b00c9 0x2e40f485630e16 0x175434e4065825a))) (q (q (w 0x11ac24c894900ca 0x19605c870b0e0e 0x19403cc30d0e11 0x2e619c85a880cb) (w 0xb3407481fb0d39 0x454195887d10f2 0x1c020f4c2e108de 0x65c0f4808d811a)) (q (w 0x1c1c38580650d2e 0x129c3e785ac83d3 0x1c1c08881e90e12 0x454032869705c2) (w 0x1c1c04680650d2e 0x135a032c0650d2e 0x1c1c24c81910502 0x16ec38a870f0c6a)))) (q (q (q (w 0x26aa046c33309fe 0x23438541118e82 0x1c1c1fc87090222 0x7a60c88440811b) (w 0x6e20fcc5ad093e 0x1e7c1b487b10146 0x252422089530d3a 0xc7c24c85d50322)) (q (w 0x1adc235843303f2 0x236032808d0e0e 0x11cc23883f708a9 0x6e62ea818b0e0e) (w 0x1c4438183a50d2e 0x7e638383f90e12 0x2360fc808d0e15 0x1a740fcc46b0fb5))) (q (q (w 0x2343838125023e 0xe9408a869683f7 0x1c2404681fb0e16 0x1c1c381871107f2) (w 0x6e60dc8706811b 0x7ee246887f0991 0x8de046818f0e01 0x223a0dcc1150371)) (q (w 0x1fb211dc2a7086e 0x250431d802f0eba 0x1b9c11d867d02fe 0x1c0c011869d0d02) (w 0x23438080650e1e 0x1a5c38385d5091a 0xe741da42818372 0x282433b82810ba2)))))) (q (q (q (q (q (w 0x19438787030e22 0x1a5c245848d046e 0xa3a0dcc4a70372 0xf9c0fd85a3094a) (w 0x132404687030e22 0x1c5403c81b9094e 0x19408880788373 0x76203cc1b90ac6)) (q (w 0xf7c3804111811e 0x1e603c870b011a 0x1d0435c83cf05e1 0x231c47985490066) (w 0xc3438487030e22 0x14c4032870f09ba 0x1c54383858d0e1a 0x5341f9403380f2))) (q (q (w 0xf4c410406582ba 0x46159801080f3 0x1e00389710c71 0x23618a81a50159) (w 0xe9a0dcc495107d 0x16c4fc41d98f2e 0x4343314237894e 0xa1e2c580328503)) (q (w 0xa8607f80ed0cc5 0x13f2159c5890ebd 0x25cc2d985c30b66 0xf72178c2b305c6) (w 0x104429e430d868a 0x172c33085e9030a 0x63c17841858c0a 0xce6258848685e3)))) (q (q (q (w 0x110a090c1211189 0xe96244859d13da 0x1d7a1d6c4970f95 0x26244a443dd8b22) (w 0x3e42de43df8cc6 0x1d7c07cc47312d6 0xba21f2c195022a 0xcac06185b904b2)) (q (w 0x2b212cc3330df6 0x26403283150692 0x1032032c3110112 0x17441c983b51122) (w 0x4d409c80dd00d2 0x1a340bf82291286 0xcc3af80ff00ca 0x1d2c3c680c307ba))) (q (q (w 0x1bec01186ad0656 0x49408f876d0cc6 0xf9412c81030252 0xf7a032c7790666) (w 0x117446889610baa 0x1a63b681290ebe 0x1b844e482490629 0x81c03985d90d1a)) (q (w 0x71c0f083950412 0xccc2c6878305aa 0x2b637e878d0186 0x1ec40b7814f1235) (w 0x167440442598156 0x22443c184cb13d2 0x20d432783930b1a 0x1cc1148941019e))))) (q (q (q (q (w 0x964346817f101e 0x1bf43a5878d008e 0x2b433142e98ebe 0xb7c0c7832b05d2) (w 0x1ab401989890baa 0xb8416b80690ebe 0x2b6178877900ca 0x272404480990119)) (q (w 0x49440786630d1a 0x2b42ea80c30206 0xb7c37e818f1312 0x194170875f0d5a) (w 0x25ba046c2f10ef2 0x30c2dc83510482 0x122c24040ad876e 0x13840bb83b5093e))) (q (q (w 0x5fc4078229016a 0x272404f868d0462 0x5240a680ad0046 0x1de43a5878d0186) (w 0x100c0b7409f87c6 0x69444e40ad82e6 0x1a341c2807d0a56 0x36c07f89410cc6)) (q (w 0x1de4061809f02ca 0x8c47a407d815a 0x168c331880f0916 0x3240fb868d03f6) (w 0x127c20083f504ca 0xc541a280b502ee 0x1e34061815905fa 0x1ab416f86fd0e96)))) (q (q (q (w 0xcac05683e305c2 0x132c06788e4813f 0x203c1148941134e 0x157434640b582fe) (w 0x1e340618023016a 0x127c31140b58e96 0x2cc13c81770d1a 0x56c05f80b50cc6)) (q (w 0x53404f807d0912 0x1bf40c7832b015a 0x1d7c35685d505be 0x1a3203ec77905c2) (w 0x49440786630dca 0x1754046807d0206 0x1ab40c780690ebe 0x19416f82e10dfa))) (q (q (w 0xca032c2f10ef2 0x7e43af406985ae 0x23615881de80fb 0xc9403c86c30b59) (w 0x89406b861506aa 0xfb4139826b0bee 0x1e0c0e38395041a 0x96434680730b1a)) (q (w 0x249c3318047024a 0x1e34199832b0baa 0x6a424c80330e96 0x1f41ee875f08d6) (w 0xb5438b8782813f 0x1e242d6831f0b1a 0x21543e0849f06ee 0x2ce230812310b2))))))) (q (q (q (q (q (q (w 0x2cc33184610fb5 0x2ce3af846111a2 0x2d61c381290a05 0x27c059c0b30ed9) (w 0x49408f8662813f 0x27c03e86fd0d6a 0x3e40a3828080fb 0x6b417087450ebe)) (q (w 0x27c03e86ac813f 0xe1c01d406580ca 0x126c00b407d8a1a 0x6a4438886d09b6) (w 0x16bc2bc409f8b6e 0x10cc230809e817f 0x594286830c813f 0x19e447980db0eb2))) (q (q (w 0x16dc3778757038e 0x1c4c01f852f0352 0x10cc16f849b0142 0x187415a836d002a) (w 0xb5c30e403f802a 0xfe00a803f0066 0xfc050c4970261 0x1364496897c807f)) (q (w 0x32621985b7033a 0x1dac0ea81110a85 0x16dc16f82a30a3a 0x186c131838a819f) (w 0xbf42be857311c6 0x12242cf85a30a5e 0x1f4400b84b712d2 0x4c00a84330b6e)))) (q (q (q (w 0x2342e04013833a 0x13741c7807906ce 0x14343ab875906aa 0x1d4c37780130a2e) (w 0xcac0ce81b50066 0x7e4064835d019e 0x54011809f007e 0x15ea009c0650b6e)) (q (w 0xd44148829d08f2 0x25a424485a305fa 0x6741958897096e 0x1b1c21985b70fa2) (w 0xfe00980650d22 0x48c49583630741 0x11841af409f8256 0x215421d84ae8193))) (q (q (w 0x1eb2067c4610246 0x11ac1d640d78a1a 0x49408f83b881f3 0x2fa088c0a10d8e) (w 0x16842b4852f093e 0x10cc2db835105fa 0xa9c3db861a817f 0x1b1c195819d017e)) (q (w 0xfc0508111076e 0x1fd2009c0650026 0x1644019403f85fa 0x12a42a985a88143) (w 0x168411e82c0817f 0xa4419f41118616 0x51e0c783168247 0x51a0a4c0330546))))) (q (q (q (q (w 0xca091c32b0246 0x48c01941598b1e 0xcac4ac81468247 0x48c4908055061e) (w 0xb5c03281490656 0x35401940558066 0x123402e40d5822a 0x1ca426885ac80bb)) (q (w 0xc140714123894e 0x46434f40e384d2 0xaf406e88028233 0x5261658456828f) (w 0x7cc17385130f79 0x19e406d83a482e7 0x212c2f241a58b3e 0x7560238352836b))) (q (q (w 0x1d5a0efc3090c09 0x9064a281f78b12 0x96612084650e45 0x98e29881a510e9) (w 0x90438e846d04b2 0x1bba120c4650b0e 0x5cc12082598b12 0x26642cb4241850e)) (q (w 0x90612082b284cb 0x1caa135c3291101 0xe1c1a5427380ca 0x1c72140c51108ce) (w 0x1624140429d8b12 0x3c01942818b0e 0xb2e195868a801f 0x18843c0807906cd)))) (q (q (q (w 0x37c18583030c02 0x212c08c86cf10ea 0x16240e384a711de 0x1d4c2c382b303ee) (w 0x5cc12c82810b12 0x16243aa4173850e 0x5ce0b9824103ef 0x7da120c489133d)) (q (w 0x206a12cc1730f8e 0x90621980330482 0xa0c12080e7133d 0x11d42c385890866) (w 0x7dc2c581730b62 0x1d4a073c25905c6 0x39c49d85451356 0x9060b9850b0b12))) (q (q (w 0x9040b9850b136d 0x39c0f7814884b3 0x142c12c85990f7e 0x24ea0a4c24102e6) (w 0x234432e803b0ae2 0x142c233838710aa 0x5cc0a485b301ce 0x24ec48c871e8077)) (q (w 0x16cc073850b0076 0x228a01dc1730292 0x269c06241ef81fa 0x31606f80dd0b9a) (w 0x4ec09a804906a5 0xc8c190884d018a 0x1d5c0c083bd07f6 0x1d4c08c875b0e5e)))))) (q (q (q (q (q (w 0x175432a40c5860e 0x1f406b809e8483 0x15c406284450f82 0x16242ca893b0066) (w 0x158c2c3803b0b16 0x5cc0a480e70a16 0x1f625089dc8077 0x27e00b82ed035d)) (q (w 0xe9c28283d90751 0x39e08b88d4818b 0x15e02b80610189 0x124c030c01b0fa5) (w 0x182062c49b11e2 0xc4c0194061803e 0x5ce2a585368293 0x1820d7c4a90991))) (q (q (w 0x20442d04259884e 0x150c2be42818616 0x90c2b0825b044e 0x242a113c43306ea) (w 0x158c178424384ea 0xe0c4f781ec84b7 0xa0e1998a030456 0xace24e845d0c31)) (q (w 0x7b432a814b0159 0x4fc3f883f70102 0xa0a16bc0f508e6 0xb8e2db86ef08d6) (w 0x3262db84330191 0x156c42281530461 0x2bc44c89f3102a 0x1acc0bf867b054e)))) (q (q (q (w 0xe0420e82e30de6 0x39e1c080e682a7 0x234c2cf853b0245 0x1ca446981850b46) (w 0x167c11f86d90996 0x1d1c16b41858b46 0xc7c0c2848911b6 0x39c37881790b5a)) (q (w 0x4b43778473032a 0x1bcc2b183330df2 0xe520c2c3c105c6 0x174402a874d039a) (w 0x185432d8a09064a 0x183c2ff83b50ffe 0x19dc19986f90dd6 0x26ac25381fb0b5a))) (q (q (w 0xbdc09141958e52 0x122c4e7898d0b46 0xccc37c8195094a 0x1bdc47486ee8247) (w 0x128c45685e50fc6 0x54c26784cb07a2 0x1be43758303031e 0xf8c09186f10976)) (q (w 0x168c2cf823f0ac6 0xb8c37981850d2a 0x19520a9c56300aa 0x117409089490f86) (w 0x48c37884bb0dde 0x1bcc1f181850d2a 0x54c244856305c6 0x7ec46985e48243))))) (q (q (q (q (w 0x1bac37881790e52 0x167c2d1823f0df2 0x1b2418180a082a7 0x23a437b84dd09e6) (w 0x183c315828f093e 0x158c37c86eb115a 0x6163778445047e 0x14e40cac58d0de9)) (q (w 0x168c3778153030a 0x54e17186f30b3e 0xebc0bf87e10d29 0x95c1b482250c82) (w 0x16a426584c911a6 0x11ec251888b03da 0x1bbc09085630df2 0x1bcc2cf85a3047e))) (q (q (w 0xf9c0d7418585c6 0xb8c379818502a6 0x19ec15389f282a7 0xda44fd869502fe) (w 0x1bbc17186f30852 0x5fc11d867a830b 0x3d407f86950caa 0x174c0c281ed0372)) (q (w 0x1bbc09082e30de6 0x1d1c02141af831e 0x5fc34a847311b6 0x15dc1a384370cf6) (w 0x1684148852f0aea 0x14340d782fd062a 0xbe42d486f70a8a 0x1bbc35984a9073a)))) (q (q (q (w 0xb8c37981530912 0x53c06c86548087 0xda409f81ed0102 0x236c4fd80f50e8e) (w 0x3b406c41af88e6 0x120c18c80a481b3 0x2961dd818f0372 0x1bc27088d10de1)) (q (w 0x29406d813b026a 0x195411d867b02fe 0x10c1da814f01b2 0x1be424686eb0916) (w 0x1bcc0c781af0d2a 0x1bbc0a9848905c6 0xe243fd40a58242 0x4ec03383a300be))) (q (q (w 0x61432a80db04aa 0xda430c87f10146 0x1acc05281ed0852 0xb8c0c781af0d2a) (w 0x48437781530912 0x48c378405f927e 0x11744a4805e814b 0x10c0d78695014a)) (q (w 0x158c0a98489031e 0x1bbc09082e30de6 0x7b424a81ae8087 0x11cc07a87f10342) (w 0xc7c08a82d680bf 0xf0407381790b5a 0x17e23981a100be 0xf3437b862910a5)))))))) (q (q (q (q (q (q (q (w 0xbb2052c0430dfa 0x195404489490abe 0x1bdc33f85d501de 0x5e440e88530cf6) (w 0x10c37e8333014a 0xbb2052c05f0d2a 0x187c2ee80c7015e 0x22407f80990906)) (q (w 0x19fc2ea80ef0caa 0x2074429867b0dee 0x1a54052845d02f2 0x1bf419986b300be) (w 0x7e4379405f8086 0x281412040a580be 0x652052c0a50656 0x12b425583cf0406))) (q (q (w 0x29437b88530a8e 0x10c37e86f90dd6 0xacc067404380be 0x1bc446887db0caa) (w 0x1bcc23586b30086 0xdcc426404380be 0x193c017878080bf 0x1c1c989ff0276)) (q (w 0x65429886c10c6e 0x604207840b0dde 0x1e27786f90dd6 0xca052c5310329) (w 0x1ba418380cf8202 0x39e24584ca81b3 0x4062a688df0ad9 0xc0c1578875028d)))) (q (q (q (w 0xc6c01941218fca 0x51e0e980328247 0xca0a9c1db0065 0xb14019418585ba) (w 0x76e3d1803283a7 0xca101c7990065 0x3ac01940fd81fa 0x3de07b803281d7)) (q (w 0xca120c2c30065 0xb6c019425785b2 0xace15a82ee8523 0xca0eec2b503b9) (w 0x22d40194037806e 0xb0e4608032856b 0xca162c85d0065 0x3cc01942d791ae))) (q (q (w 0xb6625e803281e7 0x382019c1ef0065 0x1d62068c8ff01a2 0x7be3b080e18076) (w 0x1fa433480e50b79 0x6b60d687f90e8a 0xb6e04e836b07c1 0x6b617087b50359)) (q (w 0xb76092811f0cd1 0xb1c17988df1001 0x16ac2d088870ad6 0x1d8a163c3cf0b52) (w 0x106c12c41ad835a 0xb8e04480c684b3 0x22fc438890109b5 0x77a174c4b308c2))))) (q (q (q (q (w 0xa4416841df8602 0x252407683b885df 0x81c11c85a085e3 0x22e2179c1c10616) (w 0x1cf217bc4970922 0x704290426184c2 0x11a408d813e8383 0x1fe43f4411b8102)) (q (w 0xc3e1838264860b 0x1792188c3d70a79 0x71c188431385f2 0xc46110839509f6) (w 0xeac1d0808106c5 0xc6606d8110862f 0x27aa18dc1fb051d 0xa2e14587dd134e))) (q (q (w 0x1932194c0710275 0x1be44c88239136a 0x168c2d083d70dd6 0x1bba19fc5a90a9e) (w 0x1bf4379843303d2 0x16b43ce849f094e 0x10540be802a83d3 0x7b43d883cb0cf6)) (q (w 0x175450c89530caa 0x8c49f81910932 0x1bf4379843308d6 0xac02e89968057) (w 0x176c32285cd0152 0x163437a83bd109a 0x151c2d386770dde 0xdec1bc86eb0df2)))) (q (q (q (w 0xae0f48321063e 0x644054c4330881 0x1bcc37785a9093e 0x14dc16343459356) (w 0x1ae425683450dfa 0xc8c37586f90b52 0x79c27b43458642 0x15fc21e833f0612)) (q (w 0x169c0158a090892 0x1be41918321068a 0x17c19e402b83d2 0x12dc0c8842080bf) (w 0x79e2c984990086 0x33a0f4c5b70505 0x195406d80d903aa 0x16343ed80f90dea))) (q (q (w 0x25ec24f81b30baa 0x1bac37c81ed085a 0x7560f486e903ce 0x6440ea84b10151) (w 0xcec4ba87348153 0x16820eac0430dd2 0x1bf40ea80d9014a 0x11ac02181e70152)) (q (w 0x2a61cb852c814b 0x122c2f2880d0ffd 0x1ba44cb802b1206 0x1bac37c80590086) (w 0x129c0fd87291356 0x1ffa06cc0a50de6 0xbe426686f7000e 0x1bac37c81810056)))))) (q (q (q (q (q (w 0x129c0fd87291356 0xae02186e8800f 0x113c21e8107000e 0x1bcc25380d90ffa) (w 0x230c37a4007814a 0x1a5437c86db077a 0x122c24481fb000e 0x1ca405083070b46)) (q (w 0x10e37580a50de6 0x122402183e3035d 0x5e401583070b46 0x29437984450316) (w 0x1c34a80f50142 0x8e40278312800f 0x20941a1848d0916 0xc1c2d189290302))) (q (q (w 0x36625180e68087 0x29437980430055 0x6520bcc6f90dd6 0xaf401780d10446) (w 0x168415783950b46 0xbe0bc80070606 0x16a436489bb0ded 0x168429d8931093e)) (q (w 0x122c246802f0dd6 0x294379858d0dea 0x1bc40bc869508be 0xc1c0154007800e) (w 0x168a003c0070057 0x1e05080070056 0x1e00385890dfd 0x274a015c4f506f9)))) (q (q (q (w 0x3f40b2402f85fe 0x1c37740a58132 0x18cc2a582c6800f 0x3f625b842281a3) (w 0x38a0bcc2eb000d 0x179a0cac9f70b9a 0x1ee003808700f6 0xf3c10883230d85)) (q (w 0x20342a3879d10a6 0x6be050869e810f 0xfc20eac0290419 0x79e1f3854f095a) (w 0x168c0f4c3070141 0x7b634f832b0d32 0x19320f4c1e90d31 0xcf42d083d70986))) (q (q (w 0x153c0f6847d03d2 0x1aa400485ad0b56 0x1a7c1958699063e 0x2412780a083d3) (w 0xc7c34f81e90d32 0x97c3e241e98656 0x18f20f6c18b015a 0xed402f81df11be)) (q (w 0x60c11480d90c66 0x84610f800680bf 0xb1206bc0d70cc5 0x44c4ad421f823a) (w 0x97e08c87608453 0x19b203fc07f000d 0xfbc36e42838dae 0xb4c2e482d685d7))))) (q (q (q (q (w 0x1c0338291058a 0x3cc199812d01f6 0x1962079c291022a 0x5ec07981c3001a) (w 0x20dc148887d08de 0xb5a006c1150fbe 0x3dc09e8039058a 0x4b407d829102f6)) (q (w 0x19ca079c1150666 0x1f7c09e8889106e 0x454006817b0522 0xa444c9400d81e6) (w 0x222441b802081ef 0x60c3ef813d01ee 0x454148817b001a 0x494019400d81e6))) (q (q (w 0x49444489e481e7 0x48c04d81db0cb2 0xc40ae40f782a6 0x1d7a018c099006e) (w 0xbf40a48875123e 0x56404c87570062 0x49408f80330cb2 0x1b1c07b878705a2)) (q (w 0x5f40bd8683086a 0xc6050800d035e 0xde33a81810d0d 0x3de0be81830d45) (w 0x60407dc0a10ea9 0xc6018800d035e 0x1e629c807911f5 0x582006c00d035d)))) (q (q (q (w 0x5ba075c14b01d6 0x33c01980f30156 0x55c3a440ab82c2 0x6a079c0cf0066) (w 0x2ec091c12502d2 0x9d40798165013a 0x10e4055814f029a 0x58a052c0eb014a)) (q (w 0x26c14f816501e6 0x29621c80a50f0e 0x2ae0ba82c902e1 0x534091824306c5) (w 0x81405587870296 0x127c44b80af080e 0xcdc2d585ad0a8a 0x124c24d84990b46))) (q (q (w 0x10e412080a50912 0x1a0a052c17b0062 0x340be80a50142 0x110425883c8814b) (w 0x3ae36380cf01f2 0x126407584b70659 0x6401084390d8e 0x5ec052801d002a)) (q (w 0xefa052c00d02fa 0x56c06382790112 0x2bc07e80ab0296 0xee2055c435096e) (w 0x57c0a5816b05c6 0x135c04e87b105b2 0x1f4405580c500c2 0x16ec061817b086a))))))) (q (q (q (q (q (q (w 0xccc0188185014a 0x18406780f8813b 0x1a0a030c4b10d06 0x31403084d508d6) (w 0x2ae0ac868880c3 0xccc2dd817b00c1 0x340be809d014a 0xaaa030c031030a)) (q (w 0x14c405540c382f6 0x18425b80c30d56 0x2942dd809d0d1a 0x95c00381850666) (w 0x3ec006817d0062 0x1962006c00d0302 0x1a4433140318d26 0x286449383c880c3))) (q (q (w 0x168c244819108d6 0x1aec45886630866 0x19641b4836100c2 0x2961aa800e813b) (w 0x39a055c0d706c1 0xa14304860f0fb2 0x60410b88b10686 0x6f402286e28187)) (q (w 0x1161b086630a3a 0x60447c805f0185 0x1c29c80450d76 0x1d7405288fb047a) (w 0x12c055866f09ba 0xd841b283570ca6 0x196432b809d0ce6 0x18a052c3610a0e)))) (q (q (q (w 0x14e42bf823700b6 0x18e40484e9047e 0x1afa055c50706c1 0x80c0e3835500c6) (w 0x195c1b286530096 0xda4052809d0ce6 0x36436d40638cb2 0x14e425380c385f2)) (q (w 0x168419e8239049a 0x1a063c8b1136a 0x31a022c063008a 0x194c02286bb0302) (w 0x196432b836106ae 0x29404e86730156 0x4b428340458d96 0x27628e800680c7))) (q (q (w 0xca052c43304b1 0x4a416e4033819e 0xde07b80368157 0x20da063c1990475) (w 0x3fc04f40d7823e 0x3662358200813f 0x1ffa075c52508b5 0x149445640f38a4e)) (q (w 0x3f62a6817281ef 0x1eda07fc1990bb9 0xde40f34123865e 0x54e1a3830c8293) (w 0x1a0abc1a504c9 0xa54003415b8a36 0x57e14b800682bb 0x1a0b1c299000d))))) (q (q (q (q (w 0xa240034147828e 0x5ae151800682d3 0x1a0b7c51f000d 0x145400341718a1e) (w 0x5d6173800682e7 0x1a0c1c2df000d 0xa340034185854a 0x24e0498006834b)) (q (w 0x1a04ac095000d 0x20c003408b8116 0x6be17280068107 0x1a0e1c257000d) (w 0x7cc00341db83d6 0x23e047800683cf 0x1a0f5c213000d 0x86400341f183e2))) (q (q (w 0x1e10e800683e7 0x7720fec1ff03f9 0x7fc15941dd83fe 0xc2c0e085a083ff) (w 0x2e62a280b88383 0x80623080a50741 0xe9a101c16b000d 0x115a102c469012a)) (q (w 0x2422109c363102e 0x84a10bc09d0126 0x196422e83a700ce 0x19c410b802102fe) (w 0x2741008807040a 0xee41b18663008a 0x83a100c3bf078a 0x15442424205808a)))) (q (q (q (w 0x25404e83a6841f 0x85e02289fa8427 0xc7c1a6826703a9 0x1794301888b0c4a) (w 0x1e40e38355041e 0xe74329835709ba 0x8662c6865683ab 0x197417081a103aa)) (q (w 0x263417e83070606 0x75610b84890b46 0x18c1b184730425 0xa0a031c0450cc6) (w 0x195a109c66908be 0x197418386cb04ca 0x18c334845f0426 0x8140ea86728427))) (q (q (w 0x24441e4406380c6 0x55418b41d5837a 0x122424a850d03aa 0x198c23989fb0fe2) (w 0x18c33780f5008a 0x28410982050ce6 0x177c2f340638cb2 0x7560ba859a82ab)) (q (w 0x188403986430831 0xd5426f83670c9e 0x132c24f88e90cde 0x55c0e385390b3a) (w 0x163422e865704ca 0x19c432c804b13ee 0x60c0f9420580c6 0x80404e81bb037a)))))) (q (q (q (q (q (w 0x6ee331820502d6 0x6f60f381830599 0xb042c0859d09cd 0x1b2c32b4205857e) (w 0x8242ec824a8427 0x21440fe4209841a 0x8140db843702da 0xe5410480670266)) (q (w 0x198c0258653038e 0x5fc010817b0cb2 0x84c03186710376 0x76c18a41b78cba) (w 0xcac3f582cd069a 0xa9c0db81830252 0x6ec0bd817f0042 0x18c33886630cba))) (q (q (w 0x19c432983570086 0x1a4c339402180c6 0x1b12010c6590042 0x1b0c07583531412) (w 0x160c157882500b6 0xaf4160823d07ae 0x110c06d881b1252 0x18432e83070932)) (q (w 0x114025865306ae 0x8433480630ce2 0x5f413b89c08097 0x12e235804a80c3) (w 0xaec4f4858300a1 0x41c3d0828080a3 0xc9430a8167044a 0x59e25385ad0e52)))) (q (q (q (w 0x59c0dbc11109a1 0x129c2d68729072a 0x84334804b0ce6 0xd5c32980630ce2) (w 0x1bb408387a082cf 0xe7c10841bb857a 0x36c221809d0aee 0x1684244852f0376)) (q (w 0x60c1a682fd0b46 0x163432b81cb039a 0x1ca4022866302d6 0x16b418f89ab0a8a) (w 0x8433484a7031e 0x12c33983570ca6 0x860df80630ce2 0x59c01081c70431))) (q (q (w 0x269c0ca40218cba 0xd5c0218020808b 0x19c402586730ca6 0x2ec010c65900c6) (w 0x80405587ea8097 0x56400740ab888a 0x8422280ab0177 0x18c33880310ce6)) (q (w 0x2ac05d81c28157 0xc433984450042 0x224a018c0630ce2 0x18e04c8185034e) (w 0x37c09b8027057d 0x7ac3a18030804f 0x60c10140318072 0x130408085e48073))))) (q (q (q (q (w 0x8c2055c48d0952 0x1d4a05dc163034a 0x3a42de4137896a 0x21dc4ea40e9821e) (w 0x98c3bc410f83ce 0x180a0b1c75508ba 0x1b3c47688fd09d6 0x1f9441488750606)) (q (w 0x1cdc0b187630a62 0x58e3bc81c70eea 0x12a0b3c2ed1291 0x15da086c113021a) (w 0x16343aa40bb8176 0x6963a884568227 0x69e0b9838703b1 0x5040a2807f13c5))) (q (q (w 0x1dc418780a08283 0x5163aa87b30b1a 0x1d543d9818b0281 0x5140a0c115035e) (w 0x25ac074804a828b 0xe5403a81a10046 0xe3c0e381d7011a 0x1ecc2c6877109ba)) (q (w 0x5043aa812d0eea 0x51439082e101aa 0x93c195872080eb 0x1cdc08a82d1063e) (w 0x14203ac0fb00ea 0x168c49483d7038e 0x44c3b84051860e 0xb8439080510227)))) (q (q (q (w 0x1d60a080fb00ea 0x3ee0f38171000d 0x9b449782531009 0x51618189d28283) (w 0x6ee22683eb0895 0x14d41ca81c50769 0x8bc10d41c58a6e 0x1b242d587a90b52)) (q (w 0x129c50441cb89ba 0x2740f8803883b3 0x5c02541eb8106 0x12dc00bc01f0036) (w 0x11ac47b401b8456 0x1fc0458020803f 0x7c409582d28043 0x1d43b1407f8386))) (q (q (w 0x22e23f858480eb 0x24a2057c0af002d 0x2682095c14501d6 0x11dc0d18095035e) (w 0x26c0af80cc8347 0x7ec1ad40cd831a 0x112c2278023087e 0x1d6c08187a500fa)) (q (w 0x401286cc8047 0x57e08e82ee804b 0x7720fec3030b45 0x6402541dd8e26) (w 0x179200ac01d002a 0x13ea00cc64d0b4a 0xe6200ec22101ee 0xe8402b83db05e2))))))))) (q (q (q (q (q (q (q (q (w 0x11741c385e3074e 0x32a02bc01506d2 0x2be0c68431015e 0x109400b40cb830a) (w 0x2be0c28431015e 0x3de0d081790699 0x5e64d787f701d5 0x5b617981e102d9)) (q (w 0x1a3a057c18d015d 0x32e48282f50196 0x252446885d502a9 0x5563b0848908ba) (w 0x5bc23385bf03a9 0x5be0aa84bf0666 0x10a42a085610175 0x5c198832f0f0e))) (q (q (w 0x115c4b0898705a2 0x56c01d81750252 0x5540b7801508ce 0x23742ea81a48177) (w 0x543b0845d1292 0x5be12e875e82ab 0x7720c6c3bd1321 0x13b429f81a58146)) (q (w 0x10a40c6875706d6 0x1cbc24f84bb002e 0x1a0c13d880a831b 0x114c02584af123a) (w 0x14640c687c310b2 0x7bc094898702de 0x5540c084670b12 0x122405d848d0916)))) (q (q (q (w 0x3d435240bb802a 0x2ec2c4825e82df 0x13b205dc48902aa 0x12a0aac36b034a) (w 0x45c08d83f701ae 0x29426940d78316 0x4dc0c88129130e 0x16243aa8463088a)) (q (w 0x85208bc0bb0912 0x1dec24481910866 0xba208dc1170176 0xccc08d85bb0322) (w 0x2ee08b80bb0ef6 0x45e2c4825b0e39 0x15b208dc0bb0539 0x285408d418d84de))) (q (q (w 0x6960c188b28237 0x25220eac9f108b1 0xcac0ea41dd88ba 0x63c0ee88dd0096) (w 0x122405d872d0ec2 0x12ec22e809e8177 0x49c025409f8972 0x46c3b080bb013e)) (q (w 0x27e08d87610baa 0x2ee00a81830c39 0x5a08dc8850b51 0x1802093c49d092a) (w 0x12a0eac3030616 0x1754468845102ce 0x7be3b081dd88ba 0x11843d3843b002d))))) (q (q (q (q (w 0x80e00a82308403 0xc9a102c01504a9 0x5418a4209802a 0x84600a829a841b) (w 0x1e1a109c0150c35 0x5430e4215802a 0x86600a82d6842f 0x2c210dc0151279)) (q (w 0x5407f40b1802a 0x87600a86d281ff 0x1d420a9c01502a5 0x540d34221802a) (w 0x27e04f881a802b 0x63c0ae8205069d 0x237c105415d8412 0xf542f241a783c6))) (q (q (w 0x162450a871c840b 0x173204fc09f03de 0x13ac04b41ef89be 0x122c24681b4812f) (w 0xf4c27241b5894e 0x1dbc25389348457 0x60c0874231813e 0x8c404f876f094e)) (q (w 0x16343b042318f2a 0x1e443a7864c846f 0x27f429884dd0456 0x1dbc11b87850a92) (w 0x12b42d4422b813e 0x79c4ed42398a96 0x8ac3c5823b8306 0x8ae3ca872d0462)))) (q (q (q (w 0x79c0b9826b07f9 0x1dec23582628463 0x21d4181830b036a 0x1d3c3c8809f0ede) (w 0x8dc3c282390ec2 0x27c3b787950456 0x163443a8784836b 0x1e540da8761060e)) (q (w 0x16344148784836b 0x6d63ca81b50ec2 0x8ae2d681b309a1 0x8341a642378956) (w 0x2b4091423d831e 0xcac1538213029a 0x10dc46c40ad831e 0x76c04780388247))) (q (q (w 0xcac2ea823d0096 0x7ac0c1816b013a 0x7ae3b0872d036a 0x26ac270854f0769) (w 0x1cc3cd80e70272 0x1a3a11fc4a702fe 0x37c11f41238246 0xa9c46c423f9282)) (q (w 0x175411f868f086e 0x6d435787910e9e 0x27c3b7878b0e5a 0x220a0f5c76103d6) (w 0x60c0de80fb011e 0xf20dec32b02d6 0x534441894d05da 0x54c1a88213015a)))))) (q (q (q (q (q (w 0x63c286832b043a 0x2614101403d8b1a 0x91c2bb85570ab2 0x5840b28905029a) (w 0x5362c6850d0372 0x54e1a3826b0419 0x250406d882f0299 0x54c0de818f02fe)) (q (w 0x27c3b786af007a 0x48c0da872d03d6 0x203a01ec1b50baa 0xa9c056868f0206) (w 0x7ac0de86af007a 0xf63b081b50e5a 0x4c4235892d06dd 0x1ebc0da87610b6e))) (q (q (w 0xf6396803d0ef6 0x2b62d18a270b41 0x47c441807b00c5 0x48e25880b080f7) (w 0x542098c1e70435 0x8d446c839b0146 0x26e04d829f143e 0x10cc0c884410ec1)) (q (w 0x127c3b784a70ef6 0x2362051c09f036a 0xfea0a6c437030a 0x41c3c8874f132a) (w 0x1dbc1838181026a 0x1d842c68785013e 0x1820a8c6af007a 0xc1c03781538b9a)))) (q (q (q (w 0x32c066812280df 0x229a065c68f0866 0x1c41c986010466 0x19c03780cb03fe) (w 0x25dc08181070276 0xccc3c8874f026a 0x1dec04f876f036a 0xcf4190832302a2)) (q (w 0x1be01e83070d5e 0x1a3c17a807b0195 0x7e42ea804a80f7 0x2c404d84d28197) (w 0x64440d84890866 0x6d4037817d0d1e 0xf435781510ef6 0x2c629f82da8137))) (q (q (w 0x233c05887ef0f09 0xc1c40d84890136 0x5f403d868f0866 0x5443bd86af00de) (w 0x1d82037c03d036a 0x1dec03781250196 0x79c413406f82a2 0x113a04dc78b00f7)) (q (w 0x1e4404d80b186b6 0x1e6c07380dd01be 0xf40c0809f0ede 0x274357806f0146) (w 0x41c0a9409b836a 0x1d3c0a6868f0136 0x6d406e80df0f22 0x1dbc01e83070baa))))) (q (q (q (q (w 0x1abc0378761013e 0x21344d385cc8137 0x6041fd809b077a 0x37c01e87910e9e) (w 0x1d842c6878501ba 0x27c3b786af00de 0x6444678440807b 0xf43bd843301f2)) (q (w 0x1bc3b080db036a 0x5740b4820c807b 0x26e2dc806f8412 0x28e291896d0419) (w 0x28a010c0210279 0x43a051c4bf0b72 0x79c169410f835e 0x17540104123835e))) (q (q (w 0x3d40d781150316 0x3d44b2813e8043 0x4543b087ab0baa 0x162401ec03d0316) (w 0x53620f8016824b 0x175402581f10595 0x54e24581fc82a3 0x20e04780830095)) (q (w 0x1d4a047ca19002d 0x38204fc125013e 0x27c092803d1352 0x12a070c1250eaa) (w 0x161c3be411f823e 0x1d7a0aec03b128a 0x46a070c12501c2 0x11d401d8947093e)))) (q (q (q (w 0x46c49680c48237 0x1c740d485b508ea 0x3160708125007a 0xce4052863509a5) (w 0x122423a815d0322 0x314070803d1036 0x294092875e814b 0x31601e8117014b)) (q (w 0x2c606f80dd0161 0xc7c1688103026a 0x129c1fd80e70f36 0x11d43aa81810eb6) (w 0x5d42cd85890eb2 0x2940ad809f0076 0x1d62070c0c5007a 0x24e208bc03b0b12))) (q (q (w 0x20b424680e70162 0x4943ad82ad094e 0x45c04f817507f6 0x16c40fb803d018a) (w 0x2c6052803d01c2 0x22ec066878f114d 0xdc0c284370126 0x4b4058817b0302)) (q (w 0x29407085b1018a 0x1b3201bc03d02ea 0x1d6c0ca40b1904a 0x4944d38a070e5e) (w 0x27c01b80c50302 0x161c1498226806f 0x1d5421985b108ea 0x2942b1803b10e6))))))) (q (q (q (q (q (q (w 0x46401b8125007a 0x34201bc125007a 0x14c4301848d0916 0x16a201dc3031052) (w 0x1e4a01ec54b0952 0xe4a04fc26d0552 0x1342052c5f7138e 0x5143ce81110d36)) (q (w 0x8dc0838120818b 0x16aa066c7e513be 0x34626885ad05d6 0xc441eb84eb0cbd) (w 0xf5c27540e189f6 0x168c0e085a1109a 0xc2073c307049e 0x60c01c81f3071a))) (q (q (w 0xc60f3817102d6 0xe629285290efd 0x2da08bc6110445 0x243c2aa40b78616) (w 0x69439241198cce 0x1b44105411b8ece 0x514068412591be 0x92411e415b8222)) (q (w 0x1dd20aec32b0306 0x7f20b0c5271356 0x272a0b2c4fb144e 0x13ac3aa884d077a) (w 0xccc18e824f0086 0x24a418385a307ae 0x5d64a7873682d3 0x7f424581170039)))) (q (q (q (w 0x76157839509f6 0x1b6c2f284c3009d 0x201208bc39d0916 0x4ea0bdc8df0da2) (w 0x632024c1350092 0xc085417d8826 0x4ec02480768007 0x1de48784c50bae)) (q (w 0x1dca057c093015d 0x1c82085c7250192 0x1cba018c0b50062 0xe1c42a8083002a) (w 0x5639f835d0e66 0x12ec25c8057002d 0x10ac0a6405791d2 0x101425d8176816b))) (q (q (w 0x3fa0a6c73d04c2 0x120c0fa80b5024e 0xa8402580990112 0x22607781990baa) (w 0x129c0c086770089 0x158c0b189ca808b 0x20c0ed80068133 0x60c19585d5047a)) (q (w 0x2d645d804a800f 0x54207fc5510b51 0x5460fc81278306 0x11ac00f80d90035) (w 0x4a44bd82008037 0x31c05a401f896a 0x30205ac199054e 0x1cc0bf827f0826))))) (q (q (q (q (w 0x1c7c0c1806e8183 0x1a037c17300ae 0x1c7c2dc80c782d6 0x12fc2c9805700de) (w 0x15e01b811b02e6 0x222c07e80ab0b3d 0xa055c5ab0b5a 0x1dc02481350bc2)) (q (w 0x16a40be84c5121e 0x13442a68101079e 0x284c08881450156 0x1c740d287528007) (w 0x1ba02bc0570093 0x46c01b85930b72 0x1de0a281b680df 0x18dc43a895f0729))) (q (q (w 0xf4066828f09a2 0x37c0fd894f0fca 0x1ca425385ad00ee 0xbe2066c4bf02c2) (w 0x1662538059134a 0x16407981530151 0x16b40fd8077019a 0x58425387291356)) (q (w 0x15e25f8057129e 0xc74021894f0029 0x2d200ac0570666 0x217c0014057886e) (w 0x774063871e8007 0xc054c273013a 0x13409c4003802a 0x40434d84c500a6)))) (q (q (q (w 0xe4c0e8839509a2 0x243448785310be2 0x1f9442f83cf058e 0x1362a3879d10a6) (w 0x760fe848d0039 0x37c06e804d0151 0x12400a8a130006 0x1cbc0ee87328007)) (q (w 0x136199831d0086 0x122c2d140038006 0x27ac1c983b503aa 0x16b40fd807701be) (w 0x1ca425380430cee 0x7644a7839d02c2 0x123451040a9897e 0x540548002816b))) (q (q (w 0x7e4093871e8007 0x158c0378693002b 0x42c3b3406f8092 0x1d8c009871e819b) (w 0x9cc066803101b3 0x1c72018c00300de 0xce400b406f8192 0x126423580f9124e)) (q (w 0x1a4c03740178322 0x1bc0d2872080df 0x44a037c27301b2 0x543b140c98d26) (w 0xb1c29880490192 0xc4001854710be 0x8c200ac00300de 0xc63b987210306)))))) (q (q (q (q (q (w 0x1260a8823b0eb1 0x64438e85bb0035 0xdc2c980310092 0x5ac0ae40498ac6) (w 0xbdc4bc406f8e42 0x20ec38e891108d6 0x1bc21980130e4a 0x9cc0ad81b3093e)) (q (w 0x158c01840498092 0x16ec0c8801a8063 0x1be01b859302a2 0x3263ac823b0e39) (w 0x158c001803100de 0x1d540b880c68063 0x1c72037c7730e42 0x33600b80bb8176))) (q (q (w 0x36c018827300de 0x219a018c0030092 0x8bc2238581004e 0x17bc4f58605018a) (w 0x14c431b83b50242 0xe4416383cf109e 0x27f42a388530fca 0x9e0a485630f3a)) (q (w 0x5ac04e80070ea9 0x9c13980078e42 0x1c640e587228093 0x1c72037c58d0026) (w 0x1e439140d98026 0x3642c6801300de 0x4440a282370092 0x3340034049804e)))) (q (q (q (w 0x9c139804901b6 0x1e00180150062 0x127c26984090459 0x16dc30688ef0912) (w 0x6743ad846b0036 0xc00387270eea 0x1124083837e800f 0xec4255843d13be)) (q (w 0x192c013c48f002b 0x168440985350c5e 0xccc18e83070b46 0xc741c880868063) (w 0xc4024c5630666 0x1be06d80168063 0x3bc031811f0261 0x213434182330126))) (q (q (w 0x1d7c12784eb00c2 0xc74037872f0eb2 0x168c2d083d70666 0x9a031c031060e) (w 0x44430286310ca2 0xccc18e8063005e 0x168c2d083d7104a 0x16c3624027860e)) (q (w 0x44415e86c30b06 0x1cdc127832102d2 0xf5c4128333063a 0x9c18385a30b42) (w 0x9e00180070062 0x11ec03080af0d05 0x1cbc3af80ad09d6 0x524199831d00de))))) (q (q (q (q (w 0xc1c2d185a107ae 0x282437640638062 0x2572049c3b30956 0x24c2f2835b0016) (w 0x160415881cd0bea 0xaf4160822501d6 0xccc18e802f0222 0x16841eb81491402)) (q (w 0x1a1a005c3070b46 0x13ac23d8061015e 0x18c39b8779015a 0x16840a483d70016) (w 0xccc18e83070b46 0x1c00180270062 0x1d4c09b8a0e8017 0x1d8c0ee8754804f))) (q (q (w 0x10cc3bb808e805f 0x249c04185bb013a 0x5c0c880ed0036 0x164c013846b0932) (w 0x1c00580370666 0xe0058003005e 0x11ac349830f0e61 0x9cc1318730800f)) (q (w 0x11ac0ce801b0b6e 0x1a4c00180070e3e 0x10cc230801e800f 0x1e00380268017) (w 0x6e02681dd0ec5 0x25042ea80570d09 0x9cc0ee87630e3e 0xac27c401f8036)))) (q (q (q (w 0x9443b3806d079e 0x134404481250a9a 0x250401e80ab0d0a 0x6c39987630e3e) (w 0x158c0a281111426 0x314271401f803e 0x4d41be82b101a6 0x243c262862d0726)) (q (w 0x1b42d483cf0946 0x4942a6810100e2 0x44450980ab09a2 0x9e01e86cf028a) (w 0x34200fc1dd003d 0x2dc1ca860303de 0x1ccc3b281c702f6 0x6c2c681dd1426))) (q (q (w 0x6e00f80dd01be 0x1f9443a81410075 0xae26880aa803f 0x1ccc3b1801f0e61) (w 0x6e00d81dd1426 0x222c10240318eaa 0x13441ce835511e6 0x5ec05b839501a2)) (q (w 0x127c115403b838e 0x1a0c02b814b0786 0x1c7408881451282 0x72026c72f0086) (w 0x16ac2d484d10952 0xae426f40579426 0x180c02e85cd0b46 0xe7400e80dd01be)))))))) (q (q (q (q (q (q (w 0x15c2a2873d0eb2 0x10c01d87570ea6 0x7606e872f1426 0x15e1c380b90e79) (w 0x160403682b90009 0x78c10781a7040e 0x237c02b875901fe 0x3740b6801d017e)) (q (w 0x1d4c38e8757009a 0x1cbc02182730076 0x99c30940059426 0x12c060820b0d06) (w 0x29c023806d03ca 0x5dc1c9814b029e 0x127c25186370786 0x1d644428853079e))) (q (q (w 0x63c094832b029a 0x3743a9871d0eae 0xf400f802701be 0xc402180050ac6) (w 0xc00d872f1426 0x14e40e54005800e 0x55c1ca80d1046e 0x71c187817b016e)) (q (w 0x6e18380b0800f 0x762c680130e45 0xf5c03781110255 0xc1c2d18929104a) (w 0x1e2358007003a 0x2342e680710149 0x1814300879d0362 0x6c0a280770c06)))) (q (q (q (w 0x18fa00ec7e5006a 0x4042568073079e 0x740d9809f0a9a 0xd40a2801b046e) (w 0x98c037801d8fca 0x1e23584bf000e 0x1c4ab858d0e75 0x1c2c68038800f)) (q (w 0xd4088801a800f 0x277c02d80ac8037 0x38c0bc812f0b06 0x6c27580e1004f) (w 0x168c494882507ae 0x1cbc25f80d9060e 0x1b3c00e40318eb6 0x221c11b8018803b))) (q (q (w 0x20a418182b711fa 0x21d40e381410a62 0x663f284bf128a 0x1243eb813301cd) (w 0x9fc2804035860e 0x1b44d385090312 0x17a41c9888501fa 0x13442e586010b56)) (q (w 0x158c3ad84bf046e 0x27f404b808a8073 0x7f427d81650a6a 0xf611c84bf055e) (w 0x153403683cf103d 0xf411b8039013e 0x37400c8757006a 0x1cbc25f801d01be))))) (q (q (q (q (w 0xc411c87e50eb6 0x13ac0134007800e 0x24a441280e107ae 0x1200cc3070b46) (w 0x342003c003000e 0x5ec33c85390396 0x56a00ec1450222 0x7408987290152)) (q (w 0x4440a2801b046e 0xe3c1c9401b82c2 0x2dc1ca80d10c02 0x16343b881c702f6) (w 0x37c0b080190eaa 0x18b400a401981ba 0x1640fd811901e6 0x1ca44d584a70152))) (q (q (w 0x560b0801b0032 0x5d400a80990ea9 0x7142b380408033 0x4cc27d807d089e) (w 0x1dc0158677025e 0x26ac253804511d6 0x58400c828b0e52 0x5d400a82390fca)) (q (w 0xe0018005000e 0xc35081dd0d3d 0x226c1b8804a800b 0x11ac04e80831316) (w 0x1c0768016800f 0x1ec00186a30d3e 0xd4a003c005013a 0x32c00b804701b6)))) (q (q (q (w 0x4c34c8307104a 0xc34f86a90012 0x1a8c34f89cd0ac6 0x45c2d140158006) (w 0xc3548009060e 0x6406386988033 0x13740eb872903f6 0x1c353809d139a)) (q (w 0x5400284a70006 0xb3a003c0030d3e 0x14c42d083070f76 0x7a434f858d0d4a) (w 0x79c00180070d5a 0xb1c29889cc8033 0x1ab435480090a8e 0x1c00c86a70d3e))) (q (q (w 0x98c4e640078006 0x1c23580150d5a 0x5600186a30d3e 0x14435480090075) (w 0xc0028007002a 0x144e6869e800b 0x7c4e640058006 0x1a7c00a86a90012)) (q (w 0xe0018007000a 0x1600181150245 0x1d2003c0210005 0x76c10640158346) (w 0x660d780f7059a 0x4544c883190279 0x168c246848b0316 0x1d6404a871d060e)))))) (q (q (q (q (w 0x140968009094e 0x5400181af000e 0x143ac40158006 0x8c00c4005800e) (w 0x5ac00388eb063e 0xc253885300ca 0x66a002c015000a 0x1400a87b3012a)) (q (w 0x1c3a940058006 0x8844994005800a 0x2602003c0e501e2 0x4740d78469012a) (w 0xa002c0050006 0x1c001401581ae 0x1e0018469002a 0x16c02981090169))) (q (q (w 0x160c15887a10ffa 0xc8424580fd02f2 0x129c2d185a103f6 0x2439488eb1356) (w 0xc1c0028003025a 0x16340b78016802b 0x279c0024019825a 0xffc0b3401b860e)) (q (w 0x24409f87e906e2 0x1a140cf80f508e6 0x1d4c00380030036 0xc142de401b800e) (w 0x3d40d082e108e6 0x163401d8764803b 0xc3b4812d0012 0x1d4c00280070036)))) (q (q (q (w 0x6e001800700ea 0x6c00389450e61 0x6c00e871e8037 0x1c3a98003000e) (w 0x1cc418780048037 0x12fc0d6871f08de 0x1d4c00380030036 0x5403a401b800e)) (q (w 0xccc18e80070006 0xc3c00c40158036 0x54002800308de 0x24dc3fc804a8033) (w 0xb8407a847301d2 0x204025401d8342 0x4542ea83f7027e 0x740c580f50f72))) (q (q (w 0x225a00cc0190006 0x249c38d81550962 0x24a429787b30866 0x12fc18385a30912) (w 0x640018005032e 0x7600c875f002a 0x7e00280510035 0x173416a806b1225)) (q (w 0x61c3008143011a 0x942f5831f0642 0x1243f281ab0fae 0x1d5c00e827d1026) (w 0x45400a84bf003e 0x4b40048307104a 0x643ad80050006 0x158036))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1245237),(2,434216),(3,1761333),(4,548888),(5,16175079639),(6,4362502177),(7,8412152194057900466201),(8,19949194669693524028571654),(9,15101075568),(10,532533),(11,15101239444),(12,1744949),(13,704565),(20,178125984538633),(23,15033172054),(25,10000318516),(27,983093),(29,277330609060824157591897022505),(31,1941693),(37,9798992004),(39,4362559520),(42,12952928308),(46,33551491960485439341019180),(47,3911146635675663081489),(52,12953526324),(58,123159664861280),(59,3910998008640750075924),(60,6913040461),(63,118206560108584),(66,436884902143926289),(67,4169441598849547780161),(77,9150666047628762349608),(80,1744948),(81,1117024661936480353),(89,131956495745110),(93,1085491219482017832),(94,5476443726140886613743508215889926),(97,2150175606767259392028041145581600),(100,116555078172712),(103,14295408692),(106,12953264180),(125,8892371076208808493096),(134,10268893316),(135,1040415632871055400),(163,95118829191208),(164,6912925775),(172,1876020),(175,118210251923508),(176,15033262167),(186,15033098307),(193,12953526312),(209,15100747816),(221,47834259382294),(225,12415565864),(231,10773132750418941878276),(233,846777896022474804),(235,6778798125),(238,1761493),(239,1842030526073380910),(243,15503515688),(244,12819038232),(246,7010514933820064710800),(253,6510329933),(264,106115355779217),(266,1564844),(267,132506252222648),(268,828757999954894900),(271,118209245290548),(276,828750302635262087),(290,1581209),(308,35737282355232),(312,35737148137504),(323,2039860),(328,12416393268),(346,14429986868),(353,869298093987987508),(355,508967238281019458),(380,6510207008),(381,12752224443),(397,3579091738147884122173),(404,184665178586120197),(428,32040297616812779986280454),(435,178125984538628),(447,1468229558850871302),(457,1787965337157812228),(478,6778527789),(483,62129588150313),(535,7121289990347640266801),(665,828750302635278469),(734,7969862722541807911060),(739,508929300431577105),(741,1751958533056086060),(742,1823994134176776196),(743,7181475876),(749,3318031),(754,262470492037476332793191841836),(763,3252519),(766,1787960941393371154),(768,1783483730447679532),(769,1819512527466643500),(770,1842030525603495980),(773,454889953395154949),(796,47833453633555),(802,3318097),(827,51682885181459),(864,7248552027),(865,262472003526792244406432153644),(874,2048766033420227578026672261546020),(916,6510272559),(930,1013411081966788743),(960,62129185521700),(978,116558501437572),(985,14563876960),(998,954851641957023808),(1007,10268876852),(1020,972878685320454277),(1030,7583834157),(1059,1843415),(1062,1819512527936544812),(1082,7584129084),(1091,7584186447),(1103,106115221471385),(1106,7584178224),(1107,12349440150),(1124,15301746755),(1139,277330608654923736974124138512),(1141,6510272574),(1142,7584186415),(1150,55531578957860),(1155,831929559901816493596499083329),(1189,7248584771),(1192,10268876934),(1205,972878685320454279),(1215,7969822190145161576595),(1223,8302007711854148894868),(1227,436899747228819481),(1235,391835709717291015),(1237,7382769751),(1249,10847144908894574551076),(1279,59380405968901),(1280,6912745519),(1294,262472003526792244406902038574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690513 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x10dc1a6803f0aed 0x5438e82e1054e 0x12a00ec0030032 0x36c299814b0452) (w 0x1dc08a889f03da 0xc7c2a281a1003a 0x1d439488eb1356 0xb843ad80130a2e)) (q (w 0xc00380150e3a 0x6e00d80190ebe 0x6c03a803b0ead 0x1409680090026) (w 0x6400a871d0eb6 0x28a002c003000e 0x6400a871d0b26 0x142b18003006e))) (q (q (w 0x25443d285bc800b 0x1ecc3a282e10ff2 0x1c03a871d05c2 0xc00c80050f9a) (w 0x160508003802a 0x42003c00302b1 0x35438f40118006 0x1a2009c0030d42)) (q (w 0xc0e940158006 0x6e00180ce8033 0xa1a00ec003039d 0xc3ef401f8006) (w 0x8e00182b48043 0xb0a012c0030bf9 0xc00740278006 0xae0018218801f)))) (q (q (q (w 0xca018c00300a9 0xc14840338006 0x36001800c806b 0x51a01bc0030385) (w 0xc10f40398006 0xf6001807e8077 0x12a001c00302bd 0x25ac3fc810d12fe)) (q (w 0x1c74122869e807f 0xd401c802a8083 0x11a401f402b8076 0xac04286830326) (w 0xd4001831f042a 0xbf401980188007 0x229c18f833d0072 0x3c01b803d05a2))) (q (q (w 0x4a40ee80030d3e 0x1d4a001c007001a 0xbc001802b800a 0xbe002871c8007) (w 0x8e01180038006 0x60c01885630135 0x1d8c1998013001e 0x7c00380230006)) (q (w 0x17432289068007 0x153c0eb81fb109a 0x16b42d483210a4e 0x1d5a007c4a709ba) (w 0x240078013800a 0x43c3ac4009800e 0xb3a007c005094e 0x1a9c0f3803703d2))))) (q (q (q (q (w 0xc0178009001e 0x17c24588e68013 0x58417c8997099a 0x129c0c081fb02ea) (w 0x26004802f0006 0x7ec39482710185 0xc0ba8161094e 0x24002871d001a)) (q (w 0x1b0418d40098062 0x129c464888710ea 0x1d5a007c0070a62 0xc002800f000e) (w 0x10f436a40038012 0x940e4860b0b0a 0x6ec1bf40098b9a 0x269c082843f0c72))) (q (q (w 0x460088328801f 0xe00180050ea9 0x5a00fc015042d 0x1c00940178036) (w 0x6e010898e8027 0x2e015800b0005 0xd04033826701f5 0xb4c081800d0272)) (q (w 0xdc0f382cf063e 0xc00580b28047 0xc00b869e8017 0x5c0d18002802f) (w 0x19dc0128584805f 0x17943618601087a 0x137403c8a010292 0x34011804f0eb2)))) (q (q (q (w 0xef4002875b0e5e 0x2ea011c0130016 0xbc0018023000a 0x12fc3d9801a8047) (w 0x1a7c01a81150006 0x19dc004401b800a 0x137403c81490d86 0x180c300800b0026)) (q (w 0x4600883928013 0x18c4004800f06b2 0x42004c6050c02 0x18041ac8631001e) (w 0x22007c9a70c0a 0x344d38269009e 0x6c002875b0e5e 0x2c0098023077a))) (q (q (w 0x1400f871c8013 0x1d7a004c0030012 0xa004c009000a 0x72005c02b108e) (w 0x1a7a008c5cb0bda 0x6e00c80050042 0xa4000802d0179 0xcd42b7841706ce)) (q (w 0x189c32385db0b5a 0x23f40ef8603143a 0xc25f87810b9e 0x14c447683090602) (w 0x42000c0090016 0x36c3ad813b13fe 0x6fc00c801b000a 0xc0418488ed0002)))))) (q (q (q (w 0x252c2d0888705fa 0xdc00985310b3e 0x5a000c00d0012 0x270c0df801b006a) (w 0x21c300800f0bee 0xc0413488c9078e 0x9f4406834305fa 0x2c004800d0002)) (q (w 0x6742174001800e 0x1c9c45285ab0306 0x1e00480030a4e 0xb1c2a380050191) (w 0x252c2d082fd000e 0x400480130a62 0x2e0028040800f 0x8440f085c70d05))) (q (w 0xcac01382cf05f6 0x1438e80150352 0xbf400080030016 0x24003801310ea) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h14 h15 h28 h42 h44 h52 h58 h59 h62 h63 h64 h78 h79 h91 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690513 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z990,(R u101 Z1998 101),Z3521⟩,⟨(R u100 Z176 100),Z1202,(R (R Z2299 u61 61) u173 173),Z3905⟩,⟨(R u78 Z504 78),(R u62 Z1504 62),(R (R Z2642 u113 113) u123 123),Z4035⟩,⟨Z796,(R u100 Z1796 100),(R u57 Z2927 57),Z4143⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1046 21),Z2045,Z3635⟩,⟨(R u78 Z291 78),Z1225,Z2383,Z3930⟩,⟨(R u79 Z551 79),(R u63 Z1557 63),Z2695,Z4070⟩,⟨(R u78 Z815 78),(R u100 Z1865 100),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),(R u78 Z815 78)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1105 85),(R Z2086 u42 42),Z3690⟩,⟨(R Z378 u136 136),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2437,Z3991⟩,⟨Z614,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2795,Z4090⟩,⟨Z894,(R u101 Z1895 101),Z3317,Z894⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1168 85),(R u100 Z2254 100),Z3817⟩,⟨(R (R Z481 u14 14) u42 42),(R u91 Z1426 91),Z2541,Z4009⟩,⟨(R u78 Z720 78),(R u101 (R u65 Z1692 65) 101),(R Z2858 u127 127),(R Z4121 u42 42)⟩,⟨Z936,Z1957,Z3425,Z936⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R (R (R Z1013 u28 28) u52 52) u148 148),Z2011,Z3546⟩,⟨(R u100 Z180 100),Z1213,Z2329,Z3910⟩,⟨(R (R Z533 u15 15) u27 27),(R u62 Z1515 62),(R u100 Z2676 100),Z4040⟩,⟨(R (R Z801 u14 14) u15 15),(R u100 Z1800 100),(R u122 (R u121 Z2975 121) 122),Z4150⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1064 85),(R u100 Z2049 100),Z3642⟩,⟨(R (R Z326 u5 5) u15 15),Z1229,(R u63 Z2390 63),Z3934⟩,⟨(R u91 (R u79 Z557 79) 91),(R u91 Z1584 91),(R u37 (R u21 Z2719 21) 37),Z4074⟩,⟨(R u78 Z819 78),(R u100 Z1869 100),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u78 Z819 78)⟩⟩,⟨⟨(R u1 Z90 1),Z1129,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3697⟩,⟨Z403,(R u91 Z1373 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3997⟩,⟨Z618,Z1647,Z2812,Z4094⟩,⟨Z899,(R u101 (R Z1904 u69 69) 101),Z3322,Z899⟩⟩,⟨⟨Z146,Z1187,(R u100 Z2258 100),Z3823⟩,⟨Z489,(R u91 Z1430 91),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4019⟩,⟨(R u79 Z761 79),(R u100 Z1749 100),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4127⟩,⟨(R Z962 u27 27),(R u37 Z1961 37),Z3469,(R Z962 u27 27)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1022,Z2026,Z3557⟩,⟨(R u100 Z185 100),Z1217,Z2356,Z3920⟩,⟨Z542,(R u78 Z1529 78),(R u100 Z2681 100),Z4044⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z1848 100),(R u122 (R u121 Z2982 121) 122),Z4156⟩⟩,⟨⟨(R u1 Z44 1),(R u85 (R Z1075 u69 69) 85),Z2053,Z3651⟩,⟨(R u79 Z343 79),(R u57 Z1245 57),(R u79 Z2412 79),Z3981⟩,⟨Z570,(R u91 (R u79 Z1596 79) 91),(R u62 Z2764 62),(R Z4082 u42 42)⟩,⟨Z830,(R u37 Z1879 37),Z3307,Z830⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1140 21),(R (R Z2217 u105 105) u123 123),Z3749⟩,⟨(R u1 Z415 1),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2467,Z4001⟩,⟨(R u78 Z651 78),Z1656,(R u63 Z2824 63),Z4098⟩,⟨Z906,(R u37 Z1908 37),Z3327,Z906⟩⟩,⟨⟨Z155,Z1193,(R u100 Z2263 100),Z3866⟩,⟨(R u78 Z496 78),Z1447,Z2613,Z4024⟩,⟨(R u79 Z772 79),(R u100 Z1753 100),Z2893,Z4133⟩,⟨(R u91 Z970 91),(R u37 Z1974 37),Z3495,(R u91 Z970 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1037,(R Z2034 u36 36),Z3611⟩,⟨(R u78 Z284 78),Z1221,(R u78 Z2368 78),Z3925⟩,⟨(R u91 Z546 91),(R u78 Z1540 78),(R u100 Z2690 100),Z4065⟩,⟨(R u79 Z811 79),(R u100 Z1857 100),(R u122 Z3094 122),(R u79 Z811 79)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1080 21),Z2057,Z3666⟩,⟨Z353,Z1305,(R u79 Z2421 79),Z3987⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1614,(R u62 Z2770 62),Z4086⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),(R (R Z3311 u126 126) u127 127),(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1156 85),(R (R Z2222 u105 105) u123 123),Z3774⟩,⟨(R (R Z455 u89 89) u105 105),(R u91 Z1422 91),Z2486,Z4005⟩,⟨(R u78 Z705 78),(R u37 (R u1 Z1666 1) 37),Z2839,(R Z4117 u42 42)⟩,⟨Z925,(R u101 Z1932 101),Z3376,Z925⟩⟩,⟨⟨Z172,Z1198,(R u100 Z2269 100),Z3899⟩,⟨Z500,(R u21 Z1458 21),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4028⟩,⟨(R u79 Z776 79),Z1782,Z2909,Z4137⟩,⟨(R u91 Z980 91),(R u101 Z1988 101),Z3503,(R u91 Z980 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1001,(R u101 Z1999 101),Z3524⟩,⟨(R u100 Z177 100),Z1203,(R u101 Z2304 101),(R Z3907 u42 42)⟩,⟨Z512,(R u62 Z1507 62),(R (R Z2644 u113 113) u123 123),Z4036⟩,⟨Z797,(R u100 Z1797 100),(R u57 Z2928 57),Z4144⟩⟩,⟨⟨Z35,(R u21 Z1057 21),Z2046,Z3637⟩,⟨(R u78 Z293 78),Z1226,(R u63 Z2385 63),Z3931⟩,⟨(R u91 Z554 91),(R u63 Z1562 63),Z2700,Z4071⟩,⟨(R u78 Z816 78),(R u100 Z1866 100),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),(R u78 Z816 78)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1106 85),(R Z2165 u105 105),Z3691⟩,⟨Z385,(R u122 Z1327 122),Z2439,Z3992⟩,⟨Z615,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2804 u126 126),Z4091⟩,⟨Z896,(R u101 Z1896 101),Z3318,Z896⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1171 85),Z2255,Z3818⟩,⟨(R (R Z484 u14 14) u42 42),(R u91 Z1427 91),Z2548,Z4010⟩,⟨(R u78 Z721 78),(R u101 (R u65 Z1698 65) 101),Z2859,Z4124⟩,⟨Z943,Z1958,Z3427,Z943⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R (R (R Z1014 u28 28) u52 52) u148 148),Z2019,Z3548⟩,⟨Z181,Z1214,(R u62 Z2332 62),Z3913⟩,⟨(R (R Z538 u15 15) u27 27),(R u62 Z1518 62),Z2678,Z4041⟩,⟨(R u79 (R u78 Z804 78) 79),(R u100 Z1801 100),(R u122 (R u121 Z2976 121) 122),Z4151⟩⟩,⟨⟨(R u1 Z40 1),(R u85 Z1065 85),(R u100 Z2050 100),Z3644⟩,⟨(R u79 Z331 79),Z1230,(R u63 Z2394 63),Z3935⟩,⟨(R u91 Z558 91),(R u91 (R u79 Z1585 79) 91),(R u101 (R u85 Z2736 85) 101),Z4075⟩,⟨Z821,(R u100 Z1870 100),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z821⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1130 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3703⟩,⟨Z404,(R u91 Z1375 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3998⟩,⟨(R u79 (R u78 Z645 78) 79),Z1650,(R u63 Z2814 63),Z4095⟩,⟨Z901,Z1905,Z3323,Z901⟩⟩,⟨⟨Z147,Z1188,(R u100 Z2260 100),Z3824⟩,⟨(R u78 Z491 78),Z1437,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4020⟩,⟨(R u79 Z765 79),(R u100 Z1750 100),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4128⟩,⟨(R u91 Z967 91),(R u37 Z1969 37),Z3473,(R u91 Z967 91)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1029,Z2031,Z3598⟩,⟨(R u100 Z186 100),Z1218,(R u78 Z2359 78),Z3921⟩,⟨(R u79 Z543 79),(R u78 Z1532 78),Z2682,Z4045⟩,⟨(R u79 Z808 79),(R u100 Z1849 100),Z3052,Z4157⟩⟩,⟨⟨(R u1 Z45 1),Z1076,(R u100 Z2054 100),Z3661⟩,⟨(R u79 Z344 79),(R Z1256 u27 27),Z2413,Z3982⟩,⟨Z576,Z1606,Z2765,Z4083⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1882 37),Z3308,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1142 21),(R Z2218 u105 105),Z3756⟩,⟨(R u1 Z421 1),(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2483,Z4002⟩,⟨(R u79 Z656 79),Z1657,(R u63 Z2826 63),(R Z4114 u42 42)⟩,⟨Z920,(R u37 Z1910 37),Z3328,Z920⟩⟩,⟨⟨Z158,Z1194,(R u100 Z2264 100),Z3868⟩,⟨(R u78 Z497 78),(R u21 Z1449 21),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4025⟩,⟨(R u79 Z773 79),Z1756,Z2906,Z4134⟩,⟨(R u91 Z971 91),(R Z1983 u167 167),Z3498,(R u91 Z971 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1039,(R u100 Z2042 100),Z3612⟩,⟨(R u78 Z287 78),Z1222,(R u78 Z2370 78),Z3926⟩,⟨Z547,(R u78 Z1543 78),Z2691,Z4066⟩,⟨(R u79 Z812 79),(R u100 Z1859 100),(R Z3103 u123 123),(R u79 Z812 79)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1081 21),Z2061,Z3668⟩,⟨Z373,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2426 79),Z3988⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u62 Z2771 62),Z4087⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),(R (R Z3312 u126 126) u127 127),(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1159 85),Z2250,Z3810⟩,⟨Z459,(R u91 Z1423 91),Z2487,Z4006⟩,⟨(R u78 Z706 78),(R u37 (R u1 Z1672 1) 37),Z2842,(R Z4118 u42 42)⟩,⟨Z926,(R u101 Z1933 101),Z3388,Z926⟩⟩,⟨⟨Z173,Z1199,Z2276,Z3900⟩,⟨Z501,(R (R Z1496 u89 89) u125 125),Z2630,Z4029⟩,⟨Z777,Z1785,Z2910,Z4138⟩,⟨(R u91 Z982 91),(R u101 Z1995 101),Z3505,(R u91 Z982 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1010 u28 28) u148 148),(R u101 Z2000 101),Z3525⟩,⟨Z178,Z1205,(R u101 Z2317 101),Z3908⟩,⟨Z516,Z1511,(R Z2645 u123 123),Z4037⟩,⟨(R (R Z798 u14 14) u15 15),(R u100 Z1798 100),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4145⟩⟩,⟨⟨(R u1 Z37 1),(R u21 (R Z1059 u5 5) 21),Z2047,Z3639⟩,⟨(R Z296 u69 69),Z1227,Z2387,Z3932⟩,⟨(R u91 (R u79 Z555 79) 91),(R (R Z1574 u15 15) u27 27),(R u37 (R u21 Z2710 21) 37),Z4072⟩,⟨(R u78 Z817 78),(R u100 Z1867 100),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u78 Z817 78)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1108 85),Z2170,Z3694⟩,⟨Z400,(R Z1335 u89 89),Z2444,(R Z3995 u42 42)⟩,⟨Z616,Z1643,Z2806,Z4092⟩,⟨Z897,(R u101 Z1898 101),Z3319,Z897⟩⟩,⟨⟨Z139,Z1180,Z2256,Z3820⟩,⟨(R u78 Z486 78),(R u91 Z1428 91),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4012⟩,⟨(R u78 Z723 78),Z1712,Z2862,Z4125⟩,⟨Z946,(R u37 Z1959 37),Z3428,Z946⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R (R Z1015 u28 28) u52 52) u148 148),Z2020,Z3551⟩,⟨(R u100 Z182 100),Z1215,(R u62 Z2343 62),Z3914⟩,⟨(R u79 Z539 79),(R Z1521 u14 14),(R u100 Z2679 100),Z4042⟩,⟨(R u79 (R u78 Z805 78) 79),Z1811,(R u122 (R u121 Z2980 121) 122),Z4154⟩⟩,⟨⟨(R u1 Z42 1),(R u85 Z1068 85),Z2051,Z3645⟩,⟨(R u79 Z334 79),Z1231,(R u63 Z2399 63),Z3936⟩,⟨Z565,(R u79 Z1587 79),(R u101 (R u85 Z2742 85) 101),Z4076⟩,⟨Z822,(R u37 Z1873 37),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z822⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1131 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3742⟩,⟨Z405,(R u91 (R Z1388 u89 89) 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3999⟩,⟨(R u79 (R u78 Z647 78) 79),Z1653,(R u63 Z2815 63),Z4096⟩,⟨Z903,(R u37 Z1906 37),Z3325,Z903⟩⟩,⟨⟨Z149,Z1189,Z2261,Z3825⟩,⟨(R u78 Z492 78),Z1438,(R Z2590 u113 113),Z4021⟩,⟨(R u79 Z768 79),(R u100 Z1751 100),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4129⟩,⟨Z968,(R u37 Z1970 37),Z3488,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1033,(R Z2032 u36 36),Z3608⟩,⟨(R u100 Z187 100),Z1219,(R u78 Z2362 78),Z3922⟩,⟨(R u91 (R u79 Z544 79) 91),Z1537,(R u100 Z2683 100),Z4046⟩,⟨(R u79 Z809 79),(R u100 Z1850 100),(R u122 Z3090 122),Z4162⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1077 21),(R u100 Z2055 100),Z3663⟩,⟨(R u79 Z346 79),Z1288,(R u79 Z2415 79),Z3983⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1608,(R u62 Z2767 62),Z4084⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),Z3309,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1143 21),(R (R Z2219 u105 105) u123 123),Z3769⟩,⟨(R u65 Z434 65),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2484,Z4003⟩,⟨(R u78 Z701 78),Z1658,Z2829,(R Z4115 u42 42)⟩,⟨Z921,(R u37 Z1911 37),Z3351,Z921⟩⟩,⟨⟨(R Z163 u36 36),Z1195,(R u100 Z2266 100),Z3895⟩,⟨(R u78 Z498 78),(R u21 Z1452 21),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4026⟩,⟨(R u79 Z774 79),Z1763,Z2907,Z4135⟩,⟨Z972,(R u101 Z1986 101),Z3500,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1040,(R u100 Z2043 100),Z3613⟩,⟨(R u78 Z288 78),Z1223,(R u78 Z2373 78),Z3927⟩,⟨(R u91 Z548 91),(R Z1548 u126 126),(R u100 Z2692 100),(R Z4068 u42 42)⟩,⟨(R u79 Z813 79),(R u100 Z1861 100),(R u62 Z3178 62),(R u79 Z813 79)⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1083 21),(R u57 Z2076 57),Z3670⟩,⟨(R Z374 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2429 u127 127),Z3989⟩,⟨Z612,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2776,Z4088⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1892 101),(R (R Z3313 u126 126) u127 127),(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1166 85),(R u100 Z2251 100),Z3811⟩,⟨Z462,(R u91 Z1424 91),(R u57 Z2490 57),Z4007⟩,⟨(R u78 Z718 78),(R u37 (R u1 Z1677 1) 37),(R Z2853 u127 127),(R Z4119 u42 42)⟩,⟨Z930,(R u101 Z1934 101),Z3412,Z930⟩⟩,⟨⟨(R u100 Z174 100),Z1200,(R u37 Z2278 37),Z3901⟩,⟨(R u78 Z502 78),Z1500,Z2639,Z4030⟩,⟨Z794,(R Z1787 u36 36),Z2911,Z4141⟩,⟨Z985,(R u101 Z1996 101),Z3517,Z985⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1011 u28 28) u52 52) u148 148),Z2009,Z3545⟩,⟨Z179,Z1206,(R (R Z2325 u105 105) u125 125),Z3909⟩,⟨Z521,(R u62 Z1513 62),(R (R Z2646 u113 113) u123 123),(R Z4039 u42 42)⟩,⟨(R (R Z799 u14 14) u15 15),(R u100 Z1799 100),(R u122 (R u121 Z2974 121) 122),Z4149⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1060 85),(R u100 Z2048 100),Z3641⟩,⟨Z300,Z1228,(R u63 Z2388 63),Z3933⟩,⟨(R u79 Z556 79),(R u79 Z1582 79),(R u37 (R u21 Z2716 21) 37),Z4073⟩,⟨(R u78 Z818 78),(R u100 Z1868 100),(R u63 Z3231 63),(R u78 Z818 78)⟩⟩,⟨⟨Z88,(R u85 Z1112 85),Z2188,Z3696⟩,⟨Z401,(R u91 Z1372 91),Z2450,(R Z3996 u42 42)⟩,⟨Z617,Z1645,(R u63 Z2811 63),Z4093⟩,⟨Z898,(R u101 Z1901 101),Z3321,Z898⟩⟩,⟨⟨Z141,Z1182,(R u100 Z2257 100),Z3821⟩,⟨Z488,(R u91 Z1429 91),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4017⟩,⟨(R u79 Z760 79),(R (R Z1734 u36 36) u42 42),Z2863,Z4126⟩,⟨(R Z957 u27 27),(R u37 Z1960 37),Z3430,(R Z957 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1021,Z2025,Z3553⟩,⟨(R u100 Z183 100),Z1216,(R (R Z2351 u14 14) u42 42),Z3915⟩,⟨(R u91 Z541 91),Z1527,Z2680,Z4043⟩,⟨(R u79 (R u78 Z806 78) 79),Z1817,(R u122 (R u121 Z2981 121) 122),Z4155⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1073 85),Z2052,Z3649⟩,⟨(R u79 Z335 79),(R u57 Z1242 57),Z2409,Z3937⟩,⟨Z566,(R u91 (R u79 Z1591 79) 91),Z2753,(R Z4081 u42 42)⟩,⟨Z823,(R u37 Z1875 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z823⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1133 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3747⟩,⟨(R u1 Z408 1),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4000⟩,⟨(R u79 (R u78 Z648 78) 79),Z1655,(R u63 Z2823 63),Z4097⟩,⟨Z904,(R u37 Z1907 37),Z3326,Z904⟩⟩,⟨⟨Z152,Z1192,Z2262,Z3854⟩,⟨Z495,Z1446,Z2594,(R Z4023 u42 42)⟩,⟨(R u79 Z771 79),(R u100 Z1752 100),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4130⟩,⟨Z969,(R u37 Z1972 37),Z3491,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1036,(R Z2033 u36 36),Z3610⟩,⟨(R (R Z272 u5 5) u14 14),Z1220,Z2366,Z3923⟩,⟨(R u79 Z545 79),(R u78 Z1538 78),(R u100 Z2685 100),Z4047⟩,⟨(R u79 Z810 79),(R u100 Z1852 100),(R u122 Z3091 122),(R u79 Z810 79)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1078 21),(R u100 Z2056 100),Z3665⟩,⟨(R Z349 u69 69),Z1294,(R u79 Z2417 79),Z3984⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1609,(R u62 Z2768 62),Z4085⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),Z3310,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1144 21),(R (R Z2220 u105 105) u123 123),Z3773⟩,⟨(R u65 Z437 65),(R u91 Z1421 91),Z2485,Z4004⟩,⟨(R u78 Z702 78),Z1659,Z2838,(R Z4116 u42 42)⟩,⟨Z923,(R u37 Z1913 37),Z3353,Z923⟩⟩,⟨⟨(R Z164 u36 36),Z1196,(R u100 Z2267 100),Z3898⟩,⟨Z499,(R u21 Z1455 21),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4027⟩,⟨(R u79 Z775 79),Z1765,Z2908,Z4136⟩,⟨(R u91 Z979 91),(R u101 Z1987 101),Z3501,(R u91 Z979 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1041,(R u100 Z2044 100),Z3632⟩,⟨(R u78 Z290 78),Z1224,Z2382,(R Z3929 u42 42)⟩,⟨(R u91 (R u79 Z550 79) 91),Z1553,(R u100 Z2693 100),Z4069⟩,⟨(R u78 Z814 78),(R u100 Z1862 100),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),(R u78 Z814 78)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1085 21),(R u57 Z2080 57),Z3689⟩,⟨(R Z375 u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2435,Z3990⟩,⟨Z613,(R (R Z1630 u64 64) u160 160),Z2791,Z4089⟩,⟨Z883,(R u101 Z1894 101),(R (R Z3314 u126 126) u127 127),Z883⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1167 85),Z2253,Z3816⟩,⟨Z473,(R u91 Z1425 91),Z2511,Z4008⟩,⟨(R u78 Z719 78),(R u37 (R u1 Z1678 1) 37),(R Z2856 u127 127),(R Z4120 u42 42)⟩,⟨Z934,(R u101 Z1941 101),Z3417,Z934⟩⟩,⟨⟨Z175,Z1201,(R u37 Z2281 37),Z3903⟩,⟨(R u78 Z503 78),Z1501,(R (R Z2641 u113 113) u123 123),Z4031⟩,⟨Z795,(R Z1788 u36 36),(R u57 Z2926 57),Z4142⟩,⟨Z989,(R u101 Z1997 101),Z3519,Z989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
